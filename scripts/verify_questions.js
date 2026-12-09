'use strict';
/* Independent verifier for RRB question banks.
   Re-solves every question from its stem text (never trusting generator metadata),
   checks counts, topics, options, explanations, English-only text, answer-index balance,
   and anti-duplication against question-history.json.
   CLI: node scripts/verify_questions.js [--slot 2026-12-06-10AM] [--bank bank.json]
   Default CLI reads index.html + weekly-update.json + question-history.json and prints a JSON report.
   Exit code 0 = verified, 1 = failed. */
const fs = require('fs');
const { sha, exactFp, normalizeStem, isDuplicate } = require('./fingerprint');

const QUANT_TOPICS = ['Simplification','Number Series','Percentage','Profit & Loss','Simple & Compound Interest','Average','Time & Distance'];
const REASON_TOPICS = ['Coding-Decoding','Direction Sense','Blood Relation','Syllogism','Inequality','Series','Seating Arrangement'];
const ALL_TOPICS = [...QUANT_TOPICS, ...REASON_TOPICS];

function nums(s){ return (String(s).match(/-?\d{1,3}(?:,\d{3})+(?:\.\d+)?|-?\d+(?:\.\d+)?/g)||[]).map(x=>Number(x.replace(/,/g,''))); }
function numVal(s){ const m = String(s).replace(/,/g,'').match(/-?\d+(?:\.\d+)?/); return m ? Number(m[0]) : NaN; }
function close(a,b,tol){ return Math.abs(a-b) <= (tol ?? 0.011); }
function fmt(n){
  if(Number.isInteger(n)) return String(n);
  return String(Math.round(n*100)/100);
}
/* ---------- safe arithmetic evaluator (BODMAS, brackets, %, squares, sqrt, fractions) ---------- */
function tokenize(expr){
  let e = String(expr).replace(/−/g,'-').replace(/×/g,'*').replace(/÷/g,'/').replace(/,/g,'')
    .replace(/²/g,'^2').replace(/³/g,'^3').replace(/√/g,'sqrt')
    .replace(/(\d+(?:\.\d+)?)\s*\/\s*(\d+(?:\.\d+)?)\s+of\s+/gi,'($1/$2)*')
    .replace(/(\d+(?:\.\d+)?)\s*%\s*of\s*/gi,'($1/100)*')
    .replace(/(\d+(?:\.\d+)?)\s*%/g,'($1/100)')
    .replace(/\[/g,'(').replace(/\]/g,')').replace(/\{/g,'(').replace(/\}/g,')');
  const toks = e.match(/sqrt|\d+(?:\.\d+)?|[+\-*/^()]/g);
  if(!toks || toks.join('') !== e.replace(/\s/g,'')) throw new Error('unparseable expression: '+expr);
  return toks;
}
function evalExpr(expr){
  const toks = tokenize(expr); let pos = 0;
  function peek(){ return toks[pos]; }
  function parseExpr(){ let v = parseTerm(); while(peek()==='+'||peek()==='-'){ const op=toks[pos++]; const r=parseTerm(); v = op==='+'?v+r:v-r; } return v; }
  function parseTerm(){ let v = parsePow(); while(peek()==='*'||peek()==='/'){ const op=toks[pos++]; const r=parsePow(); v = op==='*'?v*r:v/r; } return v; }
  function parsePow(){ let v = parseAtom(); if(peek()==='^'){ pos++; const r=parseAtom(); v = Math.pow(v,r); } return v; }
  function parseAtom(){
    const t = toks[pos++];
    if(t==='('){ const v=parseExpr(); if(toks[pos++]!==')') throw new Error('bracket'); return v; }
    if(t==='sqrt'){ return Math.sqrt(parseAtom()); }
    if(t==='-'){ return -parseAtom(); }
    if(t===undefined || isNaN(Number(t))) throw new Error('atom '+t);
    return Number(t);
  }
  const v = parseExpr();
  if(pos !== toks.length) throw new Error('trailing tokens');
  return v;
}
/* ---------- number / letter series pattern solver ---------- */
function seriesPredictions(terms){
  // terms: array with exactly one null (unknown). Returns Map family->predicted value.
  const out = new Map();
  const idx = terms.indexOf(null);
  const known = terms.map((t,i)=>[i,t]).filter(([,t])=>t!==null);
  const valAt = i => terms[i];
  function tryFamily(name, fn){ try { const v = fn(); if(v!==null && v!==undefined && isFinite(v) && Number.isInteger(v)) out.set(name, v); } catch(e){} }
  // arithmetic
  tryFamily('arithmetic', ()=>{ const d = (known[1][1]-known[0][1])/(known[1][0]-known[0][0]); if(!Number.isInteger(d)) return null; const a = known[0][1]-d*known[0][0]; if(known.every(([i,t])=>a+d*i===t)) return a+d*idx; return null; });
  // geometric
  tryFamily('geometric', ()=>{ const [i0,t0]=known[0], [i1,t1]=known[1]; const r = Math.pow(t1/t0, 1/(i1-i0)); if(!Number.isInteger(r)||r<2) return null; const a=t0/Math.pow(r,i0); if(known.every(([i,t])=>a*Math.pow(r,i)===t)) return a*Math.pow(r,idx); return null; });
  // diff increases/decreases by constant (quadratic)
  tryFamily('diff-const-change', ()=>{ if(known.some(([i])=>i!==known[0][0]+known.indexOf(known.find(k=>k[0]===i)))) return null; const full=terms.slice(); if(idx!==terms.length-1) return null; const d=[]; for(let i=0;i<idx-1;i++) d.push(full[i+1]-full[i]); const k=d[1]-d[0]; if(d.every((x,i)=>i===0||x-d[i-1]===k)) return full[idx-1]+d[d.length-1]+k; return null; });
  // x*a + b (constant a,b)
  for(let a=2;a<=5;a++) tryFamily('mul-add-'+a, ()=>{ if(idx!==terms.length-1) return null; const b = terms[1]-a*terms[0]; if(b<-9||b>20) return null; for(let i=0;i<idx-1;i++) if(terms[i+1]!==a*terms[i]+b) return null; return a*terms[idx-1]+b; });
  // multiply by increasing integers, plus constant c: t_{i+1} = t_i*(m+i) + c
  for(let m=2;m<=4;m++) for(let c=-3;c<=3;c++) tryFamily(`mul-inc-${m}-${c}`, ()=>{ if(idx!==terms.length-1) return null; for(let i=0;i<idx-1;i++) if(terms[i+1]!==terms[i]*(m+i)+c) return null; return terms[idx-1]*(m+idx-1)+c; });
  // add squares / cubes / primes (diffs are consecutive squares etc.)
  const isSquare=n=>Number.isInteger(Math.sqrt(n)); const isCube=n=>Number.isInteger(Math.cbrt(n));
  const isPrime=n=>{ if(n<2) return false; for(let i=2;i*i<=n;i++) if(n%i===0) return false; return true; };
  function diffSeq(name, gen){ tryFamily(name, ()=>{ if(idx!==terms.length-1) return null; const d=[]; for(let i=0;i<idx-1;i++) d.push(terms[i+1]-terms[i]); const roots=d.map(gen); if(roots.some(r=>r===null)) return null; for(let i=1;i<roots.length;i++) if(roots[i]!==roots[i-1]+1) return null; const nextRoot=roots[roots.length-1]+1; const nd = name==='add-squares'?nextRoot*nextRoot:name==='add-cubes'?nextRoot**3:nextRoot; return terms[idx-1]+nd; }); }
  diffSeq('add-squares', d=> isSquare(d)?Math.sqrt(d):null);
  diffSeq('add-cubes', d=> isCube(d)?Math.cbrt(d):null);
  diffSeq('add-primes', d=>{ if(!isPrime(d)) return null; let c=0; for(let x=2;x<=d;x++) if(isPrime(x)) c++; return c; });
  // n^2 + c, n^3 + c, n^2+n+c patterns on term index (1-based n = start+n)
  for(let start=1;start<=4;start++) for(let c=-5;c<=10;c++){
    tryFamily(`sq-${start}-${c}`, ()=>{ if(known.every(([i,t])=>(start+i)**2+c===t)) return (start+idx)**2+c; return null; });
    tryFamily(`cu-${start}-${c}`, ()=>{ if(known.every(([i,t])=>(start+i)**3+c===t)) return (start+idx)**3+c; return null; });
    tryFamily(`sqn-${start}-${c}`, ()=>{ if(known.every(([i,t])=>(start+i)**2+(start+i)+c===t)) return (start+idx)**2+(start+idx)+c; return null; });
  }
  // terms themselves are consecutive primes (position+1 prime for letter series)
  tryFamily('prime-terms', ()=>{ const primeIdx=(v)=>{ if(v<2) return null; for(let i=2;i*i<=v;i++) if(v%i===0) return null; let c=0; for(let x=2;x<=v;x++){ let pr=true; for(let i=2;i*i<=x;i++) if(x%i===0){pr=false;break;} if(pr) c++; } return c; };
    const idxs=known.map(([i,t])=>[i, primeIdx(t+1)]); if(idxs.some(([,v])=>v===null)) return null;
    const base=idxs[0][1]-idxs[0][0]; if(!idxs.every(([i,v])=>v===base+i)) return null;
    let want=base+idx, c=0; for(let x=2;;x++){ let pr=true; for(let i=2;i*i<=x;i++) if(x%i===0){pr=false;break;} if(pr){ c++; if(c===want) return x-1; } } });
  // sum of previous two
  tryFamily('fib-like', ()=>{ if(idx!==terms.length-1||idx<3) return null; for(let i=2;i<idx;i++) if(terms[i]!==terms[i-1]+terms[i-2]) return null; return terms[idx-1]+terms[idx-2]; });
  // interleaved: two arithmetic series (odd/even positions)
  tryFamily('interleaved-arith', ()=>{ const par=idx%2; const sub=known.filter(([i])=>i%2===par); if(sub.length<3) return null; const d=(sub[1][1]-sub[0][1])/((sub[1][0]-sub[0][0])/2); if(!Number.isInteger(d)) return null; const a=sub[0][1]-d*((sub[0][0]-par)/2); if(sub.every(([i,t])=>a+d*((i-par)/2)===t)) return a+d*((idx-par)/2); return null; });
  // alternating differences +d1, d2, +d1, d2...
  tryFamily('alternate-diffs', ()=>{ if(idx!==terms.length-1||idx<4) return null; const d=[]; for(let i=0;i<idx-1;i++) d.push(terms[i+1]-terms[i]); if(d[0]===d[1]) return null; for(let i=0;i<d.length;i++) if(d[i]!==d[i%2]) return null; return terms[idx-1]+d[(idx-1)%2]; });
  // alternating operations x a, + b, x a, + b...
  for(let a=2;a<=4;a++) tryFamily('alt-mul-add-'+a, ()=>{ if(idx!==terms.length-1) return null; const b=terms[2]-a*terms[1]; for(let i=0;i<idx-1;i++){ const want = i%2===0 ? a*terms[i] : terms[i]+b; if(terms[i+1]!==want) return null; } return idx%2===1 ? a*terms[idx-1] : terms[idx-1]+b; });
  // paper pattern: differences alternate in sign with consecutive squares (e.g. +4,-9,+16,-25)
  tryFamily('alt-square-diffs', ()=>{ if(idx!==terms.length-1||idx<4) return null; const d=[]; for(let i=0;i<idx-1;i++) d.push(terms[i+1]-terms[i]); const roots=d.map(x=>{ const r=Math.sqrt(Math.abs(x)); return Number.isInteger(r)?r:null; }); if(roots.some(r=>r===null)) return null; for(let i=1;i<roots.length;i++) if(roots[i]!==roots[i-1]+1) return null; for(let i=1;i<d.length;i++) if(Math.sign(d[i])===Math.sign(d[i-1])) return null; const nr=roots[roots.length-1]+1; return terms[idx-1] - Math.sign(d[d.length-1])*nr*nr; });
  // paper pattern: differences alternate in sign with consecutive primes (e.g. +5,-7,+11,-13)
  tryFamily('alt-prime-diffs', ()=>{ if(idx!==terms.length-1||idx<4) return null; const d=[]; for(let i=0;i<idx-1;i++) d.push(terms[i+1]-terms[i]); const abs=d.map(x=>Math.abs(x)); if(!abs.every(x=>isPrime(x))) return null; const primes=[]; for(let x=2;primes.length<abs.length+4;x++) if(isPrime(x)) primes.push(x); const start=primes.indexOf(abs[0]); if(start<0) return null; for(let i=0;i<abs.length;i++) if(primes[start+i]!==abs[i]) return null; for(let i=1;i<d.length;i++) if(Math.sign(d[i])===Math.sign(d[i-1])) return null; return terms[idx-1] - Math.sign(d[d.length-1])*primes[start+abs.length]; });
  return out;
}
function solveSeries(terms, options){
  const preds = seriesPredictions(terms);
  const values = [...new Set(preds.values())];
  if(values.length===0) return {error:'no pattern family fits the series'};
  const optVals = options.map(o=>numVal(o));
  const hits = values.filter(v=>optVals.includes(v));
  if(hits.length!==1) return {error:'series is ambiguous or answer missing: predictions '+values.join(',')};
  if(values.length>1) return {error:'multiple pattern families predict different values: '+[...preds.entries()].map(([k,v])=>k+'='+v).join(', ')};
  return {value: values[0]};
}

/* ---------- Quantitative solvers: each parses the stem and returns the expected answer value ---------- */
function solveSimplification(stem){
  const s = stem.replace(/\?/g,'?');
  // paper-style missing-number forms (squares, cubes, powers, decimals)
  let m;
  if(m = s.match(/^([\d.]+)% of ([\d.]+) \+ \?³ = ([\d.]+)/)) return Math.cbrt(Number(m[3]) - Number(m[1])*Number(m[2])/100);
  if(m = s.match(/^\?² ([+\-−].*?) = ([\d.]+)/)) return Math.sqrt(Number(m[2]) - evalExpr('0'+m[1].replace(/−/g,'-')));
  if(m = s.match(/^(.*?) = \(\?\)²/)) return Math.sqrt(evalExpr(m[1]));
  if(m = s.match(/^\? × ([\d.]+) × ([\d.]+) = ([\d.]+) × ([\d.]+)/)) return Number(m[3])*Number(m[4])/(Number(m[1])*Number(m[2]));
  if(m = s.match(/^([\d.]+) ÷ ([\d.]+) = 2\^\?/)) return Math.log2(Number(m[1])/Number(m[2]));
  if(m = s.match(/^2\^\? = ([\d.]+)/)) return Math.log2(Number(m[1]));
  if(m = s.match(/total cost of (\d+) pens and (\d+) pencils is Rs\.? ([\d.]+)/i)){
    const a=Number(m[1]), b=Number(m[2]), T=Number(m[3]);
    const m2 = s.match(/total cost of (\d+) pens and (\d+) pencils\?/i);
    if(m2){ const base = T * (Number(m2[1])/a); if(Number(m2[2])!==b*(Number(m2[1])/a)) throw new Error('Pens solver: scale mismatch');
      if(/three-fourth/i.test(s)) return base*3/4;
      if(/two-third/i.test(s)) return base*2/3;
      if(/\bhalf\b/i.test(s)) return base/2;
      return base; }
  }
  if(m = s.match(/^([\d.]+)\s*×\s*\?\s*\+\s*([\d.]+)\s*=\s*([\d.]+)/)) return (Number(m[3])-Number(m[2]))/Number(m[1]);
  if(m = s.match(/^\?\s*×\s*([\d.]+)\s*−\s*([\d.]+)\s*=\s*([\d.]+)/)) return (Number(m[3])+Number(m[2]))/Number(m[1]);
  if(m = s.match(/^\?\s*\+\s*([\d.]+)\s*=\s*([\d.]+)/)) return Number(m[2])-Number(m[1]);
  if(m = s.match(/^\?²\s*=\s*([\d.]+)/)) return Math.sqrt(Number(m[1]));
  if(m = s.match(/^√\?\s*=\s*([\d.]+)/)) return Number(m[1])**2;
  if(m = s.match(/^([\d.]+)\s*÷\s*\?\s*=\s*([\d.]+)/)) return Number(m[1])/Number(m[2]);
  if(m = s.match(/^\?\s*−\s*([\d.]+)\s*=\s*([\d.]+)/)) return Number(m[2])+Number(m[1]);
  if(m = s.match(/^\?\s*÷\s*([\d.]+)\s*=\s*([\d.]+)/)) return Number(m[2])*Number(m[1]);
  if(m = s.match(/^([\d.]+)\s*×\s*\(\?\s*\+\s*([\d.]+)\)\s*=\s*([\d.]+)/)) return Number(m[3])/Number(m[1])-Number(m[2]);
  const expr = s.replace(/=\s*\?\s*$/,'').replace(/^What is\s+/i,'').replace(/\?\s*$/,'');
  return evalExpr(expr);
}
function parseDiTable(stem){
  const cars={}; for(const x of stem.matchAll(/([A-D]): Cars (\d+), Scooters (\d+)/g)) cars[x[1]]={cars:Number(x[2]), scooters:Number(x[3])};
  const mf={}; for(const x of stem.matchAll(/([A-D]): Males (\d+), Females (\d+)/g)) mf[x[1]]={males:Number(x[2]), females:Number(x[3])};
  return {cars, mf};
}
function solvePercentage(stem){
  const n = nums(stem); const s = stem.toLowerCase(); let m;
  // paper-style DI table questions
  if(s.includes('table shows')){
    const {cars, mf} = parseDiTable(stem);
    if(m = stem.match(/total cars sold by ([A-D]), ([\d.]+)% of the cars are defective\. Find the number of non-defective cars sold by \1/i)) return cars[m[1]].cars*(100-Number(m[2]))/100;
    if(m = stem.match(/Scooters sold by ([A-D]) is what percentage of the cars sold by ([A-D])/i)) return cars[m[1]].scooters/cars[m[2]].cars*100;
    if(m = stem.match(/Cars sold by ([A-D]) is what percentage of the scooters sold by ([A-D])/i)) return cars[m[1]].cars/cars[m[2]].scooters*100;
    if(m = stem.match(/Males in company ([A-D]) is what percentage of males in company ([A-D])/i)) return mf[m[1]].males/mf[m[2]].males*100;
    if(m = stem.match(/Females in company ([A-D]) is what percentage of females in company ([A-D])/i)) return mf[m[1]].females/mf[m[2]].females*100;
    throw new Error('Percentage DI solver: query not parsed');
  }
  if(m = stem.match(/population .*? increases by ([\d.]+)% in the first year and decreases by ([\d.]+)% in the next year/i)){
    const pop = stem.match(/present population is ([\d,]+)/i);
    if(pop) return Number(pop[1].replace(/,/g,''))*(100+Number(m[1]))/100*(100-Number(m[2]))/100;
    return (100+Number(m[1]))*(100-Number(m[2]))/100 - 100;
  }
  if(m = stem.match(/increases by ([\d.]+)% and then decreases by ([\d.]+)%\. Find the final price/i)) return n[0]*(100+n[1])/100*(100-n[2])/100;
  if(s.includes('find the original price') && s.includes('increase')){ const f=n[n.length-1]; const up=n[0], down=n[1]; return f*10000/((100+up)*(100-down)); }
  if(s.includes('net percentage change')){ const up=n[0], down=n[1]; const net=((100+up)*(100-down)/100)-100; return {pct: Math.abs(net), kind: net>=0?'increase':'decrease'}; }
  if(m = stem.match(/What percent of ([\d.]+) is ([\d.]+)/i)) return Number(m[2])/Number(m[1])*100;
  if(m = stem.match(/([\d.]+) is what percent of ([\d.]+)/i)) return Number(m[1])/Number(m[2])*100;
  if(m = stem.match(/What is ([\d.]+)% of ([\d.]+)/i)) return Number(m[1])/100*Number(m[2]);
  if(s.includes('population') && s.includes('after 2 years') && /decreases by .* first year/.test(s)){ return n[0]*(1-n[1]/100)*(1-n[2]/100); }
  if(s.includes('population') && s.includes('after 2 years')){ return n[0]*(100+n[1])/100*(100+(s.includes('decreases')?-n[2]:n[2]))/100; }
  if(s.includes('population') && s.includes('two years ago')){ const now=n[0]; return now*10000/((100+n[1])*(100+n[2])); }
  if(s.includes('consumption') && s.includes('expenditure')){ const r=n[0]; return r/(100+r)*100; }
  if(s.includes('maximum marks') && s.includes('more than the passing')){ const passPct=n[0], scored=n[1], extra=n[2]; return (scored-extra)*100/passPct; }
  if(s.includes('maximum marks')){ const scored=n[0], pct=n[1]; return scored*100/pct; }
  if(s.includes('marks') && s.includes('find the marks obtained')){ return n[0]*n[1]/100; }
  if(s.includes('votes') && s.includes('wins by')){ const pct=n[0], margin=n[1]; return margin*100/(2*pct-100); }
  if(s.includes('more than') && s.includes('less than')){ const r=n[0]; return r/(100+r)*100; }
  if(s.includes('single discount')){ const d1=n[0], d2=n[1]; return d1+d2-d1*d2/100; }
  if(/two successive discounts/.test(s) && /selling price/.test(s)){ const [mp,d1,d2]=n; return mp*(1-d1/100)*(1-d2/100); }
  if(/increases? by (\d+(?:\.\d+)?)%/.test(s) && /decreases? by (\d+(?:\.\d+)?)%/.test(s) && /net change/.test(s)){
    const x=+s.match(/increases? by (\d+(?:\.\d+)?)%/)[1], y=+s.match(/decreases? by (\d+(?:\.\d+)?)%/)[1];
    const net=(1+x/100)*(1-y/100)-1; return {pct:Math.abs(net*100), kind: net>0?'increase':'decrease'}; }
  if(/increases? by (\d+(?:\.\d+)?)%/.test(s) && /decreases? by (\d+(?:\.\d+)?)%/.test(s) && /(original|first test)/.test(s)){
    const x=+s.match(/increases? by (\d+(?:\.\d+)?)%/)[1], y=+s.match(/decreases? by (\d+(?:\.\d+)?)%/)[1];
    const fin=n.find(vv=>vv!==x&&vv!==y); return fin/((1+x/100)*(1-y/100)); }
  if(/present population/.test(s) && /two years ago/.test(s)){ const [present,x,y]=n; return present/((1+x/100)*(1+y/100)); }
  if(/maximum marks/.test(s) && /scores/.test(s)){ const [max,p]=n; return max*p/100; }
  if(/depreciates/.test(s) && /original value/.test(s)){ const [r,after]=n; return after/Math.pow(1-r/100,2); }
  if(/monthly income/.test(s) && /expenditure/.test(s)){ const [income,sav]=n; return income*(100-sav)/100; }
  if(/votes were polled/.test(s) && /winning candidate got/.test(s)){ const [total,p]=n; return total*p/100; }
  if(/final salary/.test(s) && /increases by/.test(s)){ const sal=n[0], x=n[1], y=n[2]; return sal*(1+x/100)*(1-y/100); }
  if(/reduced by/.test(s) && /restore the original/.test(s)){ const cut=n[0]; return cut/(100-cut)*100; }
  if(/students appeared/.test(s) && /how many students failed/.test(s)){ const total=n[0], passPct=n[1]; return total*(100-passPct)/100; }
  if(/population/.test(s) && /decreases by/.test(s) && /after 2 years/.test(s)){ const p0=n[0], x=n[1], y=n[2]; return p0*(1-x/100)*(1-y/100); }
  if(/price of sugar rises/.test(s) && /reduce its consumption/.test(s)){ const rise=n[0]; return rise/(100+rise)*100; }
  if(/losing candidate/.test(s)){ const total=n[0], p=n[1]; return total*(100-p)/100; }
  if(/needs/.test(s) && /more marks/.test(s)){ const max=n[0], passPct=n[1], scoredPct=n[2]; return max*(passPct-scoredPct)/100; }
  if(/salt solution/.test(s) && /salt must be added/.test(s)){ const total=n[0], saltPct=n[1], target=n[2]; const salt=total*saltPct/100; return (target*total-100*salt)/(100-target); }
  if(/increases by/.test(s) && /decreases by/.test(s) && /find the final/.test(s)){ const x=+s.match(/increases by (\d+(?:\.\d+)?)%/)[1], y=+s.match(/decreases by (\d+(?:\.\d+)?)%/)[1]; const base=n.find(vv=>vv!==x&&vv!==y); return base*(1+x/100)*(1-y/100); }
  if(/increases by/.test(s) && /decreases by/.test(s) && /net change/.test(s)){ const x=+s.match(/increases by (\d+(?:\.\d+)?)%/)[1], y=+s.match(/decreases by (\d+(?:\.\d+)?)%/)[1]; const net=(1+x/100)*(1-y/100)-1; return {pct:Math.abs(net*100), kind: net>0?'increase':'decrease'}; }
  if(/price of a book increases/.test(s)){ const x=n[0], fin=n[1]; return fin/(1+x/100); }
  if(/salary cut of/.test(s)){ const x=n[0], fin=n[1]; return fin/(1-x/100); }
  if(/students passed and/.test(s) && /how many students appeared/.test(s)){ const passPct=n[0], failed=n[1]; return failed*100/(100-passPct); }
  if(/price of rice falls/.test(s)){ const fall=n[0]; return fall/(100-fall)*100; }
  if(/spends/.test(s) && /of his monthly income/.test(s)){ const exp=n[0], pct=n[1]; return exp*100/pct; }
  if(/less than b's income/.test(s)){ const x=n[0]; return x/(100-x)*100; }
  if(/two successive discounts/.test(s) && /marked price/.test(s)){ const d1=n[0], d2=n[1], sp=n[2]; return sp/((1-d1/100)*(1-d2/100)); }
  if(/car worth/.test(s) && /after 3 years/.test(s)){ const orig=n[0], r=n[1]; return orig*Math.pow(1-r/100,3); }
  if(/weight decreases from/.test(s)){ const orig=n[0], fin=n[1]; return (orig-fin)/orig*100; }
  if(/obtains/.test(s) && /marks out of/.test(s)){ const marks=n[0], max=n[1]; return marks/max*100; }
  if(/decreases by/.test(s) && /final price/.test(s)){ const price=n[0], x=n[1], y=n[2]; return price*(1-x/100)*(1-y/100); }
  if(/population of a city/.test(s) && /after 2 years/.test(s)){ const pop=n[0], x=n[1], y=n[2]; return pop*(1+x/100)*(1+y/100); }
  if(/needs/.test(s) && /how many marks are needed to pass/.test(s)){ const max=n[0], passPct=n[1]; return max*passPct/100; }
  if(/spends/.test(s) && /monthly savings/.test(s)){ const income=n[0], expPct=n[1]; return income*(100-expPct)/100; }
  if(/by how many votes did the winner defeat/.test(s)){ const total=n[0], p=n[1]; return total*(2*p-100)/100; }
  if(/bring it back to the original value/.test(s)){ const x=n[0]; return x/(100+x)*100; }
  if(/price of a share/.test(s)){ const price=n[0], x=n[1], y=n[2], z=n[3]; return price*(1+x/100)*(1-y/100)*(1+z/100); }
  if(/fails by/.test(s) && /pass percentage/.test(s)){ const scored=n[0], failBy=n[1], passPct=n[2]; return (scored+failBy)*100/passPct; }
  if(/price of wheat falls/.test(s)){ const fall=n[0], more=n[1], qty=n[2]; return qty/(1-fall/100); }
  if(/percentage increase in his savings/.test(s)){ const income=n[0], expPct=n[1], incRise=n[2], expRise=n[3]; const exp=income*expPct/100, sav=income-exp; const newSav=income*(1+incRise/100)-exp*(1+expRise/100); return {pct:(newSav-sav)/sav*100, kind:'increase'}; }
  if(/three successive discounts/.test(s)){ const d1=n[0], d2=n[1], d3=n[2]; return 100-(100-d1)*(100-d2)*(100-d3)/10000; }
  if(/total depreciation/.test(s)){ const orig=n[0], r=n[1]; return orig-orig*Math.pow(1-r/100,2); }
  if(/b's salary more than a's/.test(s)){ const a=n[0], b=n[1]; return (b-a)/a*100; }
  if(/mixture/.test(s) && /milk must be added/.test(s)){ const total=n[0], milkPct=n[1], target=n[2]; const milk=total*milkPct/100; return (target*total-100*milk)/(100-target); }
  if(/decreases by/.test(s) && /increases by/.test(s) && /final price/.test(s)){ const price=n[0], x=n[1], y=n[2]; return price*(1-x/100)*(1+y/100); }
  if(/decreases by/.test(s) && /increases by/.test(s) && /net change/.test(s)){ const x=+s.match(/decreases by (\d+(?:\.\d+)?)%/)[1], y=+s.match(/increases by (\d+(?:\.\d+)?)%/)[1]; const net=(1-x/100)*(1+y/100)-1; return {pct:Math.abs(net*100), kind: net>0?'increase':'decrease'}; }
  if(/decreases by/.test(s) && /increases by/.test(s) && /original population/.test(s)){ const x=+s.match(/decreases by (\d+(?:\.\d+)?)%/)[1], y=+s.match(/increases by (\d+(?:\.\d+)?)%/)[1]; const fin=n.find(vv=>vv!==x&&vv!==y); return fin/((1-x/100)*(1+y/100)); }
  if(/find (\d+)% of (\d+)% of/.test(s)){ const m=s.match(/find (\d+)% of (\d+)% of ([\d,]+)/i); return Number(m[3].replace(/,/g,''))*Number(m[2])/100*Number(m[1])/100; }
  if(/salary increases from/.test(s)){ const old=n[0], nw=n[1]; return (nw-old)/old*100; }
  if(/boys and/.test(s) && /girls appeared/.test(s)){ const boys=n[0], girls=n[1], bp=n[2], gp=n[3]; return (boys*bp/100+girls*gp/100)/(boys+girls)*100; }
  if(/births add/.test(s)){ const pop=n[0], birth=n[1], death=n[2]; return pop*(1+(birth-death)/100); }
  if(/net percentage change in the number/.test(s)){ const x=n[0], y=n[1]; const net=(1+x/100)*(1-y/100)-1; return {pct:Math.abs(net*100), kind: net>0?'increase':'decrease'}; }
  if(/increases by/.test(s) && /original population/.test(s) && /after 2 years/.test(s)){ const x=+s.match(/increases by (\d+(?:\.\d+)?)%/)[1], y=+s.match(/by (\d+(?:\.\d+)?)% in the second/)[1]; const fin=n.find(vv=>vv!==x&&vv!==y); return fin/((1+x/100)*(1+y/100)); }
  if(/decreases by/.test(s) && /original price/.test(s) && /gadget/.test(s)){ const x=n[0], y=n[1], fin=n[2]; return fin/((1-x/100)*(1-y/100)); }
  if(/marks increase from/.test(s)){ const first=n[0], second=n[1]; return (second-first)/first*100; }
  if(/expenditure on petrol/.test(s)){ const up=n[0], down=n[1]; const net=(1+up/100)*(1-down/100)-1; return {pct:Math.abs(net*100), kind: net>0?'increase':'decrease'}; }
  if(/by what percentage of the total votes/.test(s)){ const p=n[0]; return 2*p-100; }
  if(/salary of rs/.test(s) && /increases by/.test(s) && /final salary/.test(s)){ const sal=n[0], x=n[1], y=n[2]; return sal*(1+x/100)*(1+y/100); }
  if(/tax of/.test(s) && /final price paid/.test(s)){ const mp=n[0], d=n[1], tax=n[2]; return mp*(1-d/100)*(1+tax/100); }
  if(/gross monthly salary/.test(s)){ const sal=n[0], tax=n[1]; return sal*(1-tax/100); }
  if(/population/.test(s) && /after 3 years/.test(s)){ const pop=n[0], r=n[1]; return pop*Math.pow(1+r/100,3); }
  if(/invalid/.test(s) && /valid votes/.test(s)){ const total=n[0], invalidPct=n[1], p=n[2]; return total*(100-invalidPct)/100*p/100; }
  if(/evaporation/.test(s)){ const vol=n[0], lossPct=n[1]; return vol*(1-lossPct/100); }
  if(/overall percentage of marks/.test(s)){ const m1=n[0], max1=n[1], m2=n[2], max2=n[3]; return (m1+m2)/(max1+max2)*100; }
  if(/house rent/.test(s)){ const income=n[0], rentPct=n[1]; return income*(100-rentPct)/100; }
  if(/^(\d+)% of a number is/.test(s)){ const m=s.match(/^(\d+)% of a number is ([\d,]+)/); return Number(m[2].replace(/,/g,''))*100/Number(m[1]); }
  if(/grace marks/.test(s)){ const scored=n[0], max=n[1], grace=n[2]; return (scored+grace)/max*100; }
  if(/percentage of its original value remains/.test(s)){ const orig=n[0], r=n[1]; return Math.pow(1-r/100,2)*100; }
  if(s.includes('salt') && s.includes('water')){ const vol=n[0], pct=n[1], target=n[2]; const salt=vol*pct/100; return salt*100/target - vol; }
  if(s.includes('depreciates') && s.includes('after')){ const v=n[0], r=n[1], yrs=n[2]; return v*Math.pow((100-r)/100, yrs); }
  if(s.includes('depreciates') && s.includes('years ago')){ const v=n[0], r=n[1], yrs=n[2]; return v/Math.pow((100-r)/100, yrs); }
  if(s.includes('salary') && s.includes('original salary')){ const up=n[0], down=n[1], fin=n[2]; return fin*10000/((100+up)*(100-down)); }
  if(s.includes('salary') && s.includes('final salary')){ return n[0]*(100+n[1])/100*(100-n[2])/100; }
  if(s.includes('income') && s.includes('spends')){ const inc=n[0], spendPct=n[1]; return inc*(100-spendPct)/100; }
  if(s.includes('examination') && s.includes('failed')){ const total=n[0], failPct=n[1]; return total*(100-failPct)/100; }
  throw new Error('Percentage solver: unrecognised stem: '+stem);
}
function solveProfitLoss(stem){
  const n = nums(stem); const s = stem.toLowerCase(); let m;
  // partnership (paper style)
  if(m = stem.match(/A and B started a business with investments of Rs\.? ([\d,]+) and Rs\.? ([\d,]+) respectively\. After (\d+) months, ([AB]) (withdrew|added) Rs\.? ([\d,]+).*?total profit at the end of the year is Rs\.? ([\d,]+)\. Find ([AB])'s share/i)){
    const X=Number(m[1].replace(/,/g,'')), Y=Number(m[2].replace(/,/g,'')), mo=Number(m[3]), who=m[4], act=m[5], Z=Number(m[6].replace(/,/g,'')), P=Number(m[7].replace(/,/g,'')), ask=m[8];
    let capA = X*12, capB = Y*12;
    if(who==='A') capA = act==='withdrew' ? X*mo+(X-Z)*(12-mo) : X*mo+(X+Z)*(12-mo);
    else capB = act==='withdrew' ? Y*mo+(Y-Z)*(12-mo) : Y*mo+(Y+Z)*(12-mo);
    return P * (ask==='A' ? capA : capB) / (capA+capB);
  }
  if(m = stem.match(/bought for Rs\. ([\d.]+) is sold for Rs\. ([\d.]+)\. Find the (profit|loss) percentage/i)){ const cp=Number(m[1]), sp=Number(m[2]); return {pct: Math.abs(sp-cp)/cp*100, kind: sp>=cp?'profit':'loss'}; }
  if(m = stem.match(/buys .*? for Rs\. ([\d,]+) and sells it for Rs\. ([\d,]+)/i)){ const cp=Number(m[1].replace(/,/g,'')), sp=Number(m[2].replace(/,/g,'')); return {pct: Math.abs(sp-cp)/cp*100, kind: sp>=cp?'profit':'loss'}; }
  if(/buys a bag/.test(s) && /profit in rupees/.test(s)){ const cp=n[0], p=n[1]; return cp*p/100; }
  if(/marked at/.test(s) && /discount amount in rupees/.test(s)){ const mp=n[0], d=n[1]; return mp*d/100; }
  if(/after a discount of/.test(s) && /find its marked price/.test(s)){ const d=n[0], sp=n[1]; return sp*100/(100-d); }
  if(/two successive discounts/.test(s) && /total discount amount/.test(s)){ const mp=n[0], d1=n[1], d2=n[2]; return mp-mp*(1-d1/100)*(1-d2/100); }
  if(/selling price of an article is/.test(s) && /of its cost price/.test(s)){ const ratio=n[0]; return {pct: Math.abs(ratio-100), kind: ratio>=100?'profit':'loss'}; }
  if(/marked at/.test(s) && /discount percentage/.test(s)){ const mp=n[0], sp=n[1]; return (mp-sp)/mp*100; }
  if(/buys a phone/.test(s) && /loss in rupees/.test(s)){ const cp=n[0], l=n[1]; return cp*l/100; }
  if(/ratio of the cost price to the selling price/.test(s)){ const r1=n[0], r2=n[1]; const p=(r2-r1)/r1*100; return {pct: Math.abs(p), kind: p>=0?'profit':'loss'}; }
  if(/two articles/.test(s) && /total profit/.test(s)){ const cp1=n[0], cp2=n[1], p1=n[2], p2=n[3]; return cp1*p1/100+cp2*p2/100; }
  if(/marks an article/.test(s) && /find the marked price/.test(s)){ const m=n[0], cp=n[1]; return cp*(100+m)/100; }
  if(/marked at/.test(s) && /above its cost price/.test(s) && /find the cost price/.test(s)){ const mp=n[0], m=n[1]; return mp*100/(100+m); }
  if(/earns a profit of rs/.test(s) && /profit percentage/.test(s)){ const cp=n[0], profit=n[1]; return {pct: profit/cp*100, kind:'profit'}; }
  if(/sold for rs/.test(s) && /at a profit of rs/.test(s)){ const sp=n[0], profit=n[1]; return sp-profit; }
  if(/selling price of (\d+) articles is equal to the cost price of (\d+) articles/.test(s)){ const mm=s.match(/selling price of (\d+) articles is equal to the cost price of (\d+) articles/); const nn=+mm[1], m2=+mm[2]; const p=(m2-nn)/nn*100; return {pct: Math.abs(p), kind: p>=0?'profit':'loss'}; }
  if(/sold at a loss of/.test(s) && /sold for rs/.test(s) && /gain of/.test(s)){ const l=n[0], more=n[1], g=n[2]; return more*100/(g+l); }
  if(/marks his goods/.test(s) && /discount percentage/.test(s)){ const m=n[0], p=n[1]; return (1-(100+p)/(100+m))*100; }
  if(/mixed in the ratio/.test(s)){ const r1=n[0], r2=n[1], a=n[2], b=n[3]; return (r1*a+r2*b)/(a+b); }
  if(/false weight/.test(s) && /loss of/.test(s)){ const w=n[0], l=n[1]; const eff=(1000*(100-l)/100/w-1)*100; return {pct: Math.abs(eff), kind: eff>=0?'profit':'loss'}; }
  if(/buys (\d+) shirts and gets 1 free/.test(s)){ const mp=n[0], x=n[1]; return mp/(x+1); }
  if(/two articles/.test(s) && /net profit/.test(s)){ const cp1=n[0], cp2=n[1], p1=n[2], l2=n[3]; return cp1*p1/100-cp2*l2/100; }
  if(/marked at/.test(s) && /find the discount amount/.test(s)){ const mp=n[0], sp=n[1]; return mp-sp; }
  if(/markup percentage/.test(s) && /cost price/.test(s)){ const cp=n[0], mp=n[1]; return (mp-cp)/cp*100; }
  if(/two articles are bought at/.test(s) && /net profit percentage/.test(s)){ const cp=n[0], p=n[1], l=n[2]; return {pct:(p-l)/2, kind:'profit'}; }
  if(/mixed in the ratio/.test(s) && /gain/.test(s)){ const r1=n[0], r2=n[1], a=n[2], b=n[3], p=n[4]; const cp=(r1*a+r2*b)/(a+b); return cp*(100+p)/100; }
  if(/effective price paid per cap/.test(s)){ const mp=n[0], x=n[1]; return mp*x/(x+1); }
  if(/buys a table/.test(s) && /loss of rs/.test(s)){ const cp=n[0], loss=n[1]; return cp-loss; }
  if(/sold for rs/.test(s) && /at a loss of rs/.test(s)){ const sp=n[0], loss=n[1]; return sp+loss; }
  if(/at what price should he mark/.test(s)){ const cp=n[0], d=n[1], p=n[2]; return cp*(100+p)/(100-d); }
  if(/marked at/.test(s) && /incurs a loss/.test(s)){ const marked=n[0], d=n[1], l=n[2]; const sp=marked*(100-d)/100; return sp*100/(100-l); }
  if(/mixture costs/.test(s) && /gain percentage/.test(s)){ const cp=n[0], sp=n[1]; return (sp-cp)/cp*100; }
  if(/ratio of the cost price to the marked price/.test(s)){ const r1=n[0], r2=n[1], d=n[2]; const p=(r2/r1*(100-d)/100-1)*100; return {pct: Math.abs(p), kind: p>=0?'profit':'loss'}; }
  if(/costing rs/.test(s) && /marked .* above the cost price and then sold at a discount/.test(s)){ const cp=n[0], m=n[1], d=n[2]; return cp*(100+m)/100*(100-d)/100; }
  if(/marked at/.test(s) && /earns a profit of/.test(s) && /discount percentage/.test(s)){ const cp=n[0], mp=n[1], p=n[2]; const sp=cp*(100+p)/100; return (mp-sp)/mp*100; }
  if(/two articles are sold at/.test(s) && /total cost price/.test(s)){ const sp=n[0], p=n[1], l=n[2]; return sp*100/(100+p)+sp*100/(100-l); }
  if(/mixture costs/.test(s) && /gain per kg/.test(s)){ const cp=n[0], p=n[1]; return cp*p/100; }
  if(/selling price is increased by/.test(s)){ const cp=n[0], p1=n[1], extra=n[2]; const sp2=cp*(100+p1)/100+extra; return {pct:(sp2-cp)/cp*100, kind:'profit'}; }
  if(/sold after a discount of rs/.test(s)){ const mp=n[0], disc=n[1]; return disc/mp*100; }
  if(/cost price of article a is equal to the selling price of article b/.test(s)){ const spB=n[0], pB=n[1], spA=n[2]; return {pct:(spA-spB)/spB*100, kind:'profit'}; }
  if(/overall profit percentage/.test(s)){ const cp1=n[0], cp2=n[1], p1=n[2], p2=n[3]; return {pct:(cp1*p1/100+cp2*p2/100)/(cp1+cp2)*100, kind:'profit'}; }
  if(/marks .*? (\d+(?:\.\d+)?)% above/.test(s) && s.includes('discount') && s.includes('profit percentage')){ const mk=n[0], d=n[1]; const eff=(100+mk)*(100-d)/100-100; return {pct: Math.abs(eff), kind: eff>=0?'profit':'loss'}; }
  if(/marked (\d+(?:\.\d+)?)% above/.test(s) && s.includes('selling price')){ const cp=n[0], mk=n[1], d=n[2]; return cp*(100+mk)/100*(100-d)/100; }
  if(s.includes('two articles') && s.includes('net loss in rupees')){ const sp=n[0], p=n[1]; return sp*100/(100-p)+sp*100/(100+p)-2*sp; }
  if(s.includes('false weight') && /profit of (\d+(?:\.\d+)?)%/.test(s)){ const w=n[0], p=n[1]; return {pct:(1000*(100+p)/100/w-1)*100, kind:'profit'}; }
  if(m = stem.match(/mixes (\d+) kg .*? at Rs\. ([\d,]+) per kg with (\d+) kg .*? at Rs\. ([\d,]+) per kg/i)){ const a=+m[1], r1=+m[2].replace(/,/g,''), b=+m[3], r2=+m[4].replace(/,/g,''); const p=n[n.length-1]; const cp=(r1*a+r2*b)/(a+b); return cp*(100+p)/100; }
  if(s.includes('marked up by') && s.includes('profit or loss percentage')){ const cp=n[0], mk=n[1], d=n[2]; const sp=cp*(100+mk)/100*(100-d)/100; const p=(sp-cp)/cp*100; return {pct: Math.abs(p), kind: p>=0?'profit':'loss'}; }
  if(s.includes('marked up by') && s.includes('selling price')){ return n[0]*(100+n[1])/100*(100-n[2])/100; }
  if(s.includes('selling price') && s.includes('profit of')){ const cp=n[0], p=n[1]; return cp*(100+p)/100; }
  if(s.includes('cost price') && s.includes('sold for') && s.includes('profit')){ const sp=n[0], p=n[1]; return sp*100/(100+p); }
  if(s.includes('cost price') && s.includes('sold for') && s.includes('loss')){ const sp=n[0], l=n[1]; return sp*100/(100-l); }
  if(s.includes('marked price') && s.includes('find the cost price')){ const mp=n[0], d=n[1], p=n[2]; const sp=mp*(100-d)/100; return sp*100/(100+p); }
  if(s.includes('two articles') && s.includes('same price')){ const x=n[1] ?? n[0]; return {pct: x*x/100, kind:'loss'}; }
  if(s.includes('cost price of') && s.includes('selling price of')){ const a=n[0], b=n[1]; const p=(a-b)/b*100; return {pct: Math.abs(p), kind: p>=0?'profit':'loss'}; }
  if(s.includes('false weight') || s.includes('instead of 1 kg')){ const w=n[0]; return {pct:(1000-w)/w*100, kind:'profit'}; }
  if(s.includes('successive discounts')){ const mp=n[0], d1=n[1], d2=n[2]; return mp*(100-d1)/100*(100-d2)/100; }
  if(s.includes('if it were sold for')){ const sp1=n[0], p1=n[1], sp2=n[2]; const cp=sp1*100/(100+p1); const p=(sp2-cp)/cp*100; return {pct: Math.abs(p), kind: p>=0?'profit':'loss'}; }
  if(s.includes('buy') && s.includes('free')){ const buy=n[0], free=n[1]; return free/(buy+free)*100; }
  if(s.includes('mixed') || s.includes('mixture')){ const r1=n[0], r2=n[1], a=n[2], b=n[3], p=n[4]; const cp=(r1*a+r2*b)/(a+b); return cp*(100+p)/100; }
  if(s.includes('ratio') && s.includes('cost price to the marked price')){ const d=n[0], p=n[1]; const spOverCp=(100+p)/100; const spOverMp=(100-d)/100; return {ratio: [Math.round(spOverMp/spOverCp*100), 100]}; }
  if(s.includes('loss of') && s.includes('selling price')){ const cp=n[0], l=n[1]; return cp*(100-l)/100; }
  throw new Error('Profit & Loss solver: unrecognised stem: '+stem);
}
function solveInterest(stem){
  const n = nums(stem); const s = stem.toLowerCase();
  { const m = stem.match(/Rs\.? ([\d,]+) at ([\d.]+)% per annum for the first year and ([\d.]+)% per annum for the second year, compounded annually\. Find the compound interest/i);
    if(m){ const P=Number(m[1].replace(/,/g,'')), r1=Number(m[2]), r2=Number(m[3]); return P*(1+r1/100)*(1+r2/100)-P; } }
  if((s.includes('difference between compound and simple interest') || s.includes('compound interest exceed')) && s.includes('3 years')){ const p=n[0], r=Number(stem.match(/([\d.]+)%/)[1]); return p*Math.pow(r/100,2)*(300+r)/100; }
  if(s.includes('difference between compound and simple interest') || s.includes('how much more compound interest')){ const p=n[0], r=Number(stem.match(/([\d.]+)%/)[1]); return p*(r/100)**2; }
  if(s.includes('two parts') || s.includes('lent in two parts')){ const total=n[0], r1=n[1], r2=n[2], interest=n[3]; return (interest*100 - total*r2)/(r1-r2); }
  if(s.includes('amounts to') && s.includes('end of')){ const a1=n[0], a2=n[1]; const r=(a2-a1)/a1*100; return s.includes('principal') ? a1*100/(100+r) : r; }
  if(s.includes('quarterly')){ const p=n[0], r=Number(stem.match(/([\d.]+)%/)[1]); return p*Math.pow(1+r/400,4)-p; }
  if(s.includes('compound interest') && s.includes('find the principal')){ const a=n[0], r=Number(stem.match(/([\d.]+)%/)[1]); const t=s.includes('3 years')?3:2; return a/Math.pow(1+r/100,t); }
  if(s.includes('compound interest') && s.includes('find the time')){ const p=n[0], a=n[1], r=Number(stem.match(/([\d.]+)%/)[1]); return Math.round(Math.log(a/p)/Math.log(1+r/100)); }
  if(s.includes('then at') && s.includes('simple interest')){ const p=n[0], r1=n[1], t1=n[2], r2=n[3], t2=n[4]; return p*r1*t1/100 + p*r2*t2/100; }
  if(s.includes('more interest')){ const extra=n[0], t=n[1], r1=n[2], r2=n[3]; return extra*100/((r1-r2)*t); }
  if(s.includes('amounts to') && s.includes('simple interest') && s.includes('principal')){ const a1=n[0], t1=n[1], a2=n[2], t2=n[3]; const yearly=(a2-a1)/(t2-t1); return a1-yearly*t1; }
  if(s.includes('months') && s.includes('simple interest') && s.includes('principal')){ const r=n[0], mo=n[1], si=n[2]; return si*100*12/(r*mo); }
  if(s.includes('months') && s.includes('simple interest')){ const p=n[0], r=n[1], mo=n[2]; return p*r*(mo/12)/100; }
  if(s.includes('compounded half-yearly') && s.includes('amount')){ const p=n[0], r=n[1], t=n[2]; return p*Math.pow(1+r/200,2*t); }
  if(s.includes('compounded half-yearly')){ const p=n[0], r=n[1], t=n[2]; return p*Math.pow(1+r/200, 2*t) - p; }
  if(s.includes('compound interest') && s.includes('amount')){ const p=n[0], r=n[1], t=n[2]; return p*Math.pow(1+r/100, t); }
  if(s.includes('compound interest')){ const p=n[0], r=n[1], t=n[2]; return p*Math.pow(1+r/100, t) - p; }
  if(s.includes('double itself')){ const r=Number(stem.match(/([\d.]+)%/)[1]); return 100/r; }
  if((s.includes('triples itself') || s.includes('three times itself')) && s.includes('rate')){ return 200/n[0]; }
  if(s.includes('lends') && s.includes('total interest')){ const a=n[0], r1=n[1], b=n[2], r2=n[3], t=n[4]||1; return a*r1*t/100 + b*r2*t/100; }
  if(s.includes('doubles') && s.includes('rate')){ return 100/n[0]; }
  if(s.includes('triple') && s.includes('time')){ return 200/n[0]; }
  if(s.includes('simple interest') && s.includes('find the rate')){ const m=stem.match(/on Rs\. ([\d,]+) for ([\d.]+) years is Rs\. ([\d,]+)/i); const p=Number(m[1].replace(/,/g,'')), t=Number(m[2]), si=Number(m[3].replace(/,/g,'')); return si*100/(p*t); }
  if(s.includes('simple interest') && s.includes('find the principal')){ const m=stem.match(/at ([\d.]+)% per annum for ([\d.]+) years is Rs\. ([\d,]+)/i); const r=Number(m[1]), t=Number(m[2]), si=Number(m[3].replace(/,/g,'')); return si*100/(r*t); }
  if(s.includes('simple interest') && s.includes('find the time')){ const m=stem.match(/on Rs\. ([\d,]+) at ([\d.]+)% .*? is Rs\. ([\d,]+)/i); if(m){ const p=Number(m[1].replace(/,/g,'')), r=Number(m[2]), si=Number(m[3].replace(/,/g,'')); return si*100/(p*r); } const p=n[0], si=n[1], r=n[2]; return si*100/(p*r); }
  if(s.includes('simple interest') && s.includes('amount')){ const p=n[0], r=n[1], t=n[2]; return p + p*r*t/100; }
  if(s.includes('simple interest')){ const p=n[0], r=n[1], t=n[2]; return p*r*t/100; }
  throw new Error('Interest solver: unrecognised stem: '+stem);
}
function solveAverage(stem){
  const n = nums(stem); const s = stem.toLowerCase(); let m;
  // paper-style DI table averages
  if(s.includes('table shows')){
    const {cars, mf} = parseDiTable(stem);
    if(/average number of scooters sold by all the companies/i.test(stem)){ const v=Object.values(cars); return v.reduce((a,c)=>a+c.scooters,0)/v.length; }
    if(/average number of cars sold by all the companies/i.test(stem)){ const v=Object.values(cars); return v.reduce((a,c)=>a+c.cars,0)/v.length; }
    if(m = stem.match(/average number of males in companies ([A-D]), ([A-D]) and ([A-D])/i)) return (mf[m[1]].males+mf[m[2]].males+mf[m[3]].males)/3;
    if(m = stem.match(/average number of females in companies ([A-D]), ([A-D]) and ([A-D])/i)) return (mf[m[1]].females+mf[m[2]].females+mf[m[3]].females)/3;
    throw new Error('Average DI solver: query not parsed');
  }
  // ages ratio (paper style)
  if(m = stem.match(/present ages of A and B are in the ratio (\d+) : (\d+).*?(\d+) years ago, the ratio of their ages was (\d+) : (\d+)/i)){
    const a=Number(m[1]), b=Number(m[2]), y=Number(m[3]), c=Number(m[4]), d=Number(m[5]);
    const k = y*(d-c)/(a*d-b*c);
    if(/present age of A/i.test(stem)) return a*k;
    if(/present age of B/i.test(stem)) return b*k;
    if(/sum of their present ages/i.test(stem)) return (a+b)*k;
    throw new Error('Ages solver: query not parsed');
  }
  // mixture (paper style)
  if(m = stem.match(/(\d+)-litre mixture contains milk and water\. The quantity of milk is (\d+) litres more than that of water\. Find the quantity of milk/i)) return (Number(m[1])+Number(m[2]))/2;
  if(m = stem.match(/(\d+)-litre mixture contains milk and water in the ratio (\d+) : (\d+)\. How many litres of water should be added/i)){
    const T=Number(m[1]), r=Number(m[2]), q=Number(m[3]); const milk=T*r/(r+q), water=T*q/(r+q); return milk-water;
  }
  if(m = stem.match(/average of three consecutive even numbers is (\d+)\. Find the average of the second largest and the largest/i)) return Number(m[1])+3;
  if(s.includes('replaced by')){ const c=n[0], avg=n[1], old=n[2], nw=n[3]; return (c*avg-old+nw)/c; }
  if(s.includes('leaves and a new student')){ const c=n[0], avg=n[1], x=n[2], y=n[3]; return avg+(y-x)/c; }
  if(s.includes('youngest child')){ const c=n[0], avg=n[1], child=n[2]; return (c*avg-c*child)/(c-1); }
  if(s.includes('joins') && s.includes('new average')){ const c=n[0], avg=n[1], w=n[2]; return (c*avg+w)/(c+1); }
  if(s.includes('leaves') && s.includes('new average')){ const c=n[0], avg=n[1], w=n[2]; return (c*avg-w)/(c-1); }
  if(s.includes('innings') && s.includes('new average')){ const c=n[0], avg=n[1], sc=n[2]; return (c*avg+sc)/(c+1); }
  if(s.includes('joins') && s.includes('average becomes')){ const c=n[0], avg=n[1], newAvg=n[2]; return newAvg*(c+1)-c*avg; }
  if(s.includes('leaves') && s.includes('average becomes')){ const c=n[0], avg=n[1], newAvg=n[2]; return c*avg-newAvg*(c-1); }
  if(s.includes('first') && s.includes('natural numbers')){ return (n[0]+1)/2; }
  if(s.includes('first') && s.includes('odd numbers')){ return n[0]; }
  if(s.includes('first') && s.includes('even numbers')){ return n[0]+1; }
  if(s.includes('multiples of')){ const m=stem.match(/first (\d+) multiples of (\d+)/i); const cnt=Number(m[1]), k=Number(m[2]); return k*(cnt+1)/2; }
  if((s.includes('combined average') || (s.includes('average of') && s.includes('students is') && s.includes('another'))) && !s.includes('how many students')){ const c1=n[0], a1=n[1], c2=n[2], a2=n[3]; return (c1*a1+c2*a2)/(c1+c2); }
  if(s.includes('boys') && s.includes('girls') && s.includes('how many girls')){ const total=n[0], avgAll=n[1], b=n[2], avgB=n[3], avgG=n[4]; const g=total-b; return g; }
  if(s.includes('innings') && s.includes('raise')){ const inn=n[0], avg=n[1], target=n[2]; return s.includes('next two innings') ? target*(inn+2)-avg*inn : target*(inn+1)-avg*inn; }
  if(s.includes('wrongly') || s.includes('misread')){ const c=n[0], avg=n[1], wrong=n[2], correct=n[3]; return s.includes('correct sum') ? c*avg-wrong+correct : (c*avg-wrong+correct)/c; }
  if(s.includes('middle number') || s.includes('third number')){ const cnt=n[0], avg=n[1], firstSum=n[2], lastSum=n[3]; return firstSum+lastSum-cnt*avg; }
  if(/numbers from (\d+) to (\d+)/.test(s)){ const m=s.match(/numbers from (\d+) to (\d+)/); return (Number(m[1])+Number(m[2]))/2; }
  if(s.includes('ratio') && s.includes('largest')){ const r1=n[0], r2=n[1], r3=n[2], avg=n[3]; const x=avg*3/(r1+r2+r3); return Math.max(r1,r2,r3)*x; }
  if(s.includes('wrongly') && s.includes('correct sum')){ const c=n[0], avg=n[1], wrong=n[2], correct=n[3]; return c*avg-wrong+correct; }
  if(s.includes('prime numbers')){ const cnt=n[0]; const primes=[2,3,5,7,11,13,17,19,23,29]; return primes.slice(0,cnt).reduce((x,y)=>x+y,0)/cnt; }
  if(s.includes('next two innings')){ const inn=n[0], avg=n[1], target=n[2]; return target*(inn+2)-avg*inn; }
  if(s.includes('cubes of the first')){ const cnt=n[0]; return (cnt+1)*(cnt+1)/4; }
  if(s.includes('three classes')){ const c1=n[0], c2=n[1], c3=n[2], a1=n[3], a2=n[4], a3=n[5]; return (c1*a1+c2*a2+c3*a3)/(c1+c2+c3); }
  if(s.includes('covers') && s.includes('average speed')){ const d1=n[0], t1=n[1], d2=n[2], t2=n[3]; return (d1+d2)/(t1+t2); }
  if(s.includes('average of three numbers')){ const avg=n[0], a=n[1], b=n[2]; return avg*3-a-b; }
  if(s.includes('divisible by')){ const m=s.match(/divisible by (\d+) from 1 to (\d+)/); const k=+m[1], N=+m[2]; const cnt=N/k; return k*(cnt+1)/2; }
  if(s.includes('weighted average')){ const m1=n[0], m2=n[1], m3=n[2], w1=n[3], w2=n[4]; return (m1*w1+m2*w2+m3)/(w1+w2+1); }
  if(s.includes('find the sum of the numbers')){ const c=n[0], avg=n[1]; return c*avg; }
  if(s.includes('two students scoring')){ const c=n[0], avg=n[1], x1=n[2], x2=n[3], y1=n[4], y2=n[5]; return avg+((y1+y2)-(x1+x2))/c; }
  if(s.includes('father and his son')){ const avg=n[0], father=n[1]; return 2*avg-father; }
  if(s.includes('baby') || s.includes('child is born')){ const c=n[0], avg=n[1], newAvg=n[2]; return newAvg*(c+1)-c*avg; }
  if(s.includes('average speed') && s.includes('equal distances')){ const a=n[0], b=n[1]; return 2*a*b/(a+b); }
  if(s.includes('missing number') || /find the (fifth|sixth|last)/.test(s)){ const m=stem.match(/average of (\d+) numbers is ([\d.]+)/i); const cnt=Number(m[1]), avg=Number(m[2]); const given=nums(stem.split(/numbers are/i)[1]||''); return avg*cnt-given.reduce((x,y)=>x+y,0); }
  if(s.includes('squares of the first')){ const cnt=n[0]; return (cnt+1)*(2*cnt+1)/6; }
  if(s.includes('combined average') && s.includes('how many students')){ const c1=n[0], a1=n[1], a2=n[2], combined=n[3]; return c1*(combined-a1)/(a2-combined); }
  if(s.includes('average age') && s.includes('after') && s.includes('years')){ const avg=n[1], yrs=n[2]; return avg+yrs; }
  if(s.includes('find the average')){ return n.reduce((x,y)=>x+y,0)/n.length; }
  throw new Error('Average solver: unrecognised stem: '+stem);
}
function solveTimeDistance(stem){
  const n = nums(stem); const s = stem.toLowerCase();
  { const m = stem.match(/train ([\d.]+) m long crosses a pole in ([\d.]+) seconds\. Find the time taken by the train to cross a platform ([\d.]+) m long/i);
    if(m){ const len=Number(m[1]), tPole=Number(m[2]), plat=Number(m[3]); return (len+plat)/(len/tPole); } }
  { const m = stem.match(/boat travels ([\d.]+) km downstream in ([\d.]+) hours and returns upstream in ([\d.]+) hours\. Find the speed of the (stream|boat)/i);
    if(m){ const d=Number(m[1]), tD=Number(m[2]), tU=Number(m[3]); return m[4].toLowerCase()==='stream' ? (d/tD-d/tU)/2 : (d/tD+d/tU)/2; } }
  if(s.includes('towards each other') && s.includes('distance from')){ const d=n[0], a=n[1], b=n[2]; return s.includes('station b') ? d*b/(a+b) : d*a/(a+b); }
  if(s.includes('towards each other')){ const d=n[0], a=n[1], b=n[2]; return s.includes('how many hours') ? d/(a+b) : d/(a+b)*60; }
  if(s.includes('chases') && s.includes('how far')){ const vf=n[0], vs=n[1], gap=n[2]; return gap*vf/(vf-vs); }
  if(s.includes('cross the man')){ const len=n[0], speed=n[1], man=n[2]; const rel = s.includes('same direction')? speed-man : speed+man; return len/(rel*5/18); }
  if(s.includes('covers') && s.includes('speed in m/s')){ const d=n[0], t=n[1]; return d/t*5/18; }
  if(s.includes('overtake') || s.includes('same direction')){ const m=stem.match(/at ([\d.]+) km\/h is ([\d.]+) km behind[^.]*at ([\d.]+) km\/h/i); if(m){ const a=Number(m[1]), gap=Number(m[2]), b=Number(m[3]); return s.includes('how many hours') ? gap/(a-b) : gap/(a-b)*60; } }
  if(s.includes('cross') && s.includes('platform')){ if(s.includes('length of the platform')){ const len=n[0], speed=n[1], time=n[2]; return speed*5/18*time-len; } if(s.includes('speed of the train in km/h')){ const len=n[0], plat=n[1], time=n[2]; return (len+plat)/time*18/5; } if(s.includes('length of the train')){ const speed=n[0], plat=n[1], time=n[2]; return speed*5/18*time-plat; } const mm=stem.match(/train ([\d.]+) m long runs at ([\d.]+) km\/h.*?platform ([\d.]+) m/i); if(mm) return (Number(mm[1])+Number(mm[3]))/(Number(mm[2])*5/18); const len=n[0], plat=n[1], speed=n[2]; return (len+plat)/(speed*5/18); }
  if(s.includes('cross') && s.includes('pole')){ if(s.includes('length of the platform')){ const tPole=n[0], tPlat=n[1], speed=n[2]; return speed*5/18*(tPlat-tPole); } if(s.includes('speed of the train in km/h')){ const len=n[0], time=n[1]; return len/time*18/5; } const len=n[0], speed=n[1]; return len/(speed*5/18); }
  if(s.includes('cross') && s.includes('walking')){ if(s.includes('speed of the man')){ const len=n[0], speed=n[1], time=n[2]; return len/time*18/5-speed; } if(s.includes('length of the train')){ const speed=n[0], man=n[1], time=n[2]; const rel = s.includes('same direction')? speed-man : speed+man; return rel*5/18*time; } const len=n[0], speed=n[1], man=n[2]; const rel = s.includes('same direction')? speed-man : speed+man; return len/(rel*5/18); }
  if(s.includes('two trains') && s.includes('cross')){ if(s.includes('speed of the other train')){ const l1=n[0], l2=n[1], time=n[2], v1=n[3]; return (l1+l2)/time*18/5-v1; } if(s.includes('length of the other train')){ const a=n[0], b=n[1], time=n[2], l1=n[3]; return (a+b)*5/18*time-l1; } const l1=n[0], l2=n[1], a=n[2], b=n[3]; return s.includes('same direction') ? (l1+l2)/((a-b)*5/18) : (l1+l2)/((a+b)*5/18); }
  if(s.includes('downstream') && s.includes('upstream') && s.includes('speed of the stream')){ if(s.includes('hours to travel')){ const tDown=n[0], d=n[1], tUp=n[2]; return (d/tDown-d/tUp)/2; } return (n[0]-n[1])/2; }
  if(s.includes('downstream') && s.includes('upstream') && s.includes('speed of the boat')){ if(s.includes('hours to travel')){ const tDown=n[0], d=n[1], tUp=n[2]; return (d/tDown+d/tUp)/2; } return (n[0]+n[1])/2; }
  if(s.includes('upstream') && (s.includes('time') || s.includes('how many hours'))){ const m=stem.match(/still water is ([\d.]+) km\/h travels ([\d.]+) km upstream[^.]*at ([\d.]+) km\/h/i); if(m) return Number(m[2])/(Number(m[1])-Number(m[3])); const boat=n[0], d=n[1], stream=n[2]; return d/(boat-stream); }
  if(s.includes('downstream') && s.includes('time') && !s.includes('returns to the starting point')){ const d=n[0], boat=n[1], stream=n[2]; return d/(boat+stream); }
  if(s.includes('ratio') && s.includes('hours more') || s.includes('takes') && s.includes('hours more')){ const a=n[0], b=n[1], diff=n[2]; /* speeds a,b km/h; slower takes diff h more */ return diff/(1/Math.min(a,b)-1/Math.max(a,b)); }
  if((s.includes('late by') || s.includes('minutes late')) && (s.includes('early by') || s.includes('minutes early'))){ const a=n[0], late=n[1], b=n[2], early=n[3]; const d=(late+early)/60/(1/a-1/b); return s.includes('usual time') ? d/a-late/60 : d; }
  if(s.includes('circular track') && s.includes('opposite')){ const c=n[0], a=n[1], b=n[2]; return c/(a+b)*60; }
  if(s.includes('circular track')){ const c=n[0], a=n[1], b=n[2]; return c/Math.abs(a-b)*60; }
  if(s.includes('thief') || s.includes('police')){ if(s.includes('thief run before')){ const vt=n[0], gap=n[1], vp=n[2]; return vt*(gap/1000)/(vp-vt); } if(s.includes('how far')){ const vt=n[0], gap=n[1], vp=n[2]; return vp*(gap/1000)/(vp-vt); } const gap=n[0], t=n[1], p=n[2]; return (gap/1000)/(p-t)*60; }
  if(s.includes('m/s') || s.includes('metres per second')){ const speed=n[0], t=n[1]; return speed*5/18*t; }
  if(s.includes('round trip') || s.includes('return journey')){ const d=n[0], a=n[1], b=n[2]; return s.includes('average speed') ? 2*a*b/(a+b) : d/a+d/b; }
  if(s.includes('find the distance') && !s.includes('walks to his office')){ return n[0]*n[1]; }
  if(s.includes('find the time')){ return n[0]/n[1]; }
  if(s.includes('cross') && s.includes('bridge')){ const len=n[0], v=n[1], bridge=n[2]; return (len+bridge)/(v*5/18); }
  if(s.includes('downstream') && s.includes('how many hours')){ const boat=n[0], d=n[1], stream=n[2]; return d/(boat+stream); }
  if(s.includes('ratio of their speeds')){ const d=n[0], diff=n[1], r1=n[2], r2=n[3]; const x=d*(1/r2-1/r1)/diff; return r2*x; }
  if(s.includes('average speed for the whole journey') && s.includes('then')){ const d1=n[0], v1=n[1], d2=n[2], v2=n[3]; return (d1+d2)/(d1/v1+d2/v2); }
  if(s.includes('catch up')){ const vf=n[0], gap=n[1], vs=n[2]; return gap/(vf-vs); }
  if(s.includes('two trains') && s.includes('same direction') && s.includes('cross')){ const l1=n[0], l2=n[1], v1=n[2], v2=n[3]; return (l1+l2)/((v1-v2)*5/18); }
  if(s.includes('returns to the starting point') && s.includes('stream')){ const boat=n[0], d=n[1], stream=n[2]; return d/(boat+stream)+d/(boat-stream); }
  if(s.includes('uniform speed') && s.includes('how much distance')){ return n[0]*n[1]; }
  if(s.includes('distance from station b')){ const d=n[0], v1=n[1], v2=n[2]; return d*v2/(v1+v2); }
  if(s.includes('circular track') && s.includes('same direction')){ const c=n[0], v1=n[1], v2=n[2]; return c/(v1-v2)*60; }
  if(s.includes('policeman') && s.includes('how far')){ const vt=n[0], gap=n[1], vp=n[2]; return vp*(gap/1000)/(vp-vt); }
  if(s.includes('covers a distance of') && s.includes('find its speed')){ return n[0]/n[1]; }
  if(s.includes('how many hours will a bus')){ const v=n[0], d=n[1]; return d/v; }
  if(s.includes('crosses a platform') && s.includes('length of the train')){ const v=n[0], plat=n[1], time=n[2]; return v*5/18*time-plat; }
  if(s.includes('speed of the stream') && s.includes('hours to travel')){ const tDown=n[0], d=n[1], tUp=n[2]; return (d/tDown-d/tUp)/2; }
  if(s.includes('crosses a platform') && s.includes('speed of the train in km/h')){ const len=n[0], plat=n[1], time=n[2]; return (len+plat)/time*18/5; }
  if(s.includes('opposite directions') && s.includes('distance between them after')){ const v1=n[0], v2=n[1], time=n[2]; return (v1+v2)*time; }
  if(s.includes('walks to his office')){ const v1=n[0], v2=n[1], save=n[2]; return save/(1/v1-1/v2); }
  if(s.includes('travels downstream for') && s.includes('how much distance')){ const boat=n[0], time=n[1], stream=n[2]; return (boat+stream)*time; }
  if(s.includes('cross each other') && s.includes('length of the other train')){ const v1=n[0], v2=n[1], time=n[2], l1=n[3]; return (v1+v2)*5/18*time-l1; }
  if(s.includes('usual time taken')){ const v1=n[0], late=n[1], v2=n[2], early=n[3]; const d=(late+early)/60/(1/v1-1/v2); return d/v1-late/60; }
  if(s.includes('crosses a man walking') && s.includes('length of the train')){ const v=n[0], u=n[1], time=n[2]; return (v-u)*5/18*time; }
  if(s.includes('same direction') && s.includes('distance between them after')){ const v1=n[0], v2=n[1], time=n[2]; return (v1-v2)*time; }
  if(s.includes('crosses a pole in')){ const len=n[0], time=n[1]; return len/time*18/5; }
  if(s.includes('meet after') && s.includes('distance between the two stations')){ const v1=n[0], v2=n[1], time=n[2]; return (v1+v2)*time; }
  if(s.includes('travels upstream for') && s.includes('how much distance')){ const boat=n[0], time=n[1], stream=n[2]; return (boat-stream)*time; }
  if(s.includes('speed of the boat in still water') && s.includes('hours to travel')){ const tDown=n[0], d=n[1], tUp=n[2]; return (d/tDown+d/tUp)/2; }
  if(s.includes('thief run before he is caught')){ const vt=n[0], gap=n[1], vp=n[2]; return vt*(gap/1000)/(vp-vt); }
  if(s.includes('crosses a tunnel')){ const len=n[0], v=n[1], time=n[2]; return v*5/18*time-len; }
  if(s.includes('second train starts')){ const d=n[0], v1=n[1], v2=n[2], delay=n[3]; return delay+(d-v1*delay)/(v1+v2); }
  if(s.includes('return upstream over the same distance')){ const boat=n[0], tDown=n[1], tUp=n[2], stream=n[3]; return (boat+stream)*tDown; }
  if(s.includes('two poles')){ const len=n[0], v=n[1], gap=n[2]; return (len+gap)/(v*5/18); }
  if(s.includes('ratio of their speeds') && s.includes('find the distance')){ const diff=n[0], r1=n[1], r2=n[2], fast=n[3]; const slow=fast*r2/r1; return diff/(1/slow-1/fast); }
  if(s.includes('half of a') && s.includes('total time')){ const d=n[0], v1=n[1], v2=n[2]; return (d/2)/v1+(d/2)/v2; }
  if(s.includes('crosses a pole in') && s.includes('length of the platform')){ const tPole=n[0], tPlat=n[1], v=n[2]; return v*5/18*(tPlat-tPole); }
  if(s.includes('one hour later, another train')){ const v2=n[0], v1=n[1]; return 1+v2/(v1-v2); }
  if(s.includes('covers') && s.includes('downstream in') && s.includes('speed of the stream')){ const boat=n[0], d=n[1], time=n[2]; return d/time-boat; }
  if(s.includes('crosses a platform in') && s.includes('length of the platform')){ const len=n[0], v=n[1], time=n[2]; return v*5/18*time-len; }
  if(s.includes('speed of the other train')){ const l1=n[0], l2=n[1], time=n[2], v1=n[3]; return (l1+l2)/time*18/5-v1; }
  if(s.includes('return upstream') && s.includes('how many hours')){ const boat=n[0], tDown=n[1], d=n[2], stream=n[3]; return d/(boat-stream); }
  if(s.includes('total distance travelled')){ const v1=n[0], t1=n[1], v2=n[2], t2=n[3]; return v1*t1+v2*t2; }
  if(s.includes('speed of the man')){ const len=n[0], v=n[1], time=n[2]; return len/time*18/5-v; }
  if(s.includes('km apart') && s.includes('after how many hours')){ const v1=n[0], v2=n[1], d=n[2]; return d/(v1-v2); }
  if(s.includes('usual speed')){ const v1=n[0], late=n[1], v2=n[2], early=n[3]; const d=(late+early)/60/(1/v1-1/v2); const usualTime=d/v1-late/60; return d/usualTime; }
  if(s.includes('km from station a') && s.includes('after how many hours')){ const d=n[0], v1=n[1], v2=n[2], fromA=n[3]; return fromA/v1; }
  if(s.includes('find the speed')){ return n[0]/n[1]; }
  throw new Error('Time & Distance solver: unrecognised stem: '+stem);
}

/* ---------- Reasoning solvers ---------- */
function shiftWord(w,k){ return [...w].map(c=>String.fromCharCode(65+((c.charCodeAt(0)-65+k)%26+26)%26)).join(''); }
function oppositeWord(w){ return [...w].map(c=>String.fromCharCode(90-(c.charCodeAt(0)-65))).join(''); }
function solveCoding(stem){
  const s = stem; let m;
  // word-coding sentences (paper style): 'A B C' is coded as 'x y z' ... phrase/word/pair queries
  if(s.includes('is coded as')){
    const pairs = [...s.matchAll(/'([^']+)' is coded as '([^']+)'/g)].map(x=>[x[1].split(' '), x[2].split(' ')]);
    if(pairs.length>=2){
      const map = {}; const usedCodes = new Set();
      let progress = true;
      while(progress){
        progress = false;
        for(const [words,codes] of pairs){
          for(const w of words){
            if(map[w]) continue;
            const cands = codes.filter(c=> !usedCodes.has(c) && pairs.every(([ws,cs])=> ws.includes(w) ? cs.includes(c) : !cs.includes(c)));
            if(cands.length===1){ map[w]=cands[0]; usedCodes.add(cands[0]); progress = true; }
          }
        }
      }
      const rev = {}; for(const [w,c] of Object.entries(map)) rev[c]=w;
      let q;
      if(q = s.match(/What is the code for '([^']+)'/)){
        const ws = q[1].split(' ');
        if(ws.some(w=>!map[w])) throw new Error('Coding solver: phrase code not uniquely determined');
        return { unorderedTokens: ws.map(w=>map[w]) };
      }
      if(q = s.match(/Which word is coded as '([^']+)'/)){
        if(!rev[q[1]]) throw new Error('Coding solver: code word not uniquely determined');
        return rev[q[1]];
      }
      if(q = s.match(/Which pair of words is coded as '([^']+)'/)){
        const cs = q[1].split(' ');
        if(cs.some(c=>!rev[c])) throw new Error('Coding solver: pair not uniquely determined');
        return { unorderedTokens: cs.map(c=>rev[c]) };
      }
    }
  }
  if(m = s.match(/positions of the letters \(A=1[^)]*\)[^.]*sum[^.]*word ([A-Z]+)/i) || s.match(/sum of the letter positions[^.]*word ([A-Z]+)/i)){
    return String([...m[1]].reduce((a,c)=>a+(c.charCodeAt(0)-64),0));
  }
  if(m = s.match(/vowels are shifted (\d+) places? forward and consonants (\d+) places? backward.*?code for ([A-Z]+)/i)){
    const vf=Number(m[1]), cb=Number(m[2]);
    return [...m[3]].map(c=> 'AEIOU'.includes(c)? shiftWord(c,vf): shiftWord(c,-cb)).join('');
  }
  if(m = s.match(/first and last letters are interchanged and each letter is shifted (\d+) places? forward.*?code for ([A-Z]+)/i)){
    const w=m[2]; const swapped = w[w.length-1]+w.slice(1,-1)+w[0]; return shiftWord(swapped, Number(m[1]));
  }
  if(m = s.match(/alternate letters are shifted (\d+) places? forward and (\d+) places? backward.*?code for ([A-Z]+)/i)){
    const a=Number(m[1]), b=Number(m[2]); return [...m[3]].map((c,i)=> shiftWord(c, i%2===0?a:-b)).join('');
  }
  if(m = s.match(/opposite letter.*?decode the code ([A-Z]+)/i)) return oppositeWord(m[1]);
  if(m = s.match(/opposite letter.*?code for ([A-Z]+)/i)) return oppositeWord(m[1]);
  if(m = s.match(/reverse the word and shift (?:each|every) letter (\d+) places? forward.*?code for ([A-Z]+)/i)) return shiftWord([...m[2]].reverse().join(''), Number(m[1]));
  if(m = s.match(/shifted (\d+) places? forward.*?decode the code ([A-Z]+)/i)) return shiftWord(m[2], -Number(m[1]));
  if(m = s.match(/shifted (\d+) places? backward.*?decode the code ([A-Z]+)/i)) return shiftWord(m[2], Number(m[1]));
  if(m = s.match(/shifted (\d+) places? forward.*?code for ([A-Z]+)/i)) return shiftWord(m[2], Number(m[1]));
  if(m = s.match(/shifted (\d+) places? backward.*?code for ([A-Z]+)/i)) return shiftWord(m[2], -Number(m[1]));
  if(m = s.match(/letters are reversed.*?code for ([A-Z]+)/i)) return [...m[1]].reverse().join('');
  throw new Error('Coding solver: unrecognised stem: '+stem);
}
const DIRS8 = ['North','North-East','East','South-East','South','South-West','West','North-West'];
function dirName(dx,dy){
  if(dx===0 && dy===0) return 'At the starting point';
  if(dx===0) return dy>0?'North':'South';
  if(dy===0) return dx>0?'East':'West';
  return (dy>0?'North':'South')+'-'+(dx>0?'East':'West');
}
function solveDirection(stem){
  const s = stem; const low = s.toLowerCase();
  // shadow
  if(low.includes('shadow')){
    const morning = low.includes('morning') || low.includes('sunrise');
    const shadowDir = morning ? 'West' : 'East'; // sun in east (morning) -> shadow west; evening sun west -> shadow east
    if(low.includes('direction of') && low.includes('shadow') && !low.includes('facing')) return shadowDir;
    // person facing F, shadow falls to their left/right -> deduce facing
    const m = s.match(/shadow[^.]*falls to (?:his|her|the person'?s) (left|right)/i);
    const facingM = s.match(/facing (north|south|east|west)/i);
    if(m && !facingM){
      // shadow absolute direction known; left of facing = shadowDir -> facing = rotate shadowDir by +90 (left is -90 from facing... facing F, left hand points F-90)
      const idx = DIRS8.indexOf(shadowDir);
      const facingIdx = m[1].toLowerCase()==='left' ? (idx+2)%8 : (idx+6)%8;
      return DIRS8[facingIdx];
    }
    if(facingM && (m || low.includes('which side'))){
      const f = DIRS8.indexOf(facingM[1][0].toUpperCase()+facingM[1].slice(1).toLowerCase());
      const rel = ((DIRS8.indexOf(shadowDir)-f)%8+8)%8;
      return rel===2?'Right':rel===6?'Left':rel===0?'In front':'Behind';
    }
    return shadowDir;
  }
  // coded directions: north is called east etc.
  if(low.includes('is called')){
    const map = {}; for(const m of s.matchAll(/(north|south|east|west) is called (north|south|east|west)/gi)) map[m[1].toLowerCase()]=m[2].toLowerCase();
    const walk = s.match(/coded direction "(north|south|east|west)"|walks? towards the (north|south|east|west)/i);
    const label = (walk?.[1] || walk?.[2])?.toLowerCase();
    const actual = Object.keys(map).filter(dir=>map[dir]===label);
    if(Object.keys(map).length===4 && new Set(Object.values(map)).size===4 && actual.length===1)
      return actual[0][0].toUpperCase()+actual[0].slice(1);
    throw new Error('Direction solver: coded stem not parsed');
  }
  // Grid relations must state distances; a cardinal relation alone does not imply a unit step.
  if(/\b[A-Z] is (?:\d+(?:\.\d+)? km )?(?:north|south|east|west) of [A-Z]\b/.test(s)){
    const vec={north:[0,1],south:[0,-1],east:[1,0],west:[-1,0]};
    const rel=[...s.matchAll(/\b([A-Z]) is (?:(\d+(?:\.\d+)?) km )?(north|south|east|west) of ([A-Z])\b/g)];
    if(rel.some(m=>!m[2]||Number(m[2])<=0)) throw new Error('Direction grid: positive distances must be stated');
    const q=s.match(/direction of ([A-Z]) (?:from|with respect to) ([A-Z])/i)||s.match(/direction is ([A-Z]) from ([A-Z])/i);
    if(!q) throw new Error('Direction grid: query not parsed');
    const pos={[q[2]]:[0,0]};
    for(let i=0;i<rel.length;i++){
      for(const [,x,len,dir,y] of rel){
        const [dx,dy]=vec[dir].map(v=>v*Number(len));
        if(pos[x]&&pos[y]){
          if(!close(pos[x][0]-pos[y][0],dx)||!close(pos[x][1]-pos[y][1],dy)) throw new Error('Direction grid: inconsistent clues');
        }else if(pos[y]) pos[x]=[pos[y][0]+dx,pos[y][1]+dy];
        else if(pos[x]) pos[y]=[pos[x][0]-dx,pos[x][1]-dy];
      }
    }
    if(!pos[q[1]]) throw new Error('Direction grid: points not connected');
    return dirName(...pos[q[1]]);
  }
  // Relative displacement of two walkers is unique only with an explicit common origin.
  const twoM = s.match(/In which direction is ([A-Z]) from ([A-Z])\?/);
  if(twoM && (s.match(/walks/g)||[]).length>=2){
    const start = s.match(/^([A-Z]) and ([A-Z]) start from the same point\./);
    if(!start || twoM[1]===twoM[2] || ![twoM[1],twoM[2]].every(who=>start.slice(1).includes(who)))
      throw new Error('Direction solver: both movers must explicitly start from the same point');
    const sim=(who)=>{
      const seg = s.split(new RegExp('\\b'+who+' walks'))[1]; if(!seg) throw new Error('Direction solver: mover segment missing');
      const part = seg.split(/\b[A-Z] walks/)[0];
      let px=0, py=0; const vec={north:[0,1],south:[0,-1],east:[1,0],west:[-1,0]};
      for(const mm of part.matchAll(/(\d+(?:\.\d+)?) km (north|south|east|west)/g)){ px+=vec[mm[2]][0]*Number(mm[1]); py+=vec[mm[2]][1]*Number(mm[1]); }
      return [px,py];
    };
    const [ax,ay]=sim(twoM[2]); const [bx,by]=sim(twoM[1]);
    if(low.includes('how far') || low.includes('distance')) return dirName(bx-ax,by-ay)+', '+fmt(Math.hypot(bx-ax,by-ay))+' km';
    return dirName(bx-ax,by-ay);
  }
  // movement simulation (absolute directions and turns)
  let x=0,y=0; let facing = 0; // DIRS8 index, start north
  const startM = s.match(/facing (north|south|east|west)/i);
  if(startM) facing = DIRS8.indexOf(startM[1][0].toUpperCase()+startM[1].slice(1).toLowerCase());
  const stepVec = [[0,1],[1,1],[1,0],[1,-1],[0,-1],[-1,-1],[-1,0],[-1,1]];
  const events = [...s.matchAll(/(\d+(?:\.\d+)?) km (north|south|east|west)|turns? (left|right)|walks? (\d+(?:\.\d+)?) km (?:straight|forward)/gi)];
  if(events.length===0) throw new Error('Direction solver: no movement parsed: '+stem);
  for(const ev of events){
    if(ev[1]){ const d=Number(ev[1]); const di=DIRS8.indexOf(ev[2][0].toUpperCase()+ev[2].slice(1).toLowerCase()); x+=stepVec[di][0]*d; y+=stepVec[di][1]*d; facing=di; }
    else if(ev[3]){ facing = (facing + (ev[3].toLowerCase()==='right'?2:6))%8; }
    else if(ev[4]){ const d=Number(ev[4]); x+=stepVec[facing][0]*d; y+=stepVec[facing][1]*d; }
  }
  const dist = Math.hypot(x,y);
  if(/direction is (?:he|she|the person) facing now/.test(low) || low.includes('facing now')) return DIRS8[facing];
  if(low.includes('return to the starting point') || low.includes('reach the starting point')) return dirName(-x,-y)+', '+fmt(dist)+' km';
  if(low.includes('direction') && (low.includes('how far') || low.includes('distance'))) return dirName(x,y)+', '+fmt(dist)+' km';
  if(low.includes('how far') || low.includes('distance from the starting point') || low.includes('shortest distance')) return fmt(dist)+' km';
  if(low.includes('which direction')) return dirName(x,y);
  return dirName(x,y)+', '+fmt(dist)+' km';
}
/* Blood relation: compose possessive chains with a relation-composition table. */
const REL = {
  // compose(current relation of person P to speaker, step: P's <step>) -> relation of next person to speaker
  self:      { father:'Father', mother:'Mother', son:'Son', daughter:'Daughter', brother:'Brother', sister:'Sister', husband:'Husband', wife:'Wife', grandfather:'Grandfather', grandmother:'Grandmother' },
  father:    { father:'Grandfather', mother:'Grandmother', son:'Brother', daughter:'Sister', brother:'Uncle', sister:'Aunt', wife:'Mother' },
  mother:    { father:'Grandfather', mother:'Grandmother', son:'Brother', daughter:'Sister', brother:'Uncle', sister:'Aunt', husband:'Father' },
  brother:   { father:'Father', mother:'Mother', son:'Nephew', daughter:'Niece', wife:'Sister-in-law', brother:'Brother', sister:'Sister' },
  sister:    { father:'Father', mother:'Mother', son:'Nephew', daughter:'Niece', husband:'Brother-in-law', brother:'Brother', sister:'Sister' },
  son:       { father:'Self', mother:'Wife', son:'Grandson', daughter:'Granddaughter', brother:'Son', sister:'Daughter', wife:'Daughter-in-law' },
  daughter:  { father:'Self', mother:'Wife', son:'Grandson', daughter:'Granddaughter', brother:'Son', sister:'Daughter', husband:'Son-in-law' },
  husband:   { father:'Father-in-law', mother:'Mother-in-law', brother:'Brother-in-law', sister:'Sister-in-law', son:'Son', daughter:'Daughter' },
  wife:      { father:'Father-in-law', mother:'Mother-in-law', brother:'Brother-in-law', sister:'Sister-in-law', son:'Son', daughter:'Daughter' },
  grandfather:{ son:'Father', daughter:'Aunt', wife:'Grandmother' },
  grandmother:{ son:'Father', daughter:'Mother', husband:'Grandfather' },
  uncle:     { son:'Cousin', daughter:'Cousin', wife:'Aunt' },
  aunt:      { son:'Cousin', daughter:'Cousin', husband:'Uncle' },
  nephew:    { father:'Brother', mother:'Sister' },
  niece:     { father:'Brother', mother:'Sister' },
  cousin:    { father:'Uncle', mother:'Aunt' },
  'brother-in-law': { mother:'Mother-in-law', father:'Father-in-law', brother:'Brother-in-law', son:'Nephew', daughter:'Niece' },
  'sister-in-law': { mother:'Mother-in-law', father:'Father-in-law', sister:'Sister-in-law', son:'Nephew', daughter:'Niece' },
  'father-in-law': { son:'Brother-in-law', wife:'Mother-in-law' },
  'mother-in-law': { son:'Brother-in-law', husband:'Father-in-law' },
  'son-in-law': { wife:'Daughter', son:'Grandson', daughter:'Granddaughter' },
  'daughter-in-law': { husband:'Son', son:'Grandson', daughter:'Granddaughter' },
};
function relKey(label){ return label.toLowerCase(); }
function composeChain(steps){
  // steps: e.g. ["father","only daughter","daughter"] meaning my father's only daughter's daughter
  let cur = 'Self';
  for(const raw of steps){
    const step = raw.replace(/^only\s+/,'').trim().toLowerCase();
    const table = REL[cur.toLowerCase()] || REL[relKey(cur)];
    if(!table || !table[step]) throw new Error('Blood solver: cannot compose '+cur+' -> '+step);
    cur = table[step];
    if(cur==='Self') cur='Self';
  }
  return cur;
}
function solveBlood(stem, options){
  const s = stem;
  // coded relations: A + B means A is the mother of B; ...
  if(s.includes('means')){
    const defs = {}; for(const m of s.matchAll(/([A-Z])\s*([+\-×÷])\s*([A-Z]) means \1 is the (mother|father|brother|sister|son|daughter|husband|wife) of \3/g)) defs[m[2]] = m[4];
    const evalExpr = expr => {
      const toks = expr.trim().split(/\s+/); // A + B × C
      let cur='Self'; const people=[toks[0]];
      for(let i=1;i<toks.length;i+=2){ const step=defs[toks[i]]; if(!step) throw new Error('Blood solver: undefined code '+toks[i]); people.push(toks[i+1]); cur = composeChain([step]); /* placeholder replaced below */ }
      return cur;
    };
    // evaluate properly: relation of first person to last: chain steps from last backwards? A+B×C: A mother of B, B father of C -> A grandmother of C.
    const evalChain = expr => {
      const toks = expr.trim().split(/\s+/);
      // build steps from last person to first: C's father = B, B's mother = A => compose from C perspective: father then mother
      const steps=[]; for(let i=toks.length-2;i>=1;i-=2) steps.push(defs[toks[i]]);
      return composeChain(steps);
    };
    const ask = s.match(/how is ([A-Z]) related to ([A-Z])/i);
    const exprM = s.match(/In the expression ([A-Z](?:\s*[+\-×÷]\s*[A-Z])+)/i) || s.match(/expression ([A-Z](?:\s*[+\-×÷]\s*[A-Z])+)/i);
    if(ask && exprM){
      const toks = exprM[1].trim().split(/\s+/);
      if(toks[0]===ask[1] && toks[toks.length-1]===ask[2]) return evalChain(exprM[1]);
      throw new Error('Blood solver: coded query endpoints mismatch');
    }
    const which = s.match(/which (?:of the following )?expression (?:means|shows) ([A-Z]) is the (grandmother|grandfather|mother|father|uncle|aunt|sister|brother) of ([A-Z])/i);
    if(which){
      const want = which[2][0].toUpperCase()+which[2].slice(1).toLowerCase();
      const hits = options.filter(o=>{ try { return evalChain(o)===want; } catch(e){ return false; } });
      if(hits.length!==1) throw new Error('Blood solver: coded expression not unique');
      return hits[0];
    }
    throw new Error('Blood solver: coded stem not parsed');
  }
  // paper-style family puzzle: single-letter persons with son/daughter/spouse/grandparent clues
  if(/How is [A-Z] related to/.test(s) && /is the (son|daughter|wife|husband|spouse|grandfather|grandmother|father|mother|brother|sister) of/.test(s)){
    const parents = {}; // child -> Set(parents)
    const spouses = {}; // person -> Set(spouses)
    const gender = {};
    const addParent=(c,p)=>{ (parents[c]=parents[c]||new Set()).add(p); };
    const addSpouse=(a,b)=>{ (spouses[a]=spouses[a]||new Set()).add(b); (spouses[b]=spouses[b]||new Set()).add(a); };
    const siblingPairs=[];
    const grandLinks=[];
    for(const m of s.matchAll(/([A-Z]) is the (son|daughter|wife|husband|spouse|grandfather|grandmother|father|mother|brother|sister) of ([A-Z])/g)){
      const [x,rel,y]=[m[1],m[2],m[3]];
      if(rel==='son'||rel==='daughter'){ addParent(x,y); gender[x]=rel==='son'?'m':'f'; }
      else if(rel==='father'||rel==='mother'){ addParent(y,x); gender[x]=rel==='father'?'m':'f'; }
      else if(rel==='wife'||rel==='husband'||rel==='spouse'){ addSpouse(x,y); if(rel==='wife') gender[x]='f'; if(rel==='husband') gender[x]='m'; }
      else if(rel==='grandfather'||rel==='grandmother'){ gender[x]=rel==='grandfather'?'m':'f'; /* grandparent link resolved via parent chain below */ (parents[y]=parents[y]||new Set()); grandLinks.push([x,y]); }
      else if(rel==='brother'||rel==='sister'){ siblingPairs.push([x,y]); gender[x]=rel==='brother'?'m':'f'; }
    }
    // gender from spouses (opposite) iteratively
    let changed=true;
    while(changed){ changed=false; for(const [a,ss] of Object.entries(spouses)){ if(gender[a]) for(const b of ss){ if(!gender[b]){ gender[b]=gender[a]==='m'?'f':'m'; changed=true; } } } }
    // siblings share parents: propagate
    for(const [a,b] of siblingPairs){ const pa=parents[a]||new Set(), pb=parents[b]||new Set(); const all=new Set([...pa,...pb]); parents[a]=new Set(all); parents[b]=new Set(all); }
    // grandparent links: x is parent of a parent of y; add as grandparents set
    const grandparents={}; for(const [g,y] of grandLinks){ (grandparents[y]=grandparents[y]||new Set()).add(g); }
    const parentsOf=c=>[...(parents[c]||[])];
    const childrenOf=p=>Object.keys(parents).filter(c=>parents[c].has(p));
    const siblingsOf=c=>{ const ps=parentsOf(c); const sib=new Set(); for(const p of ps) for(const ch of childrenOf(p)) if(ch!==c) sib.add(ch); for(const [a,b] of siblingPairs){ if(a===c) sib.add(b); if(b===c) sib.add(a); } return [...sib]; };
    const spousesOf=c=>[...(spouses[c]||[])];
    const male=c=>gender[c]==='m', female=c=>gender[c]==='f';
    function relation(X,Y){
      if(X===Y) return 'Self';
      if(parentsOf(Y).includes(X)) return male(X)?'Father':female(X)?'Mother':null;
      if(parentsOf(X).includes(Y)) return male(X)?'Son':female(X)?'Daughter':null;
      if((grandparents[Y]||new Set()).has(X) || parentsOf(Y).some(p=>parentsOf(p).includes(X))) return male(X)?'Grandfather':female(X)?'Grandmother':null;
      if((grandparents[X]||new Set()).has(Y) || parentsOf(X).some(p=>parentsOf(p).includes(Y))) return male(X)?'Grandson':female(X)?'Granddaughter':null;
      if(siblingsOf(Y).includes(X)) return male(X)?'Brother':female(X)?'Sister':null;
      if(parentsOf(Y).some(p=>siblingsOf(p).includes(X))) return male(X)?'Uncle':female(X)?'Aunt':null;
      if(siblingsOf(Y).some(sb=>childrenOf(sb).includes(X))) return male(X)?'Nephew':female(X)?'Niece':null;
      if(spousesOf(Y).some(sp=>parentsOf(sp).includes(X))) return male(X)?'Father-in-law':female(X)?'Mother-in-law':null;
      if(childrenOf(Y).some(ch=>spousesOf(ch).includes(X))) return male(X)?'Son-in-law':female(X)?'Daughter-in-law':null;
      if(spousesOf(Y).some(sp=>siblingsOf(sp).includes(X))) return male(X)?'Brother-in-law':female(X)?'Sister-in-law':null;
      if(siblingsOf(Y).some(sb=>spousesOf(sb).includes(X))) return male(X)?'Brother-in-law':female(X)?'Sister-in-law':null;
      if(spousesOf(Y).includes(X)) return male(X)?'Husband':female(X)?'Wife':null;
      return null;
    }
    let q;
    if(q = s.match(/How is ([A-Z]) related to (brother-in-law|sister-in-law|father-in-law|mother-in-law|son-in-law|daughter-in-law) of ([A-Z])\?/)){
      const wantRel = q[2][0].toUpperCase()+q[2].slice(1);
      const persons = [...new Set([...s.matchAll(/\b([A-Z]) is the/g)].map(x=>x[1]))];
      const mids = persons.filter(p=>relation(p,q[3])===wantRel);
      if(mids.length!==1) throw new Error('Blood puzzle solver: inner relation not unique');
      const r = relation(q[1], mids[0]);
      if(!r) throw new Error('Blood puzzle solver: relation not found');
      return r;
    }
    if(q = s.match(/How is ([A-Z]) related to ([A-Z])\?/)){
      const r = relation(q[1], q[2]);
      if(!r) throw new Error('Blood puzzle solver: relation not found for '+q[1]+'->'+q[2]);
      return r;
    }
    throw new Error('Blood puzzle solver: query not parsed');
  }
  // siblings riddle
  if(s.toLowerCase().includes('as many brothers as sisters')){
    const n = nums(s); // X has as many brothers as sisters; sister Y has twice as many brothers as sisters... total children?
    // Let b = brothers of boy, s_ = sisters of boy; b = s_. Girl: brothers = b+1, sisters = s_-1; b+1 = k*(s_-1)
    const k = s.toLowerCase().includes('twice')?2:3;
    for(let b=0;b<20;b++){ const sis=b; if(b+1===k*(sis-1)) return String(b+sis+1); }
    throw new Error('Blood solver: siblings riddle unsolved');
  }
  // statement graph: "A is the father of B. C is the sister of B. D is the mother of C. How is D related to A?"
  if(/is the (father|mother|brother|sister|son|daughter|husband|wife) of/.test(s) && /How is [A-Z][a-z]+ related to [A-Z][a-z]+/.test(s)){
    const edges=[]; const gender={};
    for(const m of s.matchAll(/([A-Z][a-z]+) is the (father|mother|brother|sister|son|daughter|husband|wife) of ([A-Z][a-z]+)/g)){
      edges.push([m[1],m[2],m[3]]);
      if(['father','brother','son','husband'].includes(m[2])) gender[m[1]]='m'; else gender[m[1]]='f';
    }
    const q = s.match(/How is ([A-Z][a-z]+) related to ([A-Z][a-z]+)/);
    const [X,Y]=[q[1],q[2]];
    const siblingsOf=(c)=>edges.filter(e=>(e[1]==='brother'||e[1]==='sister')&&(e[0]===c||e[2]===c)).map(e=>e[0]===c?e[2]:e[0]);
    const directParents=(c)=>[...edges.filter(e=>e[2]===c&&(e[1]==='father'||e[1]==='mother')).map(e=>e[0]), ...edges.filter(e=>e[0]===c&&(e[1]==='son'||e[1]==='daughter')).map(e=>e[2])];
    const parentOf=(c)=>{ const set=new Set(directParents(c)); for(const sib of siblingsOf(c)) for(const p of directParents(sib)) set.add(p); return [...set]; };
    const allPeople=[...new Set(edges.flatMap(e=>[e[0],e[2]]))];
    const childrenOf=(p)=>allPeople.filter(c=>parentOf(c).includes(p));
    // X parent of Y?
    if(parentOf(Y).includes(X)) return gender[X]==='m'?'Father':'Mother';
    if(parentOf(X).includes(Y)) return gender[X]==='m'?'Son':'Daughter';
    // X and Y share a child -> spouses
    const cx=childrenOf(X), cy=childrenOf(Y);
    if(cx.some(c=>cy.includes(c))) return gender[X]==='m'?'Husband':'Wife';
    // siblings: share parent or sibling edge
    if(edges.some(e=>((e[0]===X&&e[2]===Y)||(e[0]===Y&&e[2]===X))&&(e[1]==='brother'||e[1]==='sister'))) return gender[X]==='m'?'Brother':'Sister';
    if(parentOf(X).some(p=>parentOf(Y).includes(p))) return gender[X]==='m'?'Brother':'Sister';
    // X sibling of Y's parent -> uncle/aunt
    for(const p of parentOf(Y)){ if(parentOf(p).some(pp=>parentOf(X).includes(pp)) || edges.some(e=>((e[0]===X&&e[2]===p)||(e[0]===p&&e[2]===X))&&(e[1]==='brother'||e[1]==='sister'))) return gender[X]==='m'?'Uncle':'Aunt'; }
    // X parent of Y's parent -> grandparent
    for(const p of parentOf(Y)) if(parentOf(p).includes(X)) return gender[X]==='m'?'Grandfather':'Grandmother';
    // X child of Y's sibling -> nephew/niece
    for(const p of parentOf(X)){ if(parentOf(p).some(pp=>parentOf(Y).includes(pp))) return gender[X]==='m'?'Nephew':'Niece'; }
    throw new Error('Blood solver: statement graph relation not deduced');
  }
  // possessive chain: "my father's only daughter's daughter" / "Her mother is my mother's only daughter"
  let chainText = null;
  let m = s.match(/"([^"]+)"/);
  let text;
  if(m) text = m[1];
  else { const a=s.indexOf("'"), b=s.lastIndexOf("'"); text = (a>=0 && b>a) ? s.slice(a+1,b) : s; }
  const chainM = text.match(/(?:my|his|her)\s+((?:only\s+)?(?:father|mother|brother|sister|son|daughter|husband|wife|grandfather|grandmother)(?:'s\s+(?:only\s+)?(?:father|mother|brother|sister|son|daughter|husband|wife))*)/i);
  if(chainM){
    const steps = chainM[1].split(/'s\s+/).map(x=>x.trim());
    // pointing form: "Her mother is my mother's only daughter" -> subject is daughter of (my mother's only daughter)
    const subjM = text.match(/is the (son|daughter) of (?:my|his|her)/i); if(subjM) steps.push(subjM[1].toLowerCase());
    const pointedMale = /pointing to a (boy|man)/i.test(s);
    if(/^her\s+mother is/i.test(text) || /^his\s+mother is/i.test(text)) steps.push(pointedMale?'son':'daughter');
    if(/^her\s+father is/i.test(text) || /^his\s+father is/i.test(text)) steps.push(pointedMale?'son':'daughter');
    return composeChain(steps);
  }
  if(m = s.match(/how is (?:his|her) ((?:only\s+)?(?:father|mother|brother|sister|son|daughter)(?:'s (?:only\s+)?(?:father|mother|brother|sister|son|daughter))*)/i)){
    return composeChain(m[1].split(/'s\s+/));
  }
  throw new Error('Blood solver: unrecognised stem: '+stem);
}

/* Syllogism: brute-force over Venn region models (3 categories -> 7 regions). */
function parseSyllogismStatement(text){
  const t = text.trim().replace(/\.$/,'');
  let m;
  if(m = t.match(/^All (.+) are (.+)$/i)) return {type:'all', a:m[1].trim(), b:m[2].trim()};
  if(m = t.match(/^No (.+) is (.+)$/i) || t.match(/^No (.+) are (.+)$/i)) return {type:'no', a:m[1].trim(), b:m[2].trim()};
  if(m = t.match(/^Some (.+) are not (.+)$/i)) return {type:'some-not', a:m[1].trim(), b:m[2].trim()};
  if(m = t.match(/^Some (.+) are (.+)$/i)) return {type:'some', a:m[1].trim(), b:m[2].trim()};
  if(m = t.match(/^Some (.+) being (.+) is a possibility$/i)) return {type:'possibility', a:m[1].trim(), b:m[2].trim()};
  throw new Error('Syllogism solver: cannot parse statement: '+text);
}
function solveSyllogism(stem, options){
  const stmtPart = stem.split(/Conclusions?:/i)[0].split(/\bI{1,3}[:.]/)[0].replace(/^Statements?:/i,'');
  const conclPart = stem.split(/Conclusions?:/i)[1] || '';
  const statements = stmtPart.split('.').map(x=>x.trim()).filter(Boolean).map(parseSyllogismStatement);
  const conclSrc = conclPart || stem;
  const conclusions = [...conclSrc.matchAll(/(I{1,3}|IV|V)[:.]\s*([^.]+)\./g)].map(x=>parseSyllogismStatement(x[2]));
  if(conclusions.length===0) throw new Error('Syllogism solver: no conclusions parsed');
  const cats = [...new Set([...statements, ...conclusions].flatMap(s=>[s.a,s.b]))];
  if(cats.length>3) throw new Error('Syllogism solver: more than 3 categories');
  const ci = Object.fromEntries(cats.map((c,i)=>[c,i]));
  // regions 1..7 (bitmask of categories); model = set of nonempty regions
  function stmtTrue(st, model){
    const A=1<<ci[st.a], B=1<<ci[st.b];
    const hasA = model.some(r=>r&A), hasAB = model.some(r=>(r&A)&&(r&B)), hasAnotB = model.some(r=>(r&A)&&!(r&B));
    switch(st.type){
      case 'all': return !hasAnotB;
      case 'no': return !hasAB;
      case 'some': return hasAB;
      case 'some-not': return hasAnotB;
      case 'possibility': return hasAB;
    }
  }
  const models=[];
  for(let mask=1; mask<128; mask++){
    const model=[]; for(let r=1;r<=7;r++) if(mask>>(r-1)&1) model.push(r);
    // IBPS convention: named categories are nonempty (existential import).
    const allNonempty = cats.every((c,i)=> model.some(r=>r&(1<<i)));
    if(allNonempty && statements.every(st=>stmtTrue(st,model))) models.push(model);
  }
  if(models.length===0) throw new Error('Syllogism solver: statements are inconsistent');
  const follows = conclusions.map(c=>{
    if(c.type==='possibility') return models.some(m=>stmtTrue({...c,type:'some'},m));
    return models.every(m=>stmtTrue(c,m));
  });
  const roman=['I','II','III','IV','V'];
  const labels = conclusions.map((_,i)=>roman[i]);
  function optionMatches(opt){
    const o = opt.trim();
    if(/^Only (I{1,3}|IV|V)( follows)?$/i.test(o)){ const r=o.match(/Only (\S+?)( follows)?$/i)[1]; return follows.every((f,i)=> f === (labels[i]===r)); }
    if(/^Only (I{1,3}|IV|V) and (I{1,3}|IV|V) follow$/i.test(o)){ const ms=o.match(/Only (\S+) and (\S+) follow/i); return follows.every((f,i)=> f === (labels[i]===ms[1]||labels[i]===ms[2])); }
    if(/^Both( (I{1,3}|IV|V) and (I{1,3}|IV|V) follow)?$/i.test(o)){ const ms=o.match(/Both (\S+) and (\S+) follow/i); if(!ms) return follows.every(Boolean); return follows.every((f,i)=> f === (labels[i]===ms[1]||labels[i]===ms[2])); }
    if(/^All follow$/i.test(o) || /^All conclusions follow$/i.test(o)) return follows.every(Boolean);
    if(/^Neither( (I{1,3}|IV|V) nor (I{1,3}|IV|V) follows)?$/i.test(o)) return follows.every(f=>!f);
    if(/^None follows$/i.test(o) || /^No conclusion follows$/i.test(o)) return follows.every(f=>!f);
    if(/^Either (I{1,3}|IV|V) or (I{1,3}|IV|V) follows$/i.test(o)){
      const ms=o.match(/Either (\S+) or (\S+) follows/i); const i1=labels.indexOf(ms[1]), i2=labels.indexOf(ms[2]);
      if(follows[i1]||follows[i2]) return false;
      return models.every(m=> stmtTrue(conclusions[i1],m) || stmtTrue(conclusions[i2],m));
    }
    return false;
  }
  const hits = options.filter(optionMatches);
  if(hits.length!==1) throw new Error('Syllogism solver: expected exactly one matching option, got '+hits.length+' (follows='+follows.join(',')+')');
  return hits[0];
}
/* Inequality: brute-force rank assignments. */
function solveInequality(stem, options){
  const s = stem.replace(/≥/g,'>=').replace(/≤/g,'<=');
  if(/Given [A-Z]=/.test(s)){
    const val={}; for(const m of s.matchAll(/([A-Z])\s*=\s*(\d+(?:\.\d+)?)/g)) val[m[1]]=Number(m[2]);
    const rel=(a,op,b)=> op==='>'?a>b:op==='<'?a<b:op==='>='?a>=b:op==='<='?a<=b:a===b;
    const hits=options.filter(o=>{ const m=o.match(/^([A-Z])\s*(>=|<=|>|<|=)\s*([A-Z])$/); return m && rel(val[m[1]],m[2],val[m[3]]); });
    if(hits.length!==1) throw new Error('Inequality solver: numeric relation not unique');
    return hits[0];
  }
  let chainText = null; const defs={};
  if(s.includes('means')){
    for(const m of s.matchAll(/([A-Z])\s*([@$%#&*])\s*([A-Z]) means \1\s*(>=|<=|>|<|=)\s*\3/g)) defs[m[2]]=m[4];
    const expr = s.match(/Statements?:\s*([A-Z](?:\s*[@$%#&*]\s*[A-Z])+)/i) || s.match(/([A-Z](?:\s*[@$%#&*]\s*[A-Z]){2,})/);
    if(!expr) throw new Error('Inequality solver: coded statement not found');
    chainText = expr[1].replace(/([@$%#&*])/g, sym=>' '+defs[sym]+' ');
  } else {
    const m = s.match(/Statements?:\s*([A-Z](?:\s*(?:>=|<=|>|<|=)\s*[A-Z])+)/i) || s.match(/([A-Z](?:\s*(?:>=|<=|>|<|=)\s*[A-Z]){2,})/);
    if(!m) throw new Error('Inequality solver: statement chain not found: '+stem);
    chainText = m[1];
  }
  const toks = chainText.trim().split(/\s+/);
  const vars=[]; const cons=[];
  for(let i=0;i<toks.length;i+=2) if(!vars.includes(toks[i])) vars.push(toks[i]);
  for(let i=1;i<toks.length;i+=2) cons.push([toks[i-1], toks[i], toks[i+1]]);
  const conclPart = s.split(/Conclusions?:/i)[1] || '';
  const conclusions = [...conclPart.matchAll(/(I{1,3}|IV|V)\.\s*([A-Z])\s*(>=|<=|>|<|=)\s*([A-Z])/g)].map(x=>({label:x[1], a:x[2], op:x[3], b:x[4]}));
  if(conclusions.length===0) throw new Error('Inequality solver: no conclusions parsed');
  function rel(a,op,b){ switch(op){case '>':return a>b;case '<':return a<b;case '>=':return a>=b;case '<=':return a<=b;case '=':return a===b;} }
  const models=[];
  const R=4; const total=Math.pow(R,vars.length);
  for(let code=0; code<total; code++){
    const val={}; let c=code; for(const v of vars){ val[v]=c%R+1; c=Math.floor(c/R); }
    if(cons.every(([a,op,b])=>rel(val[a],op,val[b]))) models.push(val);
  }
  if(models.length===0) throw new Error('Inequality solver: inconsistent statements');
  const follows = conclusions.map(c=> models.every(m=>rel(m[c.a],c.op,m[c.b])));
  const labels = conclusions.map(c=>c.label);
  function optionMatches(opt){
    const o=opt.trim();
    if(/^Only (\S+) is true$/i.test(o)){ const r=o.match(/Only (\S+) is true/i)[1]; return follows.every((f,i)=>f===(labels[i]===r)); }
    if(/^Only (\S+) and (\S+) are true$/i.test(o)){ const ms=o.match(/Only (\S+) and (\S+) are true/i); return follows.every((f,i)=>f===(labels[i]===ms[1]||labels[i]===ms[2])); }
    if(/^Both (\S+) and (\S+) are true$/i.test(o)){ const ms=o.match(/Both (\S+) and (\S+) are true/i); return follows.every((f,i)=>f===(labels[i]===ms[1]||labels[i]===ms[2])); }
    if(/^All are true$/i.test(o)) return follows.every(Boolean);
    if(/^None is true$/i.test(o) || /^Neither (\S+) nor (\S+) is true$/i.test(o)) return follows.every(f=>!f);
    if(/^Either (\S+) or (\S+) is true$/i.test(o)){
      const ms=o.match(/Either (\S+) or (\S+) is true/i); const i1=labels.indexOf(ms[1]), i2=labels.indexOf(ms[2]);
      if(follows[i1]||follows[i2]) return false;
      return models.every(m=> rel(m[conclusions[i1].a],conclusions[i1].op,m[conclusions[i1].b]) || rel(m[conclusions[i2].a],conclusions[i2].op,m[conclusions[i2].b]));
    }
    return false;
  }
  const hits = options.filter(optionMatches);
  if(hits.length!==1) throw new Error('Inequality solver: expected exactly one matching option, got '+hits.length+' (follows='+follows.join(',')+')');
  return hits[0];
}
/* Letter series solver via numeric pattern solver on alphabet positions. */
function solveLetterSeries(stem, options){
  // paper-style word operations
  if(/odd one out/i.test(stem)){
    const triples = options.map(o=>String(o).trim().toUpperCase());
    const given=stem.split(':').at(-1).trim().split(/\s*,\s*/);
    if([...triples,...given].some(t=>!/^[A-Z]{3}$/.test(t))) throw new Error('Letter groups must contain exactly three A–Z letters');
    const pats = triples.map(t=>{ const v=[...t].map(c=>c.charCodeAt(0)); return (v[1]-v[0])+'-'+(v[2]-v[1]); });
    const counts={}; pats.forEach(p=>counts[p]=(counts[p]||0)+1);
    const oddIdx = pats.findIndex(p=>counts[p]===1);
    if(oddIdx<0 || Object.keys(counts).length!==2) throw new Error('Odd-one-out solver: pattern not unique');
    return triples[oddIdx];
  }
  { const m = stem.match(/In the word '([A-Z]+)', how many pairs of letters/i);
    if(m){ const w=m[1]; let cnt=0;
      for(let i=0;i<w.length;i++) for(let j=i+1;j<w.length;j++) if((j-i-1)===Math.abs(w.charCodeAt(j)-w.charCodeAt(i))-1) cnt++;
      return cnt; } }
  if(/arranged alphabetically|alphabetical order/i.test(stem)){
    const m = stem.match(/given: ([A-Z, ]+)\./);
    if(!m) throw new Error('Word arrangement solver: word list not found');
    const words = m[1].split(',').map(x=>x.trim());
    const sorted = [...words].sort();
    const ord = {first:1, second:2, third:3, fourth:4, fifth:5};
    const q = stem.match(/(first|second|third|fourth|fifth) from the (left|right)/i);
    if(!q) throw new Error('Word arrangement solver: query not parsed');
    const idx = q[2].toLowerCase()==='left' ? ord[q[1].toLowerCase()]-1 : sorted.length-ord[q[1].toLowerCase()];
    if(/first letter/i.test(stem)) return sorted[idx][0];
    return sorted[idx];
  }
  const seqText = stem.split(':').pop();
  const parts = seqText.split(',').map(x=>x.trim());
  // letter-number mix: A1, C3, E5...
  if(parts.some(p=>/^[A-Z]\d+$/.test(p))){
    const letters = parts.map(p=>p==='?'?null:p[0].charCodeAt(0)-65);
    const numsSeq = parts.map(p=>p==='?'?null:Number(p.slice(1)));
    const l = solveSeries(letters, options.map(o=>String(o[0].charCodeAt(0)-65)));
    const n = solveSeries(numsSeq, options.map(o=>o.slice(1)));
    if(l.error||n.error) throw new Error('Letter series solver: '+(l.error||n.error));
    return String.fromCharCode(65+l.value)+n.value;
  }
  const terms = parts.map(p=>p==='?'?null:p.charCodeAt(0)-65);
  // vowel cycle A E I O U / consonant sequence
  { const vowels=[0,4,8,14,20]; const knownT=terms.filter(x=>x!==null);
    if(knownT.length>=3 && knownT.every(x=>vowels.includes(x))){
      const startIdx=vowels.indexOf(terms.find(x=>x!==null));
      const expect=terms.map((_,i)=>vowels[(startIdx+i)%5]);
      if(terms.every((x,i)=>x===null||x===expect[i])) return String.fromCharCode(65+expect[terms.indexOf(null)]);
    }
    const cons=[1,2,3,5,6,7,9,10,11,12,13,15,16,17,18,19,21,22,23,24,25];
    if(knownT.length>=3 && knownT.every(x=>cons.includes(x))){
      const startIdx=cons.indexOf(terms.find(x=>x!==null));
      const expect=terms.map((_,i)=>cons[startIdx+i]);
      if(expect.every(x=>x!==undefined) && terms.every((x,i)=>x===null||x===expect[i])) return String.fromCharCode(65+expect[terms.indexOf(null)]);
    }
  }
  const r = solveSeries(terms, options.map(o=>String(o.charCodeAt(0)-65)));
  if(!r.error) return String.fromCharCode(65+r.value);
  // wrapped alphabet: unwrap with modulo-26 diffs, solve, wrap back
  const idx=terms.indexOf(null);
  if(idx===terms.length-1){
    const u=[terms[0]]; for(let i=1;i<idx;i++) u.push(u[i-1]+(((terms[i]-terms[i-1])%26)+26)%26);
    u.push(null);
    const candOpts=[]; for(const o of options){ const base=o.charCodeAt(0)-65; for(let k=0;k<=2;k++) candOpts.push(String(base+26*k)); }
    const r2 = solveSeries(u, candOpts);
    if(!r2.error) return String.fromCharCode(65+((r2.value%26)+26)%26);
  }
  if(idx>0 && terms[idx-1]!==null && idx%2===1){ return String.fromCharCode(65+(25-terms[idx-1])); }
  throw new Error('Letter series solver: '+r.error);
}
/* Seating solver: parse constrained clue grammar, brute-force permutations. */
function permutations(arr){
  if(arr.length<=1) return [arr];
  const out=[]; for(let i=0;i<arr.length;i++){ const rest=[...arr.slice(0,i),...arr.slice(i+1)]; for(const p of permutations(rest)) out.push([arr[i],...p]); } return out;
}
function solveSeating(stem, options){
  const s = stem;
  // paper-style designation puzzle
  if(/designation/i.test(s)){
    const people = s.match(/persons ([A-Z](?:, [A-Z])*(?: and [A-Z])?) are designated/i)[1].split(/, | and /);
    const ladder = s.match(/seniority are ([A-Za-z, ]+)\./)[1].split(/, | and /);
    const n = people.length;
    const clueFns = [];
    for(const m of s.matchAll(/([A-Z]) is (\d+) designations junior to ([A-Z])/g)){ const [x,k,y]=[m[1],Number(m[2]),m[3]]; clueFns.push(a=>a.indexOf(x)===a.indexOf(y)+k); }
    for(const m of s.matchAll(/([A-Z]) is (\d+) designations senior to ([A-Z])/g)){ const [x,k,y]=[m[1],Number(m[2]),m[3]]; clueFns.push(a=>a.indexOf(x)===a.indexOf(y)-k); }
    for(const m of s.matchAll(/([A-Z]) is designated immediately junior to ([A-Z])/g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)===a.indexOf(y)+1); }
    for(const m of s.matchAll(/([A-Z]) is designated immediately senior to ([A-Z])/g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)===a.indexOf(y)-1); }
    for(const m of s.matchAll(/Two persons are designated between ([A-Z]) and ([A-Z])/g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>Math.abs(a.indexOf(x)-a.indexOf(y))===3); }
    for(const m of s.matchAll(/One person is designated between ([A-Z]) and ([A-Z])/g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>Math.abs(a.indexOf(x)-a.indexOf(y))===2); }
    for(const m of s.matchAll(/([A-Z]) is senior to ([A-Z])\./g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)<a.indexOf(y)); }
    for(const m of s.matchAll(/([A-Z]) is junior to ([A-Z])\./g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)>a.indexOf(y)); }
    const valid = permutations(people).filter(a=>clueFns.every(f=>f(a)));
    if(valid.length===0) throw new Error('Designation solver: no valid arrangement');
    let ansFn=null, m;
    if(m = s.match(/Who is designated as ([A-Za-z]+)\?/)) ansFn = a=>a[ladder.indexOf(m[1])];
    else if(m = s.match(/What is the designation of ([A-Z])\?/)) ansFn = a=>ladder[a.indexOf(m[1])];
    else if(m = s.match(/How many persons are designated junior to ([A-Z])\?/)) ansFn = a=>String(n-1-a.indexOf(m[1]));
    else if(m = s.match(/Who is (\d+) designations senior to ([A-Z])\?/)) ansFn = a=>a[a.indexOf(m[2])-Number(m[1])];
    if(!ansFn) throw new Error('Designation solver: query not parsed');
    const answers=[...new Set(valid.map(ansFn))];
    if(answers.length!==1) throw new Error('Designation solver: answer not unique: '+answers.join(','));
    return answers[0];
  }
  // paper-style date-of-birth puzzle
  if(/were born on/i.test(s)){
    const people = s.match(/persons ([A-Z](?:, [A-Z])*(?: and [A-Z])?) were born/i)[1].split(/, | and /);
    const slots = ['7th March','24th March','7th April','24th April','7th May','24th May'];
    const clueFns=[];
    for(const m of s.matchAll(/([A-Z]) was born immediately after ([A-Z])/g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)===a.indexOf(y)+1); }
    for(const m of s.matchAll(/([A-Z]) was born immediately before ([A-Z])/g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)===a.indexOf(y)-1); }
    for(const m of s.matchAll(/([A-Z]) was born on (\d+(?:st|nd|rd|th) (?:March|April|May))/g)){ const [x,sl]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)===slots.indexOf(sl)); }
    for(const m of s.matchAll(/One person was born between ([A-Z]) and ([A-Z])/g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>Math.abs(a.indexOf(x)-a.indexOf(y))===2); }
    for(const m of s.matchAll(/Two persons were born between ([A-Z]) and ([A-Z])/g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>Math.abs(a.indexOf(x)-a.indexOf(y))===3); }
    for(const m of s.matchAll(/([A-Z]) was born before ([A-Z])\./g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)<a.indexOf(y)); }
    for(const m of s.matchAll(/([A-Z]) was born after ([A-Z])\./g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)>a.indexOf(y)); }
    const valid = permutations(people).filter(a=>clueFns.every(f=>f(a)));
    if(valid.length===0) throw new Error('Date puzzle solver: no valid arrangement');
    let ansFn=null, m;
    if(m = s.match(/Who was born on (\d+(?:st|nd|rd|th) (?:March|April|May))\?/)) ansFn = a=>a[slots.indexOf(m[1])];
    else if(m = s.match(/How many persons were born after ([A-Z])\?/)) ansFn = a=>String(people.length-1-a.indexOf(m[1]));
    else if(m = s.match(/Who was born immediately before ([A-Z])\?/)) ansFn = a=>a[a.indexOf(m[1])-1];
    else if(m = s.match(/Who was born immediately after ([A-Z])\?/)) ansFn = a=>a[a.indexOf(m[1])+1];
    if(!ansFn) throw new Error('Date puzzle solver: query not parsed');
    const answers=[...new Set(valid.map(ansFn))];
    if(answers.length!==1) throw new Error('Date puzzle solver: answer not unique: '+answers.join(','));
    return answers[0];
  }
  // paper-style height ranking puzzle
  if(/different heights/i.test(s)){
    const people = s.match(/persons ([A-Z](?:, [A-Z])*(?: and [A-Z])?) have different heights/i)[1].split(/, | and /);
    const n = people.length;
    const clueFns=[];
    for(const m of s.matchAll(/([A-Z]) is taller than ([A-Z]) but shorter than ([A-Z])/g)){ const [x,y,z]=[m[1],m[2],m[3]]; clueFns.push(a=>a.indexOf(z)<a.indexOf(x)&&a.indexOf(x)<a.indexOf(y)); }
    for(const m of s.matchAll(/([A-Z]) is shorter than ([A-Z]) but taller than ([A-Z])/g)){ const [x,y,z]=[m[1],m[2],m[3]]; clueFns.push(a=>a.indexOf(y)<a.indexOf(x)&&a.indexOf(x)<a.indexOf(z)); }
    for(const m of s.matchAll(/([A-Z]) is taller than ([A-Z])\./g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)<a.indexOf(y)); }
    for(const m of s.matchAll(/([A-Z]) is shorter than ([A-Z])\./g)){ const [x,y]=[m[1],m[2]]; clueFns.push(a=>a.indexOf(x)>a.indexOf(y)); }
    const anchors = {}; // rankFromTallest(0-based) -> height
    const ordW = {first:1, second:2, third:3, fourth:4, fifth:5};
    for(const m of s.matchAll(/height of the (\d)(?:st|nd|rd|th) tallest person is (\d+) cm/g)) anchors[Number(m[1])-1]=Number(m[2]);
    for(const m of s.matchAll(/The (first|second|third|fourth|fifth) shortest person is (\d+) cm/g)) anchors[n-ordW[m[1]]]=Number(m[2]);
    const valid = permutations(people).filter(a=>clueFns.every(f=>f(a)));
    if(valid.length===0) throw new Error('Height solver: no valid order');
    let m;
    if(m = s.match(/How many persons are shorter than ([A-Z])\?/)){ const ans=[...new Set(valid.map(a=>String(n-1-a.indexOf(m[1]))))]; if(ans.length!==1) throw new Error('Height solver: not unique'); return ans[0]; }
    if(m = s.match(/Who is the (first|second|third|fourth|fifth) shortest\?/i)){ const ans=[...new Set(valid.map(a=>a[n-ordW[m[1].toLowerCase()]]))]; if(ans.length!==1) throw new Error('Height solver: not unique'); return ans[0]; }
    if(m = s.match(/Who is the (first|second|third|fourth|fifth) tallest\?/i)){ const ans=[...new Set(valid.map(a=>a[ordW[m[1].toLowerCase()]-1]))]; if(ans.length!==1) throw new Error('Height solver: not unique'); return ans[0]; }
    if(m = s.match(/possible height of ([A-Z])\?/i)){
      const ranks=[...new Set(valid.map(a=>a.indexOf(m[1])))];
      if(ranks.length!==1) throw new Error('Height solver: rank not unique');
      const r=ranks[0];
      let lo=-Infinity, hi=Infinity;
      for(const [rk,h] of Object.entries(anchors)){ const k=Number(rk); if(k<r) hi=Math.min(hi,h); if(k>r) lo=Math.max(lo,h); }
      const hits = options.filter(o=>{ const v=numVal(o); return v>lo && v<hi; });
      if(hits.length!==1) throw new Error('Height solver: possible height not unique');
      return hits[0];
    }
    throw new Error('Height solver: query not parsed');
  }
  const directM = s.match(/left to right:\s*([A-Z](?:,\s*[A-Z]){3,})/i);
  if(directM){
    const arr = directM[1].split(',').map(x=>x.trim());
    let m;
    if(m = s.match(/immediately right of ([A-Z])/i)) return arr[arr.indexOf(m[1])+1];
    if(m = s.match(/immediately left of ([A-Z])/i)) return arr[arr.indexOf(m[1])-1];
    if(/middle/i.test(s)) return arr[Math.floor(arr.length/2)];
    throw new Error('Seating solver: direct-order query not parsed');
  }
  const peopleM = s.match(/(?:people|persons|students|friends)\s+([A-Z](?:,\s*[A-Z]){3,})/i) || s.match(/([A-Z](?:,\s*[A-Z]){3,})\s+sit/i);
  if(!peopleM) throw new Error('Seating solver: people list not found');
  const people = peopleM[1].split(',').map(x=>x.trim());
  const circular = /circular/i.test(s);
  const facingOutside = /facing outside|facing outward/i.test(s);
  const facingSouth = /facing south/i.test(s);
  const clueText = (s.split(/Clues?:/i)[1]||'').split(/Who|How many|Which|What/i)[0];
  const clues = clueText.split(/\d+\.\s*/).map(x=>x.trim()).filter(Boolean);
  const n = people.length;
  const leftIdx = (pos)=> circular ? (pos-1+n)%n : pos-1;
  const rightIdx = (pos)=> circular ? (pos+1)%n : pos+1;
  // For a person facing north (linear) or centre (circular), their left is viewer's... define seats left->right as seen facing the row/table:
  // Linear facing north: person's left = seat-1 in left-to-right order? Person facing north: left hand points west = viewer's left when viewer faces north too. Row listed left to right (west to east): immediate left of seat i is i-1. Facing south flips.
  // Circular facing centre: seats numbered clockwise as seen from above; person at seat i facing centre has left = i+1 (clockwise next). Facing outside: left = i-1.
  function relPos(arr, person, dir, steps){
    const i = arr.indexOf(person);
    let d = dir==='left' ? -1 : 1;
    if(circular) d = facingOutside ? d : -d;
    else if(facingSouth) d = -d;
    const j = circular ? ((i + d*steps)%n+n)%n : i + d*steps;
    return (j>=0 && j<n) ? arr[j] : null;
  }
  function clueOk(clue, arr){
    let m; const pos = p=>arr.indexOf(p);
    if(m = clue.match(/^([A-Z]) sits at an end/i)) return pos(m[1])===0||pos(m[1])===n-1;
    if(m = clue.match(/^([A-Z]) does not sit at an end/i)) return pos(m[1])!==0&&pos(m[1])!==n-1;
    if(m = clue.match(/^([A-Z]) sits at the left end/i)) return pos(m[1])===0;
    if(m = clue.match(/^([A-Z]) sits at the right end/i)) return pos(m[1])===n-1;
    if(m = clue.match(/^([A-Z]) and ([A-Z]) sit at the two ends/i)) return (pos(m[1])===0&&pos(m[2])===n-1)||(pos(m[1])===n-1&&pos(m[2])===0);
    if(m = clue.match(/^([A-Z]) sits in the middle/i)) return pos(m[1])===Math.floor(n/2);
    if(m = clue.match(/^([A-Z]) sits immediately to the (left|right) of ([A-Z])/i)) return relPos(arr,m[3],m[2].toLowerCase(),1)===m[1];
    if(m = clue.match(/^([A-Z]) sits (second|third) to the (left|right) of ([A-Z])/i)) return relPos(arr,m[4],m[3].toLowerCase(), m[2].toLowerCase()==='second'?2:3)===m[1];
    if(m = clue.match(/^([A-Z]) sits immediately between ([A-Z]) and ([A-Z])/i)){ const l=relPos(arr,m[1],'left',1), r=relPos(arr,m[1],'right',1); return (l===m[2]&&r===m[3])||(l===m[3]&&r===m[2]); }
    if(m = clue.match(/^([A-Z]) sits somewhere between ([A-Z]) and ([A-Z])/i)){ const a=pos(m[2]),b=pos(m[3]),x=pos(m[1]); return (a<x&&x<b)||(b<x&&x<a); }
    if(m = clue.match(/^([A-Z]) sits to the (left|right) of ([A-Z])/i)){ const x=pos(m[1]), y=pos(m[3]); let left = x<y; if(facingSouth&&!circular) left = x>y; return m[2].toLowerCase()==='left'? left : !left; }
    if(m = clue.match(/^([A-Z]) sits opposite ([A-Z])/i)){ if(n%2!==0) return false; return (pos(m[1])+n/2)%n===pos(m[2]); }
    if(m = clue.match(/^([A-Z]) and ([A-Z]) are neighbours/i) || clue.match(/^([A-Z]) and ([A-Z]) are neighbors/i)){ return relPos(arr,m[1],'left',1)===m[2]||relPos(arr,m[1],'right',1)===m[2]; }
    if(m = clue.match(/^([A-Z]) and ([A-Z]) are not neighbours/i) || clue.match(/^([A-Z]) and ([A-Z]) are not neighbors/i)){ return relPos(arr,m[1],'left',1)!==m[2]&&relPos(arr,m[1],'right',1)!==m[2]; }
    throw new Error('Seating solver: unparsed clue: '+clue);
  }
  let arrangements = permutations(people);
  if(circular) arrangements = arrangements.filter(a=>a[0]===people[0]); // fix rotation
  const valid = arrangements.filter(a=>clues.every(c=>clueOk(c,a)));
  if(valid.length===0) throw new Error('Seating solver: no arrangement satisfies clues');
  // query
  const q = s.split(/Clues?:/i)[1]||s;
  let answerFn=null; let m;
  if(m = q.match(/Who sits immediately to the (left|right) of ([A-Z])/i)) answerFn = a=>relPos(a,m[2],m[1].toLowerCase(),1);
  else if(m = q.match(/Who sits (second|third) to the (left|right) of ([A-Z])/i)) answerFn = a=>relPos(a,m[3],m[2].toLowerCase(), m[1].toLowerCase()==='second'?2:3);
  else if(m = q.match(/Who sits opposite ([A-Z])/i)) answerFn = a=>a[(a.indexOf(m[1])+n/2)%n];
  else if(/Who sits in the middle/i.test(q)) answerFn = a=>a[Math.floor(n/2)];
  else if(m = q.match(/How many (?:people|persons) sit between ([A-Z]) and ([A-Z])/i)) answerFn = a=>String(Math.abs(a.indexOf(m[1])-a.indexOf(m[2]))-1);
  else if(m = q.match(/Who sits at the (left|right) end/i)) answerFn = a=> m[1].toLowerCase()==='left'?a[0]:a[n-1];
  else if(m = q.match(/What is the position of ([A-Z]) from the left/i)) answerFn = a=>String(a.indexOf(m[1])+1);
  if(!answerFn) throw new Error('Seating solver: query not parsed');
  const answers = [...new Set(valid.map(answerFn))];
  if(answers.length!==1) throw new Error('Seating solver: answer not unique across '+valid.length+' valid arrangements: '+answers.join(','));
  return answers[0];
}

/* ---------- dispatcher + answer comparison ---------- */
function solveQuestion(q){
  const [subject, topic, stem, options] = q;
  switch(topic){
    case 'Simplification': return solveSimplification(stem);
    case 'Number Series': {
      if(/wrong number/i.test(stem)){
        const terms = stem.split(':').pop().split(',').map(x=>Number(x.trim()));
        if(terms.length<5 || terms.some(isNaN)) throw new Error('Wrong-number series: terms not parsed');
        const cands=[];
        for(let j=0;j<terms.length;j++){
          const others = terms.map((t,i)=>[i,t]).filter(([i])=>i!==j);
          const [p0,p1,p2]=others.slice(0,3);
          // fit quadratic t = a + b*i + c*i*i through p0,p1,p2
          const det = (p1[0]-p0[0])*(p2[0]*p2[0]-p0[0]*p0[0]) - (p2[0]-p0[0])*(p1[0]*p1[0]-p0[0]*p0[0]);
          if(det===0) continue;
          const b = ((p1[1]-p0[1])*(p2[0]*p2[0]-p0[0]*p0[0]) - (p2[1]-p0[1])*(p1[0]*p1[0]-p0[0]*p0[0]))/det;
          const c = ((p1[0]-p0[0])*(p2[1]-p0[1]) - (p2[0]-p0[0])*(p1[1]-p0[1]))/det;
          const a = p0[1]-b*p0[0]-c*p0[0]*p0[0];
          if(![a,b,c].every(Number.isInteger)) continue;
          if(others.every(([i,t])=>a+b*i+c*i*i===t) && a+b*j+c*j*j!==terms[j]) cands.push(terms[j]);
        }
        if(cands.length!==1) throw new Error('Wrong-number series: '+cands.length+' candidates');
        return cands[0];
      }
      const parts=stem.split(':').pop().split(',').map(x=>x.trim()); const terms=parts.map(p=>p==='?'?null:Number(p)); const r=solveSeries(terms, options); if(r.error) throw new Error(r.error); return r.value;
    }
    case 'Percentage': return solvePercentage(stem);
    case 'Profit & Loss': return solveProfitLoss(stem);
    case 'Simple & Compound Interest': return solveInterest(stem);
    case 'Average': return solveAverage(stem);
    case 'Time & Distance': return solveTimeDistance(stem);
    case 'Coding-Decoding': return solveCoding(stem);
    case 'Direction Sense': return solveDirection(stem);
    case 'Blood Relation': return solveBlood(stem, options);
    case 'Syllogism': return solveSyllogism(stem, options);
    case 'Inequality': return solveInequality(stem, options);
    case 'Series': return solveLetterSeries(stem, options);
    case 'Seating Arrangement': return solveSeating(stem, options);
    default: throw new Error('unknown topic '+topic);
  }
}
function answerMatches(expected, optionText){
  const opt = String(optionText).trim();
  if(expected && typeof expected==='object' && 'unorderedTokens' in expected){
    const key=words=>words.map(w=>w.toLowerCase()).sort().join(' ');
    return key(expected.unorderedTokens)===key(opt.split(/\s+/));
  }
  if(expected && typeof expected==='object' && 'pct' in expected){
    const m = opt.match(/([\d.]+)\s*%\s*(profit|loss|discount|increase|decrease)?/i); if(!m) return false;
    const dec = (m[1].split('.')[1]||'').length;
    const pctOk = Math.abs(Math.round(expected.pct*Math.pow(10,dec))/Math.pow(10,dec) - Number(m[1])) < 1e-9;
    const kindOk = !expected.kind || (m[2]||'').toLowerCase()===expected.kind;
    return pctOk && kindOk;
  }
  if(expected && typeof expected==='object' && 'ratio' in expected){
    const m = opt.match(/([\d.]+)\s*:\s*([\d.]+)/); if(!m) return false;
    return Math.abs(Number(m[1])*expected.ratio[1] - Number(m[2])*expected.ratio[0]) < 1e-6;
  }
  if(typeof expected==='number'){
    const v = numVal(opt); if(isNaN(v)) return false;
    const dec = (String(opt).replace(/,/g,'').match(/\d+\.(\d+)/)||[])[1]?.length || 0;
    return Math.abs(Math.round(expected*Math.pow(10,dec))/Math.pow(10,dec) - v) < 1e-9;
  }
  // text answers
  const norm = x=>String(x).trim().toLowerCase().replace(/\s+/g,' ').replace(/^the\s+/,'');
  if(norm(expected)===norm(opt)) return true;
  // direction + distance combos: compare direction word and numeric part separately
  const dirM = String(expected).match(/^(North-East|North-West|South-East|South-West|North|South|East|West|At the starting point)/);
  if(dirM){
    const oDir = opt.match(/^(North-East|North-West|South-East|South-West|North|South|East|West|At the starting point)/);
    if(!oDir || oDir[1]!==dirM[1]) return false;
    const eNum = String(expected).match(/([\d.]+)\s*km/); const oNum = opt.match(/([\d.]+)\s*km/);
    if(eNum && oNum) return close(Number(eNum[1]), Number(oNum[1]), 0.011);
    return !eNum && !oNum;
  }
  if(/km$/.test(String(expected)) && /km$/.test(opt)) return close(numVal(expected), numVal(opt), 0.011);
  return false;
}
const GENERIC_EXPLANATIONS = ['Find the pattern in consecutive differences, then calculate','Calculate selling price after markup and discount, then compare','Observe the increasing gaps between alphabet positions','Only conclusion II necessarily follows'];
function explanationOk(q, expected){
  const ex = String(q[5]||'');
  if(ex.length < 110) return 'explanation too short ('+ex.length+' chars)';
  for(const g of GENERIC_EXPLANATIONS) if(ex.includes(g)) return 'generic template explanation';
  const sentences = ex.split(/[.;]/).filter(x=>x.trim().length>3);
  if(sentences.length < 2) return 'explanation lacks step-by-step detail';
  if(expected && typeof expected==='object' && 'unorderedTokens' in expected){
    const words=ex.toLowerCase().match(/[a-z]+/g)||[];
    if(!expected.unorderedTokens.every(t=>words.includes(t.toLowerCase()))) return 'explanation does not state all answer tokens';
  } else if(typeof expected==='number'){
    const vals = nums(ex); if(!vals.some(v=>close(v, expected, Math.max(0.011, Math.abs(expected)*0.001)))) return 'explanation does not state the computed answer value';
  } else if(expected && typeof expected==='object' && 'pct' in expected){
    if(!nums(ex).some(v=>close(v, expected.pct, 0.06))) return 'explanation does not state the computed percentage';
  } else {
    const core = String(expected).replace(/[^A-Za-z ]/g,' ').trim().split(/\s+/).filter(w=>w.length>2);
    const exLow = ex.toLowerCase();
    if(core.length && !core.some(w=>exLow.includes(w.toLowerCase()))) return 'explanation does not mention the answer';
    if(!core.length && !ex.includes(String(expected))) return 'explanation does not mention the answer';
  }
  return null;
}
function verifyBank(questions, historyEntries, opts={}){
  const errors=[]; const incorrect=[]; const duplicates=[];
  const expectedCount = opts.expectedCount ?? 100;
  if(!Array.isArray(questions) || questions.length!==expectedCount) errors.push(`question count is ${questions?.length}, expected ${expectedCount}`);
  const topicCounts={}; let quant=0, reasoning=0; const idxDist=[0,0,0,0];
  const seenFp=new Map();
  const hist = (historyEntries||[]).filter(h=> !opts.slot || h.slot!==opts.slot);
  (questions||[]).forEach((q,i)=>{
    const label='Q'+(i+1)+' ('+(q&&q[1])+')';
    if(!Array.isArray(q)||q.length!==6){ errors.push(label+': malformed question entry'); return; }
    const [subject,topic,stem,options,idx,explanation]=q;
    topicCounts[topic]=(topicCounts[topic]||0)+1;
    if(QUANT_TOPICS.includes(topic)){ quant++; if(subject!=='Quantitative Aptitude') errors.push(label+': subject/topic mismatch'); }
    else if(REASON_TOPICS.includes(topic)){ reasoning++; if(subject!=='Reasoning') errors.push(label+': subject/topic mismatch'); }
    else errors.push(label+': unknown topic');
    if(!Array.isArray(options)||options.length!==4) errors.push(label+': must have exactly 4 options');
    else {
      if(new Set(options.map(o=>String(o).trim().toLowerCase())).size!==4) errors.push(label+': options are not distinct');
      if(options.some(o=>!String(o).trim())) errors.push(label+': empty option');
    }
    if(!Number.isInteger(idx)||idx<0||idx>3) errors.push(label+': answer index out of range'); else idxDist[idx]++;
    if(/[\u0900-\u097F]/.test(stem+JSON.stringify(options)+explanation)) errors.push(label+': non-English (Devanagari) text found');
    if(/\(Case \d+\)|Set \d+:/.test(stem)) errors.push(label+': stem uses case/set numbering instead of genuine variation');
    if(String(stem).trim().length<12) errors.push(label+': stem too short');
    // duplicates
    const fp = exactFp(q);
    if(seenFp.has(fp)) duplicates.push(label+': duplicate within bank of Q'+(seenFp.get(fp)+1));
    else seenFp.set(fp,i);
    const dup = isDuplicate({q, key: opts.keys ? opts.keys[i] : null}, hist);
    if(dup.dup) duplicates.push(label+': '+dup.reason+' (history slot '+dup.against.slot+')');
    // independent re-solve
    let expected;
    try { expected = solveQuestion(q); }
    catch(e){ incorrect.push(label+': solver failed: '+e.message); return; }
    if(!answerMatches(expected, options[idx])) incorrect.push(label+': marked answer "'+options[idx]+'" but independent solution is "'+JSON.stringify(expected)+'"');
    const matchCount = options.filter(o=>answerMatches(expected,o)).length;
    if(matchCount!==1) incorrect.push(label+': '+matchCount+' options match the independent solution (must be exactly 1)');
    const exErr = explanationOk(q, expected);
    if(exErr) errors.push(label+': '+exErr);
  });
  if(quant!==50||reasoning!==50) errors.push(`section split is Quant ${quant} / Reasoning ${reasoning}, expected 50/50`);
  for(const t of ALL_TOPICS){ const c=topicCounts[t]||0; if(c<5||c>10) errors.push(`topic ${t} has ${c} questions (expected 5-10, all 14 topics covered)`); }
  idxDist.forEach((c,i)=>{ if(c<12||c>38) errors.push(`answer index ${i} used ${c} times (expected balanced 12-38)`); });
  // Difficulty policy (user, 7 Dec 2026): hard-focused bank, no easy questions.
  const diff = opts.difficulty || null;
  if(diff){
    const e=diff.easy||0, m=diff.moderate||0, d=diff.difficult||0;
    if(e!==0) errors.push(`difficulty policy violated: easy count is ${e}, expected 0 (hard-focused bank, no easy questions)`);
    if(d<60) errors.push(`difficulty policy violated: difficult count is ${d}, expected at least 60`);
    if(e+m+d!==(questions||[]).length) errors.push('difficulty counts do not sum to question count');
  }
  const checksum = sha(JSON.stringify(questions));
  return { ok: errors.length===0 && incorrect.length===0 && duplicates.length===0, errors, incorrect, duplicates,
    stats:{ total:(questions||[]).length, quant, reasoning, topics:topicCounts, answerIndexDistribution:idxDist, checksum } };
}
function bankFromHtml(html){
  const m = html.match(/const WEEKLY_QUESTIONS=(\[.*?\]);\n/s);
  if(!m) throw new Error('WEEKLY_QUESTIONS block not found in index.html');
  return JSON.parse(m[1]);
}
if(require.main===module){
  const args = process.argv.slice(2);
  const slotArg = (args.find(a=>a.startsWith('--slot='))||'').split('=')[1] || null;
  const bankArg = (args.find(a=>a.startsWith('--bank='))||'').split('=')[1] || null;
  let questions, meta=null;
  if(bankArg){ questions = JSON.parse(fs.readFileSync(bankArg,'utf8')); }
  else { questions = bankFromHtml(fs.readFileSync('index.html','utf8')); try{ meta=JSON.parse(fs.readFileSync('weekly-update.json','utf8')); }catch(e){} }
  let history=[]; try{ history=JSON.parse(fs.readFileSync('question-history.json','utf8')).entries||[]; }catch(e){}
  const slot = slotArg || meta?.slot || null;
  const report = verifyBank(questions, history, {slot, difficulty: meta?.difficulty});
  if(meta){
    if(!meta.difficulty) report.errors.push('weekly-update.json difficulty missing');
    if(meta.question_count!==questions.length) report.errors.push('weekly-update.json question_count does not match bank');
    if(meta.checksum && meta.checksum!==report.stats.checksum) report.errors.push('weekly-update.json checksum does not match bank checksum');
    if(meta.quant_count!==undefined && meta.quant_count!==report.stats.quant) report.errors.push('weekly-update.json quant_count mismatch');
    if(meta.reasoning_count!==undefined && meta.reasoning_count!==report.stats.reasoning) report.errors.push('weekly-update.json reasoning_count mismatch');
    report.ok = report.ok && report.errors.length===0;
  }
  report.slot = slot;
  console.log(JSON.stringify(report,null,2));
  process.exit(report.ok?0:1);
}
module.exports = { verifyBank, solveQuestion, answerMatches, bankFromHtml, QUANT_TOPICS, REASON_TOPICS, ALL_TOPICS };
