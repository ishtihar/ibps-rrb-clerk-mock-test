'use strict';
/* RRB Clerk daily question generator (v2).
   Builds 100 genuinely new questions (50 Quant + 50 Reasoning, 14 topics) for one slot,
   rejects anything that duplicates question-history.json (exact fingerprint, structural
   family-variant key, or near-duplicate stem), independently re-solves every question with
   scripts/verify_questions.js, and only then writes index.html, weekly-update.json and
   question-history.json. Usage: node scripts/daily_questions.js [--slot=2026-12-06-10AM] [--force]
   Default slot = latest due slot in Asia/Kolkata (10:00 / 18:00). If the target slot is
   already published and passes verification, exits without changes (idempotent). */
const fs = require('fs');
const { sha, isDuplicate, historyEntry, NAMES } = require('./fingerprint');
const { verifyBank, solveQuestion, answerMatches, bankFromHtml, QUANT_TOPICS, REASON_TOPICS } = require('./verify_questions');

const GENERATOR_VERSION = '2.2.2';
function mulberry32(seed){ return function(){ seed|=0; seed=seed+0x6D2B79F5|0; let t=Math.imul(seed^seed>>>15,1|seed); t=t+Math.imul(t^t>>>7,61|t)^t; return ((t^t>>>14)>>>0)/4294967296; }; }
function seedFrom(str){ let h=2166136261; for(const c of str){ h^=c.charCodeAt(0); h=Math.imul(h,16777619); } return h>>>0; }
let rng;
const ri=(a,b)=>a+Math.floor(rng()*(b-a+1));
const gcd=(a,b)=> b===0?Math.abs(a):gcd(b,a%b);
const pick=a=>a[Math.floor(rng()*a.length)];
const shuffle=a=>{ const x=[...a]; for(let i=x.length-1;i>0;i--){ const j=Math.floor(rng()*(i+1)); [x[i],x[j]]=[x[j],x[i]]; } return x; };
const fmt=n=> Number.isInteger(n)?String(n):String(Math.round(n*100)/100);
const fmt1=n=> (Math.round(n*100)/100).toFixed(2); // 2dp: explanations must state the computed value precisely enough for the verifier's tolerance
const money=n=>{ const v=Math.round(n*100)/100; return 'Rs. '+(Number.isInteger(v)? v.toLocaleString('en-IN') : v.toLocaleString('en-IN',{minimumFractionDigits:2,maximumFractionDigits:2})); };
function numOptions(ans, offsets, format){
  const f = format || (v=>fmt(v));
  const vals=[ans]; const seen=new Set([f(ans)]);
  for(const off of shuffle(offsets)){
    const v = typeof off==='function'? off(ans) : ans+off;
    if(v===ans || (typeof v==='number' && v<0)) continue;
    const s=f(v); if(seen.has(s)) continue; seen.add(s); vals.push(v);
    if(vals.length===4) break;
  }
  if(vals.length<4) throw new Error('distractor generation failed');
  return vals.map(f);
}
function buildQ(subject, topic, stem, answerText, distractorTexts, explanation, key, difficulty){
  const opts = shuffle([answerText, ...distractorTexts]);
  if(new Set(opts.map(o=>String(o).trim().toLowerCase())).size!==4) throw new Error('non-distinct options: '+stem);
  return { q:[subject, topic, stem, opts.map(String), opts.indexOf(answerText), explanation], key, difficulty };
}
const Q='Quantitative Aptitude', R='Reasoning';
const name2=()=>{ const a=pick(NAMES); let b=pick(NAMES); while(b===a) b=pick(NAMES); return [a,b]; };

/* ================= Simplification ================= */
const simplificationFamilies = [
  ()=>{ // bracket shapes: (a op b) x c op d and a x (b op c) op d
    const shapes=[
      {id:'add-mul-sub', make:(a,b,c,d)=>({stem:`(${a} + ${b}) × ${c} − ${d} = ?`, v:(a+b)*c-d, steps:[`${a} + ${b} = ${a+b}`,`${a+b} × ${c} = ${(a+b)*c}`,`${(a+b)*c} − ${d} = ${(a+b)*c-d}`]})},
      {id:'sub-mul-add', make:(a,b,c,d)=>({stem:`(${a} − ${b}) × ${c} + ${d} = ?`, v:(a-b)*c+d, steps:[`${a} − ${b} = ${a-b}`,`${a-b} × ${c} = ${(a-b)*c}`,`${(a-b)*c} + ${d} = ${(a-b)*c+d}`]})},
      {id:'add-mul-add', make:(a,b,c,d)=>({stem:`(${a} + ${b}) × ${c} + ${d} = ?`, v:(a+b)*c+d, steps:[`${a} + ${b} = ${a+b}`,`${a+b} × ${c} = ${(a+b)*c}`,`${(a+b)*c} + ${d} = ${(a+b)*c+d}`]})},
      {id:'sub-mul-sub', make:(a,b,c,d)=>({stem:`(${a} − ${b}) × ${c} − ${d} = ?`, v:(a-b)*c-d, steps:[`${a} − ${b} = ${a-b}`,`${a-b} × ${c} = ${(a-b)*c}`,`${(a-b)*c} − ${d} = ${(a-b)*c-d}`]})},
      {id:'mul-sub-add', make:(a,b,c,d)=>({stem:`${c} × (${a} − ${b}) + ${d} = ?`, v:c*(a-b)+d, steps:[`${a} − ${b} = ${a-b}`,`${c} × ${a-b} = ${c*(a-b)}`,`${c*(a-b)} + ${d} = ${c*(a-b)+d}`]})},
      {id:'mul-add-sub', make:(a,b,c,d)=>({stem:`${c} × (${a} + ${b}) − ${d} = ?`, v:c*(a+b)-d, steps:[`${a} + ${b} = ${a+b}`,`${c} × ${a+b} = ${c*(a+b)}`,`${c*(a+b)} − ${d} = ${c*(a+b)-d}`]})},
      {id:'mul-add-add', make:(a,b,c,d)=>({stem:`${c} × (${a} + ${b}) + ${d} = ?`, v:c*(a+b)+d, steps:[`${a} + ${b} = ${a+b}`,`${c} × ${a+b} = ${c*(a+b)}`,`${c*(a+b)} + ${d} = ${c*(a+b)+d}`]})},
      {id:'add-div-mul', make:(a,b,c,d)=>{ const q=a+b; return {stem:`(${q*c} ÷ ${c}) × ${d} − ${b} = ?`, v:q*d-b, steps:[`${q*c} ÷ ${c} = ${q}`,`${q} × ${d} = ${q*d}`,`${q*d} − ${b} = ${q*d-b}`]}; }},
      {id:'add-div-add', make:(a,b,c,d)=>{ const q=a+b; return {stem:`(${q*c} ÷ ${c}) + ${d} × ${b} = ?`, v:q+d*b, steps:[`${q*c} ÷ ${c} = ${q}`,`${d} × ${b} = ${d*b}`,`${q} + ${d*b} = ${q+d*b}`]}; }},
      {id:'sub-div-mul', make:(a,b,c,d)=>{ const q=a-b; return {stem:`(${q*c} ÷ ${c}) × ${d} + ${b} = ?`, v:q*d+b, steps:[`${q*c} ÷ ${c} = ${q}`,`${q} × ${d} = ${q*d}`,`${q*d} + ${b} = ${q*d+b}`]}; }},
      {id:'two-brackets-add', make:(a,b,c,d)=>({stem:`(${a} + ${b}) + (${c} × ${d}) = ?`, v:(a+b)+c*d, steps:[`${a} + ${b} = ${a+b}`,`${c} × ${d} = ${c*d}`,`${a+b} + ${c*d} = ${(a+b)+c*d}`]})},
      {id:'two-brackets-sub', make:(a,b,c,d)=>({stem:`(${a} × ${c}) − (${b} + ${d}) = ?`, v:a*c-(b+d), steps:[`${a} × ${c} = ${a*c}`,`${b} + ${d} = ${b+d}`,`${a*c} − ${b+d} = ${a*c-(b+d)}`]})},
      {id:'mul-sub-sub', make:(a,b,c,d)=>({stem:`${c} × (${a} − ${b}) − ${d} = ?`, v:c*(a-b)-d, steps:[`${a} − ${b} = ${a-b}`,`${c} × ${a-b} = ${c*(a-b)}`,`${c*(a-b)} − ${d} = ${c*(a-b)-d}`]})},
    ];
    const sh=pick(shapes); const a=ri(18,64), b=ri(4,15), c=ri(3,9), d=ri(5,20);
    const r=sh.make(a,b,c,d);
    return buildQ(Q,'Simplification',r.stem, fmt(r.v), numOptions(r.v,[c*2,-c,c+7,-11]).slice(1),
      `Step 1: Solve the bracket first: ${r.steps[0]}. Step 2: ${r.steps[1]}. Step 3: ${r.steps[2]}. Always follow the BODMAS order: brackets first, then powers and roots, then division and multiplication, and finally addition and subtraction. Therefore, the answer is ${r.v}.`,
      'simplification:bracket-'+sh.id,'easy'); },
  ()=>{ // powers and roots shapes
    const shapes=[
      {id:'square-plus-product', make:()=>{ const a=ri(7,19), b=ri(3,12), c=ri(4,15); return {stem:`${a}² + ${b} × ${c} = ?`, v:a*a+b*c, steps:[`${a}² = ${a*a}`,`${b} × ${c} = ${b*c}`,`${a*a} + ${b*c} = ${a*a+b*c}`]}; }},
      {id:'square-minus-product', make:()=>{ const a=ri(11,25), b=ri(3,9), c=ri(4,12); return {stem:`${a}² − ${b} × ${c} = ?`, v:a*a-b*c, steps:[`${a}² = ${a*a}`,`${b} × ${c} = ${b*c}`,`${a*a} − ${b*c} = ${a*a-b*c}`]}; }},
      {id:'cube-plus-product', make:()=>{ const a=ri(3,8), b=ri(3,11), c=ri(4,13); return {stem:`${a}³ + ${b} × ${c} = ?`, v:a**3+b*c, steps:[`${a}³ = ${a**3}`,`${b} × ${c} = ${b*c}`,`${a**3} + ${b*c} = ${a**3+b*c}`]}; }},
      {id:'sqrt-plus-square', make:()=>{ const root=ri(9,24), b=ri(4,13); return {stem:`√${root*root} + ${b}² = ?`, v:root+b*b, steps:[`√${root*root} = ${root}`,`${b}² = ${b*b}`,`${root} + ${b*b} = ${root+b*b}`]}; }},
      {id:'sqrt-times-plus', make:()=>{ const root=ri(6,20), b=ri(3,9), c=ri(4,18); return {stem:`√${root*root} × ${b} + ${c} = ?`, v:root*b+c, steps:[`√${root*root} = ${root}`,`${root} × ${b} = ${root*b}`,`${root*b} + ${c} = ${root*b+c}`]}; }},
      {id:'square-plus-square-plus', make:()=>{ const a=ri(5,15), b=ri(4,12), c=ri(3,20); return {stem:`${a}² + ${b}² + ${c} = ?`, v:a*a+b*b+c, steps:[`${a}² = ${a*a} and ${b}² = ${b*b}`,`${a*a} + ${b*b} = ${a*a+b*b}`,`${a*a+b*b} + ${c} = ${a*a+b*b+c}`]}; }},
      {id:'sqrt-product', make:()=>{ const r=ri(6,20), b=ri(3,12), c=ri(2,9); return {stem:`√${r*r} × ${b} − ${c} = ?`, v:r*b-c, steps:[`√${r*r} = ${r}`,`${r} × ${b} = ${r*b}`,`${r*b} − ${c} = ${r*b-c}`]}; }},
      {id:'cube-plus-square', make:()=>{ const a=ri(3,8), b=ri(4,12); return {stem:`${a}³ + ${b}² = ?`, v:a**3+b*b, steps:[`${a}³ = ${a**3}`,`${b}² = ${b*b}`,`${a**3} + ${b*b} = ${a**3+b*b}`]}; }},
      {id:'sqrt-difference', make:()=>{ const r1=ri(12,25), r2=ri(4,10), c=ri(3,15); return {stem:`√${r1*r1} − √${r2*r2} + ${c} = ?`, v:r1-r2+c, steps:[`√${r1*r1} = ${r1} and √${r2*r2} = ${r2}`,`${r1} − ${r2} = ${r1-r2}`,`${r1-r2} + ${c} = ${r1-r2+c}`]}; }},
      {id:'square-plus-square', make:()=>{ const a=ri(6,18), b=ri(5,16); return {stem:`${a}² + ${b}² = ?`, v:a*a+b*b, steps:[`${a}² = ${a*a}`,`${b}² = ${b*b}`,`${a*a} + ${b*b} = ${a*a+b*b}`]}; }},
      {id:'square-of-sum-minus', make:()=>{ const a=ri(5,14), b=ri(2,9), c=ri(3,20); return {stem:`(${a} + ${b})² − ${c} = ?`, v:(a+b)**2-c, steps:[`${a} + ${b} = ${a+b}`,`${a+b}² = ${(a+b)**2}`,`${(a+b)**2} − ${c} = ${(a+b)**2-c}`]}; }},
      {id:'diff-of-squares-form', make:()=>{ const a=ri(9,25), b=ri(2,7), c=ri(3,14); return {stem:`(${a} + ${b}) × (${a} − ${b}) + ${c} = ?`, v:(a+b)*(a-b)+c, steps:[`${a} + ${b} = ${a+b} and ${a} − ${b} = ${a-b}`,`${a+b} × ${a-b} = ${(a+b)*(a-b)}`,`${(a+b)*(a-b)} + ${c} = ${(a+b)*(a-b)+c}`]}; }},
    ];
    const sh=pick(shapes); const r=sh.make();
    return buildQ(Q,'Simplification',r.stem, fmt(r.v), numOptions(r.v,[7,-7,13,-13]).slice(1),
      `Step 1: ${r.steps[0]}. Step 2: ${r.steps[1]}. Step 3: ${r.steps[2]}. Remember: a square means the number multiplied by itself, a cube means the number multiplied by itself three times, and a square root reverses squaring. Therefore, the answer is ${r.v}.`,
      'simplification:powers-'+sh.id, sh.id.includes('diff')?'difficult':'moderate'); },
  ()=>{ // percent-of shapes
    const b=pick([160,200,240,250,300,320,400,500,600,800]);
    const shapes=[
      {id:'percent-sum', make:()=>{ const p1=pick([10,15,20,25,30,40]), p2=pick([5,10,15,20,25]); return {stem:`${p1}% of ${b} + ${p2}% of ${b} = ?`, v:b*p1/100+b*p2/100, steps:[`${p1}% of ${b} = ${fmt(b*p1/100)}`,`${p2}% of ${b} = ${fmt(b*p2/100)}`,`${fmt(b*p1/100)} + ${fmt(b*p2/100)} = ${fmt(b*p1/100+b*p2/100)}`]}; }},
      {id:'percent-difference', make:()=>{ const p1=pick([20,25,30,35,40,45]), p2=pick([5,10,15]); return {stem:`${p1}% of ${b} − ${p2}% of ${b} = ?`, v:b*p1/100-b*p2/100, steps:[`${p1}% of ${b} = ${fmt(b*p1/100)}`,`${p2}% of ${b} = ${fmt(b*p2/100)}`,`${fmt(b*p1/100)} − ${fmt(b*p2/100)} = ${fmt(b*p1/100-b*p2/100)}`]}; }},
      {id:'percent-plus-number', make:()=>{ const p1=pick([15,20,25,30,40]), c=ri(5,40); return {stem:`${p1}% of ${b} + ${c} = ?`, v:b*p1/100+c, steps:[`${p1}% of ${b} = ${fmt(b*p1/100)}`,`Add ${c}: ${fmt(b*p1/100)} + ${c}`,`Total = ${fmt(b*p1/100+c)}`]}; }},
      {id:'percent-times', make:()=>{ const p1=pick([20,25,40,50]), c=ri(2,6); return {stem:`${p1}% of ${b} × ${c} = ?`, v:b*p1/100*c, steps:[`${p1}% of ${b} = ${fmt(b*p1/100)}`,`Multiply by ${c}: ${fmt(b*p1/100)} × ${c}`,`Total = ${fmt(b*p1/100*c)}`]}; }},
      {id:'percent-minus-number', make:()=>{ const p1=pick([25,30,40,50,60]), c=ri(5,30); return {stem:`${p1}% of ${b} − ${c} = ?`, v:b*p1/100-c, steps:[`${p1}% of ${b} = ${fmt(b*p1/100)}`,`Subtract ${c}: ${fmt(b*p1/100)} − ${c}`,`Total = ${fmt(b*p1/100-c)}`]}; }},
      {id:'percent-two-bases', make:()=>{ const b2=pick([120,150,200,250,300]); const p1=pick([20,25,40]), p2=pick([10,20,30]); return {stem:`${p1}% of ${b} + ${p2}% of ${b2} = ?`, v:b*p1/100+b2*p2/100, steps:[`${p1}% of ${b} = ${fmt(b*p1/100)}`,`${p2}% of ${b2} = ${fmt(b2*p2/100)}`,`${fmt(b*p1/100)} + ${fmt(b2*p2/100)} = ${fmt(b*p1/100+b2*p2/100)}`]}; }},
    ];
    const sh=pick(shapes); const r=sh.make();
    return buildQ(Q,'Simplification',r.stem, fmt(r.v), numOptions(r.v,[b/20,-b/20,b/10,-b/10]).slice(1),
      `Step 1: ${r.steps[0]}. Step 2: ${r.steps[1]}. Step 3: ${r.steps[2]}. Remember: x% of a number means x divided by 100, multiplied by that number, so always convert the percentage before combining terms. Therefore, the answer is ${fmt(r.v)}.`,
      'simplification:'+sh.id+'-'+r.stem.replace(/[^0-9%]/g,'').slice(0,12),'easy'); },
  ()=>{ // missing-number shapes
    const shapes=[
      {id:'missing-mul-add', make:()=>{ const a=ri(3,9), x=ri(6,18), b=ri(4,25); return {stem:`${a} × ? + ${b} = ${a*x+b}`, v:x, steps:[`${a} × ? = ${a*x+b} − ${b} = ${a*x}`,`? = ${a*x} ÷ ${a} = ${x}`,`Check: ${a} × ${x} + ${b} = ${a*x+b}`]}; }},
      {id:'missing-mul-sub', make:()=>{ const x=ri(5,16), a=ri(3,9), b=ri(3,20); return {stem:`? × ${a} − ${b} = ${x*a-b}`, v:x, steps:[`? × ${a} = ${x*a-b} + ${b} = ${x*a}`,`? = ${x*a} ÷ ${a} = ${x}`,`Check: ${x} × ${a} − ${b} = ${x*a-b}`]}; }},
      {id:'missing-add', make:()=>{ const x=ri(15,90), b=ri(10,60); return {stem:`? + ${b} = ${x+b}. Find the value of ?`, v:x, steps:[`? = ${x+b} − ${b}`,`? = ${x}`,`Check: ${x} + ${b} = ${x+b}`]}; }},
      {id:'missing-square', make:()=>{ const a=ri(4,20); return {stem:`?² = ${a*a}. Find the value of ?`, v:a, steps:[`Take the square root of both sides: ? = √${a*a}`,`√${a*a} = ${a} because ${a} × ${a} = ${a*a}`,`Only the positive value fits the options`]}; }},
      {id:'missing-sqrt', make:()=>{ const a=ri(4,18); return {stem:`√? = ${a}. Find the value of ?`, v:a*a, steps:[`Square both sides: ? = ${a}²`,`${a}² = ${a*a}`,`Check: √${a*a} = ${a}`]}; }},
      {id:'missing-divisor', make:()=>{ const x=ri(3,12), q=ri(4,20); return {stem:`${x*q} ÷ ? = ${q}. Find the value of ?`, v:x, steps:[`? = ${x*q} ÷ ${q}`,`? = ${x}`,`Check: ${x*q} ÷ ${x} = ${q}`]}; }},
      {id:'missing-mul-add2', make:()=>{ const a=ri(4,12), x=ri(5,15), b=ri(6,30); return {stem:`? × ${a} + ${b} = ${x*a+b}`, v:x, steps:[`? × ${a} = ${x*a+b} − ${b} = ${x*a}`,`? = ${x*a} ÷ ${a} = ${x}`,`Check: ${x} × ${a} + ${b} = ${x*a+b}`]}; }},
      {id:'missing-sub', make:()=>{ const x=ri(20,90), b=ri(5,40); return {stem:`? − ${b} = ${x-b}. Find the value of ?`, v:x, steps:[`? = ${x-b} + ${b}`,`? = ${x}`,`Check: ${x} − ${b} = ${x-b}`]}; }},
      {id:'missing-div-dividend', make:()=>{ const x=ri(4,15), q=ri(3,12); return {stem:`? ÷ ${q} = ${x}. Find the value of ?`, v:x*q, steps:[`? = ${x} × ${q}`,`? = ${x*q}`,`Check: ${x*q} ÷ ${q} = ${x}`]}; }},
      {id:'missing-bracket', make:()=>{ const a=ri(3,9), x=ri(5,15), b=ri(2,10); return {stem:`${a} × (? + ${b}) = ${a*(x+b)}`, v:x, steps:[`? + ${b} = ${a*(x+b)} ÷ ${a} = ${x+b}`,`? = ${x+b} − ${b} = ${x}`,`Check: ${a} × (${x} + ${b}) = ${a*(x+b)}`]}; }},
    ];
    const sh=pick(shapes); const r=sh.make();
    return buildQ(Q,'Simplification',r.stem, fmt(r.v), numOptions(r.v,[1,-1,2,-2]).slice(1),
      `Step 1: ${r.steps[0]}. Step 2: ${r.steps[1]}. Step 3: ${r.steps[2]}. Work backwards using inverse operations: undo addition with subtraction, multiplication with division, and squaring with a square root, to isolate the unknown value. Therefore, the answer is ${r.v}.`,
      'simplification:'+sh.id,'moderate'); },
  ()=>{ // BODMAS chains with operator permutations
    const shapes=[
      {id:'add-mul-sub-div', make:()=>{ const a=ri(12,48), b=ri(3,9), c=ri(3,8), e=ri(2,6), d=e*ri(2,8); return {stem:`${a} + ${b} × ${c} − ${d} ÷ ${e} = ?`, v:a+b*c-d/e, steps:[`${d} ÷ ${e} = ${d/e} and ${b} × ${c} = ${b*c}`,`${a} + ${b*c} − ${d/e}`,`Result = ${a+b*c-d/e}`]}; }},
      {id:'sub-mul-add-div', make:()=>{ const a=ri(30,80), b=ri(3,8), c=ri(3,7), e=ri(2,5), d=e*ri(2,9); return {stem:`${a} − ${b} × ${c} + ${d} ÷ ${e} = ?`, v:a-b*c+d/e, steps:[`${b} × ${c} = ${b*c} and ${d} ÷ ${e} = ${d/e}`,`${a} − ${b*c} + ${d/e}`,`Result = ${a-b*c+d/e}`]}; }},
      {id:'mul-add-div-sub', make:()=>{ const a=ri(4,12), b=ri(5,15), e=ri(2,6), d=e*ri(3,10), f=ri(3,20); return {stem:`${a} × ${b} + ${d} ÷ ${e} − ${f} = ?`, v:a*b+d/e-f, steps:[`${a} × ${b} = ${a*b} and ${d} ÷ ${e} = ${d/e}`,`${a*b} + ${d/e} − ${f}`,`Result = ${a*b+d/e-f}`]}; }},
      {id:'div-mul-add-sub', make:()=>{ const e=ri(2,8), q=ri(5,15), b=ri(3,9), c=ri(4,12), f=ri(3,15); return {stem:`${e*q} ÷ ${e} × ${b} + ${c} − ${f} = ?`, v:q*b+c-f, steps:[`${e*q} ÷ ${e} = ${q}`,`${q} × ${b} = ${q*b}`,`${q*b} + ${c} − ${f} = ${q*b+c-f}`]}; }},
      {id:'nested-bracket', make:()=>{ const a=ri(3,9), b=ri(8,20), c=ri(9,25), d=ri(2,7); return {stem:`${a} × [${b} + (${c} − ${d})] = ?`, v:a*(b+(c-d)), steps:[`${c} − ${d} = ${c-d}`,`${b} + ${c-d} = ${b+c-d}`,`${a} × ${b+c-d} = ${a*(b+c-d)}`]}; }},
      {id:'nested-bracket-sub', make:()=>{ const a=ri(3,8), b=ri(15,30), c=ri(3,10), d=ri(2,6); return {stem:`${a} × [${b} − (${c} + ${d})] = ?`, v:a*(b-(c+d)), steps:[`${c} + ${d} = ${c+d}`,`${b} − ${c+d} = ${b-c-d}`,`${a} × ${b-c-d} = ${a*(b-c-d)}`]}; }},
      {id:'five-term-mul-add-sub-div', make:()=>{ const a=ri(3,9), b=ri(4,12), c=ri(5,20), e=ri(2,6), d=e*ri(2,8), f=ri(2,10); return {stem:`${a} × ${b} + ${c} − ${d} ÷ ${e} + ${f} = ?`, v:a*b+c-d/e+f, steps:[`${a} × ${b} = ${a*b} and ${d} ÷ ${e} = ${d/e}`,`${a*b} + ${c} − ${d/e} + ${f}`,`Result = ${a*b+c-d/e+f}`]}; }},
      {id:'bracket-mul-plus-mul', make:()=>{ const a=ri(6,20), b=ri(3,10), c=ri(3,8), d=ri(4,12), e=ri(3,9); return {stem:`(${a} − ${b}) × ${c} + ${d} × ${e} = ?`, v:(a-b)*c+d*e, steps:[`${a} − ${b} = ${a-b}`,`${a-b} × ${c} = ${(a-b)*c} and ${d} × ${e} = ${d*e}`,`${(a-b)*c} + ${d*e} = ${(a-b)*c+d*e}`]}; }},
    ];
    const sh=pick(shapes); const r=sh.make();
    return buildQ(Q,'Simplification',r.stem, fmt(r.v), numOptions(r.v,[6,-6,11,-11]).slice(1),
      `Step 1: Apply BODMAS: ${r.steps[0]}. Step 2: ${r.steps[1]}. Step 3: ${r.steps[2]}. The BODMAS order is brackets, powers and roots, division and multiplication from left to right, and finally addition and subtraction from left to right. Therefore, the answer is ${r.v}.`,
      'simplification:bodmas-'+sh.id,'moderate'); },
  ()=>{ // fractions and decimals
    const shapes=[
      {id:'fraction-of-plus', make:()=>{ const den=pick([4,5,8,10]), num=pick([1,3,5,7]), base=den*ri(6,20), add=ri(3,20); return {stem:`${num}/${den} of ${base} + ${add} = ?`, v:base*num/den+add, steps:[`${base} ÷ ${den} = ${base/den}`,`${base/den} × ${num} = ${base*num/den}`,`${base*num/den} + ${add} = ${base*num/den+add}`]}; }},
      {id:'fraction-of-minus', make:()=>{ const den=pick([4,5,8]), num=pick([3,5,7]), base=den*ri(8,24), sub=ri(3,15); return {stem:`${num}/${den} of ${base} − ${sub} = ?`, v:base*num/den-sub, steps:[`${base} ÷ ${den} = ${base/den}`,`${base/den} × ${num} = ${base*num/den}`,`${base*num/den} − ${sub} = ${base*num/den-sub}`]}; }},
      {id:'decimal-mul-add', make:()=>{ const a=ri(12,48)/10, b=ri(3,9), c=ri(15,75)/10; return {stem:`${fmt(a)} × ${b} + ${fmt(c)} = ?`, v:a*b+c, steps:[`${fmt(a)} × ${b} = ${fmt(a*b)}`,`Add ${fmt(c)}: ${fmt(a*b)} + ${fmt(c)}`,`Total = ${fmt(a*b+c)}`]}; }},
      {id:'decimal-mul-sub', make:()=>{ const a=ri(25,90)/10, b=ri(3,8), c=ri(10,50)/10; return {stem:`${fmt(a)} × ${b} − ${fmt(c)} = ?`, v:a*b-c, steps:[`${fmt(a)} × ${b} = ${fmt(a*b)}`,`Subtract ${fmt(c)}: ${fmt(a*b)} − ${fmt(c)}`,`Total = ${fmt(a*b-c)}`]}; }},
      {id:'fraction-sum-times', make:()=>{ const e=pick([4,6,8,10]); return {stem:`(1/2 + 1/4) × ${e*4} = ?`, v:(0.5+0.25)*e*4, steps:[`1/2 + 1/4 = 3/4`,`3/4 × ${e*4} = ${e*4} × 3 ÷ 4`,`Result = ${(0.5+0.25)*e*4}`]}; }},
    ];
    const sh=pick(shapes); const r=sh.make();
    return buildQ(Q,'Simplification',r.stem, fmt(r.v), numOptions(r.v,[4,-4,9,-9]).slice(1),
      `Step 1: ${r.steps[0]}. Step 2: ${r.steps[1]}. Step 3: ${r.steps[2]}. Convert fractions and decimals carefully, complete multiplication before addition or subtraction, and keep track of decimal places in the final value. Therefore, the answer is ${fmt(r.v)}.`,
      'simplification:'+sh.id,'moderate'); },
];
/* ================= Number Series ================= */
function seriesQ(terms, ans, explanation, key, difficulty){
  const stem = 'Find the next number: '+terms.join(', ')+', ?';
  const offs = shuffle([2,-2,3,-3,5,-5,10,-10,1,-1]);
  return buildQ(Q,'Number Series',stem, fmt(ans), numOptions(ans, offs).slice(1), explanation, key, difficulty);
}
const numberSeriesFamilies = [
  ()=>{ const a=ri(2,9), b=ri(1,9); const t=[ri(2,8)]; for(let i=0;i<4;i++) t.push(t[i]*a+b); const ans=t[4]*a+b;
    return seriesQ(t, ans, `Step 1: Each term is multiplied by ${a} and then ${b} is added. Step 2: Check: ${t[0]} × ${a} + ${b} = ${t[1]}, and ${t[1]} × ${a} + ${b} = ${t[2]}. Step 3: Apply the same rule to ${t[4]}: ${t[4]} × ${a} + ${b} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:mul-add-${a}-${b}`,'moderate'); },
  ()=>{ const a=ri(2,4), b=ri(1,6); const t=[ri(2,9)]; for(let i=0;i<4;i++) t.push(t[i]*a-b); const ans=t[4]*a-b;
    return seriesQ(t, ans, `Step 1: Each term is multiplied by ${a} and then ${b} is subtracted. Step 2: Check: ${t[0]} × ${a} − ${b} = ${t[1]}, and ${t[1]} × ${a} − ${b} = ${t[2]}. Step 3: Apply the same rule to ${t[4]}: ${t[4]} × ${a} − ${b} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:mul-sub-${a}-${b}`,'moderate'); },
  ()=>{ const m=ri(2,3), c=ri(-2,3); const t=[ri(1,5)]; for(let i=0;i<4;i++) t.push(t[i]*(m+i)+c); const ans=t[4]*(m+4)+c;
    return seriesQ(t, ans, `Step 1: The multiplier increases by 1 at every step: ×${m}, ×${m+1}, ×${m+2}, ×${m+3}${c?`, with ${c>0?'+':''}${c} added each time`:''}. Step 2: Check: ${t[0]} × ${m}${c?` ${c>0?'+':'−'} ${Math.abs(c)}`:''} = ${t[1]}. Step 3: The next multiplier is ${m+4}: ${t[4]} × ${m+4}${c?` ${c>0?'+':'−'} ${Math.abs(c)}`:''} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:mul-increasing-${m}-${c}`,'difficult'); },
  ()=>{ const s=ri(1,4); const t=[]; let cur=ri(1,10); t.push(cur); for(let i=0;i<4;i++){ cur+=(s+i)*(s+i); t.push(cur); } const ans=cur+(s+4)*(s+4);
    return seriesQ(t, ans, `Step 1: Look at the differences: ${t[1]-t[0]}, ${t[2]-t[1]}, ${t[3]-t[2]}, ${t[4]-t[3]}. Step 2: These are consecutive squares: ${s}², ${s+1}², ${s+2}², ${s+3}². Step 3: Add the next square ${s+4}² = ${(s+4)*(s+4)}: ${t[4]} + ${(s+4)*(s+4)} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:add-squares-${s}`,'moderate'); },
  ()=>{ const s=ri(1,3); const t=[]; let cur=ri(1,8); t.push(cur); for(let i=0;i<4;i++){ cur+=(s+i)**3; t.push(cur); } const ans=cur+(s+4)**3;
    return seriesQ(t, ans, `Step 1: Look at the differences: ${t[1]-t[0]}, ${t[2]-t[1]}, ${t[3]-t[2]}, ${t[4]-t[3]}. Step 2: These are consecutive cubes: ${s}³, ${s+1}³, ${s+2}³, ${s+3}³. Step 3: Add the next cube ${s+4}³ = ${(s+4)**3}: ${t[4]} + ${(s+4)**3} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:add-cubes-${s}`,'difficult'); },
  ()=>{ const primes=[2,3,5,7,11,13,17,19,23,29]; const s=ri(0,4); const t=[]; let cur=ri(2,15); t.push(cur); for(let i=0;i<4;i++){ cur+=primes[s+i]; t.push(cur); } const ans=cur+primes[s+4];
    return seriesQ(t, ans, `Step 1: Look at the differences: ${t[1]-t[0]}, ${t[2]-t[1]}, ${t[3]-t[2]}, ${t[4]-t[3]}. Step 2: These are consecutive prime numbers: ${primes[s]}, ${primes[s+1]}, ${primes[s+2]}, ${primes[s+3]}. Step 3: Add the next prime ${primes[s+4]}: ${t[4]} + ${primes[s+4]} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:add-primes-${s}`,'difficult'); },
  ()=>{ const start=ri(2,4), c=ri(0,6); const t=[0,1,2,3,4].map(i=>(start+i)**2+c); const ans=(start+5)**2+c;
    return seriesQ(t, ans, `Step 1: Write each term as a square${c?` plus ${c}`:''}: ${start}²${c?`+${c}`:''}, ${start+1}²${c?`+${c}`:''}, ${start+2}²${c?`+${c}`:''} and so on. Step 2: The bases increase by 1 each time. Step 3: The next base is ${start+5}: ${start+5}²${c?` + ${c}`:''} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:squares-plus-${c}`,'easy'); },
  ()=>{ const start=ri(1,3), c=ri(0,5); const t=[0,1,2,3,4].map(i=>(start+i)**3+c); const ans=(start+5)**3+c;
    return seriesQ(t, ans, `Step 1: Write each term as a cube${c?` plus ${c}`:''}: ${start}³${c?`+${c}`:''}, ${start+1}³${c?`+${c}`:''}, ${start+2}³${c?`+${c}`:''} and so on. Step 2: The bases increase by 1 each time. Step 3: The next base is ${start+5}: ${start+5}³${c?` + ${c}`:''} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:cubes-plus-${c}`,'moderate'); },
  ()=>{ const t=[ri(1,6), ri(2,8)]; for(let i=2;i<5;i++) t.push(t[i-1]+t[i-2]); const ans=t[4]+t[3];
    return seriesQ(t, ans, `Step 1: Each term after the first two is the sum of the two terms before it. Step 2: Check: ${t[0]} + ${t[1]} = ${t[2]}, and ${t[1]} + ${t[2]} = ${t[3]}. Step 3: Add the last two terms: ${t[3]} + ${t[4]} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:sum-previous-two-${t[0]}-${t[1]}`,'moderate'); },
  ()=>{ const a1=ri(2,15), d1=ri(2,7), a2=ri(3,18), d2=ri(3,9); const terms=[]; for(let i=0;i<3;i++){ terms.push(a1+i*d1); terms.push(a2+i*d2); } const ans=a1+3*d1;
    return seriesQ(terms, ans, `Step 1: Split the series into two interleaved series: ${terms[0]}, ${terms[2]}, ${terms[4]} and ${terms[1]}, ${terms[3]}, ${terms[5]}. Step 2: The first series increases by ${d1} each time; the second by ${d2}. Step 3: The next term belongs to the first series: ${terms[4]} + ${d1} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:interleaved-${d1}-${d2}`,'difficult'); },
  ()=>{ const a=ri(2,3), b=ri(2,9); const t=[ri(2,7)]; for(let i=0;i<4;i++) t.push(i%2===0? t[i]*a : t[i]+b); const ans=t[4]+b;
    return seriesQ(t, ans, `Step 1: The operations alternate: multiply by ${a}, then add ${b}, then multiply by ${a}, then add ${b}. Step 2: Check: ${t[0]} × ${a} = ${t[1]} and ${t[1]} + ${b} = ${t[2]}. Step 3: The next operation is add ${b}: ${t[4]} + ${b} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:alternate-mul-add-${a}-${b}`,'difficult'); },
  ()=>{ const r=ri(2,3), a=ri(2,6); const t=[0,1,2,3,4].map(i=>a*Math.pow(r,i)); const ans=a*Math.pow(r,5);
    return seriesQ(t, ans, `Step 1: Each term is ${r} times the previous term. Step 2: Check: ${t[0]} × ${r} = ${t[1]} and ${t[1]} × ${r} = ${t[2]}. Step 3: Multiply the last term by ${r}: ${t[4]} × ${r} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:geometric-${r}-${a}`,'easy'); },
  ()=>{ const start=ri(2,5); const t=[0,1,2,3,4].map(i=>(start+i)**2+(start+i)); const ans=(start+5)**2+(start+5);
    return seriesQ(t, ans, `Step 1: Each term has the form n² + n: ${start}² + ${start} = ${t[0]}, ${start+1}² + ${start+1} = ${t[1]} and so on. Step 2: The value of n increases by 1 each time. Step 3: For n = ${start+5}: ${start+5}² + ${start+5} = ${ans}. Therefore, the answer is ${ans}.`, `number-series:n-square-plus-n-${start}`,'difficult'); },
];

/* ================= Percentage ================= */
const percentageFamilies = [
  ()=>{ const orig=pick([800,1000,1200,1500,2000,2400,2500]); const up=pick([10,15,20,25,30]), down=pick([5,10,15,20]); const fin=orig*(100+up)*(100-down)/10000;
    if(!Number.isInteger(fin)) throw new Error('retry');
    return buildQ(Q,'Percentage',`After an increase of ${up}% and then a decrease of ${down}%, the price becomes ${money(fin)}. Find the original price.`, money(orig), numOptions(orig,[100,-100,200,-200],money).slice(1),
      `Step 1: Let the original price be P. After the increase it is P × ${100+up}/100, and after the decrease it is P × ${100+up}/100 × ${100-down}/100. Step 2: This equals ${money(fin)}, so P = ${fin} × 10000 ÷ (${100+up} × ${100-down}). Step 3: P = ${money(orig)}. Therefore, the answer is ${money(orig)}.`,
      'percentage:successive-find-original-price','difficult'); },
  ()=>{ const up=pick([10,15,20,25,30,40]), down=pick([5,10,15,20,25]); const net=(100+up)*(100-down)/100-100;
    return buildQ(Q,'Percentage',`A value increases by ${up}% and then decreases by ${down}%. Find the net percentage change.`, fmt1(Math.abs(net))+'% '+(net>=0?'increase':'decrease'), [fmt1(Math.abs(net)+2)+'% '+(net>=0?'increase':'decrease'), fmt1(Math.abs(net)+5)+'% '+(net>=0?'decrease':'increase'), fmt1(Math.abs(net)+10)+'% '+(net>=0?'increase':'decrease')],
      `Step 1: Take the starting value as 100. After a ${up}% increase it becomes ${100+up}. Step 2: A ${down}% decrease gives ${100+up} × ${100-down}/100 = ${fmt((100+up)*(100-down)/100)}. Step 3: The change from 100 is ${fmt1(Math.abs(net))}%, a net ${net>=0?'increase':'decrease'} of ${fmt1(Math.abs(net))}%. Therefore, the answer is ${fmt1(Math.abs(net))}% ${net>=0?'increase':'decrease'}.`,
      'percentage:successive-net-change','moderate'); },
  ()=>{ const b=pick([200,250,400,500,800,1000]); const a=b*pick([15,20,25,30,40,60,75])/100; const v=a/b*100;
    return buildQ(Q,'Percentage',`What percent of ${b} is ${fmt(a)}?`, fmt(v)+'%', numOptions(v,[5,-5,10,-10],x=>fmt(x)+'%').slice(1),
      `Step 1: Required percent = (${fmt(a)} ÷ ${b}) × 100. Step 2: ${fmt(a)} ÷ ${b} = ${fmt(a/b)}. Step 3: ${fmt(a/b)} × 100 = ${fmt(v)}%. Therefore, the answer is ${fmt(v)}%.`,
      'percentage:what-percent-of','easy'); },
  ()=>{ const pop=pick([8000,10000,12000,15000,20000,25000]); const up=pick([5,10,15,20]), down=pick([5,10]); const fin=pop*(100+up)*(100-down)/10000;
    if(!Number.isInteger(fin)) throw new Error('retry');
    return buildQ(Q,'Percentage',`The population of a town is ${pop.toLocaleString('en-IN')}. It increases by ${up}% in the first year and decreases by ${down}% in the second year. Find the population after 2 years.`, fin.toLocaleString('en-IN'), numOptions(fin,[100,-100,250,-250],x=>Math.round(x).toLocaleString('en-IN')).slice(1),
      `Step 1: After the first year: ${pop} × ${100+up}/100 = ${pop*(100+up)/100}. Step 2: After the second year: ${pop*(100+up)/100} × ${100-down}/100 = ${fin}. Step 3: So the population after 2 years is ${fin.toLocaleString('en-IN')}. Therefore, the answer is ${fin.toLocaleString('en-IN')}.`,
      'percentage:population-two-years','moderate'); },
  ()=>{ const rise=pick([10,20,25,30,40,50]); const v=rise/(100+rise)*100;
    return buildQ(Q,'Percentage',`The price of sugar rises by ${rise}%. By what percent must a family reduce its consumption so that its expenditure on sugar stays the same?`, fmt1(v)+'%', numOptions(v,[2.5,-2.5,5,-5],x=>fmt1(x)+'%').slice(1),
      `Step 1: Expenditure = price × consumption. If price rises by ${rise}%, the new price is ${100+rise}% of the old price. Step 2: To keep expenditure fixed, consumption must become 100/${100+rise} of the old consumption. Step 3: Reduction = ${rise}/${100+rise} × 100 = ${fmt1(v)}%. Therefore, the answer is ${fmt1(v)}%.`,
      'percentage:price-rise-consumption-fall','difficult'); },
  ()=>{ const max=pick([400,500,600,800,1000]); const passPct=pick([30,35,40,45]); const extra=pick([10,15,20,25,30]); const scored=max*passPct/100+extra;
    return buildQ(Q,'Percentage',`In an examination, the passing marks are ${passPct}% of the maximum marks. A student scores ${scored} marks, which is ${extra} more than the passing marks. Find the maximum marks.`, fmt(max), numOptions(max,[50,-50,100,-100]).slice(1),
      `Step 1: Passing marks = ${scored} − ${extra} = ${scored-extra}. Step 2: Passing marks are ${passPct}% of the maximum, so maximum = ${scored-extra} × 100 ÷ ${passPct}. Step 3: Maximum marks = ${max}. Therefore, the answer is ${max}.`,
      'percentage:exam-passing-maximum','moderate'); },
  ()=>{ const total=pick([4000,5000,6000,8000,10000]); const pct=pick([55,60,65,70,75]); const margin=total*(2*pct-100)/100;
    return buildQ(Q,'Percentage',`In an election between two candidates, the winning candidate gets ${pct}% of the total votes and wins by ${margin} votes. Find the total votes polled.`, total.toLocaleString('en-IN'), numOptions(total,[250,-250,500,-500],x=>Math.round(x).toLocaleString('en-IN')).slice(1),
      `Step 1: The loser gets ${100-pct}% of the votes, so the margin is ${pct} − ${100-pct} = ${2*pct-100}% of the total. Step 2: ${2*pct-100}% of the total = ${margin}, so total = ${margin} × 100 ÷ ${2*pct-100}. Step 3: Total votes = ${total.toLocaleString('en-IN')}. Therefore, the answer is ${total.toLocaleString('en-IN')}.`,
      'percentage:election-total-votes','difficult'); },
  ()=>{ const r=pick([10,20,25,30,40,50,60]); const v=r/(100+r)*100; const [a,b]=name2();
    return buildQ(Q,'Percentage',`${a} scores ${r}% more marks than ${b}. By what percent are ${b}'s marks less than ${a}'s marks?`, fmt1(v)+'%', numOptions(v,[2.5,-2.5,5,-5],x=>fmt1(x)+'%').slice(1),
      `Step 1: Let ${b}'s marks be 100. Then ${a}'s marks are ${100+r}. Step 2: ${b} scores ${r} marks less than ${a}, out of ${a}'s ${100+r}. Step 3: Required percent = ${r}/${100+r} × 100 = ${fmt1(v)}%. Therefore, the answer is ${fmt1(v)}%.`,
      'percentage:more-less-asymmetry','difficult'); },
  ()=>{ const d1=pick([10,15,20,25,30]), d2=pick([5,10,15,20]); const v=d1+d2-d1*d2/100;
    return buildQ(Q,'Percentage',`A shopkeeper gives two successive discounts of ${d1}% and ${d2}%. What single discount is equivalent to these two discounts?`, fmt1(v)+'%', numOptions(v,[2.5,-2.5,5,-5],x=>fmt1(x)+'%').slice(1),
      `Step 1: Take the marked price as 100. After ${d1}% discount it is ${100-d1}. Step 2: After the second discount: ${100-d1} × ${100-d2}/100 = ${fmt((100-d1)*(100-d2)/100)}. Step 3: The total discount is 100 − ${fmt((100-d1)*(100-d2)/100)} = ${fmt1(v)}%. Therefore, the answer is ${fmt1(v)}%.`,
      'percentage:equivalent-single-discount','moderate'); },
  ()=>{ const vol=pick([20,25,40,50]); const pct=pick([10,15,20,25]); const target=pick([5,8,10]); if(target>=pct) throw new Error('retry'); const salt=vol*pct/100; const v=salt*100/target-vol;
    if(!Number.isInteger(v)||v<=0) throw new Error('retry');
    return buildQ(Q,'Percentage',`A solution of ${vol} litres contains ${pct}% salt. How much water must be added so that the salt becomes ${target}% of the solution?`, fmt(v)+' litres', numOptions(v,[2,-2,5,-5],x=>fmt(x)+' litres').slice(1),
      `Step 1: Salt in the solution = ${pct}% of ${vol} = ${fmt(salt)} litres. Step 2: After adding water, this salt must be ${target}% of the new volume, so new volume = ${fmt(salt)} × 100 ÷ ${target} = ${fmt(salt*100/target)} litres. Step 3: Water added = ${fmt(salt*100/target)} − ${vol} = ${v} litres. Therefore, the answer is ${v} litres.`,
      'percentage:salt-solution-dilution','difficult'); },
  ()=>{ const val=pick([8000,10000,12500,16000,20000]); const r=pick([5,10,20]); const yrs=2; const fin=val*Math.pow((100-r)/100,yrs);
    return buildQ(Q,'Percentage',`A machine worth ${money(val)} depreciates by ${r}% every year. Find its value after ${yrs} years.`, money(fin), numOptions(fin,[100,-100,250,-250],money).slice(1),
      `Step 1: After one year the value is ${val} × ${100-r}/100 = ${fmt(val*(100-r)/100)}. Step 2: After the second year: ${fmt(val*(100-r)/100)} × ${100-r}/100 = ${fmt(fin)}. Step 3: So the value after ${yrs} years is ${money(fin)}. Therefore, the answer is ${money(fin)}.`,
      'percentage:depreciation-value-after','moderate'); },
  ()=>{ const inc=pick([20000,25000,30000,40000,50000]); const spend=pick([60,65,70,75,80]); const v=inc*(100-spend)/100; const [a]=name2();
    return buildQ(Q,'Percentage',`${a}'s monthly income is ${money(inc)}. ${a} spends ${spend}% of the income on household expenses. Find the monthly savings.`, money(v), numOptions(v,[500,-500,1000,-1000],money).slice(1),
      `Step 1: Savings percent = 100 − ${spend} = ${100-spend}%. Step 2: Savings = ${100-spend}% of ${inc} = ${inc} × ${100-spend}/100. Step 3: Savings = ${money(v)} per month. Therefore, the answer is ${money(v)}.`,
      'percentage:income-savings','easy'); },
  ()=>{ const total=pick([200,250,300,400,500]); const failPct=pick([20,25,30,35,40]); const v=total*(100-failPct)/100;
    return buildQ(Q,'Percentage',`In an examination, ${total} students appeared and ${failPct}% of them failed. How many students passed the examination?`, fmt(v), numOptions(v,[5,-5,10,-10]).slice(1),
      `Step 1: Percent of students who passed = 100 − ${failPct} = ${100-failPct}%. Step 2: Number passed = ${100-failPct}% of ${total} = ${total} × ${100-failPct}/100. Step 3: Number passed = ${v}. Therefore, the answer is ${v}.`,
      'percentage:exam-pass-count','easy'); },
  ()=>{ // successive original: salary context
    const x=pick([10,20,25,50]), y=pick([10,20,25]); const orig=pick([8000,10000,12000,16000,20000,24000]);
    const fin=orig*(1+x/100)*(1-y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `An employee's salary first increases by ${x}% and then decreases by ${y}%. If the final salary is ${money(fin)}, find the original salary.`,
      money(orig), numOptions(orig,[orig*0.1,-orig*0.1,orig*0.05]).slice(1).map(v=>money(v)),
      `Step 1: Let the original salary be S. After a ${x}% increase it becomes S × ${100+x}/100. Step 2: After a ${y}% decrease: S × ${100+x}/100 × ${100-y}/100 = ${money(fin)}. Step 3: S = ${money(fin)} × 100 × 100 ÷ (${100+x} × ${100-y}) = ${money(orig)}. Therefore, the answer is ${money(orig)}.`,
      'percentage:succ-original-salary','moderate'); },
  ()=>{ // successive original: marks context
    const x=pick([10,20,25,50]), y=pick([10,20,25]); const orig=pick([200,240,320,400,480,800]);
    const fin=orig*(1+x/100)*(1-y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `A student's marks increase by ${x}% in the second test and then decrease by ${y}% in the third test. If the final marks are ${fin}, find the marks in the first test.`,
      fmt(orig), numOptions(orig,[orig*0.1,-orig*0.1,orig*0.25]).slice(1),
      `Step 1: Let the first-test marks be M. After a ${x}% increase: M × ${100+x}/100. Step 2: After a ${y}% decrease: M × ${100+x}/100 × ${100-y}/100 = ${fin}. Step 3: M = ${fin} × 100 × 100 ÷ (${100+x} × ${100-y}) = ${orig}. Therefore, the answer is ${orig}.`,
      'percentage:succ-original-marks','moderate'); },
  ()=>{ // successive net: population context
    const x=pick([10,15,20,25]), y=pick([5,10,20]); const net=(1+x/100)*(1-y/100)-1; const pct=Math.abs(net*100);
    const kind= net>0?'increase':'decrease'; const ans=`${fmt(Math.round(pct*100)/100)}% ${kind}`;
    const opts=[`${fmt(Math.round((pct+5)*100)/100)}% ${kind}`,`${fmt(Math.round(Math.abs(pct-3)*100)/100)}% ${kind}`,`${fmt(Math.round(pct*100)/100)}% ${kind==='increase'?'decrease':'increase'}`];
    return buildQ(Q,'Percentage',
      `The population of a town increases by ${x}% in the first year and decreases by ${y}% in the second year. Find the net change in population.`,
      ans, opts,
      `Step 1: Take the starting population as 100. After a ${x}% increase it becomes ${100+x}. Step 2: After a ${y}% decrease: ${100+x} × ${100-y}/100 = ${fmt((100+x)*(100-y)/100)}. Step 3: Net change = ${fmt((100+x)*(100-y)/100)} − 100, which is a ${fmt(Math.round(pct*100)/100)}% ${kind}. Therefore, the answer is ${ans}.`,
      'percentage:succ-net-population','moderate'); },
  ()=>{ // population two years ago
    const x=pick([10,20,25]), y=pick([10,20,25]); const p0=pick([8000,10000,16000,20000,32000]);
    const present=p0*(1+x/100)*(1+y/100); if(!Number.isInteger(present)) return null;
    return buildQ(Q,'Percentage',
      `The present population of a village is ${present.toLocaleString('en-IN')}. It increased by ${x}% in the first year and by ${y}% in the second year. What was the population two years ago?`,
      fmt(p0), numOptions(p0,[p0*0.1,-p0*0.1,p0*0.05]).slice(1),
      `Step 1: Let the population two years ago be P. After two yearly increases: P × ${100+x}/100 × ${100+y}/100 = ${present.toLocaleString('en-IN')}. Step 2: P = ${present.toLocaleString('en-IN')} × 100 × 100 ÷ (${100+x} × ${100+y}). Step 3: P = ${p0.toLocaleString('en-IN')}. Therefore, the answer is ${p0.toLocaleString('en-IN')}.`,
      'percentage:population-initial','moderate'); },
  ()=>{ // exam marks obtained
    const max=pick([400,500,600,800,1000]), p=pick([45,55,65,72,75,80,85]); const marks=max*p/100; if(!Number.isInteger(marks)) return null;
    return buildQ(Q,'Percentage',
      `The maximum marks in an examination are ${max}. A student scores ${p}% marks. How many marks did the student obtain?`,
      fmt(marks), numOptions(marks,[max*0.05,-max*0.05,max*0.1]).slice(1),
      `Step 1: Marks obtained = ${p}% of ${max}. Step 2: ${max} × ${p}/100 = ${marks}. Step 3: The student obtained ${marks} marks. Therefore, the answer is ${marks}.`,
      'percentage:exam-marks-obtained','easy'); },
  ()=>{ // depreciation: original value
    const r=pick([10,20,25]), orig=pick([10000,16000,20000,25000,32000]); const after=orig*Math.pow(1-r/100,2); if(!Number.isInteger(after)) return null;
    return buildQ(Q,'Percentage',
      `A machine depreciates at ${r}% per year. After 2 years its value is ${money(after)}. Find its original value.`,
      money(orig), numOptions(orig,[orig*0.1,-orig*0.1,orig*0.05]).slice(1).map(v=>money(v)),
      `Step 1: Let the original value be V. After 2 years at ${r}% yearly depreciation: V × ${100-r}/100 × ${100-r}/100 = ${money(after)}. Step 2: V = ${money(after)} × 100 × 100 ÷ (${100-r} × ${100-r}). Step 3: V = ${money(orig)}. Therefore, the answer is ${money(orig)}.`,
      'percentage:depreciation-original','moderate'); },
  ()=>{ // income expenditure
    const income=pick([20000,25000,30000,40000,50000]), s=pick([15,20,25,30,40]); const exp=income*(100-s)/100;
    return buildQ(Q,'Percentage',
      `A man's monthly income is ${money(income)}. He saves ${s}% of his income. Find his monthly expenditure.`,
      money(exp), numOptions(exp,[income*0.05,-income*0.05,income*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Savings = ${s}% of ${money(income)} = ${money(income*s/100)}. Step 2: Expenditure = Income − Savings = ${money(income)} − ${money(income*s/100)}. Step 3: Expenditure = ${money(exp)}. Therefore, the answer is ${money(exp)}.`,
      'percentage:income-expenditure','easy'); },
  ()=>{ // two discounts: selling price (percentage topic)
    const mp=pick([800,1000,1200,1500,2000,2500]), d1=pick([10,20,25]), d2=pick([5,10,15,20]); const sp=mp*(1-d1/100)*(1-d2/100); if(!Number.isInteger(sp)) return null;
    return buildQ(Q,'Percentage',
      `An article marked at ${money(mp)} is sold after two successive discounts of ${d1}% and ${d2}%. Find the selling price.`,
      money(sp), numOptions(sp,[mp*0.05,-mp*0.05,mp*0.1]).slice(1).map(v=>money(v)),
      `Step 1: After the first discount: ${money(mp)} × ${100-d1}/100 = ${money(mp*(1-d1/100))}. Step 2: After the second discount: ${money(mp*(1-d1/100))} × ${100-d2}/100. Step 3: Selling price = ${money(sp)}. Therefore, the answer is ${money(sp)}.`,
      'percentage:two-discounts-sp','easy'); },
  ()=>{ // election winner votes
    const total=pick([20000,25000,40000,50000,60000]), p=pick([52,55,60,65,70]); const winner=total*p/100; if(!Number.isInteger(winner)) return null;
    return buildQ(Q,'Percentage',
      `In an election, ${total.toLocaleString('en-IN')} votes were polled. The winning candidate got ${p}% of the votes. How many votes did the winning candidate get?`,
      fmt(winner), numOptions(winner,[total*0.05,-total*0.05,total*0.1]).slice(1),
      `Step 1: Winner's votes = ${p}% of ${total.toLocaleString('en-IN')}. Step 2: ${total.toLocaleString('en-IN')} × ${p}/100 = ${winner.toLocaleString('en-IN')}. Step 3: The winning candidate got ${winner.toLocaleString('en-IN')} votes. Therefore, the answer is ${winner.toLocaleString('en-IN')}.`,
      'percentage:election-winner-votes','easy'); },
  ()=>{ // successive final: salary
    const sal=pick([20000,25000,30000,40000]), x=pick([10,20,25]), y=pick([10,20]); const fin=sal*(1+x/100)*(1-y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `An employee's salary of ${money(sal)} first increases by ${x}% and then decreases by ${y}%. Find the final salary.`,
      money(fin), numOptions(fin,[sal*0.05,-sal*0.05,sal*0.1]).slice(1).map(v=>money(v)),
      `Step 1: After a ${x}% increase: ${money(sal)} × ${100+x}/100 = ${money(sal*(1+x/100))}. Step 2: After a ${y}% decrease: ${money(sal*(1+x/100))} × ${100-y}/100. Step 3: Final salary = ${money(fin)}. Therefore, the answer is ${money(fin)}.`,
      'percentage:succ-final-salary','moderate'); },
  ()=>{ // salary cut then restore
    const cut=pick([10,20,25,50]); const restore=cut/(100-cut)*100; const ans=`${fmt(Math.round(restore*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `A worker's salary is reduced by ${cut}%. By what percentage must the reduced salary be increased to restore the original salary?`,
      ans, pctOptions(Math.round(restore*100)/100,[5,-5,10]).slice(1),
      `Step 1: Take the original salary as 100. After a ${cut}% reduction it becomes ${100-cut}. Step 2: To restore 100, the increase needed is ${cut} on a base of ${100-cut}. Step 3: Required increase = (${cut} ÷ ${100-cut}) × 100 = ${fmt(Math.round(restore*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:salary-cut-restore','difficult'); },
  ()=>{ // exam failed count
    const total=pick([200,250,300,400,500]), passPct=pick([55,60,65,70,75]); const failed=total*(100-passPct)/100;
    return buildQ(Q,'Percentage',
      `In an examination, ${total} students appeared and ${passPct}% of them passed. How many students failed?`,
      fmt(failed), numOptions(failed,[5,-5,10]).slice(1),
      `Step 1: Percent of students who failed = 100 − ${passPct} = ${100-passPct}%. Step 2: Number failed = ${100-passPct}% of ${total} = ${total} × ${100-passPct}/100. Step 3: Number failed = ${failed}. Therefore, the answer is ${failed}.`,
      'percentage:exam-fail-count','easy'); },
  ()=>{ // population decrease
    const p0=pick([10000,20000,25000,40000]), x=pick([5,10,20]), y=pick([5,10]); const after=p0*(1-x/100)*(1-y/100); if(!Number.isInteger(after)) return null;
    return buildQ(Q,'Percentage',
      `The population of a town is ${p0.toLocaleString('en-IN')}. It decreases by ${x}% in the first year and by ${y}% in the second year. Find the population after 2 years.`,
      fmt(after), numOptions(after,[p0*0.05,-p0*0.05,p0*0.1]).slice(1),
      `Step 1: After a ${x}% decrease: ${p0.toLocaleString('en-IN')} × ${100-x}/100 = ${fmt(p0*(1-x/100))}. Step 2: After a further ${y}% decrease: ${fmt(p0*(1-x/100))} × ${100-y}/100. Step 3: Population after 2 years = ${after.toLocaleString('en-IN')}. Therefore, the answer is ${after.toLocaleString('en-IN')}.`,
      'percentage:population-decrease','moderate'); },
  ()=>{ // price fall to keep expenditure same
    const rise=pick([20,25,50]); const fall=rise/(100+rise)*100; const ans=`${fmt(Math.round(fall*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `The price of sugar rises by ${rise}%. By what percentage must a family reduce its consumption so that its expenditure on sugar remains the same?`,
      ans, pctOptions(Math.round(fall*100)/100,[5,-5,10]).slice(1),
      `Step 1: Take the original price as 100; after the rise it is ${100+rise}. Step 2: To keep expenditure unchanged, consumption must fall in the ratio 100 : ${100+rise}. Step 3: Reduction = (${rise} ÷ ${100+rise}) × 100 = ${fmt(Math.round(fall*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:price-rise-consumption-fall','difficult'); },
  ()=>{ // election loser votes
    const total=pick([20000,40000,50000,60000]), p=pick([55,60,65,70]); const loser=total*(100-p)/100;
    return buildQ(Q,'Percentage',
      `In an election between two candidates, ${total.toLocaleString('en-IN')} votes were polled. The winning candidate got ${p}% of the votes. How many votes did the losing candidate get?`,
      fmt(loser), numOptions(loser,[total*0.05,-total*0.05,total*0.1]).slice(1),
      `Step 1: Loser's share = 100 − ${p} = ${100-p}% of the votes. Step 2: Loser's votes = ${100-p}% of ${total.toLocaleString('en-IN')} = ${total.toLocaleString('en-IN')} × ${100-p}/100. Step 3: Loser's votes = ${loser.toLocaleString('en-IN')}. Therefore, the answer is ${loser.toLocaleString('en-IN')}.`,
      'percentage:election-loser-votes','easy'); },
  ()=>{ // marks needed to pass
    const max=pick([400,500,600,800]), passPct=pick([33,40,45,50]), scoredPct=pick([25,30,35]); if(scoredPct>=passPct) return null;
    const need=max*(passPct-scoredPct)/100; if(!Number.isInteger(need)) return null;
    return buildQ(Q,'Percentage',
      `The maximum marks in an examination are ${max}. A student needs ${passPct}% marks to pass but scores only ${scoredPct}%. How many more marks did the student need to pass?`,
      fmt(need), numOptions(need,[max*0.05,-max*0.05,max*0.1]).slice(1),
      `Step 1: Passing marks = ${passPct}% of ${max} = ${max*passPct/100}. Step 2: Marks scored = ${scoredPct}% of ${max} = ${max*scoredPct/100}. Step 3: More marks needed = ${max*passPct/100} − ${max*scoredPct/100} = ${need}. Therefore, the answer is ${need}.`,
      'percentage:marks-needed-to-pass','moderate'); },
  ()=>{ // salt: add salt variant
    const total=pick([20,40,50,80]), saltPct=pick([10,15,20]), target=pick([25,30,40]); if(target<=saltPct) return null;
    const salt=total*saltPct/100; const add=(target*total-100*salt)/(100-target); if(!Number.isInteger(add)) return null;
    return buildQ(Q,'Percentage',
      `A salt solution of ${total} litres contains ${saltPct}% salt. How many litres of salt must be added to make the solution ${target}% salt?`,
      `${add} litres`, [`${add+2} litres`,`${add-2} litres`,`${add+5} litres`],
      `Step 1: Salt present = ${saltPct}% of ${total} = ${fmt(salt)} litres. Step 2: Let x litres of salt be added: (${fmt(salt)} + x) ÷ (${total} + x) = ${target}/100. Step 3: Solving gives x = ${add} litres. Therefore, the answer is ${add} litres.`,
      'percentage:salt-add-salt','difficult'); },
  ()=>{ // successive final: price
    const price=pick([500,800,1000,1200,2000]), x=pick([10,20,25]), y=pick([10,20]); const fin=price*(1+x/100)*(1-y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `The price of an article is ${money(price)}. It first increases by ${x}% and then decreases by ${y}%. Find the final price.`,
      money(fin), numOptions(fin,[price*0.05,-price*0.05,price*0.1]).slice(1).map(v=>money(v)),
      `Step 1: After a ${x}% increase: ${money(price)} × ${100+x}/100 = ${money(price*(1+x/100))}. Step 2: After a ${y}% decrease: ${money(price*(1+x/100))} × ${100-y}/100. Step 3: Final price = ${money(fin)}. Therefore, the answer is ${money(fin)}.`,
      'percentage:succ-final-price','moderate'); },
  ()=>{ // successive final: population
    const pop=pick([10000,20000,25000,40000]), x=pick([10,20,25]), y=pick([10,20]); const fin=pop*(1+x/100)*(1-y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `The population of a village is ${pop.toLocaleString('en-IN')}. It increases by ${x}% in the first year and decreases by ${y}% in the second year. Find the final population.`,
      fmt(fin), numOptions(fin,[pop*0.05,-pop*0.05,pop*0.1]).slice(1),
      `Step 1: After a ${x}% increase: ${pop.toLocaleString('en-IN')} × ${100+x}/100 = ${fmt(pop*(1+x/100))}. Step 2: After a ${y}% decrease: ${fmt(pop*(1+x/100))} × ${100-y}/100. Step 3: Final population = ${fin.toLocaleString('en-IN')}. Therefore, the answer is ${fin.toLocaleString('en-IN')}.`,
      'percentage:succ-final-population','moderate'); },
  ()=>{ // successive net: salary
    const x=pick([10,15,20,25]), y=pick([5,10,20]); const net=(1+x/100)*(1-y/100)-1; const pct=Math.abs(net*100); const kind=net>0?'increase':'decrease'; const ans=`${fmt(Math.round(pct*100)/100)}% ${kind}`;
    return buildQ(Q,'Percentage',
      `A worker's salary increases by ${x}% in the first year and decreases by ${y}% in the second year. Find the net change in salary.`,
      ans, [`${fmt(Math.round((pct+5)*100)/100)}% ${kind}`,`${fmt(Math.round(Math.abs(pct-3)*100)/100)}% ${kind}`,`${fmt(Math.round(pct*100)/100)}% ${kind==='increase'?'decrease':'increase'}`],
      `Step 1: Take the starting salary as 100. After a ${x}% increase it becomes ${100+x}. Step 2: After a ${y}% decrease: ${100+x} × ${100-y}/100 = ${fmt((100+x)*(100-y)/100)}. Step 3: Net change = ${fmt((100+x)*(100-y)/100)} − 100, which is a ${fmt(Math.round(pct*100)/100)}% ${kind}. Therefore, the answer is ${ans}.`,
      'percentage:succ-net-salary','moderate'); },
  ()=>{ // successive original: population
    const x=pick([10,20,25]), y=pick([10,20]); const orig=pick([8000,10000,20000,40000]); const fin=orig*(1+x/100)*(1-y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `The population of a town increases by ${x}% in the first year and decreases by ${y}% in the second year. If the final population is ${fin.toLocaleString('en-IN')}, find the original population.`,
      fmt(orig), numOptions(orig,[orig*0.1,-orig*0.1,orig*0.05]).slice(1),
      `Step 1: Let the original population be P. After the two changes: P × ${100+x}/100 × ${100-y}/100 = ${fin.toLocaleString('en-IN')}. Step 2: P = ${fin.toLocaleString('en-IN')} × 100 × 100 ÷ (${100+x} × ${100-y}). Step 3: P = ${orig.toLocaleString('en-IN')}. Therefore, the answer is ${orig.toLocaleString('en-IN')}.`,
      'percentage:succ-original-population','moderate'); },
  ()=>{ // single increase: find original price
    const orig=pick([400,500,800,1000,1200]), x=pick([10,20,25,50]); const fin=orig*(1+x/100);
    return buildQ(Q,'Percentage',
      `The price of a book increases by ${x}% and becomes ${money(fin)}. Find the original price of the book.`,
      money(orig), numOptions(orig,[orig*0.1,-orig*0.1,orig*0.2]).slice(1).map(v=>money(v)),
      `Step 1: Let the original price be P. After a ${x}% increase: P × ${100+x}/100 = ${money(fin)}. Step 2: P = ${money(fin)} × 100/${100+x}. Step 3: Original price = ${money(orig)}. Therefore, the answer is ${money(orig)}.`,
      'percentage:single-increase-original','easy'); },
  ()=>{ // single decrease: find original salary
    const orig=pick([10000,15000,20000,25000,40000]), x=pick([10,20,25]); const fin=orig*(1-x/100);
    return buildQ(Q,'Percentage',
      `After a salary cut of ${x}%, an employee's salary becomes ${money(fin)}. Find the original salary.`,
      money(orig), numOptions(orig,[orig*0.1,-orig*0.1,orig*0.05]).slice(1).map(v=>money(v)),
      `Step 1: Let the original salary be S. After a ${x}% cut: S × ${100-x}/100 = ${money(fin)}. Step 2: S = ${money(fin)} × 100/${100-x}. Step 3: Original salary = ${money(orig)}. Therefore, the answer is ${money(orig)}.`,
      'percentage:single-decrease-original','easy'); },
  ()=>{ // exam: total from failed count
    const total=pick([200,250,300,400,500]), passPct=pick([60,65,70,75,80]); const failed=total*(100-passPct)/100;
    return buildQ(Q,'Percentage',
      `In an examination, ${passPct}% of the students passed and ${failed} students failed. How many students appeared in the examination?`,
      fmt(total), numOptions(total,[10,-10,25]).slice(1),
      `Step 1: Percent of students who failed = 100 − ${passPct} = ${100-passPct}%. Step 2: ${100-passPct}% of the total = ${failed}, so total = ${failed} × 100/${100-passPct}. Step 3: Total students = ${total}. Therefore, the answer is ${total}.`,
      'percentage:exam-total-from-failed','moderate'); },
  ()=>{ // price falls: consumption increase
    const fall=pick([20,25,50]); const inc=fall/(100-fall)*100; const ans=`${fmt(Math.round(inc*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `The price of rice falls by ${fall}%. By what percentage can a family increase its consumption so that its expenditure on rice remains the same?`,
      ans, pctOptions(Math.round(inc*100)/100,[5,-5,10]).slice(1),
      `Step 1: Take the original price as 100; after the fall it is ${100-fall}. Step 2: To keep expenditure unchanged, consumption must rise in the ratio 100 : ${100-fall}. Step 3: Increase = (${fall} ÷ ${100-fall}) × 100 = ${fmt(Math.round(inc*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:price-fall-consumption-increase','difficult'); },
  ()=>{ // income from expenditure
    const income=pick([20000,25000,30000,40000]), s=pick([20,25,30,40]); const exp=income*(100-s)/100;
    return buildQ(Q,'Percentage',
      `A man spends ${money(exp)} per month, which is ${100-s}% of his monthly income. Find his monthly income.`,
      money(income), numOptions(income,[income*0.1,-income*0.1,income*0.2]).slice(1).map(v=>money(v)),
      `Step 1: Expenditure = ${100-s}% of income = ${money(exp)}. Step 2: Income = ${money(exp)} × 100/${100-s}. Step 3: Monthly income = ${money(income)}. Therefore, the answer is ${money(income)}.`,
      'percentage:income-from-expenditure','easy'); },
  ()=>{ // A less than B: B more than A
    const x=pick([20,25,50]); const more=x/(100-x)*100; const ans=`${fmt(Math.round(more*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `A's income is ${x}% less than B's income. By what percentage is B's income more than A's income?`,
      ans, pctOptions(Math.round(more*100)/100,[5,-5,10]).slice(1),
      `Step 1: Take B's income as 100. Then A's income = ${100-x}. Step 2: B exceeds A by ${x} on a base of ${100-x}. Step 3: Percentage more = (${x} ÷ ${100-x}) × 100 = ${fmt(Math.round(more*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:less-more-asymmetry','difficult'); },
  ()=>{ // two discounts: find MP from SP
    const mp=pick([1000,2000,2500,4000]), d1=pick([10,20,25]), d2=pick([5,10,20]); const sp=mp*(1-d1/100)*(1-d2/100); if(!Number.isInteger(sp)) return null;
    return buildQ(Q,'Percentage',
      `After two successive discounts of ${d1}% and ${d2}%, an article is sold for ${money(sp)}. Find its marked price.`,
      money(mp), numOptions(mp,[mp*0.05,-mp*0.05,mp*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Selling price = Marked price × ${100-d1}/100 × ${100-d2}/100 = ${money(sp)}. Step 2: Marked price = ${money(sp)} × 100 × 100 ÷ (${100-d1} × ${100-d2}). Step 3: Marked price = ${money(mp)}. Therefore, the answer is ${money(mp)}.`,
      'percentage:two-discounts-mp','moderate'); },
  ()=>{ // depreciation 3 years
    const orig=pick([10000,20000,25000,40000]), r=pick([10,20]); const after=orig*Math.pow(1-r/100,3); if(!Number.isInteger(after)) return null;
    return buildQ(Q,'Percentage',
      `A car worth ${money(orig)} depreciates at ${r}% per year. Find its value after 3 years.`,
      money(after), numOptions(after,[orig*0.05,-orig*0.05,orig*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Value after 1 year = ${money(orig)} × ${100-r}/100 = ${money(orig*(1-r/100))}. Step 2: Apply the same ${r}% yearly depreciation for 3 years: ${money(orig)} × (${100-r}/100)^3. Step 3: Value after 3 years = ${money(after)}. Therefore, the answer is ${money(after)}.`,
      'percentage:depreciation-3yr','moderate'); },
  ()=>{ // what percent: weight loss
    const orig=pick([60,70,80,90,100]), lost=pick([3,6,9,12]); const pct=lost/orig*100; const ans=`${fmt(Math.round(pct*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `A man's weight decreases from ${orig} kg to ${orig-lost} kg. What is the percentage decrease in his weight?`,
      ans, pctOptions(Math.round(pct*100)/100,[2,-2,5]).slice(1),
      `Step 1: Decrease in weight = ${orig} − ${orig-lost} = ${lost} kg. Step 2: Percentage decrease = (${lost} ÷ ${orig}) × 100. Step 3: Percentage decrease = ${fmt(Math.round(pct*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:weight-decrease','easy'); },
  ()=>{ // what percent: marks obtained percent
    const max=pick([400,500,600,800]), marks=pick([240,300,360,420,480]); if(marks>=max) return null; const pct=marks/max*100; const ans=`${fmt(Math.round(pct*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `A student obtains ${marks} marks out of ${max} in an examination. What percentage of marks did the student obtain?`,
      ans, pctOptions(Math.round(pct*100)/100,[5,-5,10]).slice(1),
      `Step 1: Percentage = (Marks obtained ÷ Maximum marks) × 100. Step 2: Percentage = (${marks} ÷ ${max}) × 100. Step 3: Percentage = ${fmt(Math.round(pct*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:marks-percent','easy'); },
  ()=>{ // successive decrease twice: final price
    const price=pick([1000,2000,2500,4000]), x=pick([10,20,25]), y=pick([10,20]); const fin=price*(1-x/100)*(1-y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `The price of a laptop is ${money(price)}. It decreases by ${x}% in the first month and by ${y}% in the second month. Find the final price.`,
      money(fin), numOptions(fin,[price*0.05,-price*0.05,price*0.1]).slice(1).map(v=>money(v)),
      `Step 1: After a ${x}% decrease: ${money(price)} × ${100-x}/100 = ${money(price*(1-x/100))}. Step 2: After a further ${y}% decrease: ${money(price*(1-x/100))} × ${100-y}/100. Step 3: Final price = ${money(fin)}. Therefore, the answer is ${money(fin)}.`,
      'percentage:succ-decrease-final','moderate'); },
  ()=>{ // successive increase twice: final population
    const pop=pick([10000,20000,25000,40000]), x=pick([10,20,25]), y=pick([10,20]); const fin=pop*(1+x/100)*(1+y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `The population of a city is ${pop.toLocaleString('en-IN')}. It increases by ${x}% in the first year and by ${y}% in the second year. Find the population after 2 years.`,
      fmt(fin), numOptions(fin,[pop*0.05,-pop*0.05,pop*0.1]).slice(1),
      `Step 1: After a ${x}% increase: ${pop.toLocaleString('en-IN')} × ${100+x}/100 = ${fmt(pop*(1+x/100))}. Step 2: After a further ${y}% increase: ${fmt(pop*(1+x/100))} × ${100+y}/100. Step 3: Population after 2 years = ${fin.toLocaleString('en-IN')}. Therefore, the answer is ${fin.toLocaleString('en-IN')}.`,
      'percentage:succ-increase-final','moderate'); },
  ()=>{ // exam: pass marks from percent and scored
    const max=pick([400,500,600,800]), passPct=pick([33,40,45,50]); const passMarks=max*passPct/100; if(!Number.isInteger(passMarks)) return null;
    return buildQ(Q,'Percentage',
      `The maximum marks in an examination are ${max}. A student needs ${passPct}% marks to pass. How many marks are needed to pass?`,
      fmt(passMarks), numOptions(passMarks,[max*0.05,-max*0.05,max*0.1]).slice(1),
      `Step 1: Passing marks = ${passPct}% of ${max}. Step 2: Passing marks = ${max} × ${passPct}/100. Step 3: Passing marks = ${passMarks}. Therefore, the answer is ${passMarks}.`,
      'percentage:passing-marks','easy'); },
  ()=>{ // income: savings amount from expenditure percent
    const income=pick([20000,30000,40000,50000]), expPct=pick([60,65,70,75,80]); const sav=income*(100-expPct)/100;
    return buildQ(Q,'Percentage',
      `A man's monthly income is ${money(income)}. He spends ${expPct}% of his income. Find his monthly savings.`,
      money(sav), numOptions(sav,[income*0.05,-income*0.05,income*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Savings percent = 100 − ${expPct} = ${100-expPct}%. Step 2: Savings = ${100-expPct}% of ${money(income)} = ${income} × ${100-expPct}/100. Step 3: Monthly savings = ${money(sav)}. Therefore, the answer is ${money(sav)}.`,
      'percentage:savings-from-expenditure-percent','easy'); },
  ()=>{ // votes: margin between winner and loser
    const total=pick([20000,40000,50000,60000]), p=pick([55,60,65]); const margin=total*(2*p-100)/100;
    return buildQ(Q,'Percentage',
      `In an election between two candidates, ${total.toLocaleString('en-IN')} votes were polled. The winning candidate got ${p}% of the votes. By how many votes did the winner defeat the loser?`,
      fmt(margin), numOptions(margin,[total*0.05,-total*0.05,total*0.1]).slice(1),
      `Step 1: Winner's votes = ${p}% of ${total.toLocaleString('en-IN')} = ${fmt(total*p/100)}. Step 2: Loser's votes = ${100-p}% of ${total.toLocaleString('en-IN')} = ${fmt(total*(100-p)/100)}. Step 3: Margin = ${fmt(total*p/100)} − ${fmt(total*(100-p)/100)} = ${margin.toLocaleString('en-IN')} votes. Therefore, the answer is ${margin.toLocaleString('en-IN')}.`,
      'percentage:election-margin','moderate'); },
  ()=>{ // number increased then decreased to original: second percent
    const x=pick([20,25,50]); const y=x/(100+x)*100; const ans=`${fmt(Math.round(y*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `A number is increased by ${x}% and then decreased by a certain percentage to bring it back to the original value. Find the percentage decrease.`,
      ans, pctOptions(Math.round(y*100)/100,[5,-5,10]).slice(1),
      `Step 1: Take the number as 100. After a ${x}% increase it becomes ${100+x}. Step 2: To return to 100, the decrease needed is ${x} on a base of ${100+x}. Step 3: Percentage decrease = (${x} ÷ ${100+x}) × 100 = ${fmt(Math.round(y*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:increase-restore-decrease','difficult'); },
  ()=>{ // three successive changes: final price
    const price=pick([1000,2000,4000,5000]), x=pick([10,20,25]), y=pick([10,20]), z=pick([10,25]); const fin=price*(1+x/100)*(1-y/100)*(1+z/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `The price of a share is ${money(price)}. It increases by ${x}%, then decreases by ${y}%, and then increases by ${z}%. Find the final price.`,
      money(fin), numOptions(fin,[price*0.05,-price*0.05,price*0.1]).slice(1).map(v=>money(v)),
      `Step 1: After a ${x}% increase: ${money(price)} × ${100+x}/100 = ${money(price*(1+x/100))}. Step 2: After a ${y}% decrease: ${money(price*(1+x/100))} × ${100-y}/100 = ${money(price*(1+x/100)*(1-y/100))}. Step 3: After a ${z}% increase: ${money(price*(1+x/100)*(1-y/100))} × ${100+z}/100 = ${money(fin)}. Therefore, the answer is ${money(fin)}.`,
      'percentage:three-changes-final','difficult'); },
  ()=>{ // exam: fails by marks, find maximum marks
    const max=pick([400,500,600,800]), passPct=pick([33,40,45,50]), failBy=pick([10,20,30]); const scored=max*passPct/100-failBy; if(!Number.isInteger(scored)||scored<=0) return null;
    return buildQ(Q,'Percentage',
      `A student scores ${scored} marks and fails by ${failBy} marks. If the pass percentage is ${passPct}%, find the maximum marks.`,
      fmt(max), numOptions(max,[max*0.1,-max*0.1,max*0.2]).slice(1),
      `Step 1: Passing marks = ${scored} + ${failBy} = ${scored+failBy}. Step 2: Passing marks are ${passPct}% of the maximum marks. Step 3: Maximum marks = ${scored+failBy} × 100/${passPct} = ${max}. Therefore, the answer is ${max}.`,
      'percentage:fails-by-find-max','moderate'); },
  ()=>{ // price falls: quantity purchasable increases
    const fall=pick([20,25,50]), qty=pick([10,20,25]); const newQty=qty/(1-fall/100); if(!Number.isInteger(newQty)) return null;
    return buildQ(Q,'Percentage',
      `The price of wheat falls by ${fall}%. A family can now buy ${newQty-qty} kg more wheat for the same money than the ${qty} kg it bought earlier. How much wheat can the family buy now?`,
      `${newQty} kg`, [`${newQty+5} kg`,`${newQty-5} kg`,`${qty} kg`],
      `Step 1: With a ${fall}% price fall, the same money buys 100/${100-fall} times the earlier quantity. Step 2: New quantity = ${qty} × 100/${100-fall}. Step 3: New quantity = ${newQty} kg. Therefore, the answer is ${newQty} kg.`,
      'percentage:price-fall-quantity','moderate'); },
  ()=>{ // income and expenditure both increase: savings change
    const income=pick([20000,30000,40000]), expPct=pick([60,70,80]), incRise=pick([10,20]), expRise=pick([5,10]); const exp=income*expPct/100, sav=income-exp; const newSav=income*(1+incRise/100)-exp*(1+expRise/100); const change=(newSav-sav)/sav*100; if(!Number.isInteger(newSav)) return null; const ans=`${fmt(Math.round(change*100)/100)}% increase`;
    return buildQ(Q,'Percentage',
      `A man's monthly income is ${money(income)} and he spends ${expPct}% of it. His income increases by ${incRise}% and his expenditure increases by ${expRise}%. Find the percentage increase in his savings.`,
      ans, [`${fmt(Math.round((change+5)*100)/100)}% increase`,`${fmt(Math.round(Math.abs(change-5)*100)/100)}% increase`,`${fmt(Math.round(change*100)/100)}% decrease`],
      `Step 1: Present savings = ${money(income)} − ${expPct}% of ${money(income)} = ${money(sav)}. Step 2: New income = ${money(income*(1+incRise/100))} and new expenditure = ${money(exp*(1+expRise/100))}, so new savings = ${money(newSav)}. Step 3: Increase in savings = (${fmt(newSav-sav)} ÷ ${sav}) × 100 = ${fmt(Math.round(change*100)/100)}% increase. Therefore, the answer is ${ans}.`,
      'percentage:savings-change','difficult'); },
  ()=>{ // three successive discounts equivalent
    const d1=pick([10,20,25]), d2=pick([10,20]), d3=pick([5,10]); const eff=100-(100-d1)*(100-d2)*(100-d3)/10000; const ans=`${fmt(Math.round(eff*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `A shopkeeper gives three successive discounts of ${d1}%, ${d2}% and ${d3}%. What single discount is equivalent to these three discounts?`,
      ans, pctOptions(Math.round(eff*100)/100,[5,-5,10]).slice(1),
      `Step 1: Take the marked price as 100. After the first discount: ${100-d1}. Step 2: After the second discount: ${100-d1} × ${100-d2}/100 = ${fmt((100-d1)*(100-d2)/100)}. After the third: ${fmt((100-d1)*(100-d2)/100)} × ${100-d3}/100 = ${fmt((100-d1)*(100-d2)*(100-d3)/10000)}. Step 3: Equivalent single discount = 100 − ${fmt((100-d1)*(100-d2)*(100-d3)/10000)} = ${fmt(Math.round(eff*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:three-discounts-equivalent','difficult'); },
  ()=>{ // depreciation amount over 2 years
    const orig=pick([10000,20000,25000,40000]), r=pick([10,20,25]); const after=orig*Math.pow(1-r/100,2); if(!Number.isInteger(after)) return null; const dep=orig-after;
    return buildQ(Q,'Percentage',
      `A machine worth ${money(orig)} depreciates at ${r}% per year. Find the total depreciation in its value over 2 years.`,
      money(dep), numOptions(dep,[orig*0.05,-orig*0.05,orig*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Value after 2 years = ${money(orig)} × (${100-r}/100)² = ${money(after)}. Step 2: Total depreciation = Original value − Value after 2 years. Step 3: Depreciation = ${money(orig)} − ${money(after)} = ${money(dep)}. Therefore, the answer is ${money(dep)}.`,
      'percentage:depreciation-amount-2yr','moderate'); },
  ()=>{ // two employees salary percent
    const a=pick([20000,25000,30000]), b=pick([25000,30000,40000]); if(a>=b) return null; const pct=(b-a)/a*100; const ans=`${fmt(Math.round(pct*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `A earns ${money(a)} per month and B earns ${money(b)} per month. By what percentage is B's salary more than A's salary?`,
      ans, pctOptions(Math.round(pct*100)/100,[5,-5,10]).slice(1),
      `Step 1: Difference in salary = ${money(b)} − ${money(a)} = ${money(b-a)}. Step 2: Percentage more is calculated on A's salary: (${b-a} ÷ ${a}) × 100. Step 3: B's salary is ${fmt(Math.round(pct*100)/100)}% more than A's. Therefore, the answer is ${ans}.`,
      'percentage:salary-compare-more','easy'); },
  ()=>{ // milk-water: add milk
    const total=pick([20,40,50]), milkPct=pick([60,70,80]), target=pick([85,90]); const milk=total*milkPct/100; const add=(target*total-100*milk)/(100-target); if(!Number.isInteger(add)) return null;
    return buildQ(Q,'Percentage',
      `A mixture of ${total} litres contains ${milkPct}% milk. How many litres of milk must be added to make the mixture ${target}% milk?`,
      `${add} litres`, [`${add+2} litres`,`${add-2} litres`,`${add+5} litres`],
      `Step 1: Milk present = ${milkPct}% of ${total} = ${fmt(milk)} litres. Step 2: Let x litres of milk be added: (${fmt(milk)} + x) ÷ (${total} + x) = ${target}/100. Step 3: Solving gives x = ${add} litres. Therefore, the answer is ${add} litres.`,
      'percentage:milk-add-milk','difficult'); },
  ()=>{ // successive decrease then increase: final price
    const price=pick([1000,2000,2500,4000]), x=pick([10,20,25]), y=pick([10,25,50]); const fin=price*(1-x/100)*(1+y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `The price of a phone is ${money(price)}. It decreases by ${x}% and then increases by ${y}%. Find the final price.`,
      money(fin), numOptions(fin,[price*0.05,-price*0.05,price*0.1]).slice(1).map(v=>money(v)),
      `Step 1: After a ${x}% decrease: ${money(price)} × ${100-x}/100 = ${money(price*(1-x/100))}. Step 2: After a ${y}% increase: ${money(price*(1-x/100))} × ${100+y}/100. Step 3: Final price = ${money(fin)}. Therefore, the answer is ${money(fin)}.`,
      'percentage:succ-dec-inc-final-price','moderate'); },
  ()=>{ // successive decrease then increase: net change salary
    const x=pick([10,20,25]), y=pick([10,25,50]); const net=(1-x/100)*(1+y/100)-1; const pct=Math.abs(net*100); const kind=net>0?'increase':'decrease'; const ans=`${fmt(Math.round(pct*100)/100)}% ${kind}`;
    return buildQ(Q,'Percentage',
      `A salary decreases by ${x}% in the first year and increases by ${y}% in the second year. Find the net change in salary.`,
      ans, [`${fmt(Math.round((pct+5)*100)/100)}% ${kind}`,`${fmt(Math.round(Math.abs(pct-3)*100)/100)}% ${kind}`,`${fmt(Math.round(pct*100)/100)}% ${kind==='increase'?'decrease':'increase'}`],
      `Step 1: Take the starting salary as 100. After a ${x}% decrease it becomes ${100-x}. Step 2: After a ${y}% increase: ${100-x} × ${100+y}/100 = ${fmt((100-x)*(100+y)/100)}. Step 3: Net change = ${fmt((100-x)*(100+y)/100)} − 100, which is a ${fmt(Math.round(pct*100)/100)}% ${kind}. Therefore, the answer is ${ans}.`,
      'percentage:succ-dec-inc-net-salary','moderate'); },
  ()=>{ // successive decrease then increase: original population
    const x=pick([10,20,25]), y=pick([25,50]); const orig=pick([8000,10000,20000,40000]); const fin=orig*(1-x/100)*(1+y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `The population of a town decreases by ${x}% in the first year and increases by ${y}% in the second year. If the final population is ${fin.toLocaleString('en-IN')}, find the original population.`,
      fmt(orig), numOptions(orig,[orig*0.1,-orig*0.1,orig*0.05]).slice(1),
      `Step 1: Let the original population be P. After the two changes: P × ${100-x}/100 × ${100+y}/100 = ${fin.toLocaleString('en-IN')}. Step 2: P = ${fin.toLocaleString('en-IN')} × 100 × 100 ÷ (${100-x} × ${100+y}). Step 3: P = ${orig.toLocaleString('en-IN')}. Therefore, the answer is ${orig.toLocaleString('en-IN')}.`,
      'percentage:succ-dec-inc-original-population','moderate'); },
  ()=>{ // percent of percent
    const base=pick([200,400,500,800,1000]), p1=pick([20,25,40,50]), p2=pick([10,20,30,50]); const v=base*p1/100*p2/100; if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Percentage',
      `Find ${p2}% of ${p1}% of ${base}.`,
      fmt(v), numOptions(v,[base*0.02,-base*0.02,base*0.05]).slice(1),
      `Step 1: First find ${p1}% of ${base} = ${base} × ${p1}/100 = ${fmt(base*p1/100)}. Step 2: Then find ${p2}% of ${fmt(base*p1/100)} = ${fmt(base*p1/100)} × ${p2}/100. Step 3: Result = ${v}. Therefore, the answer is ${v}.`,
      `percentage:percent-of-percent-${p1}-${p2}`,'moderate'); },
  ()=>{ // salary increment percent from old and new
    const old=pick([20000,25000,30000,40000]), inc=pick([10,20,25]); const nw=old*(1+inc/100); const ans=`${fmt(inc)}%`;
    return buildQ(Q,'Percentage',
      `An employee's salary increases from ${money(old)} to ${money(nw)}. Find the percentage increase in salary.`,
      ans, pctOptions(inc,[5,-5,10]).slice(1),
      `Step 1: Increase in salary = ${money(nw)} − ${money(old)} = ${money(nw-old)}. Step 2: Percentage increase = (${nw-old} ÷ ${old}) × 100. Step 3: Percentage increase = ${fmt(inc)}%. Therefore, the answer is ${ans}.`,
      'percentage:salary-increment-percent','easy'); },
  ()=>{ // boys girls pass percent combined
    const boys=pick([100,150,200]), girls=pick([100,150,200]), bp=pick([60,70,80]), gp=pick([50,60,70]); const totalPass=boys*bp/100+girls*gp/100; const pct=totalPass/(boys+girls)*100; if(!Number.isInteger(totalPass)) return null; const ans=`${fmt(Math.round(pct*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `In a class, ${boys} boys and ${girls} girls appeared in an examination. ${bp}% of the boys and ${gp}% of the girls passed. What percentage of all the students passed?`,
      ans, pctOptions(Math.round(pct*100)/100,[5,-5,10]).slice(1),
      `Step 1: Boys who passed = ${bp}% of ${boys} = ${fmt(boys*bp/100)}. Girls who passed = ${gp}% of ${girls} = ${fmt(girls*gp/100)}. Step 2: Total passed = ${fmt(totalPass)} out of ${boys+girls} students. Step 3: Percentage passed = (${fmt(totalPass)} ÷ ${boys+girls}) × 100 = ${fmt(Math.round(pct*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:boys-girls-pass','moderate'); },
  ()=>{ // population births deaths net
    const pop=pick([10000,20000,50000]), birth=pick([8,10,12]), death=pick([3,4,5]); const net=birth-death; const after=pop*(1+net/100); if(!Number.isInteger(after)) return null;
    return buildQ(Q,'Percentage',
      `The population of a town is ${pop.toLocaleString('en-IN')}. In one year, births add ${birth}% to the population and deaths reduce it by ${death}%. Find the population after one year.`,
      fmt(after), numOptions(after,[pop*0.02,-pop*0.02,pop*0.05]).slice(1),
      `Step 1: Net increase = ${birth}% − ${death}% = ${net}%. Step 2: Increase in population = ${net}% of ${pop.toLocaleString('en-IN')} = ${fmt(pop*net/100)}. Step 3: Population after one year = ${pop.toLocaleString('en-IN')} + ${fmt(pop*net/100)} = ${after.toLocaleString('en-IN')}. Therefore, the answer is ${after.toLocaleString('en-IN')}.`,
      'percentage:population-births-deaths','moderate'); },
  ()=>{ // number percent increase then decrease net (number context)
    const x=pick([20,25,40,50]), y=pick([10,20,25]); const net=(1+x/100)*(1-y/100)-1; const pct=Math.abs(net*100); const kind=net>0?'increase':'decrease'; const ans=`${fmt(Math.round(pct*100)/100)}% ${kind}`;
    return buildQ(Q,'Percentage',
      `A number is first increased by ${x}% and then decreased by ${y}%. Find the net percentage change in the number.`,
      ans, [`${fmt(Math.round((pct+5)*100)/100)}% ${kind}`,`${fmt(Math.round(Math.abs(pct-3)*100)/100)}% ${kind}`,`${fmt(Math.round(pct*100)/100)}% ${kind==='increase'?'decrease':'increase'}`],
      `Step 1: Take the number as 100. After a ${x}% increase it becomes ${100+x}. Step 2: After a ${y}% decrease: ${100+x} × ${100-y}/100 = ${fmt((100+x)*(100-y)/100)}. Step 3: Net change = ${fmt((100+x)*(100-y)/100)} − 100, which is a ${fmt(Math.round(pct*100)/100)}% ${kind}. Therefore, the answer is ${ans}.`,
      'percentage:number-net-change','moderate'); },
  ()=>{ // successive increase twice: original population
    const x=pick([10,20,25]), y=pick([10,20,25]); const orig=pick([8000,10000,16000,20000]); const fin=orig*(1+x/100)*(1+y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `The population of a village increases by ${x}% in the first year and by ${y}% in the second year. If the population after 2 years is ${fin.toLocaleString('en-IN')}, find the original population.`,
      fmt(orig), numOptions(orig,[orig*0.1,-orig*0.1,orig*0.05]).slice(1),
      `Step 1: Let the original population be P. After two increases: P × ${100+x}/100 × ${100+y}/100 = ${fin.toLocaleString('en-IN')}. Step 2: P = ${fin.toLocaleString('en-IN')} × 100 × 100 ÷ (${100+x} × ${100+y}). Step 3: P = ${orig.toLocaleString('en-IN')}. Therefore, the answer is ${orig.toLocaleString('en-IN')}.`,
      'percentage:succ-inc-inc-original','moderate'); },
  ()=>{ // successive decrease twice: original price
    const x=pick([10,20,25]), y=pick([10,20]); const orig=pick([1000,2000,4000,5000]); const fin=orig*(1-x/100)*(1-y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `The price of a gadget decreases by ${x}% in the first month and by ${y}% in the second month. If the final price is ${money(fin)}, find the original price.`,
      money(orig), numOptions(orig,[orig*0.1,-orig*0.1,orig*0.2]).slice(1).map(v=>money(v)),
      `Step 1: Let the original price be P. After two decreases: P × ${100-x}/100 × ${100-y}/100 = ${money(fin)}. Step 2: P = ${money(fin)} × 100 × 100 ÷ (${100-x} × ${100-y}). Step 3: Original price = ${money(orig)}. Therefore, the answer is ${money(orig)}.`,
      'percentage:succ-dec-dec-original','moderate'); },
  ()=>{ // marks improvement percent
    const first=pick([40,50,60,80]), inc=pick([10,20,25,50]); const second=first*(1+inc/100); const ans=`${fmt(inc)}%`;
    return buildQ(Q,'Percentage',
      `A student's marks increase from ${first} to ${fmt(second)} in the next test. Find the percentage increase in marks.`,
      ans, pctOptions(inc,[5,-5,10]).slice(1),
      `Step 1: Increase in marks = ${fmt(second)} − ${first} = ${fmt(second-first)}. Step 2: Percentage increase = (${fmt(second-first)} ÷ ${first}) × 100. Step 3: Percentage increase = ${fmt(inc)}%. Therefore, the answer is ${ans}.`,
      'percentage:marks-improvement','easy'); },
  ()=>{ // expenditure change: price up, consumption down
    const priceUp=pick([20,25,50]), consDown=pick([10,20]); const net=(1+priceUp/100)*(1-consDown/100)-1; const pct=Math.abs(net*100); const kind=net>0?'increase':'decrease'; const ans=`${fmt(Math.round(pct*100)/100)}% ${kind}`;
    return buildQ(Q,'Percentage',
      `The price of petrol increases by ${priceUp}% and a family reduces its consumption by ${consDown}%. Find the net percentage change in the family's expenditure on petrol.`,
      ans, [`${fmt(Math.round((pct+5)*100)/100)}% ${kind}`,`${fmt(Math.round(Math.abs(pct-3)*100)/100)}% ${kind}`,`${fmt(Math.round(pct*100)/100)}% ${kind==='increase'?'decrease':'increase'}`],
      `Step 1: Expenditure = Price × Consumption. Take both as 100 initially, so expenditure = 10000 units. Step 2: New expenditure = ${100+priceUp} × ${100-consDown} = ${(100+priceUp)*(100-consDown)}. Step 3: Net change = (${(100+priceUp)*(100-consDown)} − 10000) ÷ 10000 × 100 = ${fmt(Math.round(pct*100)/100)}% ${kind}. Therefore, the answer is ${ans}.`,
      'percentage:expenditure-change','difficult'); },
  ()=>{ // votes margin percent
    const total=pick([20000,40000,50000]), p=pick([55,60,65]); const marginPct=2*p-100; const ans=`${fmt(marginPct)}%`;
    return buildQ(Q,'Percentage',
      `In an election between two candidates, the winning candidate got ${p}% of the total votes. By what percentage of the total votes did the winner defeat the loser?`,
      ans, pctOptions(marginPct,[5,-5,10]).slice(1),
      `Step 1: Loser's share = 100 − ${p} = ${100-p}% of the total votes. Step 2: Margin = Winner's share − Loser's share = ${p}% − ${100-p}%. Step 3: Margin = ${fmt(marginPct)}% of the total votes. Therefore, the answer is ${ans}.`,
      'percentage:election-margin-percent','easy'); },
  ()=>{ // salary increments twice: final
    const sal=pick([20000,25000,30000,40000]), x=pick([10,20,25]), y=pick([10,20]); const fin=sal*(1+x/100)*(1+y/100); if(!Number.isInteger(fin)) return null;
    return buildQ(Q,'Percentage',
      `An employee's salary of ${money(sal)} increases by ${x}% in the first year and by ${y}% in the second year. Find the final salary.`,
      money(fin), numOptions(fin,[sal*0.05,-sal*0.05,sal*0.1]).slice(1).map(v=>money(v)),
      `Step 1: After a ${x}% increase: ${money(sal)} × ${100+x}/100 = ${money(sal*(1+x/100))}. Step 2: After a further ${y}% increase: ${money(sal*(1+x/100))} × ${100+y}/100. Step 3: Final salary = ${money(fin)}. Therefore, the answer is ${money(fin)}.`,
      'percentage:succ-inc-inc-final-salary','moderate'); },
  ()=>{ // discount then tax: net price
    const mp=pick([1000,2000,2500,5000]), d=pick([10,20,25]), tax=pick([5,10,18]); const net=mp*(1-d/100)*(1+tax/100); if(!Number.isInteger(net)) return null;
    return buildQ(Q,'Percentage',
      `An article marked at ${money(mp)} is sold at a discount of ${d}%. A tax of ${tax}% is then charged on the discounted price. Find the final price paid by the customer.`,
      money(net), numOptions(net,[mp*0.05,-mp*0.05,mp*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Discounted price = ${money(mp)} × ${100-d}/100 = ${money(mp*(1-d/100))}. Step 2: Tax of ${tax}% on ${money(mp*(1-d/100))} = ${money(mp*(1-d/100)*tax/100)}. Step 3: Final price = ${money(mp*(1-d/100))} + ${money(mp*(1-d/100)*tax/100)} = ${money(net)}. Therefore, the answer is ${money(net)}.`,
      'percentage:discount-then-tax','moderate'); },
  ()=>{ // salary after tax
    const sal=pick([30000,40000,50000,60000]), tax=pick([10,20,30]); const net=sal*(1-tax/100);
    return buildQ(Q,'Percentage',
      `An employee's gross monthly salary is ${money(sal)}. Income tax of ${tax}% is deducted from the salary. Find the net monthly salary.`,
      money(net), numOptions(net,[sal*0.05,-sal*0.05,sal*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Tax deducted = ${tax}% of ${money(sal)} = ${money(sal*tax/100)}. Step 2: Net salary = Gross salary − Tax = ${money(sal)} − ${money(sal*tax/100)}. Step 3: Net monthly salary = ${money(net)}. Therefore, the answer is ${money(net)}.`,
      'percentage:salary-after-tax','easy'); },
  ()=>{ // population 3 years growth
    const pop=pick([10000,20000,40000]), r=pick([5,10,20]); const after=pop*Math.pow(1+r/100,3); if(!Number.isInteger(after)) return null;
    return buildQ(Q,'Percentage',
      `The population of a town is ${pop.toLocaleString('en-IN')}. It increases by ${r}% every year. Find the population after 3 years.`,
      fmt(after), numOptions(after,[pop*0.05,-pop*0.05,pop*0.1]).slice(1),
      `Step 1: Population after 1 year = ${pop.toLocaleString('en-IN')} × ${100+r}/100 = ${fmt(pop*(1+r/100))}. Step 2: Apply the same ${r}% yearly increase for 3 years: ${pop.toLocaleString('en-IN')} × (${100+r}/100)^3. Step 3: Population after 3 years = ${after.toLocaleString('en-IN')}. Therefore, the answer is ${after.toLocaleString('en-IN')}.`,
      'percentage:population-3yr-growth','moderate'); },
  ()=>{ // invalid votes
    const total=pick([20000,40000,50000,60000]), invalidPct=pick([2,4,5,10]), p=pick([55,60,65]); const valid=total*(100-invalidPct)/100; const winner=valid*p/100; if(!Number.isInteger(winner)) return null;
    return buildQ(Q,'Percentage',
      `In an election, ${total.toLocaleString('en-IN')} votes were polled and ${invalidPct}% of them were invalid. The winning candidate got ${p}% of the valid votes. How many votes did the winning candidate get?`,
      fmt(winner), numOptions(winner,[total*0.05,-total*0.05,total*0.1]).slice(1),
      `Step 1: Valid votes = ${total.toLocaleString('en-IN')} × ${100-invalidPct}/100 = ${fmt(valid)}. Step 2: Winner's votes = ${p}% of ${fmt(valid)} = ${fmt(valid)} × ${p}/100. Step 3: Winner's votes = ${winner.toLocaleString('en-IN')}. Therefore, the answer is ${winner.toLocaleString('en-IN')}.`,
      'percentage:invalid-votes','moderate'); },
  ()=>{ // evaporation: water loss percent
    const vol=pick([20,40,50,80]), lossPct=pick([5,10,15,20]); const left=vol*(1-lossPct/100);
    return buildQ(Q,'Percentage',
      `A container holds ${vol} litres of water. Due to evaporation, ${lossPct}% of the water is lost. How many litres of water remain?`,
      `${fmt(left)} litres`, [`${fmt(left+2)} litres`,`${fmt(left-2)} litres`,`${fmt(left+5)} litres`],
      `Step 1: Water lost = ${lossPct}% of ${vol} = ${fmt(vol*lossPct/100)} litres. Step 2: Water remaining = ${vol} − ${fmt(vol*lossPct/100)}. Step 3: Water remaining = ${fmt(left)} litres. Therefore, the answer is ${fmt(left)} litres.`,
      'percentage:evaporation','easy'); },
  ()=>{ // two subjects weightage percent
    const m1=pick([60,70,80]), max1=pick([100,150]), m2=pick([40,50,60]), max2=pick([50,100]); const pct=(m1+m2)/(max1+max2)*100; if(!Number.isInteger(Math.round(pct*100)/100)) return null; const ans=`${fmt(Math.round(pct*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `A student scores ${m1} out of ${max1} in Mathematics and ${m2} out of ${max2} in Science. Find the overall percentage of marks.`,
      ans, pctOptions(Math.round(pct*100)/100,[5,-5,10]).slice(1),
      `Step 1: Total marks obtained = ${m1} + ${m2} = ${m1+m2}. Maximum marks = ${max1} + ${max2} = ${max1+max2}. Step 2: Overall percentage = (${m1+m2} ÷ ${max1+max2}) × 100. Step 3: Overall percentage = ${fmt(Math.round(pct*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:two-subjects-overall','easy'); },
  ()=>{ // rent percent remaining
    const income=pick([20000,30000,40000,50000]), rentPct=pick([20,25,30]); const left=income*(100-rentPct)/100;
    return buildQ(Q,'Percentage',
      `A man earns ${money(income)} per month and pays ${rentPct}% of his income as house rent. How much money is left with him after paying the rent?`,
      money(left), numOptions(left,[income*0.05,-income*0.05,income*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Rent paid = ${rentPct}% of ${money(income)} = ${money(income*rentPct/100)}. Step 2: Money left = ${money(income)} − ${money(income*rentPct/100)}. Step 3: Money left = ${money(left)}. Therefore, the answer is ${money(left)}.`,
      'percentage:rent-remaining','easy'); },
  ()=>{ // percent of number given sum
    const total=pick([200,300,400,500]), p=pick([20,25,40,50]); const part=total*p/100; const rest=total-part;
    return buildQ(Q,'Percentage',
      `${p}% of a number is ${part}. Find the number.`,
      fmt(total), numOptions(total,[total*0.1,-total*0.1,total*0.2]).slice(1),
      `Step 1: Let the number be N. Then ${p}% of N = ${part}. Step 2: N × ${p}/100 = ${part}, so N = ${part} × 100/${p}. Step 3: N = ${total}. Therefore, the answer is ${total}.`,
      'percentage:find-number-from-percent','easy'); },
  ()=>{ // grace marks percent
    const max=pick([400,500,600]), scored=pick([120,150,180,200]), grace=pick([10,20,30]); const pct=(scored+grace)/max*100; const ans=`${fmt(Math.round(pct*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `A student scores ${scored} marks out of ${max}. The examiner gives ${grace} grace marks. What is the student's percentage after the grace marks?`,
      ans, pctOptions(Math.round(pct*100)/100,[5,-5,10]).slice(1),
      `Step 1: Marks after grace = ${scored} + ${grace} = ${scored+grace}. Step 2: Percentage = (${scored+grace} ÷ ${max}) × 100. Step 3: Percentage = ${fmt(Math.round(pct*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:grace-marks','easy'); },
  ()=>{ // scrap value percent
    const orig=pick([10000,20000,25000,40000]), r=pick([10,20]); const after=orig*Math.pow(1-r/100,2); if(!Number.isInteger(after)) return null; const pct=after/orig*100; const ans=`${fmt(Math.round(pct*100)/100)}%`;
    return buildQ(Q,'Percentage',
      `A machine worth ${money(orig)} depreciates at ${r}% per year. What percentage of its original value remains after 2 years?`,
      ans, pctOptions(Math.round(pct*100)/100,[5,-5,10]).slice(1),
      `Step 1: Value after 2 years = ${money(orig)} × (${100-r}/100)² = ${money(after)}. Step 2: Percentage remaining = (${after} ÷ ${orig}) × 100. Step 3: Percentage remaining = ${fmt(Math.round(pct*100)/100)}%. Therefore, the answer is ${ans}.`,
      'percentage:depreciation-percent-remaining','moderate'); },
];
/* ================= Profit & Loss ================= */
const profitLossFamilies = [
  ()=>{ const cp=pick([400,500,600,800,1000,1200]); const p=pick([10,15,20,25,30]); const sp=cp*(100+p)/100;
    return buildQ(Q,'Profit & Loss',`An article is bought for ${money(cp)} and sold at a profit of ${p}%. Find the selling price.`, money(sp), numOptions(sp,[20,-20,50,-50],money).slice(1),
      `Step 1: Profit = ${p}% of ${cp} = ${fmt(cp*p/100)}. Step 2: Selling price = cost price + profit = ${cp} + ${fmt(cp*p/100)}. Step 3: Selling price = ${money(sp)}. Therefore, the answer is ${money(sp)}.`,
      'profit-loss:cp-profit-find-sp','easy'); },
  ()=>{ const cp=pick([500,600,800,1000,1500]); const p=pick([10,20,25,30]); const sp=cp*(100+p)/100;
    return buildQ(Q,'Profit & Loss',`An article is sold for ${money(sp)} at a profit of ${p}%. Find the cost price.`, money(cp), numOptions(cp,[25,-25,50,-50],money).slice(1),
      `Step 1: Selling price is ${100+p}% of the cost price. Step 2: Cost price = ${sp} × 100 ÷ ${100+p}. Step 3: Cost price = ${money(cp)}. Therefore, the answer is ${money(cp)}.`,
      'profit-loss:sp-profit-find-cp','moderate'); },
  ()=>{ const cp=pick([400,500,800,1000,1200]); const l=pick([5,10,15,20]); const sp=cp*(100-l)/100;
    return buildQ(Q,'Profit & Loss',`An article is sold for ${money(sp)} at a loss of ${l}%. Find the cost price.`, money(cp), numOptions(cp,[25,-25,50,-50],money).slice(1),
      `Step 1: Selling price is ${100-l}% of the cost price. Step 2: Cost price = ${sp} × 100 ÷ ${100-l}. Step 3: Cost price = ${money(cp)}. Therefore, the answer is ${money(cp)}.`,
      'profit-loss:sp-loss-find-cp','moderate'); },
  ()=>{ const mp=pick([1000,1200,1500,2000,2500]); const d=pick([10,15,20,25]); const p=pick([10,15,20,25]); const sp=mp*(100-d)/100; const cp=sp*100/(100+p);
    if(!Number.isInteger(cp)) throw new Error('retry');
    return buildQ(Q,'Profit & Loss',`The marked price of an article is ${money(mp)}. It is sold at a discount of ${d}% and the shopkeeper still makes a profit of ${p}%. Find the cost price.`, money(cp), numOptions(cp,[50,-50,100,-100],money).slice(1),
      `Step 1: Selling price after ${d}% discount = ${mp} × ${100-d}/100 = ${fmt(sp)}. Step 2: This selling price is ${100+p}% of the cost price, so cost price = ${fmt(sp)} × 100 ÷ ${100+p}. Step 3: Cost price = ${money(cp)}. Therefore, the answer is ${money(cp)}.`,
      'profit-loss:mp-discount-profit-find-cp','difficult'); },
  ()=>{ const sp=pick([990,1200,1500,1800,2400]); const x=pick([10,20]); const v=x*x/100;
    return buildQ(Q,'Profit & Loss',`Two articles are sold at the same price of ${money(sp)} each. One is sold at a profit of ${x}% and the other at a loss of ${x}%. Find the net profit or loss percentage on the whole transaction.`, fmt(v)+'% loss', [fmt(v)+'% profit', fmt(v+2)+'% loss', 'No profit, no loss'],
      `Step 1: When two articles are sold at the same price with equal profit and loss percentages, there is always a net loss. Step 2: Net loss percent = (${x}² ÷ 100)% = ${fmt(v)}%. Step 3: So the whole transaction results in a loss of ${fmt(v)}%. Therefore, the answer is ${fmt(v)}% loss.`,
      'profit-loss:two-articles-same-sp','difficult'); },
  ()=>{ const a=ri(8,15); const b=a-ri(1,3); const p=(a-b)/b*100;
    return buildQ(Q,'Profit & Loss',`The cost price of ${a} articles is equal to the selling price of ${b} articles. Find the profit or loss percentage.`, fmt1(p)+'% profit', [fmt1(p)+'% loss', fmt1(p+5)+'% profit', fmt1(p+10)+'% profit'],
      `Step 1: Let the selling price of 1 article be Rs. 1. Then the selling price of ${b} articles is Rs. ${b}, which equals the cost price of ${a} articles. Step 2: Cost price of 1 article = ${b}/${a}, so profit per article = 1 − ${b}/${a} = ${a-b}/${a}. Step 3: Profit percent = (${a-b}/${a}) ÷ (${b}/${a}) × 100 = ${fmt1(p)}% profit. Therefore, the answer is ${fmt1(p)}% profit.`,
      'profit-loss:cp-of-a-equals-sp-of-b','difficult'); },
  ()=>{ const w=pick([800,900,950]); const v=(1000-w)/w*100;
    return buildQ(Q,'Profit & Loss',`A dishonest shopkeeper uses a false weight of ${w} g instead of 1 kg and sells his goods at the cost price. Find his profit percentage.`, fmt1(v)+'% profit', [fmt1(v)+'% loss', fmt1(v+5)+'% profit', fmt1(v+10)+'% profit'],
      `Step 1: The shopkeeper charges for 1000 g but delivers only ${w} g, gaining ${1000-w} g on every sale. Step 2: Profit percent is calculated on the quantity actually delivered: (${1000-w} ÷ ${w}) × 100. Step 3: Profit percent = ${fmt1(v)}%. Therefore, the answer is ${fmt1(v)}% profit.`,
      'profit-loss:false-weight','difficult'); },
  ()=>{ const mp=pick([800,1000,1200,1500,2000]); const d1=pick([10,20,25]), d2=pick([5,10,15]); const sp=mp*(100-d1)/100*(100-d2)/100;
    return buildQ(Q,'Profit & Loss',`An article marked at ${money(mp)} is sold after two successive discounts of ${d1}% and ${d2}%. Find the selling price.`, money(sp), numOptions(sp,[20,-20,50,-50],money).slice(1),
      `Step 1: After the first discount: ${mp} × ${100-d1}/100 = ${fmt(mp*(100-d1)/100)}. Step 2: After the second discount: ${fmt(mp*(100-d1)/100)} × ${100-d2}/100 = ${fmt(sp)}. Step 3: Selling price = ${money(sp)}. Therefore, the answer is ${money(sp)}.`,
      'profit-loss:successive-discounts-sp','moderate'); },
  ()=>{ const cp=pick([500,600,800,1000]); const p1=pick([10,15,20]); const sp1=cp*(100+p1)/100; const extra=pick([50,100,150]); const sp2=sp1+extra; const p=(sp2-cp)/cp*100;
    return buildQ(Q,'Profit & Loss',`An article is sold for ${money(sp1)} at a profit of ${p1}%. If it were sold for ${money(sp2)}, what would the profit percentage be?`, fmt1(p)+'% profit', [fmt1(p)+'% loss', fmt1(p+5)+'% profit', fmt1(p-5)+'% profit'],
      `Step 1: Cost price = ${sp1} × 100 ÷ ${100+p1} = ${money(cp)}. Step 2: At a selling price of ${money(sp2)}, profit = ${sp2} − ${cp} = ${fmt(sp2-cp)}. Step 3: Profit percent = ${fmt(sp2-cp)} ÷ ${cp} × 100 = ${fmt1(p)}%. Therefore, the answer is ${fmt1(p)}% profit.`,
      'profit-loss:sold-for-more-profit','difficult'); },
  ()=>{ const buy=pick([2,3,4]); const free=1; const v=free/(buy+free)*100;
    return buildQ(Q,'Profit & Loss',`A shopkeeper offers a scheme: buy ${buy} articles and get ${free} article free. What is the effective discount percentage?`, fmt1(v)+'% discount', [fmt1(v+5)+'% discount', fmt1(v+10)+'% discount', fmt1(v)+'% profit'],
      `Step 1: The customer pays for ${buy} articles but receives ${buy+free} articles. Step 2: The free article is ${free} out of ${buy+free} articles received. Step 3: Effective discount = ${free}/${buy+free} × 100 = ${fmt1(v)}%. Therefore, the answer is ${fmt1(v)}% discount.`,
      'profit-loss:buy-get-free-discount','moderate'); },
  ()=>{ const r1=pick([30,40,50]), r2=pick([60,70,80]); const a=ri(2,4), b=ri(1,3); const p=pick([10,20,25]); const cp=(r1*a+r2*b)/(a+b); const sp=cp*(100+p)/100;
    return buildQ(Q,'Profit & Loss',`A mixture is prepared by mixing rice costing ${money(r1)} per kg and rice costing ${money(r2)} per kg in the ratio ${a} : ${b}. At what price per kg should the mixture be sold to gain ${p}%?`, money(sp), numOptions(sp,[2,-2,5,-5],money).slice(1),
      `Step 1: Total cost of ${a+b} kg of mixture = ${r1} × ${a} + ${r2} × ${b} = ${r1*a+r2*b}, so cost price per kg = ${r1*a+r2*b} ÷ ${a+b} = ${fmt(cp)}. Step 2: Selling price for ${p}% gain = ${fmt(cp)} × ${100+p}/100 = ${fmt(sp)}. Step 3: Selling price = ${money(sp)} per kg. Therefore, the answer is ${money(sp)}.`,
      'profit-loss:mixture-selling-price','difficult'); },
  ()=>{ const cp=pick([400,500,600,800]); const l=pick([5,10,15,20]); const sp=cp*(100-l)/100;
    return buildQ(Q,'Profit & Loss',`An article costing ${money(cp)} is sold at a loss of ${l}%. Find the selling price.`, money(sp), numOptions(sp,[20,-20,40,-40],money).slice(1),
      `Step 1: Loss = ${l}% of ${cp} = ${fmt(cp*l/100)}. Step 2: Selling price = cost price − loss = ${cp} − ${fmt(cp*l/100)}. Step 3: Selling price = ${money(sp)}. Therefore, the answer is ${money(sp)}.`,
      'profit-loss:cp-loss-find-sp','easy'); },
  ()=>{ // bought and sold: profit percentage
    const cp=pick([400,500,800,1000,1200,1500]), p=pick([10,15,20,25,30]); const sp=cp*(100+p)/100;
    const ans=`${fmt(p)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `A trader buys a jacket for ${money(cp)} and sells it for ${money(sp)}. Find his profit percentage.`,
      ans, [`${fmt(p)}% loss`,`${fmt(p+5)}% profit`,`${fmt(Math.abs(p-5))}% profit`],
      `Step 1: Profit = Selling price − Cost price = ${money(sp)} − ${money(cp)} = ${money(sp-cp)}. Step 2: Profit percentage = (${sp-cp} ÷ ${cp}) × 100. Step 3: Profit percentage = ${fmt(p)}% profit. Therefore, the answer is ${ans}.`,
      'profit-loss:bought-sold-profit-percent','easy'); },
  ()=>{ // markup then discount: profit percentage
    const m=pick([20,25,40,50]), d=pick([5,10,20,25]); const eff=(100+m)*(100-d)/100-100; if(eff<=0) return null;
    const ans=`${fmt(Math.round(eff*100)/100)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `A shopkeeper marks a shirt ${m}% above its cost price and then gives a ${d}% discount on the marked price. Find his profit percentage.`,
      ans, [`${fmt(Math.round((eff+5)*100)/100)}% profit`,`${fmt(Math.round(Math.abs(eff-4)*100)/100)}% profit`,`${fmt(Math.round(eff*100)/100)}% loss`],
      `Step 1: Take the cost price as 100. Marked price = 100 × ${100+m}/100 = ${100+m}. Step 2: Selling price after ${d}% discount = ${100+m} × ${100-d}/100 = ${fmt((100+m)*(100-d)/100)}. Step 3: Profit = ${fmt((100+m)*(100-d)/100)} − 100 = ${fmt(Math.round(eff*100)/100)}% profit. Therefore, the answer is ${ans}.`,
      'profit-loss:markup-discount-profit-percent','moderate'); },
  ()=>{ // markup then discount: selling price
    const cp=pick([500,800,1000,1200,2000]), m=pick([20,25,40,50]), d=pick([10,20,25]); const sp=cp*(100+m)/100*(100-d)/100; if(!Number.isInteger(sp)) return null;
    return buildQ(Q,'Profit & Loss',
      `A watch costing ${money(cp)} is marked ${m}% above the cost price. It is then sold at a discount of ${d}%. Find the selling price.`,
      money(sp), numOptions(sp,[cp*0.05,-cp*0.05,cp*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Marked price = ${money(cp)} × ${100+m}/100 = ${money(cp*(100+m)/100)}. Step 2: Selling price = ${money(cp*(100+m)/100)} × ${100-d}/100. Step 3: Selling price = ${money(sp)}. Therefore, the answer is ${money(sp)}.`,
      'profit-loss:markup-discount-selling-price','moderate'); },
  ()=>{ // two articles: net loss amount
    const sp=pick([990,1980,2970,3960]), p=pick([10,20]); const cp1=sp*100/(100+p), cp2=sp*100/(100-p); const loss=cp1+cp2-2*sp; if(!Number.isInteger(loss)) return null;
    return buildQ(Q,'Profit & Loss',
      `Two articles are sold at ${money(sp)} each. One is sold at a gain of ${p}% and the other at a loss of ${p}%. Find the net loss in rupees.`,
      money(loss), numOptions(loss,[10,-10,25]).slice(1).map(v=>money(v)),
      `Step 1: Cost price of the first article = ${money(sp)} × 100/${100+p} = ${money(cp1)}. Step 2: Cost price of the second article = ${money(sp)} × 100/${100-p} = ${money(cp2)}. Step 3: Total cost = ${money(cp1+cp2)} and total selling price = ${money(2*sp)}, so net loss = ${money(loss)}. Therefore, the answer is ${money(loss)}.`,
      'profit-loss:two-articles-net-loss-amount','difficult'); },
  ()=>{ // false weight with declared profit
    const w=pick([800,900,950]), p=pick([10,20]); const eff=(1000*(100+p)/100/w-1)*100; const ans=`${fmt(Math.round(eff*100)/100)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `A shopkeeper uses a false weight of ${w} g instead of 1 kg and sells his goods at a profit of ${p}% on the cost price. Find his actual profit percentage.`,
      ans, [`${fmt(Math.round((eff+5)*100)/100)}% profit`,`${fmt(Math.round(Math.abs(eff-5)*100)/100)}% profit`,`${fmt(p)}% profit`],
      `Step 1: For every 1000 g charged, he delivers only ${w} g, so his cost is for ${w} g but he receives the price of 1000 g with ${p}% profit. Step 2: Actual profit percentage = ((1000 × ${100+p}/100) ÷ ${w} − 1) × 100. Step 3: Actual profit percentage = ${fmt(Math.round(eff*100)/100)}% profit. Therefore, the answer is ${ans}.`,
      'profit-loss:false-weight-with-profit','difficult'); },
  ()=>{ // buy x get 2 free
    const x=pick([2,3,4,6,8]); const d=2/(x+2)*100; const ans=`${fmt(Math.round(d*100)/100)}%`;
    return buildQ(Q,'Profit & Loss',
      `A store offers a scheme: buy ${x} shirts and get 2 free. What is the effective discount percentage?`,
      ans, pctOptions(Math.round(d*100)/100,[5,-5,10]).slice(1),
      `Step 1: The customer pays for ${x} shirts but receives ${x+2} shirts. Step 2: Free shirts = 2 out of ${x+2}. Step 3: Discount percentage = (2 ÷ ${x+2}) × 100 = ${fmt(Math.round(d*100)/100)}%. Therefore, the answer is ${ans}.`,
      'profit-loss:buy-get-two-free','moderate'); },
  ()=>{ // mixture: tea context
    const a=ri(2,5), b=ri(2,5), r1=pick([40,50,60]), r2=pick([70,80,90]), p=pick([10,20,25]);
    const cp=(r1*a+r2*b)/(a+b), sp=cp*(100+p)/100;
    return buildQ(Q,'Profit & Loss',
      `A grocer mixes ${a} kg of tea at ${money(r1)} per kg with ${b} kg of tea at ${money(r2)} per kg. At what price per kg should he sell the mixture to gain ${p}%?`,
      money(sp), numOptions(sp,[2,-2,5]).slice(1).map(v=>money(v)),
      `Step 1: Total cost of ${a+b} kg of tea = ${r1} × ${a} + ${r2} × ${b} = ${r1*a+r2*b}, so cost price per kg = ${r1*a+r2*b} ÷ ${a+b} = ${fmt(cp)}. Step 2: Selling price for ${p}% gain = ${fmt(cp)} × ${100+p}/100 = ${fmt(sp)}. Step 3: Selling price = ${money(sp)} per kg. Therefore, the answer is ${money(sp)}.`,
      'profit-loss:mixture-tea-selling-price','difficult'); },
  ()=>{ // profit amount in rupees
    const cp=pick([400,500,800,1000,1500]), p=pick([10,15,20,25,30]); const profit=cp*p/100;
    return buildQ(Q,'Profit & Loss',
      `A shopkeeper buys a bag for ${money(cp)} and sells it at a profit of ${p}%. Find the profit in rupees.`,
      money(profit), numOptions(profit,[10,-10,20]).slice(1).map(v=>money(v)),
      `Step 1: Profit = ${p}% of cost price = ${p}% of ${money(cp)}. Step 2: Profit = ${cp} × ${p}/100. Step 3: Profit = ${money(profit)}. Therefore, the answer is ${money(profit)}.`,
      'profit-loss:profit-amount','easy'); },
  ()=>{ // discount amount
    const mp=pick([800,1000,1200,1500,2000]), d=pick([10,15,20,25]); const disc=mp*d/100;
    return buildQ(Q,'Profit & Loss',
      `A jacket is marked at ${money(mp)} and sold at a discount of ${d}%. Find the discount amount in rupees.`,
      money(disc), numOptions(disc,[mp*0.02,-mp*0.02,mp*0.05]).slice(1).map(v=>money(v)),
      `Step 1: Discount = ${d}% of marked price = ${d}% of ${money(mp)}. Step 2: Discount = ${mp} × ${d}/100. Step 3: Discount amount = ${money(disc)}. Therefore, the answer is ${money(disc)}.`,
      'profit-loss:discount-amount','easy'); },
  ()=>{ // find marked price from SP and discount
    const mp=pick([800,1000,1200,1500,2000,2500]), d=pick([10,20,25]); const sp=mp*(100-d)/100;
    return buildQ(Q,'Profit & Loss',
      `After a discount of ${d}%, a mobile phone is sold for ${money(sp)}. Find its marked price.`,
      money(mp), numOptions(mp,[mp*0.05,-mp*0.05,mp*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Selling price = Marked price × ${100-d}/100 = ${money(sp)}. Step 2: Marked price = ${money(sp)} × 100/${100-d}. Step 3: Marked price = ${money(mp)}. Therefore, the answer is ${money(mp)}.`,
      'profit-loss:find-marked-price','easy'); },
  ()=>{ // loss percentage bought-sold
    const cp=pick([500,800,1000,1200,2000]), l=pick([5,10,15,20]); const sp=cp*(100-l)/100; const ans=`${fmt(l)}% loss`;
    return buildQ(Q,'Profit & Loss',
      `A man buys a bicycle for ${money(cp)} and sells it for ${money(sp)}. Find his loss percentage.`,
      ans, [`${fmt(l)}% profit`,`${fmt(l+5)}% loss`,`${fmt(Math.abs(l-3))}% loss`],
      `Step 1: Loss = Cost price − Selling price = ${money(cp)} − ${money(sp)} = ${money(cp-sp)}. Step 2: Loss percentage = (${cp-sp} ÷ ${cp}) × 100. Step 3: Loss percentage = ${fmt(l)}% loss. Therefore, the answer is ${ans}.`,
      'profit-loss:bought-sold-loss-percent','easy'); },
  ()=>{ // two successive discounts: discount amount total
    const mp=pick([1000,2000,2500,4000]), d1=pick([10,20,25]), d2=pick([5,10,20]); const sp=mp*(1-d1/100)*(1-d2/100); if(!Number.isInteger(sp)) return null; const disc=mp-sp;
    return buildQ(Q,'Profit & Loss',
      `A television marked at ${money(mp)} is sold after two successive discounts of ${d1}% and ${d2}%. Find the total discount amount.`,
      money(disc), numOptions(disc,[mp*0.02,-mp*0.02,mp*0.05]).slice(1).map(v=>money(v)),
      `Step 1: After the first discount: ${money(mp)} × ${100-d1}/100 = ${money(mp*(1-d1/100))}. Step 2: After the second discount: ${money(mp*(1-d1/100))} × ${100-d2}/100 = ${money(sp)}. Step 3: Total discount = ${money(mp)} − ${money(sp)} = ${money(disc)}. Therefore, the answer is ${money(disc)}.`,
      'profit-loss:two-discounts-amount','moderate'); },
  ()=>{ // CP of A = SP of B variant: find profit percent of B? use ratio: SP is x% of CP find profit%
    const cp=pick([400,500,800,1000]), ratio=pick([110,120,125,150]); const sp=cp*ratio/100; const p=ratio-100; const ans=`${fmt(p)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `The selling price of an article is ${ratio}% of its cost price. If the cost price is ${money(cp)}, find the profit percentage.`,
      ans, [`${fmt(p)}% loss`,`${fmt(p+5)}% profit`,`${fmt(Math.abs(p-5))}% profit`],
      `Step 1: Selling price = ${ratio}% of ${money(cp)} = ${money(sp)}. Step 2: Profit = ${money(sp)} − ${money(cp)} = ${money(sp-cp)}. Step 3: Profit percentage = (${sp-cp} ÷ ${cp}) × 100 = ${fmt(p)}% profit. Therefore, the answer is ${ans}.`,
      'profit-loss:sp-percent-of-cp','easy'); },
  ()=>{ // find discount percentage
    const mp=pick([800,1000,1200,1500,2000]), d=pick([10,15,20,25,30]); const sp=mp*(100-d)/100; const ans=`${fmt(d)}%`;
    return buildQ(Q,'Profit & Loss',
      `A shirt marked at ${money(mp)} is sold for ${money(sp)}. Find the discount percentage.`,
      ans, pctOptions(d,[5,-5,10]).slice(1),
      `Step 1: Discount = Marked price − Selling price = ${money(mp)} − ${money(sp)} = ${money(mp-sp)}. Step 2: Discount percentage = (${mp-sp} ÷ ${mp}) × 100. Step 3: Discount percentage = ${fmt(d)}%. Therefore, the answer is ${ans}.`,
      'profit-loss:find-discount-percent','easy'); },
  ()=>{ // loss amount
    const cp=pick([500,800,1000,1500]), l=pick([5,10,15,20]); const loss=cp*l/100;
    return buildQ(Q,'Profit & Loss',
      `A trader buys a phone for ${money(cp)} and sells it at a loss of ${l}%. Find the loss in rupees.`,
      money(loss), numOptions(loss,[10,-10,20]).slice(1).map(v=>money(v)),
      `Step 1: Loss = ${l}% of cost price = ${l}% of ${money(cp)}. Step 2: Loss = ${cp} × ${l}/100. Step 3: Loss = ${money(loss)}. Therefore, the answer is ${money(loss)}.`,
      'profit-loss:loss-amount','easy'); },
  ()=>{ // CP:SP ratio find profit percent
    const ratios=pick([[4,5],[5,6],[8,10],[10,12],[5,7]]); const p=(ratios[1]-ratios[0])/ratios[0]*100; const ans=`${fmt(Math.round(p*100)/100)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `The ratio of the cost price to the selling price of an article is ${ratios[0]} : ${ratios[1]}. Find the profit percentage.`,
      ans, [`${fmt(Math.round(p*100)/100)}% loss`,`${fmt(Math.round((p+5)*100)/100)}% profit`,`${fmt(Math.round(Math.abs(p-5)*100)/100)}% profit`],
      `Step 1: Let the cost price be ${ratios[0]}x and the selling price be ${ratios[1]}x. Step 2: Profit = ${ratios[1]}x − ${ratios[0]}x = ${ratios[1]-ratios[0]}x. Step 3: Profit percentage = (${ratios[1]-ratios[0]}x ÷ ${ratios[0]}x) × 100 = ${fmt(Math.round(p*100)/100)}% profit. Therefore, the answer is ${ans}.`,
      `profit-loss:cp-sp-ratio-${ratios[0]}-${ratios[1]}`,'moderate'); },
  ()=>{ // total profit on two articles (amount)
    const cp1=pick([400,500,600]), p1=pick([10,20]), cp2=pick([300,400,500]), p2=pick([15,25]); const total=cp1*p1/100+cp2*p2/100;
    return buildQ(Q,'Profit & Loss',
      `A shopkeeper buys two articles for ${money(cp1)} and ${money(cp2)}. He sells the first at a profit of ${p1}% and the second at a profit of ${p2}%. Find his total profit.`,
      money(total), numOptions(total,[10,-10,25]).slice(1).map(v=>money(v)),
      `Step 1: Profit on the first article = ${p1}% of ${money(cp1)} = ${money(cp1*p1/100)}. Step 2: Profit on the second article = ${p2}% of ${money(cp2)} = ${money(cp2*p2/100)}. Step 3: Total profit = ${money(cp1*p1/100)} + ${money(cp2*p2/100)} = ${money(total)}. Therefore, the answer is ${money(total)}.`,
      'profit-loss:two-articles-total-profit','moderate'); },
  ()=>{ // MP from CP and markup
    const cp=pick([400,500,800,1000,1200]), m=pick([20,25,40,50]); const mp=cp*(100+m)/100;
    return buildQ(Q,'Profit & Loss',
      `A shopkeeper marks an article ${m}% above its cost price of ${money(cp)}. Find the marked price.`,
      money(mp), numOptions(mp,[cp*0.05,-cp*0.05,cp*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Markup amount = ${m}% of ${money(cp)} = ${money(cp*m/100)}. Step 2: Marked price = Cost price + Markup = ${money(cp)} + ${money(cp*m/100)}. Step 3: Marked price = ${money(mp)}. Therefore, the answer is ${money(mp)}.`,
      'profit-loss:mp-from-cp-markup','easy'); },
  ()=>{ // CP from MP and markup
    const cp=pick([400,500,800,1000,1200]), m=pick([20,25,40,50]); const mp=cp*(100+m)/100;
    return buildQ(Q,'Profit & Loss',
      `An article is marked at ${money(mp)}, which is ${m}% above its cost price. Find the cost price.`,
      money(cp), numOptions(cp,[cp*0.1,-cp*0.1,cp*0.2]).slice(1).map(v=>money(v)),
      `Step 1: Marked price = Cost price × ${100+m}/100 = ${money(mp)}. Step 2: Cost price = ${money(mp)} × 100/${100+m}. Step 3: Cost price = ${money(cp)}. Therefore, the answer is ${money(cp)}.`,
      'profit-loss:cp-from-mp-markup','easy'); },
  ()=>{ // profit percent from CP and profit rupees
    const cp=pick([400,500,800,1000,2000]), p=pick([10,15,20,25]); const profit=cp*p/100; const ans=`${fmt(p)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `A trader buys an article for ${money(cp)} and earns a profit of ${money(profit)} on selling it. Find his profit percentage.`,
      ans, [`${fmt(p)}% loss`,`${fmt(p+5)}% profit`,`${fmt(Math.abs(p-5))}% profit`],
      `Step 1: Profit percentage = (Profit ÷ Cost price) × 100. Step 2: Profit percentage = (${profit} ÷ ${cp}) × 100. Step 3: Profit percentage = ${fmt(p)}% profit. Therefore, the answer is ${ans}.`,
      'profit-loss:profit-percent-from-amount','easy'); },
  ()=>{ // CP from SP and profit rupees
    const cp=pick([400,500,800,1000]), p=pick([10,20,25]); const profit=cp*p/100; const sp=cp+profit;
    return buildQ(Q,'Profit & Loss',
      `An article is sold for ${money(sp)} at a profit of ${money(profit)}. Find the cost price of the article.`,
      money(cp), numOptions(cp,[cp*0.1,-cp*0.1,cp*0.2]).slice(1).map(v=>money(v)),
      `Step 1: Cost price = Selling price − Profit. Step 2: Cost price = ${money(sp)} − ${money(profit)}. Step 3: Cost price = ${money(cp)}. Therefore, the answer is ${money(cp)}.`,
      'profit-loss:cp-from-sp-profit-amount','easy'); },
  ()=>{ // SP of n articles = CP of m articles
    const [n,m]=pick([[10,12],[10,11],[12,15],[20,24],[8,10]]); const p=(m-n)/n*100; const ans=`${fmt(Math.round(p*100)/100)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `The selling price of ${n} articles is equal to the cost price of ${m} articles. Find the profit percentage.`,
      ans, [`${fmt(Math.round(p*100)/100)}% loss`,`${fmt(Math.round((p+5)*100)/100)}% profit`,`${fmt(Math.round(Math.abs(p-5)*100)/100)}% profit`],
      `Step 1: Let the cost price of one article be 1 unit. Cost price of ${n} articles = ${n} units. Step 2: Selling price of ${n} articles = cost price of ${m} articles = ${m} units, so profit = ${m-n} units. Step 3: Profit percentage = (${m-n} ÷ ${n}) × 100 = ${fmt(Math.round(p*100)/100)}% profit. Therefore, the answer is ${ans}.`,
      `profit-loss:sp-n-equals-cp-m-${n}-${m}`,'difficult'); },
  ()=>{ // sold at loss, if sold for more would gain: find CP
    const cp=pick([400,500,800,1000,1200]), l=pick([5,10]), g=pick([10,20]); const spLoss=cp*(100-l)/100, spGain=cp*(100+g)/100; const more=spGain-spLoss;
    return buildQ(Q,'Profit & Loss',
      `An article is sold at a loss of ${l}%. If it were sold for ${money(more)} more, there would be a gain of ${g}%. Find the cost price of the article.`,
      money(cp), numOptions(cp,[cp*0.1,-cp*0.1,cp*0.2]).slice(1).map(v=>money(v)),
      `Step 1: The difference between the gain price and loss price is (${g} + ${l})% of the cost price = ${money(more)}. Step 2: Cost price = ${money(more)} × 100/${g+l}. Step 3: Cost price = ${money(cp)}. Therefore, the answer is ${money(cp)}.`,
      'profit-loss:sold-for-more-gain-cp','difficult'); },
  ()=>{ // discount percent from markup and profit
    const m=pick([25,40,50,60]), p=pick([5,10,20]); const d=(1-(100+p)/(100+m))*100; if(d<=0||!Number.isInteger(Math.round(d*100)/100)) return null; const ans=`${fmt(Math.round(d*100)/100)}%`;
    return buildQ(Q,'Profit & Loss',
      `A shopkeeper marks his goods ${m}% above the cost price and still earns a profit of ${p}% after giving a discount. Find the discount percentage.`,
      ans, pctOptions(Math.round(d*100)/100,[5,-5,10]).slice(1),
      `Step 1: Take the cost price as 100. Marked price = ${100+m}. Step 2: Selling price for ${p}% profit = ${100+p}. Discount = ${100+m} − ${100+p} = ${m-p}. Step 3: Discount percentage = (${m-p} ÷ ${100+m}) × 100 = ${fmt(Math.round(d*100)/100)}%. Therefore, the answer is ${ans}.`,
      'profit-loss:discount-from-markup-profit','difficult'); },
  ()=>{ // mixture in ratio: CP per kg
    const [a,b]=pick([[2,3],[3,2],[3,5],[5,3],[1,2]]), r1=pick([30,40,50]), r2=pick([60,70,80]); const cp=(r1*a+r2*b)/(a+b); if(!Number.isInteger(cp)) return null;
    return buildQ(Q,'Profit & Loss',
      `Rice costing ${money(r1)} per kg and rice costing ${money(r2)} per kg are mixed in the ratio ${a} : ${b}. Find the cost price of the mixture per kg.`,
      money(cp), numOptions(cp,[2,-2,5]).slice(1).map(v=>money(v)),
      `Step 1: Take ${a} kg of the first rice and ${b} kg of the second. Total cost = ${a} × ${r1} + ${b} × ${r2} = ${r1*a+r2*b}. Step 2: Total quantity = ${a+b} kg. Step 3: Cost price per kg = ${r1*a+r2*b} ÷ ${a+b} = ${money(cp)}. Therefore, the answer is ${money(cp)}.`,
      `profit-loss:mixture-ratio-cp-${a}-${b}`,'moderate'); },
  ()=>{ // false weight sell at loss percent
    const w=pick([800,900,950]), l=pick([5,10]); const eff=(1000*(100-l)/100/w-1)*100; const kind=eff>=0?'profit':'loss'; const ans=`${fmt(Math.round(Math.abs(eff)*100)/100)}% ${kind}`;
    return buildQ(Q,'Profit & Loss',
      `A shopkeeper uses a false weight of ${w} g instead of 1 kg and sells his goods at a loss of ${l}% on the cost price. Find his actual profit or loss percentage.`,
      ans, [`${fmt(Math.round(Math.abs(eff)*100)/100)}% ${kind==='profit'?'loss':'profit'}`,`${fmt(Math.round((Math.abs(eff)+5)*100)/100)}% ${kind}`,`${fmt(l)}% loss`],
      `Step 1: For every 1000 g charged, he delivers only ${w} g, but he charges ${l}% less than the cost price of 1000 g. Step 2: Actual result = ((1000 × ${100-l}/100) ÷ ${w} − 1) × 100. Step 3: Actual result = ${fmt(Math.round(Math.abs(eff)*100)/100)}% ${kind}. Therefore, the answer is ${ans}.`,
      'profit-loss:false-weight-with-loss','difficult'); },
  ()=>{ // buy-get-free discount amount
    const mp=pick([500,800,1000]), x=pick([2,3,4]); const disc=mp/(x+1);
    return buildQ(Q,'Profit & Loss',
      `A shirt is marked at ${money(mp)}. Under a scheme, a customer buys ${x} shirts and gets 1 free. Find the effective discount amount per shirt.`,
      money(disc), numOptions(disc,[mp*0.02,-mp*0.02,mp*0.05]).slice(1).map(v=>money(v)),
      `Step 1: The customer pays for ${x} shirts: ${x} × ${money(mp)} = ${money(x*mp)}, and receives ${x+1} shirts. Step 2: Effective price per shirt = ${money(x*mp)} ÷ ${x+1} = ${money(mp*x/(x+1))}. Step 3: Discount per shirt = ${money(mp)} − ${money(mp*x/(x+1))} = ${money(disc)}. Therefore, the answer is ${money(disc)}.`,
      `profit-loss:buy-get-free-amount-${x}`,'moderate'); },
  ()=>{ // two articles different percents: net profit amount
    const cp1=pick([500,800,1000]), p1=pick([20,25]), cp2=pick([400,600,800]), l2=pick([5,10]); const net=cp1*p1/100-cp2*l2/100; if(net<=0) return null;
    return buildQ(Q,'Profit & Loss',
      `A trader buys two articles for ${money(cp1)} and ${money(cp2)}. He sells the first at a profit of ${p1}% and the second at a loss of ${l2}%. Find his net profit.`,
      money(net), numOptions(net,[10,-10,25]).slice(1).map(v=>money(v)),
      `Step 1: Profit on the first article = ${p1}% of ${money(cp1)} = ${money(cp1*p1/100)}. Step 2: Loss on the second article = ${l2}% of ${money(cp2)} = ${money(cp2*l2/100)}. Step 3: Net profit = ${money(cp1*p1/100)} − ${money(cp2*l2/100)} = ${money(net)}. Therefore, the answer is ${money(net)}.`,
      'profit-loss:two-articles-net-profit','moderate'); },
  ()=>{ // discount amount from MP and SP
    const mp=pick([800,1000,1500,2000,2500]), d=pick([10,15,20,25]); const sp=mp*(100-d)/100; const disc=mp-sp;
    return buildQ(Q,'Profit & Loss',
      `A watch marked at ${money(mp)} is sold for ${money(sp)}. Find the discount amount.`,
      money(disc), numOptions(disc,[mp*0.02,-mp*0.02,mp*0.05]).slice(1).map(v=>money(v)),
      `Step 1: Discount = Marked price − Selling price. Step 2: Discount = ${money(mp)} − ${money(sp)}. Step 3: Discount amount = ${money(disc)}. Therefore, the answer is ${money(disc)}.`,
      'profit-loss:discount-amount-from-mp-sp','easy'); },
  ()=>{ // markup percent from CP and MP
    const cp=pick([400,500,800,1000,1200]), m=pick([20,25,40,50]); const mp=cp*(100+m)/100; const ans=`${fmt(m)}%`;
    return buildQ(Q,'Profit & Loss',
      `The cost price of an article is ${money(cp)} and its marked price is ${money(mp)}. Find the markup percentage.`,
      ans, pctOptions(m,[5,-5,10]).slice(1),
      `Step 1: Markup amount = ${money(mp)} − ${money(cp)} = ${money(mp-cp)}. Step 2: Markup percentage = (${mp-cp} ÷ ${cp}) × 100. Step 3: Markup percentage = ${fmt(m)}%. Therefore, the answer is ${ans}.`,
      'profit-loss:markup-percent-from-cp-mp','easy'); },
  ()=>{ // two articles same CP: net percent
    const cp=pick([500,800,1000]), p=pick([20,25]), l=pick([5,10,15]); const net=(p-l)/2; const ans=`${fmt(Math.round(net*100)/100)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `Two articles are bought at ${money(cp)} each. One is sold at a profit of ${p}% and the other at a loss of ${l}%. Find the net profit percentage on the total cost.`,
      ans, [`${fmt(Math.round(net*100)/100)}% loss`,`${fmt(Math.round((net+3)*100)/100)}% profit`,`${fmt(Math.round(Math.abs(net-3)*100)/100)}% profit`],
      `Step 1: Profit on the first article = ${p}% of ${money(cp)} = ${money(cp*p/100)}. Loss on the second = ${l}% of ${money(cp)} = ${money(cp*l/100)}. Step 2: Net profit = ${money(cp*p/100)} − ${money(cp*l/100)} = ${money(cp*p/100-cp*l/100)} on a total cost of ${money(2*cp)}. Step 3: Net profit percentage = (${fmt(cp*p/100-cp*l/100)} ÷ ${2*cp}) × 100 = ${fmt(Math.round(net*100)/100)}% profit. Therefore, the answer is ${ans}.`,
      'profit-loss:two-articles-same-cp-net-percent','moderate'); },
  ()=>{ // mixture ratio with gain: SP per kg
    const [a,b]=pick([[2,3],[3,2],[3,5],[5,3]]), r1=pick([30,40,50]), r2=pick([60,70,80]), p=pick([10,20,25]); const cp=(r1*a+r2*b)/(a+b); const sp=cp*(100+p)/100; if(!Number.isInteger(cp)) return null;
    return buildQ(Q,'Profit & Loss',
      `Wheat costing ${money(r1)} per kg and wheat costing ${money(r2)} per kg are mixed in the ratio ${a} : ${b}. At what price per kg should the mixture be sold to gain ${p}%?`,
      money(sp), numOptions(sp,[2,-2,5]).slice(1).map(v=>money(v)),
      `Step 1: Cost price per kg = (${a} × ${r1} + ${b} × ${r2}) ÷ ${a+b} = ${money(cp)}. Step 2: Selling price for ${p}% gain = ${money(cp)} × ${100+p}/100. Step 3: Selling price = ${money(sp)} per kg. Therefore, the answer is ${money(sp)}.`,
      `profit-loss:mixture-ratio-sp-${a}-${b}`,'difficult'); },
  ()=>{ // SP of n = CP of m with loss (n>m)
    const [n,m]=pick([[15,12],[12,10],[20,16],[10,8]]); const l=(n-m)/n*100; const ans=`${fmt(Math.round(l*100)/100)}% loss`;
    return buildQ(Q,'Profit & Loss',
      `The selling price of ${n} articles is equal to the cost price of ${m} articles. Find the loss percentage.`,
      ans, [`${fmt(Math.round(l*100)/100)}% profit`,`${fmt(Math.round((l+5)*100)/100)}% loss`,`${fmt(Math.round(Math.abs(l-5)*100)/100)}% loss`],
      `Step 1: Let the cost price of one article be 1 unit. Cost price of ${n} articles = ${n} units. Step 2: Selling price of ${n} articles = cost price of ${m} articles = ${m} units, so loss = ${n-m} units. Step 3: Loss percentage = (${n-m} ÷ ${n}) × 100 = ${fmt(Math.round(l*100)/100)}% loss. Therefore, the answer is ${ans}.`,
      `profit-loss:sp-n-equals-cp-m-loss-${n}-${m}`,'difficult'); },
  ()=>{ // effective price per unit in buy-get scheme
    const mp=pick([400,500,800,1000]), x=pick([2,3,4]); const eff=mp*x/(x+1);
    return buildQ(Q,'Profit & Loss',
      `A cap is marked at ${money(mp)}. Under a scheme, a customer buys ${x} caps and gets 1 free. Find the effective price paid per cap.`,
      money(eff), numOptions(eff,[mp*0.05,-mp*0.05,mp*0.1]).slice(1).map(v=>money(v)),
      `Step 1: The customer pays for ${x} caps: ${x} × ${money(mp)} = ${money(x*mp)}, and receives ${x+1} caps. Step 2: Effective price per cap = ${money(x*mp)} ÷ ${x+1}. Step 3: Effective price = ${money(eff)} per cap. Therefore, the answer is ${money(eff)}.`,
      `profit-loss:buy-get-effective-price-${x}`,'moderate'); },
  ()=>{ // SP from CP and loss amount
    const cp=pick([500,800,1000,1500]), l=pick([5,10,15,20]); const loss=cp*l/100; const sp=cp-loss;
    return buildQ(Q,'Profit & Loss',
      `A trader buys a table for ${money(cp)} and sells it at a loss of ${money(loss)}. Find the selling price.`,
      money(sp), numOptions(sp,[cp*0.05,-cp*0.05,cp*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Selling price = Cost price − Loss. Step 2: Selling price = ${money(cp)} − ${money(loss)}. Step 3: Selling price = ${money(sp)}. Therefore, the answer is ${money(sp)}.`,
      'profit-loss:sp-from-cp-loss-amount','easy'); },
  ()=>{ // CP from SP and loss amount
    const cp=pick([500,800,1000,1200]), l=pick([5,10,15,20]); const loss=cp*l/100; const sp=cp-loss;
    return buildQ(Q,'Profit & Loss',
      `An article is sold for ${money(sp)} at a loss of ${money(loss)}. Find the cost price of the article.`,
      money(cp), numOptions(cp,[cp*0.1,-cp*0.1,cp*0.2]).slice(1).map(v=>money(v)),
      `Step 1: Cost price = Selling price + Loss. Step 2: Cost price = ${money(sp)} + ${money(loss)}. Step 3: Cost price = ${money(cp)}. Therefore, the answer is ${money(cp)}.`,
      'profit-loss:cp-from-sp-loss-amount','easy'); },
  ()=>{ // MP to earn profit after discount
    const cp=pick([400,500,800,1000,1200]), p=pick([10,20,25]), d=pick([10,20,25]); const mp=cp*(100+p)/(100-d); if(!Number.isInteger(mp)) return null;
    return buildQ(Q,'Profit & Loss',
      `A shopkeeper buys an article for ${money(cp)}. At what price should he mark it so that after giving a discount of ${d}%, he earns a profit of ${p}%?`,
      money(mp), numOptions(mp,[cp*0.1,-cp*0.1,cp*0.2]).slice(1).map(v=>money(v)),
      `Step 1: Required selling price = ${money(cp)} × ${100+p}/100 = ${money(cp*(100+p)/100)}. Step 2: Selling price = Marked price × ${100-d}/100, so Marked price = ${money(cp*(100+p)/100)} × 100/${100-d}. Step 3: Marked price = ${money(mp)}. Therefore, the answer is ${money(mp)}.`,
      'profit-loss:mp-for-profit-after-discount','difficult'); },
  ()=>{ // CP from SP, discount and loss
    const cp=pick([400,500,800,1000]), d=pick([10,20,25]), l=pick([5,10]); const mp=cp*100/(100-l)*0+cp; const marked=pick([800,1000,1200,1500,2000]); const sp=marked*(100-d)/100; const realCp=sp*100/(100-l); if(!Number.isInteger(realCp)) return null;
    return buildQ(Q,'Profit & Loss',
      `An article marked at ${money(marked)} is sold at a discount of ${d}% and the shopkeeper still incurs a loss of ${l}%. Find the cost price of the article.`,
      money(realCp), numOptions(realCp,[realCp*0.1,-realCp*0.1,realCp*0.2]).slice(1).map(v=>money(v)),
      `Step 1: Selling price = ${money(marked)} × ${100-d}/100 = ${money(sp)}. Step 2: Selling price is ${100-l}% of cost price, so Cost price = ${money(sp)} × 100/${100-l}. Step 3: Cost price = ${money(realCp)}. Therefore, the answer is ${money(realCp)}.`,
      'profit-loss:cp-from-mp-discount-loss','difficult'); },
  ()=>{ // mixture gain percent from CP and SP per kg
    const cp=pick([40,50,60,80]), p=pick([10,20,25]); const sp=cp*(100+p)/100; const ans=`${fmt(p)}%`;
    return buildQ(Q,'Profit & Loss',
      `A mixture costs ${money(cp)} per kg and is sold at ${money(sp)} per kg. Find the gain percentage.`,
      ans, pctOptions(p,[5,-5,10]).slice(1),
      `Step 1: Gain per kg = ${money(sp)} − ${money(cp)} = ${money(sp-cp)}. Step 2: Gain percentage = (${sp-cp} ÷ ${cp}) × 100. Step 3: Gain percentage = ${fmt(p)}%. Therefore, the answer is ${ans}.`,
      'profit-loss:mixture-gain-percent','easy'); },
  ()=>{ // buy x get 3 free discount percent
    const x=pick([2,3,5,7]); const d=3/(x+3)*100; const ans=`${fmt(Math.round(d*100)/100)}%`;
    return buildQ(Q,'Profit & Loss',
      `A store offers a scheme: buy ${x} notebooks and get 3 free. What is the effective discount percentage?`,
      ans, pctOptions(Math.round(d*100)/100,[5,-5,10]).slice(1),
      `Step 1: The customer pays for ${x} notebooks but receives ${x+3} notebooks. Step 2: Free notebooks = 3 out of ${x+3}. Step 3: Discount percentage = (3 ÷ ${x+3}) × 100 = ${fmt(Math.round(d*100)/100)}%. Therefore, the answer is ${ans}.`,
      `profit-loss:buy-get-three-free-${x}`,'moderate'); },
  ()=>{ // profit percent from CP:MP ratio and discount
    const ratios=pick([[4,5],[5,6],[8,10]]), d=pick([5,10]); const spOverCp=ratios[1]/ratios[0]*(100-d)/100; const p=(spOverCp-1)*100; if(p<=0) return null; const ans=`${fmt(Math.round(p*100)/100)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `The ratio of the cost price to the marked price of an article is ${ratios[0]} : ${ratios[1]}. If a discount of ${d}% is given, find the profit percentage.`,
      ans, [`${fmt(Math.round(p*100)/100)}% loss`,`${fmt(Math.round((p+5)*100)/100)}% profit`,`${fmt(Math.round(Math.abs(p-5)*100)/100)}% profit`],
      `Step 1: Let the cost price be ${ratios[0]}x and the marked price be ${ratios[1]}x. Step 2: Selling price after ${d}% discount = ${ratios[1]}x × ${100-d}/100 = ${fmt(ratios[1]*(100-d)/100)}x. Step 3: Profit percentage = (${fmt(ratios[1]*(100-d)/100)}x − ${ratios[0]}x) ÷ ${ratios[0]}x × 100 = ${fmt(Math.round(p*100)/100)}% profit. Therefore, the answer is ${ans}.`,
      `profit-loss:cp-mp-ratio-discount-${ratios[0]}-${ratios[1]}`,'difficult'); },
  ()=>{ // SP given CP and profit amount percent combined: find SP after discount on MP derived from CP
    const cp=pick([500,800,1000,1200]), m=pick([20,25,40]), d=pick([10,20]); const mp=cp*(100+m)/100; const sp=mp*(100-d)/100; if(!Number.isInteger(sp)) return null;
    return buildQ(Q,'Profit & Loss',
      `An article costing ${money(cp)} is marked ${m}% above the cost price and then sold at a discount of ${d}%. Find the selling price.`,
      money(sp), numOptions(sp,[cp*0.05,-cp*0.05,cp*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Marked price = ${money(cp)} × ${100+m}/100 = ${money(mp)}. Step 2: Selling price = ${money(mp)} × ${100-d}/100. Step 3: Selling price = ${money(sp)}. Therefore, the answer is ${money(sp)}.`,
      'profit-loss:cp-markup-discount-sp','moderate'); },
  ()=>{ // profit percent when SP equals MP after discount chain: find discount given CP MP profit
    const cp=pick([400,500,800,1000]), mp=cp*pick([1.25,1.5,2]); const p=pick([5,10,20]); const sp=cp*(100+p)/100; const d=(mp-sp)/mp*100; if(!Number.isInteger(mp)) return null; const ans=`${fmt(Math.round(d*100)/100)}%`;
    return buildQ(Q,'Profit & Loss',
      `An article costing ${money(cp)} is marked at ${money(mp)}. The shopkeeper earns a profit of ${p}% after giving a discount. Find the discount percentage.`,
      ans, pctOptions(Math.round(d*100)/100,[5,-5,10]).slice(1),
      `Step 1: Selling price for ${p}% profit = ${money(cp)} × ${100+p}/100 = ${money(sp)}. Step 2: Discount = ${money(mp)} − ${money(sp)} = ${money(mp-sp)}. Step 3: Discount percentage = (${fmt(mp-sp)} ÷ ${mp}) × 100 = ${fmt(Math.round(d*100)/100)}%. Therefore, the answer is ${ans}.`,
      'profit-loss:discount-from-cp-mp-profit','difficult'); },
  ()=>{ // two articles same SP different percents: total CP
    const sp=pick([990,1980,2970]), p=pick([10,20]), l=pick([10,20]); const cp1=sp*100/(100+p), cp2=sp*100/(100-l); const total=cp1+cp2; if(!Number.isInteger(total)) return null;
    return buildQ(Q,'Profit & Loss',
      `Two articles are sold at ${money(sp)} each. One is sold at a profit of ${p}% and the other at a loss of ${l}%. Find the total cost price of the two articles.`,
      money(total), numOptions(total,[total*0.05,-total*0.05,total*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Cost price of the first article = ${money(sp)} × 100/${100+p} = ${money(cp1)}. Step 2: Cost price of the second article = ${money(sp)} × 100/${100-l} = ${money(cp2)}. Step 3: Total cost price = ${money(cp1)} + ${money(cp2)} = ${money(total)}. Therefore, the answer is ${money(total)}.`,
      'profit-loss:two-articles-total-cp','difficult'); },
  ()=>{ // mixture: gain amount per kg
    const cp=pick([40,50,60,80]), p=pick([10,20,25]); const gain=cp*p/100;
    return buildQ(Q,'Profit & Loss',
      `A mixture costs ${money(cp)} per kg and is sold at a gain of ${p}%. Find the gain per kg.`,
      money(gain), numOptions(gain,[2,-2,5]).slice(1).map(v=>money(v)),
      `Step 1: Gain per kg = ${p}% of cost price = ${p}% of ${money(cp)}. Step 2: Gain = ${cp} × ${p}/100. Step 3: Gain per kg = ${money(gain)}. Therefore, the answer is ${money(gain)}.`,
      'profit-loss:mixture-gain-amount','easy'); },
  ()=>{ // article sold at profit then price changed: new profit percent
    const cp=pick([400,500,800,1000]), p1=pick([10,20]), extra=pick([50,100,200]); const sp1=cp*(100+p1)/100; const sp2=sp1+extra; const p2=(sp2-cp)/cp*100; const ans=`${fmt(Math.round(p2*100)/100)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `An article costing ${money(cp)} is sold at a profit of ${p1}%. If the selling price is increased by ${money(extra)}, find the new profit percentage.`,
      ans, [`${fmt(Math.round(p2*100)/100)}% loss`,`${fmt(Math.round((p2+5)*100)/100)}% profit`,`${fmt(Math.round(Math.abs(p2-5)*100)/100)}% profit`],
      `Step 1: Original selling price = ${money(cp)} × ${100+p1}/100 = ${money(sp1)}. Step 2: New selling price = ${money(sp1)} + ${money(extra)} = ${money(sp2)}. Profit = ${money(sp2-cp)}. Step 3: New profit percentage = (${fmt(sp2-cp)} ÷ ${cp}) × 100 = ${fmt(Math.round(p2*100)/100)}% profit. Therefore, the answer is ${ans}.`,
      'profit-loss:sp-increased-new-profit','moderate'); },
  ()=>{ // discount percent given MP and discount amount
    const mp=pick([800,1000,1500,2000]), d=pick([10,15,20,25]); const disc=mp*d/100; const ans=`${fmt(d)}%`;
    return buildQ(Q,'Profit & Loss',
      `A bag marked at ${money(mp)} is sold after a discount of ${money(disc)}. Find the discount percentage.`,
      ans, pctOptions(d,[5,-5,10]).slice(1),
      `Step 1: Discount percentage = (Discount ÷ Marked price) × 100. Step 2: Discount percentage = (${disc} ÷ ${mp}) × 100. Step 3: Discount percentage = ${fmt(d)}%. Therefore, the answer is ${ans}.`,
      'profit-loss:discount-percent-from-amount','easy'); },
  ()=>{ // CP of A = SP of B variant: profit percent of A given ratio
    const spB=pick([400,500,800]), pB=pick([20,25]); const cpB=spB*100/(100+pB); const cpA=spB; const pA=pick([10,20]); const spA=cpA*(100+pA)/100; const ans=`${fmt(pA)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `The cost price of article A is equal to the selling price of article B. B is sold for ${money(spB)} at a profit of ${pB}%. If A is sold for ${money(spA)}, find the profit percentage on A.`,
      ans, [`${fmt(pA)}% loss`,`${fmt(pA+5)}% profit`,`${fmt(Math.abs(pA-5))}% profit`],
      `Step 1: Cost price of A = Selling price of B = ${money(spB)}. Step 2: Profit on A = ${money(spA)} − ${money(spB)} = ${money(spA-spB)}. Step 3: Profit percentage = (${fmt(spA-spB)} ÷ ${spB}) × 100 = ${fmt(pA)}% profit. Therefore, the answer is ${ans}.`,
      'profit-loss:cp-a-equals-sp-b-profit-a','difficult'); },
  ()=>{ // overall profit percent on two articles different CPs
    const cp1=pick([400,500,600]), p1=pick([10,20]), cp2=pick([300,400,500]), p2=pick([15,25]); const totalCp=cp1+cp2; const totalProfit=cp1*p1/100+cp2*p2/100; const pct=totalProfit/totalCp*100; const ans=`${fmt(Math.round(pct*100)/100)}% profit`;
    return buildQ(Q,'Profit & Loss',
      `A trader buys two articles for ${money(cp1)} and ${money(cp2)}. He sells them at profits of ${p1}% and ${p2}% respectively. Find his overall profit percentage.`,
      ans, [`${fmt(Math.round(pct*100)/100)}% loss`,`${fmt(Math.round((pct+3)*100)/100)}% profit`,`${fmt(Math.round(Math.abs(pct-3)*100)/100)}% profit`],
      `Step 1: Total cost = ${money(cp1)} + ${money(cp2)} = ${money(totalCp)}. Step 2: Total profit = ${p1}% of ${money(cp1)} + ${p2}% of ${money(cp2)} = ${money(totalProfit)}. Step 3: Overall profit percentage = (${fmt(totalProfit)} ÷ ${totalCp}) × 100 = ${fmt(Math.round(pct*100)/100)}% profit. Therefore, the answer is ${ans}.`,
      'profit-loss:overall-profit-percent','moderate'); },
];
/* ================= Simple & Compound Interest ================= */
const interestFamilies = [
  ()=>{ const p=pick([1000,1500,2000,2500,3000,5000]); const r=pick([4,5,6,8,10]); const t=pick([2,3,4]); const si=p*r*t/100;
    return buildQ(Q,'Simple & Compound Interest',`A farmer borrows ${money(p)} from a cooperative bank at ${r}% simple interest per annum. How much interest will he pay after ${t} years?`, money(si), numOptions(si,[10,-10,25,-25],money).slice(1),
      `Step 1: Simple interest = Principal × Rate × Time ÷ 100. Step 2: SI = ${p} × ${r} × ${t} ÷ 100. Step 3: SI = ${money(si)}. Therefore, the answer is ${money(si)}.`,
      `interest:si-find-interest-${t}`,'easy'); },
  ()=>{ const p=pick([1000,2000,2500,4000,5000]); const r=pick([5,8,10]); const t=pick([2,3]); const amt=p*Math.pow(1+r/100,t); const ci=amt-p;
    return buildQ(Q,'Simple & Compound Interest',`Find the compound interest on ${money(p)} at ${r}% per annum for ${t} years, compounded annually.`, money(ci), numOptions(ci,[10,-10,25,-25],money).slice(1),
      `Step 1: Amount after ${t} years = ${p} × (1 + ${r}/100)^${t} = ${fmt(amt)}. Step 2: Compound interest = Amount − Principal = ${fmt(amt)} − ${p}. Step 3: CI = ${money(ci)}. Therefore, the answer is ${money(ci)}.`,
      `interest:ci-annual-interest-${t}`,'moderate'); },
  ()=>{ const p=pick([1000,2000,4000,5000,8000]); const r=pick([5,10]); const v=p*Math.pow(r/100,2)*(300+r)/100;
    return buildQ(Q,'Simple & Compound Interest',`On a principal of ${money(p)} invested for 3 years at ${r}% per annum, by how much does the compound interest exceed the simple interest?`, money(v), numOptions(v,[5,-5,10,-10],money).slice(1),
      `Step 1: For 3 years, CI − SI = P × (R/100)² × (300 + R)/100. Step 2: Substitute P = ${p} and R = ${r}: ${p} × (${r}/100)² × ${300+r}/100. Step 3: Difference = ${money(v)}. Therefore, the answer is ${money(v)}.`,
      'interest:ci-si-difference-3yr','difficult'); },
  ()=>{ const p=pick([2000,4000,5000,8000,10000]); const r=pick([4,6,8,10]); const t=pick([1,2]); const ci=p*Math.pow(1+r/200,2*t)-p;
    return buildQ(Q,'Simple & Compound Interest',`Find the compound interest on ${money(p)} at ${r}% per annum for ${t} year, compounded half-yearly.`, money(ci), numOptions(ci,[5,-5,10,-10],money).slice(1),
      `Step 1: Half-yearly rate = ${r}/2 = ${r/2}% and there are 2 half-years. Step 2: Amount = ${p} × (1 + ${r}/200)^2 = ${fmt(p+ci)}. Step 3: CI = ${fmt(p+ci)} − ${p} = ${money(ci)}. Therefore, the answer is ${money(ci)}.`,
      `interest:ci-half-yearly-${t}`,'difficult'); },
  ()=>{ const p=pick([1000,1500,2000,3000]); const t=pick([2,3,4]); const r=pick([5,6,8,10]); const si=p*r*t/100;
    return buildQ(Q,'Simple & Compound Interest',`The simple interest on ${money(p)} for ${t} years is ${money(si)}. Find the rate of interest per annum.`, fmt(r)+'%', numOptions(r,[1,-1,2,-2],x=>fmt(x)+'%').slice(1),
      `Step 1: Rate = SI × 100 ÷ (Principal × Time). Step 2: Rate = ${si} × 100 ÷ (${p} × ${t}). Step 3: Rate = ${r}% per annum. Therefore, the answer is ${r}%.`,
      `interest:si-find-rate-${t}`,'moderate'); },
  ()=>{ const r=pick([5,8,10,12]); const t=pick([2,3,5]); const p=pick([1000,2000,3000,5000]); const si=p*r*t/100;
    return buildQ(Q,'Simple & Compound Interest',`The simple interest on a sum of money at ${r}% per annum for ${t} years is ${money(si)}. Find the principal.`, money(p), numOptions(p,[100,-100,250,-250],money).slice(1),
      `Step 1: Principal = SI × 100 ÷ (Rate × Time). Step 2: Principal = ${si} × 100 ÷ (${r} × ${t}). Step 3: Principal = ${money(p)}. Therefore, the answer is ${money(p)}.`,
      `interest:si-find-principal-${t}`,'moderate'); },
  ()=>{ const t=pick([5,8,10,16,20]); const r=100/t; if(!Number.isInteger(r)) throw new Error('retry');
    return buildQ(Q,'Simple & Compound Interest',`A sum of money doubles itself in ${t} years at simple interest. Find the rate of interest per annum.`, fmt(r)+'%', numOptions(r,[1,-1,2,-2],x=>fmt(x)+'%').slice(1),
      `Step 1: When a sum doubles, the simple interest equals the principal. Step 2: Rate = SI × 100 ÷ (Principal × Time) = 100 ÷ ${t}. Step 3: Rate = ${r}% per annum. Therefore, the answer is ${r}%.`,
      `interest:si-doubles-rate-${t}`,'moderate'); },
  ()=>{ const r=pick([4,5,8,10]); const t=200/r; if(!Number.isInteger(t)) throw new Error('retry');
    return buildQ(Q,'Simple & Compound Interest',`At what time will a sum of money triple itself at ${r}% per annum simple interest?`, fmt(t)+' years', numOptions(t,[1,-1,2,-2],x=>fmt(x)+' years').slice(1),
      `Step 1: To triple, the interest must be twice the principal. Step 2: Time = SI × 100 ÷ (Principal × Rate) = 200 ÷ ${r}. Step 3: Time = ${t} years. Therefore, the answer is ${t} years.`,
      `interest:si-triples-time-${r}`,'moderate'); },
  ()=>{ const total=pick([5000,8000,10000]); const r1=pick([8,10]), r2=pick([12,15]); const x=pick([2000,3000,4000]); if(x>=total) throw new Error('retry'); const interest=(x*r1+(total-x)*r2)/100;
    return buildQ(Q,'Simple & Compound Interest',`${money(total)} is lent in two parts, one at ${r1}% and the other at ${r2}% simple interest per annum. The total interest earned in one year is ${money(interest)}. Find the amount lent at ${r1}%.`, money(x), numOptions(x,[250,-250,500,-500],money).slice(1),
      `Step 1: Let the amount at ${r1}% be X. Interest from both parts: X × ${r1}/100 + (${total} − X) × ${r2}/100 = ${interest}. Step 2: Solve for X: X × (${r1} − ${r2})/100 = ${interest} − ${total*r2/100}. Step 3: X = ${money(x)}. Therefore, the answer is ${money(x)}.`,
      'interest:split-principal-two-rates','difficult'); },
  ()=>{ const p=pick([1000,2000,5000]); const r=pick([5,10,20]); const a1=p*(100+r)/100; const a2=a1*(100+r)/100;
    return buildQ(Q,'Simple & Compound Interest',`A sum of money at compound interest amounts to ${money(a1)} at the end of the first year and ${money(a2)} at the end of the second year. Find the rate of interest per annum.`, fmt(r)+'%', numOptions(r,[1,-1,2,-2],x=>fmt(x)+'%').slice(1),
      `Step 1: Interest for the second year = ${a2} − ${a1} = ${fmt(a2-a1)}. Step 2: This interest is earned on ${money(a1)}, so rate = ${fmt(a2-a1)} ÷ ${a1} × 100. Step 3: Rate = ${r}% per annum. Therefore, the answer is ${r}%.`,
      'interest:ci-amounts-find-rate','difficult'); },
  ()=>{ const p=pick([1500,2000,3000,4000]); const r=pick([5,6,10]); const t=pick([2,3]); const amt=p+p*r*t/100;
    return buildQ(Q,'Simple & Compound Interest',`Find the amount when ${money(p)} is invested at ${r}% per annum simple interest for ${t} years.`, money(amt), numOptions(amt,[25,-25,50,-50],money).slice(1),
      `Step 1: Simple interest = ${p} × ${r} × ${t} ÷ 100 = ${fmt(p*r*t/100)}. Step 2: Amount = Principal + Interest = ${p} + ${fmt(p*r*t/100)}. Step 3: Amount = ${money(amt)}. Therefore, the answer is ${money(amt)}.`,
      `interest:si-find-amount-${t}`,'easy'); },
  ()=>{ // SI find time
    const p=pick([2000,3000,4000,5000]), r=pick([5,6,8,10]), time=pick([2,3,4,5]); const si=p*r*time/100;
    return buildQ(Q,'Simple & Compound Interest',
      `The simple interest on ${money(p)} at ${r}% per annum is ${money(si)}. Find the time period.`,
      `${time} years`, [`${time+1} years`,`${time-1} years`,`${time+2} years`],
      `Step 1: Simple interest = Principal × Rate × Time ÷ 100. Step 2: ${si} = ${p} × ${r} × Time ÷ 100, so Time = ${si} × 100 ÷ (${p} × ${r}). Step 3: Time = ${time} years. Therefore, the answer is ${time} years.`,
      `interest:si-find-time-${time}`,'easy'); },
  ()=>{ // CI find amount
    const p=pick([2000,4000,5000,8000,10000]), r=pick([5,10,20]); const amt=p*Math.pow(1+r/100,2); if(!Number.isInteger(amt)) return null;
    return buildQ(Q,'Simple & Compound Interest',
      `${money(p)} is invested at ${r}% per annum compound interest for 2 years. Find the amount at the end of 2 years.`,
      money(amt), numOptions(amt,[p*0.02,-p*0.02,p*0.05]).slice(1).map(v=>money(v)),
      `Step 1: Amount after 1 year = ${money(p)} × ${100+r}/100 = ${money(p*(1+r/100))}. Step 2: Amount after 2 years = ${money(p*(1+r/100))} × ${100+r}/100. Step 3: Amount = ${money(amt)}. Therefore, the answer is ${money(amt)}.`,
      'interest:ci-find-amount','moderate'); },
  ()=>{ // CI exceeds SI by how much (2 years)
    const p=pick([5000,8000,10000,20000]), r=pick([5,10,20]); const diff=p*Math.pow(r/100,2);
    return buildQ(Q,'Simple & Compound Interest',
      `Find how much more compound interest than simple interest is earned on ${money(p)} at ${r}% per annum for 2 years.`,
      money(diff), numOptions(diff,[diff*0.5,-diff*0.5,diff]).slice(1).map(v=>money(v)),
      `Step 1: Simple interest for 2 years = ${p} × ${r} × 2 ÷ 100 = ${money(p*r*2/100)}. Step 2: Compound interest = ${money(p)} × (${100+r}/100)² − ${money(p)} = ${money(p*Math.pow(1+r/100,2)-p)}. Step 3: Difference = ${money(p*Math.pow(1+r/100,2)-p)} − ${money(p*r*2/100)} = ${money(diff)}. Therefore, the answer is ${money(diff)}.`,
      'interest:ci-si-difference-2yr','moderate'); },
  ()=>{ // doubles: find time
    const r=pick([5,8,10,12.5,20,25]); const time=100/r; if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Simple & Compound Interest',
      `A sum of money is lent at ${fmt(r)}% per annum simple interest. In how many years will the sum double itself?`,
      `${time} years`, [`${time+2} years`,`${time-2} years`,`${time+5} years`],
      `Step 1: For the sum to double, simple interest must equal the principal. Step 2: Principal × ${fmt(r)} × Time ÷ 100 = Principal, so Time = 100 ÷ ${fmt(r)}. Step 3: Time = ${time} years. Therefore, the answer is ${time} years.`,
      'interest:si-doubles-time','moderate'); },
  ()=>{ // triples: find rate
    const time=pick([4,5,8,10,20]); const r=200/time; if(!Number.isInteger(r)) return null;
    return buildQ(Q,'Simple & Compound Interest',
      `If a sum becomes three times itself in ${time} years at simple interest, what is the rate of interest per annum?`,
      `${r}%`, [`${r+2}%`,`${r-2}%`,`${r+5}%`],
      `Step 1: For the sum to triple, simple interest = 2 × Principal. Step 2: Principal × Rate × ${time} ÷ 100 = 2 × Principal, so Rate = 200 ÷ ${time}. Step 3: Rate = ${r}% per annum. Therefore, the answer is ${r}%.`,
      'interest:si-triples-rate','moderate'); },
  ()=>{ // split: total interest
    const a=pick([4000,5000,6000,8000]), b=pick([3000,4000,5000,6000]), r1=pick([5,6,8]), r2=pick([8,10,12]);
    const total=a*r1/100+b*r2/100;
    return buildQ(Q,'Simple & Compound Interest',
      `A man lends ${money(a)} at ${r1}% per annum and ${money(b)} at ${r2}% per annum simple interest for 1 year. Find the total interest he receives.`,
      money(total), numOptions(total,[20,-20,50]).slice(1).map(v=>money(v)),
      `Step 1: Interest on ${money(a)} at ${r1}% for 1 year = ${a} × ${r1} ÷ 100 = ${money(a*r1/100)}. Step 2: Interest on ${money(b)} at ${r2}% for 1 year = ${b} × ${r2} ÷ 100 = ${money(b*r2/100)}. Step 3: Total interest = ${money(a*r1/100)} + ${money(b*r2/100)} = ${money(total)}. Therefore, the answer is ${money(total)}.`,
      'interest:split-total-interest','moderate'); },
  ()=>{ // CI find principal
    const p=pick([2000,4000,5000,8000,10000]), r=pick([5,10,20]), time=pick([2,3]); const amt=p*Math.pow(1+r/100,time); if(!Number.isInteger(amt)) return null;
    return buildQ(Q,'Simple & Compound Interest',
      `A sum invested at ${r}% per annum compound interest amounts to ${money(amt)} in ${time} years. Find the principal.`,
      money(p), numOptions(p,[p*0.05,-p*0.05,p*0.1]).slice(1).map(v=>money(v)),
      `Step 1: Amount = Principal × (1 + ${r}/100)^${time} = ${money(amt)}. Step 2: Principal = ${money(amt)} ÷ (${100+r}/100)^${time}. Step 3: Principal = ${money(p)}. Therefore, the answer is ${money(p)}.`,
      `interest:ci-find-principal-${time}`,'moderate'); },
  ()=>{ // CI find time
    const p=pick([2000,4000,5000,8000]), r=pick([5,10,20]), time=pick([2,3]); const amt=p*Math.pow(1+r/100,time); if(!Number.isInteger(amt)) return null;
    return buildQ(Q,'Simple & Compound Interest',
      `In how many years will ${money(p)} amount to ${money(amt)} at ${r}% per annum compound interest?`,
      `${time} years`, [`${time+1} years`,`${time-1} years`,`${time+2} years`],
      `Step 1: Amount ÷ Principal = ${money(amt)} ÷ ${money(p)} = ${fmt(amt/p)}. Step 2: (1 + ${r}/100) raised to the number of years equals ${fmt(amt/p)}, and (${100+r}/100)^${time} = ${fmt(Math.pow(1+r/100,time))}. Step 3: Time = ${time} years. Therefore, the answer is ${time} years.`,
      `interest:ci-find-time-${time}`,'difficult'); },
  ()=>{ // CI quarterly 1 year
    const p=pick([4000,8000,10000,16000]), r=pick([4,8,10,20]); const ci=p*Math.pow(1+r/400,4)-p;
    return buildQ(Q,'Simple & Compound Interest',
      `Find the compound interest on ${money(p)} at ${r}% per annum for 1 year, compounded quarterly.`,
      money(ci), numOptions(ci,[p*0.01,-p*0.01,p*0.02]).slice(1).map(v=>money(v)),
      `Step 1: Quarterly rate = ${r} ÷ 4 = ${fmt(r/4)}% and there are 4 quarters in 1 year. Step 2: Amount = ${money(p)} × (1 + ${fmt(r/4)}/100)^4 = ${money(p*Math.pow(1+r/400,4))}. Step 3: Compound interest = ${money(p*Math.pow(1+r/400,4))} − ${money(p)} = ${money(ci)}. Therefore, the answer is ${money(ci)}.`,
      'interest:ci-quarterly','difficult'); },
  ()=>{ // SI months
    const p=pick([2000,3000,4000,6000]), r=pick([5,6,8,10,12]), mo=pick([6,9,18]); const si=p*r*(mo/12)/100;
    return buildQ(Q,'Simple & Compound Interest',
      `Find the simple interest on ${money(p)} at ${r}% per annum for ${mo} months.`,
      money(si), numOptions(si,[10,-10,25]).slice(1).map(v=>money(v)),
      `Step 1: Convert months to years: ${mo} months = ${mo}/12 years. Step 2: Simple interest = ${p} × ${r} × ${mo}/12 ÷ 100. Step 3: Simple interest = ${money(si)}. Therefore, the answer is ${money(si)}.`,
      `interest:si-months-${mo}`,'moderate'); },
  ()=>{ // SI rate change
    const p=pick([2000,4000,5000,10000]), r1=pick([5,6,8]), t1=pick([2,3]), r2=pick([10,12]), t2=pick([2,3]); const total=p*r1*t1/100+p*r2*t2/100;
    return buildQ(Q,'Simple & Compound Interest',
      `A sum of ${money(p)} is invested at ${r1}% per annum simple interest for ${t1} years and then at ${r2}% per annum simple interest for ${t2} years. Find the total interest earned.`,
      money(total), numOptions(total,[p*0.02,-p*0.02,p*0.05]).slice(1).map(v=>money(v)),
      `Step 1: Interest for the first period = ${p} × ${r1} × ${t1} ÷ 100 = ${money(p*r1*t1/100)}. Step 2: Interest for the second period = ${p} × ${r2} × ${t2} ÷ 100 = ${money(p*r2*t2/100)}. Step 3: Total interest = ${money(p*r1*t1/100)} + ${money(p*r2*t2/100)} = ${money(total)}. Therefore, the answer is ${money(total)}.`,
      `interest:si-rate-change-${t1}-${t2}`,'moderate'); },
  ()=>{ // earns more at higher rate: find sum
    const p=pick([2000,4000,5000,8000,10000]), r1=pick([10,12,15]), r2=pick([5,6,8]), time=pick([2,3]); const extra=p*(r1-r2)*time/100;
    return buildQ(Q,'Simple & Compound Interest',
      `A sum of money earns ${money(extra)} more interest in ${time} years at ${r1}% per annum than at ${r2}% per annum simple interest. Find the sum.`,
      money(p), numOptions(p,[p*0.1,-p*0.1,p*0.2]).slice(1).map(v=>money(v)),
      `Step 1: The extra interest comes from the rate difference: Sum × (${r1} − ${r2}) × ${time} ÷ 100 = ${money(extra)}. Step 2: Sum = ${money(extra)} × 100 ÷ (${r1-r2} × ${time}). Step 3: Sum = ${money(p)}. Therefore, the answer is ${money(p)}.`,
      `interest:more-interest-find-sum-${time}`,'moderate'); },
  ()=>{ // CI half-yearly amount
    const p=pick([4000,5000,8000,10000]), r=pick([10,20]), time=pick([1,2]); const amt=p*Math.pow(1+r/200,2*time); if(!Number.isInteger(amt)) return null;
    return buildQ(Q,'Simple & Compound Interest',
      `Find the amount when ${money(p)} is invested at ${r}% per annum compound interest for ${time} year${time>1?'s':''}, compounded half-yearly.`,
      money(amt), numOptions(amt,[p*0.02,-p*0.02,p*0.05]).slice(1).map(v=>money(v)),
      `Step 1: Half-yearly rate = ${r} ÷ 2 = ${r/2}% and the number of half-years = ${2*time}. Step 2: Amount = ${money(p)} × (1 + ${r/2}/100)^${2*time}. Step 3: Amount = ${money(amt)}. Therefore, the answer is ${money(amt)}.`,
      `interest:ci-half-yearly-amount-${time}`,'moderate'); },
  ()=>{ // SI amounts at two times: find principal
    const p=pick([2000,4000,5000,8000]), r=pick([5,10]), t1=pick([2,3]), t2=t1+pick([2,3]); const a1=p+p*r*t1/100, a2=p+p*r*t2/100;
    return buildQ(Q,'Simple & Compound Interest',
      `A sum of money at simple interest amounts to ${money(a1)} in ${t1} years and to ${money(a2)} in ${t2} years. Find the principal.`,
      money(p), numOptions(p,[p*0.1,-p*0.1,p*0.2]).slice(1).map(v=>money(v)),
      `Step 1: Interest for ${t2-t1} years = ${money(a2)} − ${money(a1)} = ${money(a2-a1)}. Step 2: Interest for 1 year = ${money(a2-a1)} ÷ ${t2-t1} = ${money((a2-a1)/(t2-t1))}. Step 3: Principal = ${money(a1)} − ${t1} × ${money((a2-a1)/(t2-t1))} = ${money(p)}. Therefore, the answer is ${money(p)}.`,
      `interest:si-amounts-principal-${t1}-${t2}`,'difficult'); },
  ()=>{ // SI principal with months
    const p=pick([2000,3000,4000,6000]), r=pick([5,6,10,12]), mo=pick([6,9,18]); const si=p*r*(mo/12)/100; if(!Number.isInteger(si)) return null;
    return buildQ(Q,'Simple & Compound Interest',
      `The simple interest on a sum of money at ${r}% per annum for ${mo} months is ${money(si)}. Find the principal.`,
      money(p), numOptions(p,[p*0.1,-p*0.1,p*0.2]).slice(1).map(v=>money(v)),
      `Step 1: Time in years = ${mo}/12. Simple interest = Principal × ${r} × ${mo}/12 ÷ 100 = ${money(si)}. Step 2: Principal = ${money(si)} × 100 × 12 ÷ (${r} × ${mo}). Step 3: Principal = ${money(p)}. Therefore, the answer is ${money(p)}.`,
      `interest:si-principal-months-${mo}`,'moderate'); },
];
/* ================= Average ================= */
const averageFamilies = [
  ()=>{ const ctx=pick([
      {id:'weight', unit:'kg', group:'students', measure:'weight', join:'When a new student joins the group', ask:'Find the weight of the new student.'},
      {id:'marks', unit:'marks', group:'students', measure:'marks', join:'When a new student joins the class', ask:'Find the marks of the new student.'},
      {id:'age', unit:'years', group:'members of a club', measure:'age', join:'When a new member joins the club', ask:'Find the age of the new member.'},
    ]);
    const c=ri(5,12), avg=ri(30,60); const joins=c*avg; const newAvg=avg+ri(1,4); const person=newAvg*(c+1)-joins;
    return buildQ(Q,'Average',`The average ${ctx.measure} of ${c} ${ctx.group} is ${avg} ${ctx.unit}. ${ctx.join}, the average becomes ${newAvg} ${ctx.unit}. ${ctx.ask}`, fmt(person)+' '+ctx.unit, numOptions(person,[2,-2,4,-4],x=>fmt(x)+' '+ctx.unit).slice(1),
      `Step 1: Total ${ctx.measure} of ${c} ${ctx.group} = ${c} × ${avg} = ${joins} ${ctx.unit}. Step 2: Total ${ctx.measure} of ${c+1} ${ctx.group} = ${c+1} × ${newAvg} = ${newAvg*(c+1)} ${ctx.unit}. Step 3: ${ctx.measure[0].toUpperCase()+ctx.measure.slice(1)} of the new member = ${newAvg*(c+1)} − ${joins} = ${person} ${ctx.unit}. Therefore, the answer is ${person} ${ctx.unit}.`,
      `average:joins-find-person-${ctx.id}`,'moderate'); },
  ()=>{ const ctx=pick([
      {id:'marks', unit:'marks', group:'students', measure:'marks', leave:'When one student leaves the class', ask:'Find the marks of the student who left.'},
      {id:'weight', unit:'kg', group:'students', measure:'weight', leave:'When one student leaves the group', ask:'Find the weight of the student who left.'},
      {id:'age', unit:'years', group:'members of a club', measure:'age', leave:'When one member leaves the club', ask:'Find the age of the member who left.'},
    ]);
    const c=ri(6,14), avg=ri(35,65); const newAvg=avg-ri(1,4); const person=c*avg-newAvg*(c-1);
    return buildQ(Q,'Average',`The average ${ctx.measure} of ${c} ${ctx.group} is ${avg} ${ctx.unit}. ${ctx.leave}, the average becomes ${newAvg} ${ctx.unit}. ${ctx.ask}`, fmt(person)+' '+ctx.unit, numOptions(person,[2,-2,5,-5],x=>fmt(x)+' '+ctx.unit).slice(1),
      `Step 1: Total ${ctx.measure} of ${c} ${ctx.group} = ${c} × ${avg} = ${c*avg} ${ctx.unit}. Step 2: Total ${ctx.measure} of the remaining ${c-1} ${ctx.group} = ${c-1} × ${newAvg} = ${newAvg*(c-1)} ${ctx.unit}. Step 3: ${ctx.measure[0].toUpperCase()+ctx.measure.slice(1)} of the member who left = ${c*avg} − ${newAvg*(c-1)} = ${person} ${ctx.unit}. Therefore, the answer is ${person} ${ctx.unit}.`,
      `average:leaves-find-person-${ctx.id}`,'moderate'); },
  ()=>{ const n=pick([10,20,25,30,40,50]); const v=(n+1)/2;
    return buildQ(Q,'Average',`Find the average of the first ${n} natural numbers.`, fmt(v), numOptions(v,[1,-1,2,-2]).slice(1),
      `Step 1: Sum of the first ${n} natural numbers = ${n} × ${n+1} ÷ 2 = ${n*(n+1)/2}. Step 2: Average = Sum ÷ ${n} = ${n*(n+1)/2} ÷ ${n}. Step 3: Average = ${fmt(v)}. Therefore, the answer is ${fmt(v)}.`,
      'average:first-natural-numbers','easy'); },
  ()=>{ const n=pick([10,15,20,25,30]); const v=n;
    return buildQ(Q,'Average',`Find the average of the first ${n} odd numbers.`, fmt(v), numOptions(v,[1,-1,2,-2]).slice(1),
      `Step 1: The first ${n} odd numbers are 1, 3, 5, ..., ${2*n-1}. Step 2: Their sum is ${n}² = ${n*n}. Step 3: Average = ${n*n} ÷ ${n} = ${v}. Therefore, the answer is ${v}.`,
      'average:first-odd-numbers','easy'); },
  ()=>{ const c1=pick([10,20,30]), a1=pick([40,50,60]); const c2=pick([15,25,35]), a2=pick([55,65,70]); const v=(c1*a1+c2*a2)/(c1+c2);
    return buildQ(Q,'Average',`The average marks of ${c1} students of one class is ${a1}, and the average marks of ${c2} students of another class is ${a2}. Find the combined average of all the students.`, fmt(v), numOptions(v,[1,-1,2,-2]).slice(1),
      `Step 1: Total marks of the first class = ${c1} × ${a1} = ${c1*a1}. Step 2: Total marks of the second class = ${c2} × ${a2} = ${c2*a2}. Step 3: Combined average = (${c1*a1} + ${c2*a2}) ÷ ${c1+c2} = ${fmt(v)}. Therefore, the answer is ${fmt(v)}.`,
      'average:combined-two-groups','moderate'); },
  ()=>{ const inn=pick([10,12,15,20]); const avg=pick([30,35,40,45]); const target=avg+pick([2,3,5]); const v=target*(inn+1)-avg*inn; const [a]=name2();
    return buildQ(Q,'Average',`A batsman's average score in ${inn} innings is ${avg} runs. How many runs must he score in the next innings to raise his average to ${target} runs?`, fmt(v)+' runs', numOptions(v,[5,-5,10,-10],x=>fmt(x)+' runs').slice(1),
      `Step 1: Total runs in ${inn} innings = ${inn} × ${avg} = ${inn*avg}. Step 2: Total needed for an average of ${target} in ${inn+1} innings = ${inn+1} × ${target} = ${target*(inn+1)}. Step 3: Runs needed = ${target*(inn+1)} − ${inn*avg} = ${v} runs. Therefore, the answer is ${v} runs.`,
      'average:batsman-raise-average','moderate'); },
  ()=>{ const c=pick([10,20,25,30]); const avg=pick([40,50,60]); const correct=pick([60,70,80,90]); const wrong=correct-pick([10,20,30]); const v=(c*avg-wrong+correct)/c;
    return buildQ(Q,'Average',`The average of ${c} numbers is ${avg}. One number was wrongly taken as ${wrong} instead of ${correct}. Find the correct average.`, fmt(v), numOptions(v,[1,-1,2,-2]).slice(1),
      `Step 1: Incorrect total = ${c} × ${avg} = ${c*avg}. Step 2: Correct total = ${c*avg} − ${wrong} + ${correct} = ${c*avg-wrong+correct}. Step 3: Correct average = ${c*avg-wrong+correct} ÷ ${c} = ${fmt(v)}. Therefore, the answer is ${fmt(v)}.`,
      'average:wrong-entry-correction','moderate'); },
  ()=>{ const cnt=5; const mid=pick([20,25,30,35]); const a=ri(5,15), b=ri(5,15); const firstSum=mid-a+mid-b+mid-2; const lastSum=(mid-2)+(mid+3)+(mid+7); const nums5=[mid-a,mid-b,mid-2,mid+3,mid+7]; const avg=nums5.reduce((x,y)=>x+y,0)/5; const third=mid-2;
    return buildQ(Q,'Average',`The average of 5 numbers is ${fmt(avg)}. The sum of the first three numbers is ${firstSum} and the sum of the last three numbers is ${lastSum}. Find the third number.`, fmt(third), numOptions(third,[2,-2,4,-4]).slice(1),
      `Step 1: Sum of all 5 numbers = 5 × ${fmt(avg)} = ${fmt(avg*5)}. Step 2: Adding the first three and last three counts the third number twice: ${firstSum} + ${lastSum} = ${firstSum+lastSum}. Step 3: Third number = ${firstSum+lastSum} − ${fmt(avg*5)} = ${third}. Therefore, the answer is ${third}.`,
      'average:middle-from-sums','difficult'); },
  ()=>{ const a=pick([30,40,50,60]); const b=pick([20,30,40]); if(a===b) throw new Error('retry'); const v=2*a*b/(a+b);
    return buildQ(Q,'Average',`A car travels from one city to another at ${a} km/h and returns at ${b} km/h over equal distances. Find the average speed for the whole journey.`, fmt(v)+' km/h', numOptions(v,[2,-2,4,-4],x=>fmt(x)+' km/h').slice(1),
      `Step 1: For equal distances, average speed = 2 × ${a} × ${b} ÷ (${a} + ${b}). Step 2: Numerator = ${2*a*b}; denominator = ${a+b}. Step 3: Average speed = ${fmt(v)} km/h. Therefore, the answer is ${fmt(v)} km/h.`,
      'average:average-speed-equal-distances','difficult'); },
  ()=>{ const count=pick([4,5,6,7]); const given=Array.from({length:count-1},()=>ri(10,40)); const missing=ri(10,50); const avg=(given.reduce((x,y)=>x+y,0)+missing)/count; if(!Number.isInteger(avg)) return null;
    const ord={4:'fourth',5:'fifth',6:'sixth',7:'seventh'}[count]; const givenWord={4:'Three',5:'Four',6:'Five',7:'Six'}[count];
    return buildQ(Q,'Average',`The average of ${count} numbers is ${avg}. ${givenWord} of the numbers are ${given.join(', ')}. Find the ${ord} number.`, fmt(missing), numOptions(missing,[2,-2,5,-5]).slice(1),
      `Step 1: Sum of all ${count} numbers = ${count} × ${avg} = ${avg*count}. Step 2: Sum of the given numbers = ${given.join(' + ')} = ${given.reduce((x,y)=>x+y,0)}. Step 3: The ${ord} number = ${avg*count} − ${given.reduce((x,y)=>x+y,0)} = ${missing}. Therefore, the answer is ${missing}.`,
      `average:find-missing-${count}`,'easy'); },
  ()=>{ const k=pick([3,4,5,6,7,8,9]); const cnt=pick([10,12,15,20]); const v=k*(cnt+1)/2;
    return buildQ(Q,'Average',`Find the average of the first ${cnt} multiples of ${k}.`, fmt(v), numOptions(v,[k,-k,2*k,-(2*k)]).slice(1),
      `Step 1: The first ${cnt} multiples of ${k} are ${k}, ${2*k}, ${3*k}, ..., ${cnt*k}. Step 2: Their sum = ${k} × (1 + 2 + ... + ${cnt}) = ${k} × ${cnt*(cnt+1)/2} = ${k*cnt*(cnt+1)/2}. Step 3: Average = ${k*cnt*(cnt+1)/2} ÷ ${cnt} = ${fmt(v)}. Therefore, the answer is ${fmt(v)}.`,
      `average:first-multiples-${k}`,'moderate'); },
  ()=>{ // joins: find new average (contexts: weight / marks / age)
    const ctx=pick([
      {id:'weight', unit:'kg', group:'students', measure:'weight', person:(w)=>`A new student weighing ${w} kg joins the group`, ask:'Find the new average weight.'},
      {id:'marks', unit:'marks', group:'students', measure:'marks', person:(w)=>`A new student scoring ${w} marks joins the class`, ask:'Find the new average marks.'},
      {id:'age', unit:'years', group:'members of a club', measure:'age', person:(w)=>`A new member aged ${w} years joins the club`, ask:'Find the new average age.'},
    ]);
    const c=ri(5,12), avg=ri(35,60), w=ri(30,80); const v=(c*avg+w)/(c+1); if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Average',
      `The average ${ctx.measure} of ${c} ${ctx.group} is ${avg} ${ctx.unit}. ${ctx.person(w)}. ${ctx.ask}`,
      `${v} ${ctx.unit}`, [`${v+2} ${ctx.unit}`,`${v-2} ${ctx.unit}`,`${v+4} ${ctx.unit}`],
      `Step 1: Total ${ctx.measure} of ${c} ${ctx.group} = ${c} × ${avg} = ${c*avg} ${ctx.unit}. Step 2: New total = ${c*avg} + ${w} = ${c*avg+w} ${ctx.unit} for ${c+1} ${ctx.group}. Step 3: New average = ${c*avg+w} ÷ ${c+1} = ${v} ${ctx.unit}. Therefore, the answer is ${v} ${ctx.unit}.`,
      `average:joins-find-new-average-${ctx.id}`,'easy'); },
  ()=>{ // leaves: find new average (contexts)
    const ctx=pick([
      {id:'weight', unit:'kg', group:'students', measure:'weight', person:(w)=>`One student weighing ${w} kg leaves the group`, ask:'Find the new average weight.'},
      {id:'marks', unit:'marks', group:'students', measure:'marks', person:(w)=>`One student scoring ${w} marks leaves the class`, ask:'Find the new average marks.'},
      {id:'age', unit:'years', group:'members of a club', measure:'age', person:(w)=>`One member aged ${w} years leaves the club`, ask:'Find the new average age.'},
    ]);
    const c=ri(6,12), avg=ri(35,60), w=ri(30,80); const v=(c*avg-w)/(c-1); if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Average',
      `The average ${ctx.measure} of ${c} ${ctx.group} is ${avg} ${ctx.unit}. ${ctx.person(w)}. ${ctx.ask}`,
      `${v} ${ctx.unit}`, [`${v+2} ${ctx.unit}`,`${v-2} ${ctx.unit}`,`${v+3} ${ctx.unit}`],
      `Step 1: Total ${ctx.measure} of ${c} ${ctx.group} = ${c} × ${avg} = ${c*avg} ${ctx.unit}. Step 2: After the member leaves, total = ${c*avg} − ${w} = ${c*avg-w} ${ctx.unit} for ${c-1} ${ctx.group}. Step 3: New average = ${c*avg-w} ÷ ${c-1} = ${v} ${ctx.unit}. Therefore, the answer is ${v} ${ctx.unit}.`,
      `average:leaves-find-new-average-${ctx.id}`,'easy'); },
  ()=>{ // replacement: leaves + joins
    const c=pick([10,20,25,30,40,50]), avg=ri(40,70), x=ri(30,60), y=x+pick([10,20,30]); const v=avg+(y-x)/c; if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Average',
      `In a class of ${c} students, the average marks are ${avg}. A student scoring ${x} marks leaves and a new student scoring ${y} marks joins the class. Find the new average marks.`,
      fmt(v), numOptions(v,[1,-1,2]).slice(1),
      `Step 1: Total marks of ${c} students = ${c} × ${avg} = ${c*avg}. Step 2: New total = ${c*avg} − ${x} + ${y} = ${c*avg-x+y}. Step 3: New average = ${c*avg-x+y} ÷ ${c} = ${v}. Therefore, the answer is ${v}.`,
      'average:replacement-leaves-joins','moderate'); },
  ()=>{ // first even numbers
    const cnt=pick([10,12,15,20,25,30]); const v=cnt+1;
    return buildQ(Q,'Average',
      `Find the average of the first ${cnt} even numbers.`,
      fmt(v), numOptions(v,[1,-1,2]).slice(1),
      `Step 1: The first ${cnt} even numbers are 2, 4, 6, ..., ${2*cnt}. Step 2: Their sum = ${cnt} × (${cnt} + 1) = ${cnt*(cnt+1)}. Step 3: Average = ${cnt*(cnt+1)} ÷ ${cnt} = ${v}. Therefore, the answer is ${v}.`,
      'average:first-even-numbers','easy'); },
  ()=>{ // batsman: find new average
    const c=ri(5,15), avg=ri(30,55), s=ri(40,110); const v=(c*avg+s)/(c+1); if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Average',
      `A batsman's average after ${c} innings is ${avg} runs. He scores ${s} runs in his next innings. Find his new average.`,
      fmt(v), numOptions(v,[2,-2,4]).slice(1),
      `Step 1: Total runs in ${c} innings = ${c} × ${avg} = ${c*avg}. Step 2: New total = ${c*avg} + ${s} = ${c*avg+s} runs in ${c+1} innings. Step 3: New average = ${c*avg+s} ÷ ${c+1} = ${v}. Therefore, the answer is ${v}.`,
      'average:batsman-new-average','easy'); },
  ()=>{ // family age at youngest child's birth
    const c=pick([4,5,6]), avg=pick([24,25,30,36]), child=pick([4,5,6]); const v=(c*avg-c*child)/(c-1); if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Average',
      `The average age of a family of ${c} members is ${avg} years. The youngest child is ${child} years old. What was the average age of the family at the time of the child's birth?`,
      `${v} years`, [`${v+2} years`,`${v-2} years`,`${v+4} years`],
      `Step 1: Present total age = ${c} × ${avg} = ${c*avg} years. Step 2: ${child} years ago, the total age of the ${c-1} members then alive was ${c*avg} − ${c} × ${child} = ${c*avg-c*child}. Step 3: Average age then = ${c*avg-c*child} ÷ ${c-1} = ${v} years. Therefore, the answer is ${v} years.`,
      'average:family-age-at-birth','difficult'); },
  ()=>{ // average of squares of first n natural numbers
    const cnt=pick([5,10,15,20]); const v=(cnt+1)*(2*cnt+1)/6;
    return buildQ(Q,'Average',
      `Find the average of the squares of the first ${cnt} natural numbers.`,
      fmt(v), numOptions(v,[1,-1,3]).slice(1),
      `Step 1: Sum of squares of first ${cnt} natural numbers = ${cnt} × ${cnt+1} × ${2*cnt+1} ÷ 6 = ${fmt(cnt*(cnt+1)*(2*cnt+1)/6)}. Step 2: Average = Sum ÷ ${cnt}. Step 3: Average = ${fmt(v)}. Therefore, the answer is ${fmt(v)}.`,
      'average:squares-first-natural','difficult'); },
  ()=>{ // combined groups: find number of students in second group
    const c1=pick([10,15,20,25]), a1=ri(40,60), c2=pick([10,15,20,30]), a2=a1+pick([5,10]); const combined=(c1*a1+c2*a2)/(c1+c2); if(!Number.isInteger(combined)) return null;
    return buildQ(Q,'Average',
      `The average marks of ${c1} students in section A is ${a1}. The average marks of section B is ${a2}. The combined average of both sections is ${combined}. How many students are there in section B?`,
      fmt(c2), numOptions(c2,[2,-2,5]).slice(1),
      `Step 1: Let section B have x students. Total marks = ${c1} × ${a1} + x × ${a2}. Step 2: Combined average: (${c1*a1} + ${a2}x) ÷ (${c1} + x) = ${combined}. Step 3: Solving gives x = ${c2}. Therefore, the answer is ${c2}.`,
      'average:combined-find-group-size','difficult'); },
  ()=>{ // age after years: average age increases
    const c=pick([4,5,6]), avg=ri(25,45), yrs=pick([3,5,10]); const v=avg+yrs;
    return buildQ(Q,'Average',
      `The average age of ${c} friends is ${avg} years. What will be their average age after ${yrs} years?`,
      `${v} years`, [`${v+2} years`,`${v-2} years`,`${avg} years`],
      `Step 1: After ${yrs} years, each friend will be ${yrs} years older. Step 2: So the total age increases by ${c} × ${yrs}, and the average increases by exactly ${yrs}. Step 3: New average age = ${avg} + ${yrs} = ${v} years. Therefore, the answer is ${v} years.`,
      'average:age-after-years','easy'); },
  ()=>{ // average of consecutive numbers from a to b
    const a=ri(5,40), len=pick([5,9,11,15,21]); const b=a+len-1; const v=(a+b)/2;
    return buildQ(Q,'Average',
      `Find the average of the numbers from ${a} to ${b}.`,
      fmt(v), numOptions(v,[1,-1,2]).slice(1),
      `Step 1: The numbers from ${a} to ${b} are consecutive, so their average is the middle value. Step 2: Average = (${a} + ${b}) ÷ 2. Step 3: Average = ${fmt(v)}. Therefore, the answer is ${fmt(v)}.`,
      `average:range-${len}`,'easy'); },
  ()=>{ // three numbers in ratio
    const ratios=pick([[2,3,4],[3,4,5],[2,3,5],[4,5,6],[1,2,3]]); const unit=ri(4,12); const nums3=ratios.map(r=>r*unit); const avg=nums3.reduce((x,y)=>x+y,0)/3; if(!Number.isInteger(avg)) return null; const largest=Math.max(...nums3);
    return buildQ(Q,'Average',
      `Three numbers are in the ratio ${ratios.join(' : ')}. Their average is ${avg}. Find the largest number.`,
      fmt(largest), numOptions(largest,[unit,-unit,2*unit]).slice(1),
      `Step 1: Let the numbers be ${ratios.map(r=>r+'x').join(', ')}. Their sum = ${ratios.reduce((x,y)=>x+y,0)}x. Step 2: Average = ${ratios.reduce((x,y)=>x+y,0)}x ÷ 3 = ${avg}, so x = ${unit}. Step 3: Largest number = ${Math.max(...ratios)} × ${unit} = ${largest}. Therefore, the answer is ${largest}.`,
      `average:ratio-three-${ratios.join('-')}`,'moderate'); },
  ()=>{ // wrong entry: correct sum
    const c=pick([10,20,25,30]), avg=pick([40,50,60]), correct=pick([60,70,80,90]), wrong=correct-pick([10,20,30]); const sum=c*avg-wrong+correct;
    return buildQ(Q,'Average',
      `The average of ${c} numbers is ${avg}. One number was wrongly taken as ${wrong} instead of ${correct}. Find the correct sum of the numbers.`,
      fmt(sum), numOptions(sum,[10,-10,20]).slice(1),
      `Step 1: Incorrect sum = ${c} × ${avg} = ${c*avg}. Step 2: Correct sum = ${c*avg} − ${wrong} + ${correct}. Step 3: Correct sum = ${sum}. Therefore, the answer is ${sum}.`,
      'average:wrong-entry-correct-sum','easy'); },
  ()=>{ // average of first n primes
    const primes=[2,3,5,7,11,13,17,19,23,29]; const cnt=pick([5,6,7,8]); const sum=primes.slice(0,cnt).reduce((x,y)=>x+y,0); const v=sum/cnt;
    return buildQ(Q,'Average',
      `Find the average of the first ${cnt} prime numbers.`,
      fmt(v), numOptions(v,[1,-1,2]).slice(1),
      `Step 1: The first ${cnt} prime numbers are ${primes.slice(0,cnt).join(', ')}. Step 2: Their sum = ${sum}. Step 3: Average = ${sum} ÷ ${cnt} = ${fmt(v)}. Therefore, the answer is ${fmt(v)}.`,
      `average:first-primes-${cnt}`,'moderate'); },
  ()=>{ // batsman: total runs in next two innings
    const inn=pick([10,12,15,20]), avg=pick([30,35,40,45]), target=avg+pick([2,3,5]); const v=target*(inn+2)-avg*inn;
    return buildQ(Q,'Average',
      `A batsman's average score in ${inn} innings is ${avg} runs. How many runs must he score in total in the next two innings to raise his average to ${target} runs?`,
      `${v} runs`, [`${v+10} runs`,`${v-10} runs`,`${v+20} runs`],
      `Step 1: Total runs in ${inn} innings = ${inn} × ${avg} = ${inn*avg}. Step 2: Total needed for an average of ${target} in ${inn+2} innings = ${inn+2} × ${target} = ${target*(inn+2)}. Step 3: Runs needed in two innings = ${target*(inn+2)} − ${inn*avg} = ${v} runs. Therefore, the answer is ${v} runs.`,
      'average:batsman-two-innings','moderate'); },
  ()=>{ // average of cubes of first n natural numbers
    const cnt=pick([4,5,10]); const v=(cnt+1)*(cnt+1)/4;
    return buildQ(Q,'Average',
      `Find the average of the cubes of the first ${cnt} natural numbers.`,
      fmt(v), numOptions(v,[1,-1,3]).slice(1),
      `Step 1: Sum of cubes of first ${cnt} natural numbers = (${cnt} × ${cnt+1} ÷ 2)² = ${fmt(Math.pow(cnt*(cnt+1)/2,2))}. Step 2: Average = Sum ÷ ${cnt}. Step 3: Average = ${fmt(v)}. Therefore, the answer is ${fmt(v)}.`,
      'average:cubes-first-natural','difficult'); },
  ()=>{ // three groups combined average
    const c1=pick([10,20]), a1=pick([40,50]), c2=pick([15,25]), a2=pick([55,60]), c3=pick([10,30]), a3=pick([65,70]); const v=(c1*a1+c2*a2+c3*a3)/(c1+c2+c3); if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Average',
      `Three classes have ${c1}, ${c2} and ${c3} students with average marks ${a1}, ${a2} and ${a3} respectively. Find the combined average marks of all the students.`,
      fmt(v), numOptions(v,[1,-1,2]).slice(1),
      `Step 1: Total marks = ${c1} × ${a1} + ${c2} × ${a2} + ${c3} × ${a3} = ${c1*a1+c2*a2+c3*a3}. Step 2: Total students = ${c1} + ${c2} + ${c3} = ${c1+c2+c3}. Step 3: Combined average = ${c1*a1+c2*a2+c3*a3} ÷ ${c1+c2+c3} = ${v}. Therefore, the answer is ${v}.`,
      'average:combined-three-groups','moderate'); },
  ()=>{ // average speed from distances and times
    const d1=pick([60,90,120]), t1=pick([2,3]), d2=pick([40,80,100]), t2=pick([2,4]); const v=(d1+d2)/(t1+t2); if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Average',
      `A train covers ${d1} km in ${t1} hours and then ${d2} km in ${t2} hours. Find its average speed for the whole journey.`,
      `${v} km/h`, [`${v+5} km/h`,`${v-5} km/h`,`${v+10} km/h`],
      `Step 1: Total distance = ${d1} + ${d2} = ${d1+d2} km. Step 2: Total time = ${t1} + ${t2} = ${t1+t2} hours. Step 3: Average speed = ${d1+d2} ÷ ${t1+t2} = ${v} km/h. Therefore, the answer is ${v} km/h.`,
      'average:speed-from-distance-time','easy'); },
  ()=>{ // find third number given average of three
    const a=ri(10,40), b=ri(10,40), c=ri(10,50); const avg=(a+b+c)/3; if(!Number.isInteger(avg)) return null;
    return buildQ(Q,'Average',
      `The average of three numbers is ${avg}. Two of the numbers are ${a} and ${b}. Find the third number.`,
      fmt(c), numOptions(c,[2,-2,5]).slice(1),
      `Step 1: Sum of the three numbers = 3 × ${avg} = ${avg*3}. Step 2: Sum of the two given numbers = ${a} + ${b} = ${a+b}. Step 3: Third number = ${avg*3} − ${a+b} = ${c}. Therefore, the answer is ${c}.`,
      'average:find-third-of-three','easy'); },
  ()=>{ // average of numbers divisible by k up to N
    const k=pick([3,4,5,6,7]); const cnt=pick([10,15,20]); const N=k*cnt; const v=k*(cnt+1)/2;
    return buildQ(Q,'Average',
      `Find the average of all numbers divisible by ${k} from 1 to ${N}.`,
      fmt(v), numOptions(v,[k,-k,2*k]).slice(1),
      `Step 1: The numbers divisible by ${k} up to ${N} are ${k}, ${2*k}, ..., ${N}: there are ${cnt} such numbers. Step 2: Their sum = ${k} × (1 + 2 + ... + ${cnt}) = ${k*cnt*(cnt+1)/2}. Step 3: Average = ${k*cnt*(cnt+1)/2} ÷ ${cnt} = ${fmt(v)}. Therefore, the answer is ${fmt(v)}.`,
      `average:divisible-by-${k}`,'moderate'); },
  ()=>{ // weighted average of subjects
    const m1=pick([60,70,80]), m2=pick([50,60,70]), m3=pick([40,50,60]); const w1=pick([2,3]), w2=pick([1,2]); const v=(m1*w1+m2*w2+m3*1)/(w1+w2+1); if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Average',
      `A student scores ${m1}, ${m2} and ${m3} marks in three subjects with weights ${w1}, ${w2} and 1 respectively. Find the weighted average marks.`,
      fmt(v), numOptions(v,[2,-2,4]).slice(1),
      `Step 1: Weighted total = ${m1} × ${w1} + ${m2} × ${w2} + ${m3} × 1 = ${m1*w1+m2*w2+m3}. Step 2: Total weight = ${w1} + ${w2} + 1 = ${w1+w2+1}. Step 3: Weighted average = ${m1*w1+m2*w2+m3} ÷ ${w1+w2+1} = ${v}. Therefore, the answer is ${v}.`,
      `average:weighted-subjects-${w1}-${w2}`,'moderate'); },
  ()=>{ // sum from average
    const c=pick([5,8,10,12,15]), avg=ri(20,60); const sum=c*avg;
    return buildQ(Q,'Average',
      `The average of ${c} numbers is ${avg}. Find the sum of the numbers.`,
      fmt(sum), numOptions(sum,[c,-c,2*c]).slice(1),
      `Step 1: Sum = Average × Number of values. Step 2: Sum = ${avg} × ${c}. Step 3: Sum = ${sum}. Therefore, the answer is ${sum}.`,
      `average:sum-from-average-${c}`,'easy'); },
  ()=>{ // two students replaced
    const c=pick([20,25,30,40]), avg=ri(40,65), x1=ri(30,50), x2=ri(30,50), y1=x1+pick([10,20]), y2=x2+pick([10,20]); const v=avg+((y1+y2)-(x1+x2))/c; if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Average',
      `In a class of ${c} students, the average marks are ${avg}. Two students scoring ${x1} and ${x2} marks leave, and two new students scoring ${y1} and ${y2} marks join. Find the new average marks.`,
      fmt(v), numOptions(v,[1,-1,2]).slice(1),
      `Step 1: Total marks = ${c} × ${avg} = ${c*avg}. Step 2: New total = ${c*avg} − ${x1} − ${x2} + ${y1} + ${y2} = ${c*avg-x1-x2+y1+y2}. Step 3: New average = ${c*avg-x1-x2+y1+y2} ÷ ${c} = ${v}. Therefore, the answer is ${v}.`,
      'average:two-replaced','moderate'); },
  ()=>{ // father-son average age: find son age
    const son=pick([10,12,15,20]), father=son+pick([25,30,35]); const avg=(son+father)/2; if(!Number.isInteger(avg)) return null;
    return buildQ(Q,'Average',
      `The average age of a father and his son is ${avg} years. If the father is ${father} years old, find the age of the son.`,
      `${son} years`, [`${son+2} years`,`${son-2} years`,`${son+5} years`],
      `Step 1: Sum of ages = 2 × ${avg} = ${2*avg} years. Step 2: Son's age = Sum − Father's age = ${2*avg} − ${father}. Step 3: Son's age = ${son} years. Therefore, the answer is ${son} years.`,
      'average:father-son-age','easy'); },
];
/* ================= Time & Distance ================= */
const timeDistanceFamilies = [
  ()=>{ const d=pick([120,150,180,200,240,300]); const a=pick([40,50,60]), b=pick([20,30,40]); const v=d*a/(a+b);
    return buildQ(Q,'Time & Distance',`Two cars start from places ${d} km apart and move towards each other at ${a} km/h and ${b} km/h. At what distance from the first car's starting point will they meet?`, fmt(v)+' km', numOptions(v,[5,-5,10,-10],x=>fmt(x)+' km').slice(1),
      `Step 1: Time to meet = ${d} ÷ (${a} + ${b}) = ${fmt(d/(a+b))} hours. Step 2: Distance covered by the first car = ${a} × ${fmt(d/(a+b))}. Step 3: Meeting point is ${fmt(v)} km from the first car's starting point. Therefore, the answer is ${fmt(v)} km.`,
      'time-distance:meeting-distance-from-start','moderate'); },
  ()=>{ const gap=pick([30,40,50,60,90]); const a=pick([50,60,70]), b=pick([30,40]); const v=gap/(a-b)*60;
    return buildQ(Q,'Time & Distance',`Two vehicles move in the same direction. The faster vehicle at ${a} km/h is ${gap} km behind the slower vehicle at ${b} km/h. In how many minutes will the faster vehicle overtake the slower one?`, fmt(v)+' minutes', numOptions(v,[5,-5,10,-10],x=>fmt(x)+' minutes').slice(1),
      `Step 1: Relative speed in the same direction = ${a} − ${b} = ${a-b} km/h. Step 2: Time to cover the ${gap} km gap = ${gap} ÷ ${a-b} hours. Step 3: In minutes: ${gap} ÷ ${a-b} × 60 = ${fmt(v)} minutes. Therefore, the answer is ${fmt(v)} minutes.`,
      'time-distance:overtaking-time','moderate'); },
  ()=>{ const len=pick([120,150,180,200,240]); const speed=pick([36,45,54,72]); const v=len/(speed*5/18);
    return buildQ(Q,'Time & Distance',`A train ${len} m long runs at ${speed} km/h. How many seconds will it take to cross a pole?`, fmt(v)+' seconds', numOptions(v,[2,-2,4,-4],x=>fmt(x)+' seconds').slice(1),
      `Step 1: Convert speed to m/s: ${speed} × 5/18 = ${fmt(speed*5/18)} m/s. Step 2: To cross a pole, the train covers its own length of ${len} m. Step 3: Time = ${len} ÷ ${fmt(speed*5/18)} = ${fmt(v)} seconds. Therefore, the answer is ${fmt(v)} seconds.`,
      'time-distance:train-cross-pole','easy'); },
  ()=>{ const len=pick([150,200,250]); const plat=pick([100,150,200]); const speed=pick([36,54,72]); const v=(len+plat)/(speed*5/18);
    return buildQ(Q,'Time & Distance',`A train ${len} m long runs at ${speed} km/h. How many seconds will it take to cross a platform ${plat} m long?`, fmt(v)+' seconds', numOptions(v,[2,-2,5,-5],x=>fmt(x)+' seconds').slice(1),
      `Step 1: Total distance to cover = train length + platform length = ${len} + ${plat} = ${len+plat} m. Step 2: Speed in m/s = ${speed} × 5/18 = ${fmt(speed*5/18)} m/s. Step 3: Time = ${len+plat} ÷ ${fmt(speed*5/18)} = ${fmt(v)} seconds. Therefore, the answer is ${fmt(v)} seconds.`,
      'time-distance:train-cross-platform','moderate'); },
  ()=>{ const len=pick([120,150,180]); const speed=pick([45,54,72]); const man=pick([5,10]); const v=len/((speed+man)*5/18);
    return buildQ(Q,'Time & Distance',`A train ${len} m long runs at ${speed} km/h. How many seconds will it take to cross a man walking at ${man} km/h in the opposite direction?`, fmt(v)+' seconds', numOptions(v,[1,-1,2,-2],x=>fmt(x)+' seconds').slice(1),
      `Step 1: Relative speed in opposite directions = ${speed} + ${man} = ${speed+man} km/h = ${fmt((speed+man)*5/18)} m/s. Step 2: The train must cover its own length of ${len} m relative to the man. Step 3: Time = ${len} ÷ ${fmt((speed+man)*5/18)} = ${fmt(v)} seconds. Therefore, the answer is ${fmt(v)} seconds.`,
      'time-distance:train-cross-man-opposite','moderate'); },
  ()=>{ const l1=pick([120,150,200]), l2=pick([100,150,180]); const a=pick([40,50,60]), b=pick([30,40,50]); const v=(l1+l2)/((a+b)*5/18);
    return buildQ(Q,'Time & Distance',`Two trains ${l1} m and ${l2} m long run at ${a} km/h and ${b} km/h in opposite directions. How many seconds will they take to cross each other?`, fmt(v)+' seconds', numOptions(v,[1,-1,2,-2],x=>fmt(x)+' seconds').slice(1),
      `Step 1: Total length to cover = ${l1} + ${l2} = ${l1+l2} m. Step 2: Relative speed = ${a} + ${b} = ${a+b} km/h = ${fmt((a+b)*5/18)} m/s. Step 3: Time = ${l1+l2} ÷ ${fmt((a+b)*5/18)} = ${fmt(v)} seconds. Therefore, the answer is ${fmt(v)} seconds.`,
      'time-distance:two-trains-cross','moderate'); },
  ()=>{ const down=pick([12,15,18,20]); const up=pick([6,8,9,10]); const v=(down-up)/2;
    return buildQ(Q,'Time & Distance',`A boat goes downstream at ${down} km/h and upstream at ${up} km/h. Find the speed of the stream.`, fmt(v)+' km/h', numOptions(v,[1,-1,2,-2],x=>fmt(x)+' km/h').slice(1),
      `Step 1: Speed of stream = (downstream speed − upstream speed) ÷ 2. Step 2: Stream speed = (${down} − ${up}) ÷ 2 = ${down-up} ÷ 2. Step 3: Stream speed = ${fmt(v)} km/h. Therefore, the answer is ${fmt(v)} km/h.`,
      'time-distance:boat-stream-speed','easy'); },
  ()=>{ const boat=pick([10,12,15]); const stream=pick([2,3,5]); const d=pick([30,40,60]); const v=d/(boat-stream);
    return buildQ(Q,'Time & Distance',`A boat whose speed in still water is ${boat} km/h travels ${d} km upstream against a stream flowing at ${stream} km/h. How many hours will the journey take?`, fmt(v)+' hours', numOptions(v,[0.5,-0.5,1,-1],x=>fmt(x)+' hours').slice(1),
      `Step 1: Upstream speed = ${boat} − ${stream} = ${boat-stream} km/h. Step 2: Time = Distance ÷ Speed = ${d} ÷ ${boat-stream}. Step 3: Time = ${fmt(v)} hours. Therefore, the answer is ${fmt(v)} hours.`,
      'time-distance:boat-upstream-time','moderate'); },
  ()=>{ const a=pick([20,30,40]), b=pick([50,60,80]); const diff=pick([1,2,3]); const v=diff/(1/a-1/b);
    return buildQ(Q,'Time & Distance',`A person travels a certain distance at ${a} km/h and returns at ${b} km/h. The slower journey takes ${diff} hours more than the faster journey. Find the distance.`, fmt(v)+' km', numOptions(v,[10,-10,20,-20],x=>fmt(x)+' km').slice(1),
      `Step 1: Let the distance be D. Time at ${a} km/h is D/${a} and at ${b} km/h is D/${b}. Step 2: D/${a} − D/${b} = ${diff}, so D × (${b} − ${a})/(${a} × ${b}) = ${diff}. Step 3: D = ${fmt(v)} km. Therefore, the answer is ${fmt(v)} km.`,
      'time-distance:speed-time-difference-distance','difficult'); },
  ()=>{ const a=pick([20,30]); const late=pick([10,20]); const b=pick([40,50,60]); const early=pick([10,20]); const v=(late+early)/60/(1/a-1/b);
    return buildQ(Q,'Time & Distance',`Walking at ${a} km/h, a man reaches his office ${late} minutes late. Walking at ${b} km/h, he reaches ${early} minutes early. Find the distance to his office.`, fmt(v)+' km', numOptions(v,[2,-2,4,-4],x=>fmt(x)+' km').slice(1),
      `Step 1: Let the distance be D. The time difference between the two walks is ${late} + ${early} = ${late+early} minutes = ${fmt((late+early)/60)} hours. Step 2: D/${a} − D/${b} = ${fmt((late+early)/60)}. Step 3: Solving gives D = ${fmt(v)} km. Therefore, the answer is ${fmt(v)} km.`,
      'time-distance:late-early-distance','difficult'); },
  ()=>{ const c=pick([2,3,4,5,6]); const a=pick([20,30,40]), b=pick([10,20,30]); const v=c/(a+b)*60;
    return buildQ(Q,'Time & Distance',`Two cyclists ride on a circular track of length ${c} km in opposite directions at ${a} km/h and ${b} km/h. After how many minutes will they meet for the first time?`, fmt(v)+' minutes', numOptions(v,[0.5,-0.5,1,-1],x=>fmt(x)+' minutes').slice(1),
      `Step 1: In opposite directions, relative speed = ${a} + ${b} = ${a+b} km/h. Step 2: They meet after covering the full track length of ${c} km together. Step 3: Time = ${c} ÷ ${a+b} × 60 = ${fmt(v)} minutes. Therefore, the answer is ${fmt(v)} minutes.`,
      'time-distance:circular-track-meet','difficult'); },
  ()=>{ const gap=pick([100,150,200,300]); const t=pick([10,15]), p=pick([20,25,30]); const v=(gap/1000)/(p-t)*60;
    return buildQ(Q,'Time & Distance',`A thief is ${gap} m ahead of a policeman. The thief runs at ${t} km/h and the policeman chases at ${p} km/h. In how many minutes will the policeman catch the thief?`, fmt(v)+' minutes', numOptions(v,[0.5,-0.5,1,-1],x=>fmt(x)+' minutes').slice(1),
      `Step 1: Relative speed = ${p} − ${t} = ${p-t} km/h. Step 2: Time to cover the ${gap} m gap = ${fmt(gap/1000)} ÷ ${p-t} hours. Step 3: In minutes: ${fmt(gap/1000)} ÷ ${p-t} × 60 = ${fmt(v)} minutes. Therefore, the answer is ${fmt(v)} minutes.`,
      'time-distance:thief-police-chase','moderate'); },
  ()=>{ // meeting: find time
    const v1=pick([40,50,60,70]), v2=pick([30,40,50]); const time=pick([2,3,4,5]); const d=(v1+v2)*time;
    return buildQ(Q,'Time & Distance',
      `Two trains start from stations ${d} km apart and travel towards each other at ${v1} km/h and ${v2} km/h. In how many hours will they meet?`,
      `${time} hours`, [`${time+1} hours`,`${time-1} hours`,`${time+2} hours`],
      `Step 1: Since the trains move towards each other, relative speed = ${v1} + ${v2} = ${v1+v2} km/h. Step 2: Time to meet = Distance ÷ Relative speed = ${d} ÷ ${v1+v2}. Step 3: Time = ${time} hours. Therefore, the answer is ${time} hours.`,
      'time-distance:meeting-find-time','easy'); },
  ()=>{ // overtaking: find distance from start
    const vf=pick([60,70,80]), vs=pick([30,40,50]); if(vf<=vs) return null; const gap=pick([20,30,40,50]); const dist=gap*vf/(vf-vs); if(!Number.isInteger(dist)) return null;
    return buildQ(Q,'Time & Distance',
      `A car travelling at ${vf} km/h chases a truck travelling at ${vs} km/h in the same direction. The truck is ${gap} km ahead. How far from the car's starting point will the car overtake the truck?`,
      `${dist} km`, [`${dist+10} km`,`${dist-10} km`,`${dist+20} km`],
      `Step 1: Relative speed = ${vf} − ${vs} = ${vf-vs} km/h. Step 2: Time to catch up = ${gap} ÷ ${vf-vs} = ${fmt(gap/(vf-vs))} hours. Step 3: Distance covered by the car = ${vf} × ${fmt(gap/(vf-vs))} = ${dist} km. Therefore, the answer is ${dist} km.`,
      'time-distance:overtaking-distance','moderate'); },
  ()=>{ // train crosses man walking same direction
    const len=pick([150,180,200,240,300]), v=pick([36,45,54,72]), u=pick([4,6,9]); const time=len/((v-u)*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A train ${len} m long runs at ${v} km/h. A man walks at ${u} km/h in the same direction as the train. How many seconds will the train take to cross the man?`,
      `${time} seconds`, [`${time+3} seconds`,`${time-3} seconds`,`${time+6} seconds`],
      `Step 1: Relative speed = ${v} − ${u} = ${v-u} km/h = ${v-u} × 5/18 = ${fmt((v-u)*5/18)} m/s. Step 2: To cross the man, the train covers its own length of ${len} m. Step 3: Time = ${len} ÷ ${fmt((v-u)*5/18)} = ${time} seconds. Therefore, the answer is ${time} seconds.`,
      'time-distance:train-man-same-direction','moderate'); },
  ()=>{ // boat speed from downstream/upstream
    const boat=pick([8,10,12,15,18]), stream=pick([2,3,4,5]); const down=boat+stream, up=boat-stream;
    return buildQ(Q,'Time & Distance',
      `A boat's downstream speed is ${down} km/h and its upstream speed is ${up} km/h. Find the speed of the boat in still water.`,
      `${boat} km/h`, [`${boat+2} km/h`,`${boat-2} km/h`,`${boat+4} km/h`],
      `Step 1: Downstream speed = Boat speed + Stream speed = ${down}. Step 2: Upstream speed = Boat speed − Stream speed = ${up}. Step 3: Boat speed = (${down} + ${up}) ÷ 2 = ${boat} km/h. Therefore, the answer is ${boat} km/h.`,
      'time-distance:boat-speed-still-water','easy'); },
  ()=>{ // round trip total time
    const v1=pick([30,40,50,60]), v2=pick([20,30,40]); const d=pick([60,120,180,240]); const total=d/v1+d/v2; if(!Number.isInteger(total)) return null;
    return buildQ(Q,'Time & Distance',
      `A man travels ${d} km to a town at ${v1} km/h and returns along the same route at ${v2} km/h. Find the total time taken for the round trip.`,
      `${total} hours`, [`${total+1} hours`,`${total-1} hours`,`${total+2} hours`],
      `Step 1: Time to reach the town = ${d} ÷ ${v1} = ${fmt(d/v1)} hours. Step 2: Time to return = ${d} ÷ ${v2} = ${fmt(d/v2)} hours. Step 3: Total time = ${fmt(d/v1)} + ${fmt(d/v2)} = ${total} hours. Therefore, the answer is ${total} hours.`,
      'time-distance:round-trip-total-time','easy'); },
  ()=>{ // speed in m/s
    const v=pick([36,45,54,72,90]); const d=v*pick([1,2]); const time=d/v; const ms=v*5/18;
    return buildQ(Q,'Time & Distance',
      `A bus covers ${d} km in ${time} hour${time>1?'s':''}. Find its speed in m/s.`,
      `${fmt(ms)} m/s`, [`${fmt(ms+2)} m/s`,`${fmt(ms-2)} m/s`,`${fmt(ms+5)} m/s`],
      `Step 1: Speed = Distance ÷ Time = ${d} ÷ ${time} = ${v} km/h. Step 2: To convert km/h to m/s, multiply by 5/18. Step 3: Speed = ${v} × 5/18 = ${fmt(ms)} m/s. Therefore, the answer is ${fmt(ms)} m/s.`,
      'time-distance:speed-in-ms','easy'); },
  ()=>{ // train crosses a bridge
    const len=pick([150,200,240,300]), bridge=pick([100,200,300,400]), v=pick([36,45,54,72]); const time=(len+bridge)/(v*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A train ${len} m long runs at ${v} km/h. How many seconds will it take to cross a bridge ${bridge} m long?`,
      `${time} seconds`, [`${time+4} seconds`,`${time-4} seconds`,`${time+8} seconds`],
      `Step 1: Convert speed to m/s: ${v} × 5/18 = ${fmt(v*5/18)} m/s. Step 2: Total distance to cross the bridge = ${len} + ${bridge} = ${len+bridge} m. Step 3: Time = ${len+bridge} ÷ ${fmt(v*5/18)} = ${time} seconds. Therefore, the answer is ${time} seconds.`,
      'time-distance:train-bridge','moderate'); },
  ()=>{ // downstream time
    const boat=pick([8,10,12,15]), stream=pick([2,3,4]), d=pick([30,40,60,72]); const time=d/(boat+stream); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A boat whose speed in still water is ${boat} km/h travels ${d} km downstream. If the stream flows at ${stream} km/h, how many hours will the journey take?`,
      `${time} hours`, [`${time+1} hours`,`${time-1} hours`,`${time+2} hours`],
      `Step 1: Downstream speed = Boat speed + Stream speed = ${boat} + ${stream} = ${boat+stream} km/h. Step 2: Time = Distance ÷ Speed = ${d} ÷ ${boat+stream}. Step 3: Time = ${time} hours. Therefore, the answer is ${time} hours.`,
      'time-distance:boat-downstream-time','easy'); },
  ()=>{ // speed ratio: find slower speed
    const ratio=pick([[3,2],[5,3],[4,3],[5,4]]), unit=pick([5,10]); const fast=ratio[0]*unit, slow=ratio[1]*unit; const diffH=pick([1,2]); const d=diffH/(1/slow-1/fast); if(!Number.isInteger(d)) return null;
    return buildQ(Q,'Time & Distance',
      `Two cars travel a distance of ${d} km. The faster car takes ${diffH} hour${diffH>1?'s':''} less than the slower car. If the ratio of their speeds is ${ratio[0]} : ${ratio[1]}, find the speed of the slower car.`,
      `${slow} km/h`, [`${slow+5} km/h`,`${slow-5} km/h`,`${fast} km/h`],
      `Step 1: Let the speeds be ${ratio[0]}x and ${ratio[1]}x km/h. Time difference = ${d}/(${ratio[1]}x) − ${d}/(${ratio[0]}x) = ${diffH}. Step 2: Solving gives x = ${unit}. Step 3: Speed of the slower car = ${ratio[1]} × ${unit} = ${slow} km/h. Therefore, the answer is ${slow} km/h.`,
      'time-distance:speed-ratio-slower','difficult'); },
  ()=>{ // average speed unequal distances
    const d1=pick([60,90,120]), v1=pick([30,40,60]), d2=pick([40,80,100]), v2=pick([20,40,50]); const avg=(d1+d2)/(d1/v1+d2/v2); if(!Number.isInteger(avg)) return null;
    return buildQ(Q,'Time & Distance',
      `A man travels ${d1} km at ${v1} km/h and then ${d2} km at ${v2} km/h. Find his average speed for the whole journey.`,
      `${avg} km/h`, [`${avg+5} km/h`,`${avg-5} km/h`,`${avg+10} km/h`],
      `Step 1: Time for the first part = ${d1} ÷ ${v1} = ${fmt(d1/v1)} hours; time for the second part = ${d2} ÷ ${v2} = ${fmt(d2/v2)} hours. Step 2: Total distance = ${d1+d2} km and total time = ${fmt(d1/v1+d2/v2)} hours. Step 3: Average speed = ${d1+d2} ÷ ${fmt(d1/v1+d2/v2)} = ${avg} km/h. Therefore, the answer is ${avg} km/h.`,
      'time-distance:average-speed-unequal','moderate'); },
  ()=>{ // relative speed same direction: time to catch up
    const vf=pick([60,70,80]), vs=pick([30,40,50]); if(vf<=vs) return null; const gap=pick([20,30,40,60]); const time=gap/(vf-vs); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A bus travelling at ${vf} km/h is ${gap} km behind a truck travelling at ${vs} km/h in the same direction. In how many hours will the bus catch up with the truck?`,
      `${time} hours`, [`${time+1} hours`,`${time-1} hours`,`${time+2} hours`],
      `Step 1: Relative speed = ${vf} − ${vs} = ${vf-vs} km/h. Step 2: Time to close the gap = ${gap} ÷ ${vf-vs}. Step 3: Time = ${time} hours. Therefore, the answer is ${time} hours.`,
      'time-distance:catch-up-time','easy'); },
  ()=>{ // two trains same direction crossing
    const l1=pick([120,150,180,200]), l2=pick([100,150,200,250]), v1=pick([60,72,90]), v2=pick([36,45,54]); if(v1<=v2) return null; const time=(l1+l2)/((v1-v2)*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `Two trains ${l1} m and ${l2} m long run in the same direction at ${v1} km/h and ${v2} km/h. How many seconds will the faster train take to cross the slower train?`,
      `${time} seconds`, [`${time+5} seconds`,`${time-5} seconds`,`${time+10} seconds`],
      `Step 1: Relative speed = ${v1} − ${v2} = ${v1-v2} km/h = ${fmt((v1-v2)*5/18)} m/s. Step 2: Total length to cross = ${l1} + ${l2} = ${l1+l2} m. Step 3: Time = ${l1+l2} ÷ ${fmt((v1-v2)*5/18)} = ${time} seconds. Therefore, the answer is ${time} seconds.`,
      'time-distance:two-trains-same-direction','moderate'); },
  ()=>{ // boat round trip time
    const boat=pick([10,12,15,20]), stream=pick([2,3,4,5]), d=pick([30,40,60,80]); const total=d/(boat+stream)+d/(boat-stream); if(!Number.isInteger(total)) return null;
    return buildQ(Q,'Time & Distance',
      `A boat whose speed in still water is ${boat} km/h goes ${d} km downstream and returns to the starting point. If the stream flows at ${stream} km/h, find the total time taken.`,
      `${total} hours`, [`${total+1} hours`,`${total-1} hours`,`${total+2} hours`],
      `Step 1: Downstream speed = ${boat} + ${stream} = ${boat+stream} km/h, so downstream time = ${d} ÷ ${boat+stream} = ${fmt(d/(boat+stream))} hours. Step 2: Upstream speed = ${boat} − ${stream} = ${boat-stream} km/h, so upstream time = ${d} ÷ ${boat-stream} = ${fmt(d/(boat-stream))} hours. Step 3: Total time = ${fmt(d/(boat+stream))} + ${fmt(d/(boat-stream))} = ${total} hours. Therefore, the answer is ${total} hours.`,
      'time-distance:boat-round-trip','moderate'); },
  ()=>{ // basic distance
    const v=pick([30,40,50,60,75]), time=pick([2,3,4,5]); const d=v*time;
    return buildQ(Q,'Time & Distance',
      `A car travels at a uniform speed of ${v} km/h for ${time} hours. How much distance does it cover?`,
      `${d} km`, [`${d+20} km`,`${d-20} km`,`${d+40} km`],
      `Step 1: Distance = Speed × Time. Step 2: Distance = ${v} × ${time}. Step 3: Distance = ${d} km. Therefore, the answer is ${d} km.`,
      'time-distance:basic-distance','easy'); },
  ()=>{ // meeting distance from second station
    const v1=pick([40,50,60]), v2=pick([30,40,50]); const time=pick([2,3,4]); const d=(v1+v2)*time; const fromB=v2*time;
    return buildQ(Q,'Time & Distance',
      `Two trains start from stations A and B, ${d} km apart, and travel towards each other at ${v1} km/h and ${v2} km/h. At what distance from station B will they meet?`,
      `${fromB} km`, [`${fromB+10} km`,`${fromB-10} km`,`${v1*time} km`],
      `Step 1: Relative speed = ${v1} + ${v2} = ${v1+v2} km/h, so they meet after ${d} ÷ ${v1+v2} = ${time} hours. Step 2: In ${time} hours, the train from B covers ${v2} × ${time} km. Step 3: Distance from station B = ${fromB} km. Therefore, the answer is ${fromB} km.`,
      'time-distance:meeting-distance-from-b','moderate'); },
  ()=>{ // circular track same direction
    const c=pick([2,3,4,5,6]), v1=pick([20,25,30]), v2=pick([10,15]); if(v1<=v2) return null; const timeMin=c/(v1-v2)*60; if(!Number.isInteger(timeMin)) return null;
    return buildQ(Q,'Time & Distance',
      `Two cyclists ride around a circular track of length ${c} km in the same direction at ${v1} km/h and ${v2} km/h. After how many minutes will they meet again at the starting point?`,
      `${timeMin} minutes`, [`${timeMin+5} minutes`,`${timeMin-5} minutes`,`${timeMin+10} minutes`],
      `Step 1: In the same direction, relative speed = ${v1} − ${v2} = ${v1-v2} km/h. Step 2: Time to gain one full lap = ${c} ÷ ${v1-v2} hours. Step 3: Time = ${fmt(c/(v1-v2))} × 60 = ${timeMin} minutes. Therefore, the answer is ${timeMin} minutes.`,
      'time-distance:circular-same-direction','difficult'); },
  ()=>{ // police distance to catch thief
    const vt=pick([8,10,12]), vp=pick([14,16,18,20]); if(vp<=vt) return null; const gapM=pick([100,200,300]); const timeH=(gapM/1000)/(vp-vt); const dist=vp*timeH; if(!Number.isInteger(dist*10)) return null;
    return buildQ(Q,'Time & Distance',
      `A thief runs at ${vt} km/h. A policeman starts chasing him from ${gapM} m behind at ${vp} km/h. How far will the policeman run to catch the thief?`,
      `${fmt(dist)} km`, [`${fmt(dist+0.5)} km`,`${fmt(dist-0.5)} km`,`${fmt(dist+1)} km`],
      `Step 1: Relative speed = ${vp} − ${vt} = ${vp-vt} km/h. Step 2: Time to catch up = ${fmt(gapM/1000)} ÷ ${vp-vt} = ${fmt(timeH)} hours. Step 3: Distance run by the policeman = ${vp} × ${fmt(timeH)} = ${fmt(dist)} km. Therefore, the answer is ${fmt(dist)} km.`,
      'time-distance:police-distance','difficult'); },
  ()=>{ // find speed basic
    const d=pick([120,180,240,300,360]), time=pick([2,3,4,5,6]); const v=d/time; if(!Number.isInteger(v)) return null;
    return buildQ(Q,'Time & Distance',
      `A train covers a distance of ${d} km in ${time} hours. Find its speed.`,
      `${v} km/h`, [`${v+5} km/h`,`${v-5} km/h`,`${v+10} km/h`],
      `Step 1: Speed = Distance ÷ Time. Step 2: Speed = ${d} ÷ ${time}. Step 3: Speed = ${v} km/h. Therefore, the answer is ${v} km/h.`,
      'time-distance:basic-speed','easy'); },
  ()=>{ // find time basic
    const d=pick([120,180,240,300]), v=pick([30,40,60]); const time=d/v; if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `How many hours will a bus travelling at ${v} km/h take to cover a distance of ${d} km?`,
      `${time} hours`, [`${time+1} hours`,`${time-1} hours`,`${time+2} hours`],
      `Step 1: Time = Distance ÷ Speed. Step 2: Time = ${d} ÷ ${v}. Step 3: Time = ${time} hours. Therefore, the answer is ${time} hours.`,
      'time-distance:basic-time','easy'); },
  ()=>{ // train length from platform crossing
    const plat=pick([100,200,300]), v=pick([36,45,54,72]), len=pick([150,200,240,300]); const time=(len+plat)/(v*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A train running at ${v} km/h crosses a platform ${plat} m long in ${time} seconds. Find the length of the train.`,
      `${len} m`, [`${len+20} m`,`${len-20} m`,`${len+50} m`],
      `Step 1: Speed in m/s = ${v} × 5/18 = ${fmt(v*5/18)} m/s. Step 2: Distance covered in ${time} seconds = ${fmt(v*5/18)} × ${time} = ${len+plat} m, which equals train length + platform length. Step 3: Train length = ${len+plat} − ${plat} = ${len} m. Therefore, the answer is ${len} m.`,
      'time-distance:train-length-from-platform','moderate'); },
  ()=>{ // stream speed from downstream/upstream times
    const boat=pick([10,12,15,20]), stream=pick([2,3,4,5]), d=pick([30,40,60]); const tDown=d/(boat+stream), tUp=d/(boat-stream); if(!Number.isInteger(tDown)||!Number.isInteger(tUp)) return null;
    return buildQ(Q,'Time & Distance',
      `A boat takes ${tDown} hours to travel ${d} km downstream and ${tUp} hours to travel the same distance upstream. Find the speed of the stream.`,
      `${stream} km/h`, [`${stream+1} km/h`,`${stream-1} km/h`,`${stream+2} km/h`],
      `Step 1: Downstream speed = ${d} ÷ ${tDown} = ${boat+stream} km/h. Step 2: Upstream speed = ${d} ÷ ${tUp} = ${boat-stream} km/h. Step 3: Stream speed = (${boat+stream} − ${boat-stream}) ÷ 2 = ${stream} km/h. Therefore, the answer is ${stream} km/h.`,
      'time-distance:stream-from-times','moderate'); },
  ()=>{ // train speed from platform crossing
    const len=pick([150,200,240,300]), plat=pick([100,200,300]), v=pick([36,45,54,72]); const time=(len+plat)/(v*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A train ${len} m long crosses a platform ${plat} m long in ${time} seconds. Find the speed of the train in km/h.`,
      `${v} km/h`, [`${v+9} km/h`,`${v-9} km/h`,`${v+18} km/h`],
      `Step 1: Total distance covered = ${len} + ${plat} = ${len+plat} m in ${time} seconds. Step 2: Speed = ${len+plat} ÷ ${time} = ${fmt((len+plat)/time)} m/s. Step 3: Speed in km/h = ${fmt((len+plat)/time)} × 18/5 = ${v} km/h. Therefore, the answer is ${v} km/h.`,
      'time-distance:train-speed-from-platform','moderate'); },
  ()=>{ // distance between two cars moving opposite
    const v1=pick([40,50,60]), v2=pick([30,40,50]), time=pick([2,3,4]); const d=(v1+v2)*time;
    return buildQ(Q,'Time & Distance',
      `Two cars start from the same point and move in opposite directions at ${v1} km/h and ${v2} km/h. What is the distance between them after ${time} hours?`,
      `${d} km`, [`${d+20} km`,`${d-20} km`,`${d+40} km`],
      `Step 1: In opposite directions, relative speed = ${v1} + ${v2} = ${v1+v2} km/h. Step 2: Distance between them after ${time} hours = ${v1+v2} × ${time}. Step 3: Distance = ${d} km. Therefore, the answer is ${d} km.`,
      'time-distance:opposite-distance-after-time','easy'); },
  ()=>{ // walking speed increase saves time: find distance
    const v1=pick([4,5,6]), v2=pick([6,8,10]); if(v2<=v1) return null; const save=pick([1,2]); const d=save/(1/v1-1/v2); if(!Number.isInteger(d)) return null;
    return buildQ(Q,'Time & Distance',
      `A man walks to his office at ${v1} km/h. If he walks at ${v2} km/h instead, he reaches ${save} hour${save>1?'s':''} earlier. Find the distance to his office.`,
      `${d} km`, [`${d+2} km`,`${d-2} km`,`${d+5} km`],
      `Step 1: Let the distance be D. Time at ${v1} km/h = D/${v1} and time at ${v2} km/h = D/${v2}. Step 2: Difference = D × (1/${v1} − 1/${v2}) = ${save}. Step 3: D = ${save} ÷ (1/${v1} − 1/${v2}) = ${d} km. Therefore, the answer is ${d} km.`,
      'time-distance:walk-faster-distance','difficult'); },
  ()=>{ // boat downstream distance
    const boat=pick([8,10,12,15]), stream=pick([2,3,4]), time=pick([2,3,4]); const d=(boat+stream)*time;
    return buildQ(Q,'Time & Distance',
      `A boat whose speed in still water is ${boat} km/h travels downstream for ${time} hours. If the stream flows at ${stream} km/h, how much distance does it cover?`,
      `${d} km`, [`${d+10} km`,`${d-10} km`,`${d+20} km`],
      `Step 1: Downstream speed = ${boat} + ${stream} = ${boat+stream} km/h. Step 2: Distance = Speed × Time = ${boat+stream} × ${time}. Step 3: Distance = ${d} km. Therefore, the answer is ${d} km.`,
      'time-distance:boat-downstream-distance','easy'); },
  ()=>{ // two trains opposite: length of one train
    const l1=pick([120,150,180,200]), l2=pick([100,150,200,250]), v1=pick([36,45,54]), v2=pick([36,54,72]); const time=(l1+l2)/((v1+v2)*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `Two trains running in opposite directions at ${v1} km/h and ${v2} km/h cross each other in ${time} seconds. If one train is ${l1} m long, find the length of the other train.`,
      `${l2} m`, [`${l2+20} m`,`${l2-20} m`,`${l2+50} m`],
      `Step 1: Relative speed = ${v1} + ${v2} = ${v1+v2} km/h = ${fmt((v1+v2)*5/18)} m/s. Step 2: Total length = ${fmt((v1+v2)*5/18)} × ${time} = ${l1+l2} m. Step 3: Length of the other train = ${l1+l2} − ${l1} = ${l2} m. Therefore, the answer is ${l2} m.`,
      'time-distance:two-trains-find-length','moderate'); },
  ()=>{ // late/early: usual time
    const v1=pick([30,40]), late=pick([10,20]), v2=pick([50,60]), early=pick([10,20]); const d=(late+early)/60/(1/v1-1/v2); if(!Number.isInteger(d)) return null; const usual=d/v1-late/60;
    return buildQ(Q,'Time & Distance',
      `A man travelling at ${v1} km/h reaches his destination ${late} minutes late. Travelling at ${v2} km/h, he reaches ${early} minutes early. Find the usual time taken for the journey.`,
      `${fmt(usual)} hours`, [`${fmt(usual+0.5)} hours`,`${fmt(usual-0.5)} hours`,`${fmt(usual+1)} hours`],
      `Step 1: Distance = (${late} + ${early})/60 ÷ (1/${v1} − 1/${v2}) = ${d} km. Step 2: Time at ${v1} km/h = ${d} ÷ ${v1} = ${fmt(d/v1)} hours, which is ${late} minutes more than the usual time. Step 3: Usual time = ${fmt(d/v1)} − ${late}/60 = ${fmt(usual)} hours. Therefore, the answer is ${fmt(usual)} hours.`,
      'time-distance:late-early-usual-time','difficult'); },
  ()=>{ // train crosses man same direction: train length
    const len=pick([150,180,200,240,300]), v=pick([36,45,54,72]), u=pick([4,6,9]); const time=len/((v-u)*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A train running at ${v} km/h crosses a man walking at ${u} km/h in the same direction in ${time} seconds. Find the length of the train.`,
      `${len} m`, [`${len+20} m`,`${len-20} m`,`${len+50} m`],
      `Step 1: Relative speed = ${v} − ${u} = ${v-u} km/h = ${fmt((v-u)*5/18)} m/s. Step 2: Train length = Relative speed × Time = ${fmt((v-u)*5/18)} × ${time}. Step 3: Length of the train = ${len} m. Therefore, the answer is ${len} m.`,
      'time-distance:train-length-from-man','moderate'); },
  ()=>{ // distance between trains same direction after time
    const v1=pick([60,70,80]), v2=pick([40,50]); const time=pick([2,3,4]); const d=(v1-v2)*time;
    return buildQ(Q,'Time & Distance',
      `Two trains start from the same station at the same time in the same direction at ${v1} km/h and ${v2} km/h. What is the distance between them after ${time} hours?`,
      `${d} km`, [`${d+10} km`,`${d-10} km`,`${d+20} km`],
      `Step 1: In the same direction, relative speed = ${v1} − ${v2} = ${v1-v2} km/h. Step 2: Distance between them after ${time} hours = ${v1-v2} × ${time}. Step 3: Distance = ${d} km. Therefore, the answer is ${d} km.`,
      'time-distance:same-direction-distance-after-time','easy'); },
  ()=>{ // train speed from pole crossing
    const len=pick([150,200,240,300]), v=pick([36,45,54,72]); const time=len/(v*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A train ${len} m long crosses a pole in ${time} seconds. Find the speed of the train in km/h.`,
      `${v} km/h`, [`${v+9} km/h`,`${v-9} km/h`,`${v+18} km/h`],
      `Step 1: Speed = Length ÷ Time = ${len} ÷ ${time} = ${fmt(len/time)} m/s. Step 2: Convert m/s to km/h by multiplying by 18/5. Step 3: Speed = ${fmt(len/time)} × 18/5 = ${v} km/h. Therefore, the answer is ${v} km/h.`,
      'time-distance:train-speed-from-pole','easy'); },
  ()=>{ // distance between stations from meeting time
    const v1=pick([40,50,60]), v2=pick([30,40,50]), time=pick([2,3,4]); const d=(v1+v2)*time;
    return buildQ(Q,'Time & Distance',
      `Two trains travelling towards each other at ${v1} km/h and ${v2} km/h meet after ${time} hours. Find the distance between the two stations.`,
      `${d} km`, [`${d+20} km`,`${d-20} km`,`${d+40} km`],
      `Step 1: Relative speed = ${v1} + ${v2} = ${v1+v2} km/h. Step 2: Distance between stations = Relative speed × Time = ${v1+v2} × ${time}. Step 3: Distance = ${d} km. Therefore, the answer is ${d} km.`,
      'time-distance:stations-distance-from-meeting','easy'); },
  ()=>{ // boat upstream distance
    const boat=pick([10,12,15,20]), stream=pick([2,3,4,5]), time=pick([2,3,4]); const d=(boat-stream)*time;
    return buildQ(Q,'Time & Distance',
      `A boat whose speed in still water is ${boat} km/h travels upstream for ${time} hours. If the stream flows at ${stream} km/h, how much distance does it cover?`,
      `${d} km`, [`${d+10} km`,`${d-10} km`,`${d+20} km`],
      `Step 1: Upstream speed = ${boat} − ${stream} = ${boat-stream} km/h. Step 2: Distance = Speed × Time = ${boat-stream} × ${time}. Step 3: Distance = ${d} km. Therefore, the answer is ${d} km.`,
      'time-distance:boat-upstream-distance','easy'); },
  ()=>{ // boat speed from downstream/upstream times
    const boat=pick([10,12,15,20]), stream=pick([2,3,4,5]), d=pick([30,40,60]); const tDown=d/(boat+stream), tUp=d/(boat-stream); if(!Number.isInteger(tDown)||!Number.isInteger(tUp)) return null;
    return buildQ(Q,'Time & Distance',
      `A boat takes ${tDown} hours to travel ${d} km downstream and ${tUp} hours to travel the same distance upstream. Find the speed of the boat in still water.`,
      `${boat} km/h`, [`${boat+2} km/h`,`${boat-2} km/h`,`${boat+4} km/h`],
      `Step 1: Downstream speed = ${d} ÷ ${tDown} = ${boat+stream} km/h. Step 2: Upstream speed = ${d} ÷ ${tUp} = ${boat-stream} km/h. Step 3: Boat speed = (${boat+stream} + ${boat-stream}) ÷ 2 = ${boat} km/h. Therefore, the answer is ${boat} km/h.`,
      'time-distance:boat-from-times','moderate'); },
  ()=>{ // thief distance before caught
    const vt=pick([8,10,12]), vp=pick([14,16,18,20]); if(vp<=vt) return null; const gapM=pick([100,200,300]); const timeH=(gapM/1000)/(vp-vt); const dist=vt*timeH; if(!Number.isInteger(dist*10)) return null;
    return buildQ(Q,'Time & Distance',
      `A thief runs at ${vt} km/h. A policeman starts chasing him from ${gapM} m behind at ${vp} km/h. How far will the thief run before he is caught?`,
      `${fmt(dist)} km`, [`${fmt(dist+0.5)} km`,`${fmt(dist-0.5)} km`,`${fmt(dist+1)} km`],
      `Step 1: Relative speed = ${vp} − ${vt} = ${vp-vt} km/h. Step 2: Time to catch up = ${fmt(gapM/1000)} ÷ ${vp-vt} = ${fmt(timeH)} hours. Step 3: Distance run by the thief = ${vt} × ${fmt(timeH)} = ${fmt(dist)} km. Therefore, the answer is ${fmt(dist)} km.`,
      'time-distance:thief-distance','difficult'); },
  ()=>{ // tunnel length from crossing time
    const len=pick([150,200,240,300]), tunnel=pick([200,300,400,500]), v=pick([36,45,54,72]); const time=(len+tunnel)/(v*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A train ${len} m long running at ${v} km/h crosses a tunnel in ${time} seconds. Find the length of the tunnel.`,
      `${tunnel} m`, [`${tunnel+50} m`,`${tunnel-50} m`,`${tunnel+100} m`],
      `Step 1: Speed in m/s = ${v} × 5/18 = ${fmt(v*5/18)} m/s. Step 2: Distance covered in ${time} seconds = ${fmt(v*5/18)} × ${time} = ${len+tunnel} m, which equals train length + tunnel length. Step 3: Tunnel length = ${len+tunnel} − ${len} = ${tunnel} m. Therefore, the answer is ${tunnel} m.`,
      'time-distance:tunnel-length','moderate'); },
  ()=>{ // meeting with delayed start
    const v1=pick([40,50,60]), v2=pick([30,40,50]), delay=1; const meetAfter=pick([2,3]); const d=v1*delay+(v1+v2)*meetAfter; const total=delay+meetAfter;
    return buildQ(Q,'Time & Distance',
      `Two trains start from stations ${d} km apart towards each other at ${v1} km/h and ${v2} km/h. The second train starts ${delay} hour after the first train. After how many hours from the start of the first train will they meet?`,
      `${total} hours`, [`${total+1} hours`,`${total-1} hours`,`${meetAfter} hours`],
      `Step 1: In the first ${delay} hour, the first train covers ${v1} × ${delay} = ${v1*delay} km, leaving ${d-v1*delay} km. Step 2: Relative speed = ${v1} + ${v2} = ${v1+v2} km/h, so they meet after ${d-v1*delay} ÷ ${v1+v2} = ${meetAfter} more hours. Step 3: Total time from the first train's start = ${delay} + ${meetAfter} = ${total} hours. Therefore, the answer is ${total} hours.`,
      'time-distance:meeting-delayed-start','difficult'); },
  ()=>{ // boat distance from downstream/upstream times
    const boat=pick([10,12,15,20]), stream=pick([2,3,4,5]), d=pick([30,40,60]); const tDown=d/(boat+stream), tUp=d/(boat-stream); if(!Number.isInteger(tDown)||!Number.isInteger(tUp)) return null;
    return buildQ(Q,'Time & Distance',
      `A boat whose speed in still water is ${boat} km/h takes ${tDown} hours to go downstream and ${tUp} hours to return upstream over the same distance. If the stream flows at ${stream} km/h, find the distance.`,
      `${d} km`, [`${d+10} km`,`${d-10} km`,`${d+20} km`],
      `Step 1: Downstream speed = ${boat} + ${stream} = ${boat+stream} km/h. Distance = ${boat+stream} × ${tDown} = ${d} km. Step 2: Check upstream: speed = ${boat} − ${stream} = ${boat-stream} km/h, distance = ${boat-stream} × ${tUp} = ${d} km. Step 3: Distance = ${d} km. Therefore, the answer is ${d} km.`,
      'time-distance:boat-distance-from-times','moderate'); },
  ()=>{ // train crosses two poles
    const v=pick([36,45,54,72]), gap=pick([100,200,300]), len=pick([150,200,240,300]); const time=(len+gap)/(v*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A train ${len} m long runs at ${v} km/h. How many seconds will it take to pass two poles ${gap} m apart, from the moment its front reaches the first pole until its rear leaves the second pole?`,
      `${time} seconds`, [`${time+5} seconds`,`${time-5} seconds`,`${time+10} seconds`],
      `Step 1: Total distance = train length + distance between poles = ${len} + ${gap} = ${len+gap} m. Step 2: Speed in m/s = ${v} × 5/18 = ${fmt(v*5/18)} m/s. Step 3: Time = ${len+gap} ÷ ${fmt(v*5/18)} = ${time} seconds. Therefore, the answer is ${time} seconds.`,
      'time-distance:train-two-poles','moderate'); },
  ()=>{ // speed ratio: find distance
    const ratio=pick([[3,2],[5,3],[4,3],[5,4]]), unit=pick([5,10]); const fast=ratio[0]*unit, slow=ratio[1]*unit; const diffH=pick([1,2]); const d=diffH/(1/slow-1/fast); if(!Number.isInteger(d)) return null;
    return buildQ(Q,'Time & Distance',
      `Two cars travel the same distance. The slower car takes ${diffH} hour${diffH>1?'s':''} more than the faster car. If the ratio of their speeds is ${ratio[0]} : ${ratio[1]} and the faster car travels at ${fast} km/h, find the distance.`,
      `${d} km`, [`${d+20} km`,`${d-20} km`,`${d+40} km`],
      `Step 1: Slower car's speed = ${fast} × ${ratio[1]}/${ratio[0]} = ${slow} km/h. Step 2: Time difference = D/${slow} − D/${fast} = ${diffH}. Step 3: D = ${diffH} ÷ (1/${slow} − 1/${fast}) = ${d} km. Therefore, the answer is ${d} km.`,
      'time-distance:speed-ratio-distance','difficult'); },
  ()=>{ // half distance at two speeds: total time
    const d=pick([60,90,120,180]), v1=pick([20,30,40]), v2=pick([30,40,60]); const total=(d/2)/v1+(d/2)/v2; if(!Number.isInteger(total)) return null;
    return buildQ(Q,'Time & Distance',
      `A man travels half of a ${d} km journey at ${v1} km/h and the remaining half at ${v2} km/h. Find the total time taken.`,
      `${total} hours`, [`${total+1} hours`,`${total-1} hours`,`${total+2} hours`],
      `Step 1: Time for the first half = ${d/2} ÷ ${v1} = ${fmt((d/2)/v1)} hours. Step 2: Time for the second half = ${d/2} ÷ ${v2} = ${fmt((d/2)/v2)} hours. Step 3: Total time = ${fmt((d/2)/v1)} + ${fmt((d/2)/v2)} = ${total} hours. Therefore, the answer is ${total} hours.`,
      'time-distance:half-distance-time','moderate'); },
  ()=>{ // platform length from pole and platform times
    const len=pick([150,200,240,300]), plat=pick([100,200,300,400]), v=pick([36,45,54,72]); const tPole=len/(v*5/18), tPlat=(len+plat)/(v*5/18); if(!Number.isInteger(tPole)||!Number.isInteger(tPlat)) return null;
    return buildQ(Q,'Time & Distance',
      `A train crosses a pole in ${tPole} seconds and a platform in ${tPlat} seconds at a speed of ${v} km/h. Find the length of the platform.`,
      `${plat} m`, [`${plat+50} m`,`${plat-50} m`,`${plat+100} m`],
      `Step 1: Speed in m/s = ${v} × 5/18 = ${fmt(v*5/18)} m/s. Train length = ${fmt(v*5/18)} × ${tPole} = ${len} m. Step 2: Train length + platform length = ${fmt(v*5/18)} × ${tPlat} = ${len+plat} m. Step 3: Platform length = ${len+plat} − ${len} = ${plat} m. Therefore, the answer is ${plat} m.`,
      'time-distance:platform-from-times','difficult'); },
  ()=>{ // faster train starts later: catch-up time
    const v1=pick([60,70,80]), v2=pick([40,50]); const delay=1; const catchAfter=pick([2,3,4]); const gap=v2*delay; const total=delay+catchAfter; const checkGap=(v1-v2)*catchAfter; if(checkGap!==gap) return null;
    return buildQ(Q,'Time & Distance',
      `A train travelling at ${v2} km/h leaves a station. One hour later, another train travelling at ${v1} km/h leaves the same station in the same direction. After how many hours from the first train's departure will the second train catch up?`,
      `${total} hours`, [`${total+1} hours`,`${total-1} hours`,`${catchAfter} hours`],
      `Step 1: In 1 hour, the first train covers ${v2} × 1 = ${gap} km. Step 2: Relative speed = ${v1} − ${v2} = ${v1-v2} km/h, so the second train closes the gap in ${gap} ÷ ${v1-v2} = ${catchAfter} hours. Step 3: Total time from the first train's departure = 1 + ${catchAfter} = ${total} hours. Therefore, the answer is ${total} hours.`,
      'time-distance:catch-up-delayed-start','difficult'); },
  ()=>{ // stream speed from boat speed and downstream journey
    const boat=pick([10,12,15,20]), stream=pick([2,3,4,5]), d=pick([30,40,60,72]); const time=d/(boat+stream); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A boat whose speed in still water is ${boat} km/h covers ${d} km downstream in ${time} hours. Find the speed of the stream.`,
      `${stream} km/h`, [`${stream+1} km/h`,`${stream-1} km/h`,`${stream+2} km/h`],
      `Step 1: Downstream speed = Distance ÷ Time = ${d} ÷ ${time} = ${boat+stream} km/h. Step 2: Stream speed = Downstream speed − Boat speed = ${boat+stream} − ${boat}. Step 3: Stream speed = ${stream} km/h. Therefore, the answer is ${stream} km/h.`,
      'time-distance:stream-from-downstream','easy'); },
  ()=>{ // platform length from train length, speed, time
    const len=pick([150,200,240,300]), plat=pick([100,200,300,400]), v=pick([36,45,54,72]); const time=(len+plat)/(v*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A train ${len} m long running at ${v} km/h crosses a platform in ${time} seconds. Find the length of the platform.`,
      `${plat} m`, [`${plat+50} m`,`${plat-50} m`,`${plat+100} m`],
      `Step 1: Speed in m/s = ${v} × 5/18 = ${fmt(v*5/18)} m/s. Step 2: Distance covered in ${time} seconds = ${fmt(v*5/18)} × ${time} = ${len+plat} m. Step 3: Platform length = ${len+plat} − ${len} = ${plat} m. Therefore, the answer is ${plat} m.`,
      'time-distance:platform-from-length-time','moderate'); },
  ()=>{ // speed of second train from crossing
    const l1=pick([120,150,180,200]), l2=pick([100,150,200,250]), v1=pick([36,45,54]), v2=pick([36,54,72]); const time=(l1+l2)/((v1+v2)*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `Two trains ${l1} m and ${l2} m long running in opposite directions cross each other in ${time} seconds. If one train runs at ${v1} km/h, find the speed of the other train.`,
      `${v2} km/h`, [`${v2+9} km/h`,`${v2-9} km/h`,`${v2+18} km/h`],
      `Step 1: Relative speed = (${l1} + ${l2}) ÷ ${time} = ${fmt((l1+l2)/time)} m/s = ${fmt((l1+l2)/time*18/5)} km/h. Step 2: Relative speed = ${v1} + Speed of other train. Step 3: Speed of the other train = ${fmt((l1+l2)/time*18/5)} − ${v1} = ${v2} km/h. Therefore, the answer is ${v2} km/h.`,
      'time-distance:second-train-speed','moderate'); },
  ()=>{ // upstream time from downstream time
    const boat=pick([10,12,15,20]), stream=pick([2,3,4,5]), d=pick([30,40,60]); const tDown=d/(boat+stream), tUp=d/(boat-stream); if(!Number.isInteger(tDown)||!Number.isInteger(tUp)) return null;
    return buildQ(Q,'Time & Distance',
      `A boat whose speed in still water is ${boat} km/h takes ${tDown} hours to travel ${d} km downstream. If the stream flows at ${stream} km/h, how many hours will it take to return upstream?`,
      `${tUp} hours`, [`${tUp+1} hours`,`${tUp-1} hours`,`${tUp+2} hours`],
      `Step 1: Upstream speed = ${boat} − ${stream} = ${boat-stream} km/h. Step 2: Upstream time = Distance ÷ Speed = ${d} ÷ ${boat-stream}. Step 3: Upstream time = ${tUp} hours. Therefore, the answer is ${tUp} hours.`,
      'time-distance:upstream-time-from-downstream','easy'); },
  ()=>{ // total distance from average speed and times
    const v1=pick([30,40,60]), t1=pick([2,3]), v2=pick([20,40,50]), t2=pick([2,4]); const d=v1*t1+v2*t2;
    return buildQ(Q,'Time & Distance',
      `A man travels at ${v1} km/h for ${t1} hours and then at ${v2} km/h for ${t2} hours. Find the total distance travelled.`,
      `${d} km`, [`${d+20} km`,`${d-20} km`,`${d+40} km`],
      `Step 1: Distance in the first part = ${v1} × ${t1} = ${v1*t1} km. Step 2: Distance in the second part = ${v2} × ${t2} = ${v2*t2} km. Step 3: Total distance = ${v1*t1} + ${v2*t2} = ${d} km. Therefore, the answer is ${d} km.`,
      'time-distance:total-distance-two-parts','easy'); },
  ()=>{ // man speed from train crossing opposite
    const len=pick([150,200,240,300]), v=pick([36,45,54,72]), u=pick([4,6,9]); const time=len/((v+u)*5/18); if(!Number.isInteger(time)) return null;
    return buildQ(Q,'Time & Distance',
      `A train ${len} m long running at ${v} km/h crosses a man walking in the opposite direction in ${time} seconds. Find the speed of the man.`,
      `${u} km/h`, [`${u+2} km/h`,`${u-2} km/h`,`${u+4} km/h`],
      `Step 1: Relative speed = ${len} ÷ ${time} = ${fmt(len/time)} m/s = ${fmt(len/time*18/5)} km/h. Step 2: Relative speed = Train speed + Man's speed = ${v} + Man's speed. Step 3: Man's speed = ${fmt(len/time*18/5)} − ${v} = ${u} km/h. Therefore, the answer is ${u} km/h.`,
      'time-distance:man-speed-from-crossing','moderate'); },
  ()=>{ // time to be X km apart same direction
    const v1=pick([60,70,80]), v2=pick([40,50]); const time=pick([2,3,4]); const d=(v1-v2)*time;
    return buildQ(Q,'Time & Distance',
      `Two trains start from the same station at the same time in the same direction at ${v1} km/h and ${v2} km/h. After how many hours will they be ${d} km apart?`,
      `${time} hours`, [`${time+1} hours`,`${time-1} hours`,`${time+2} hours`],
      `Step 1: Relative speed = ${v1} − ${v2} = ${v1-v2} km/h. Step 2: Time to be ${d} km apart = ${d} ÷ ${v1-v2}. Step 3: Time = ${time} hours. Therefore, the answer is ${time} hours.`,
      'time-distance:time-to-be-apart','easy'); },
  ()=>{ // usual speed from late/early
    const v1=pick([30,40]), late=pick([10,20]), v2=pick([50,60]), early=pick([10,20]); const d=(late+early)/60/(1/v1-1/v2); if(!Number.isInteger(d)) return null; const usualTime=d/v1-late/60; const usualSpeed=d/usualTime; if(!Number.isInteger(usualSpeed)) return null;
    return buildQ(Q,'Time & Distance',
      `A man travelling at ${v1} km/h reaches his destination ${late} minutes late. Travelling at ${v2} km/h, he reaches ${early} minutes early. Find his usual speed.`,
      `${usualSpeed} km/h`, [`${usualSpeed+5} km/h`,`${usualSpeed-5} km/h`,`${usualSpeed+10} km/h`],
      `Step 1: Distance = (${late} + ${early})/60 ÷ (1/${v1} − 1/${v2}) = ${d} km. Step 2: Usual time = ${d} ÷ ${v1} − ${late}/60 = ${fmt(usualTime)} hours. Step 3: Usual speed = ${d} ÷ ${fmt(usualTime)} = ${usualSpeed} km/h. Therefore, the answer is ${usualSpeed} km/h.`,
      'time-distance:late-early-usual-speed','difficult'); },
  ()=>{ // meeting time given distance from A
    const v1=pick([40,50,60]), v2=pick([30,40,50]); const time=pick([2,3,4]); const fromA=v1*time; const d=(v1+v2)*time;
    return buildQ(Q,'Time & Distance',
      `Two trains start from stations A and B, ${d} km apart, and travel towards each other at ${v1} km/h and ${v2} km/h. They meet at a point ${fromA} km from station A. After how many hours do they meet?`,
      `${time} hours`, [`${time+1} hours`,`${time-1} hours`,`${time+2} hours`],
      `Step 1: The train from A covers ${fromA} km at ${v1} km/h. Step 2: Time = Distance ÷ Speed = ${fromA} ÷ ${v1}. Step 3: Time = ${time} hours. Therefore, the answer is ${time} hours.`,
      'time-distance:meeting-time-from-distance-a','easy'); },
];

/* ================= Coding-Decoding ================= */
const WORDS=['BANK','TRAIN','SCHOOL','MARKET','RIVER','GARDEN','PLANET','SILVER','ORANGE','TEMPLE','VILLAGE','HARVEST','JOURNEY','CAPTAIN','LIBRARY','FESTIVAL','MORNING','PICTURE','SCIENCE','HISTORY','WEATHER','CAPITAL','GENERAL','NATURE','BRIDGE','CASTLE','DESERT','FOREST','ISLAND','JUNGLE','KITTEN','LADDER','MIRROR','NEEDLE','OCEAN','PENCIL','QUEEN','ROCKET','SADDLE','TIGER','UMPIRE','VALLEY','WINDOW','YELLOW','ZEBRA'];
function shiftWord(w,k){ return [...w].map(c=>String.fromCharCode(65+((c.charCodeAt(0)-65+k)%26+26)%26)).join(''); }
function oppositeWord(w){ return [...w].map(c=>String.fromCharCode(90-(c.charCodeAt(0)-65))).join(''); }
function codeDistractors(ans, word, k){
  const cands=[shiftWord(word,k), shiftWord(word,-k), oppositeWord(word), [...word].reverse().join(''), shiftWord([...word].reverse().join(''),k), shiftWord(ans,1), shiftWord(ans,-1), word];
  return shuffle([...new Set(cands.filter(c=>c!==ans && c.length===ans.length))]).slice(0,3);
}
const codingFamilies = [
  ()=>{ const w=pick(WORDS), k=ri(2,7); const ans=shiftWord(w,k);
    return buildQ(R,'Coding-Decoding',`In a code language, each letter of a word is shifted ${k} places forward in the alphabet. What is the code for ${w}?`, ans, codeDistractors(ans,w,k),
      `Step 1: Shift every letter of ${w} forward by ${k} places. Step 2: ${[...w].map(c=>c+'→'+shiftWord(c,k)).join(', ')}. Step 3: Joining the shifted letters gives ${ans}. Therefore, the answer is ${ans}.`,
      `coding:shift-forward-${k}:${w}`,'easy'); },
  ()=>{ const w=pick(WORDS), k=ri(2,7); const ans=shiftWord(w,-k);
    return buildQ(R,'Coding-Decoding',`In a code language, each letter of a word is shifted ${k} places backward in the alphabet. What is the code for ${w}?`, ans, codeDistractors(ans,w,k),
      `Step 1: Shift every letter of ${w} backward by ${k} places. Step 2: ${[...w].map(c=>c+'→'+shiftWord(c,-k)).join(', ')}. Step 3: Joining the shifted letters gives ${ans}. Therefore, the answer is ${ans}.`,
      `coding:shift-backward-${k}:${w}`,'easy'); },
  ()=>{ const w=pick(WORDS); const ans=oppositeWord(w);
    return buildQ(R,'Coding-Decoding',`In a code language, each letter is replaced by its opposite letter in the alphabet (A becomes Z, B becomes Y, and so on). What is the code for ${w}?`, ans, codeDistractors(ans,w,3),
      `Step 1: Replace each letter by its opposite: A↔Z, B↔Y, C↔X and so on. Step 2: ${[...w].map(c=>c+'→'+oppositeWord(c)).join(', ')}. Step 3: Joining the new letters gives ${ans}. Therefore, the answer is ${ans}.`,
      `coding:opposite-letters:${w}`,'moderate'); },
  ()=>{ const w=pick(WORDS), k=ri(2,6); const code=shiftWord(w,k);
    return buildQ(R,'Coding-Decoding',`In a code language, each letter of a word is shifted ${k} places forward in the alphabet. Decode the code ${code} to find the original word.`, w, codeDistractors(w,code,k),
      `Step 1: To decode, shift every letter of ${code} backward by ${k} places. Step 2: ${[...code].map(c=>c+'→'+shiftWord(c,-k)).join(', ')}. Step 3: The original word is ${w}. Therefore, the answer is ${w}.`,
      `coding:decode-shift-${k}:${w}`,'moderate'); },
  ()=>{ const w=pick(WORDS); const ans=[...w].reverse().join('');
    return buildQ(R,'Coding-Decoding',`In a code language, the letters of a word are reversed to form its code. What is the code for ${w}?`, ans, codeDistractors(ans,w,2),
      `Step 1: Write the letters of ${w} in reverse order. Step 2: The last letter comes first: ${[...w].reverse().join('-')}. Step 3: The code is ${ans}. Therefore, the answer is ${ans}.`,
      `coding:reverse-word:${w}`,'easy'); },
  ()=>{ const w=pick(WORDS.filter(x=>x.length>=5)), k=ri(1,4); const swapped=w[w.length-1]+w.slice(1,-1)+w[0]; const ans=shiftWord(swapped,k);
    return buildQ(R,'Coding-Decoding',`In a code language, the first and last letters of a word are interchanged and each letter is shifted ${k} places forward. What is the code for ${w}?`, ans, codeDistractors(ans,w,k),
      `Step 1: Interchange the first and last letters of ${w}: ${swapped}. Step 2: Shift each letter forward by ${k}: ${[...swapped].map(c=>c+'→'+shiftWord(c,k)).join(', ')}. Step 3: The code is ${ans}. Therefore, the answer is ${ans}.`,
      `coding:swap-ends-shift-${k}:${w}`,'difficult'); },
  ()=>{ const w=pick(WORDS), a=ri(1,3), b=ri(1,3); const ans=[...w].map((c,i)=>shiftWord(c,i%2===0?a:-b)).join('');
    return buildQ(R,'Coding-Decoding',`In a code language, alternate letters are shifted ${a} places forward and ${b} places backward, starting with a forward shift. What is the code for ${w}?`, ans, codeDistractors(ans,w,a),
      `Step 1: Shift the 1st, 3rd, 5th letters forward by ${a} and the 2nd, 4th letters backward by ${b}. Step 2: ${[...w].map((c,i)=>c+'→'+shiftWord(c,i%2===0?a:-b)).join(', ')}. Step 3: The code is ${ans}. Therefore, the answer is ${ans}.`,
      `coding:alternate-shift-${a}-${b}:${w}`,'difficult'); },
  ()=>{ const w=pick(WORDS.filter(x=>/[AEIOU]/.test(x))); const vf=ri(1,3), cb=ri(1,3); const ans=[...w].map(c=>'AEIOU'.includes(c)?shiftWord(c,vf):shiftWord(c,-cb)).join('');
    return buildQ(R,'Coding-Decoding',`In a code language, vowels are shifted ${vf} places forward and consonants ${cb} places backward. What is the code for ${w}?`, ans, codeDistractors(ans,w,vf),
      `Step 1: Identify vowels and consonants in ${w}. Step 2: Shift vowels forward by ${vf} and consonants backward by ${cb}: ${[...w].map(c=>c+'→'+('AEIOU'.includes(c)?shiftWord(c,vf):shiftWord(c,-cb))).join(', ')}. Step 3: The code is ${ans}. Therefore, the answer is ${ans}.`,
      `coding:vowel-consonant-${vf}-${cb}:${w}`,'difficult'); },
  ()=>{ const w=pick(WORDS.filter(x=>x.length<=6)); const sum=[...w].reduce((a,c)=>a+(c.charCodeAt(0)-64),0);
    return buildQ(R,'Coding-Decoding',`Letters are replaced by their positions in the alphabet (A=1, B=2, and so on). Find the sum of the letter positions for the word ${w}.`, fmt(sum), numOptions(sum,[w.length,-w.length,5,-5]).slice(1),
      `Step 1: Positions: ${[...w].map(c=>c+'='+(c.charCodeAt(0)-64)).join(', ')}. Step 2: Add all positions: ${[...w].map(c=>c.charCodeAt(0)-64).join(' + ')}. Step 3: Sum = ${sum}. Therefore, the answer is ${sum}.`,
      `coding:position-sum:${w}`,'moderate'); },
  ()=>{ // word-coding sentences
    const pool=[['sky','ka'],['blue','lo'],['deep','mi'],['river','su'],['flows','ta'],['fast','re'],['green','nu'],['field','po']];
    const chosen=shuffle(pool).slice(0,6); const map=Object.fromEntries(chosen);
    const words=chosen.map(c=>c[0]);
    const sentences=[ [words[0],words[1],words[2]], [words[1],words[3],words[4]], [words[2],words[4],words[5]] ];
    const target=words[1];
    const stem = sentences.map(s=>`'${s.join(' ')}' is coded as '${s.map(w=>map[w]).join(' ')}'`).join('. ')+`. What is the code for '${target}'?`;
    const distractors=shuffle(chosen.map(c=>c[1]).filter(c=>c!==map[target])).slice(0,3);
    return buildQ(R,'Coding-Decoding',stem, map[target], distractors,
      `Step 1: The word '${target}' appears in the first and second sentences, so its code must appear in both codes. Step 2: The common code in those two sentences is '${map[target]}'. Step 3: No other code is common to both sentences, so '${target}' is coded as '${map[target]}'. Therefore, the answer is ${map[target]}.`,
      `coding:word-sentences-${target}`,'difficult'); },
];
/* ================= Direction Sense ================= */
const DIRS8=['North','North-East','East','South-East','South','South-West','West','North-West'];
function dirName(dx,dy){ if(dx===0&&dy===0) return 'At the starting point'; if(dx===0) return dy>0?'North':'South'; if(dy===0) return dx>0?'East':'West'; return (dy>0?'North':'South')+'-'+(dx>0?'East':'West'); }
const directionFamilies = [
  ()=>{ const legs=shuffle([['north',ri(3,12)],['east',ri(3,12)],['south',ri(1,6)],['west',ri(1,6)]]).slice(0,4);
    let x=0,y=0; for(const [d,v] of legs){ if(d==='north')y+=v; if(d==='south')y-=v; if(d==='east')x+=v; if(d==='west')x-=v; }
    if(x===0||y===0) throw new Error('retry'); const dist=Math.hypot(x,y); const ans=dirName(x,y)+', '+fmt(dist)+' km';
    const wrongDir=pick(DIRS8.filter(d=>d!==dirName(x,y)));
    return buildQ(R,'Direction Sense',`A delivery boy starts from his office and walks ${legs.map(([d,v])=>v+' km '+d).join(', then ')}. How far is he from his office, and in which direction?`, ans, [dirName(x,y)+', '+fmt(dist+2)+' km', wrongDir+', '+fmt(dist)+' km', dirName(-x,-y)+', '+fmt(dist)+' km'],
      `Step 1: Net east-west movement = ${x} km towards the ${x>0?'east':'west'}. Step 2: Net north-south movement = ${y} km towards the ${y>0?'north':'south'}, so the direction is ${dirName(x,y)}. Step 3: Distance = √(${x}² + ${y}²) = ${fmt(dist)} km. Therefore, the answer is ${ans}.`,
      `direction:net-displacement-${legs.map(l=>l[0][0]).join('')}`,'moderate'); },
  ()=>{ const legs=shuffle([['north',ri(4,10)],['east',ri(3,9)],['south',ri(1,5)],['west',ri(1,5)]]); let x=0,y=0; for(const [d,v] of legs){ if(d==='north')y+=v; if(d==='south')y-=v; if(d==='east')x+=v; if(d==='west')x-=v; }
    if(x===0||y===0) throw new Error('retry'); const dist=Math.hypot(x,y); const ans=dirName(-x,-y)+', '+fmt(dist)+' km';
    return buildQ(R,'Direction Sense',`A person walks ${legs.map(([d,v])=>v+' km '+d).join(', ')}. In which direction and how far must the person walk to return to the starting point?`, ans, [dirName(x,y)+', '+fmt(dist)+' km', dirName(-x,-y)+', '+fmt(dist+3)+' km', dirName(-y,-x)+', '+fmt(dist)+' km'],
      `Step 1: The person is ${fmt(dist)} km away from the start, towards the ${dirName(x,y)} (net ${Math.abs(x)} km ${x>0?'east':'west'} and ${Math.abs(y)} km ${y>0?'north':'south'}). Step 2: To return, the person must walk the same distance in exactly the opposite direction. Step 3: The return direction is ${dirName(-x,-y)} and the distance is ${fmt(dist)} km. Therefore, the answer is ${ans}.`,
      `direction:return-to-start-${legs.map(l=>l[0][0]).join('')}`,'difficult'); },
  ()=>{ const start=pick([0,2,4,6]); const turns=[pick(['right','left']),pick(['right','left'])]; const d1=ri(3,9), d2=ri(3,9), d3=ri(2,8);
    let facing=start; const vec=[[0,1],[1,1],[1,0],[1,-1],[0,-1],[-1,-1],[-1,0],[-1,1]]; let x=0,y=0;
    x+=vec[facing][0]*d1; y+=vec[facing][1]*d1; facing=(facing+(turns[0]==='right'?2:6))%8; x+=vec[facing][0]*d2; y+=vec[facing][1]*d2; facing=(facing+(turns[1]==='right'?2:6))%8; x+=vec[facing][0]*d3; y+=vec[facing][1]*d3;
    const ans=DIRS8[facing];
    return buildQ(R,'Direction Sense',`A person is facing ${DIRS8[start].toLowerCase()}. The person walks ${d1} km straight, turns ${turns[0]}, walks ${d2} km straight, turns ${turns[1]} and walks ${d3} km straight. In which direction is the person facing now?`, ans, shuffle(DIRS8.filter(d=>d!==ans)).slice(0,3),
      `Step 1: Starting facing ${DIRS8[start]}, a ${turns[0]} turn makes the person face ${DIRS8[(start+(turns[0]==='right'?2:6))%8]}. Step 2: A further ${turns[1]} turn changes the facing direction by 90 degrees again. Step 3: The person now faces ${ans}. Therefore, the answer is ${ans}.`,
      `direction:turns-facing-${DIRS8[start]}-${turns.join('-')}`,'moderate'); },
  ()=>{ const start=pick([0,2]); const turn=pick(['right','left']); const d1=ri(4,10), d2=ri(3,9);
    let facing=start; const vec=[[0,1],[1,1],[1,0],[1,-1],[0,-1],[-1,-1],[-1,0],[-1,1]]; let x=vec[facing][0]*d1, y=vec[facing][1]*d1; facing=(facing+(turn==='right'?2:6))%8; x+=vec[facing][0]*d2; y+=vec[facing][1]*d2;
    const dist=Math.hypot(x,y); const ans=fmt(dist)+' km';
    return buildQ(R,'Direction Sense',`A person facing ${DIRS8[start].toLowerCase()} walks ${d1} km straight, turns ${turn} and walks ${d2} km straight. Find the shortest distance from the starting point.`, ans, numOptions(dist,[1,-1,2,-2],v=>fmt(v)+' km').slice(1),
      `Step 1: The two walks are perpendicular: ${d1} km in one direction and ${d2} km at right angles to it. Step 2: By Pythagoras' theorem, distance = √(${d1}² + ${d2}²) = √${d1*d1+d2*d2}. Step 3: Shortest distance = ${fmt(dist)} km. Therefore, the answer is ${ans}.`,
      `direction:turns-distance-${DIRS8[start]}-${turn}`,'moderate'); },
  ()=>{ const morning=rng()<0.5; const facing=pick(['North','South','East','West']); const shadowDir=morning?'West':'East';
    const rel=((DIRS8.indexOf(shadowDir)-DIRS8.indexOf(facing))%8+8)%8; const ans=rel===2?'Right':rel===6?'Left':rel===0?'In front':'Behind';
    return buildQ(R,'Direction Sense',`In the ${morning?'morning':'evening'}, a person is facing ${facing.toLowerCase()}. On which side of the person does the shadow fall?`, ans, ['Left','Right','In front','Behind'].filter(o=>o!==ans),
      `Step 1: In the ${morning?'morning the sun rises in the east, so shadows fall towards the west':'evening the sun sets in the west, so shadows fall towards the east'}. Step 2: The person faces ${facing}, and the shadow points ${shadowDir}. Step 3: ${shadowDir} is on the ${ans.toLowerCase()} side of a person facing ${facing}. Therefore, the answer is ${ans}.`,
      `direction:shadow-side-${morning?'morning':'evening'}-${facing}`,'difficult'); },
  ()=>{ const morning=rng()<0.5; const side=pick(['left','right']); const shadowDir=morning?'West':'East'; const idx=DIRS8.indexOf(shadowDir); const facing=DIRS8[side==='left'?(idx+2)%8:(idx+6)%8];
    return buildQ(R,'Direction Sense',`In the ${morning?'morning':'evening'}, the shadow of a person falls to the person's ${side}. In which direction is the person facing now?`, facing, shuffle(DIRS8.filter(d=>d!==facing)).slice(0,3),
      `Step 1: In the ${morning?'morning':'evening'}, shadows point towards the ${shadowDir.toLowerCase()}. Step 2: The shadow is on the person's ${side}, so the person's ${side} hand points ${shadowDir.toLowerCase()}. Step 3: A person whose ${side} side points ${shadowDir.toLowerCase()} is facing ${facing}. Therefore, the answer is ${facing}.`,
      `direction:shadow-find-facing-${morning?'morning':'evening'}-${side}`,'difficult'); },
  ()=>{ const rot=pick([1,2,3]); const names=['north','east','south','west']; const map={}; names.forEach((n,i)=>map[n]=names[(i+rot)%4]); const walk=pick(names); const actual=names.find(d=>map[d]===walk); const ans=actual[0].toUpperCase()+actual.slice(1);
    return buildQ(R,'Direction Sense',`In a code language, north is called ${map.north}, east is called ${map.east}, south is called ${map.south} and west is called ${map.west}. A person follows the coded direction "${walk}". In which direction does the person actually walk?`, ans, shuffle(['North','South','East','West'].filter(d=>d!==ans)).slice(0,3),
      `Step 1: In the code language, the direction called "${walk}" is the actual ${ans.toLowerCase()}. Step 2: Read the mapping in reverse: "${ans.toLowerCase()}" is renamed "${walk}". Step 3: So the person actually walks towards the ${ans.toLowerCase()}. Therefore, the answer is ${ans}.`,
      `direction:coded-directions-rot${rot}-${walk}`,'moderate'); },
  ()=>{ const vec={north:[0,1],south:[0,-1],east:[1,0],west:[-1,0]};
    const aDirs=shuffle(['north','east','south','west']).slice(0,2), bDirs=shuffle(['north','east','south','west']).slice(0,2);
    const aLegs=aDirs.map(d=>[d,ri(2,9)]), bLegs=bDirs.map(d=>[d,ri(2,9)]);
    const posA=[0,0], posB=[0,0];
    for(const [d,v] of aLegs){ posA[0]+=vec[d][0]*v; posA[1]+=vec[d][1]*v; }
    for(const [d,v] of bLegs){ posB[0]+=vec[d][0]*v; posB[1]+=vec[d][1]*v; }
    const dx=posB[0]-posA[0], dy=posB[1]-posA[1]; if(dx===0&&dy===0) throw new Error('retry');
    const ans=dirName(dx,dy);
    const fmtLegs=legs=>legs.map(([d,v])=>v+' km '+d).join(' and ');
    return buildQ(R,'Direction Sense',`A and B start from the same point. A walks ${fmtLegs(aLegs)}. B walks ${fmtLegs(bLegs)}. In which direction is B from A?`, ans, shuffle(DIRS8.filter(d=>d!==ans)).slice(0,3),
      `Step 1: A's position from the start: ${Math.abs(posA[0])} km ${posA[0]>=0?'east':'west'} and ${Math.abs(posA[1])} km ${posA[1]>=0?'north':'south'}. Step 2: B's position: ${Math.abs(posB[0])} km ${posB[0]>=0?'east':'west'} and ${Math.abs(posB[1])} km ${posB[1]>=0?'north':'south'}. Step 3: Relative to A, B is ${Math.abs(dx)} km ${dx>=0?'east':'west'} and ${Math.abs(dy)} km ${dy>=0?'north':'south'}, which is the ${ans} direction. Therefore, the answer is ${ans}.`,
      `direction:two-persons-${aDirs.map(d=>d[0]).join('')}-${bDirs.map(d=>d[0]).join('')}`,'difficult'); },
  ()=>{ const vec={north:[0,1],south:[0,-1],east:[1,0],west:[-1,0]}; const dirs=['north','south','east','west'];
    const d1=pick(dirs), d2=pick(dirs), d3=pick(dirs);
    const a=ri(2,8), c=ri(2,8), d=ri(2,8);
    const pos={B:[0,0]}; pos.A=[a*vec[d1][0], a*vec[d1][1]]; pos.C=[pos.A[0]+c*vec[d2][0], pos.A[1]+c*vec[d2][1]]; pos.D=[pos.C[0]+d*vec[d3][0], pos.C[1]+d*vec[d3][1]];
    if(pos.D[0]===0&&pos.D[1]===0) throw new Error('retry');
    const ans=dirName(pos.D[0]-pos.B[0], pos.D[1]-pos.B[1]);
    return buildQ(R,'Direction Sense',`A is ${a} km ${d1} of B. C is ${c} km ${d2} of A. D is ${d} km ${d3} of C. In which direction is D from B?`, ans, shuffle(DIRS8.filter(d=>d!==ans)).slice(0,3),
      `Step 1: Place B at the origin. A is ${d1} of B, so A is at (${pos.A[0]}, ${pos.A[1]}). Step 2: C is ${d2} of A, giving C at (${pos.C[0]}, ${pos.C[1]}), and D is ${d3} of C, giving D at (${pos.D[0]}, ${pos.D[1]}). Step 3: From B, D lies towards the ${ans.toLowerCase()}. Therefore, the answer is ${ans}.`,
      `direction:grid-relations-${d1[0]}${d2[0]}${d3[0]}-${a}-${c}-${d}`,'moderate'); },
  ()=>{ const legs=shuffle([['north',ri(3,10)],['east',ri(3,10)],['south',ri(1,6)],['west',ri(1,6)]]).slice(0,ri(3,4));
    let x=0,y=0; for(const [d,v] of legs){ if(d==='north')y+=v; if(d==='south')y-=v; if(d==='east')x+=v; if(d==='west')x-=v; }
    if(x===0&&y===0) throw new Error('retry');
    const ans=dirName(x,y);
    return buildQ(R,'Direction Sense',`A person walks ${legs.map(([d,v])=>v+' km '+d).join(', ')}. Which direction is the person from the starting point?`, ans, shuffle(DIRS8.filter(d=>d!==ans)).slice(0,3),
      `Step 1: Net east-west movement = ${Math.abs(x)} km towards the ${x>=0?'east':'west'}. Step 2: Net north-south movement = ${Math.abs(y)} km towards the ${y>=0?'north':'south'}. Step 3: Combining the two gives the ${ans} direction. Therefore, the answer is ${ans}.`,
      `direction:direction-only-${legs.map(l=>l[0][0]).join('')}`,'easy'); },
  ()=>{ const legs=shuffle([['north',ri(3,12)],['east',ri(3,12)],['south',ri(1,6)],['west',ri(1,6)]]).slice(0,4);
    let x=0,y=0; for(const [d,v] of legs){ if(d==='north')y+=v; if(d==='south')y-=v; if(d==='east')x+=v; if(d==='west')x-=v; }
    if(x===0||y===0) throw new Error('retry'); const dist=Math.hypot(x,y); const ans=fmt(dist)+' km';
    return buildQ(R,'Direction Sense',`A cyclist rides ${legs.map(([d,v])=>v+' km '+d).join(', then ')}. How far is the cyclist from the starting point?`, ans, numOptions(dist,[1,-1,2,-2],v=>fmt(v)+' km').slice(1),
      `Step 1: Net east-west movement = ${Math.abs(x)} km and net north-south movement = ${Math.abs(y)} km. Step 2: These form the two sides of a right triangle, so distance = √(${x}² + ${y}²). Step 3: Distance = ${fmt(dist)} km. Therefore, the answer is ${ans}.`,
      `direction:distance-only-${legs.map(l=>l[0][0]).join('')}`,'moderate'); },
  ()=>{ const start=pick([0,2,4,6]); const turns=[pick(['right','left']),pick(['right','left'])]; const ds=[ri(3,9),ri(3,9),ri(2,8)];
    let facing=start; const vec=[[0,1],[1,1],[1,0],[1,-1],[0,-1],[-1,-1],[-1,0],[-1,1]]; let x=0,y=0;
    x+=vec[facing][0]*ds[0]; y+=vec[facing][1]*ds[0]; facing=(facing+(turns[0]==='right'?2:6))%8; x+=vec[facing][0]*ds[1]; y+=vec[facing][1]*ds[1]; facing=(facing+(turns[1]==='right'?2:6))%8; x+=vec[facing][0]*ds[2]; y+=vec[facing][1]*ds[2];
    const dist=Math.hypot(x,y); const ans=fmt(dist)+' km';
    return buildQ(R,'Direction Sense',`A person facing ${DIRS8[start].toLowerCase()} walks ${ds[0]} km straight, turns ${turns[0]}, walks ${ds[1]} km straight, turns ${turns[1]} and walks ${ds[2]} km straight. Find the shortest distance from the starting point.`, ans, numOptions(dist,[1,-1,2,-2],v=>fmt(v)+' km').slice(1),
      `Step 1: Track the position after each walk: the person ends ${Math.abs(x)} km ${x>=0?'east':'west'} and ${Math.abs(y)} km ${y>=0?'north':'south'} of the start. Step 2: By Pythagoras' theorem, distance = √(${x}² + ${y}²). Step 3: Shortest distance = ${fmt(dist)} km. Therefore, the answer is ${ans}.`,
      `direction:turns-distance3-${DIRS8[start]}-${turns.join('-')}`,'difficult'); },
];
/* ================= Blood Relation ================= */
const REL_LABELS=['Father','Mother','Brother','Sister','Son','Daughter','Husband','Wife','Grandfather','Grandmother','Grandson','Granddaughter','Uncle','Aunt','Nephew','Niece','Cousin','Father-in-law','Mother-in-law','Brother-in-law','Sister-in-law','Son-in-law','Daughter-in-law'];
function relDistractors(ans){ return shuffle(REL_LABELS.filter(x=>x!==ans)).slice(0,3); }
const bloodFamilies = [
  ()=>{ const m=pick(['Priya','Ananya','Kavita','Meera','Sneha','Divya','Riya','Shreya']); const f=pick(NAMES.filter(x=>x!==m)); const ans='Niece';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is the daughter of my father's only son." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s father's only son is ${m}'s brother. Step 2: ${f} is the daughter of ${m}'s brother. Step 3: A brother's daughter is a niece. Therefore, the answer is ${ans}.`,
      'blood:chain-fathers-only-sons-daughter','moderate'); },
  ()=>{ const [m,f]=name2(); const ans='Cousin';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my mother's brother's daughter." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s mother's brother is ${m}'s maternal uncle. Step 2: ${f} is the uncle's daughter. Step 3: An uncle's daughter is a cousin. Therefore, the answer is ${ans}.`,
      'blood:chain-mothers-brothers-daughter','moderate'); },
  ()=>{ const [m,f]=name2(); const ans='Mother';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my grandfather's only son's wife." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s grandfather's only son is ${m}'s father. Step 2: ${f} is the father's wife. Step 3: A father's wife is the mother. Therefore, the answer is ${ans}.`,
      'blood:chain-grandfathers-sons-wife','difficult'); },
  ()=>{ const [m,f]=name2(); const ans='Sister-in-law';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my brother's wife." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is married to ${m}'s brother. Step 2: The wife of a brother is called a sister-in-law. Step 3: So ${f} is ${m}'s sister-in-law. Therefore, the answer is ${ans}.`,
      'blood:chain-brothers-wife','easy'); },
  ()=>{ const [m,f]=name2(); const ans='Mother-in-law';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my wife's mother." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is the mother of ${m}'s wife. Step 2: The mother of one's wife is called a mother-in-law. Step 3: So ${f} is ${m}'s mother-in-law. Therefore, the answer is ${ans}.`,
      'blood:chain-wifes-mother','easy'); },
  ()=>{ const [m,f]=name2(); const ans='Uncle';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my father's brother." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is the brother of ${m}'s father. Step 2: A father's brother is called an uncle. Step 3: So ${f} is ${m}'s uncle. Therefore, the answer is ${ans}.`,
      'blood:chain-fathers-brother','easy'); },
  ()=>{ const [m,f]=name2(); const ans='Grandmother';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my mother's mother." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is the mother of ${m}'s mother. Step 2: A mother's mother is called a grandmother. Step 3: So ${f} is ${m}'s grandmother. Therefore, the answer is ${ans}.`,
      'blood:chain-mothers-mother','easy'); },
  ()=>{ const [m,f]=name2(); const ans='Nephew';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my sister's son." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is the son of ${m}'s sister. Step 2: A sister's son is called a nephew. Step 3: So ${f} is ${m}'s nephew. Therefore, the answer is ${ans}.`,
      'blood:chain-sisters-son','easy'); },
  ()=>{ const [m]=name2(); const ans='Niece';
    return buildQ(R,'Blood Relation',`Pointing to a woman, ${m} says, "Her mother is my mother's only daughter." How is the woman related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s mother's only daughter is ${m}'s sister. Step 2: The woman's mother is ${m}'s sister, so the woman is the sister's daughter. Step 3: A sister's daughter is a niece. Therefore, the answer is ${ans}.`,
      'blood:pointing-her-mother','difficult'); },
  ()=>{ const [a,b,c,d]=shuffle(NAMES).slice(0,4); const ans='Wife';
    return buildQ(R,'Blood Relation',`${a} is the father of ${b}. ${c} is the sister of ${b}. ${d} is the mother of ${c}. How is ${d} related to ${a}?`, ans, relDistractors(ans),
      `Step 1: ${a} is the father of ${b}, and ${c} is ${b}'s sister, so ${a} is also ${c}'s father. Step 2: ${d} is the mother of ${c}. Step 3: The father and mother of the same child are husband and wife, so ${d} is ${a}'s wife. Therefore, the answer is ${ans}.`,
      'blood:statements-parents-spouse','moderate'); },
  ()=>{ const [a,b,c]=shuffle(NAMES).slice(0,3); const ans='Brother';
    return buildQ(R,'Blood Relation',`${a} is the son of ${b}. ${c} is the daughter of ${b}. How is ${a} related to ${c}?`, ans, relDistractors(ans),
      `Step 1: Both ${a} and ${c} are children of ${b}. Step 2: Children of the same parent are siblings. Step 3: ${a} is a son, so ${a} is ${c}'s brother. Therefore, the answer is ${ans}.`,
      'blood:statements-siblings','easy'); },
  ()=>{ const [a,b,c,d]=shuffle(NAMES).slice(0,4); const ans='Uncle';
    return buildQ(R,'Blood Relation',`${a} is the father of ${b}. ${c} is the brother of ${a}. ${d} is the son of ${c}. How is ${c} related to ${b}?`, ans, relDistractors(ans),
      `Step 1: ${a} is ${b}'s father. Step 2: ${c} is ${a}'s brother, that is, the father's brother. Step 3: A father's brother is an uncle, so ${c} is ${b}'s uncle. Therefore, the answer is ${ans}.`,
      'blood:statements-uncle','moderate'); },
  ()=>{ const syms=shuffle(['+','-','×','÷']); const defs={}; const rels=shuffle(['mother','father','brother','sister']); syms.forEach((s,i)=>defs[s]=rels[i]);
    const defText=syms.map(s=>`A ${s} B means A is the ${defs[s]} of B`).join('; ');
    // build expression A s1 B s2 C where answer is relation of A to C
    const s1=pick(syms), s2=pick(syms);
    const expr=`P ${s1} Q ${s2} R`;
    // compute via composition from R: R's <defs[s2]> = Q; Q's <defs[s1]> = P
    const RELT={ self:{father:'Father',mother:'Mother',brother:'Brother',sister:'Sister'}, father:{father:'Grandfather',mother:'Grandmother',brother:'Uncle',sister:'Aunt'}, mother:{father:'Grandfather',mother:'Grandmother',brother:'Uncle',sister:'Aunt'}, brother:{father:'Father',mother:'Mother',brother:'Brother',sister:'Sister'}, sister:{father:'Father',mother:'Mother',brother:'Brother',sister:'Sister'} };
    let cur='Self'; cur=RELT.self[defs[s2]]; cur=RELT[cur.toLowerCase()][defs[s1]]; const ans=cur;
    return buildQ(R,'Blood Relation',`In a code language, ${defText}. In the expression ${expr}, how is P related to R?`, ans, relDistractors(ans),
      `Step 1: From the code, Q is the ${defs[s2]} of R. Step 2: P is the ${defs[s1]} of Q, that is, the ${defs[s1]} of R's ${defs[s2]}. Step 3: This makes P the ${ans.toLowerCase()} of R. Therefore, the answer is ${ans}.`,
      `blood:coded-expression-${defs[s1]}-${defs[s2]}`,'difficult'); },
  ()=>{ const k=pick([2,3]); const total=k===2?7:5; const [a,b]=name2();
    return buildQ(R,'Blood Relation',`${a} has as many brothers as sisters. His sister ${b} has ${k===2?'twice':'three times'} as many brothers as sisters. How many children are there in the family in total?`, fmt(total), numOptions(total,[1,-1,2,-2]).slice(1),
      `Step 1: Let the number of boys be B and girls be G. For ${a}, brothers = B − 1 and sisters = G, and these are equal. Step 2: For ${b}, brothers = B and sisters = G − 1, with B = ${k} × (G − 1). Step 3: Solving gives B = ${k===2?4:3} and G = ${k===2?3:2}, so total children = ${total}. Therefore, the answer is ${total}.`,
      `blood:siblings-riddle-k${k}`,'difficult'); },
  ()=>{ const [m,f]=name2(); const ans='Cousin';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my father's sister's son." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s father's sister is ${m}'s aunt. Step 2: ${f} is the aunt's son. Step 3: An aunt's son is a cousin. Therefore, the answer is ${ans}.`,
      'blood:chain-fathers-sisters-son','moderate'); },
  ()=>{ const [m,f]=name2(); const ans='Daughter-in-law';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my son's wife." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is married to ${m}'s son. Step 2: The wife of a son is called a daughter-in-law. Step 3: So ${f} is ${m}'s daughter-in-law. Therefore, the answer is ${ans}.`,
      'blood:chain-sons-wife','easy'); },
  ()=>{ const [m,f]=name2(); const ans='Cousin';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my father's sister's daughter." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s father's sister is ${m}'s aunt. Step 2: ${f} is the aunt's daughter. Step 3: An aunt's daughter is a cousin. Therefore, the answer is ${ans}.`,
      'blood:chain-fathers-sisters-daughter','moderate'); },
  ()=>{ const [m,f]=name2(); const ans='Cousin';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my mother's sister's son." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s mother's sister is ${m}'s aunt. Step 2: ${f} is the aunt's son. Step 3: An aunt's son is a cousin. Therefore, the answer is ${ans}.`,
      'blood:chain-mothers-sisters-son','moderate'); },
  ()=>{ const [m,f]=name2(); const ans='Cousin';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my father's brother's son." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s father's brother is ${m}'s uncle. Step 2: ${f} is the uncle's son. Step 3: An uncle's son is a cousin. Therefore, the answer is ${ans}.`,
      'blood:chain-fathers-brothers-son','moderate'); },
  ()=>{ const [m,f]=name2(); const ans='Cousin';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my mother's brother's son." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s mother's brother is ${m}'s uncle. Step 2: ${f} is the uncle's son. Step 3: An uncle's son is a cousin. Therefore, the answer is ${ans}.`,
      'blood:chain-mothers-brothers-son','moderate'); },
  ()=>{ const [m,f]=name2(); const ans='Mother-in-law';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my wife's brother's mother." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s wife's brother is ${m}'s brother-in-law. Step 2: The brother-in-law's mother is also the wife's mother. Step 3: The wife's mother is a mother-in-law. Therefore, the answer is ${ans}.`,
      'blood:chain-wifes-brothers-mother','difficult'); },
  ()=>{ const [m,f]=name2(); const ans='Sister-in-law';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my husband's sister." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is the sister of ${m}'s husband. Step 2: A husband's sister is called a sister-in-law. Step 3: So ${f} is ${m}'s sister-in-law. Therefore, the answer is ${ans}.`,
      'blood:chain-husbands-sister','easy'); },
  ()=>{ const [m,f]=name2(); const ans='Granddaughter';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my son's daughter." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is the daughter of ${m}'s son. Step 2: A son's daughter is a granddaughter. Step 3: So ${f} is ${m}'s granddaughter. Therefore, the answer is ${ans}.`,
      'blood:chain-sons-daughter','easy'); },
  ()=>{ const [m,f]=name2(); const ans='Son-in-law';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my daughter's husband." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is married to ${m}'s daughter. Step 2: The husband of a daughter is called a son-in-law. Step 3: So ${f} is ${m}'s son-in-law. Therefore, the answer is ${ans}.`,
      'blood:chain-daughters-husband','easy'); },
  ()=>{ const [m,f]=name2(); const ans='Niece';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my brother's daughter." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is the daughter of ${m}'s brother. Step 2: A brother's daughter is a niece. Step 3: So ${f} is ${m}'s niece. Therefore, the answer is ${ans}.`,
      'blood:chain-brothers-daughter','easy'); },
  ()=>{ const [m,f]=name2(); const ans='Brother-in-law';
    return buildQ(R,'Blood Relation',`${m} says, "${f} is my sister's husband." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${f} is married to ${m}'s sister. Step 2: A sister's husband is called a brother-in-law. Step 3: So ${f} is ${m}'s brother-in-law. Therefore, the answer is ${ans}.`,
      'blood:chain-sisters-husband','easy'); },
  ()=>{ const [m]=name2(); const ans='Nephew';
    return buildQ(R,'Blood Relation',`Pointing to a boy, ${m} says, "His mother is my mother's only daughter." How is the boy related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s mother's only daughter is ${m}'s sister. Step 2: The boy's mother is that sister, so the boy is the sister's son. Step 3: A sister's son is a nephew. Therefore, the answer is ${ans}.`,
      'blood:pointing-his-mother','difficult'); },
  ()=>{ const ans='Grandfather';
    return buildQ(R,'Blood Relation',`A is B's father. B is C's mother. How is A related to C?`, ans, relDistractors(ans),
      `Step 1: B is C's mother, so C is B's child. Step 2: A is B's father, so A is the father of C's mother. Step 3: The father of one's mother is a grandfather. Therefore, the answer is ${ans}.`,
      'blood:statements-grandfather','moderate'); },
  ()=>{ const [m]=name2(); const ans='Niece';
    return buildQ(R,'Blood Relation',`Pointing to a girl, ${m} says, "Her mother is my father's only daughter." How is the girl related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${m}'s father's only daughter is ${m}'s sister. Step 2: The girl's mother is that sister, so the girl is the sister's daughter. Step 3: A sister's daughter is a niece. Therefore, the answer is ${ans}.`,
      'blood:pointing-her-mother-father','difficult'); },
  ()=>{ // generic possessive chain (2-3 steps) with computed answer
    const RELT={
      self:{father:'Father',mother:'Mother',son:'Son',daughter:'Daughter',brother:'Brother',sister:'Sister',husband:'Husband',wife:'Wife'},
      father:{father:'Grandfather',mother:'Grandmother',son:'Brother',daughter:'Sister',brother:'Uncle',sister:'Aunt',wife:'Mother'},
      mother:{father:'Grandfather',mother:'Grandmother',son:'Brother',daughter:'Sister',brother:'Uncle',sister:'Aunt',husband:'Father'},
      brother:{father:'Father',mother:'Mother',son:'Nephew',daughter:'Niece',wife:'Sister-in-law',brother:'Brother',sister:'Sister'},
      sister:{father:'Father',mother:'Mother',son:'Nephew',daughter:'Niece',husband:'Brother-in-law',brother:'Brother',sister:'Sister'},
      son:{son:'Grandson',daughter:'Granddaughter',wife:'Daughter-in-law',brother:'Son',sister:'Daughter'},
      daughter:{son:'Grandson',daughter:'Granddaughter',husband:'Son-in-law',brother:'Son',sister:'Daughter'},
      wife:{father:'Father-in-law',mother:'Mother-in-law',brother:'Brother-in-law',sister:'Sister-in-law',son:'Son',daughter:'Daughter'},
      husband:{father:'Father-in-law',mother:'Mother-in-law',brother:'Brother-in-law',sister:'Sister-in-law',son:'Son',daughter:'Daughter'},
      uncle:{son:'Cousin',daughter:'Cousin',wife:'Aunt'},
      aunt:{son:'Cousin',daughter:'Cousin',husband:'Uncle'},
      'brother-in-law':{mother:'Mother-in-law',father:'Father-in-law',son:'Nephew',daughter:'Niece'},
      'sister-in-law':{mother:'Mother-in-law',father:'Father-in-law',son:'Nephew',daughter:'Niece'},
      'daughter-in-law':{husband:'Son',son:'Grandson',daughter:'Granddaughter'},
      'son-in-law':{wife:'Daughter',son:'Grandson',daughter:'Granddaughter'},
      grandfather:{son:'Father',daughter:'Aunt',wife:'Grandmother'},
      grandmother:{son:'Father',daughter:'Mother',husband:'Grandfather'},
    };
    const chains=[
      ['father','father'],['father','mother'],['mother','father'],['mother','mother'],
      ['brother','son'],['sister','daughter'],['son','son'],['daughter','daughter'],
      ['wife','father'],['wife','sister'],['husband','father'],['husband','brother'],
      ['father','brother','daughter'],['father','brother','wife'],['mother','sister','daughter'],['mother','sister','husband'],
      ['father','sister','husband'],['mother','brother','wife'],['wife','brother','son'],['wife','brother','daughter'],
      ['husband','sister','son'],['husband','sister','daughter'],['son','wife','son'],['son','wife','daughter'],
      ['daughter','husband','son'],['daughter','husband','daughter'],['brother','wife','son'],['sister','husband','daughter'],
      ['father','father','wife'],['mother','mother','husband'],['wife','mother','son'],['husband','mother','daughter'],
      ['father','brother','son'],['mother','brother','daughter'],['sister','son','father'],['brother','daughter','mother'],
    ];
    const steps=pick(chains);
    let cur='Self'; const labels=[];
    for(const st of steps){ cur=RELT[cur.toLowerCase()][st]; if(!cur) return null; labels.push(cur); }
    const ans=cur; const [m,f]=name2();
    const chainText=steps.map(s=>'my '+s).join("'s ").replace(/my (\w+)'s my/g,"my $1's");
    const chainPhrase='my '+steps.join("'s ");
    const stepText=steps.map((st,i)=> i===0 ? `${m}'s ${st} is ${m}'s ${labels[i].toLowerCase()}` : `the ${labels[i-1].toLowerCase()}'s ${st} is ${m}'s ${labels[i].toLowerCase()}`).join('. ');
    return buildQ(R,'Blood Relation',`${m} says, "${f} is ${chainPhrase}." How is ${f} related to ${m}?`, ans, relDistractors(ans),
      `Step 1: ${stepText}. Step 2: Following the chain of relations step by step gives ${f} as ${m}'s ${ans.toLowerCase()}. Step 3: So ${f} is ${m}'s ${ans.toLowerCase()}. Therefore, the answer is ${ans}.`,
      `blood:chain-${steps.join('-')}`,'moderate'); },
  ()=>{ // statement patterns (3 people)
    const patterns=[
      {edges:[['A','father','B'],['B','brother','C']], ans:'Father', why:'B is C\'s brother, so B and C share the same father. A is B\'s father, so A is also C\'s father.'},
      {edges:[['A','mother','B'],['B','sister','C']], ans:'Mother', why:'B is C\'s sister, so B and C share the same mother. A is B\'s mother, so A is also C\'s mother.'},
      {edges:[['A','brother','B'],['B','father','C']], ans:'Uncle', why:'B is C\'s father. A is B\'s brother, that is, the father\'s brother, who is an uncle.'},
      {edges:[['A','sister','B'],['B','mother','C']], ans:'Aunt', why:'B is C\'s mother. A is B\'s sister, that is, the mother\'s sister, who is an aunt.'},
      {edges:[['A','son','B'],['B','wife','C']], ans:'Son', why:'B is C\'s wife. A is B\'s son, so A is also C\'s son.'},
      {edges:[['A','daughter','B'],['B','husband','C']], ans:'Daughter', why:'B is C\'s husband. A is B\'s daughter, so A is also C\'s daughter.'},
      {edges:[['A','wife','B'],['B','brother','C']], ans:'Sister-in-law', why:'B is C\'s brother. A is B\'s wife, that is, the brother\'s wife, who is a sister-in-law.'},
      {edges:[['A','husband','B'],['B','sister','C']], ans:'Brother-in-law', why:'B is C\'s sister. A is B\'s husband, that is, the sister\'s husband, who is a brother-in-law.'},
      {edges:[['A','father','B'],['B','mother','C']], ans:'Grandfather', why:'B is C\'s mother. A is B\'s father, that is, the mother\'s father, who is a grandfather.'},
      {edges:[['A','mother','B'],['B','father','C']], ans:'Grandmother', why:'B is C\'s father. A is B\'s mother, that is, the father\'s mother, who is a grandmother.'},
      {edges:[['A','brother','B'],['B','sister','C']], ans:'Brother', why:'B is C\'s sister. A is B\'s brother, so A is also C\'s brother.'},
      {edges:[['A','sister','B'],['B','brother','C']], ans:'Sister', why:'B is C\'s brother. A is B\'s sister, so A is also C\'s sister.'},
    ];
    const pat=pick(patterns);
    const stmt=pat.edges.map(([x,r,y])=>`${x} is ${y}'s ${r}.`).join(' ');
    return buildQ(R,'Blood Relation',`${stmt} How is A related to C?`, pat.ans, relDistractors(pat.ans),
      `Step 1: ${pat.why} Step 2: Combining the two relations gives A as C's ${pat.ans.toLowerCase()}. Step 3: So A is C's ${pat.ans.toLowerCase()}. Therefore, the answer is ${pat.ans}.`,
      `blood:statements-${pat.edges.map(e=>e[1]).join('-')}`,'moderate'); },
];

/* ================= Syllogism ================= */
const SYL_SETS=[['roses','flowers','plants'],['novels','books','publications'],['cars','vehicles','machines'],['apples','fruits','foods'],['dogs','animals','pets'],['chairs','furniture items','household items'],['teachers','educators','professionals'],['songs','music pieces','art forms'],['rivers','water bodies','natural features'],['pens','writing tools','stationery items'],['banks','financial institutions','organisations'],['mangoes','fruits','foods'],['doctors','medical professionals','professionals'],['trains','vehicles','machines'],['poems','literary works','publications']];
function sylQ(statements, conclusions, answerText, distractors, explanation, key, difficulty){
  const stem='Statements: '+statements.join(' ')+' Conclusions: '+conclusions.map((c,i)=>['I','II','III'][i]+'. '+c).join(' ');
  return buildQ(R,'Syllogism',stem, answerText, distractors, explanation, key, difficulty);
}
const syllogismFamilies = [
  ()=>{ const [a,b,c]=pick(SYL_SETS);
    return sylQ([`All ${a} are ${b}.`,`All ${b} are ${c}.`],[`All ${a} are ${c}.`,`Some ${c} are ${a}.`],'Both I and II follow',['Only I follows','Only II follows','Neither I nor II follows'],
      `Step 1: All ${a} are ${b} and all ${b} are ${c}, so every ${a} is also a ${c}; conclusion I follows. Step 2: Since ${a} exist and all of them are ${c}, some ${c} are ${a}; conclusion II also follows. Step 3: Both conclusions follow. Therefore, the answer is Both I and II follow.`,
      `syllogism:all-all-chain-${a}`,'easy'); },
  ()=>{ const [a,b,c]=pick(SYL_SETS);
    return sylQ([`All ${a} are ${b}.`,`Some ${b} are ${c}.`],[`Some ${a} are ${c}.`,`Some ${c} are ${b}.`],'Only II follows',['Only I follows','Both I and II follow','Neither I nor II follows'],
      `Step 1: The ${b} that are ${c} may or may not include any ${a}, so conclusion I does not definitely follow. Step 2: Some ${b} are ${c} directly gives some ${c} are ${b}, so conclusion II follows. Step 3: Only conclusion II follows. Therefore, the answer is Only II follows.`,
      `syllogism:all-some-${a}`,'moderate'); },
  ()=>{ const [a,b,c]=pick(SYL_SETS);
    return sylQ([`No ${a} are ${b}.`,`All ${b} are ${c}.`],[`No ${a} is ${c}.`,`Some ${c} are not ${a}.`],'Only II follows',['Only I follows','Both I and II follow','Neither I nor II follows'],
      `Step 1: ${a} and ${b} do not overlap, but ${a} could still overlap ${c} outside ${b}, so conclusion I does not follow. Step 2: All ${b} are ${c} and no ${b} is ${a}, so those ${c} that are ${b} are not ${a}; conclusion II follows. Step 3: Only conclusion II follows. Therefore, the answer is Only II follows.`,
      `syllogism:no-all-${a}`,'difficult'); },
  ()=>{ const [a,b,c]=pick(SYL_SETS);
    return sylQ([`Some ${a} are ${b}.`,`No ${b} are ${c}.`],[`Some ${a} are not ${c}.`,`No ${a} is ${c}.`],'Only I follows',['Only II follows','Both I and II follow','Neither I nor II follows'],
      `Step 1: Some ${a} are ${b}, and no ${b} is ${c}, so those ${a} are definitely not ${c}; conclusion I follows. Step 2: Other ${a} might still be ${c}, so conclusion II does not follow. Step 3: Only conclusion I follows. Therefore, the answer is Only I follows.`,
      `syllogism:some-no-${a}`,'moderate'); },
  ()=>{ const [a,b,c]=pick(SYL_SETS);
    return sylQ([`Some ${a} are ${b}.`,`Some ${b} are ${c}.`],[`Some ${a} are ${c}.`,`Some ${a} being ${c} is a possibility.`],'Only II follows',['Only I follows','Both I and II follow','Neither I nor II follows'],
      `Step 1: The ${b} that are ${a} and the ${b} that are ${c} may be different ${b}, so conclusion I does not definitely follow. Step 2: Nothing prevents some ${a} from being ${c}, so the possibility in conclusion II holds. Step 3: Only conclusion II follows. Therefore, the answer is Only II follows.`,
      `syllogism:some-some-possibility-${a}`,'difficult'); },
  ()=>{ const [a,b,c]=pick(SYL_SETS);
    return sylQ([`All ${a} are ${b}.`,`No ${b} are ${c}.`],[`No ${a} is ${c}.`,`Some ${c} are not ${a}.`],'Both I and II follow',['Only I follows','Only II follows','Neither I nor II follows'],
      `Step 1: All ${a} are ${b} and no ${b} is ${c}, so no ${a} can be ${c}; conclusion I follows. Step 2: ${c} exist and none of them is ${a} (otherwise that ${a} would be ${b} and ${c} together), so some ${c} are not ${a}; conclusion II follows. Step 3: Both conclusions follow. Therefore, the answer is Both I and II follow.`,
      `syllogism:all-no-${a}`,'moderate'); },
  ()=>{ const [a,b,c]=pick(SYL_SETS);
    return sylQ([`Some ${a} are not ${b}.`,`All ${a} are ${c}.`],[`Some ${c} are not ${b}.`,`Some ${c} are ${a}.`],'Both I and II follow',['Only I follows','Only II follows','Neither I nor II follows'],
      `Step 1: Some ${a} are not ${b}, and all ${a} are ${c}, so those ${a} are ${c} that are not ${b}; conclusion I follows. Step 2: Since all ${a} are ${c} and ${a} exist, some ${c} are ${a}; conclusion II follows. Step 3: Both conclusions follow. Therefore, the answer is Both I and II follow.`,
      `syllogism:some-not-all-${a}`,'difficult'); },
  ()=>{ const [a,b,c]=pick(SYL_SETS);
    return sylQ([`All ${a} are ${b}.`,`Some ${b} are ${c}.`],[`Some ${a} are ${c}.`,`No ${a} is ${c}.`],'Either I or II follows',['Only I follows','Only II follows','Both I and II follow'],
      `Step 1: Conclusion I does not definitely follow, because the ${b} that are ${c} might not include any ${a}. Step 2: Conclusion II also does not definitely follow, because some ${a} might be ${c}. Step 3: In every possible case, either some ${a} are ${c} or no ${a} is ${c}, so either I or II follows. Therefore, the answer is Either I or II follows.`,
      `syllogism:either-or-${a}`,'difficult'); },
  ()=>{ const [a,b,c]=pick(SYL_SETS);
    return sylQ([`All ${a} are ${b}.`,`All ${b} are ${c}.`,`Some ${c} are ${a}.`],[`All ${a} are ${c}.`,`Some ${b} are ${a}.`,`No ${a} is ${c}.`],'Only I and II follow',['Only I follows','Only II and III follow','All follow'],
      `Step 1: All ${a} are ${b} and all ${b} are ${c}, so all ${a} are ${c}; conclusion I follows. Step 2: All ${a} are ${b} gives some ${b} are ${a}; conclusion II follows. Step 3: Conclusion III contradicts conclusion I, so it does not follow. Therefore, the answer is Only I and II follow.`,
      `syllogism:three-conclusions-${a}`,'difficult'); },
  ()=>{ const [a,b,c]=pick(SYL_SETS);
    return sylQ([`No ${a} are ${b}.`,`Some ${b} are ${c}.`],[`Some ${c} are not ${a}.`,`Some ${a} are ${c}.`],'Only I follows',['Only II follows','Both I and II follow','Neither I nor II follows'],
      `Step 1: Some ${b} are ${c}, and no ${b} are ${a}, so those ${c} are not ${a}; conclusion I follows. Step 2: Nothing connects ${a} with ${c} directly, so conclusion II does not follow. Step 3: Only conclusion I follows. Therefore, the answer is Only I follows.`,
      `syllogism:no-some-${a}`,'moderate'); },
];
/* ================= Inequality ================= */
function ineqQ(statementText, conclusions, answerText, distractors, explanation, key, difficulty){
  const stem='Statements: '+statementText+' Conclusions: '+conclusions.map((c,i)=>['I','II','III'][i]+'. '+c).join(' ');
  return buildQ(R,'Inequality',stem, answerText, distractors, explanation, key, difficulty);
}
const inequalityFamilies = [
  ()=>{ const v=shuffle(['P','Q','R','S','T']);
    return ineqQ(`${v[0]} > ${v[1]} ≥ ${v[2]} = ${v[3]}`,[`${v[0]} > ${v[3]}`,`${v[1]} < ${v[3]}`],'Only I is true',['Only II is true','Both I and II are true','None is true'],
      `Step 1: From the chain, ${v[0]} > ${v[1]} ≥ ${v[2]} = ${v[3]}, so ${v[0]} is greater than ${v[3]}; conclusion I is true. Step 2: ${v[1]} ≥ ${v[3]}, so ${v[1]} < ${v[3]} is false. Step 3: Only conclusion I is true. Therefore, the answer is Only I is true.`,
      `inequality:chain-gt-ge-eq`,'moderate'); },
  ()=>{ const v=shuffle(['A','B','C','D','E']);
    return ineqQ(`${v[0]} ≥ ${v[1]} > ${v[2]} ≥ ${v[3]}`,[`${v[0]} > ${v[3]}`,`${v[0]} = ${v[3]}`],'Only I is true',['Only II is true','Either I or II is true','None is true'],
      `Step 1: ${v[1]} > ${v[2]} ≥ ${v[3]} gives ${v[1]} > ${v[3]}, and ${v[0]} ≥ ${v[1]} then gives ${v[0]} > ${v[3]}. Step 2: So conclusion I is true and conclusion II, which claims equality, is false. Step 3: Only conclusion I is true. Therefore, the answer is Only I is true.`,
      `inequality:chain-ge-gt-ge`,'moderate'); },
  ()=>{ const v=shuffle(['M','N','O','P','Q']);
    return ineqQ(`${v[0]} ≥ ${v[1]} ≥ ${v[2]}`,[`${v[0]} > ${v[2]}`,`${v[0]} = ${v[2]}`],'Either I or II is true',['Only I is true','Only II is true','Both I and II are true'],
      `Step 1: The chain ${v[0]} ≥ ${v[1]} ≥ ${v[2]} only guarantees ${v[0]} ≥ ${v[2]}. Step 2: So ${v[0]} is either greater than ${v[2]} or equal to ${v[2]}, but neither is certain alone. Step 3: Either conclusion I or conclusion II is true. Therefore, the answer is Either I or II is true.`,
      `inequality:either-or-ge-chain`,'difficult'); },
  ()=>{ const v=shuffle(['J','K','L','M','N']);
    return ineqQ(`${v[0]} < ${v[1]} ≤ ${v[2]} < ${v[3]}`,[`${v[0]} < ${v[3]}`,`${v[3]} < ${v[0]}`],'Only I is true',['Only II is true','Both I and II are true','None is true'],
      `Step 1: The chain increases from ${v[0]} to ${v[3]}: ${v[0]} < ${v[1]} ≤ ${v[2]} < ${v[3]}. Step 2: So ${v[0]} < ${v[3]} is true, and the reverse claim in conclusion II is false. Step 3: Only conclusion I is true. Therefore, the answer is Only I is true.`,
      `inequality:chain-lt-le-lt`,'easy'); },
  ()=>{ const v=shuffle(['P','Q','R','S','T']);
    return ineqQ(`${v[0]} = ${v[1]} > ${v[2]} ≥ ${v[3]} > ${v[4]}`,[`${v[0]} > ${v[4]}`,`${v[1]} > ${v[4]}`,`${v[2]} < ${v[4]}`],'Only I and II are true',['Only I is true','All are true','None is true'],
      `Step 1: ${v[0]} = ${v[1]} > ${v[2]} ≥ ${v[3]} > ${v[4]} shows both ${v[0]} and ${v[1]} are greater than ${v[4]}. Step 2: Conclusions I and II are true. Step 3: ${v[2]} ≥ ${v[3]} > ${v[4]} gives ${v[2]} > ${v[4]}, so conclusion III is false. Therefore, the answer is Only I and II are true.`,
      `inequality:chain-eq-gt-ge-gt`,'difficult'); },
  ()=>{ const v=shuffle(['A','B','C','D','E']);
    const syms=shuffle(['$','%','@','#']); const ops={}; const opList=shuffle(['>','<','≥','≤']); syms.forEach((s,i)=>ops[s]=opList[i]);
    // build chain v0 s0 v1 s1 v2 with ops > and >= in some order via symbol choice: choose symbols whose ops are > and >=
    const gtSym=syms.find(s=>ops[s]==='>'), geSym=syms.find(s=>ops[s]==='≥');
    const defText=syms.map(s=>`A ${s} B means A ${ops[s]} B`).join('; ');
    const stem=`In a code language, ${defText}. Statements: ${v[0]} ${gtSym} ${v[1]} ${geSym} ${v[2]} Conclusions: I. ${v[0]} > ${v[2]} II. ${v[0]} < ${v[2]}`;
    return buildQ(R,'Inequality',stem,'Only I is true',['Only II is true','Both I and II are true','None is true'],
      `Step 1: Decode the symbols: ${gtSym} means > and ${geSym} means ≥, so the statement is ${v[0]} > ${v[1]} ≥ ${v[2]}. Step 2: This gives ${v[0]} > ${v[2]}, so conclusion I is true. Step 3: Conclusion II claims the opposite and is false. Therefore, the answer is Only I is true.`,
      `inequality:coded-symbols-${gtSym}${geSym}`,'difficult'); },
  ()=>{ const v=shuffle(['X','Y','Z','W','V']);
    return ineqQ(`${v[0]} > ${v[1]} = ${v[2]} < ${v[3]}`,[`${v[0]} > ${v[2]}`,`${v[0]} > ${v[3]}`],'Only I is true',['Only II is true','Both I and II are true','None is true'],
      `Step 1: ${v[0]} > ${v[1]} = ${v[2]} gives ${v[0]} > ${v[2]}, so conclusion I is true. Step 2: ${v[3]} is greater than ${v[2]} but its relation with ${v[0]} cannot be fixed, so conclusion II is not definitely true. Step 3: Only conclusion I is true. Therefore, the answer is Only I is true.`,
      `inequality:chain-gt-eq-lt`,'difficult'); },
  ()=>{ const v=shuffle(['P','Q','R','S','T']);
    return ineqQ(`${v[0]} ≤ ${v[1]} < ${v[2]} ≤ ${v[3]}`,[`${v[0]} < ${v[3]}`,`${v[3]} ≤ ${v[0]}`],'Only I is true',['Only II is true','Both I and II are true','None is true'],
      `Step 1: The chain ${v[0]} ≤ ${v[1]} < ${v[2]} ≤ ${v[3]} guarantees ${v[0]} < ${v[3]} because of the strict step ${v[1]} < ${v[2]}. Step 2: Conclusion I is true and conclusion II is false. Step 3: Only conclusion I is true. Therefore, the answer is Only I is true.`,
      `inequality:chain-le-lt-le`,'moderate'); },
  ()=>{ const v=shuffle(['A','B','C','D','E']);
    return ineqQ(`${v[0]} > ${v[1]} > ${v[2]} > ${v[3]}`,[`${v[0]} > ${v[3]}`,`${v[1]} > ${v[3]}`],'Both I and II are true',['Only I is true','Only II is true','None is true'],
      `Step 1: In a strictly decreasing chain, every earlier term is greater than every later term. Step 2: So ${v[0]} > ${v[3]} and ${v[1]} > ${v[3]} are both true. Step 3: Both conclusions are true. Therefore, the answer is Both I and II are true.`,
      `inequality:strict-chain`,'easy'); },
  ()=>{ // generic chain with computed conclusion statuses
    const v=shuffle(['A','B','C','D','E','F']).slice(0,4);
    const opsPool=['>','<','≥','≤','='];
    const ops=[pick(opsPool),pick(opsPool),pick(opsPool)];
    if(!ops.some(o=>o==='>'||o==='<')) return null;
    const holds=(a,op,b)=> op==='>'?a>b:op==='<'?a<b:op==='≥'?a>=b:op==='≤'?a<=b:a===b;
    const models=[];
    for(let a=1;a<=4;a++)for(let b=1;b<=4;b++)for(let c=1;c<=4;c++)for(let d=1;d<=4;d++){
      const vals=[a,b,c,d];
      if(ops.every((op,i)=>holds(vals[i],op,vals[i+1]))) models.push(vals);
    }
    if(models.length===0) return null;
    const status=(i,op,j)=>{
      const results=models.map(vals=>holds(vals[i],op,vals[j]));
      if(results.every(x=>x)) return 'true';
      if(results.every(x=>!x)) return 'false';
      return 'uncertain';
    };
    const pairs=[[0,3],[0,2],[1,3],[3,0],[2,0],[1,2]];
    const cOps=['>','<','≥','≤','='];
    const [i1,j1]=pick(pairs); const [i2,j2]=pick(pairs.filter(p=>!(p[0]===i1&&p[1]===j1)));
    const op1=pick(cOps), op2=pick(cOps);
    const s1=status(i1,op1,j1), s2=status(i2,op2,j2);
    let answer;
    const eitherOr = i1===i2&&j1===j2&&((op1==='>'&&op2==='=')||(op1==='='&&op2==='>')||(op1==='<'&&op2==='=')||(op1==='='&&op2==='<'))&&s1==='uncertain'&&s2==='uncertain';
    if(s1==='true'&&s2==='true') answer='Both I and II are true';
    else if(s1==='true') answer='Only I is true';
    else if(s2==='true') answer='Only II is true';
    else if(eitherOr) answer='Either I or II is true';
    else answer='None is true';
    const allOpts=['Only I is true','Only II is true','Both I and II are true','Either I or II is true','None is true'];
    const distractors=shuffle(allOpts.filter(o=>o!==answer)).slice(0,3);
    const chainText=`${v[0]} ${ops[0]} ${v[1]} ${ops[1]} ${v[2]} ${ops[2]} ${v[3]}`;
    const expl1 = s1==='true' ? `conclusion I (${v[i1]} ${op1} ${v[j1]}) follows in every case` : s1==='false' ? `conclusion I (${v[i1]} ${op1} ${v[j1]}) can never hold` : `conclusion I (${v[i1]} ${op1} ${v[j1]}) is not certain`;
    const expl2 = s2==='true' ? `conclusion II (${v[i2]} ${op2} ${v[j2]}) follows in every case` : s2==='false' ? `conclusion II (${v[i2]} ${op2} ${v[j2]}) can never hold` : `conclusion II (${v[i2]} ${op2} ${v[j2]}) is not certain`;
    return ineqQ(chainText,[`${v[i1]} ${op1} ${v[j1]}`,`${v[i2]} ${op2} ${v[j2]}`],answer,distractors,
      `Step 1: From the chain ${chainText}, ${expl1}. Step 2: Similarly, ${expl2}. Step 3: Combining both results, the correct choice is: ${answer}. Therefore, the answer is ${answer}.`,
      `inequality:generic-${ops.join('')}-${i1}${op1}${j1}-${i2}${op2}${j2}`,'moderate'); },
];
/* ================= Series (letters) ================= */
function letterSeriesQ(terms, ans, explanation, key, difficulty){
  const stem='Find the next letter in the series: '+terms.join(', ')+', ?';
  const distractors=shuffle(['A','B','C','D','E','F','G','H','J','K','L','M','N','P','Q','R','S','T','U','V','W','X','Y','Z'].filter(x=>x!==ans)).slice(0,3);
  return buildQ(R,'Series',stem, ans, distractors, explanation, key, difficulty);
}
const L=(p)=>String.fromCharCode(65+((p%26)+26)%26);
const letterSeriesFamilies = [
  ()=>{ const s=ri(0,10), d=ri(2,4); const t=[0,1,2,3,4].map(i=>L(s+i*d)); const ans=L(s+5*d);
    return letterSeriesQ(t, ans, `Step 1: Convert the letters to positions: ${t.map(x=>x+'='+(x.charCodeAt(0)-64)).join(', ')}. Step 2: Each position increases by ${d}. Step 3: The next position is ${s+5*d+1}, which is the letter ${ans}. Therefore, the answer is ${ans}.`, `letter-series:constant-gap-${d}`,'easy'); },
  ()=>{ const s=ri(15,22), d=pick([1,2,3]); const t=[0,1,2,3,4].map(i=>L(s-i*d)); const ans=L(s-5*d);
    return letterSeriesQ(t, ans, `Step 1: Convert the letters to positions: ${t.map(x=>x+'='+(x.charCodeAt(0)-64)).join(', ')}. Step 2: Each position decreases by ${d}. Step 3: The next position is ${((s-5*d)%26+26)%26+1}, which is the letter ${ans}. Therefore, the answer is ${ans}.`, `letter-series:constant-gap-back-${d}`,'easy'); },
  ()=>{ const s=ri(0,8); const t=[0,1,2,3,4].map(i=>L(s+i*i)); const ans=L(s+25);
    return letterSeriesQ(t, ans, `Step 1: Convert the letters to positions: ${t.map(x=>x+'='+(x.charCodeAt(0)-64)).join(', ')}. Step 2: The gaps between positions are 1, 3, 5, 7, increasing by 2 each time. Step 3: The next gap is 9, giving position ${((s+25)%26)+1}, the letter ${ans}. Therefore, the answer is ${ans}.`, `letter-series:square-positions-${s}`,'difficult'); },
  ()=>{ const s=ri(0,5); const t=[]; for(let i=0;i<5;i++){ t.push(L(s+i)); t.push(L(25-(s+i))); } const terms=t.slice(0,5); const ans=L(25-(s+2));
    return letterSeriesQ(terms, ans, `Step 1: The series alternates a letter with its opposite letter (A with Z, B with Y, and so on). Step 2: The pattern is ${terms.join(', ')}, where each pair adds up to the full alphabet. Step 3: The next letter is the opposite of ${L(s+2)}, which is ${ans}. Therefore, the answer is ${ans}.`, `letter-series:opposite-pairs-${s}`,'difficult'); },
  ()=>{ const a1=ri(0,6), d1=ri(2,3), a2=ri(8,14), d2=ri(2,4); const terms=[]; for(let i=0;i<3;i++){ terms.push(L(a1+i*d1)); terms.push(L(a2+i*d2)); } const ans=L(a1+3*d1);
    return letterSeriesQ(terms, ans, `Step 1: Split the series into two interleaved series: ${terms[0]}, ${terms[2]}, ${terms[4]} and ${terms[1]}, ${terms[3]}, ${terms[5]}. Step 2: The first series moves forward by ${d1} each time; the second by ${d2}. Step 3: The next letter belongs to the first series: ${terms[4]} + ${d1} = ${ans}. Therefore, the answer is ${ans}.`, `letter-series:interleaved-${d1}-${d2}`,'difficult'); },
  ()=>{ const primes=[1,2,4,6,10,12,16,18,22]; const s=ri(0,3); const t=[0,1,2,3,4].map(i=>L(primes[s+i])); const ans=L(primes[s+5]);
    return letterSeriesQ(t, ans, `Step 1: Convert the letters to positions: ${t.map(x=>x+'='+(x.charCodeAt(0)-64)).join(', ')}. Step 2: These positions are 2, 3, 5, 7, 11 in order, the prime numbers. Step 3: The next prime position is ${primes[s+5]+1}, which is the letter ${ans}. Therefore, the answer is ${ans}.`, `letter-series:prime-positions-${s}`,'difficult'); },
  ()=>{ const s=ri(0,4); const t=[0,1,2,3,4].map(i=>L(s+i)+ (s+i*2+1)); const ans=L(s+5)+(s+11);
    const stem='Find the next term in the series: '+t.join(', ')+', ?';
    const distractors=[L(s+5)+(s+10), L(s+6)+(s+11), L(s+5)+(s+12)];
    return buildQ(R,'Series',stem, ans, distractors, `Step 1: The letters move forward by 1 each time: ${t.map(x=>x[0]).join(', ')}. Step 2: The numbers increase by 2 each time: ${t.map(x=>x.slice(1)).join(', ')}. Step 3: The next term combines the next letter ${L(s+5)} with the next number ${s+11}, giving ${ans}. Therefore, the answer is ${ans}.`, `letter-series:letter-number-${s}`,'moderate'); },
  ()=>{ const s=ri(0,3); const t=[0,1,2,3,4].map(i=>L(s+ (Math.pow(2,i)-1))); const ans=L(s+31);
    return letterSeriesQ(t, ans, `Step 1: Convert the letters to positions: ${t.map(x=>x+'='+(x.charCodeAt(0)-64)).join(', ')}. Step 2: The gaps double each time: 1, 2, 4, 8. Step 3: The next gap is 16, giving the letter ${ans} after wrapping around the alphabet. Therefore, the answer is ${ans}.`, `letter-series:doubling-gaps-${s}`,'difficult'); },
  ()=>{ const startDiff=pick([5,6]); const s=ri(0,5); const diffs=[startDiff,startDiff-1,startDiff-2,startDiff-3];
    const pos=[s]; for(const d of diffs) pos.push(pos[pos.length-1]+d); const t=pos.map(p=>L(p)); const ans=L(pos[4]+startDiff-4);
    return letterSeriesQ(t, ans, `Step 1: Convert the letters to positions: ${t.map(x=>x+'='+(x.charCodeAt(0)-64)).join(', ')}. Step 2: The gaps decrease by 1 each time: ${diffs.join(', ')}. Step 3: The next gap is ${startDiff-4}, giving the letter ${ans}. Therefore, the answer is ${ans}.`, `letter-series:gap-decreasing-${startDiff}`,'difficult'); },
  ()=>{ const [d1,d2]=pick([[2,-1],[3,-2],[4,-1],[5,-2]]); const s=ri(2,8);
    const pos=[s, s+d1, s+d1+d2, s+2*d1+d2, s+2*d1+2*d2]; const t=pos.map(p=>L(p)); const ans=L(s+3*d1+2*d2);
    return letterSeriesQ(t, ans, `Step 1: Convert the letters to positions: ${t.map(x=>x+'='+(x.charCodeAt(0)-64)).join(', ')}. Step 2: The gaps alternate: +${d1}, ${d2}, +${d1}, ${d2}. Step 3: The next gap is +${d1}, giving the letter ${ans}. Therefore, the answer is ${ans}.`, `letter-series:alternate-diffs-${d1}-${d2}`,'difficult'); },
  ()=>{ const vowels=['A','E','I','O','U']; const s=ri(0,4); const t=[0,1,2,3].map(i=>vowels[(s+i)%5]); const ans=vowels[(s+4)%5];
    return letterSeriesQ(t, ans, `Step 1: The letters are vowels: ${t.join(', ')}. Step 2: The vowels follow their natural order A, E, I, O, U and then repeat. Step 3: The next vowel in the cycle is ${ans}. Therefore, the answer is ${ans}.`, `letter-series:vowel-cycle-${s}`,'easy'); },
  ()=>{ const cons=['B','C','D','F','G','H','J','K','L','M','N','P','Q','R','S','T','V','W','X','Y','Z']; const s=ri(0,14); const t=cons.slice(s,s+5); const ans=cons[s+5];
    return letterSeriesQ(t, ans, `Step 1: The letters are consonants in alphabetical order, skipping the vowels A, E, I, O, U. Step 2: The sequence runs ${t.join(', ')}. Step 3: The next consonant after ${t[4]} is ${ans}. Therefore, the answer is ${ans}.`, `letter-series:consonants-${s}`,'moderate'); },
  ()=>{ const d=ri(2,4); const s=ri(0,8); const miss=pick([2,3]);
    const full=[0,1,2,3,4,5].map(i=>L(s+i*d)); const ans=full[miss]; const shown=full.map((x,i)=>i===miss?'?':x);
    const stem='Find the missing letter in the series: '+shown.join(', ');
    const distractors=shuffle(['A','B','C','D','F','G','H','J','K','L','M','N','P','Q','R','S','T','U','V','W','X','Y','Z'].filter(x=>x!==ans)).slice(0,3);
    return buildQ(R,'Series',stem, ans, distractors, `Step 1: Convert the known letters to positions: ${full.map((x,i)=>i===miss?'?':x+'='+(x.charCodeAt(0)-64)).join(', ')}. Step 2: Each position increases by ${d}. Step 3: The missing position is ${s+miss*d+1}, which is the letter ${ans}. Therefore, the answer is ${ans}.`, `letter-series:missing-middle-${d}-${miss}`,'moderate'); },
  ()=>{ const step=pick([2,3]); const s=ri(0,4); const diffs=[step,step*2,step*3,step*4];
    const pos=[s]; for(const d of diffs) pos.push(pos[pos.length-1]+d); const t=pos.map(p=>L(p)); const ans=L(pos[4]+step*5);
    return letterSeriesQ(t, ans, `Step 1: Convert the letters to positions: ${t.map(x=>x+'='+(x.charCodeAt(0)-64)).join(', ')}. Step 2: The gaps increase by ${step} each time: ${diffs.join(', ')}. Step 3: The next gap is ${step*5}, giving the letter ${ans}. Therefore, the answer is ${ans}.`, `letter-series:gap-increasing-${step}`,'difficult'); },
  ()=>{ const s=ri(0,2); const pos=[s]; for(let i=0;i<4;i++) pos.push(pos[pos.length-1]*2+1); const t=pos.map(p=>L(p)); const ans=L(pos[4]*2+1);
    return letterSeriesQ(t, ans, `Step 1: Convert the letters to positions: ${t.map(x=>x+'='+(x.charCodeAt(0)-64)).join(', ')}. Step 2: Each position is doubled and then 1 is added. Step 3: The next position is ${pos[4]} × 2 + 1, giving the letter ${ans} after wrapping around the alphabet if needed. Therefore, the answer is ${ans}.`, `letter-series:mul2plus1-${s}`,'difficult'); },
];
/* ================= Seating Arrangement ================= */
function relPosGen(arr, person, dir, steps, circular, facingOutside, facingSouth){
  const n=arr.length; const i=arr.indexOf(person);
  let d = dir==='left' ? -1 : 1;
  if(circular) d = facingOutside ? d : -d;
  else if(facingSouth) d = -d;
  const j = circular ? ((i + d*steps)%n+n)%n : i + d*steps;
  return (j>=0 && j<n) ? arr[j] : null;
}
function seatingQ(kind){
  const circular = kind==='circular' || kind==='circular-outside';
  const facingOutside = kind==='circular-outside';
  const facingSouth = kind==='linear-south';
  const n = circular ? pick([6,8]) : pick([5,6,7]);
  const people = ['A','B','C','D','E','F','G','H'].slice(0,n);
  const arr = shuffle(people);
  const clueFns = [
    ()=>{ const p=pick(arr); return (arr.indexOf(p)===0||arr.indexOf(p)===n-1) && !circular ? `${p} sits at an end.` : null; },
    ()=>{ const p=pick(arr); const q=relPosGen(arr,p,'right',1,circular,facingOutside,facingSouth); return q? `${q} sits immediately to the right of ${p}.` : null; },
    ()=>{ const p=pick(arr); const q=relPosGen(arr,p,'left',1,circular,facingOutside,facingSouth); return q? `${q} sits immediately to the left of ${p}.` : null; },
    ()=>{ const p=pick(arr); const q=relPosGen(arr,p,'right',2,circular,facingOutside,facingSouth); return q? `${q} sits second to the right of ${p}.` : null; },
    ()=>{ const p=pick(arr); const q=relPosGen(arr,p,'left',2,circular,facingOutside,facingSouth); return q? `${q} sits second to the left of ${p}.` : null; },
    ()=>{ const p=pick(arr); const l=relPosGen(arr,p,'left',1,circular,facingOutside,facingSouth), r=relPosGen(arr,p,'right',1,circular,facingOutside,facingSouth); return (l&&r)? `${p} sits immediately between ${l} and ${r}.` : null; },
    ()=>{ if(!circular||n%2!==0) return null; const p=pick(arr); const q=arr[(arr.indexOf(p)+n/2)%n]; return `${p} sits opposite ${q}.`; },
    ()=>{ if(circular || qType==='between-count') return null; const p=arr[0], q=arr[n-1]; return `${p} and ${q} sit at the two ends.`; },
    ()=>{ if(circular||n%2===0) return null; return `${arr[Math.floor(n/2)]} sits in the middle.`; },
    ()=>{ const p=pick(arr); const l=relPosGen(arr,p,'left',1,circular,facingOutside,facingSouth), r=relPosGen(arr,p,'right',1,circular,facingOutside,facingSouth); const q=pick(people.filter(x=>x!==p&&x!==l&&x!==r)); return q? `${p} and ${q} are not neighbours.` : null; },
  ];
  const queryTypes = circular ? ['right','left','opposite','second-right'] : ['right','left','middle','between-count','left-end'];
  const qType = pick(queryTypes.filter(t=> t!=='middle' || n%2===1));
  let queryText, answer;
  const qp = pick(arr);
  if(qType==='right'){ answer=relPosGen(arr,qp,'right',1,circular,facingOutside,facingSouth); queryText=`Who sits immediately to the right of ${qp}?`; }
  else if(qType==='left'){ answer=relPosGen(arr,qp,'left',1,circular,facingOutside,facingSouth); queryText=`Who sits immediately to the left of ${qp}?`; }
  else if(qType==='second-right'){ answer=relPosGen(arr,qp,'right',2,circular,facingOutside,facingSouth); queryText=`Who sits second to the right of ${qp}?`; }
  else if(qType==='opposite'){ answer=arr[(arr.indexOf(qp)+n/2)%n]; queryText=`Who sits opposite ${qp}?`; }
  else if(qType==='middle'){ answer=arr[Math.floor(n/2)]; queryText='Who sits in the middle?'; }
  else if(qType==='between-count'){ const a=arr[0], b=arr[n-1]; answer=String(n-2); queryText=`How many people sit between ${a} and ${b}?`; }
  else { answer=arr[0]; queryText='Who sits at the left end?'; }
  if(!answer) throw new Error('retry');
  const countWord={5:'Five',6:'Six',7:'Seven',8:'Eight'}[n];
  const intro = circular ? `${countWord} people ${people.join(', ')} sit around a circular table facing ${facingOutside?'outside':'the centre'}.` : `${countWord} people ${people.join(', ')} sit in a row facing ${facingSouth?'south':'north'}.`;
  // greedily add clues until solver confirms unique answer
  const clues=[]; const usedClueTexts=new Set();
  const distractors = qType==='between-count' ? [String(n-3),String(n-1),String(n)] : shuffle(people.filter(p=>p!==answer)).slice(0,3);
  const tryBuild=(clueList)=>{
    const stem=intro+' Clues: '+clueList.map((c,i)=>(i+1)+'. '+c).join(' ')+' '+queryText;
    const cand=buildQ(R,'Seating Arrangement',stem, answer, distractors, `Step 1: Place the people using the clues one by one, starting with the fixed positions. Step 2: The arrangement that satisfies every clue is ${arr.join(', ')}${circular?' around the table':' from left to right'}. Step 3: From this arrangement, the answer to the question is ${answer}. Therefore, the answer is ${answer}.`, `seating:${kind}-${n}-${qType}-${clueList.map(c=>c.replace(/[A-Z]/g,'@')).sort().join('|')}`, n>=7?'difficult':'moderate');
    try { const solved=solveQuestion(cand.q); return answerMatches(solved, cand.q[3][cand.q[4]]); } catch(e){ return false; }
  };
  for(let attempt=0; attempt<40 && clues.length<7; attempt++){
    const c=pick(clueFns)();
    if(!c || usedClueTexts.has(c)) continue;
    usedClueTexts.add(c); clues.push(c);
    if(clues.length>=3 && tryBuild(clues)) {
      const stem=intro+' Clues: '+clues.map((x,i)=>(i+1)+'. '+x).join(' ')+' '+queryText;
      return buildQ(R,'Seating Arrangement',stem, answer, distractors, `Step 1: Place the people using the clues one by one, starting with the fixed positions. Step 2: The arrangement that satisfies every clue is ${arr.join(', ')}${circular?' around the table':' from left to right'}. Step 3: From this arrangement, the answer to the question is ${answer}. Therefore, the answer is ${answer}.`, `seating:${kind}-${n}-${qType}-${sha(clues.map(c=>c.replace(/[A-Z]/g,'@')).join('|')).slice(0,8)}`, n>=7?'difficult':'moderate');
    }
  }
  throw new Error('retry');
}
const seatingFamilies = [
  ()=>seatingQ('linear-north'),
  ()=>seatingQ('linear-south'),
  ()=>seatingQ('circular'),
  ()=>seatingQ('circular-outside'),
];

/* ================= Paper-pattern families (IBPS RRB Clerk Prelims, 6 Dec 2025 S1 style) ================= */
const paperSimplificationFamilies = [
  ()=>{ const k=ri(3,9); const A=pick([12,15,20,25,30,35,40,44,45,60]); const B=pick([200,300,400,500,600,750,800,1000]); const part=A*B/100; if(!Number.isInteger(part)) return null; const C=part+k**3;
    return buildQ(Q,'Simplification',`${A}% of ${B} + ?³ = ${C}. Find the value of ?.`, fmt(k), numOptions(k,[1,-1,2,-2]).slice(1),
      `Step 1: ${A}% of ${B} = ${A} × ${B} ÷ 100 = ${part}. Step 2: ?³ = ${C} − ${part} = ${k**3}. Step 3: ? = cube root of ${k**3} = ${k}. Therefore, the answer is ${k}.`,
      `simplification:paper-pct-cube-${A}-${B}-${k}`,'difficult'); },
  ()=>{ const k=ri(9,25); const B=ri(6,24), C=ri(3,9), A=ri(20,180); const D=k*k+A-B*C; if(D<=0) return null;
    return buildQ(Q,'Simplification',`?² + ${A} − ${B} × ${C} = ${D}. Find the value of ?.`, fmt(k), numOptions(k,[1,-1,2,-2]).slice(1),
      `Step 1: ${B} × ${C} = ${B*C}. Step 2: ?² = ${D} + ${B*C} − ${A} = ${k*k}. Step 3: ? = square root of ${k*k} = ${k}. Therefore, the answer is ${k}.`,
      `simplification:paper-sq-mixed-${k}-${A}-${B}-${C}`,'difficult'); },
  ()=>{ const k=ri(12,30); const A=pick([10,15,20,25,30,40,50]), B=pick([200,300,400,600,800]); const p1=A*B/100; const C=pick([10,20,25,40,50]), D=pick([120,160,200,240,300,400]); const p2=C*D/100; const E=k*k-p1-p2; if(!Number.isInteger(p1)||!Number.isInteger(p2)||E<=0||E>80) return null;
    return buildQ(Q,'Simplification',`${A}% of ${B} + ${C}% of ${D} + ${E} = (?)². Find the value of ?.`, fmt(k), numOptions(k,[1,-1,2,-2]).slice(1),
      `Step 1: ${A}% of ${B} = ${p1} and ${C}% of ${D} = ${p2}. Step 2: (?)² = ${p1} + ${p2} + ${E} = ${k*k}. Step 3: ? = square root of ${k*k} = ${k}. Therefore, the answer is ${k}.`,
      `simplification:paper-pct-sum-sq-${A}-${B}-${C}-${D}-${k}`,'difficult'); },
  ()=>{ const k=ri(6,40); const a=pick([1.3,1.7,2.3,3.1,1.5,2.5]); const b=pick([6.5,4.5,3.5,2.5,5.5]); const total100=Math.round(k*a*b*100); const ds=[50,65,75,95,100,125,150,195,200,225,250,300].filter(d=>total100%d===0); if(!ds.length) return null; const d=pick(ds); const c=total100/d/100;
    return buildQ(Q,'Simplification',`? × ${fmt(a)} × ${fmt(b)} = ${fmt(c)} × ${d}. Find the value of ?.`, fmt(k), numOptions(k,[1,-1,2,-2]).slice(1),
      `Step 1: Right side = ${fmt(c)} × ${d} = ${fmt(c*d)}. Step 2: ? × ${fmt(a)} × ${fmt(b)} = ? × ${fmt(a*b)} = ${fmt(c*d)}. Step 3: ? = ${fmt(c*d)} ÷ ${fmt(a*b)} = ${k}. Therefore, the answer is ${k}.`,
      `simplification:paper-decimal-product-${k}-${a}-${b}-${d}`,'difficult'); },
  ()=>{ const k=ri(4,10); const B=pick([8.5,12.5,17,25,34,6.25,4.25]); const A=B*(2**k);
    return buildQ(Q,'Simplification',`${fmt(A)} ÷ ${fmt(B)} = 2^?. Find the value of ?.`, fmt(k), numOptions(k,[1,-1,2,-2]).slice(1),
      `Step 1: First divide the left side: ${fmt(A)} ÷ ${fmt(B)} = ${2**k}. Step 2: Now write ${2**k} as a power of 2: ${2**k} = 2^${k}. Step 3: Comparing 2^? with 2^${k}, the exponents must be equal, so ? = ${k}. Therefore, the answer is ${k}.`,
      `simplification:paper-power2-${k}-${B}`,'difficult'); },
  ()=>{ const a=pick([4,6,8,10,12]), b=pick([6,9,12,15]), T=pick([120,150,180,200,240,300]); const m=pick([2,3]); const frac=pick([{w:'three-fourth',f:3/4},{w:'two-third',f:2/3},{w:'half',f:1/2},{w:'',f:1}]); const ans=T*m*frac.f; if(!Number.isInteger(ans)) return null;
    const stem = frac.w ? `The total cost of ${a} pens and ${b} pencils is Rs. ${T}. What will be ${frac.w} of the total cost of ${a*m} pens and ${b*m} pencils?` : `The total cost of ${a} pens and ${b} pencils is Rs. ${T}. What is the total cost of ${a*m} pens and ${b*m} pencils?`;
    return buildQ(Q,'Simplification',stem, fmt(ans), numOptions(ans,[10,-10,20,-20]).slice(1),
      `Step 1: Notice that ${a*m} pens and ${b*m} pencils are exactly ${m} times the given ${a} pens and ${b} pencils. Step 2: So their total cost is also ${m} times: ${m} × Rs. ${T} = Rs. ${T*m}. Step 3: The required value is ${frac.w?frac.w+' of Rs. ':''}${T*m}, which equals Rs. ${ans}. Therefore, the answer is ${ans}.`,
      `simplification:paper-pens-scale-${a}-${b}-${T}-${m}-${frac.w||'full'}`,'difficult'); },
];
const paperNumberSeriesFamilies = [
  ()=>{ const A=ri(2,30), B=ri(1,9), C=ri(1,4); const terms=[0,1,2,3,4,5].map(i=>A+B*i+C*i*i); const j=ri(1,4); const delta=pick([2,3,4,5,6,7,8,9])*(Math.random()<0.5?-1:1); const shown=terms.slice(); shown[j]+=delta; if(shown[j]<=0) return null;
    const wrong=shown[j]; const others=shown.filter((_,i)=>i!==j); const distractors=shuffle(others).slice(0,3).map(String);
    return buildQ(Q,'Number Series',`Find the wrong number in the series: ${shown.join(', ')}`, fmt(wrong), distractors,
      `Step 1: Check the differences between consecutive terms: ${shown.slice(1).map((t,i)=>t-shown[i]).join(', ')}. Step 2: The correct series follows a pattern where the second differences are constant (${2*C}), giving the series ${terms.join(', ')}. Step 3: The term ${wrong} breaks this pattern, so it is the wrong number. Therefore, the answer is ${wrong}.`,
      `series:paper-wrong-quadratic-${A}-${B}-${C}-${j}-${delta}`,'difficult'); },
  ()=>{ const start=ri(40,220); const r0=ri(2,4); const terms=[start]; for(let i=0;i<5;i++){ const r=r0+i; terms.push(terms[i] + (i%2===0? r*r : -r*r)); } const ans=terms[5]; const shown=terms.slice(0,5);
    return buildQ(Q,'Number Series',`Find the next number in the series: ${shown.join(', ')}, ?`, fmt(ans), numOptions(ans,[2,-2,4,-4]).slice(1),
      `Step 1: Differences: ${shown.slice(1).map((t,i)=>t-shown[i]).join(', ')}. Step 2: The differences are squares with alternating signs: +${r0}², −${r0+1}², +${r0+2}², −${r0+3}². Step 3: Next difference = +${r0+4}² = ${(r0+4)**2}, so next term = ${shown[4]} + ${(r0+4)**2} = ${ans}. Therefore, the answer is ${ans}.`,
      `series:paper-alt-square-diffs-${start}-${r0}`,'difficult'); },
  ()=>{ const primes=[2,3,5,7,11,13,17,19,23,29,31]; const start=ri(60,240); const p0=ri(1,4); const terms=[start]; for(let i=0;i<5;i++){ terms.push(terms[i] + (i%2===0? primes[p0+i] : -primes[p0+i])); } const ans=terms[5]; const shown=terms.slice(0,5);
    return buildQ(Q,'Number Series',`Find the next number in the series: ${shown.join(', ')}, ?`, fmt(ans), numOptions(ans,[2,-2,4,-4]).slice(1),
      `Step 1: Differences: ${shown.slice(1).map((t,i)=>t-shown[i]).join(', ')}. Step 2: The differences are prime numbers with alternating signs: +${primes[p0]}, −${primes[p0+1]}, +${primes[p0+2]}, −${primes[p0+3]}. Step 3: Next difference = +${primes[p0+4]}, so next term = ${shown[4]} + ${primes[p0+4]} = ${ans}. Therefore, the answer is ${ans}.`,
      `series:paper-alt-prime-diffs-${start}-${p0}`,'difficult'); },
];
function diCarsTable(){
  const vals = shuffle([120,160,180,200,240,260,300,320,360,400,420,480]).slice(0,8);
  const data = {A:{cars:vals[0],scooters:vals[1]},B:{cars:vals[2],scooters:vals[3]},C:{cars:vals[4],scooters:vals[5]},D:{cars:vals[6],scooters:vals[7]}};
  const text = `The table shows the number of cars and scooters sold by four companies A, B, C and D. A: Cars ${data.A.cars}, Scooters ${data.A.scooters}. B: Cars ${data.B.cars}, Scooters ${data.B.scooters}. C: Cars ${data.C.cars}, Scooters ${data.C.scooters}. D: Cars ${data.D.cars}, Scooters ${data.D.scooters}.`;
  return {data, text};
}
function diMfTable(){
  const vals = shuffle([60,75,80,90,100,120,125,140,150,160,180,200,240,250,300]).slice(0,8);
  const data = {A:{males:vals[0],females:vals[1]},B:{males:vals[2],females:vals[3]},C:{males:vals[4],females:vals[5]},D:{males:vals[6],females:vals[7]}};
  const text = `The table shows the number of males and females in four companies A, B, C and D. A: Males ${data.A.males}, Females ${data.A.females}. B: Males ${data.B.males}, Females ${data.B.females}. C: Males ${data.C.males}, Females ${data.C.females}. D: Males ${data.D.males}, Females ${data.D.females}.`;
  return {data, text};
}
const paperPercentageFamilies = [
  ()=>{ const {data,text}=diCarsTable(); const X=pick(['A','B','C','D']); const p=pick([10,20,25,30,40]); const ans=data[X].cars*(100-p)/100; if(!Number.isInteger(ans)) return null;
    return buildQ(Q,'Percentage',`${text} Out of the total cars sold by ${X}, ${p}% of the cars are defective. Find the number of non-defective cars sold by ${X}.`, fmt(ans), numOptions(ans,[10,-10,20,-20]).slice(1),
      `Step 1: Cars sold by ${X} = ${data[X].cars}. Step 2: Defective cars = ${p}% of ${data[X].cars} = ${data[X].cars*p/100}. Step 3: Non-defective cars = ${data[X].cars} − ${data[X].cars*p/100} = ${ans}. Therefore, the answer is ${ans}.`,
      `percentage:paper-di-defective-${X}-${p}-${data.A.cars}-${data.B.cars}-${data.C.cars}-${data.D.cars}`,'difficult'); },
  ()=>{ const {data,text}=diCarsTable(); const pairs=[['A','B'],['C','D'],['B','D'],['D','A'],['A','D'],['C','B']]; const [X,Y]=pick(pairs); const ans=data[X].scooters/data[Y].cars*100; if(!Number.isInteger(ans)||ans<20||ans>400) return null;
    return buildQ(Q,'Percentage',`${text} Scooters sold by ${X} is what percentage of the cars sold by ${Y}?`, fmt(ans), numOptions(ans,[5,-5,10,-10]).slice(1),
      `Step 1: Scooters sold by ${X} = ${data[X].scooters} and cars sold by ${Y} = ${data[Y].cars}. Step 2: Required percentage = ${data[X].scooters} ÷ ${data[Y].cars} × 100. Step 3: Percentage = ${ans}%. Therefore, the answer is ${ans}.`,
      `percentage:paper-di-scooter-pct-${X}-${Y}-${data[X].scooters}-${data[Y].cars}`,'difficult'); },
  ()=>{ const {data,text}=diMfTable(); const pairs=[['C','D'],['A','B'],['B','D'],['D','C'],['A','D']]; const [X,Y]=pick(pairs); const ans=data[X].males/data[Y].males*100; if(!Number.isInteger(ans)||ans<20||ans>400) return null;
    return buildQ(Q,'Percentage',`${text} Males in company ${X} is what percentage of males in company ${Y}?`, fmt(ans), numOptions(ans,[5,-5,10,-10]).slice(1),
      `Step 1: Males in company ${X} = ${data[X].males} and males in company ${Y} = ${data[Y].males}. Step 2: Required percentage = ${data[X].males} ÷ ${data[Y].males} × 100. Step 3: Percentage = ${ans}%. Therefore, the answer is ${ans}.`,
      `percentage:paper-di-males-pct-${X}-${Y}-${data[X].males}-${data[Y].males}`,'difficult'); },
  ()=>{ const N=pick([10000,12000,15000,20000,25000,40000]); const P=pick([5,10,12,15,20]); const Qp=pick([5,10,20,25]); const ans=N*(100+P)/100*(100-Qp)/100; if(!Number.isInteger(ans)) return null;
    return buildQ(Q,'Percentage',`The population of a town increases by ${P}% in the first year and decreases by ${Qp}% in the next year. If the present population is ${N}, find the population after two years.`, fmt(ans), numOptions(ans,[100,-100,200,-200]).slice(1),
      `Step 1: Population after the first year = ${N} × ${100+P} ÷ 100 = ${N*(100+P)/100}. Step 2: Population after the second year = ${N*(100+P)/100} × ${100-Qp} ÷ 100. Step 3: Population = ${ans}. Therefore, the answer is ${ans}.`,
      `percentage:paper-population-${N}-${P}-${Qp}`,'difficult'); },
];
const paperAverageFamilies = [
  ()=>{ const {data,text}=diCarsTable(); const sum=data.A.scooters+data.B.scooters+data.C.scooters+data.D.scooters; if(sum%4!==0) return null; const ans=sum/4;
    return buildQ(Q,'Average',`${text} Find the average number of scooters sold by all the companies.`, fmt(ans), numOptions(ans,[5,-5,10,-10]).slice(1),
      `Step 1: Total scooters sold = ${data.A.scooters} + ${data.B.scooters} + ${data.C.scooters} + ${data.D.scooters} = ${sum}. Step 2: Number of companies = 4. Step 3: Average = ${sum} ÷ 4 = ${ans}. Therefore, the answer is ${ans}.`,
      `average:paper-di-scooters-${data.A.scooters}-${data.B.scooters}-${data.C.scooters}-${data.D.scooters}`,'difficult'); },
  ()=>{ const {data,text}=diMfTable(); const sum=data.A.males+data.B.males+data.C.males; if(sum%3!==0) return null; const ans=sum/3;
    return buildQ(Q,'Average',`${text} Find the average number of males in companies A, B and C.`, fmt(ans), numOptions(ans,[5,-5,10,-10]).slice(1),
      `Step 1: Males in A, B and C are ${data.A.males}, ${data.B.males} and ${data.C.males}. Step 2: Total = ${data.A.males} + ${data.B.males} + ${data.C.males} = ${sum}. Step 3: Average = ${sum} ÷ 3 = ${ans}. Therefore, the answer is ${ans}.`,
      `average:paper-di-males-${data.A.males}-${data.B.males}-${data.C.males}`,'difficult'); },
  ()=>{ const A1=pick([28,35,42,49,56]), B1=pick([36,45,54,63,72]); const Y=pick([4,5,6,7,8]); if(A1<=Y||B1<=Y) return null; const g1=gcd(A1,B1), g2=gcd(A1-Y,B1-Y); const a=A1/g1, b=B1/g1, c=(A1-Y)/g2, d=(B1-Y)/g2; if(a===c&&b===d) return null; const ask=pick(['A','B','sum']); const ans= ask==='A'?A1:ask==='B'?B1:A1+B1; const askText= ask==='sum'?'Find the sum of their present ages.':`Find the present age of ${ask}.`;
    return buildQ(Q,'Average',`The present ages of A and B are in the ratio ${a} : ${b}, respectively. ${Y} years ago, the ratio of their ages was ${c} : ${d}. ${askText}`, fmt(ans), numOptions(ans,[2,-2,4,-4]).slice(1),
      `Step 1: Let the present ages be ${a}x and ${b}x years. Step 2: ${Y} years ago, (${a}x − ${Y}) ÷ (${b}x − ${Y}) = ${c} ÷ ${d}, which gives x = ${g1}. Step 3: Present ages are ${A1} and ${B1} years, so the required value is ${ans}. Therefore, the answer is ${ans}.`,
      `average:paper-ages-${A1}-${B1}-${Y}-${ask}`,'difficult'); },
  ()=>{ const T=pick([36,44,52,60,68,76,84]); const D=pick([4,6,8,10,12]); if((T+D)%2!==0) return null; const milk=(T+D)/2;
    return buildQ(Q,'Average',`A ${T}-litre mixture contains milk and water. The quantity of milk is ${D} litres more than that of water. Find the quantity of milk in the mixture.`, fmt(milk), numOptions(milk,[2,-2,4,-4]).slice(1),
      `Step 1: Let the quantity of water be x litres, so milk = x + ${D} litres. Step 2: x + (x + ${D}) = ${T}, so 2x = ${T-D} and x = ${(T-D)/2}. Step 3: Milk = ${(T-D)/2} + ${D} = ${milk} litres. Therefore, the answer is ${milk}.`,
      `average:paper-mixture-diff-${T}-${D}`,'difficult'); },
  ()=>{ const r=pick([3,4,5,7]), q=pick([1,2,3]); if(r<=q) return null; const unit=pick([6,8,10,12]); const T=(r+q)*unit; const ans=(r-q)*unit;
    return buildQ(Q,'Average',`A ${T}-litre mixture contains milk and water in the ratio ${r} : ${q}. How many litres of water should be added to make the ratio of milk to water 1 : 1?`, fmt(ans), numOptions(ans,[2,-2,4,-4]).slice(1),
      `Step 1: Milk = ${T} × ${r} ÷ ${r+q} = ${r*unit} litres and water = ${T} × ${q} ÷ ${r+q} = ${q*unit} litres. Step 2: For a 1 : 1 ratio, water must equal milk, that is ${r*unit} litres. Step 3: Water to be added = ${r*unit} − ${q*unit} = ${ans} litres. Therefore, the answer is ${ans}.`,
      `average:paper-mixture-ratio-${T}-${r}-${q}`,'difficult'); },
  ()=>{ const avg=pick([96,104,106,112,118,124]); const ans=avg+3;
    return buildQ(Q,'Average',`The average of three consecutive even numbers is ${avg}. Find the average of the second largest and the largest of these numbers.`, fmt(ans), numOptions(ans,[2,-2,4,-4]).slice(1),
      `Step 1: The middle number equals the average, so the numbers are ${avg-2}, ${avg} and ${avg+2}. Step 2: The second largest and largest are ${avg} and ${avg+2}. Step 3: Their average = (${avg} + ${avg+2}) ÷ 2 = ${ans}. Therefore, the answer is ${ans}.`,
      `average:paper-consecutive-even-${avg}`,'difficult'); },
];
const paperProfitLossFamilies = [
  ()=>{ const X=pick([2000,3000,4000,5000,6000]), Y=pick([3000,4000,5000,6000,8000]); const mo=pick([3,4,6,8]); const who=pick(['A','B']); const act=pick(['withdrew','added']); const base= who==='A'?X:Y; const Z=pick([500,1000,1500,2000]); if(act==='withdrew'&&Z>=base) return null;
    let capA=X*12, capB=Y*12; if(who==='A') capA = act==='withdrew'? X*mo+(X-Z)*(12-mo) : X*mo+(X+Z)*(12-mo); else capB = act==='withdrew'? Y*mo+(Y-Z)*(12-mo) : Y*mo+(Y+Z)*(12-mo);
    const g=gcd(capA,capB); const unit=pick([100,200,250,500]); const P=(capA+capB)/g*unit; const ask=pick(['A','B']); const ans=P*(ask==='A'?capA:capB)/(capA+capB); if(!Number.isInteger(ans)) return null;
    return buildQ(Q,'Profit & Loss',`A and B started a business with investments of Rs. ${X} and Rs. ${Y} respectively. After ${mo} months, ${who} ${act} Rs. ${Z}. If the total profit at the end of the year is Rs. ${P}, find ${ask}'s share of the profit.`, fmt(ans), numOptions(ans,[100,-100,200,-200]).slice(1),
      `Step 1: Capital-months of A = ${capA} and of B = ${capB}, so the profit ratio is ${capA/g} : ${capB/g}. Step 2: Total ratio parts = ${capA/g} + ${capB/g} = ${(capA+capB)/g}. Step 3: ${ask}'s share = ${P} × ${ask==='A'?capA/g:capB/g} ÷ ${(capA+capB)/g} = Rs. ${ans}. Therefore, the answer is ${ans}.`,
      `profitloss:paper-partnership-${X}-${Y}-${mo}-${who}-${act}-${Z}-${ask}`,'difficult'); },
];
const paperCodingFamilies = [
  ()=>{ const pool=shuffle(['mat','table','brown','metal','glasses','kept','under','box','river','stone','light','house','chair','door','book','pen','green','field','water','cloud']).slice(0,8);
    const codePool=shuffle(['uy','ir','ps','ks','ko','re','ym','ef','gt','ab','cd','mn','pq','st','vw','xy','jk','lm','no','qr']).slice(0,8);
    const map={}; pool.forEach((w,i)=>map[w]=codePool[i]);
    const [w0,w1,w2,w3,w4,w5,w6,w7]=pool;
    const sentences=[ [w0,w1,w2,w3], [w1,w4,w5], [w2,w4,w6,w7], [w5,w6,w0] ];
    const sentText = sentences.map(s=>`'${s.join(' ')}' is coded as '${shuffle(s.map(w=>map[w])).join(' ')}'`).join('. ');
    const kind=pick(['phrase2','phrase3','word','pair']);
    let query, ans, distractors, expl;
    if(kind==='phrase2'){ const ws=[w1,w5]; ans=ws.map(w=>map[w]).join(' '); query=`What is the code for '${ws.join(' ')}'?`;
      distractors=shuffle([ [map[w0],map[w4]].join(' '), [map[w2],map[w6]].join(' '), [map[w1],map[w4]].join(' '), [map[w3],map[w7]].join(' ') ]).slice(0,3);
      expl=`Step 1: Compare the sentences to find each word's code: '${w1}' appears in the first and second sentences, giving code '${map[w1]}'. Step 2: '${w5}' appears in the second and fourth sentences, giving code '${map[w5]}'. Step 3: So '${ws.join(' ')}' is coded as '${ans}'. Therefore, the answer is ${ans}.`; }
    else if(kind==='phrase3'){ const ws=[w0,w4,w6]; ans=ws.map(w=>map[w]).join(' '); query=`What is the code for '${ws.join(' ')}'?`;
      distractors=shuffle([ [map[w1],map[w5],map[w2]].join(' '), [map[w6],map[w0],map[w5]].join(' '), [map[w3],map[w7],map[w1]].join(' '), [map[w2],map[w4],map[w5]].join(' ') ]).slice(0,3);
      expl=`Step 1: Compare the sentences: '${w0}' is common to the first and fourth sentences, so its code is '${map[w0]}'. Step 2: '${w4}' is common to the second and third sentences, so its code is '${map[w4]}', and '${w6}' is common to the third and fourth sentences, so its code is '${map[w6]}'. Step 3: So '${ws.join(' ')}' is coded as '${ans}'. Therefore, the answer is ${ans}.`; }
    else if(kind==='word'){ const c=map[w4]; ans=w4; query=`Which word is coded as '${c}'?`;
      distractors=shuffle(pool.filter(w=>w!==w4)).slice(0,3);
      expl=`Step 1: The code '${c}' appears in the second and third sentences. Step 2: The only word common to the second and third sentences is '${w4}'. Step 3: So '${c}' is the code for '${w4}'. Therefore, the answer is ${ans}.`; }
    else { const cs=[map[w2],map[w6]]; ans=`${w2} ${w6}`; query=`Which pair of words is coded as '${cs.join(' ')}'?`;
      distractors=shuffle([ `${w0} ${w4}`, `${w6} ${w4}`, `${w1} ${w5}`, `${w3} ${w7}` ]).slice(0,3);
      expl=`Step 1: '${map[w2]}' appears in the first and third sentences, whose common word is '${w2}'. Step 2: '${map[w6]}' appears in the third and fourth sentences, whose common word is '${w6}'. Step 3: So '${cs.join(' ')}' codes the pair '${ans}'. Therefore, the answer is ${ans}.`; }
    return buildQ(R,'Coding-Decoding',`${sentText}. ${query}`, ans, distractors, expl,
      `coding:paper-sentence-set-${kind}-${pool.join('-')}`,'difficult'); },
];
const paperSeriesFamilies = [
  ()=>{ const d=pick([2,3,4]); const starts=shuffle([1,3,5,7,9,11,13,15]).slice(0,4); const triples=starts.map(st=>String.fromCharCode(64+st)+String.fromCharCode(64+st+d)+String.fromCharCode(64+st+2*d)); const oddStart=pick([2,4,6,8,10,12,14,16,18].filter(st=>st+2*d+1<=26)); const odd=String.fromCharCode(64+oddStart)+String.fromCharCode(64+oddStart+d)+String.fromCharCode(64+oddStart+2*d+1); if(triples.includes(odd)) return null;
    const opts=shuffle([...triples.slice(0,3), odd]); const shown=shuffle([...triples, odd]);
    return buildQ(R,'Series',`Find the odd one out: ${shown.join(', ')}`, odd, triples.slice(0,3),
      `Step 1: In ${triples[0]}, the letters increase by ${d} each time (${triples[0][0]} to ${triples[0][1]} is +${d}, ${triples[0][1]} to ${triples[0][2]} is +${d}). Step 2: The same +${d}, +${d} pattern holds for ${triples[1]}, ${triples[2]} and ${triples[3]}. Step 3: In ${odd}, the gaps are +${d} and +${2*d+1-d}, which breaks the pattern. Therefore, the answer is ${odd}.`,
      `series:paper-odd-one-out-${d}-${odd}`,'difficult'); },
  ()=>{ const words=['TROUBLE','COMPUTER','REASONING','QUESTION','PRACTICE','ALPHABET','MOUNTAIN','CAPTURE','GARDEN','JOURNEY','LIBRARY','MYSTERY','PICTURE','SCIENCE','WEATHER','DIAMOND','ELEPHANT','FESTIVAL']; const w=pick(words); let cnt=0; const pairList=[];
    for(let i=0;i<w.length;i++) for(let j=i+1;j<w.length;j++) if((j-i-1)===Math.abs(w.charCodeAt(j)-w.charCodeAt(i))-1){ cnt++; pairList.push(w[i]+w[j]); }
    if(cnt<1) return null;
    return buildQ(R,'Series',`In the word '${w}', how many pairs of letters have the same number of letters between them in the word as in the English alphabet?`, fmt(cnt), numOptions(cnt,[1,-1,2]).slice(1),
      `Step 1: Check every pair of letters in ${w} and compare the letters between them in the word with their distance in the alphabet. Step 2: The pairs that match are: ${pairList.join(', ')}. Step 3: There are ${cnt} such pair${cnt===1?'':'s'}. Therefore, the answer is ${cnt}.`,
      `series:paper-letter-pairs-${w}`,'difficult'); },
  ()=>{ const pool=shuffle(['SUN','EAT','DOG','ANT','JAM','CAT','EGG','HEN','INK','LOG','MAP','NET','OWL','PIG','RAT','SKY','TOP','VAN','WEB','YAK']).slice(0,5); const sorted=[...pool].sort(); const kind=pick(['right3','left2','letter']);
    let query, ans, distractors, expl;
    if(kind==='right3'){ ans=sorted[2]; query='If all the words are arranged alphabetically from left to right, which word will become third from the right end?'; distractors=sorted.filter(w=>w!==ans).slice(0,3);
      expl=`Step 1: Arrange the words alphabetically: ${sorted.join(', ')}. Step 2: Counting from the right end: ${sorted[4]} is first, ${sorted[3]} is second and ${sorted[2]} is third. Step 3: So the third word from the right is ${ans}. Therefore, the answer is ${ans}.`; }
    else if(kind==='left2'){ ans=sorted[1]; query='If all the words are arranged alphabetically from left to right, which word will become second from the left end?'; distractors=sorted.filter(w=>w!==ans).slice(0,3);
      expl=`Step 1: Arrange the words alphabetically: ${sorted.join(', ')}. Step 2: The first word from the left is ${sorted[0]} and the second is ${sorted[1]}. Step 3: So the second word from the left is ${ans}. Therefore, the answer is ${ans}.`; }
    else { ans=sorted[1][0]; query='If all the words are arranged alphabetically from left to right, what is the first letter of the word which is second from the left end?'; distractors=shuffle(sorted.filter(w=>w!==sorted[1]).map(w=>w[0])).slice(0,3);
      expl=`Step 1: Arrange the words alphabetically: ${sorted.join(', ')}. Step 2: The second word from the left is ${sorted[1]}. Step 3: Its first letter is ${ans}. Therefore, the answer is ${ans}.`; }
    return buildQ(R,'Series',`Five 3-letter words are given: ${pool.join(', ')}. ${query}`, ans, distractors, expl,
      `series:paper-word-arrange-${kind}-${pool.join('-')}`,'difficult'); },
];
function permsOf(arr){ if(arr.length<=1) return [arr]; const out=[]; for(let i=0;i<arr.length;i++){ const rest=[...arr.slice(0,i),...arr.slice(i+1)]; for(const p of permsOf(rest)) out.push([arr[i],...p]); } return out; }
const paperSeatingFamilies = [
  ()=>{ const people=['A','B','C','D','E','F','G']; const ladder=['CEO','COO','GM','AGM','Manager','AM','Executive']; const order=shuffle(people); const pos=p=>order.indexOf(p);
    const cluePool=[];
    for(const x of people) for(const y of people){ if(x===y) continue; const d=pos(x)-pos(y);
      if(d>0) cluePool.push({text:`${x} is ${d} designations junior to ${y}`, fn:a=>a.indexOf(x)===a.indexOf(y)+d});
      if(d<0) cluePool.push({text:`${x} is ${-d} designations senior to ${y}`, fn:a=>a.indexOf(x)===a.indexOf(y)+d});
      if(d===1) cluePool.push({text:`${x} is designated immediately junior to ${y}`, fn:a=>a.indexOf(x)===a.indexOf(y)+1});
      if(Math.abs(d)===3) cluePool.push({text:`Two persons are designated between ${x} and ${y}`, fn:a=>Math.abs(a.indexOf(x)-a.indexOf(y))===3});
      if(Math.abs(d)===2) cluePool.push({text:`One person is designated between ${x} and ${y}`, fn:a=>Math.abs(a.indexOf(x)-a.indexOf(y))===2});
    }
    const clues=shuffle(cluePool).slice(0,5);
    const valid=permsOf(people).filter(a=>clues.every(c=>c.fn(a)));
    if(valid.length===0||valid.length>40) return null;
    const kind=pick(['whoAM','desig','juniorCount','senior2']); let query, ans, ansFn, distractors;
    if(kind==='whoAM'){ const des=pick(ladder); ansFn=a=>a[ladder.indexOf(des)]; query=`Who is designated as ${des}?`; }
    else if(kind==='desig'){ const p=pick(people); ansFn=a=>ladder[a.indexOf(p)]; query=`What is the designation of ${p}?`; }
    else if(kind==='juniorCount'){ const p=pick(people); ansFn=a=>String(6-a.indexOf(p)); query=`How many persons are designated junior to ${p}?`; }
    else { const p=order[ri(2,6)]; ansFn=a=>a[a.indexOf(p)-2]; query=`Who is 2 designations senior to ${p}?`; }
    const answers=[...new Set(valid.map(ansFn))]; if(answers.length!==1) return null; ans=answers[0];
    distractors = kind==='juniorCount' ? numOptions(Number(ans),[1,-1,2]).slice(1) : kind==='desig' ? shuffle(ladder.filter(d=>d!==ans)).slice(0,3) : shuffle(people.filter(p=>p!==ans)).slice(0,3);
    const stem=`Seven persons A, B, C, D, E, F and G are designated at different designations in a company. The designations in decreasing order of seniority are CEO, COO, GM, AGM, Manager, AM and Executive. ${clues.map(c=>c.text).join('. ')}. ${query}`;
    return buildQ(R,'Seating Arrangement',stem, String(ans), distractors,
      `Step 1: Use the clues one by one to fix the seniority order from CEO (seniormost) to Executive (juniormost). Step 2: The order that satisfies every clue is: ${order.map((p,i)=>p+' ('+ladder[i]+')').join(', ')}. Step 3: From this order, the answer to the question is ${ans}. Therefore, the answer is ${ans}.`,
      `seating:paper-designation-${order.join('')}-${kind}`,'difficult'); },
  ()=>{ const people=['A','B','C','D','E','F']; const slots=['7th March','24th March','7th April','24th April','7th May','24th May']; const order=shuffle(people); const pos=p=>order.indexOf(p);
    const cluePool=[];
    for(const x of people) for(const y of people){ if(x===y) continue; const d=pos(x)-pos(y);
      if(d===1) cluePool.push({text:`${x} was born immediately after ${y}`, fn:a=>a.indexOf(x)===a.indexOf(y)+1});
      if(d===-1) cluePool.push({text:`${x} was born immediately before ${y}`, fn:a=>a.indexOf(x)===a.indexOf(y)-1});
      if(Math.abs(d)===2) cluePool.push({text:`One person was born between ${x} and ${y}`, fn:a=>Math.abs(a.indexOf(x)-a.indexOf(y))===2});
      if(Math.abs(d)===3) cluePool.push({text:`Two persons were born between ${x} and ${y}`, fn:a=>Math.abs(a.indexOf(x)-a.indexOf(y))===3});
      if(d<0) cluePool.push({text:`${x} was born before ${y}.`, fn:a=>a.indexOf(x)<a.indexOf(y)});
      if(d>0) cluePool.push({text:`${x} was born after ${y}.`, fn:a=>a.indexOf(x)>a.indexOf(y)});
    }
    for(const p of people) cluePool.push({text:`${p} was born on ${slots[pos(p)]}`, fn:a=>a.indexOf(p)===pos(p)});
    const clues=shuffle(cluePool).slice(0,4);
    const valid=permsOf(people).filter(a=>clues.every(c=>c.fn(a)));
    if(valid.length===0||valid.length>60) return null;
    const kind=pick(['whoSlot','afterCount','before','after']); let query, ansFn;
    if(kind==='whoSlot'){ const sl=pick(slots); ansFn=a=>a[slots.indexOf(sl)]; query=`Who was born on ${sl}?`; }
    else if(kind==='afterCount'){ const p=pick(people); ansFn=a=>String(5-a.indexOf(p)); query=`How many persons were born after ${p}?`; }
    else if(kind==='before'){ const p=order[ri(1,5)]; ansFn=a=>a[a.indexOf(p)-1]; query=`Who was born immediately before ${p}?`; }
    else { const p=order[ri(0,4)]; ansFn=a=>a[a.indexOf(p)+1]; query=`Who was born immediately after ${p}?`; }
    const answers=[...new Set(valid.map(ansFn))]; if(answers.length!==1) return null; const ans=answers[0];
    const distractors = kind==='afterCount' ? numOptions(Number(ans),[1,-1,2]).slice(1) : shuffle(people.filter(p=>p!==ans)).slice(0,3);
    const stem=`Six persons A, B, C, D, E and F were born on two different dates 7th and 24th of the months March, April and May of the same year. ${clues.map(c=>c.text).join('. ')}. ${query}`;
    return buildQ(R,'Seating Arrangement',stem, String(ans), distractors,
      `Step 1: Arrange the birth dates in order: 7th March, 24th March, 7th April, 24th April, 7th May, 24th May. Step 2: The arrangement satisfying every clue is: ${order.map((p,i)=>p+' ('+slots[i]+')').join(', ')}. Step 3: From this arrangement, the answer is ${ans}. Therefore, the answer is ${ans}.`,
      `seating:paper-date-${order.join('')}-${kind}`,'difficult'); },
  ()=>{ const people=['A','B','C','D','E','F']; const order=shuffle(people); const pos=p=>order.indexOf(p);
    const clues=[];
    for(let i=0;i<5;i++) clues.push({text:`${order[i]} is taller than ${order[i+1]}.`, fn:a=>a.indexOf(order[i])<a.indexOf(order[i+1])});
    clues.push({text:`${order[2]} is taller than ${order[4]} but shorter than ${order[0]}.`, fn:a=>a.indexOf(order[0])<a.indexOf(order[2])&&a.indexOf(order[2])<a.indexOf(order[4])});
    const H2=pick([178,180,181,182,184]); const H4=H2-pick([6,7,8,9]); const ordW=['first','second','third','fourth','fifth'];
    const anchorText=`The height of the 2nd tallest person is ${H2} cm. The third shortest person is ${H4} cm.`;
    const kind=pick(['shorterCount','secondShortest','possibleHeight']); let query, ans, distractors;
    const orderText=order.join(' > ');
    if(kind==='shorterCount'){ const p=order[ri(0,3)]; ans=String(5-pos(p)); query=`How many persons are shorter than ${p}?`; distractors=numOptions(Number(ans),[1,-1,2]).slice(1); }
    else if(kind==='secondShortest'){ ans=order[4]; query='Who is the second shortest?'; distractors=shuffle(people.filter(p=>p!==ans)).slice(0,3); }
    else { const p=order[2]; ans=String(H4+2); query=`What will be the possible height of ${p}?`; distractors=[String(H2+2), String(H4-3), String(H4-12)]; }
    const stem=`Six persons A, B, C, D, E and F have different heights (in cm). ${clues.map(c=>c.text).join(' ')} ${anchorText} ${query}`;
    return buildQ(R,'Seating Arrangement',stem, String(ans), distractors,
      `Step 1: From the taller/shorter clues, the height order from tallest to shortest is ${orderText}. Step 2: The 2nd tallest (${order[1]}) is ${H2} cm and the third shortest (${order[3]}) is ${H4} cm. Step 3: Using this order, the answer to the question is ${ans}. Therefore, the answer is ${ans}.`,
      `seating:paper-height-${order.join('')}-${kind}-${H2}`,'difficult'); },
];
const paperBloodFamilies = [
  ()=>{ const L=shuffle(['A','B','C','D','E','F','G']); const [GF,GM,S1,D1,W1,GS1,GS2]=L;
    const clues=shuffle([
      `${S1} is the son of ${GM}`,
      `${W1} is the wife of ${S1}`,
      `${GS1} is the son of ${W1}`,
      `${GF} is the grandfather of ${GS1}`,
      `${D1} is the daughter of ${GF}`,
      `${GF} is the spouse of ${GM}`,
      `${GS2} is the daughter of ${S1}`,
      `${D1} is the sister of ${S1}`,
    ]);
    const rels=[
      [W1,GM,'Daughter-in-law'],[GS1,D1,'Nephew'],[D1,W1,'Sister-in-law'],[GF,GS1,'Grandfather'],[S1,GS1,'Father'],[GS2,GM,'Granddaughter'],[W1,D1,'Sister-in-law'],[D1,GS1,'Aunt'],[GM,W1,'Mother-in-law'],[GS1,GF,'Grandson'],[S1,GM,'Son'],[D1,GF,'Daughter'],
    ];
    const kind=pick(['direct','direct','inner']);
    let query, ans, expl;
    if(kind==='inner'){ const [x,y,r]=pick([[GS1,D1,'Nephew'],[GS2,D1,'Niece'],[D1,GS1,'Aunt']]); const mid=W1; ans=r; query=`How is ${x} related to sister-in-law of ${D1}?`;
      expl=`Step 1: ${W1} is the wife of ${S1}, and ${D1} is the sister of ${S1}, so ${W1} is the sister-in-law of ${D1}. Step 2: ${x} is the ${x===GS2?'daughter':'son'} of ${S1} and ${W1}. Step 3: So ${x} is the ${r.toLowerCase()} of ${W1}. Therefore, the answer is ${ans}.`; }
    else { const [x,y,r]=pick(rels); ans=r; query=`How is ${x} related to ${y}?`;
      expl=`Step 1: Build the family tree: ${GF} and ${GM} are spouses; ${S1} and ${D1} are their children; ${W1} is the wife of ${S1}; ${GS1} and ${GS2} are the children of ${S1} and ${W1}. Step 2: Locate ${x} and ${y} in this tree. Step 3: ${x} is the ${r.toLowerCase()} of ${y}. Therefore, the answer is ${ans}.`; }
    const allRels=['Father','Mother','Son','Daughter','Brother','Sister','Grandfather','Grandmother','Grandson','Granddaughter','Uncle','Aunt','Nephew','Niece','Father-in-law','Mother-in-law','Son-in-law','Daughter-in-law','Brother-in-law','Sister-in-law'];
    const distractors=shuffle(allRels.filter(r=>r!==ans)).slice(0,3);
    const stem=`Study the information carefully and answer the question given below. ${clues.join('. ')}. ${query}`;
    return buildQ(R,'Blood Relation',stem, ans, distractors, expl,
      `blood:paper-family-puzzle-${L.join('')}-${kind}-${ans}`,'difficult'); },
];
const paperProfitLossFamilies2 = [
  ()=>{ const M=pick([25,30,40,50,60]); const P=pick([4,10,12,15,20,25]); const disc=(1-(100+P)/(100+M))*100; if(!Number.isInteger(disc)||disc<=0) return null;
    return buildQ(Q,'Profit & Loss',`A shopkeeper marks his goods ${M}% above the cost price and earns a profit of ${P}%. Find the discount percentage allowed by him.`, fmt(disc), numOptions(disc,[2,-2,4,-4]).slice(1),
      `Step 1: Let the cost price be Rs. 100, so the marked price is Rs. ${100+M}. Step 2: With ${P}% profit, the selling price is Rs. ${100+P}. Step 3: Discount percent = (${100+M} − ${100+P}) ÷ ${100+M} × 100 = ${disc}%. Therefore, the answer is ${disc}.`,
      `profitloss:paper-markup-discount-${M}-${P}`,'difficult'); },
  ()=>{ const CP=pick([400,500,600,800,1000,1200,1500,2000]); const D=pick([10,20,25,40]); const P=pick([10,20,25,50]); const mp=CP*(100+P)/(100-D); if(!Number.isInteger(mp)) return null;
    return buildQ(Q,'Profit & Loss',`At what price should he mark an article costing Rs. ${CP} so that after allowing a discount of ${D}% he earns a profit of ${P}%?`, fmt(mp), numOptions(mp,[20,-20,40,-40]).slice(1),
      `Step 1: Required selling price = ${CP} × ${100+P} ÷ 100 = Rs. ${CP*(100+P)/100}. Step 2: This selling price is ${100-D}% of the marked price. Step 3: Marked price = ${CP*(100+P)/100} × 100 ÷ ${100-D} = Rs. ${mp}. Therefore, the answer is ${mp}.`,
      `profitloss:paper-mark-price-${CP}-${D}-${P}`,'difficult'); },
  ()=>{ const SP=pick([990,1200,1500,1800,2400,3000]); const P=pick([10,20,25]); const L=pick([10,20,25]); const total=SP*100/(100+P)+SP*100/(100-L); if(!Number.isInteger(total)) return null;
    return buildQ(Q,'Profit & Loss',`Two articles are sold at Rs. ${SP} each, one at a profit of ${P}% and the other at a loss of ${L}%. Find the total cost price of both articles.`, fmt(total), numOptions(total,[50,-50,100,-100]).slice(1),
      `Step 1: Cost price of the first article = ${SP} × 100 ÷ ${100+P} = Rs. ${SP*100/(100+P)}. Step 2: Cost price of the second article = ${SP} × 100 ÷ ${100-L} = Rs. ${SP*100/(100-L)}. Step 3: Total cost price = ${SP*100/(100+P)} + ${SP*100/(100-L)} = Rs. ${total}. Therefore, the answer is ${total}.`,
      `profitloss:paper-two-articles-cp-${SP}-${P}-${L}`,'difficult'); },
  ()=>{ const CP1=pick([800,1000,1200,1500,2000]); const CP2=pick([600,900,1000,1400,1800]); const P=pick([10,15,20,25]); const L=pick([5,10,15,20]); const net=CP1*P/100-CP2*L/100; if(!Number.isInteger(net)||net<=0) return null;
    return buildQ(Q,'Profit & Loss',`Two articles are bought at Rs. ${CP1} and Rs. ${CP2}. The first is sold at a profit of ${P}% and the second at a loss of ${L}%. Find the net profit in rupees.`, fmt(net), numOptions(net,[10,-10,20,-20]).slice(1),
      `Step 1: Profit on the first article = ${P}% of ${CP1} = Rs. ${CP1*P/100}. Step 2: Loss on the second article = ${L}% of ${CP2} = Rs. ${CP2*L/100}. Step 3: Net profit = ${CP1*P/100} − ${CP2*L/100} = Rs. ${net}. Therefore, the answer is ${net}.`,
      `profitloss:paper-two-articles-net-${CP1}-${CP2}-${P}-${L}`,'difficult'); },
  ()=>{ const MP=pick([800,1000,1200,1500,2000,2500]); const d1=pick([10,20,25]), d2=pick([5,10,15,20]); const disc=MP-MP*(1-d1/100)*(1-d2/100); if(!Number.isInteger(disc)) return null;
    return buildQ(Q,'Profit & Loss',`An article marked at Rs. ${MP} is sold after two successive discounts of ${d1}% and ${d2}%. Find the total discount amount in rupees.`, fmt(disc), numOptions(disc,[10,-10,20,-20]).slice(1),
      `Step 1: After the first discount, price = ${MP} × ${100-d1} ÷ 100 = Rs. ${MP*(100-d1)/100}. Step 2: After the second discount, price = ${MP*(100-d1)/100} × ${100-d2} ÷ 100 = Rs. ${MP*(1-d1/100)*(1-d2/100)}. Step 3: Total discount = ${MP} − ${MP*(1-d1/100)*(1-d2/100)} = Rs. ${disc}. Therefore, the answer is ${disc}.`,
      `profitloss:paper-successive-discount-${MP}-${d1}-${d2}`,'difficult'); },
];
const paperInterestFamilies = [
  ()=>{ const P=pick([5000,8000,10000,12000,15000,20000,25000]); const r=pick([5,8,10,12,15,20]); const diff=P*Math.pow(r/100,2)*(300+r)/100; if(!Number.isInteger(diff)) return null;
    return buildQ(Q,'Simple & Compound Interest',`Find the difference between compound interest and simple interest on Rs. ${P} at ${r}% per annum for 3 years.`, fmt(diff), numOptions(diff,[10,-10,20,-20]).slice(1),
      `Step 1: Simple interest for 3 years = ${P} × ${r} × 3 ÷ 100 = Rs. ${P*r*3/100}. Step 2: Compound interest = ${P} × [(1 + ${r}/100)³ − 1] = Rs. ${Math.round(P*(Math.pow(1+r/100,3)-1)*100)/100}. Step 3: Difference = ${Math.round(P*(Math.pow(1+r/100,3)-1)*100)/100} − ${P*r*3/100} = Rs. ${diff}. Therefore, the answer is ${diff}.`,
      `interest:paper-ci-si-3yr-${P}-${r}`,'difficult'); },
  ()=>{ const P=pick([8000,10000,16000,20000,25000,40000]); const r=pick([8,10,12,16,20]); const t=pick([1,2]); const amt=P*Math.pow(1+r/200,2*t); if(!Number.isInteger(amt)) return null;
    return buildQ(Q,'Simple & Compound Interest',`Find the amount on Rs. ${P} at ${r}% per annum compounded half-yearly for ${t} year${t>1?'s':''}.`, fmt(amt), numOptions(amt,[50,-50,100,-100]).slice(1),
      `Step 1: Half-yearly rate = ${r} ÷ 2 = ${r/2}% and number of half-years = ${2*t}. Step 2: Amount = ${P} × (1 + ${r/2}/100)^${2*t}. Step 3: Amount = Rs. ${amt}. Therefore, the answer is ${amt}.`,
      `interest:paper-half-yearly-${P}-${r}-${t}`,'difficult'); },
  ()=>{ const P=pick([6000,8000,10000,12000,15000,20000]); const r=pick([10,12,15,20]); const t=pick([2,3]); const ci=P*(Math.pow(1+r/100,t)-1); if(!Number.isInteger(ci)) return null;
    return buildQ(Q,'Simple & Compound Interest',`Find the compound interest on Rs. ${P} at ${r}% per annum for ${t} years, compounded annually.`, fmt(ci), numOptions(ci,[20,-20,40,-40]).slice(1),
      `Step 1: Amount after ${t} years = ${P} × (1 + ${r}/100)^${t} = Rs. ${P+ci}. Step 2: Compound interest = Amount − Principal = ${P+ci} − ${P}. Step 3: Compound interest = Rs. ${ci}. Therefore, the answer is ${ci}.`,
      `interest:paper-ci-annual-${P}-${r}-${t}`,'difficult'); },
];
const paperInterestFamilies2 = [
  ()=>{ const P=pick([5000,8000,10000,12000,15000,20000,25000,40000]); const r1=pick([8,10,12,15,20]); const r2=pick([10,12,15,20,25]); if(r1===r2) return null; const ci=P*(1+r1/100)*(1+r2/100)-P; if(!Number.isInteger(ci)) return null;
    return buildQ(Q,'Simple & Compound Interest',`Find the compound interest on Rs. ${P} at ${r1}% per annum for the first year and ${r2}% per annum for the second year, compounded annually.`, fmt(ci), numOptions(ci,[20,-20,40,-40]).slice(1),
      `Step 1: Amount after the first year = ${P} × (1 + ${r1}/100) = Rs. ${P*(1+r1/100)}. Step 2: Amount after the second year = ${P*(1+r1/100)} × (1 + ${r2}/100) = Rs. ${P+ci}. Step 3: Compound interest = ${P+ci} − ${P} = Rs. ${ci}. Therefore, the answer is ${ci}.`,
      `interest:paper-ci-rate-change-${P}-${r1}-${r2}`,'difficult'); },
  ()=>{ const T=pick([10000,12000,15000,20000,24000,30000]); const r1=pick([8,10,12,15]), r2=pick([5,6,9,11]); if(r1<=r2) return null; const part=pick([4000,5000,6000,8000,10000,12000]); if(part>=T) return null; const interest=part*r1/100+(T-part)*r2/100; if(!Number.isInteger(interest)) return null;
    return buildQ(Q,'Simple & Compound Interest',`Rs. ${T} is lent in two parts, one at ${r1}% and the other at ${r2}% simple interest for one year. If the total interest received is Rs. ${interest}, find the amount lent at ${r1}%.`, fmt(part), numOptions(part,[500,-500,1000,-1000]).slice(1),
      `Step 1: Let the amount at ${r1}% be x, so the amount at ${r2}% is ${T} − x. Step 2: Total interest = x × ${r1}/100 + (${T} − x) × ${r2}/100 = ${interest}. Step 3: Solving gives x = Rs. ${part}. Therefore, the answer is ${part}.`,
      `interest:paper-two-parts-${T}-${r1}-${r2}-${part}`,'difficult'); },
  ()=>{ const P=pick([5000,8000,10000,12000,15000,20000,25000]); const r=pick([5,8,10,12,15,20]); const t=pick([2,3]); const A=P*Math.pow(1+r/100,t); if(!Number.isInteger(A)) return null;
    return buildQ(Q,'Simple & Compound Interest',`A sum amounts to Rs. ${A} in ${t} years at ${r}% per annum compound interest. Find the principal.`, fmt(P), numOptions(P,[100,-100,200,-200]).slice(1),
      `Step 1: Amount = Principal × (1 + ${r}/100)^${t}. Step 2: ${A} = Principal × ${fmt(Math.pow(1+r/100,t))}. Step 3: Principal = ${A} ÷ ${fmt(Math.pow(1+r/100,t))} = Rs. ${P}. Therefore, the answer is ${P}.`,
      `interest:paper-ci-principal-${A}-${r}-${t}`,'difficult'); },
  ()=>{ const P=pick([4000,6000,8000,10000,12000,15000,20000]); const r=pick([6,8,9,10,12,15]); const mo=pick([8,9,10,15,16,18]); const si=P*r*mo/1200; if(!Number.isInteger(si)) return null;
    return buildQ(Q,'Simple & Compound Interest',`The simple interest on a principal at ${r}% per annum for ${mo} months is Rs. ${si}. Find the principal.`, fmt(P), numOptions(P,[100,-100,200,-200]).slice(1),
      `Step 1: Time = ${mo} months = ${mo}/12 years. Step 2: Simple interest = Principal × ${r} × ${mo} ÷ (100 × 12) = ${si}. Step 3: Principal = ${si} × 1200 ÷ (${r} × ${mo}) = Rs. ${P}. Therefore, the answer is ${P}.`,
      `interest:paper-si-months-principal-${P}-${r}-${mo}`,'difficult'); },
  ()=>{ const P=pick([5000,8000,10000,12000,15000,20000]); const r=pick([5,6,8,10,12,15]); const y1=pick([2,3]), y2=y1+pick([2,3]); const a1=P+P*r*y1/100, a2=P+P*r*y2/100;
    return buildQ(Q,'Simple & Compound Interest',`A sum of money amounts to Rs. ${a1} in ${y1} years and Rs. ${a2} in ${y2} years at simple interest. Find the principal.`, fmt(P), numOptions(P,[100,-100,200,-200]).slice(1),
      `Step 1: Interest for ${y2-y1} years = ${a2} − ${a1} = Rs. ${a2-a1}, so yearly interest = Rs. ${(a2-a1)/(y2-y1)}. Step 2: Interest for ${y1} years = ${y1} × ${(a2-a1)/(y2-y1)} = Rs. ${P*r*y1/100}. Step 3: Principal = ${a1} − ${P*r*y1/100} = Rs. ${P}. Therefore, the answer is ${P}.`,
      `interest:paper-si-two-amounts-${P}-${r}-${y1}-${y2}`,'difficult'); },
];
const paperTimeDistanceFamilies = [
  ()=>{ const speed=pick([25,30,35,40,45,50]); const tPole=pick([8,10,12,13,15,16,20]); const len=speed*tPole; const plat=pick([100,130,150,200,250,300]); const ans=(len+plat)/speed; if(!Number.isInteger(ans)) return null;
    return buildQ(Q,'Time & Distance',`A train ${len} m long crosses a pole in ${tPole} seconds. Find the time taken by the train to cross a platform ${plat} m long.`, fmt(ans), numOptions(ans,[1,-1,2,-2]).slice(1),
      `Step 1: Speed of the train = ${len} ÷ ${tPole} = ${speed} m/s. Step 2: To cross the platform, the train covers ${len} + ${plat} = ${len+plat} m. Step 3: Time = ${len+plat} ÷ ${speed} = ${ans} seconds. Therefore, the answer is ${ans}.`,
      `timedistance:paper-pole-platform-${len}-${tPole}-${plat}`,'difficult'); },
  ()=>{ const l1=pick([150,180,200,220,240]), l2=pick([160,200,220,260,300]); const a=pick([36,45,54,60,72]), b=pick([36,45,54,60]); const rel=(a+b)*5/18; const ans=(l1+l2)/rel; if(!Number.isInteger(ans)) return null;
    return buildQ(Q,'Time & Distance',`Two trains ${l1} m and ${l2} m long run in opposite directions at ${a} km/h and ${b} km/h. In how many seconds will they cross each other?`, fmt(ans), numOptions(ans,[1,-1,2,-2]).slice(1),
      `Step 1: Relative speed = ${a} + ${b} = ${a+b} km/h = ${a+b} × 5/18 = ${fmt(rel)} m/s. Step 2: Total length to cross = ${l1} + ${l2} = ${l1+l2} m. Step 3: Time = ${l1+l2} ÷ ${fmt(rel)} = ${ans} seconds. Therefore, the answer is ${ans}.`,
      `timedistance:paper-two-trains-opp-${l1}-${l2}-${a}-${b}`,'difficult'); },
  ()=>{ const boat=pick([10,12,15,18,20]), stream=pick([2,3,4,5]); if(stream>=boat) return null; const d=pick([36,48,60,72,84,96]); const tD=d/(boat+stream), tU=d/(boat-stream); if(!Number.isInteger(tD)||!Number.isInteger(tU)) return null; const ask=pick(['stream','boat']); const ans=ask==='stream'?stream:boat;
    return buildQ(Q,'Time & Distance',`A boat travels ${d} km downstream in ${tD} hours and returns upstream in ${tU} hours. Find the speed of the ${ask} in km/h.`, fmt(ans), numOptions(ans,[1,-1,2,-2]).slice(1),
      `Step 1: Downstream speed = ${d} ÷ ${tD} = ${boat+stream} km/h and upstream speed = ${d} ÷ ${tU} = ${boat-stream} km/h. Step 2: Speed of the boat = (${boat+stream} + ${boat-stream}) ÷ 2 = ${boat} km/h and speed of the stream = (${boat+stream} − ${boat-stream}) ÷ 2 = ${stream} km/h. Step 3: The required speed is ${ans} km/h. Therefore, the answer is ${ans}.`,
      `timedistance:paper-boat-return-${d}-${boat}-${stream}-${ask}`,'difficult'); },
];
const SYL_SETS4=[['roses','flowers','plants','living things'],['novels','books','publications','printed works'],['cars','vehicles','machines','inventions'],['dogs','animals','pets','domestic creatures'],['teachers','educators','professionals','graduates'],['pens','writing tools','stationery items','office supplies'],['trains','vehicles','machines','transport systems'],['mangoes','fruits','foods','farm products']];
const paperSyllogismFamilies = [
  ()=>{ const [a,b,c,d]=pick(SYL_SETS4);
    return sylQ([`All ${a} are ${b}.`,`All ${b} are ${c}.`,`Some ${c} are ${d}.`],[`All ${a} are ${c}.`,`Some ${d} are ${a}.`,`Some ${c} are ${b}.`],'Only I and III follow',['Only I follows','Only II and III follow','All follow'],
      `Step 1: All ${a} are ${b} and all ${b} are ${c}, so all ${a} are ${c}; conclusion I follows. Step 2: The ${c} that are ${d} need not include any ${a}, so conclusion II does not follow. Step 3: All ${b} are ${c} gives some ${c} are ${b}; conclusion III follows. Therefore, the answer is Only I and III follow.`,
      `syllogism:paper-three-stmt-all-${a}-${b}-${c}-${d}`,'difficult'); },
  ()=>{ const [a,b,c,d]=pick(SYL_SETS4);
    return sylQ([`No ${a} are ${b}.`,`All ${b} are ${c}.`,`Some ${c} are ${d}.`],[`Some ${d} are not ${a}.`,`Some ${c} are not ${a}.`,`No ${a} is ${d}.`],'Only II follows',['Only I follows','Only II and III follow','All follow'],
      `Step 1: Some ${c} are ${d}, but those ${d} could still be ${a} outside ${b}, so conclusion I does not definitely follow. Step 2: All ${b} are ${c} and no ${b} is ${a}, so the ${c} that are ${b} are not ${a}; conclusion II follows. Step 3: Nothing rules out ${a} being ${d}, so conclusion III does not follow. Therefore, the answer is Only II follows.`,
      `syllogism:paper-three-stmt-no-${a}-${b}-${c}-${d}`,'difficult'); },
  ()=>{ const [a,b,c,d]=pick(SYL_SETS4);
    return sylQ([`Some ${a} are ${b}.`,`All ${b} are ${c}.`,`No ${c} are ${d}.`],[`Some ${a} are not ${d}.`,`Some ${a} are ${c}.`,`All ${a} are ${d}.`],'Only I and II follow',['Only I follows','Only II and III follow','All follow'],
      `Step 1: Some ${a} are ${b}, all ${b} are ${c} and no ${c} is ${d}, so those ${a} are not ${d}; conclusion I follows. Step 2: The same ${a} are also ${c}, so some ${a} are ${c}; conclusion II follows. Step 3: Conclusion III contradicts conclusion I, so it does not follow. Therefore, the answer is Only I and II follow.`,
      `syllogism:paper-three-stmt-some-${a}-${b}-${c}-${d}`,'difficult'); },
];
const paperInequalityFamilies = [
  ()=>{ const v=shuffle(['P','Q','R','S','T','U','V']);
    return ineqQ(`${v[0]} > ${v[1]} ≤ ${v[2]} < ${v[3]} = ${v[4]} > ${v[5]} ≥ ${v[6]}`,[`${v[4]} > ${v[6]}`,`${v[0]} > ${v[4]}`,`${v[1]} < ${v[4]}`],'Only I and III are true',['Only I is true','All are true','None is true'],
      `Step 1: ${v[4]} > ${v[5]} ≥ ${v[6]} gives ${v[4]} > ${v[6]}, so conclusion I is true. Step 2: ${v[0]} > ${v[1]} ≤ ${v[2]} < ${v[3]} = ${v[4]} does not fix ${v[0]} against ${v[4]}, so conclusion II is not definitely true. Step 3: ${v[1]} ≤ ${v[2]} < ${v[3]} = ${v[4]} gives ${v[1]} < ${v[4]}, so conclusion III is true. Therefore, the answer is Only I and III are true.`,
      `inequality:paper-long-chain1-${v.join('')}`,'difficult'); },
  ()=>{ const v=shuffle(['A','B','C','D','E','F','G']);
    return ineqQ(`${v[0]} ≥ ${v[1]} < ${v[2]} = ${v[3]} > ${v[4]} ≥ ${v[5]} > ${v[6]}`,[`${v[3]} > ${v[6]}`,`${v[0]} > ${v[3]}`,`${v[2]} > ${v[5]}`],'Only I and III are true',['Only I is true','All are true','None is true'],
      `Step 1: ${v[3]} > ${v[4]} ≥ ${v[5]} > ${v[6]} gives ${v[3]} > ${v[6]}, so conclusion I is true. Step 2: ${v[0]} ≥ ${v[1]} < ${v[2]} = ${v[3]} does not fix ${v[0]} against ${v[3]}, so conclusion II is not definitely true. Step 3: ${v[2]} = ${v[3]} > ${v[4]} ≥ ${v[5]} gives ${v[2]} > ${v[5]}, so conclusion III is true. Therefore, the answer is Only I and III are true.`,
      `inequality:paper-long-chain2-${v.join('')}`,'difficult'); },
  ()=>{ const v=shuffle(['J','K','L','M','N','O','P']);
    return ineqQ(`${v[0]} < ${v[1]} ≤ ${v[2]} = ${v[3]} < ${v[4]} ≥ ${v[5]} = ${v[6]}`,[`${v[0]} < ${v[4]}`,`${v[0]} < ${v[6]}`,`${v[4]} > ${v[2]}`],'Only I and III are true',['Only I is true','All are true','None is true'],
      `Step 1: ${v[0]} < ${v[1]} ≤ ${v[2]} = ${v[3]} < ${v[4]} gives ${v[0]} < ${v[4]}, so conclusion I is true. Step 2: ${v[6]} = ${v[5]} ≤ ${v[4]}, but ${v[0]} against ${v[6]} cannot be fixed, so conclusion II is not definitely true. Step 3: ${v[2]} = ${v[3]} < ${v[4]} gives ${v[4]} > ${v[2]}, so conclusion III is true. Therefore, the answer is Only I and III are true.`,
      `inequality:paper-long-chain3-${v.join('')}`,'difficult'); },
];
const paperDirectionFamilies = [
  ()=>{ const trips=[[6,8,10],[9,12,15],[5,12,13],[8,15,17],[12,16,20],[7,24,25]]; const [p,q,hyp]=pick(trips); const startDir=pick(['North','South','East','West']); const turn=pick(['right','left']);
    const vec={North:[0,1],South:[0,-1],East:[1,0],West:[-1,0]}; const order=['North','East','South','West'];
    const si=order.indexOf(startDir); const ti=(si+(turn==='right'?1:3))%4; const turnDir=order[ti];
    const x=vec[startDir][0]*p+vec[turnDir][0]*q, y=vec[startDir][1]*p+vec[turnDir][1]*q;
    const dirName=(dx,dy)=> dx===0?(dy>0?'North':'South'):dy===0?(dx>0?'East':'West'):(dy>0?'North':'South')+'-'+(dx>0?'East':'West');
    const dir=dirName(x,y); const ask=pick(['direction','distance']);
    const stem=`A person walks ${p} km towards the ${startDir}, then turns ${turn} and walks ${q} km straight. ${ask==='direction'?'In which direction is the person from the starting point?':'What is the shortest distance from the starting point?'}`;
    const ans= ask==='direction'?dir:fmt(hyp)+' km'; const distractors= ask==='direction'? shuffle(['North','South','East','West','North-East','North-West','South-East','South-West'].filter(d=>d!==dir)).slice(0,3) : numOptions(hyp,[1,-1,2],v=>fmt(v)+' km').slice(1);
    return buildQ(R,'Direction Sense',stem, ans, distractors,
      `Step 1: The person first walks ${p} km ${startDir}, then turns ${turn} to face ${turnDir} and walks ${q} km. Step 2: The two legs form a right triangle with sides ${p} km and ${q} km, so the shortest distance is the hypotenuse: square root of ${p}² + ${q}² = ${hyp} km. Step 3: The final position lies to the ${dir} of the starting point. Therefore, the answer is ${ans}.`,
      `direction:paper-turn-walk-${startDir}-${turn}-${p}-${q}-${ask}`,'difficult'); },
  ()=>{ const startDir=pick(['North','East','South','West']); const d1=ri(6,14), d2=ri(4,10), d3=ri(3,9); const t1=pick(['right','left']); const t2=pick(['right','left']);
    const order=['North','East','South','West']; const vec={North:[0,1],East:[1,0],South:[0,-1],West:[-1,0]};
    let fi=order.indexOf(startDir); let x=vec[startDir][0]*d1, y=vec[startDir][1]*d1;
    fi=(fi+(t1==='right'?1:3))%4; x+=vec[order[fi]][0]*d2; y+=vec[order[fi]][1]*d2;
    fi=(fi+(t2==='right'?1:3))%4; x+=vec[order[fi]][0]*d3; y+=vec[order[fi]][1]*d3;
    if(x===0&&y===0) return null;
    const dirName=(dx,dy)=> dx===0?(dy>0?'North':'South'):dy===0?(dx>0?'East':'West'):(dy>0?'North':'South')+'-'+(dx>0?'East':'West');
    const dir=dirName(x,y);
    const stem=`A person walks ${d1} km towards the ${startDir}, turns ${t1} and walks ${d2} km straight, then turns ${t2} and walks ${d3} km straight. In which direction is the person from the starting point?`;
    return buildQ(R,'Direction Sense',stem, dir, shuffle(['North','South','East','West','North-East','North-West','South-East','South-West'].filter(d=>d!==dir)).slice(0,3),
      `Step 1: Track each leg: ${d1} km ${startDir}, then after turning ${t1} the person walks ${d2} km, then after turning ${t2} walks ${d3} km. Step 2: Adding the north-south and east-west displacements gives a net displacement of ${Math.abs(y)} km ${y>=0?'north':'south'} and ${Math.abs(x)} km ${x>=0?'east':'west'}. Step 3: So the person is to the ${dir} of the starting point. Therefore, the answer is ${dir}.`,
      `direction:paper-two-turns-${startDir}-${t1}-${t2}-${d1}-${d2}-${d3}`,'difficult'); },
];
/* ================= Assembly ================= */
const FAMILIES = {
  'Simplification': [...simplificationFamilies, ...paperSimplificationFamilies, ...paperSimplificationFamilies],
  'Number Series': [...numberSeriesFamilies, ...paperNumberSeriesFamilies, ...paperNumberSeriesFamilies],
  'Percentage': [...percentageFamilies, ...paperPercentageFamilies, ...paperPercentageFamilies],
  'Profit & Loss': [...profitLossFamilies, ...paperProfitLossFamilies, ...paperProfitLossFamilies2, ...paperProfitLossFamilies, ...paperProfitLossFamilies2],
  'Simple & Compound Interest': [...interestFamilies, ...paperInterestFamilies, ...paperInterestFamilies2, ...paperInterestFamilies, ...paperInterestFamilies2],
  'Average': [...averageFamilies, ...paperAverageFamilies, ...paperAverageFamilies],
  'Time & Distance': [...timeDistanceFamilies, ...paperTimeDistanceFamilies, ...paperTimeDistanceFamilies],
  'Coding-Decoding': [...codingFamilies, ...paperCodingFamilies, ...paperCodingFamilies],
  'Direction Sense': [...directionFamilies, ...paperDirectionFamilies, ...paperDirectionFamilies],
  'Blood Relation': [...bloodFamilies, ...paperBloodFamilies, ...paperBloodFamilies],
  'Syllogism': [...syllogismFamilies, ...paperSyllogismFamilies, ...paperSyllogismFamilies],
  'Inequality': [...inequalityFamilies, ...paperInequalityFamilies, ...paperInequalityFamilies],
  'Series': [...letterSeriesFamilies, ...paperSeriesFamilies, ...paperSeriesFamilies],
  'Seating Arrangement': [...seatingFamilies, ...paperSeatingFamilies, ...paperSeatingFamilies],
};
function latestDueSlot(now=new Date()){
  const ist = new Date(now.getTime() + 330*60000);
  const y=ist.getUTCFullYear(), mo=String(ist.getUTCMonth()+1).padStart(2,'0'), d=String(ist.getUTCDate()).padStart(2,'0');
  const h=ist.getUTCHours();
  if(h>=18) return `${y}-${mo}-${d}-6PM`;
  if(h>=10) return `${y}-${mo}-${d}-10AM`;
  const prev=new Date(ist.getTime()-86400000);
  return `${prev.getUTCFullYear()}-${String(prev.getUTCMonth()+1).padStart(2,'0')}-${String(prev.getUTCDate()).padStart(2,'0')}-6PM`;
}
function topicCountsFor(slot){
  // 50 per section over 7 topics: one topic gets 8, rotating by slot hash so distribution varies
  const counts={};
  const rotQ = seedFrom(slot+'Q')%7, rotR = seedFrom(slot+'R')%7;
  QUANT_TOPICS.forEach((t,i)=> counts[t]= i===rotQ?8:7);
  REASON_TOPICS.forEach((t,i)=> counts[t]= i===rotR?8:7);
  return counts;
}
function generateBank(slot, history){
  rng = mulberry32(seedFrom(slot+'|v'+GENERATOR_VERSION));
  const counts = topicCountsFor(slot);
  const hist = history.filter(h=>h.slot!==slot);
  const bank=[]; const keys=[]; const difficulties={easy:0,moderate:0,difficult:0};
  const usedKeys=new Set();
  for(const topic of [...QUANT_TOPICS, ...REASON_TOPICS]){
    const need = counts[topic];
    const fams = shuffle(FAMILIES[topic]);
    let made=0; let famIdx=0; let attempts=0; let topicModerate=0;
    while(made<need){
      if(attempts>3000) throw new Error(`Could not generate ${need} new ${topic} questions for ${slot}: family variants exhausted (made ${made}). Add new families/variants before publishing.`);
      attempts++;
      const fam = fams[famIdx % fams.length]; famIdx++;
      let cand;
      try { cand = fam(); } catch(e){ continue; }
      if(!cand || !cand.q) continue;
      const dbg = process.env.RRB_DEBUG_REJECT ? (reason)=>console.error('REJECT['+topic+'] '+cand.key+': '+reason+' :: '+cand.q[2].slice(0,110)) : ()=>{};
      // Difficulty policy (user, 7 Dec 2026): hard-focused bank, no easy questions.
      if(cand.difficulty==='easy'){ dbg('easy-not-allowed'); continue; }
      if(cand.difficulty==='moderate' && topicModerate>=(need>=8?3:2) && attempts<2000){ dbg('moderate-cap'); continue; }
      if(usedKeys.has(cand.key)){ dbg('key-used'); continue; }
      const dupHist = isDuplicate({q:cand.q, key:cand.key}, hist);
      if(dupHist.dup){ dbg('dup-history:'+dupHist.reason); continue; }
      const dupBank = isDuplicate({q:cand.q, key:cand.key}, bank.map((b,i)=>historyEntry(b, keys[i], slot)));
      if(dupBank.dup){ dbg('dup-bank:'+dupBank.reason); continue; }
      // independent re-solve before accepting
      try {
        const expected = solveQuestion(cand.q);
        if(!answerMatches(expected, cand.q[3][cand.q[4]])){ dbg('solver-mismatch expected='+JSON.stringify(expected)+' marked='+cand.q[3][cand.q[4]]); continue; }
        if(cand.q[3].filter(o=>answerMatches(expected,o)).length!==1){ dbg('not-unique-option'); continue; }
      } catch(e){ dbg('solver-error:'+e.message); continue; }
      bank.push(cand.q); keys.push(cand.key); usedKeys.add(cand.key);
      if(cand.difficulty==='moderate') topicModerate++;
      difficulties[cand.difficulty]=(difficulties[cand.difficulty]||0)+1;
      made++;
    }
  }
  // interleave quant/reasoning deterministically for a natural test order
  const order = shuffle(bank.map((_,i)=>i));
  const questions = order.map(i=>bank[i]);
  const orderedKeys = order.map(i=>keys[i]);
  const report = verifyBank(questions, hist, {slot, keys: orderedKeys, difficulty: difficulties});
  if(!report.ok) throw new Error('Generated bank failed verification:\n'+JSON.stringify(report,null,2));
  return { questions, keys: orderedKeys, difficulties, report };
}
function main(){
  // This legacy workflow used to publish and email without waiting for Pages.
  // Leave the fallback workflow available as a dry run; only the managed task publishes.
  if(process.env.GITHUB_ACTIONS==='true' && !process.argv.includes('--ci-dry-run')){
    console.log('Publishing and mail are handled by the managed RRB task; legacy runner made no changes.');
    return;
  }
  const args=process.argv.slice(2);
  const slotArg=(args.find(a=>a.startsWith('--slot='))||'').split('=')[1]||process.env.RRB_SLOT||null;
  const force=args.includes('--force');
  const slot = slotArg || latestDueSlot();
  if(!/^\d{4}-\d{2}-\d{2}-(10AM|6PM)$/.test(slot)) throw new Error('Invalid slot: '+slot);
  const historyDoc = JSON.parse(fs.readFileSync('question-history.json','utf8'));
  const history = historyDoc.entries||[];
  let existingMeta=null; try{ existingMeta=JSON.parse(fs.readFileSync('weekly-update.json','utf8')); }catch(e){}
  if(existingMeta && existingMeta.slot===slot && !force){
    const existingBank = bankFromHtml(fs.readFileSync('index.html','utf8'));
    const check = verifyBank(existingBank, history, {slot, difficulty: existingMeta.difficulty});
    if(check.ok){ console.log(JSON.stringify({slot, status:'already-published-and-verified', checksum:check.stats.checksum})); return; }
    console.log('Existing bank for '+slot+' failed verification ('+(check.errors.length+check.incorrect.length+check.duplicates.length)+' problems); regenerating.');
  }
  const { questions, keys, difficulties, report } = generateBank(slot, history);
  const now=new Date();
  const ist=new Date(now.getTime()+330*60000);
  const meta={
    slot,
    date: slot.slice(0,10),
    slot_label: slot.endsWith('10AM')?'Morning':'Evening',
    generated_at_utc: now.toISOString(),
    generated_at_ist: ist.toISOString().replace('Z','+05:30'),
    generator_version: GENERATOR_VERSION,
    question_count: questions.length,
    quant_count: report.stats.quant,
    reasoning_count: report.stats.reasoning,
    topics: report.stats.topics,
    difficulty: difficulties,
    duplicate_count: 0,
    incorrect_count: 0,
    history_size_before: history.filter(h=>h.slot!==slot).length,
    checksum: report.stats.checksum,
  };
  // write index.html WEEKLY block
  const html=fs.readFileSync('index.html','utf8');
  const a='// WEEKLY_QUESTIONS_START', b='// WEEKLY_QUESTIONS_END';
  const i=html.indexOf(a), j=html.indexOf(b,i);
  if(i<0||j<0) throw new Error('Missing WEEKLY_QUESTIONS markers in index.html');
  const newHtml = html.slice(0,i)+a+'\nconst WEEKLY_QUESTIONS='+JSON.stringify(questions)+';\n'+html.slice(j);
  // sanity: re-parse and re-verify from the written form before touching disk
  const reparsed = bankFromHtml(newHtml);
  const finalCheck = verifyBank(reparsed, history, {slot, keys, difficulty: difficulties});
  if(!finalCheck.ok) throw new Error('Final verification failed:\n'+JSON.stringify(finalCheck,null,2));
  fs.writeFileSync('index.html', newHtml);
  fs.writeFileSync('weekly-update.json', JSON.stringify(meta,null,2)+'\n');
  const newEntries = questions.map((q,idx)=>historyEntry(q, keys[idx], slot));
  const kept = history.filter(h=>h.slot!==slot);
  const doc={ version:1, updated_at_utc: now.toISOString(), count: kept.length+newEntries.length, entries:[...kept, ...newEntries] };
  fs.writeFileSync('question-history.json', JSON.stringify(doc,null,1)+'\n');
  console.log(JSON.stringify({slot, status:'generated-and-verified', ...meta},null,2));
}
if(require.main===module){
  try { main(); } catch(e){ console.error('GENERATOR FAILED: '+e.message); process.exit(1); }
}
module.exports={ generateBank, latestDueSlot };
