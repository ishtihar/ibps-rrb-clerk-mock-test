'use strict';
/* One-time provenance script (run locally with full git history):
   builds question-history.json from every historical WEEKLY_QUESTIONS bank in git history
   plus the site's built-in BASE / EXTRA / GENERATED questions, so the new generator
   can never republish anything that has ever appeared on the site.
   GitHub Actions does not run this; it reads the committed question-history.json. */
const fs = require('fs');
const { execSync } = require('child_process');
const { historyEntry } = require('./fingerprint');

function bankFromHtml(html){
  const m = html.match(/const WEEKLY_QUESTIONS=(\[.*?\]);\n/s);
  return m ? JSON.parse(m[1]) : null;
}
const entries = [];
const seenFp = new Set();
function push(q, slot){
  if(!Array.isArray(q) || q.length < 6) return;
  const e = historyEntry(q, null, slot);
  if(seenFp.has(e.fp)) return;
  seenFp.add(e.fp); entries.push(e);
}
// 1) Every historical weekly bank
const revs = execSync('git rev-list --all -- index.html', {encoding:'utf8'}).trim().split('\n').filter(Boolean);
let banks = 0;
for(const rev of revs){
  let html; try { html = execSync(`git show ${rev}:index.html`, {encoding:'utf8', maxBuffer: 64*1024*1024}); } catch(e){ continue; }
  const b = bankFromHtml(html);
  if(b){ banks++; for(const q of b) push(q, 'legacy:'+rev.slice(0,8)); }
}
// 2) Built-in banks from current index.html: EXTRA literal + GENERATED (executed) + Q/BASE
const html = fs.readFileSync('index.html','utf8');
const extraM = html.match(/const EXTRA=(\[.*?\]);\n/s);
if(extraM){ for(const q of JSON.parse(extraM[1])) push(q,'builtin:EXTRA'); }
const qM = html.match(/const Q=(\[.*?\]);\n/s);
if(qM){
  const topics = ['Series','Coding-Decoding','Direction Sense','Blood Relation','Seating Arrangement','Percentage','Percentage','Average','Time & Distance','Simple & Compound Interest'];
  JSON.parse(qM[1]).forEach((q,i)=> push([q[0], topics[i]||'Simplification', q[1], q[2], q[3], q[4]], 'builtin:BASE'));
}
const genStart = html.indexOf('function makeQuestion');
const genEnd = html.indexOf('// WEEKLY_QUESTIONS_START');
if(genStart >= 0 && genEnd > genStart){
  const seg = html.slice(genStart, genEnd);
  const vm = require('vm');
  const generated = vm.runInNewContext(seg + '\n;GENERATED;');
  for(const q of generated) push(q,'builtin:GENERATED');
}
const doc = { version: 1, seeded_at_utc: new Date().toISOString(), source: `git history (${banks} weekly banks) + built-in BASE/EXTRA/GENERATED`, count: entries.length, entries };
fs.writeFileSync('question-history.json', JSON.stringify(doc, null, 1) + '\n');
console.log(`Seeded ${entries.length} unique historical questions from ${banks} weekly banks + built-ins.`);
