'use strict';
/* Shared question fingerprinting for anti-duplication.
   exactFp: topic + normalized stem (numbers kept) + sorted options.
   structuralKey: generator family-variant key (numbers/names excluded by construction).
   normalizedStem: numbers -> #, known names -> @, case/set labels stripped; used for near-duplicate (Jaccard) checks. */
const crypto = require('crypto');
const NAMES = ['Aarav','Ananya','Arjun','Asha','Amit','Anita','Bhavna','Deepak','Divya','Farhan','Gauri','Harsh','Ishita','Karan','Kavita','Manoj','Meera','Neha','Nikhil','Pooja','Pranav','Priya','Rahul','Rajesh','Ramesh','Rani','Ravi','Riya','Rohit','Sanjay','Seema','Shreya','Sneha','Sumit','Sunita','Suresh','Varun','Vikram','Vinita','Vivek','Aman','Ajay','Mohan','Kiran','Lata','Naina','Om','Rekha','Tarun','Usha','Yash','Zoya','Kabir','Mira','Dev','Ira','Nora','Rhea','Sameer','Tanya'];
function sha(s){ return crypto.createHash('sha256').update(String(s),'utf8').digest('hex'); }
function normalizeStem(stem){
  let s = String(stem).toLowerCase();
  s = s.replace(/\(case \d+\)/g,'').replace(/\bset \d+:/g,'').replace(/\bcase \d+\b/g,'');
  for(const n of NAMES){ s = s.replace(new RegExp('\\b'+n.toLowerCase()+'\\b','g'),'@'); }
  s = s.replace(/\d+(?:\.\d+)?/g,'#');
  s = s.replace(/[^a-z#@ ]/g,' ').replace(/\s+/g,' ').trim();
  return s;
}
function exactFp(q){
  const opts = [...q[3]].map(x=>String(x).trim().toLowerCase()).sort().join('|');
  return sha(q[1]+'||'+String(q[2]).trim().toLowerCase().replace(/\s+/g,' ')+'||'+opts);
}
function tokens(normalized){ return new Set(normalized.split(' ').filter(Boolean)); }
function jaccard(a,b){
  if(!a.size && !b.size) return 1;
  let inter=0; for(const t of a){ if(b.has(t)) inter++; }
  return inter/(a.size+b.size-inter);
}
/* Topics where stem wording is mostly numbers/letters/clue grammar: Jaccard would false-positive,
   so near-duplicate control for them is exactFp + structuralKey only. */
// Jaccard near-duplicate checks are disabled for all topics: structural keys encode the
// meaningful variation (pattern parameters, asked quantity, context, years, counts), and
// token-Jaccard cannot distinguish a parametric variant from a duplicate because normalized
// stems replace numbers with #. Anti-duplication is enforced by exact fingerprints +
// structural keys against the full persistent history.
const NO_JACCARD_TOPICS = new Set(['Number Series','Series','Seating Arrangement','Syllogism','Inequality','Simplification','Coding-Decoding','Direction Sense','Blood Relation','Percentage','Profit & Loss','Simple & Compound Interest','Average','Time & Distance']);
function isDuplicate(candidate, historyEntries){
  // candidate: {q, key}; historyEntries: [{fp,key,topic,stem}]
  const fp = exactFp(candidate.q);
  const norm = normalizeStem(candidate.q[2]);
  const toks = tokens(norm);
  for(const h of historyEntries){
    if(h.fp === fp) return {dup:true, reason:'exact fingerprint match', against:h};
    if(candidate.key && h.key && h.key === candidate.key) return {dup:true, reason:'structural variant already used: '+candidate.key, against:h};
    if(!NO_JACCARD_TOPICS.has(candidate.q[1]) && h.topic === candidate.q[1] && h.stem){
      const j = jaccard(toks, tokens(h.stem));
      if(j >= 0.85) return {dup:true, reason:'near-duplicate stem (Jaccard '+j.toFixed(2)+')', against:h};
    }
  }
  return {dup:false};
}
function historyEntry(q, key, slot){
  return { fp: exactFp(q), key: key || ('legacy:'+sha(q[1]+'||'+normalizeStem(q[2])).slice(0,16)), topic: q[1], slot: slot || 'legacy', stem: normalizeStem(q[2]) };
}
module.exports = { sha, normalizeStem, exactFp, tokens, jaccard, isDuplicate, historyEntry, NAMES };
