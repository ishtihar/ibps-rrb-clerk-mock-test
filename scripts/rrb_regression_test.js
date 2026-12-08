'use strict';
const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const {solveQuestion,answerMatches,bankFromHtml,verifyBank}=require('./verify_questions');
const stem="'kept pen brown table' is coded as 'gt uy mn ir'. 'pen field house' is coded as 'uy vw ko'. 'brown field water door' is coded as 'ir re ps vw'. 'house water kept' is coded as 'ps ko mn'. What is the code for 'kept field water'?";
const expected=solveQuestion(['Reasoning','Coding-Decoding',stem,[]]);
assert(answerMatches(expected,'ps mn vw') && answerMatches(expected,'mn vw ps'));
assert(!answerMatches(expected,'mn vw ir'));
assert.throws(()=>solveQuestion(['Reasoning','Series','Find the odd one out: EIM, RV[, IMQ, KOS, OSW',['EIM','RV[','IMQ','KOS']]),/A–Z/);
assert.throws(()=>solveQuestion(['Reasoning','Direction Sense','A is south of B. C is east of A. D is west of C. In which direction is D from B?',[]]),/distances/);
assert.equal(solveQuestion(['Reasoning','Direction Sense','A is 4 km south of B. C is 6 km east of A. D is 6 km west of C. In which direction is D from B?',[]]),'South');
const html=fs.readFileSync('index.html','utf8');
const script=html.match(/<script>([\s\S]*?)<\/script>\s*<\/body>/)[1].split('let answers=[]')[0];
function mock(search){
 const dom={testType:{value:'full'},testTopic:{value:'All Topics'}};
 return vm.runInNewContext(script+'\nconst $=id=>dom[id]; ({pool:getCandidates().length, set:plan().map(q=>q[2]), source:WEEKLY_QUESTIONS.map(q=>q[2]), balance:plan().reduce((a,q)=>(a[q[0]]=(a[q[0]]||0)+1,a),{})})',{dom,location:{search},URLSearchParams});
}
const fresh=mock('?set=latest'), archive=mock('');
assert.equal(fresh.pool,100);assert(archive.pool>fresh.pool);
assert.equal(fresh.set.length,20);assert(fresh.set.every(s=>fresh.source.includes(s)));assert.equal(fresh.balance.Reasoning,10);assert.equal(fresh.balance['Quantitative Aptitude'],10);
const meta=JSON.parse(fs.readFileSync('weekly-update.json','utf8'));
const hist=JSON.parse(fs.readFileSync('question-history.json','utf8'));
assert(verifyBank(bankFromHtml(html),hist.entries,{slot:meta.slot,difficulty:meta.difficulty}).ok);
console.log('Regression tests passed: ambiguous tokens, alphabet bounds, direction distances, current bank, latest-only and archive modes.');
