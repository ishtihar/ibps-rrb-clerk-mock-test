'use strict';
/* Reconcile remote old-Actions banks into question-history.json, then re-verify the
   prepared 2026-12-07-10AM v2 bank against the full history.
   Run AFTER GitHub is connected (needs git fetch). Usage:
     node scripts/reconcile_remote_history.js <sha1> <sha2> ...
   Pass the remote commits whose banks are not yet in history
   (6 Dec Evening 4a6df2b..., 7 Dec Morning fd4f93a...).
   Exit 0 = prepared bank still duplicate-free; exit 2 = duplicates found, regenerate. */
const fs = require('fs');
const { execSync } = require('child_process');
const { historyEntry, exactFp } = require('./fingerprint');
const { bankFromHtml, verifyBank } = require('./verify_questions');

const shas = process.argv.slice(2);
if (!shas.length) { console.error('usage: node scripts/reconcile_remote_history.js <remote-sha> [...]'); process.exit(1); }
execSync('git fetch origin', { stdio: 'inherit' });

const doc = JSON.parse(fs.readFileSync('question-history.json', 'utf8'));
const entries = doc.entries || [];
const knownFps = new Set(entries.map(e => e.fp));
let added = 0;
for (const sha of shas) {
  const html = execSync(`git show ${sha}:index.html`, { maxBuffer: 64 * 1024 * 1024 }).toString('utf8');
  let slot = 'remote-' + sha.slice(0, 7);
  try {
    const meta = JSON.parse(execSync(`git show ${sha}:weekly-update.json`).toString('utf8'));
    if (meta.slot) slot = 'remote-' + meta.slot;
  } catch (e) { /* keep sha label */ }
  const bank = bankFromHtml(html);
  for (const q of bank) {
    const fp = exactFp(q);
    if (knownFps.has(fp)) continue;
    entries.push(historyEntry(q, null, slot));
    knownFps.add(fp);
    added++;
  }
  console.log(`${sha.slice(0, 7)} (${slot}): bank=${bank.length}, history now ${entries.length}`);
}
doc.entries = entries;
doc.count = entries.length;
doc.updated_at_utc = new Date().toISOString();
fs.writeFileSync('question-history.json', JSON.stringify(doc, null, 1) + '\n');
console.log(`Added ${added} remote fingerprints; history total ${entries.length}.`);

// Re-verify the prepared bank against full history (excluding its own slot entries).
const meta = JSON.parse(fs.readFileSync('weekly-update.json', 'utf8'));
const bank = bankFromHtml(fs.readFileSync('index.html', 'utf8'));
const hist = entries.filter(h => h.slot !== meta.slot);
const report = verifyBank(bank, hist, { slot: meta.slot });
console.log(JSON.stringify({ slot: meta.slot, ok: report.ok, errors: report.errors.length, incorrect: report.incorrect.length, duplicates: report.duplicates.length, checksum: report.stats.checksum }, null, 2));
if (!report.ok) {
  console.error('REGENERATE REQUIRED: prepared bank collides with reconciled history. Run: node scripts/daily_questions.js --slot=' + meta.slot + ' --force, then re-verify.');
  process.exit(2);
}
console.log('Prepared bank is duplicate-free against full reconciled history. Safe to push.');
