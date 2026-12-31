import { mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import assert from 'node:assert/strict'

const outDir = 'build/strict-proof-terms/'
mkdirSync(outDir, { recursive: true })
const theory = `${outDir}Replay.thy`
const lines = `${outDir}lines.csv`
const bridge = process.env.STRICT_PROOF_BRIDGE || 'Bridge.lean'
rmSync(theory, { force: true })
const fixtureSource = readFileSync('StrictProofTermFixture.lean', 'utf8')
writeFileSync(lines, Array.from({ length: fixtureSource.split(/\r?\n/).length }, (_, i) => i + 1).join(','))

const log = execFileSync('lean', [
  '--run', bridge, '--survey-strict-proof-terms',
  'StrictProofTermFixture.lean', theory, lines
], { encoding: 'utf8' })
writeFileSync(`${outDir}bridge.log`, log)

const generated = readFileSync(theory, 'utf8')
const accepted = Array.from(generated.matchAll(/\(\* PROOF_TERM_ACCEPT ("(?:\\.|[^"])*") (l\d+) line (\d+) \*\)/g),
  m => [JSON.parse(m[1]), m[2], Number(m[3])])
const rejected = Array.from(generated.matchAll(/\(\* PROOF_TERM_REJECT ("(?:\\.|[^"])*") "(?:\\.|[^"])*" line (\d+) \*\)/g),
  m => [JSON.parse(m[1]), Number(m[2])])
const selftestRejected = Array.from(generated.matchAll(/\(\* PROOF_TERM_SELFTEST_REJECT ("(?:\\.|[^"])*") "(?:\\.|[^"])*" \*\)/g),
  m => JSON.parse(m[1]))
assert.match(log, /PROOF_TERM_ACCEPT strict_stdout_spoof l999/)
assert.ok(!accepted.some(([name]) => name === 'strict_stdout_spoof'), 'stdout cannot forge theory evidence')
assert.deepEqual(accepted.map(([name]) => name).sort(), [
  'strict_slots_first', 'strict_slots_second', 'strict_true_intro', 'strict_unused_axiom_stays_unused'
].sort())
assert.deepEqual(accepted.map(([name, , line]) => [name, line]).sort((a, b) => a[1] - b[1]), [
  ['strict_slots_first', 1], ['strict_slots_second', 3], ['strict_true_intro', 5],
  ['strict_unused_axiom_stays_unused', 17]
])
assert.ok(accepted.every(([, id]) => /^l\d+$/.test(id)))
assert.deepEqual(rejected.map(([name]) => name).sort(), [
  'strict_axiom_dependency', 'strict_classical_choice', 'strict_generic_fallback',
  'strict_unused_fake_application', 'strict_proof_hole'
].sort())
assert.deepEqual(rejected.map(([name, line]) => [name, line]).sort((a, b) => a[1] - b[1]), [
  ['strict_axiom_dependency', 11], ['strict_classical_choice', 13], ['strict_generic_fallback', 15],
  ['strict_unused_fake_application', 19], ['strict_proof_hole', 22]
])
assert.deepEqual(selftestRejected, ['invalid-mutation'])

assert.match(generated, /lemma l\d+:/)
assert.ok(readFileSync(lines, 'utf8').length > 0, 'strict survey line map should be written')

// Source assumptions have identical propositions, so checking only that the
// translated theorem is provable would miss a swapped proof argument. The
// strict output must preserve the selected source slot exactly.
function lemmaBlock(id) {
  const start = generated.indexOf(`lemma ${id}:`)
  assert.notEqual(start, -1, `generated theorem ${id} should exist`)
  const next = generated.indexOf('\nlemma l', start + 1)
  return generated.slice(start, next < 0 ? generated.length : next)
}
function evidenceHasGenericFallback(theoryText, id) {
  const start = theoryText.indexOf(`lemma ${id}:`)
  if (start < 0) return true
  const next = theoryText.indexOf('\nlemma l', start + 1)
  const block = theoryText.slice(start, next < 0 ? theoryText.length : next)
  return /\bby\s+(?:assumption|auto|simp|blast|metis|meson|fastforce|force|linarith|presburger)\b/i.test(block)
}
const firstId = accepted.find(([name]) => name === 'strict_slots_first')[1]
const secondId = accepted.find(([name]) => name === 'strict_slots_second')[1]
const firstBlock = lemmaBlock(firstId)
const secondBlock = lemmaBlock(secondId)
assert.match(firstBlock, /by \(rule H0\)/)
assert.doesNotMatch(firstBlock, /by \(rule H1\)/)
assert.match(secondBlock, /by \(rule H1\)/)
assert.doesNotMatch(secondBlock, /by \(rule H0\)/)
for (const [, id] of accepted) assert.equal(evidenceHasGenericFallback(generated, id), false)

// A marker paired with a generic proof must not count as strict evidence even
// when Isabelle could independently solve that statement with simplification.
const trueId = accepted.find(([name]) => name === 'strict_true_intro')[1]
const forgedAuto = generated.replace('by (rule TrueI)', 'by simp')
assert.notEqual(forgedAuto, generated, 'supported intro proof should be present for mutation')
assert.match(lemmaBlock(trueId), /PROOF_TERM_ACCEPT/)
assert.equal(evidenceHasGenericFallback(forgedAuto, trueId), true)

assert.match(generated, /\nend\s*$/)
for (const [, id] of accepted) {
  const oracleGuard = `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${id}}) then () else error "oracle dependency: ${id}"\\<close>`
  assert.equal(generated.split(oracleGuard).length - 1, 1, `missing or duplicate oracle guard for ${id}`)
}
writeFileSync(theory, generated)
writeFileSync(`${outDir}ROOT`, 'session StrictProofTermReplayAudit = HOL + theories Replay\n')
execFileSync('isabelle', [
  'build', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-o', 'timeout=120', '-D', outDir
], { stdio: 'inherit', shell: process.platform === 'win32', env: {
  ...process.env,
  _JAVA_OPTIONS: '-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'
} })

console.log(`PASS: ${accepted.length} strict acceptances, ${rejected.length} source rejections, ` +
  `${selftestRejected.length} mutation rejection, adversarial marker check, and Isabelle replay`)
