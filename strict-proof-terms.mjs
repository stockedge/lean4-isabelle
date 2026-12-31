import { mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import assert from 'node:assert/strict'

const outDir = 'build/strict-proof-terms/'
mkdirSync(outDir, { recursive: true })
const theory = `${outDir}Replay.thy`
const lines = `${outDir}lines.csv`
rmSync(theory, { force: true })
const fixtureSource = readFileSync('StrictProofTermFixture.lean', 'utf8')
writeFileSync(lines, Array.from({ length: fixtureSource.split(/\r?\n/).length }, (_, i) => i + 1).join(','))

const log = execFileSync('lean', [
  '--run', 'Bridge.lean', '--survey-strict-proof-terms',
  'StrictProofTermFixture.lean', theory, lines
], { encoding: 'utf8' })

const generated = readFileSync(theory, 'utf8')
const accepted = Array.from(generated.matchAll(/\(\* PROOF_TERM_ACCEPT ("(?:\\.|[^"])*") (l\d+) \*\)/g),
  m => [JSON.parse(m[1]), m[2]])
const rejected = Array.from(generated.matchAll(/\(\* PROOF_TERM_REJECT ("(?:\\.|[^"])*") "(?:\\.|[^"])*" \*\)/g),
  m => JSON.parse(m[1]))
const selftestRejected = Array.from(generated.matchAll(/\(\* PROOF_TERM_SELFTEST_REJECT ("(?:\\.|[^"])*") "(?:\\.|[^"])*" \*\)/g),
  m => JSON.parse(m[1]))
assert.match(log, /PROOF_TERM_ACCEPT strict_stdout_spoof l999/)
assert.ok(!accepted.some(([name]) => name === 'strict_stdout_spoof'), 'stdout cannot forge theory evidence')
assert.deepEqual(accepted.map(([name]) => name).sort(), [
  'strict_slots_first', 'strict_slots_second', 'strict_true_intro', 'strict_unused_axiom_stays_unused'
].sort())
assert.ok(accepted.every(([, id]) => /^l\d+$/.test(id)))
assert.deepEqual(rejected.sort(), [
  'strict_axiom_dependency', 'strict_classical_choice', 'strict_generic_fallback',
  'strict_unused_fake_application', 'strict_proof_hole'
].sort())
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
const firstBlock = lemmaBlock(accepted.find(([name]) => name === 'strict_slots_first')[1])
const secondBlock = lemmaBlock(accepted.find(([name]) => name === 'strict_slots_second')[1])
assert.match(firstBlock, /by \(rule H0\)/)
assert.doesNotMatch(firstBlock, /by \(rule H1\)/)
assert.match(secondBlock, /by \(rule H1\)/)
assert.doesNotMatch(secondBlock, /by \(rule H0\)/)
assert.doesNotMatch(firstBlock + secondBlock, /by\s+(?:assumption|auto|simp|blast|metis|meson|fastforce|force|linarith|presburger)\b/i)

const oracleChecks = accepted.map(([, id]) =>
  `ML ‹if null (Thm_Deps.all_oracles @{thms ${id}}) then () else error "oracle dependency: ${id}"›`
).join('\n')
assert.match(generated, /\nend\s*$/)
writeFileSync(theory, generated.replace(/\nend\s*$/, `\n${oracleChecks}\nend\n`))
writeFileSync(`${outDir}ROOT`, 'session StrictProofTermReplay = HOL + theories Replay\n')
execFileSync('isabelle', [
  'build', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-o', 'timeout=120', '-D', outDir
], { stdio: 'inherit', shell: process.platform === 'win32', env: {
  ...process.env,
  _JAVA_OPTIONS: '-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'
} })

console.log('PASS: strict proof-term slot selection, supported intro, six rejections, and Isabelle replay')
