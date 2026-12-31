import { mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import assert from 'node:assert/strict'

const outDir = 'build/strict-proof-terms/'
mkdirSync(outDir, { recursive: true })
const theory = `${outDir}Replay.thy`
const lines = `${outDir}lines.csv`
rmSync(theory, { force: true })
rmSync(lines, { force: true })

const log = execFileSync('lean', [
  '--run', 'Bridge.lean', '--survey-strict-proof-terms',
  'StrictProofTermFixture.lean', theory, lines
], { encoding: 'utf8' })

const accepted = Array.from(log.matchAll(/^PROOF_TERM_ACCEPT (\S+) (l\d+)\r?$/gm), m => [m[1], m[2]])
const rejected = Array.from(log.matchAll(/^PROOF_TERM_REJECT (\S+) (.+)\r?$/gm), m => m[1])
assert.deepEqual(accepted.map(([name]) => name), [
  'strict_slots_first', 'strict_slots_second', 'strict_true_intro', 'strict_unused_axiom_stays_unused'
])
assert.ok(accepted.every(([, id]) => /^l\d+$/.test(id)))
assert.deepEqual(rejected, [
  'strict_axiom_dependency', 'strict_classical_choice', 'strict_generic_fallback',
  'strict_unused_fake_application', 'strict_proof_hole', 'invalid-mutation'
])

const generated = readFileSync(theory, 'utf8')
assert.match(generated, /lemma l\d+:/)
assert.doesNotMatch(generated, /sorry|oops|quick_and_dirty/i)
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
const firstProof = firstBlock.slice(firstBlock.indexOf('shows '))
const secondProof = secondBlock.slice(secondBlock.indexOf('shows '))
assert.match(firstProof, /\bH0\b/)
assert.doesNotMatch(firstProof, /\bH1\b/)
assert.match(secondProof, /\bH1\b/)
assert.doesNotMatch(secondProof, /\bH0\b/)
assert.doesNotMatch(generated, /by\s+(?:auto|simp|blast|metis|meson|fastforce|force|linarith|presburger)\b/i)

const oracleChecks = accepted.map(([, id]) =>
  `ML ‹if null (Thm_Deps.all_oracles @{thms ${id}}) then () else error "oracle dependency: ${id}"›`
).join('\n')
writeFileSync(theory, `${generated}\n${oracleChecks}\n`)
writeFileSync(`${outDir}ROOT`, 'session StrictProofTermReplay = HOL + theories Replay\n')
execFileSync('isabelle', [
  'build', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-o', 'timeout=120', '-D', outDir
], { stdio: 'inherit', shell: process.platform === 'win32', env: {
  ...process.env,
  _JAVA_OPTIONS: '-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'
} })

console.log('PASS: strict proof-term slot selection, supported intro, six rejections, and Isabelle replay')
