import assert from 'node:assert/strict'
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { execFileSync } from 'node:child_process'

const sourcePath = 'StrictProofTermEqualityFixture.lean'
const outputPath = 'build/strict-proof-terms/Replay.thy'
const manifestPath = 'build/strict-proof-terms/lines.csv'
mkdirSync('build/strict-proof-terms', { recursive: true })
const source = readFileSync(sourcePath, 'utf8')
const selected = [
  'strict_imp_elim',
  'strict_same_type_second_slot',
  'strict_eq_symm',
  'strict_eq_refl_local',
  'strict_eq_trans',
  'strict_eq_congr_succ',
  'strict_reject_beta_application',
  'strict_reject_beta_congr',
  'strict_reject_refl_nested_data',
  'strict_reject_axiom_symm'
]
const lineFor = name => {
  const lines = source.split(/\r?\n/)
  const index = lines.findIndex(line => line.startsWith(`theorem ${name} `))
  assert.notEqual(index, -1, `missing fixture theorem ${name}`)
  return index + 1
}
writeFileSync(manifestPath, selected.map(lineFor).join(','))

const log = execFileSync('lean', [
  '--run', 'Bridge.lean', '--survey-strict-proof-terms', sourcePath,
  outputPath, manifestPath
], { encoding: 'utf8' })
const theory = readFileSync(outputPath, 'utf8')
const expectedAccepted = [
  'strict_imp_elim', 'strict_same_type_second_slot', 'strict_eq_symm', 'strict_eq_refl_local',
  'strict_eq_trans', 'strict_eq_congr_succ'
]
const expectedRejected = [
  'strict_reject_beta_application', 'strict_reject_beta_congr', 'strict_reject_refl_nested_data',
  'strict_reject_axiom_symm'
]
for (const name of expectedAccepted) {
  const qualified = `StrictProofTermEquality.${name}`
  assert.match(theory, new RegExp(`PROOF_TERM_ACCEPT "${qualified}" l\\d+ line ${lineFor(name)}`),
    `${name} must have an artifact-bound strict acceptance marker`)
  assert.match(log, new RegExp(`^PROOF_TERM_ACCEPT ${qualified} l\\d+$`, 'm'))
}
for (const name of expectedRejected) {
  const qualified = `StrictProofTermEquality.${name}`
  assert.match(theory, new RegExp(`PROOF_TERM_REJECT "${qualified}" ".*" line ${lineFor(name)}`),
    `${name} must have an artifact-bound strict rejection marker`)
  assert.match(log, new RegExp(`^PROOF_TERM_REJECT ${qualified} `, 'm'))
}
for (const rule of ['rule mp', 'rule HOL.sym', 'rule HOL.trans', 'rule arg_cong']) {
  assert.ok(theory.includes(rule), `generated theory must preserve exact proof rule ${rule}`)
}
const sameTypeMarker = theory.match(/PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_same_type_second_slot" (l\d+) line/)
assert.ok(sameTypeMarker, 'same-type premise fixture must have a strict proof mapping')
const sameTypeBlock = theory.split(`lemma ${sameTypeMarker[1]}:`)[1]?.split(/\nlemma |\nML /)[0]
assert.match(sameTypeBlock ?? '', /by \(rule H1\)/,
  'strict translation must preserve the second same-typed source premise')
const implicationMarker = theory.match(/PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_imp_elim" (l\d+) line/)
assert.ok(implicationMarker, 'local implication application must have a strict proof mapping')
const implicationBlock = theory.split(`lemma ${implicationMarker[1]}:`)[1]?.split(/\nlemma |\nML /)[0]
assert.ok((implicationBlock ?? '').includes('(x0 \\<longrightarrow> x1) \\<longrightarrow>'),
  'strict statement must keep the source implication chain')
assert.ok(!(implicationBlock ?? '').includes('unit \\<Rightarrow>') &&
    !(implicationBlock ?? '').includes('x2 \\<in>'),
  'proposition-valued premises must remain HOL implications')
assert.match(theory, /PROOF_TERM_SELFTEST_REJECT "invalid-mutation"/)
assert.doesNotMatch(theory, /PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_reject_/)
assert.doesNotMatch(theory, /lemma residue_mono:|by \(metis/,
  'strict output must not include normal-mode helper proofs or reproof scripts')
