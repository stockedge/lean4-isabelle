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
  'strict_eq_refl_explicit',
  'strict_id_wrapper',
  'strict_trivial_wrapper',
  'strict_eq_trans',
  'strict_eq_congr_succ',
  'strict_quoted_compound_binders',
  'strict_reject_defeq_premise',
  'strict_let_true_intro',
  'strict_gt_lt_swapped',
  'strict_reject_beta_application',
  'strict_reject_beta_congr',
  'strict_reject_refl_nested_data',
  'strict_reject_refl_definitional',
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
  'strict_eq_refl_explicit', 'strict_id_wrapper', 'strict_trivial_wrapper',
  'strict_eq_trans', 'strict_eq_congr_succ', 'strict_quoted_compound_binders',
  'strict_let_true_intro', 'strict_gt_lt_swapped'
]
const expectedRejected = [
  'strict_reject_beta_application', 'strict_reject_beta_congr', 'strict_reject_refl_nested_data',
  'strict_reject_refl_definitional', 'strict_reject_axiom_symm',
  'strict_reject_defeq_premise'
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
assert.match(theory,
  /PROOF_TERM_REJECT "StrictProofTermEquality\.strict_reject_refl_definitional" "reflexivity endpoints rely on unsupported definitional reduction"/,
  'reflexivity over defeq but textually different HOL endpoints must fail closed')
assert.match(theory,
  /PROOF_TERM_REJECT "StrictProofTermEquality\.strict_reject_refl_definitional" .* deps \[\] head "HAdd\.hAdd"/,
  'unsupported data heads must be present in safely encoded rejection diagnostics')
assert.match(theory,
  /PROOF_TERM_REJECT "StrictProofTermEquality\.strict_reject_axiom_symm" .*deps \["StrictProofTermEquality\.strict_forbidden_equality"\]/,
  'all source axiom dependency names must be recorded in rejection diagnostics')
assert.match(theory,
  /PROOF_TERM_REJECT "StrictProofTermEquality\.strict_reject_defeq_premise" "local proof reference requires unsupported definitional conversion"/,
  'local proof references must reject definitional conversions that Isabelle cannot replay')
assert.match(theory,
  /PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_let_true_intro" l\d+ line \d+/,
  'let-reduced proposition must use an explicit strict conversion')
assert.match(theory, /unfolding Let_def/,
  'let reduction must be justified by the explicit HOL Let_def theorem')
const gtLtMarker = theory.match(/PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_gt_lt_swapped" (l\d+) line/)
assert.ok(gtLtMarker, 'canonical greater/less abbreviation conversion must be credited')
const gtLtBlock = theory.split(`lemma ${gtLtMarker[1]}:`)[1]?.split(/\nlemma |\nML /)[0]
assert.match(gtLtBlock ?? '', /by \(rule H0\)/,
  'greater-to-less conversion must reference the exact local premise')
const compoundMarker = theory.match(/PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_quoted_compound_binders" (l\d+) line/)
assert.ok(compoundMarker, 'compound binder fixture must have a strict proof mapping')
const compoundBlock = theory.split(`lemma ${compoundMarker[1]}:`)[1]?.split(/\nlemma |\nML /)[0]
assert.match(compoundBlock ?? '', /fix x0 :: "\(nat list\)"/,
  'list binder types must be quoted in Isar fix commands')
assert.match(compoundBlock ?? '', /fix x1 :: "\(nat \\<Rightarrow> bool\)"/,
  'function binder types must be quoted in Isar fix commands')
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
assert.match(implicationBlock ?? '', /rule mp\[OF H0 H1\]/,
  'local implication application must name its exact function and argument proofs')
assert.ok(!(implicationBlock ?? '').includes('unit \\<Rightarrow>') &&
    !(implicationBlock ?? '').includes('x2 \\<in>'),
  'proposition-valued premises must remain HOL implications')
assert.match(theory, /PROOF_TERM_SELFTEST_REJECT "invalid-mutation"/)
assert.doesNotMatch(theory, /PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_reject_/)
assert.doesNotMatch(theory, /lemma residue_mono:|by \(metis/,
  'strict output must not include normal-mode helper proofs or reproof scripts')
writeFileSync('build/strict-proof-terms/ROOT', `session StrictProofTermExactReplay_95d9050 = HOL +\n  options [quick_and_dirty = false]\n  theories Replay\n`)
execFileSync('isabelle', [
  'build', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-o', 'timeout=100',
  '-D', 'build/strict-proof-terms'
], {
  stdio: 'inherit',
  shell: process.platform === 'win32',
  env: { ...process.env, _JAVA_OPTIONS: '-Xms64m -Xmx512m -XX:ActiveProcessorCount=2' }
})

const rejectedOnlyDir = 'build/strict-proof-terms/rejected-only'
mkdirSync(rejectedOnlyDir, { recursive: true })
const rejectedOnlyTheory = `${rejectedOnlyDir}/Replay.thy`
const rejectedOnlyManifest = `${rejectedOnlyDir}/lines.csv`
writeFileSync(rejectedOnlyManifest, String(lineFor('strict_reject_axiom_symm')))
execFileSync('lean', [
  '--run', 'Bridge.lean', '--survey-strict-proof-terms', sourcePath,
  rejectedOnlyTheory, rejectedOnlyManifest
], { encoding: 'utf8' })
const rejectedOnly = readFileSync(rejectedOnlyTheory, 'utf8')
assert.match(rejectedOnly, /^theory Replay imports Main begin/m)
assert.match(rejectedOnly, /PROOF_TERM_REJECT "StrictProofTermEquality\.strict_reject_axiom_symm"/)
assert.doesNotMatch(rejectedOnly, /^lemma l\d+:/m,
  'a rejected-only strict input must still produce a standalone theory with no credited lemmas')
assert.match(rejectedOnly, /\nend\s*$/)
