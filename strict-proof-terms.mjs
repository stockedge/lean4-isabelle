import { mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import assert from 'node:assert/strict'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'
import {splitStrictProofTheory,renderStrictCertificateTheory,renderStrictProofPart,
  STRICT_CERTIFICATE_THEORY_NAME} from './strict-proof-split.mjs'
import {assertEmittedProofGrammar} from './strict-proof-evidence.mjs'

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
const splitPlan = splitStrictProofTheory(generated)
const parsedMarkers=parseStrictProofMarkers(generated)
const accepted=parsedMarkers.accepted.map(({name,lemma,line})=>[name,lemma,line])
const rejected=parsedMarkers.rejected.map(({name,line})=>[name,line])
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
const certificatePattern=/\(\* SOURCE_TERM_CERTIFICATE_ACCEPT ("(?:\\.|[^"\\])*") line (\d+) lemma (l\d+) checker (strict_cert_checked_l\d+) expr-schema strict-raw-expr-v1 type-raw-json ("(?:\\.|[^"\\])*") value-raw-json ("(?:\\.|[^"\\])*") dependency-env-raw-json ("(?:\\.|[^"\\])*") formula ("(?:\\.|[^"\\])*") proof ("(?:\\.|[^"\\])*") \*\)/
function certificateFor(block,name,id){
  const match=block.match(certificatePattern)
  assert.ok(match,`${name} must include its source-term certificate marker`)
  const [,_name,line,lemma,checker,typeRawJson,valueRawJson,dependencyEnvRawJson,formulaJson,proofJson]=match
  assert.equal(JSON.parse(_name),name)
  assert.equal(lemma,id)
  return {checker,typeRawJson:JSON.parse(typeRawJson),valueRawJson:JSON.parse(valueRawJson),
    dependencyEnvRawJson:JSON.parse(dependencyEnvRawJson),
    formula:JSON.parse(formulaJson),proof:JSON.parse(proofJson)}
}
const firstCert=certificateFor(firstBlock,'strict_slots_first',firstId)
const secondCert=certificateFor(secondBlock,'strict_slots_second',secondId)
const unusedName='strict_unused_axiom_stays_unused'
const unusedId=accepted.find(([name])=>name===unusedName)[1]
const unusedBlock=lemmaBlock(unusedId)
const unusedCert=certificateFor(unusedBlock,unusedName,unusedId)
assert.equal(firstCert.proof,'SCLam (SCLam (SCHyp (Suc 0)))',
  'the first premise certificate must select de Bruijn slot 1')
assert.equal(secondCert.proof,'SCLam (SCLam (SCHyp 0))',
  'the second premise certificate must select de Bruijn slot 0')
assert.equal(unusedCert.proof,'SCLam (SCHyp 0)',
  'the unused-axiom proof must certify its local assumption reference')
assert.equal(firstCert.formula,secondCert.formula,
  'same-type assumption slots must share the exact proposition formula')
const certificateIds=new Set(splitPlan.certificates.map(certificate=>certificate.lemma))
assert.ok([...certificateIds].every(id=>accepted.some(([,acceptedId])=>acceptedId===id)),
  'every source certificate must be paired with an accepted source theorem')
for(const {lemma,checker} of splitPlan.certificates){
  const block=lemmaBlock(lemma)
  const combined=`ML \\<open>if null (Thm_Deps.all_oracles @{thms ${lemma} ${checker}}) then () else error "oracle dependency: ${lemma}"\\<close>`
  assert.equal(block.split(combined).length-1,1,
    `${lemma} must guard its source theorem and certificate checker together`)
}
for(const [id,cert,block] of [[firstId,firstCert,firstBlock],[secondId,secondCert,secondBlock],
  [unusedId,unusedCert,unusedBlock]]){
  const statement=`strict_cert_check [] (${cert.proof}) (${cert.formula})`
  const checkerLemma=`lemma ${cert.checker}: "${statement}"\n  by (simp add: strict_cert_check.simps)`
  assert.equal(generated.split(checkerLemma).length-1,1,
    `${id} must have one exact closed checker computation`)
  assert.equal((block.match(new RegExp(`strict_cert_sound\\[OF ${cert.checker}\\]`,'g'))||[]).length,1,
    `${id} must consume its matching checker theorem`)
  const combined=`ML \\<open>if null (Thm_Deps.all_oracles @{thms ${id} ${cert.checker}}) then () else error "oracle dependency: ${id}"\\<close>`
  assert.equal(block.split(combined).length-1,1,
    `${id} must guard its source lemma and certificate checker together`)
  assert.doesNotMatch(block,new RegExp(`Thm_Deps\\.all_oracles @\\{thms ${id}\\}`),
    `${id} must not rely on a source-only oracle guard`)
}
assert.match(firstBlock,/strict_cert_sound\[OF strict_cert_checked_l\d+\]/)
assert.match(secondBlock,/strict_cert_sound\[OF strict_cert_checked_l\d+\]/)
assert.match(unusedBlock,/strict_cert_sound\[OF strict_cert_checked_l\d+\]/)
for (const [, id] of accepted) assert.equal(evidenceHasGenericFallback(generated, id), false)

// A marker paired with a generic proof must not count as strict evidence even
// when Isabelle could independently solve that statement with simplification.
const trueId = accepted.find(([name]) => name === 'strict_true_intro')[1]
const trueBlock = lemmaBlock(trueId)
const forgedTrueBlock = trueBlock.replace(
  /show "True" using strict_cert_valid_l\d+ \./,
  'show "True" by simp')
assert.notEqual(forgedTrueBlock, trueBlock, 'certified True.intro proof should be present for mutation')
const forgedAuto = generated.replace(trueBlock, forgedTrueBlock)
assert.match(trueBlock, /PROOF_TERM_ACCEPT/)
assert.equal(evidenceHasGenericFallback(forgedAuto, trueId), true)
assert.throws(()=>splitStrictProofTheory(forgedAuto),/source theorem block differs/,
  'a valid acceptance marker must not survive replacing its certified True.intro proof with simp')

assert.match(generated, /\nend\s*$/)
for (const [, id] of accepted) {
  if(certificateIds.has(id))continue
  const oracleGuard = `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${id}}) then () else error "oracle dependency: ${id}"\\<close>`
  assert.equal(generated.split(oracleGuard).length - 1, 1, `missing or duplicate oracle guard for ${id}`)
}
writeFileSync(theory, generated)
writeFileSync(`${outDir}ROOT`, 'session StrictProofTermReplayAudit_EqTransport_d97234d = HOL + theories Replay\n')
execFileSync('isabelle', [
  'build', '-o', 'threads=2', '-o', 'quick_and_dirty=false', '-o', 'timeout=1200', '-D', outDir
], { stdio: 'inherit', timeout:1_350_000, shell: process.platform === 'win32', env: {
  ...process.env,
  _JAVA_OPTIONS: '-Xms64m -Xmx768m -XX:ActiveProcessorCount=2'
} })

// Proposition extensionality is accepted only when its exact source directions
// are replayed through HOL equality and iffI's meta-implication premises.
const equalityDir = 'build/strict-proof-equality/'
mkdirSync(equalityDir, { recursive: true })
const equalitySourcePath = 'StrictProofTermEqualityFixture.lean'
const equalitySource = readFileSync(equalitySourcePath, 'utf8')
const equalityNames = [
  'strict_iff_propext_intro', 'strict_iff_propext_assumption',
  'strict_iff_mp', 'strict_iff_mpr', 'strict_eq_mp_prop', 'strict_eq_mpr_prop',
  'strict_eq_mp_propext', 'strict_eq_mpr_propext',
  'strict_of_eq_true', 'strict_simp_all_eq_true', 'strict_reject_of_eq_true_axiom',
  'strict_reject_propext_arbitrary', 'strict_reject_propext_dropped', 'strict_reject_eq_mp_data'
]
const equalityLineFor = name => {
  const index = equalitySource.split(/\r?\n/).findIndex(line => line.startsWith(`theorem ${name} `))
  assert.notEqual(index, -1, `missing equality fixture ${name}`)
  return index + 1
}
const equalityTheoryPath = `${equalityDir}Replay.thy`
const equalityManifestPath = `${equalityDir}lines.csv`
writeFileSync(equalityManifestPath, equalityNames.map(equalityLineFor).join(','))
execFileSync('lean', [
  '--run', bridge, '--survey-strict-proof-terms', equalitySourcePath,
  equalityTheoryPath, equalityManifestPath
], { encoding: 'utf8' })
const equalityTheory = readFileSync(equalityTheoryPath, 'utf8')
const equalityMarkers = parseStrictProofMarkers(equalityTheory)
const equalitySplitPlan = splitStrictProofTheory(equalityTheory)
assert.deepEqual(equalityMarkers.accepted.map(marker => marker.name.split('.').at(-1)).sort(), [
  'strict_iff_propext_intro', 'strict_iff_propext_assumption', 'strict_iff_mp', 'strict_iff_mpr',
  'strict_eq_mp_prop', 'strict_eq_mpr_prop', 'strict_eq_mp_propext', 'strict_eq_mpr_propext',
  'strict_of_eq_true', 'strict_simp_all_eq_true'
].sort())
assert.deepEqual(equalityMarkers.rejected.map(marker => marker.name.split('.').at(-1)).sort(), [
  'strict_reject_propext_arbitrary', 'strict_reject_propext_dropped', 'strict_reject_eq_mp_data',
  'strict_reject_of_eq_true_axiom'
].sort())
const introMarker = equalityMarkers.accepted.find(marker => marker.name.endsWith('.strict_iff_propext_intro'))
assert.ok(introMarker)
assert.equal(introMarker.line, equalityLineFor('strict_iff_propext_intro'))
const equalityBlockFor = marker => {
  const block=equalitySplitPlan.lemmaBlocks.get(marker.lemma)
  assert.ok(block,`validated strict split must contain exact source lemma ${marker.lemma}`)
  return block.replace(/\nend\s*$/,'')
}
const equalityBlock = equalityBlockFor(introMarker)
assert.match(equalityBlock, /proof \(rule iffI\)/)
assert.match(equalityBlock, /have strict_forward: /)
assert.match(equalityBlock, /have strict_backward: /)
assert.ok(equalityBlock.includes('from strict_forward strict_left show'))
assert.ok(equalityBlock.includes('from strict_backward strict_right show'))
assert.equal((equalityBlock.match(/by \(rule mp\)/g) || []).length, 2)
assertEmittedProofGrammar(equalityBlock)
assert.ok(equalityTheory.includes('iffD1[OF strict_iff_premise strict_iff_argument]'))
assert.ok(equalityTheory.includes('iffD2[OF strict_iff_premise strict_iff_argument]'))
assert.ok(equalityTheory.includes('iffD1[OF strict_eq_premise strict_eq_argument]'))
assert.ok(equalityTheory.includes('iffD2[OF strict_eq_premise strict_eq_argument]'))
assert.ok(equalityTheory.includes('eqTrueE[OF strict_of_eq_true_premise]'))
const simpAllMarker=equalityMarkers.accepted.find(marker=>marker.name.endsWith('.strict_simp_all_eq_true'))
assert.ok(simpAllMarker,'simp_all eq_self source theorem must remain accepted')
const simpAllCertificate=certificateFor(equalityBlockFor(simpAllMarker),simpAllMarker.name,simpAllMarker.lemma)
assert.equal(simpAllCertificate.proof,'SCOfEqTrue (SCEqSelf (SCNatRefl (SCNatOfNat 1)))',
  'the source certificate must preserve the of_eq_true and eq_self wrappers around exact Nat reflexivity')
assert.equal(simpAllCertificate.formula,
  'SCNatEq (SCNatOfNat 1) (SCNatOfNat 1)',
  'the reflexivity premise must conclude the exact source equality')
assert.deepEqual(JSON.parse(simpAllCertificate.dependencyEnvRawJson).map(entry=>entry.name),
  ['Eq.symm','eq_self','eq_true','of_eq_true','propext','rfl','trivial'],
  'the wrapper certificate must retain its exact transitive declaration closure')
const equalityCertificateLemmas=new Set(equalitySplitPlan.certificates.map(certificate=>certificate.lemma))
for (const marker of equalityMarkers.accepted) {
  const block=equalityBlockFor(marker)
  if(equalityCertificateLemmas.has(marker.lemma))continue
  assertEmittedProofGrammar(block)
}
const arbitraryAxiom = equalityMarkers.rejected.find(marker => marker.name.endsWith('.strict_reject_propext_arbitrary'))
const droppedPropext = equalityMarkers.rejected.find(marker => marker.name.endsWith('.strict_reject_propext_dropped'))
const unsupportedDataTransport = equalityMarkers.rejected.find(marker => marker.name.endsWith('.strict_reject_eq_mp_data'))
assert.equal(arbitraryAxiom.reason, 'axiom-dependency')
assert.ok(arbitraryAxiom.deps.includes('propext'))
assert.ok(arbitraryAxiom.deps.includes('StrictProofTermEquality.strict_forbidden_forward'))
assert.equal(droppedPropext.reason, 'axiom-use-mismatch')
assert.deepEqual(droppedPropext.deps, ['propext'])
assert.match(unsupportedDataTransport.reason, /^unsupported proof-term node: let/)
// Keep the reviewed checker definitions in their own parent session. The
// source theory contains the same authenticated preamble, but replaying it in
// this leaf session makes the equality fixture repeat the expensive checker
// proof along with its source certificates. The split preserves every source
// block and redirects only the theory import to the checked parent.
const equalitySharedTheory=renderStrictCertificateTheory(equalitySplitPlan.certificatePreamble)
assert.ok(equalitySplitPlan.certificatePreamble)
assert.ok(equalitySplitPlan.certificates.length,
  'equality replay must contain source certificates before sharing the checker preamble')
const equalitySupportDir=`${equalityDir}certificate-support/`
mkdirSync(equalitySupportDir,{recursive:true})
writeFileSync(`${equalitySupportDir}${STRICT_CERTIFICATE_THEORY_NAME}.thy`,equalitySharedTheory)
writeFileSync(`${equalitySupportDir}ROOT`, `session LeanCertSupport = HOL + theories ${STRICT_CERTIFICATE_THEORY_NAME}\n`)
const equalityReplayName='EqTransportReplay'
const equalityReplayPath=`${equalityDir}${equalityReplayName}.thy`
const equalityReplay=renderStrictProofPart({plan:equalitySplitPlan,theoryName:equalityReplayName,blocks:equalitySplitPlan.blocks})
writeFileSync(equalityReplayPath,equalityReplay)
const equalityReplayPlan=splitStrictProofTheory(equalityReplay,{sharedCertificatePreamble:equalitySplitPlan.certificatePreamble})
assert.equal(equalityReplayPlan.certificatePreamble,equalitySplitPlan.certificatePreamble,
  'emitted equality replay must import the exact authenticated certificate preamble')
assert.deepEqual(equalityReplayPlan.blocks,equalitySplitPlan.blocks,
  'emitted equality replay must preserve every generated source block byte-for-byte')
writeFileSync(`${equalityDir}ROOT`,
  `session StrictProofTermPropextReplay_EqTransport_d97234d = LeanCertSupport + theories ${equalityReplayName}\n`)
execFileSync('isabelle', [
  'build', '-d', equalitySupportDir, '-o', 'threads=2', '-o', 'quick_and_dirty=false', '-o', 'timeout=1200', '-D', equalityDir
], { stdio: 'inherit', timeout:1_350_000, shell: process.platform === 'win32', env: {
  ...process.env,
  _JAVA_OPTIONS: '-Xms64m -Xmx768m -XX:ActiveProcessorCount=2'
} })

console.log(`PASS: ${accepted.length} strict acceptances, ${rejected.length} source rejections, ` +
  `${selftestRejected.length} mutation rejection, propext/Iff replay, adversarial marker check, and Isabelle replay`)
