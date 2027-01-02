import assert from 'node:assert/strict'
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import { parseStrictProofMarkers } from './strict-proof-markers.mjs'
import { splitStrictProofTheory } from './strict-proof-split.mjs'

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
  'strict_cert_refl_nat_zero',
  'strict_cert_refl_nat_succ',
  'strict_cert_refl_nat_literal',
  'strict_cert_nat_eq_symm',
  'strict_cert_nat_eq_trans',
  'strict_cert_refl_nat_ofNat',
  'strict_cert_refl_nat_variable',
  'strict_cert_refl_list_l',
  'strict_cert_refl_list_l_prime',
  'strict_cert_refl_list_subscript_one',
  'strict_cert_refl_list_subscript_two',
  'strict_cert_refl_list_subscript_five',
  'strict_cert_refl_list_xs',
  'strict_cert_refl_list_ps',
  'strict_cert_refl_array_l',
  'strict_cert_refl_array_l_prime',
  'strict_cert_refl_array_eq_refl',
  'strict_cert_refl_bool_true',
  'strict_cert_refl_bool_false',
  'strict_cert_refl_bool_variable',
  'strict_cert_let_nat',
  'strict_cert_let_prop',
  'strict_reject_refl_array_int',
  'strict_reject_cert_refl_nat_computed',
  'strict_id_wrapper',
  'strict_reject_nested_id_wrapper',
  'strict_trivial_wrapper',
  'strict_trivial_nested_certificate',
  'strict_iff_propext_intro',
  'strict_iff_propext_assumption',
  'strict_iff_mp',
  'strict_iff_mpr',
  'strict_eq_mp_prop',
  'strict_eq_mpr_prop',
  'strict_eq_mp_propext',
  'strict_eq_mpr_propext',
  'strict_reject_eq_mpr_data',
  'strict_of_eq_true',
  'strict_simp_all_eq_true',
  'strict_reprove_two_plus_two',
  'strict_reprove_three_plus_three',
  'strict_reprove_four_plus_four',
  'namespaceTheorem',
  'strict_reject_propext_arbitrary',
  'strict_reject_propext_dropped',
  'strict_reject_eq_mp_data',
  'strict_accept_binder_nat_add',
  'strict_reject_open_binder_nat_add',
  'strict_reprove_binder_nat_add_one_two',
  'strict_reprove_binder_nat_add_two_three',
  'strict_eq_trans',
  'strict_eq_congr_succ',
  'strict_cert_and_intro',
  'strict_cert_or_left',
  'strict_cert_or_right',
  'strict_cert_iff_intro',
  'strict_cert_and_left',
  'strict_cert_and_right',
  'strict_cert_third_atom',
  'strict_cert_true_intro',
  'strict_generated_proof_aux',
  'strict_generated_applied_aux',
  'strict_generated_dependent_aux',
  'strict_reject_generated_aux_unused_argument',
  'strict_generated_aux_argument_dependency',
  'strict_cert_false_elim',
  'strict_quoted_compound_binders',
  'strict_reject_defeq_premise',
  'strict_let_true_intro',
  'strict_gt_lt_swapped',
  'strict_reject_beta_application',
  'strict_reject_beta_congr',
  'strict_reject_refl_nested_data',
  'strict_reject_refl_definitional',
  'strict_reject_axiom_symm',
  'strict_reject_of_eq_true_axiom', 'strict_reject_proof_hole_eq_trans'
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
const markerEvidence=parseStrictProofMarkers(theory)
const certificatePlan=splitStrictProofTheory(theory)
assert.equal(certificatePlan.certificatePreamble,readFileSync('strict-cert-preamble.fixture','utf8'),
  'the reviewed certificate fixture must exactly match the emitted checker preamble')
const expectedCertificateNames=[
  'strict_id_wrapper','strict_imp_elim','strict_same_type_second_slot','strict_cert_and_intro',
  'strict_cert_or_left','strict_cert_or_right','strict_cert_iff_intro',
  'strict_eq_mp_prop','strict_eq_mpr_prop',
  'strict_cert_and_left','strict_cert_and_right','strict_cert_third_atom','strict_cert_true_intro',
  'strict_cert_false_elim','strict_trivial_wrapper','strict_trivial_nested_certificate',
  'strict_eq_symm','strict_eq_trans','strict_eq_refl_local','strict_eq_refl_explicit','strict_cert_refl_nat_zero','strict_cert_refl_nat_succ',
  'strict_cert_refl_nat_literal','strict_cert_refl_nat_variable','strict_cert_nat_eq_symm','strict_cert_nat_eq_trans',
  'strict_cert_refl_list_l','strict_cert_refl_list_l_prime','strict_cert_refl_list_subscript_one',
  'strict_cert_refl_list_subscript_two','strict_cert_refl_list_subscript_five','strict_cert_refl_list_xs',
  'strict_cert_refl_list_ps',
  'strict_cert_refl_array_l','strict_cert_refl_array_l_prime','strict_cert_refl_array_eq_refl',
  'strict_cert_refl_bool_true','strict_cert_refl_bool_false','strict_cert_refl_bool_variable',
  'strict_cert_let_nat','strict_cert_let_prop',
  'strict_let_true_intro',
  'strict_simp_all_eq_true',
  'strict_accept_binder_nat_add',
  'strict_reprove_two_plus_two','strict_reprove_three_plus_three','strict_reprove_four_plus_four',
  'strict_reprove_binder_nat_add_one_two','strict_reprove_binder_nat_add_two_three','namespaceTheorem',
  'strict_generated_proof_aux',
  'strict_generated_applied_aux','strict_generated_dependent_aux',
  'strict_generated_aux_argument_dependency','strict_eq_congr_succ','strict_reject_beta_application',
  'strict_reject_nested_id_wrapper'
].sort()
assert.deepEqual(certificatePlan.certificates.map(item=>item.name.split('.').at(-1)).sort(),expectedCertificateNames,
  'only the exact supported source terms must receive independent certificates')
for(const [name,proof,formula] of [
  ['strict_cert_or_left','SCLam (SCOrLeft (SCAtom 0) (SCAtom (Suc 0)) (SCHyp 0))','SCImp (SCAtom 0) (SCOr (SCAtom 0) (SCAtom (Suc 0)))'],
  ['strict_cert_or_right','SCLam (SCOrRight (SCAtom 0) (SCAtom (Suc 0)) (SCHyp 0))','SCImp (SCAtom (Suc 0)) (SCOr (SCAtom 0) (SCAtom (Suc 0)))'],
  ['strict_cert_iff_intro','SCLam (SCLam (SCAndIntro (SCHyp (Suc 0)) (SCHyp 0)))','SCImp (SCImp (SCAtom 0) (SCAtom (Suc 0))) (SCImp (SCImp (SCAtom (Suc 0)) (SCAtom 0)) (SCAnd (SCImp (SCAtom 0) (SCAtom (Suc 0))) (SCImp (SCAtom (Suc 0)) (SCAtom 0))))'],
  ['strict_eq_congr_succ','SCLam (SCNatSuccCongr (SCHyp 0))','SCImp (SCNatEq (SCNatVariable (0)) (SCNatVariable ((Suc 0)))) (SCNatEq (SCNatSuccessor (SCNatVariable (0))) (SCNatSuccessor (SCNatVariable ((Suc 0)))))'],
  ['strict_reject_beta_application','SCLam (SCApp (SCAtom 0) (SCLam (SCHyp 0)) (SCHyp 0))','SCImp (SCAtom 0) (SCAtom 0)']
]){
  const certificate=certificatePlan.certificates.find(item=>item.name.endsWith('.'+name))
  assert.ok(certificate,name+' must be mandatory strict source evidence')
  assert.equal(certificate.proof,proof,name+' must preserve recursive proof slots')
  assert.equal(certificate.formula,formula,name+' must preserve exact proposition endpoints')
  if(name==='strict_eq_congr_succ')
    assert.deepEqual(certificate.dependencyEnvRawJson.map(item=>item.name),['congrArg','rfl'])
  if(name==='strict_reject_beta_application')
    assert.deepEqual(certificate.dependencyEnvRawJson,[],
      'the typed beta application certificate has no source declaration dependencies')
}
const eqMprMarker=markerEvidence.accepted.find(item=>item.name.endsWith('.strict_eq_mpr_prop'))
const eqMprCertificate=certificatePlan.certificates.find(item=>item.name.endsWith('.strict_eq_mpr_prop'))
assert.ok(eqMprMarker&&eqMprCertificate,'exact proposition Eq.mpr must receive a source certificate')
assert.equal(eqMprCertificate.formula,
  'SCImp (SCPropEq (SCAtom 0) (SCAtom (Suc 0))) (SCImp (SCAtom (Suc 0)) (SCAtom 0))')
assert.equal(eqMprCertificate.proof,
  'SCLam (SCLam (SCPropMpr (SCAtom 0) (SCAtom (Suc 0)) (SCHyp (Suc 0)) (SCHyp 0)))')
const eqMprCertificateLine=theory.split(/\r?\n/).find(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&
  line.includes('strict_eq_mpr_prop'))
assert.ok(eqMprCertificateLine,'Eq.mpr source certificate must include its frozen raw AST evidence')
const eqMprCertificateMatch=eqMprCertificateLine.match(/^\(\* SOURCE_TERM_CERTIFICATE_ACCEPT ("(?:\\.|[^"\\])*") line \d+ lemma l\d+ checker strict_cert_checked_l\d+ expr-schema strict-raw-expr-v1 type-raw-json ("(?:\\.|[^"\\])*") value-raw-json ("(?:\\.|[^"\\])*") dependency-env-raw-json ("(?:\\.|[^"\\])*") formula ("(?:\\.|[^"\\])*") proof ("(?:\\.|[^"\\])*") \*\)$/u)
assert.ok(eqMprCertificateMatch,'Eq.mpr raw marker must match the complete source-certificate grammar')
assert.equal(JSON.parse(eqMprCertificateMatch[1]),'StrictProofTermEquality.strict_eq_mpr_prop',
  'Eq.mpr raw marker must retain its exact namespaced Lean declaration')
assert.throws(()=>splitStrictProofTheory(theory.replace(eqMprCertificateLine,
  eqMprCertificateLine.replace('SCPropMpr (SCAtom 0) (SCAtom (Suc 0))',
    'SCPropMpr (SCAtom (Suc 0)) (SCAtom 0)'))),/does not match|differs|certificate/,
  'changing the Eq.mpr source endpoints must fail independent AST reconstruction')
const eqMpMarker=markerEvidence.accepted.find(item=>item.name.endsWith('.strict_eq_mp_prop'))
const eqMpCertificate=certificatePlan.certificates.find(item=>item.name.endsWith('.strict_eq_mp_prop'))
assert.ok(eqMpMarker&&eqMpCertificate,'exact proposition Eq.mp must receive a source certificate')
assert.equal(eqMpCertificate.formula,
  'SCImp (SCPropEq (SCAtom 0) (SCAtom (Suc 0))) (SCImp (SCAtom 0) (SCAtom (Suc 0)))')
assert.equal(eqMpCertificate.proof,
  'SCLam (SCLam (SCPropMp (SCAtom 0) (SCAtom (Suc 0)) (SCHyp (Suc 0)) (SCHyp 0)))')
const eqMpCertificateLine=theory.split(/\r?\n/).find(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&
  line.includes('strict_eq_mp_prop'))
assert.ok(eqMpCertificateLine,'Eq.mp source certificate must include its frozen raw AST evidence')
assert.throws(()=>splitStrictProofTheory(theory.replace(eqMpCertificateLine,
  eqMpCertificateLine.replace('SCPropMp (SCAtom 0) (SCAtom (Suc 0))',
    'SCPropMp (SCAtom (Suc 0)) (SCAtom 0)'))),/does not match|differs|certificate/,
  'changing the Eq.mp source endpoints must fail independent AST reconstruction')
for(const name of ['strict_id_wrapper','strict_cert_and_intro','strict_cert_and_left','strict_cert_and_right','strict_cert_third_atom']){
  assert.ok(certificatePlan.certificates.some(item=>item.name.endsWith(`.${name}`)),
    `${name} must pass independent raw-expression reconstruction`)
}
for(const name of ['strict_cert_true_intro','strict_cert_false_elim']){
  assert.ok(certificatePlan.certificates.some(item=>item.name.endsWith(`.${name}`)),
    `${name} must independently reconstruct from its raw Lean expressions`)
}
const generatedAuxCertificate=certificatePlan.certificates.find(item=>item.name.endsWith('.strict_generated_proof_aux'))
assert.ok(generatedAuxCertificate,'a closed theorem that depends on private proof auxiliaries must be certified')
assert.equal(generatedAuxCertificate.formula,'SCTrue')
assert.equal(generatedAuxCertificate.proof,'SCTrueIntro')
for(const name of ['strict_generated_applied_aux','strict_generated_dependent_aux']){
  assert.ok(certificatePlan.certificates.some(item=>item.name.endsWith(`.${name}`)),
    `${name} must retain exact applied helper arguments and recursively checked body evidence`)
}
assert.ok(!certificatePlan.certificates.some(item=>item.name.endsWith('.strict_reject_generated_aux_unused_argument')),
  'an unused helper proof argument with an axiom must still reject the certificate')
const trivialCertificate=certificatePlan.certificates.find(item=>item.name.endsWith('.strict_trivial_wrapper'))
assert.ok(trivialCertificate,'trivial must be certified only with its exact exported declaration body/type evidence')
assert.equal(trivialCertificate.formula,'SCTrue')
assert.equal(trivialCertificate.proof,'SCTrueIntro')
const nestedTrivialCertificate=certificatePlan.certificates.find(item=>item.name.endsWith('.strict_trivial_nested_certificate'))
assert.ok(nestedTrivialCertificate,'trivial nested in a data lambda and conjunction must be certified')
assert.equal(nestedTrivialCertificate.formula,'SCAnd (SCTrue) (SCTrue)')
assert.equal(nestedTrivialCertificate.proof,'SCAndIntro (SCTrueIntro) (SCTrueIntro)')
for(const name of ['strict_eq_refl_local','strict_eq_refl_explicit','strict_cert_refl_nat_zero','strict_cert_refl_nat_succ',
  'strict_cert_refl_nat_literal','strict_cert_refl_nat_variable','strict_cert_nat_eq_symm','strict_cert_nat_eq_trans']){
  assert.ok(certificatePlan.certificates.some(item=>item.name.endsWith(`.${name}`)),
    `${name} must independently certify its exact Nat Eq.refl term`)
}
for(const name of ['strict_cert_refl_list_l','strict_cert_refl_list_l_prime','strict_cert_refl_list_subscript_one',
  'strict_cert_refl_list_subscript_two','strict_cert_refl_list_subscript_five','strict_cert_refl_list_xs','strict_cert_refl_list_ps']){
  const certificate=certificatePlan.certificates.find(item=>item.name.endsWith(`.${name}`))
  assert.equal(certificate?.formula,'SCListEq (SCListVariable (0)) (SCListVariable (0))',
    `${name} must preserve the exact List Nat equality carrier and source variable`)
  assert.equal(certificate?.proof,'SCListRefl (SCListVariable (0))',
    `${name} must certify the exact rfl source proof`)
}
for(const name of ['strict_cert_refl_array_l','strict_cert_refl_array_l_prime','strict_cert_refl_array_eq_refl']){
  const certificate=certificatePlan.certificates.find(item=>item.name.endsWith(`.${name}`))
  assert.equal(certificate?.formula,'SCArrayEq (SCArrayVariable (0)) (SCArrayVariable (0))',
    `${name} must preserve the exact Array Nat carrier in its separate HOL type`)
  assert.equal(certificate?.proof,'SCArrayRefl (SCArrayVariable (0))',
    `${name} must certify only its exact Array Nat reflexivity proof`)
  const block=certificatePlan.lemmaBlocks.get(certificate?.lemma)
  assert.ok(block,`${name} must be paired with its exact source lemma block`)
  assert.match(block,/strict_cert_array/,`${name} must retain its Array Nat source type`)
  assert.doesNotMatch(block,/nat list/,`${name} must not be confused with List Nat`)
}
for(const name of ['strict_cert_refl_bool_true','strict_cert_refl_bool_false','strict_cert_refl_bool_variable']){
  const certificate=certificatePlan.certificates.find(item=>item.name.endsWith(`.${name}`))
  assert.match(certificate?.formula??'',/^SCBoolEq /,`${name} must use the distinct Bool equality formula`)
  assert.match(certificate?.proof??'',/^SCBoolRefl /,`${name} must use the dedicated Bool reflexivity checker`)
}
assert.equal(certificatePlan.certificates.find(item=>item.name.endsWith('.strict_cert_refl_bool_true'))?.formula,
  'SCBoolEq (SCBoolLiteral True) (SCBoolLiteral True)')
assert.equal(certificatePlan.certificates.find(item=>item.name.endsWith('.strict_cert_refl_bool_false'))?.formula,
  'SCBoolEq (SCBoolLiteral False) (SCBoolLiteral False)')
assert.equal(certificatePlan.certificates.find(item=>item.name.endsWith('.strict_cert_refl_bool_variable'))?.formula,
  'SCBoolEq (SCBoolVariable (0)) (SCBoolVariable (0))')
for(const name of ['strict_cert_let_nat','strict_cert_let_prop']){
  const certificate=certificatePlan.certificates.find(item=>item.name.endsWith(`.${name}`))
  assert.ok(certificate,`${name} must receive a mandatory raw source certificate`)
  const markerLine=theory.split(/\r?\n/).find(line=>
    line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&line.includes(`StrictProofTermEquality.${name}`))
  const markerMatch=markerLine?.match(/SOURCE_TERM_CERTIFICATE_ACCEPT ("(?:\\.|[^"\\])*") line \d+ lemma l\d+ checker strict_cert_checked_l\d+ expr-schema strict-raw-expr-v1 type-raw-json ("(?:\\.|[^"\\])*")/)
  assert.ok(markerMatch,`${name} must retain its exact raw type JSON marker`)
  const rawType=JSON.parse(JSON.parse(markerMatch[2]))
  assert.equal(rawType.body.kind,'letE',`${name} must encode the nested expression using kind: letE`)
  assert.equal(JSON.parse(JSON.stringify(rawType)).body.kind,'letE',
    `${name} letE payload must survive a JSON round trip`)
}
const letTrueCertificate=certificatePlan.certificates.find(item=>
  item.name.endsWith('.strict_let_true_intro'))
assert.ok(letTrueCertificate,'strict_let_true_intro must receive its exact raw let certificate')
assert.equal(letTrueCertificate.formula,'SCTrue')
assert.equal(letTrueCertificate.proof,'SCTrueIntro')
const letTrueMarker=theory.split(/\r?\n/).find(line=>
  line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&line.includes('StrictProofTermEquality.strict_let_true_intro'))
const letTrueMarkerMatch=letTrueMarker?.match(/SOURCE_TERM_CERTIFICATE_ACCEPT ("(?:\\.|[^"\\])*") line \d+ lemma l\d+ checker strict_cert_checked_l\d+ expr-schema strict-raw-expr-v1 type-raw-json ("(?:\\.|[^"\\])*") value-raw-json ("(?:\\.|[^"\\])*")/)
assert.ok(letTrueMarkerMatch,'strict_let_true_intro must retain both exact raw Expr JSON payloads')
const letTrueRawType=JSON.parse(JSON.parse(letTrueMarkerMatch[2]))
const letTrueRawValue=JSON.parse(JSON.parse(letTrueMarkerMatch[3]))
assert.equal(letTrueRawType.kind,'letE')
assert.equal(letTrueRawType.domain.name,'Nat')
assert.equal(letTrueRawType.body.name,'True')
assert.equal(letTrueRawValue.name,'True.intro')
const letTrueBlock=certificatePlan.lemmaBlocks.get(letTrueCertificate.lemma)??''
assert.match(letTrueBlock,new RegExp(`strict_cert_sound\\[OF ${letTrueCertificate.checker}\\]`),
  'the raw let type must be reduced only through its independently checked source certificate')
assert.match(letTrueBlock,/show "True" using strict_cert_valid_l\d+ \./,
  'the exact checked source certificate must discharge the let-reduced proposition')
for(const name of ['strict_cert_refl_array_l','strict_cert_refl_array_l_prime']){
  const certificate=certificatePlan.certificates.find(item=>item.name.endsWith(`.${name}`))
  assert.deepEqual(certificate?.dependencyEnvRawJson.map(entry=>entry.name),['rfl'],
    `${name} must preserve the used rfl dependency`)
}
const explicitArrayReflCertificate=certificatePlan.certificates.find(item=>
  item.name.endsWith('.strict_cert_refl_array_eq_refl'))
assert.deepEqual(explicitArrayReflCertificate?.dependencyEnvRawJson,[],
  'direct Eq.refl must not acquire an unused rfl dependency')
const natSymmCertificate=certificatePlan.certificates.find(item=>item.name.endsWith('.strict_cert_nat_eq_symm'))
assert.equal(natSymmCertificate?.formula,
  'SCImp (SCNatEq (SCNatVariable (0)) (SCNatVariable ((Suc 0)))) (SCNatEq (SCNatVariable ((Suc 0))) (SCNatVariable (0)))')
assert.equal(natSymmCertificate?.proof,
  'SCLam (SCNatSymm (SCNatVariable (0)) (SCNatVariable ((Suc 0))) (SCHyp 0))')
const natTransCertificate=certificatePlan.certificates.find(item=>item.name.endsWith('.strict_cert_nat_eq_trans'))
assert.equal(natTransCertificate?.formula,
  'SCImp (SCNatEq (SCNatVariable (0)) (SCNatVariable ((Suc 0)))) (SCImp (SCNatEq (SCNatVariable ((Suc 0))) (SCNatVariable ((Suc (Suc 0))))) (SCNatEq (SCNatVariable (0)) (SCNatVariable ((Suc (Suc 0))))))')
assert.equal(natTransCertificate?.proof,
  'SCLam (SCLam (SCNatTrans (SCNatVariable (0)) (SCNatVariable ((Suc 0))) (SCNatVariable ((Suc (Suc 0)))) (SCHyp (Suc 0)) (SCHyp 0)))')
assert.ok(!certificatePlan.certificates.some(item=>item.name.endsWith('.strict_reject_cert_refl_nat_computed')),
  'computed Nat expressions must not be simplified into certificate literals')
assert.ok(!certificatePlan.certificates.some(item=>item.name.endsWith('.strict_cert_refl_nat_ofNat')),
  'a frontend-expanded numeral must not be normalized to canonical raw OfNat')
assert.ok(theory.split(/\r?\n/).some(line=>line.includes('PROOF_TERM_ACCEPT')&&line.includes('strict_trivial_wrapper')),
  'the ordinary strict replay may accept `trivial` only through its separate exact dependency-body check')
assert.ok(theory.split(/\r?\n/).some(line=>line.includes('PROOF_TERM_ACCEPT')&&line.includes('strict_reject_nested_id_wrapper')),
  'nested id must remain accepted by ordinary exact strict replay')
const nestedIdCertificate=certificatePlan.certificates.find(item=>
  item.name.endsWith('.strict_reject_nested_id_wrapper'))
assert.ok(nestedIdCertificate,
  'a nested exact id proof must receive a source certificate')
assert.match(nestedIdCertificate.proof,/SCId \(SCId \(SCHyp 0\)\)/,
  'nested id wrappers must be represented recursively in the checked proof')
assert.ok(nestedIdCertificate.dependencyEnvRawJson.some(item=>item.name==='id'),
  'nested id certificate must carry exact id declaration evidence')
const andIntroMarker=theory.split(/\r?\n/).find(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&line.includes('strict_cert_and_intro'))
assert.ok(andIntroMarker,'generated conjunction introduction certificate marker must exist')
const alteredAndIntroMarker=andIntroMarker.replace(
  'SCAndIntro (SCHyp (Suc 0)) (SCHyp 0)','SCAndIntro (SCHyp 0) (SCHyp (Suc 0))')
assert.notEqual(alteredAndIntroMarker,andIntroMarker,
  'the conjunction certificate mutation must change one exact assumption slot')
assert.throws(()=>splitStrictProofTheory(theory.replace(andIntroMarker,alteredAndIntroMarker)),
  /does not match|differs|certificate/,
  'the independent parser must reject a coordinated same-typed conjunction slot swap')
for(const name of ['strict_cert_or_left','strict_cert_iff_intro']){
  const marker=theory.split(/\r?\n/).find(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&line.includes(name))
  assert.ok(marker,name+' certificate marker must exist')
  const mutated=name==='strict_cert_or_left'
    ?marker.replace('SCOrLeft (SCAtom 0) (SCAtom (Suc 0)) (SCHyp 0)','SCOrLeft (SCAtom 0) (SCAtom (Suc 0)) (SCHyp (Suc 0))')
    :marker.replace('SCAndIntro (SCHyp (Suc 0)) (SCHyp 0)','SCAndIntro (SCHyp 0) (SCHyp (Suc 0))')
  assert.notEqual(mutated,marker,name+' proof mutation must alter an exact premise slot')
  assert.throws(()=>splitStrictProofTheory(theory.replace(marker,mutated)),/does not match|differs|certificate/,
    name+' tampering must fail independent certificate validation')
}
const trueMarker=theory.split(/\r?\n/).find(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&line.includes('strict_cert_true_intro'))
assert.ok(trueMarker,'generated True.intro certificate marker must exist')
assert.match(trueMarker,/formula "SCTrue" proof "SCTrueIntro"/)
const falseMarker=theory.split(/\r?\n/).find(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&line.includes('strict_cert_false_elim'))
assert.ok(falseMarker,'generated False.elim certificate marker must exist')
assert.match(falseMarker,/formula "SCImp \(SCFalse\) \(SCAtom 0\)" proof "SCLam \(SCFalseElim \(SCAtom 0\) \(SCHyp 0\)\)"/)
assert.throws(()=>splitStrictProofTheory(theory.replace(falseMarker,falseMarker.replace('SCFalseElim (SCAtom 0) (SCHyp 0)','SCFalseElim (SCAtom 1) (SCHyp 0)'))),
  /does not match|differs|certificate/,
  'the independent parser must reject a False.elim certificate with a changed target')
const expectedAccepted = [
  'strict_imp_elim', 'strict_same_type_second_slot', 'strict_eq_symm', 'strict_eq_refl_local',
  'strict_eq_refl_explicit', 'strict_cert_refl_nat_zero', 'strict_cert_refl_nat_succ',
  'strict_cert_refl_nat_literal', 'strict_cert_refl_nat_variable',
  'strict_id_wrapper', 'strict_trivial_wrapper', 'strict_trivial_nested_certificate',
  'strict_reject_nested_id_wrapper',
  'strict_iff_propext_intro', 'strict_iff_propext_assumption', 'strict_iff_mp', 'strict_iff_mpr',
  'strict_eq_mp_prop', 'strict_eq_mpr_prop', 'strict_eq_mp_propext', 'strict_eq_mpr_propext',
  'strict_of_eq_true',
  'strict_simp_all_eq_true',
  'strict_eq_trans', 'strict_eq_congr_succ', 'strict_reject_beta_application', 'strict_quoted_compound_binders',
  'strict_let_true_intro', 'strict_gt_lt_swapped',
  'strict_cert_and_intro', 'strict_cert_and_left', 'strict_cert_and_right',
  'strict_cert_third_atom', 'strict_cert_true_intro', 'strict_cert_false_elim',
  'strict_cert_refl_list_l','strict_cert_refl_list_l_prime','strict_cert_refl_list_subscript_one',
  'strict_cert_refl_list_subscript_two','strict_cert_refl_list_subscript_five','strict_cert_refl_list_xs',
  'strict_cert_refl_list_ps',
  'strict_cert_refl_array_l','strict_cert_refl_array_l_prime','strict_cert_refl_array_eq_refl',
  'strict_cert_refl_bool_true','strict_cert_refl_bool_false','strict_cert_refl_bool_variable',
  'strict_cert_let_nat','strict_cert_let_prop',
  'strict_cert_nat_eq_symm', 'strict_cert_nat_eq_trans'
]
const expectedRejected = [
  'strict_reject_beta_congr', 'strict_reject_refl_nested_data',
  'strict_reject_refl_definitional', 'strict_reject_axiom_symm',
  'strict_reject_defeq_premise',
  'strict_reject_propext_arbitrary', 'strict_reject_propext_dropped', 'strict_reject_eq_mp_data',
  'strict_reject_eq_mpr_data',
  'strict_reject_of_eq_true_axiom', 'strict_reject_cert_refl_nat_computed',
  'strict_reject_open_binder_nat_add',
  'strict_cert_refl_nat_ofNat', 'strict_reject_proof_hole_eq_trans','strict_reject_refl_array_int'
]
for (const name of expectedAccepted) {
  const qualified = `StrictProofTermEquality.${name}`
  const marker=markerEvidence.accepted.find(item=>item.name===qualified)
  assert.ok(marker,`${name} must have an artifact-bound strict acceptance marker`)
  assert.equal(marker.line,lineFor(name))
  assert.match(log, new RegExp(`^PROOF_TERM_ACCEPT ${qualified} l\\d+$`, 'm'))
}
for (const name of expectedRejected) {
  const qualified = `StrictProofTermEquality.${name}`
  const marker=markerEvidence.rejected.find(item=>item.name===qualified)
  assert.ok(marker,`${name} must have an artifact-bound strict rejection marker`)
  assert.equal(marker.line,lineFor(name))
  assert.match(log, new RegExp(`^PROOF_TERM_REJECT ${qualified} `, 'm'))
}
const defeqReject=markerEvidence.rejected.find(item=>item.name.endsWith('.strict_reject_refl_definitional'))
assert.equal(defeqReject?.reason,'reflexivity endpoints rely on unsupported definitional reduction',
  'reflexivity over defeq but textually different HOL endpoints must fail closed')
assert.deepEqual(defeqReject?.deps,[])
assert.equal(defeqReject?.head,'HAdd.hAdd',
  'unsupported data heads must be present in safely encoded rejection diagnostics')
const axiomReject=markerEvidence.rejected.find(item=>item.name.endsWith('.strict_reject_axiom_symm'))
assert.deepEqual(axiomReject?.deps,['StrictProofTermEquality.strict_forbidden_equality'],
  'all source axiom dependency names must be recorded in rejection diagnostics')
const proofHoleReject=markerEvidence.rejected.find(item=>item.name.endsWith('.strict_reject_proof_hole_eq_trans'))
assert.equal(proofHoleReject?.reason,'proof-hole',
  'sorryAx dependency must take precedence over an unavailable Eq.trans declaration body')
const binderNatAddAccept=markerEvidence.accepted.find(item=>item.name.endsWith('.strict_accept_binder_nat_add'))
assert.ok(binderNatAddAccept,'closed Nat addition in a proof premise under a data binder must be accepted')
const openBinderNatAddReject=markerEvidence.rejected.find(item=>item.name.endsWith('.strict_reject_open_binder_nat_add'))
assert.equal(openBinderNatAddReject?.reason,'unsupported reflexivity value expression',
  'open Nat addition operands must remain rejected')
const binderNatAddCertificate=certificatePlan.certificates.find(item=>
  item.name.endsWith('.strict_accept_binder_nat_add'))
assert.equal(binderNatAddCertificate?.normalization,true,
  'closed Nat addition beneath source data binders must carry its exact normalization')
assert.equal(binderNatAddCertificate?.normalizationFacts.length,1)
assert.equal(binderNatAddCertificate?.formula,
  'SCImp (SCNatEq (SCNatOfNat 5) (SCNatOfNat 5)) (SCImp (SCNatEq (SCNatVariable (0)) (SCNatOfNat 0)) (SCNatEq (SCNatVariable (0)) (SCNatOfNat 0)))',
  'the binder proof must preserve the exact Nat premise and conclusion')
for(const [suffix,n] of [
  ['strict_reprove_binder_nat_add_one_two',3],
  ['strict_reprove_binder_nat_add_two_three',5]
]){
  const marker=markerEvidence.accepted.find(item=>item.name.endsWith(`.${suffix}`))
  assert.ok(marker,`${suffix} must be accepted with its source proof-binder premise`)
  const certificate=certificatePlan.certificates.find(item=>item.lemma===marker.lemma)
  assert.ok(certificate,`${suffix} must have an independently reconstructed certificate`)
  assert.equal(certificate.formula,`SCImp (SCNatEq (SCNatOfNat ${n}) (SCNatOfNat ${n})) (SCTrue)`)
  assert.equal(certificate.normalization,true,`${suffix} must normalize the closed addition premise explicitly`)
  const sourceAdd=n===3?'(1::nat) + (2::nat)':'(2::nat) + (3::nat)'
  assert.ok(certificate.sourceBodyGoalText.includes(sourceAdd)&&certificate.sourceBodyGoalText.includes('\\<longrightarrow> True'),
    `${suffix} must preserve its raw addition in the source premise`)
  assert.ok(certificate.normalizationFacts.some(fact=>fact.source.includes(sourceAdd)),
    `${suffix} must carry an AST-derived equality witness for the exact source addition`)
  const sourceBlock=theory.split(`lemma ${marker.lemma}:`)[1]?.split(/\nlemma |\nML /)[0]
  assert.match(sourceBlock??'',/strict_cert_normalization_l\d+_add_0: .* by \(simp only: (?:One_nat_def|numeral_plus_numeral)/,
    `${suffix} must justify numeral normalization with its exact addition witness`)
  assert.match(sourceBlock??'',/show .* using strict_cert_valid_l\d+ unfolding strict_cert_normalization_l\d+ \./,
    `${suffix} must derive the source theorem using its normalization witness`)
}
assert.match(theory,
  /PROOF_TERM_REJECT "StrictProofTermEquality\.strict_reject_defeq_premise" "local proof reference requires unsupported definitional conversion"/,
  'local proof references must reject definitional conversions that Isabelle cannot replay')
assert.match(theory,
  /PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_let_true_intro" l\d+ line \d+/,
  'let-reduced proposition must use an explicit strict conversion')
const gtLtMarker = theory.match(/PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_gt_lt_swapped" (l\d+) line/)
assert.ok(gtLtMarker, 'canonical greater/less abbreviation conversion must be credited')
const gtLtBlock = theory.split(`lemma ${gtLtMarker[1]}:`)[1]?.split(/\nlemma |\nML /)[0]
assert.match(gtLtBlock ?? '', /by \(rule H0\)/,
  'greater-to-less conversion must reference the exact local premise')
const iffIntroMarker = theory.match(/PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_iff_propext_intro" (l\d+) line/)
assert.ok(iffIntroMarker, 'proof-derived propext must accept iff introduction with both directions')
const iffIntroBlock = theory.split(`lemma ${iffIntroMarker[1]}:`)[1]?.split(/\nlemma |\nML /)[0]
assert.match(iffIntroBlock ?? '', /proof \(rule iffI\)/,
  'propext must be replaced by an Isabelle iff derivation')
assert.match(iffIntroBlock ?? '', /by \(rule H\d+\)/,
  'both directions must retain exact source-premise references')
assert.match(iffIntroBlock ?? '', /have strict_forward:/,
  'the first direction must be retained as an object implication')
assert.ok((iffIntroBlock ?? '').includes('from strict_forward strict_left show') && (iffIntroBlock ?? '').includes('by (rule mp)'),
  'the first iffI meta-premise must derive from the exact object implication')
assert.ok((iffIntroBlock ?? '').includes('from strict_backward strict_right show') && (iffIntroBlock ?? '').includes('by (rule mp)'),
  'the reverse iffI meta-premise must derive from the exact object implication')
assert.ok(theory.includes('iffD1[OF strict_iff_premise strict_iff_argument]') &&
  theory.includes('iffD2[OF strict_iff_premise strict_iff_argument]'),
  'Iff.mp and Iff.mpr must replay through exact HOL direction rules')
assert.ok(theory.includes('iffD1[OF strict_eq_premise strict_eq_argument]') &&
  theory.includes('iffD2[OF strict_eq_premise strict_eq_argument]'),
  'Eq.mp and Eq.mpr on propositions must replay the exact HOL equality and argument')
assert.ok(theory.includes('eqTrueE[OF strict_of_eq_true_premise]'),
  'of_eq_true must replay the recursively translated proposition equality premise')
const simpAllMarker=markerEvidence.accepted.find(item=>item.name.endsWith('.strict_simp_all_eq_true'))
assert.ok(simpAllMarker,'the deterministic simp_all fixture must have an artifact-bound acceptance marker')
const simpAllCertificate=certificatePlan.certificates.find(item=>item.lemma===simpAllMarker.lemma)
assert.ok(simpAllCertificate,'the deterministic simp_all marker must map to a validated certificate record')
const simpAllBlock=certificatePlan.blocks.find(block=>block.startsWith(`lemma ${simpAllCertificate.checker}:`))
assert.ok(simpAllBlock&&simpAllBlock.includes(`lemma ${simpAllMarker.lemma}:`),
  'eq_self must replay through the exact source certificate checker for its validated wrapper proof')
for(const [suffix,n] of [
  ['strict_reprove_two_plus_two',4],
  ['strict_reprove_three_plus_three',6],
  ['strict_reprove_four_plus_four',8],
  ['namespaceTheorem',10]
]){
  const marker=markerEvidence.accepted.find(item=>item.name.endsWith(`.${suffix}`))
  assert.ok(marker,`${suffix} must have an artifact-bound strict acceptance`)
  const certificate=certificatePlan.certificates.find(item=>item.lemma===marker.lemma)
  assert.ok(certificate,`${suffix} must have an independently reconstructed certificate`)
  assert.equal(certificate.formula,`SCNatEq (SCNatOfNat ${n}) (SCNatOfNat ${n})`)
  assert.equal(certificate.proof,`SCOfEqTrue (SCEqSelf (SCNatRefl (SCNatOfNat ${n})))`)
  const sourceLine=theory.split(/\r?\n/).find(row=>row.startsWith(`(* SOURCE_TERM_CERTIFICATE_ACCEPT `)&&row.includes(` ${marker.lemma} `))
  assert.ok(sourceLine,`${suffix} must bind raw source expressions to the emitted theorem`)
  const dependencyPayload=sourceLine.match(/dependency-env-raw-json ("(?:\\.|[^"\\])*")/)
  assert.ok(dependencyPayload,`${suffix} must carry source definition evidence`)
  const dependencies=JSON.parse(JSON.parse(dependencyPayload[1])).map(entry=>entry.name)
  for(const name of ['instAddNat','Nat.add','Nat.add._f','Nat.add.match_1'])
    assert.ok(dependencies.includes(name),`${suffix} must carry exact ${name} provenance`)
  assert.ok(certificate.normalizationFacts.length>=1,`${suffix} must carry at least one exact addition witness`)
  const sourceBlock=theory.split(`lemma ${marker.lemma}:`)[1]?.split(/\nlemma |\nML /)[0]
  assert.match(sourceBlock??'',/strict_cert_normalization_l\d+_add_0: .* by \(simp only: (?:One_nat_def|numeral_plus_numeral)/,
    `${suffix} must state its explicit Nat addition normalization witness`)
  assert.match(sourceBlock??'',/show .* using strict_cert_valid_l\d+ unfolding strict_cert_normalization_l\d+ \./,
    `${suffix} must use its normalization witness to derive the exact source goal`)
}
assert.match(theory,
  /PROOF_TERM_REJECT "StrictProofTermEquality\.strict_reject_eq_mp_data" "unsupported proof-term node: let/,
  'an unused Eq.mp data transport must remain unsupported')
assert.match(theory,
  /PROOF_TERM_REJECT "StrictProofTermEquality\.strict_reject_propext_dropped" "axiom-use-mismatch" .*deps \["propext"\]/,
  'a propext dependency present only in a dropped let value must not count as a translated proof use')
assert.match(theory,
  /PROOF_TERM_REJECT "StrictProofTermEquality\.strict_reject_propext_arbitrary" "axiom-dependency" .*deps \[.*"StrictProofTermEquality\.strict_forbidden_forward".*"propext"|PROOF_TERM_REJECT "StrictProofTermEquality\.strict_reject_propext_arbitrary" "axiom-dependency" .*deps \[.*"propext".*"StrictProofTermEquality\.strict_forbidden_forward"/,
  'propext support must reject any additional arbitrary source axiom')
const compoundMarker = theory.match(/PROOF_TERM_ACCEPT "StrictProofTermEquality\.strict_quoted_compound_binders" (l\d+) line/)
assert.ok(compoundMarker, 'compound binder fixture must have a strict proof mapping')
const compoundBlock = theory.split(`lemma ${compoundMarker[1]}:`)[1]?.split(/\nlemma |\nML /)[0]
assert.match(compoundBlock ?? '', /fix x0 :: "\(nat list\)"/,
  'list binder types must be quoted in Isar fix commands')
assert.match(compoundBlock ?? '', /fix x1 :: "\(nat \\<Rightarrow> bool\)"/,
  'function binder types must be quoted in Isar fix commands')
const natSuccCertificate=certificatePlan.certificates.find(item=>item.name.endsWith('.strict_eq_congr_succ'))
assert.ok(natSuccCertificate,'Nat.succ congrArg must have one independently checked source certificate')
const natSuccBlock=theory.split(`lemma ${natSuccCertificate.lemma}:`)[1]?.split(/\nlemma |\nML /)[0]
assert.match(natSuccBlock??'',new RegExp(`by \\(rule strict_cert_sound\\[OF strict_cert_checked_${natSuccCertificate.lemma}\\]\\)`),
  'Nat.succ congrArg must use its exact checked source certificate in Isabelle')
assert.equal(certificatePlan.certificates.find(item=>item.name.endsWith('.strict_eq_symm'))?.proof,
  natSymmCertificate.proof,
  'Eq.symm source alias must bind the exact premise and swapped equality endpoints')
assert.equal(certificatePlan.certificates.find(item=>item.name.endsWith('.strict_eq_trans'))?.proof,
  natTransCertificate.proof,
  'Eq.trans source alias must bind both exact premises and their shared middle term')
assert.match(theory,/lemma strict_cert_nat_symm_holds:[\s\S]*?unfolding strict_cert_holds\.simps by \(rule HOL\.sym\)/,
  'Isabelle must derive the exact semantic symmetry schema with HOL.sym')
assert.match(theory,/lemma strict_cert_nat_trans_holds:[\s\S]*?unfolding strict_cert_holds\.simps by \(rule HOL\.trans\)/,
  'Isabelle must derive the exact semantic transitivity schema with HOL.trans')
for(const [name,expectedDependencies] of [
  ['strict_cert_nat_eq_symm',['Eq.symm','rfl']],
  ['strict_cert_nat_eq_trans',['Eq.trans']]
]){
  const line=theory.split(/\r?\n/).find(item=>item.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&item.includes(name))
  const encoded=line?.match(/dependency-env-raw-json ("(?:\\.|[^"\\])*")/u)?.[1]
  assert.ok(encoded,`${name} must carry raw declaration dependency evidence`)
  assert.deepEqual(JSON.parse(JSON.parse(encoded)).map(item=>item.name),expectedDependencies,
    `${name} must include its exact transitive nonprimitive dependency closure`)
}
const sameTypeMarker = markerEvidence.accepted.find(item=>item.name.endsWith('.strict_same_type_second_slot'))
assert.ok(sameTypeMarker, 'same-type premise fixture must have a strict proof mapping')
assert.equal((theory.match(/SOURCE_TERM_CERTIFICATE_ACCEPT /g) ?? []).length, certificatePlan.certificates.length,
  'artifact marker count must exactly equal the independently reconstructed certificate set')
const sameTypeBlock = theory.split(`lemma ${sameTypeMarker.lemma}:`)[1]?.split(/\nlemma |\nML /)[0]
const sourceCert = theory.match(/SOURCE_TERM_CERTIFICATE_ACCEPT "StrictProofTermEquality\.strict_same_type_second_slot" line \d+ lemma (l\d+) checker (strict_cert_checked_l\d+) expr-schema strict-raw-expr-v1 type-raw-json ("(?:\\.|[^"\\])*") value-raw-json ("(?:\\.|[^"\\])*") dependency-env-raw-json ("(?:\\.|[^"\\])*") formula ("(?:\\.|[^"\\])*") proof ("(?:\\.|[^"\\])*")/)
assert.ok(sourceCert && sourceCert[1] === sameTypeMarker.lemma,
  'same-type premise fixture must include independent source-term certificate evidence')
const rawType = JSON.parse(JSON.parse(sourceCert[3]))
const rawValue = JSON.parse(JSON.parse(sourceCert[4]))
assert.equal(rawType.kind, 'forallE')
assert.equal(rawType.binderInfo, 'default')
assert.equal(rawType.domain.kind, 'sort')
assert.equal(rawType.body.kind, 'forallE')
assert.equal(rawType.body.domain.kind, 'bvar')
assert.equal(rawType.body.domain.index, '0')
assert.equal(rawType.body.body.kind, 'forallE')
assert.equal(rawType.body.body.domain.index, '1')
assert.equal(rawType.body.body.body.index, '2')
assert.equal(rawValue.kind, 'lam')
assert.equal(rawValue.body.kind, 'lam')
assert.equal(rawValue.body.body.kind, 'lam')
assert.equal(rawValue.body.body.domain.index, '1')
assert.equal(rawValue.body.body.body.index, '0')
assert.doesNotMatch(sourceCert[0], /Lean\.Expr\.(?:forallE|lam)/,
  'raw expression payloads must be structural JSON rather than formatted Expr repr')
const checkerBlock = theory.split(`lemma ${sourceCert?.[2]}:`)[1]?.split(/\nlemma |\nML /)[0]
assert.match(checkerBlock ?? '', /strict_cert_check \[\] \(SCLam \(SCLam \(SCHyp 0\)\)\)/,
  'certificate must encode the second same-typed source premise as de Bruijn slot zero')
assert.match(sameTypeBlock ?? '', /strict_cert_holds \(\\<lambda>i\. nth \[x0\] i\)/,
  'source proposition slots must be interpreted by their exact ordered list')
assert.match(sameTypeBlock ?? '', /strict_cert_valid_l\d+ = strict_cert_valid_l\d+\[unfolded strict_cert_holds\.simps strict_cert_nat_value\.simps strict_cert_bool_value\.simps nth_Cons_Suc nth_Cons_0\]/,
  'only the checker-derived fact may be normalized to the emitted goal')
assert.match(sameTypeBlock ?? '', /show "\(x0 \\<longrightarrow> \(x0 \\<longrightarrow> x0\)\)" using strict_cert_valid_l\d+ \./,
  'emitted user goal must close by the exact normalized certificate fact')
assert.deepEqual((checkerBlock?.match(/by \(simp[^\n]*/g) ?? []),
  ['by (simp add: strict_cert_check.simps)'],
  'only the closed checker computation may use simp')
assert.deepEqual((sameTypeBlock?.match(/by \(simp[^\n]*/g) ?? []), [],
  'the user goal closes by the exact certificate fact')
assert.doesNotMatch(sameTypeBlock ?? '', /by \((?:auto|metis)/,
  'the user statement must not be reproved by a general tactic')
const implicationMarker = markerEvidence.accepted.find(item=>item.name.endsWith('.strict_imp_elim'))
assert.ok(implicationMarker, 'local implication application must have a strict proof mapping')
const implicationBlock = theory.split(`lemma ${implicationMarker.lemma}:`)[1]?.split(/\nlemma |\nML /)[0]
assert.ok((implicationBlock ?? '').includes('(x0 \\<longrightarrow> x1) \\<longrightarrow>'),
  'strict statement must keep the source implication chain')
assert.match(theory,
  /SOURCE_TERM_CERTIFICATE_ACCEPT "StrictProofTermEquality\.strict_imp_elim" line \d+ lemma l\d+ checker strict_cert_checked_l\d+ [^\n]*proof "SCLam \(SCLam \(SCApp \(SCAtom 0\) \(SCHyp \(Suc 0\)\) \(SCHyp 0\)\)\)"/,
  'local implication application must name its exact function and argument proofs')
assert.ok(!(implicationBlock ?? '').includes('unit \\<Rightarrow>') &&
    !(implicationBlock ?? '').includes('x2 \\<in>'),
  'proposition-valued premises must remain HOL implications')
for (const name of ['strict_cert_and_intro', 'strict_cert_and_left', 'strict_cert_and_right', 'strict_cert_third_atom']) {
  assert.ok(markerEvidence.accepted.some(item => item.name.endsWith(`.${name}`)),
    `${name} must have a bound Isabelle checker certificate`)
}
assert.match(theory, /SCAndIntro \(SCHyp \(Suc 0\)\) \(SCHyp 0\)/,
  'conjunction introduction must preserve both exact source slots')
assert.match(theory, /SCAndLeft \(SCAtom 0\) \(SCAtom \(Suc 0\)\) \(SCHyp 0\)/,
  'left projection must preserve its source conjunction type')
assert.match(theory, /SCAndRight \(SCAtom 0\) \(SCAtom \(Suc 0\)\) \(SCHyp 0\)/,
  'right projection must preserve its source conjunction type')
assert.match(theory, /SCAtom \(Suc \(Suc 0\)\)/,
  'third proposition atom indices must use explicit Suc numerals for checker reduction')
assert.match(theory, /strict_cert_bad_slot_rejected/)
assert.match(theory, /strict_cert_bad_app_argument_rejected/)
assert.match(theory, /strict_cert_bad_false_elim_rejected/)
assert.match(theory, /strict_cert_bad_id_rejected/)
assert.match(theory, /strict_cert_bad_nat_refl_rejected/)
assert.match(theory, /SCNatZero/)
const natLiteralCertificate=certificatePlan.certificates.find(item=>
  item.name.endsWith('.strict_cert_refl_nat_literal'))
assert.ok(natLiteralCertificate,'Nat literal must have an independently parsed source certificate')
assert.equal(natLiteralCertificate.formula,'SCNatEq (SCNatOfNat 5) (SCNatOfNat 5)')
assert.equal(natLiteralCertificate.proof,'SCNatRefl (SCNatOfNat 5)')
assert.match(theory, /SCNatRefl \(SCNatOfNat 5\)/)
assert.match(theory, /SCNatSuccessor/)
assert.match(theory, /SCNatVariable/)
for(const name of ['strict_cert_refl_nat_zero','strict_cert_refl_nat_succ','strict_cert_refl_nat_literal','strict_cert_refl_nat_variable']){
  const marker=theory.split(/\r?\n/).find(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&line.includes(name))
  assert.ok(marker,`${name} must emit a source-bound Nat certificate`)
  assert.match(marker,/formula "SCNatEq /)
  assert.match(marker,/proof "(?:SCLam \()?SCNatRefl /)
}
const eqSelfCertificate=certificatePlan.certificates.find(item=>item.name.endsWith('.strict_simp_all_eq_true'))
assert.ok(eqSelfCertificate,'simp_all of_eq_true (eq_self n) must have an independently reconstructed source certificate')
assert.equal(eqSelfCertificate.formula,'SCNatEq (SCNatOfNat 1) (SCNatOfNat 1)')
assert.equal(eqSelfCertificate.proof,'SCOfEqTrue (SCEqSelf (SCNatRefl (SCNatOfNat 1)))',
  'the source checker must preserve both of_eq_true and eq_self wrappers around the Nat reflexivity proof')
const eqSelfMarker=theory.split(/\r?\n/).find(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')&&
  line.includes('strict_simp_all_eq_true'))
assert.ok(eqSelfMarker,'the exact nested simp_all term must carry its source-bound certificate marker')
const dependencyToken=eqSelfMarker.match(/dependency-env-raw-json ("(?:\\.|[^"\\])*")/)
assert.ok(dependencyToken,'the certificate must bind transitive source declaration evidence')
const dependencyEvidence=JSON.parse(JSON.parse(dependencyToken[1]))
assert.deepEqual(dependencyEvidence.map(entry=>entry.name),
  ['Eq.symm','eq_self','eq_true','of_eq_true','propext','rfl','trivial'],
  'the exact proof chain must include all transitive declarations and its axiom')
const replaceDependencyEvidence=(entries)=>eqSelfMarker.replace(dependencyToken[1],JSON.stringify(JSON.stringify(entries)))
assert.throws(()=>splitStrictProofTheory(theory.replace(eqSelfMarker,
  replaceDependencyEvidence(dependencyEvidence.filter(entry=>entry.name!=='eq_true')))),
  /exact exported transitive declaration evidence/,
  'missing eq_true evidence must fail closed')
const changedEqTrueEvidence=structuredClone(dependencyEvidence)
changedEqTrueEvidence.find(entry=>entry.name==='eq_true').value.body.body={kind:'const',name:'Classical.choice',levels:[]}
assert.throws(()=>splitStrictProofTheory(theory.replace(eqSelfMarker,
  replaceDependencyEvidence(changedEqTrueEvidence))),
  /exact exported transitive declaration evidence/,
  'a changed eq_true environment body must fail closed')
for(const [name,mutate] of [
  ['eq_self',entry=>entry.value.body.body={kind:'const',name:'Classical.choice',levels:[]}],
  ['of_eq_true',entry=>entry.type.body.body={kind:'const',name:'False',levels:[]}]
]){
  const changed=structuredClone(dependencyEvidence)
  mutate(changed.find(entry=>entry.name===name))
  assert.throws(()=>splitStrictProofTheory(theory.replace(eqSelfMarker,replaceDependencyEvidence(changed))),
    /exact exported transitive declaration evidence/,
    `a changed ${name} declaration must fail closed`)
}
const proofPayloadToken=eqSelfMarker.match(/proof ("(?:\\.|[^"\\])*")/)
assert.ok(proofPayloadToken)
const wrongNatProof=eqSelfMarker.replace(proofPayloadToken[1],
  JSON.stringify('SCOfEqTrue (SCEqSelf (SCNatRefl (SCNatOfNat 2)))'))
assert.throws(()=>splitStrictProofTheory(theory.replace(eqSelfMarker,wrongNatProof)),
  /does not match the exact raw Lean type\/value expressions/,
  'a changed Nat endpoint in the wrapper certificate must fail closed')
assert.match(theory,/SCOfEqTrue \(SCEqSelf \(SCNatRefl \(SCNatOfNat 1\)\)\)/,
  'the generated Isabelle checker must replay the explicit wrapper derivation')
assert.match(theory, /SCTrueIntro/)
assert.match(theory, /SCFalseElim \(SCAtom 0\) \(SCHyp 0\)/)
assert.match(theory, /PROOF_TERM_SELFTEST_REJECT "invalid-mutation"/)
assert.ok(!markerEvidence.accepted.some(item=>item.name.startsWith('StrictProofTermEquality.strict_reject_')
  && !item.name.endsWith('.strict_reject_nested_id_wrapper')
  && !item.name.endsWith('.strict_reject_beta_application')))
assert.doesNotMatch(theory, /lemma residue_mono:|by \(metis/,
  'strict output must not include normal-mode helper proofs or reproof scripts')
writeFileSync('build/strict-proof-terms/ROOT', `session StrictProofTermExactReplay_TF_56041d5 = HOL +\n  options [quick_and_dirty = false]\n  theories Replay\n`)
execFileSync('isabelle', [
  'build', '-o', 'threads=2', '-o', 'quick_and_dirty=false', '-o', 'timeout=1200',
  '-D', 'build/strict-proof-terms'
], {
  stdio: 'inherit',
  timeout:1_350_000,
  shell: process.platform === 'win32',
  env: { ...process.env, _JAVA_OPTIONS: '-Xms64m -Xmx768m -XX:ActiveProcessorCount=2' }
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
assert.deepEqual(parseStrictProofMarkers(rejectedOnly).rejected.map(item=>item.name),
  ['StrictProofTermEquality.strict_reject_axiom_symm'])
assert.doesNotMatch(rejectedOnly, /^lemma l\d+:/m,
  'a rejected-only strict input must still produce a standalone theory with no credited lemmas')
assert.match(rejectedOnly, /\nend\s*$/)
