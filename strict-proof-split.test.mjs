import test from 'node:test'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {renderStrictProofPart,splitStrictProofTheory,renderStrictCertificateTheory,
  strictCertificatePreambleFromTheory,STRICT_CERTIFICATE_THEORY_NAME,STRICT_CERTIFICATE_IMPORT} from './strict-proof-split.mjs'
import {parseStrictProofRejectLine} from './strict-proof-markers.mjs'
import {reconstructStrictSourceCertificate} from './strict-source-certificate.mjs'

const bridgeSource=readFileSync(new URL('./Bridge.lean',import.meta.url),'utf8').replace(/\r\n/g,'\n')
assert.ok(bridgeSource.includes('\\\\<in> set G.'),
  'Bridge certificate preamble must retain the Isabelle set-membership symbol')
const bridgePreambleSource=bridgeSource.match(/private def strictCertIsabellePreamble : String :=([\s\S]*?)\n\nprivate def strictProofMutationCheck/u)?.[1]
assert.ok(bridgePreambleSource,'Bridge must contain the reviewed strict certificate preamble')
const decodedBridgePreamble=[...bridgePreambleSource.matchAll(/"((?:\\.|[^"\\])*)"/gu)]
  .map(([,literal])=>JSON.parse(`"${literal}"`)).join('')
const preamble=readFileSync(new URL('./strict-cert-preamble.fixture',import.meta.url),'utf8').replace(/\r\n/g,'\n')
assert.equal(decodedBridgePreamble,preamble,
  'the decoded Bridge preamble must match the independent pinned Isabelle definitions fixture')
assert.match(preamble,/^  "strict_cert_nat_closed_value SCNatZero = Some 0"$/mu,
  'the first closed Nat equation must not use a continuation bar')
assert.doesNotMatch(preamble,/^\| "strict_cert_nat_closed_value SCNatZero/mu,
  'only subsequent closed Nat equations may use continuation bars')
const rawSort={kind:'sort',level:{kind:'zero'}}
const rawConst=name=>({kind:'const',name,levels:[]})
const rawBvar=index=>({kind:'bvar',index:String(index)})
const rawForall=(name,domain,body)=>({kind:'forallE',name,binderInfo:'default',domain,body})
const rawLam=(name,domain,body)=>({kind:'lam',name,binderInfo:'default',domain,body})
const rawApps=(fn,...args)=>args.reduce((functionExpr,argument)=>({kind:'app',function:functionExpr,argument}),fn)
const typeRawJson=JSON.stringify(rawForall('P',rawSort,rawForall('h',rawBvar(0),rawBvar(1))))
const valueRawJson=JSON.stringify(rawLam('P',rawSort,rawLam('h',rawBvar(0),rawBvar(0))))
const formula='SCImp (SCAtom 0) (SCAtom 0)'
const proof='SCLam (SCHyp 0)'

const theory=String.raw`theory Replay imports Main begin
unbundle bit_operations_syntax
lemma l0: "True"
  by simp
${preamble}lemma strict_cert_checked_l1: "strict_cert_check [] (${proof}) (${formula})"
  by (simp add: strict_cert_check.simps)
lemma l1: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
(* PROOF_TERM_ACCEPT "strict_certificate" l1 line 2 *)
(* SOURCE_TERM_CERTIFICATE_ACCEPT "strict_certificate" line 2 lemma l1 checker strict_cert_checked_l1 expr-schema strict-raw-expr-v1 type-raw-json ${JSON.stringify(typeRawJson)} value-raw-json ${JSON.stringify(valueRawJson)} dependency-env-raw-json ${JSON.stringify('[]')} formula ${JSON.stringify(formula)} proof ${JSON.stringify(proof)} *)
proof (rule allI)+
  fix x0 :: bool
  have strict_cert_valid_l1: "strict_cert_holds (\<lambda>i. nth [x0] i) [] [] [] [] (${formula})"
    by (rule strict_cert_sound[OF strict_cert_checked_l1])
  note strict_cert_valid_l1 = strict_cert_valid_l1[unfolded strict_cert_holds.simps strict_cert_nat_value.simps strict_cert_bool_value.simps nth_Cons_Suc nth_Cons_0]
  show "(x0 \<longrightarrow> x0)" using strict_cert_valid_l1 .
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l1 strict_cert_checked_l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "True"
  by simp
end
`

function sourceCertificateBlock({id,name,line,typeRaw,valueRaw,dependencyEvidence=[]}){
  const typeRawJson=JSON.stringify(typeRaw),valueRawJson=JSON.stringify(valueRaw)
  const dependencyEnvJson=JSON.stringify(dependencyEvidence)
  const reconstructed=reconstructStrictSourceCertificate({typeRaw,valueRaw,dependencyEvidence})
  const checker=`strict_cert_checked_${id}`
  const proofTermMarker=`(* PROOF_TERM_ACCEPT "${name}" ${id} line ${line} *)`
  const marker=`(* SOURCE_TERM_CERTIFICATE_ACCEPT "${name}" line ${line} lemma ${id} checker ${checker} expr-schema strict-raw-expr-v1 type-raw-json ${JSON.stringify(typeRawJson)} value-raw-json ${JSON.stringify(valueRawJson)} dependency-env-raw-json ${JSON.stringify(dependencyEnvJson)} formula ${JSON.stringify(reconstructed.formula)} proof ${JSON.stringify(reconstructed.proof)} *)`
  const fixed=reconstructed.dataNames.map(value=>`  fix ${value} :: ${reconstructed.listNames.includes(value)?'"(nat list)"':reconstructed.arrayNames.includes(value)?'"strict_cert_array"':reconstructed.natNames.includes(value)?'nat':'bool'}`).join('\n')
  const listValueUnfolding=reconstructed.listNames.length?' strict_cert_list_value.simps':''
  const arrayValueUnfolding=reconstructed.arrayNames.length?' strict_cert_array_value.simps':''
  const boolNames=reconstructed.boolNames??[]
  const boolValueUnfolding=' strict_cert_bool_value.simps'
  const proofStart=reconstructed.dataNames.length?'proof (rule allI)+\n':'proof -\n'
  const proofBody=proofStart+`${fixed}\n`+
    `  have strict_cert_valid_${id}: "strict_cert_holds (\\<lambda>i. nth [${reconstructed.propNames.join(', ')}] i) [${reconstructed.natNames.join(', ')}] [${reconstructed.listNames.join(', ')}] [${reconstructed.arrayNames.join(', ')}] [${boolNames.join(', ')}] (${reconstructed.formula})"\n`+
    `    by (rule strict_cert_sound[OF ${checker}])\n`+
    `  note strict_cert_valid_${id} = strict_cert_valid_${id}[unfolded strict_cert_holds.simps strict_cert_nat_value.simps${listValueUnfolding}${arrayValueUnfolding}${boolValueUnfolding} nth_Cons_Suc nth_Cons_0]\n`+
    `  show "${reconstructed.bodyGoalText}" using strict_cert_valid_${id} .\nqed`
  const checkerLemma=`lemma ${checker}: "strict_cert_check [] (${reconstructed.proof}) (${reconstructed.formula})"\n  by (simp add: strict_cert_check.simps)\n`
  const lemma=`lemma ${id}: "${reconstructed.goalText}"\n${proofTermMarker}\n${marker}\n${proofBody}\n`+
    `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${id} ${checker}}) then () else error "oracle dependency: ${id}"\\<close>\n`
  return checkerLemma+lemma
}

test('splitter independently binds True, False, and exact id source certificates',()=>{
  const trueType=rawConst('True'),trueValue=rawConst('True.intro')
  const falseType=rawForall('P',rawSort,rawForall('h',rawConst('False'),rawBvar(1)))
  const falseValue=rawLam('P',rawSort,rawLam('h',rawConst('False'),
    rawApps({kind:'const',name:'False.elim',levels:[{kind:'zero'}]},rawBvar(1),rawBvar(0))))
  const identityType=rawForall('P',rawSort,rawForall('h',rawBvar(0),rawBvar(1)))
  const identityValue=rawLam('P',rawSort,rawLam('h',rawBvar(0),
    rawApps({kind:'const',name:'id',levels:[{kind:'zero'}]},rawBvar(1),rawBvar(0))))
  const idLevel={kind:'param',name:'u'}
  const identityEnvironment=[{name:'id',kind:'definition',levelParams:['u'],
    type:{kind:'forallE',name:'α',binderInfo:'implicit',domain:{kind:'sort',level:idLevel},
      body:rawForall('a',rawBvar(0),rawBvar(1))},
    value:{kind:'lam',name:'α',binderInfo:'implicit',domain:{kind:'sort',level:idLevel},
      body:rawLam('a',rawBvar(0),rawBvar(0))}}]
  const trivialType=rawConst('True'),trivialValue=rawConst('trivial')
  const trivialEnvironment=[{name:'trivial',kind:'theorem',levelParams:[],type:rawConst('True'),value:rawConst('True.intro')}]
  const nestedTrivialType=rawForall('P',rawSort,rawApps(rawConst('And'),rawConst('True'),rawConst('True')))
  const nestedTrivialValue=rawLam('P',rawSort,rawApps({kind:'const',name:'And.intro',levels:[]},
    rawConst('True'),rawConst('True'),rawConst('trivial'),rawConst('True.intro')))
  const natType=rawConst('Nat')
  const eqConst={kind:'const',name:'Eq',levels:[{kind:'succ',of:{kind:'zero'}}]}
  const reflConst={kind:'const',name:'Eq.refl',levels:[{kind:'succ',of:{kind:'zero'}}]}
  const natVariableType=rawForall('n',natType,rawApps(eqConst,natType,rawBvar(0),rawBvar(0)))
  const natVariableValue=rawLam('n',natType,rawApps(reflConst,natType,rawBvar(0)))
  const natLiteralType=rawApps(eqConst,natType,{kind:'lit',literalKind:'nat',value:'5'},{kind:'lit',literalKind:'nat',value:'5'})
  const rflConst={kind:'const',name:'rfl',levels:[{kind:'succ',of:{kind:'zero'}}]}
  const natLiteralRfl=rawApps(rflConst,natType,{kind:'lit',literalKind:'nat',value:'5'})
  const boolType=rawConst('Bool')
  const boolEq=(left,right)=>rawApps(eqConst,boolType,left,right)
  const boolRefl=value=>rawApps(reflConst,boolType,value)
  const boolLiteral=rawConst('Bool.true')
  const boolLiteralType=boolEq(boolLiteral,boolLiteral)
  const boolLiteralProof=boolRefl(boolLiteral)
  const boolVariableType=rawForall('b',boolType,boolEq(rawBvar(0),rawBvar(0)))
  const boolVariableProof=rawLam('b',boolType,boolRefl(rawBvar(0)))
  const param={kind:'param',name:'u'},b0=rawBvar(0),b1=rawBvar(1)
  const depForall=(name,domain,body)=>({kind:'forallE',name,binderInfo:'implicit',domain,body})
  const depLam=(name,domain,body)=>({kind:'lam',name,binderInfo:'implicit',domain,body})
  const rflEnvironment=[...trivialEnvironment,{name:'rfl',kind:'definition',levelParams:['u'],
    type:depForall('α',{kind:'sort',level:param},depForall('a',b0,
      rawApps({kind:'const',name:'Eq',levels:[param]},b1,b0,b0))),
    value:depLam('α',{kind:'sort',level:param},depLam('a',b0,
      rawApps({kind:'const',name:'Eq.refl',levels:[param]},b1,b0)))}]
  const checkedTheory=`theory TruthCertificate imports Main begin\n${preamble}`+
    sourceCertificateBlock({id:'l0',name:'truth',line:1,typeRaw:trueType,valueRaw:trueValue})+
    sourceCertificateBlock({id:'l1',name:'false_elim',line:2,typeRaw:falseType,valueRaw:falseValue})+
    sourceCertificateBlock({id:'l2',name:'id_wrapper',line:3,typeRaw:identityType,valueRaw:identityValue,
      dependencyEvidence:identityEnvironment})+
    sourceCertificateBlock({id:'l3',name:'trivial_wrapper',line:4,typeRaw:trivialType,valueRaw:trivialValue,
      dependencyEvidence:trivialEnvironment})+
    sourceCertificateBlock({id:'l4',name:'nested_trivial',line:5,typeRaw:nestedTrivialType,
      valueRaw:nestedTrivialValue,dependencyEvidence:trivialEnvironment})+
    sourceCertificateBlock({id:'l5',name:'nat_refl',line:6,typeRaw:natVariableType,valueRaw:natVariableValue})+
    sourceCertificateBlock({id:'l6',name:'rfl_literal',line:7,typeRaw:natLiteralType,valueRaw:natLiteralRfl,
      dependencyEvidence:[rflEnvironment[1]]})+
    sourceCertificateBlock({id:'l7',name:'bool_literal_refl',line:8,typeRaw:boolLiteralType,valueRaw:boolLiteralProof})+
    sourceCertificateBlock({id:'l8',name:'bool_variable_refl',line:9,typeRaw:boolVariableType,valueRaw:boolVariableProof})+'end\n'
  const plan=splitStrictProofTheory(checkedTheory)
  assert.match(preamble,/datatype strict_cert_bool = SCBoolVariable nat \| SCBoolLiteral bool/)
  assert.match(preamble,/strict_cert_bool_value ws \(SCBoolVariable n\) = nth ws n/)
  assert.match(preamble,/strict_cert_holds r xs ys zs ws \(SCBoolEq a b\) = \(strict_cert_bool_value ws a = strict_cert_bool_value ws b\)/)
  assert.deepEqual(plan.certificates.map(item=>item.name),
    ['truth','false_elim','id_wrapper','trivial_wrapper','nested_trivial','nat_refl','rfl_literal',
      'bool_literal_refl','bool_variable_refl'])
  assert.deepEqual(plan.certificates.find(item=>item.name==='trivial_wrapper').dependencyEnvRawJson,
    trivialEnvironment,'split certificate retains its exact dependency evidence')
  assert.deepEqual(plan.certificates.find(item=>item.name==='rfl_literal').dependencyEnvRawJson,
    [rflEnvironment[1]],'split certificate retains its exact rfl declaration evidence')
  assert.deepEqual(plan.certificates.find(item=>item.name==='id_wrapper').dependencyEnvRawJson,
    identityEnvironment,'split certificate retains its exact id declaration evidence')
  const nestedTrivialCertificate=plan.certificates.find(item=>item.name==='nested_trivial')
  assert.equal(nestedTrivialCertificate.formula,'SCAnd (SCTrue) (SCTrue)')
  assert.equal(nestedTrivialCertificate.proof,'SCAndIntro (SCTrueIntro) (SCTrueIntro)')
  const boolLiteralCertificate=plan.certificates.find(item=>item.name==='bool_literal_refl')
  assert.equal(boolLiteralCertificate.formula,'SCBoolEq (SCBoolLiteral True) (SCBoolLiteral True)')
  assert.equal(boolLiteralCertificate.proof,'SCBoolRefl (SCBoolLiteral True)')
  const boolVariableCertificate=plan.certificates.find(item=>item.name==='bool_variable_refl')
  assert.equal(boolVariableCertificate.formula,'SCBoolEq (SCBoolVariable (0)) (SCBoolVariable (0))')
  assert.equal(boolVariableCertificate.proof,'SCBoolRefl (SCBoolVariable (0))')
  assert.match(plan.lemmaBlocks.get('l8'),/strict_cert_bool_value\.simps/)
  assert.match(checkedTheory,/strict_cert_check \[\] \(SCNatRefl \(SCNatVariable \(0\)\)\) \(SCNatEq \(SCNatVariable \(0\)\) \(SCNatVariable \(0\)\)\)/)
  assert.match(checkedTheory,/fix x0 :: nat/)
  assert.ok(checkedTheory.includes('strict_cert_holds (\\<lambda>i. nth [] i) [x0] [] [] []'),
    'Nat variables must be supplied through the typed Nat valuation')
  const tampered=checkedTheory.replace('proof "SCLam (SCFalseElim (SCAtom 0) (SCHyp 0))"',
    'proof "SCLam (SCFalseElim (SCAtom 1) (SCHyp 0))"')
  assert.throws(()=>splitStrictProofTheory(tampered),/does not match|differs|certificate/)
  const malformedFalseValue=structuredClone(falseValue)
  malformedFalseValue.body.body.function.function.levels=[{kind:'succ',of:{kind:'zero'}}]
  const malformedUniverse=checkedTheory.replace(JSON.stringify(JSON.stringify(falseValue)),
    JSON.stringify(JSON.stringify(malformedFalseValue)))
  assert.throws(()=>splitStrictProofTheory(malformedUniverse),/False\.elim has an unsupported universe level/)
  const malformedId=checkedTheory.replace('proof "SCLam (SCId (SCHyp 0))"',
    'proof "SCLam (SCId (SCHyp 1))"')
  assert.throws(()=>splitStrictProofTheory(malformedId),/does not match|differs|certificate/)
  const forgedTrivialEvidence=structuredClone(trivialEnvironment)
  forgedTrivialEvidence[0].value=rawConst('False')
  const forgedTrivial=checkedTheory.replace(JSON.stringify(JSON.stringify(trivialEnvironment)),
    JSON.stringify(JSON.stringify(forgedTrivialEvidence)))
  assert.throws(()=>splitStrictProofTheory(forgedTrivial),/exact exported declaration type\/body evidence/)
  const forgedRflEvidence=structuredClone(rflEnvironment[1])
  forgedRflEvidence.value.body.body=rawConst('True.intro')
  const forgedRfl=checkedTheory.replace(JSON.stringify(JSON.stringify([rflEnvironment[1]])),
    JSON.stringify(JSON.stringify([forgedRflEvidence])))
  assert.throws(()=>splitStrictProofTheory(forgedRfl),/exact exported declaration type\/body evidence/)
  const malformedNatRefl=checkedTheory.replace('proof "SCNatRefl (SCNatVariable (0))"',
    'proof "SCNatRefl (SCNatVariable ((Suc 0)))"')
  assert.throws(()=>splitStrictProofTheory(malformedNatRefl),/does not match|differs|certificate/)
  const tamperedBoolRefl=checkedTheory.replace('proof "SCBoolRefl (SCBoolLiteral True)"',
    'proof "SCBoolRefl (SCBoolLiteral False)"')
  assert.notEqual(tamperedBoolRefl,checkedTheory)
  assert.throws(()=>splitStrictProofTheory(tamperedBoolRefl),/does not match|differs|certificate/)
  const lowercaseBoolLiteral=checkedTheory.replaceAll('SCBoolLiteral True','SCBoolLiteral true')
  assert.notEqual(lowercaseBoolLiteral,checkedTheory)
  assert.throws(()=>splitStrictProofTheory(lowercaseBoolLiteral),/does not match|differs|certificate/)
})

test('split theories import one exact shared preamble and keep each checker with its source lemma',()=>{
  const plan=splitStrictProofTheory(theory)
  assert.deepEqual(plan.checkers,['l1'])
  assert.equal(plan.blocks.length,3)
  assert.doesNotMatch(plan.lemmaBlocks.get('l0'),/strict_cert_checked_l1/)
  assert.doesNotMatch(plan.lemmaBlocks.get('l1'),/lemma strict_cert_checked_l1:/)
  assert.equal(plan.blocks[1].startsWith('lemma strict_cert_checked_l1:'),true)
  const [regularBefore,certificate,regularAfter]=plan.blocks
  const part0=renderStrictProofPart({plan,theoryName:'Part0',blocks:[regularBefore]})
  const part1=renderStrictProofPart({plan,theoryName:'Part1',blocks:[certificate]})
  const part2=renderStrictProofPart({plan,theoryName:'Part2',blocks:[regularAfter]})
  const sharedTheory=renderStrictCertificateTheory(plan.certificatePreamble)
  const sharedPreamble=strictCertificatePreambleFromTheory(sharedTheory)
  assert.doesNotMatch(part0,/strict_cert_(?:formula|checked_l1)/)
  assert.match(part1,new RegExp(`^theory Part1 imports ${STRICT_CERTIFICATE_IMPORT.replaceAll('.','\\.')} begin$`,'m'))
  assert.doesNotMatch(part1,/datatype strict_cert_formula/)
  assert.equal(part1.split('lemma strict_cert_checked_l1:').length-1,1)
  assert.equal(part1.split('lemma l1:').length-1,1)
  assert.match(part1,/strict_cert_sound\[OF strict_cert_checked_l1\]/)
  assert.match(part1,/Thm_Deps\.all_oracles @\{thms l1 strict_cert_checked_l1\}/)
  const importedPlan=splitStrictProofTheory(part1,{sharedCertificatePreamble:sharedPreamble})
  assert.deepEqual(importedPlan.certificates,plan.certificates)
  assert.throws(()=>splitStrictProofTheory(part1),/missing its verified shared preamble/)
  assert.throws(()=>strictCertificatePreambleFromTheory(sharedTheory.replace('SCTrue','SCFalse')),
    /differs from the reviewed Isabelle checker definitions/)
  assert.throws(()=>splitStrictProofTheory(part1,{sharedCertificatePreamble:sharedPreamble.replace('SCTrue','SCFalse')}),
    /differs from the reviewed Isabelle checker definitions/)
  assert.throws(()=>splitStrictProofTheory(part1.replace(`imports ${STRICT_CERTIFICATE_IMPORT}`,'imports Main'),
    {sharedCertificatePreamble:sharedPreamble}),/does not import the verified preamble/)
  assert.doesNotMatch(part2,/strict_cert_(?:formula|checked_l1)/)
  assert.equal((part0+part1+part2).match(/^lemma l\d+:/gm)?.length,3)
})

test('rejection metadata following an accepted theorem is outside its proof block',()=>{
  const sourceType='(* SOURCE_DECL_TYPE "SurveyExample2" line 9 expr-schema strict-raw-expr-v1 declaration-type-raw-json "{\\"kind\\":\\"const\\",\\"name\\":\\"Nat\\",\\"levels\\":[]}" constant-name "Nat" constant-type-raw-json "{\\"kind\\":\\"sort\\",\\"level\\":{\\"kind\\":\\"succ\\",\\"of\\":{\\"kind\\":\\"zero\\"}}}" *)'
  const rejection='(* PROOF_TERM_REJECT "SurveyExample2" "unsupported-strict-goal-type" line 9 deps [] head "OfNat.ofNat" *)'
  const source=`theory Replay imports Main begin\nlemma l0: "True"\n  by (rule TrueI)\n${sourceType}\n${rejection}\nend\n`
  const plan=splitStrictProofTheory(source)
  assert.equal(plan.blocks.length,1)
  assert.equal(plan.lemmaBlocks.get('l0'),'lemma l0: "True"\n  by (rule TrueI)\n')
  assert.doesNotMatch(plan.lemmaBlocks.get('l0'),/SOURCE_DECL_TYPE|PROOF_TERM_REJECT/)
  const incomplete=`theory Replay imports Main begin\nlemma l0: "True"\n${sourceType}\n${rejection}\n  by (rule TrueI)\nend\n`
  assert.throws(()=>splitStrictProofTheory(incomplete),/preceding lemma is complete/)
  const hiddenCommand=source.replace(`${rejection}\nend`,`${rejection}\naxiomatization hidden :: bool\nend`)
  assert.throws(()=>splitStrictProofTheory(hiddenCommand),/non-marker content follows source rejection metadata/)
})

test('splitter rejects detached markers, altered checkers, and unrelated ML',()=>{
  assert.throws(()=>splitStrictProofTheory(theory.replace('checker strict_cert_checked_l1',
    'checker strict_cert_checked_l9')),/marker is detached/)
  assert.throws(()=>splitStrictProofTheory(theory.replace(
    'strict_cert_check [] (SCLam (SCHyp 0)) (SCImp (SCAtom 0) (SCAtom 0))', 'True')),
    /checker proposition differs/)
  assert.throws(()=>splitStrictProofTheory(theory.replace(
    'by (simp add: strict_cert_check.simps)', 'by simp')),/unsupported emitted proof form/)
  assert.throws(()=>splitStrictProofTheory(theory.replace(
    '\\<close>\nlemma l2:', '\\<close>\nML \\<open>skip_proof\\<close>\nlemma l2:')),
    /source certificate source theorem block differs/)
})

test('splitter rejects any change to the reviewed shared Isabelle checker preamble',()=>{
  assert.throws(()=>splitStrictProofTheory(theory.replace('nth G n = A','nth G n ≠ A')),
    /reviewed Isabelle checker definitions/)
})

test('source certificate cannot leave its checked fact unused or replace the translated goal',()=>{
  const unused=theory.replace('show "(x0 \\<longrightarrow> x0)" using strict_cert_valid_l1 .',
    'show "True" by (rule TrueI)')
  assert.notEqual(unused,theory)
  assert.throws(()=>splitStrictProofTheory(unused),/source theorem block differs/)
  const changedGoal=theory.replace('lemma l1: "(\\<forall>x0::bool. (x0 \\<longrightarrow> x0))"',
    'lemma l1: "True"')
  assert.notEqual(changedGoal,theory)
  assert.throws(()=>splitStrictProofTheory(changedGoal),/source theorem block differs/)
})

test('only canonical standalone rejection marker lines are stripped from certificate blocks',()=>{
  const marker='(* PROOF_TERM_REJECT "unused" "axiom" line 27 deps ["sorryAx"] head "sorryAx" *)'
  assert.deepEqual(parseStrictProofRejectLine(marker),{
    name:'unused',reason:'axiom',line:27,deps:['sorryAx'],head:'sorryAx'})
  for(const forged of [
    `${marker} ML \\<open>skip_proof\\<close>`,
    '(* PROOF_TERM_REJECT "unused" "axiom" line 27 *) (* trailing *)',
    '(* PROOF_TERM_REJECT "unused" "axiom" line 27 deps ["x"] head "y" *) (* nested *)',
    '(* PROOF_TERM_REJECT "unused" "axiom" line 27 deps ["x"], head "y" *)',
    '(* PROOF_TERM_REJECT "unused" "axiom" line 27 deps ["x"] head "y" *) extra',
    '(* PROOF_TERM_REJECT "bad (* nested *)" "axiom" line 27 *)',
  ]){
    assert.equal(parseStrictProofRejectLine(forged),null,forged)
    const modified=theory.replace('lemma l2: "True"',`${forged}\nlemma l2: "True"`)
    assert.throws(()=>splitStrictProofTheory(modified),/source certificate|strict proof-term marker/,forged)
  }
  const ordinary=theory.replace('lemma l2: "True"','(* ordinary trailing comment *)\nlemma l2: "True"')
  assert.throws(()=>splitStrictProofTheory(ordinary),/source certificate/)
})

test('multiple certificates stay paired with their lemmas while ordinary blocks remain isolated',()=>{
  const original=splitStrictProofTheory(theory)
  const second=original.blocks.find(block=>block.startsWith('lemma strict_cert_checked_l1:'))
    .replaceAll('strict_certificate','strict_certificate_second').replaceAll('line 2','line 4').replaceAll('l1','l3')
  const multiple=splitStrictProofTheory(theory.replace('lemma l2:',`${second}\nlemma l2:`))
  assert.deepEqual(multiple.checkers,['l1','l3'])
  assert.deepEqual(multiple.certificates.map(item=>item.lemma),['l1','l3'])
  assert.equal(multiple.blocks.length,4)
  const part=renderStrictProofPart({plan:multiple,theoryName:'Combined',blocks:[multiple.blocks[1],multiple.blocks[2]]})
  assert.match(part,/^theory Combined imports LeanCertSupport\.StrictProofCertificate begin$/m)
  assert.doesNotMatch(part,/^datatype strict_cert_formula/gm)
  assert.deepEqual(splitStrictProofTheory(part,{sharedCertificatePreamble:multiple.certificatePreamble}).certificates,
    multiple.certificates)
  assert.equal((part.match(/^lemma strict_cert_checked_l\d+:/gm)||[]).length,2)
  assert.equal((part.match(/^lemma l\d+:/gm)||[]).length,2)
  const plain=splitStrictProofTheory('theory Replay imports Main begin\nlemma l0: "True"\n  by simp\nend\n')
  assert.equal(plain.blocks.length,1)
  assert.equal(renderStrictProofPart({plan:plain,theoryName:'Plain',blocks:plain.blocks}),
    'theory Plain imports Main begin\nlemma l0: "True"\n  by simp\nend\n')
})
