import test from 'node:test'
import assert from 'node:assert/strict'
import {renderStrictProofPart,splitStrictProofTheory} from './strict-proof-split.mjs'
import {parseStrictProofRejectLine} from './strict-proof-markers.mjs'
import {reconstructStrictSourceCertificate} from './strict-source-certificate.mjs'

const preamble=String.raw`datatype strict_cert_formula = SCAtom nat | SCTrue | SCFalse | SCImp strict_cert_formula strict_cert_formula | SCAnd strict_cert_formula strict_cert_formula
datatype strict_cert_proof = SCHyp nat | SCTrueIntro | SCFalseElim strict_cert_formula strict_cert_proof | SCId strict_cert_proof | SCLam strict_cert_proof | SCApp strict_cert_formula strict_cert_proof strict_cert_proof | SCAndIntro strict_cert_proof strict_cert_proof | SCAndLeft strict_cert_formula strict_cert_formula strict_cert_proof | SCAndRight strict_cert_formula strict_cert_formula strict_cert_proof
fun strict_cert_check :: "strict_cert_formula list \<Rightarrow> strict_cert_proof \<Rightarrow> strict_cert_formula \<Rightarrow> bool" where
  "strict_cert_check G (SCHyp n) A = (n < length G \<and> nth G n = A)"
| "strict_cert_check G SCTrueIntro A = (A = SCTrue)"
| "strict_cert_check G (SCFalseElim A p) B = (A = B \<and> strict_cert_check G p SCFalse)"
| "strict_cert_check G (SCId p) A = strict_cert_check G p A"
| "strict_cert_check G (SCLam p) (SCImp A B) = strict_cert_check (A # G) p B"
| "strict_cert_check G (SCLam p) (SCAnd A B) = False"
| "strict_cert_check G (SCApp A f x) B = (strict_cert_check G f (SCImp A B) \<and> strict_cert_check G x A)"
| "strict_cert_check G (SCAndIntro p q) (SCAnd A B) = (strict_cert_check G p A \<and> strict_cert_check G q B)"
| "strict_cert_check G (SCAndIntro p q) A = False"
| "strict_cert_check G (SCAndLeft A B p) C = (C = A \<and> strict_cert_check G p (SCAnd A B))"
| "strict_cert_check G (SCAndRight A B p) C = (C = B \<and> strict_cert_check G p (SCAnd A B))"
| "strict_cert_check G (SCLam p) A = False"
inductive strict_cert_typing :: "strict_cert_formula list \<Rightarrow> strict_cert_proof \<Rightarrow> strict_cert_formula \<Rightarrow> bool" where
  strict_cert_hyp: "n < length G \<Longrightarrow> nth G n = A \<Longrightarrow> strict_cert_typing G (SCHyp n) A"
| strict_cert_true: "strict_cert_typing G SCTrueIntro SCTrue"
| strict_cert_false_elim: "strict_cert_typing G p SCFalse \<Longrightarrow> strict_cert_typing G (SCFalseElim A p) A"
| strict_cert_id: "strict_cert_typing G p A \<Longrightarrow> strict_cert_typing G (SCId p) A"
| strict_cert_lam: "strict_cert_typing (A # G) p B \<Longrightarrow> strict_cert_typing G (SCLam p) (SCImp A B)"
| strict_cert_app: "strict_cert_typing G f (SCImp A B) \<Longrightarrow> strict_cert_typing G x A \<Longrightarrow> strict_cert_typing G (SCApp A f x) B"
| strict_cert_and: "strict_cert_typing G p A \<Longrightarrow> strict_cert_typing G q B \<Longrightarrow> strict_cert_typing G (SCAndIntro p q) (SCAnd A B)"
| strict_cert_and_left: "strict_cert_typing G p (SCAnd A B) \<Longrightarrow> strict_cert_typing G (SCAndLeft A B p) A"
| strict_cert_and_right: "strict_cert_typing G p (SCAnd A B) \<Longrightarrow> strict_cert_typing G (SCAndRight A B p) B"
lemma strict_cert_check_sound: "strict_cert_check G p A \<Longrightarrow> strict_cert_typing G p A"
proof (induction p arbitrary: G A)
  case (SCHyp n)
  then show ?case by (auto intro: strict_cert_typing.strict_cert_hyp)
next
  case SCTrueIntro
  then show ?case by (auto intro: strict_cert_typing.strict_cert_true)
next
  case (SCFalseElim A p)
  then show ?case by (auto intro: strict_cert_typing.strict_cert_false_elim)
next
  case (SCId p)
  then show ?case by (auto intro: strict_cert_typing.strict_cert_id)
next
  case (SCLam p)
  then show ?case
  proof (cases A)
    case (SCAtom n)
    then show ?thesis using SCLam.prems by simp
  next
    case SCTrue
    then show ?thesis using SCLam.prems by simp
  next
    case SCFalse
    then show ?thesis using SCLam.prems by simp
  next
    case (SCAnd B C)
    then show ?thesis using SCLam.prems by simp
  next
    case (SCImp B C)
    have body: "strict_cert_typing (B # G) p C"
      using SCLam.IH[of "B # G" C] SCLam.prems SCImp by simp
    show ?thesis using strict_cert_typing.strict_cert_lam[OF body] SCImp by simp
  qed
next
  case (SCApp A f x)
  then show ?case by (auto intro: strict_cert_typing.strict_cert_app)
next
  case (SCAndIntro p q)
  show ?case
  proof (cases A)
    case (SCAtom n)
    then show ?thesis using SCAndIntro.prems by simp
  next
    case SCTrue
    then show ?thesis using SCAndIntro.prems by simp
  next
    case SCFalse
    then show ?thesis using SCAndIntro.prems by simp
  next
    case (SCImp B C)
    then show ?thesis using SCAndIntro.prems by simp
  next
    case (SCAnd B C)
    have left: "strict_cert_typing G p B"
      using SCAndIntro.IH(1)[of G B] SCAndIntro.prems SCAnd by simp
    have right: "strict_cert_typing G q C"
      using SCAndIntro.IH(2)[of G C] SCAndIntro.prems SCAnd by simp
    show ?thesis using strict_cert_typing.strict_cert_and[OF left right] SCAnd by simp
  qed
next
  case (SCAndLeft A B p)
  then show ?case by (auto intro: strict_cert_typing.strict_cert_and_left)
next
  case (SCAndRight A B p)
  then show ?case by (auto intro: strict_cert_typing.strict_cert_and_right)
qed
lemma strict_cert_bad_slot_rejected: "\<not> strict_cert_check [] (SCHyp 2) (SCAtom 0)" by simp
lemma strict_cert_bad_app_argument_rejected: "\<not> strict_cert_check [SCAtom 0, SCImp (SCAtom 1) (SCAtom 0)] (SCApp (SCAtom 1) (SCHyp 1) (SCHyp 0)) (SCAtom 0)" by simp
lemma strict_cert_bad_false_elim_rejected: "\<not> strict_cert_check [SCFalse] (SCFalseElim (SCAtom 0) (SCHyp 0)) (SCAtom 1)" by simp
lemma strict_cert_bad_id_rejected: "\<not> strict_cert_check [] (SCId (SCHyp 0)) (SCAtom 0)" by simp
fun strict_cert_holds :: "(nat \<Rightarrow> bool) \<Rightarrow> strict_cert_formula \<Rightarrow> bool" where
  "strict_cert_holds r (SCAtom n) = r n"
| "strict_cert_holds r (SCImp A B) = (strict_cert_holds r A \<longrightarrow> strict_cert_holds r B)"
| "strict_cert_holds r (SCAnd A B) = (strict_cert_holds r A \<and> strict_cert_holds r B)"
| "strict_cert_holds r SCTrue = True"
| "strict_cert_holds r SCFalse = False"
lemma strict_cert_typing_sound: "strict_cert_typing G p A \<Longrightarrow> (\<forall>B \<in> set G. strict_cert_holds r B) \<Longrightarrow> strict_cert_holds r A"
  by (induction rule: strict_cert_typing.induct) (auto simp: nth_mem)
lemma strict_cert_sound: "strict_cert_check [] p A \<Longrightarrow> strict_cert_holds r A"
  using strict_cert_typing_sound[OF strict_cert_check_sound] by simp
`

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
(* SOURCE_TERM_CERTIFICATE_ACCEPT "strict_certificate" line 2 lemma l1 checker strict_cert_checked_l1 expr-schema strict-raw-expr-v1 type-raw-json ${JSON.stringify(typeRawJson)} value-raw-json ${JSON.stringify(valueRawJson)} trivial-env-raw-json ${JSON.stringify('null')} formula ${JSON.stringify(formula)} proof ${JSON.stringify(proof)} *)
proof (rule allI)+
  fix x0 :: bool
  have strict_cert_valid_l1: "strict_cert_holds (\<lambda>i. nth [x0] i) (${formula})"
    by (rule strict_cert_sound[OF strict_cert_checked_l1])
  note strict_cert_valid_l1 = strict_cert_valid_l1[unfolded strict_cert_holds.simps One_nat_def nth_Cons_Suc nth_Cons_0]
  show "(x0 \<longrightarrow> x0)" using strict_cert_valid_l1 .
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l1 strict_cert_checked_l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "True"
  by simp
end
`

function sourceCertificateBlock({id,name,line,typeRaw,valueRaw,trivialEnvironment=null}){
  const typeRawJson=JSON.stringify(typeRaw),valueRawJson=JSON.stringify(valueRaw)
  const trivialEnvJson=JSON.stringify(trivialEnvironment)
  const reconstructed=reconstructStrictSourceCertificate({typeRaw,valueRaw,trivialEnvironment})
  const checker=`strict_cert_checked_${id}`
  const proofTermMarker=`(* PROOF_TERM_ACCEPT "${name}" ${id} line ${line} *)`
  const marker=`(* SOURCE_TERM_CERTIFICATE_ACCEPT "${name}" line ${line} lemma ${id} checker ${checker} expr-schema strict-raw-expr-v1 type-raw-json ${JSON.stringify(typeRawJson)} value-raw-json ${JSON.stringify(valueRawJson)} trivial-env-raw-json ${JSON.stringify(trivialEnvJson)} formula ${JSON.stringify(reconstructed.formula)} proof ${JSON.stringify(reconstructed.proof)} *)`
  const fixed=reconstructed.dataNames.map(value=>`  fix ${value} :: bool`).join('\n')
  const proofStart=reconstructed.dataNames.length?'proof (rule allI)+\n':'proof -\n'
  const proofBody=proofStart+`${fixed}\n`+
    `  have strict_cert_valid_${id}: "strict_cert_holds (\\<lambda>i. nth [${reconstructed.dataNames.join(', ')}] i) (${reconstructed.formula})"\n`+
    `    by (rule strict_cert_sound[OF ${checker}])\n`+
    `  note strict_cert_valid_${id} = strict_cert_valid_${id}[unfolded strict_cert_holds.simps One_nat_def nth_Cons_Suc nth_Cons_0]\n`+
    `  show "${reconstructed.bodyGoalText}" using strict_cert_valid_${id} .\nqed`
  const checkerLemma=`lemma ${checker}: "strict_cert_check [] (${reconstructed.proof}) (${reconstructed.formula})"\n  by (simp add: strict_cert_check.simps)\n`
  const lemma=`lemma ${id}: "${reconstructed.goalText}"\n${proofTermMarker}\n${marker}\n${proofBody}\n`+
    `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${id} ${checker}}) then () else error "oracle dependency: ${id}"\\<close>\n`
  return checkerLemma+lemma
}

test('splitter independently binds True, False, and direct id source certificates',()=>{
  const trueType=rawConst('True'),trueValue=rawConst('True.intro')
  const falseType=rawForall('P',rawSort,rawForall('h',rawConst('False'),rawBvar(1)))
  const falseValue=rawLam('P',rawSort,rawLam('h',rawConst('False'),
    rawApps({kind:'const',name:'False.elim',levels:[{kind:'zero'}]},rawBvar(1),rawBvar(0))))
  const identityType=rawForall('P',rawSort,rawForall('h',rawBvar(0),rawBvar(1)))
  const identityValue=rawLam('P',rawSort,rawLam('h',rawBvar(0),
    rawApps({kind:'const',name:'id',levels:[{kind:'zero'}]},rawBvar(1),rawBvar(0))))
  const trivialType=rawConst('True'),trivialValue=rawConst('trivial')
  const trivialEnvironment={name:'trivial',levelParams:[],type:rawConst('True'),value:rawConst('True.intro')}
  const nestedTrivialType=rawForall('P',rawSort,rawApps(rawConst('And'),rawConst('True'),rawConst('True')))
  const nestedTrivialValue=rawLam('P',rawSort,rawApps({kind:'const',name:'And.intro',levels:[]},
    rawConst('True'),rawConst('True'),rawConst('trivial'),rawConst('True.intro')))
  const checkedTheory=`theory TruthCertificate imports Main begin\n${preamble}`+
    sourceCertificateBlock({id:'l0',name:'truth',line:1,typeRaw:trueType,valueRaw:trueValue})+
    sourceCertificateBlock({id:'l1',name:'false_elim',line:2,typeRaw:falseType,valueRaw:falseValue})+
    sourceCertificateBlock({id:'l2',name:'id_wrapper',line:3,typeRaw:identityType,valueRaw:identityValue})+
    sourceCertificateBlock({id:'l3',name:'trivial_wrapper',line:4,typeRaw:trivialType,valueRaw:trivialValue,
      trivialEnvironment})+
    sourceCertificateBlock({id:'l4',name:'nested_trivial',line:5,typeRaw:nestedTrivialType,
      valueRaw:nestedTrivialValue,trivialEnvironment})+'end\n'
  const plan=splitStrictProofTheory(checkedTheory)
  assert.deepEqual(plan.certificates.map(item=>item.name),
    ['truth','false_elim','id_wrapper','trivial_wrapper','nested_trivial'])
  const nestedTrivialCertificate=plan.certificates.find(item=>item.name==='nested_trivial')
  assert.equal(nestedTrivialCertificate.formula,'SCAnd (SCTrue) (SCTrue)')
  assert.equal(nestedTrivialCertificate.proof,'SCAndIntro (SCTrueIntro) (SCTrueIntro)')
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
  const forgedTrivial=checkedTheory.replace(JSON.stringify(JSON.stringify(trivialEnvironment)),
    JSON.stringify(JSON.stringify({...trivialEnvironment,value:rawConst('False')})))
  assert.throws(()=>splitStrictProofTheory(forgedTrivial),/exact exported declaration type\/body evidence/)
})

test('split theories keep each certificate checker and shared preamble with its source lemma',()=>{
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
  assert.doesNotMatch(part0,/strict_cert_(?:formula|checked_l1)/)
  assert.match(part1,/datatype strict_cert_formula/)
  assert.equal(part1.split('lemma strict_cert_checked_l1:').length-1,1)
  assert.equal(part1.split('lemma l1:').length-1,1)
  assert.match(part1,/strict_cert_sound\[OF strict_cert_checked_l1\]/)
  assert.match(part1,/Thm_Deps\.all_oracles @\{thms l1 strict_cert_checked_l1\}/)
  assert.doesNotMatch(part2,/strict_cert_(?:formula|checked_l1)/)
  assert.equal((part0+part1+part2).match(/^lemma l\d+:/gm)?.length,3)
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
  assert.equal((part.match(/^datatype strict_cert_formula/gm)||[]).length,1)
  assert.equal((part.match(/^lemma strict_cert_checked_l\d+:/gm)||[]).length,2)
  assert.equal((part.match(/^lemma l\d+:/gm)||[]).length,2)
  const plain=splitStrictProofTheory('theory Replay imports Main begin\nlemma l0: "True"\n  by simp\nend\n')
  assert.equal(plain.blocks.length,1)
  assert.equal(renderStrictProofPart({plan:plain,theoryName:'Plain',blocks:plain.blocks}),
    'theory Plain imports Main begin\nlemma l0: "True"\n  by simp\nend\n')
})
