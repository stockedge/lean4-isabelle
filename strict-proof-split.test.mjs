import test from 'node:test'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {renderStrictProofPart,splitStrictProofTheory} from './strict-proof-split.mjs'
import {parseStrictProofRejectLine} from './strict-proof-markers.mjs'
import {reconstructStrictSourceCertificate} from './strict-source-certificate.mjs'

const preamble=String.raw`datatype strict_cert_nat = SCNatVariable nat | SCNatZero | SCNatOfNat nat | SCNatLiteral nat | SCNatSuccessor strict_cert_nat
datatype strict_cert_formula = SCAtom nat | SCTrue | SCFalse | SCNatEq strict_cert_nat strict_cert_nat | SCPropEqTrue strict_cert_formula | SCImp strict_cert_formula strict_cert_formula | SCAnd strict_cert_formula strict_cert_formula
datatype strict_cert_proof = SCHyp nat | SCTrueIntro | SCFalseElim strict_cert_formula strict_cert_proof | SCId strict_cert_proof | SCNatRefl strict_cert_nat | SCNatSymm strict_cert_nat strict_cert_nat strict_cert_proof | SCNatTrans strict_cert_nat strict_cert_nat strict_cert_nat strict_cert_proof strict_cert_proof | SCEqSelf strict_cert_proof | SCOfEqTrue strict_cert_proof | SCLam strict_cert_proof | SCApp strict_cert_formula strict_cert_proof strict_cert_proof | SCAndIntro strict_cert_proof strict_cert_proof | SCAndLeft strict_cert_formula strict_cert_formula strict_cert_proof | SCAndRight strict_cert_formula strict_cert_formula strict_cert_proof
fun strict_cert_check :: "strict_cert_formula list \<Rightarrow> strict_cert_proof \<Rightarrow> strict_cert_formula \<Rightarrow> bool" where
  "strict_cert_check G (SCHyp n) A = (n < length G \<and> nth G n = A)"
| "strict_cert_check G SCTrueIntro A = (A = SCTrue)"
| "strict_cert_check G (SCFalseElim A p) B = (A = B \<and> strict_cert_check G p SCFalse)"
| "strict_cert_check G (SCId p) A = strict_cert_check G p A"
| "strict_cert_check G (SCNatRefl n) (SCNatEq left right) = (left = n \<and> right = n)"
| "strict_cert_check G (SCNatRefl n) A = False"
| "strict_cert_check G (SCNatSymm left right p) (SCNatEq outLeft outRight) = (outLeft = right \<and> outRight = left \<and> strict_cert_check G p (SCNatEq left right))"
| "strict_cert_check G (SCNatSymm left right p) A = False"
| "strict_cert_check G (SCNatTrans left middle right p q) (SCNatEq outLeft outRight) = (outLeft = left \<and> outRight = right \<and> strict_cert_check G p (SCNatEq left middle) \<and> strict_cert_check G q (SCNatEq middle right))"
| "strict_cert_check G (SCNatTrans left middle right p q) A = False"
| "strict_cert_check G (SCEqSelf p) (SCPropEqTrue A) = strict_cert_check G p A"
| "strict_cert_check G (SCEqSelf p) A = False"
| "strict_cert_check G (SCOfEqTrue p) A = strict_cert_check G p (SCPropEqTrue A)"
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
| strict_cert_nat_refl: "strict_cert_typing G (SCNatRefl n) (SCNatEq n n)"
| strict_cert_nat_symm: "strict_cert_typing G p (SCNatEq left right) \<Longrightarrow> strict_cert_typing G (SCNatSymm left right p) (SCNatEq right left)"
| strict_cert_nat_trans: "strict_cert_typing G p (SCNatEq left middle) \<Longrightarrow> strict_cert_typing G q (SCNatEq middle right) \<Longrightarrow> strict_cert_typing G (SCNatTrans left middle right p q) (SCNatEq left right)"
| strict_cert_eq_self: "strict_cert_typing G p A \<Longrightarrow> strict_cert_typing G (SCEqSelf p) (SCPropEqTrue A)"
| strict_cert_of_eq_true: "strict_cert_typing G p (SCPropEqTrue A) \<Longrightarrow> strict_cert_typing G (SCOfEqTrue p) A"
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
  case (SCNatRefl n)
  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_nat_refl)
next
  case (SCNatSymm left right p)
  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_nat_symm)
next
  case (SCNatTrans left middle right p q)
  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_nat_trans)
next
  case (SCEqSelf p)
  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_eq_self)
next
  case (SCOfEqTrue p)
  then show ?case by (auto intro: strict_cert_typing.strict_cert_of_eq_true)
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
    case (SCNatEq n m)
    then show ?thesis using SCLam.prems by simp
  next
    case (SCPropEqTrue B)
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
    case (SCNatEq n m)
    then show ?thesis using SCAndIntro.prems by simp
  next
    case (SCPropEqTrue B)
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
lemma strict_cert_bad_nat_refl_rejected: "\<not> strict_cert_check [] (SCNatRefl (SCNatLiteral 0)) (SCNatEq (SCNatLiteral 0) (SCNatLiteral 1))" by simp
lemma strict_cert_bad_nat_symm_rejected: "\<not> strict_cert_check [SCNatEq (SCNatLiteral 0) (SCNatLiteral 1)] (SCNatSymm (SCNatLiteral 0) (SCNatLiteral 1) (SCHyp 0)) (SCNatEq (SCNatLiteral 1) (SCNatLiteral 2))" by simp
lemma strict_cert_bad_nat_trans_middle_rejected: "\<not> strict_cert_check [SCNatEq (SCNatLiteral 0) (SCNatLiteral 1), SCNatEq (SCNatLiteral 2) (SCNatLiteral 3)] (SCNatTrans (SCNatLiteral 0) (SCNatLiteral 1) (SCNatLiteral 3) (SCHyp 0) (SCHyp 1)) (SCNatEq (SCNatLiteral 0) (SCNatLiteral 3))" by simp
fun strict_cert_nat_value :: "nat list \<Rightarrow> strict_cert_nat \<Rightarrow> nat" where
  "strict_cert_nat_value xs (SCNatVariable n) = nth xs n"
| "strict_cert_nat_value xs SCNatZero = 0"
| "strict_cert_nat_value xs (SCNatOfNat n) = n"
| "strict_cert_nat_value xs (SCNatLiteral n) = n"
| "strict_cert_nat_value xs (SCNatSuccessor n) = Suc (strict_cert_nat_value xs n)"
fun strict_cert_holds :: "(nat \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> strict_cert_formula \<Rightarrow> bool" where
  "strict_cert_holds r xs (SCAtom n) = r n"
| "strict_cert_holds r xs (SCNatEq a b) = (strict_cert_nat_value xs a = strict_cert_nat_value xs b)"
| "strict_cert_holds r xs (SCPropEqTrue A) = (strict_cert_holds r xs A = True)"
| "strict_cert_holds r xs (SCImp A B) = (strict_cert_holds r xs A \<longrightarrow> strict_cert_holds r xs B)"
| "strict_cert_holds r xs (SCAnd A B) = (strict_cert_holds r xs A \<and> strict_cert_holds r xs B)"
| "strict_cert_holds r xs SCTrue = True"
| "strict_cert_holds r xs SCFalse = False"
lemma strict_cert_nat_symm_holds: "strict_cert_holds r xs (SCNatEq left right) \<Longrightarrow> strict_cert_holds r xs (SCNatEq right left)"
  unfolding strict_cert_holds.simps by (rule HOL.sym)
lemma strict_cert_nat_trans_holds: "strict_cert_holds r xs (SCNatEq left middle) \<Longrightarrow> strict_cert_holds r xs (SCNatEq middle right) \<Longrightarrow> strict_cert_holds r xs (SCNatEq left right)"
  unfolding strict_cert_holds.simps by (rule HOL.trans)
lemma strict_cert_typing_sound: "strict_cert_typing G p A \<Longrightarrow> (\<forall>B \<in> set G. strict_cert_holds r xs B) \<Longrightarrow> strict_cert_holds r xs A"
  by (induction rule: strict_cert_typing.induct) (auto simp: nth_mem intro: strict_cert_nat_symm_holds strict_cert_nat_trans_holds)
lemma strict_cert_sound: "strict_cert_check [] p A \<Longrightarrow> strict_cert_holds r xs A"
  using strict_cert_typing_sound[OF strict_cert_check_sound] by simp
`
const bridgeSource=readFileSync(new URL('./Bridge.lean',import.meta.url),'utf8').replace(/\r\n/g,'\n')
assert.ok(bridgeSource.includes('\\\\<in> set G.'),
  'Bridge certificate preamble must retain the Isabelle set-membership symbol')
const bridgePreambleSource=bridgeSource.match(/private def strictCertIsabellePreamble : String :=([\s\S]*?)\n\nprivate def strictProofMutationCheck/u)?.[1]
assert.ok(bridgePreambleSource,'Bridge must contain the reviewed strict certificate preamble')
const decodedBridgePreamble=[...bridgePreambleSource.matchAll(/"((?:\\.|[^"\\])*)"/gu)]
  .map(([,literal])=>JSON.parse(`"${literal}"`)).join('')
assert.equal(decodedBridgePreamble,preamble,
  'the decoded Bridge preamble must exactly match the reviewed source certificate definitions')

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
  have strict_cert_valid_l1: "strict_cert_holds (\<lambda>i. nth [x0] i) [] (${formula})"
    by (rule strict_cert_sound[OF strict_cert_checked_l1])
  note strict_cert_valid_l1 = strict_cert_valid_l1[unfolded strict_cert_holds.simps strict_cert_nat_value.simps nth_Cons_Suc nth_Cons_0]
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
  const fixed=reconstructed.dataNames.map(value=>`  fix ${value} :: ${reconstructed.natNames.includes(value)?'nat':'bool'}`).join('\n')
  const proofStart=reconstructed.dataNames.length?'proof (rule allI)+\n':'proof -\n'
  const proofBody=proofStart+`${fixed}\n`+
    `  have strict_cert_valid_${id}: "strict_cert_holds (\\<lambda>i. nth [${reconstructed.propNames.join(', ')}] i) [${reconstructed.natNames.join(', ')}] (${reconstructed.formula})"\n`+
    `    by (rule strict_cert_sound[OF ${checker}])\n`+
    `  note strict_cert_valid_${id} = strict_cert_valid_${id}[unfolded strict_cert_holds.simps strict_cert_nat_value.simps nth_Cons_Suc nth_Cons_0]\n`+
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
    sourceCertificateBlock({id:'l2',name:'id_wrapper',line:3,typeRaw:identityType,valueRaw:identityValue})+
    sourceCertificateBlock({id:'l3',name:'trivial_wrapper',line:4,typeRaw:trivialType,valueRaw:trivialValue,
      dependencyEvidence:trivialEnvironment})+
    sourceCertificateBlock({id:'l4',name:'nested_trivial',line:5,typeRaw:nestedTrivialType,
      valueRaw:nestedTrivialValue,dependencyEvidence:trivialEnvironment})+
    sourceCertificateBlock({id:'l5',name:'nat_refl',line:6,typeRaw:natVariableType,valueRaw:natVariableValue})+
    sourceCertificateBlock({id:'l6',name:'rfl_literal',line:7,typeRaw:natLiteralType,valueRaw:natLiteralRfl,
      dependencyEvidence:[rflEnvironment[1]]})+'end\n'
  const plan=splitStrictProofTheory(checkedTheory)
  assert.deepEqual(plan.certificates.map(item=>item.name),
    ['truth','false_elim','id_wrapper','trivial_wrapper','nested_trivial','nat_refl','rfl_literal'])
  assert.deepEqual(plan.certificates.find(item=>item.name==='trivial_wrapper').dependencyEnvRawJson,
    trivialEnvironment,'split certificate retains its exact dependency evidence')
  assert.deepEqual(plan.certificates.find(item=>item.name==='rfl_literal').dependencyEnvRawJson,
    [rflEnvironment[1]],'split certificate retains its exact rfl declaration evidence')
  const nestedTrivialCertificate=plan.certificates.find(item=>item.name==='nested_trivial')
  assert.equal(nestedTrivialCertificate.formula,'SCAnd (SCTrue) (SCTrue)')
  assert.equal(nestedTrivialCertificate.proof,'SCAndIntro (SCTrueIntro) (SCTrueIntro)')
  assert.match(checkedTheory,/strict_cert_check \[\] \(SCNatRefl \(SCNatVariable \(0\)\)\) \(SCNatEq \(SCNatVariable \(0\)\) \(SCNatVariable \(0\)\)\)/)
  assert.match(checkedTheory,/fix x0 :: nat/)
  assert.ok(checkedTheory.includes('strict_cert_holds (\\<lambda>i. nth [] i) [x0]'),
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
