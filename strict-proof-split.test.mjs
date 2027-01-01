import test from 'node:test'
import assert from 'node:assert/strict'
import {renderStrictProofPart,splitStrictProofTheory} from './strict-proof-split.mjs'
import {parseStrictProofRejectLine} from './strict-proof-markers.mjs'

const preamble="datatype strict_cert_formula = SCAtom nat | SCImp strict_cert_formula strict_cert_formula | SCAnd strict_cert_formula strict_cert_formula\ndatatype strict_cert_proof = SCHyp nat | SCLam strict_cert_proof | SCApp strict_cert_formula strict_cert_proof strict_cert_proof | SCAndIntro strict_cert_proof strict_cert_proof | SCAndLeft strict_cert_formula strict_cert_formula strict_cert_proof | SCAndRight strict_cert_formula strict_cert_formula strict_cert_proof\nfun strict_cert_check :: \"strict_cert_formula list \\<Rightarrow> strict_cert_proof \\<Rightarrow> strict_cert_formula \\<Rightarrow> bool\" where\n  \"strict_cert_check G (SCHyp n) A = (n < length G \\<and> nth G n = A)\"\n| \"strict_cert_check G (SCLam p) (SCImp A B) = strict_cert_check (A # G) p B\"\n| \"strict_cert_check G (SCLam p) (SCAnd A B) = False\"\n| \"strict_cert_check G (SCApp A f x) B = (strict_cert_check G f (SCImp A B) \\<and> strict_cert_check G x A)\"\n| \"strict_cert_check G (SCAndIntro p q) (SCAnd A B) = (strict_cert_check G p A \\<and> strict_cert_check G q B)\"\n| \"strict_cert_check G (SCAndIntro p q) A = False\"\n| \"strict_cert_check G (SCAndLeft A B p) C = (C = A \\<and> strict_cert_check G p (SCAnd A B))\"\n| \"strict_cert_check G (SCAndRight A B p) C = (C = B \\<and> strict_cert_check G p (SCAnd A B))\"\n| \"strict_cert_check G (SCLam p) A = False\"\ninductive strict_cert_typing :: \"strict_cert_formula list \\<Rightarrow> strict_cert_proof \\<Rightarrow> strict_cert_formula \\<Rightarrow> bool\" where\n  strict_cert_hyp: \"n < length G \\<Longrightarrow> nth G n = A \\<Longrightarrow> strict_cert_typing G (SCHyp n) A\"\n| strict_cert_lam: \"strict_cert_typing (A # G) p B \\<Longrightarrow> strict_cert_typing G (SCLam p) (SCImp A B)\"\n| strict_cert_app: \"strict_cert_typing G f (SCImp A B) \\<Longrightarrow> strict_cert_typing G x A \\<Longrightarrow> strict_cert_typing G (SCApp A f x) B\"\n| strict_cert_and: \"strict_cert_typing G p A \\<Longrightarrow> strict_cert_typing G q B \\<Longrightarrow> strict_cert_typing G (SCAndIntro p q) (SCAnd A B)\"\n| strict_cert_and_left: \"strict_cert_typing G p (SCAnd A B) \\<Longrightarrow> strict_cert_typing G (SCAndLeft A B p) A\"\n| strict_cert_and_right: \"strict_cert_typing G p (SCAnd A B) \\<Longrightarrow> strict_cert_typing G (SCAndRight A B p) B\"\nlemma strict_cert_check_sound: \"strict_cert_check G p A \\<Longrightarrow> strict_cert_typing G p A\"\nproof (induction p arbitrary: G A)\n  case (SCHyp n)\n  then show ?case by (auto intro: strict_cert_typing.strict_cert_hyp)\nnext\n  case (SCLam p)\n  then show ?case\n  proof (cases A)\n    case (SCAtom n)\n    then show ?thesis using SCLam.prems by simp\n  next\n    case (SCAnd B C)\n    then show ?thesis using SCLam.prems by simp\n  next\n    case (SCImp B C)\n    have body: \"strict_cert_typing (B # G) p C\"\n      using SCLam.IH[of \"B # G\" C] SCLam.prems SCImp by simp\n    show ?thesis using strict_cert_typing.strict_cert_lam[OF body] SCImp by simp\n  qed\nnext\n  case (SCApp A f x)\n  then show ?case by (auto intro: strict_cert_typing.strict_cert_app)\nnext\n  case (SCAndIntro p q)\n  show ?case\n  proof (cases A)\n    case (SCAtom n)\n    then show ?thesis using SCAndIntro.prems by simp\n  next\n    case (SCImp B C)\n    then show ?thesis using SCAndIntro.prems by simp\n  next\n    case (SCAnd B C)\n    have left: \"strict_cert_typing G p B\"\n      using SCAndIntro.IH(1)[of G B] SCAndIntro.prems SCAnd by simp\n    have right: \"strict_cert_typing G q C\"\n      using SCAndIntro.IH(2)[of G C] SCAndIntro.prems SCAnd by simp\n    show ?thesis using strict_cert_typing.strict_cert_and[OF left right] SCAnd by simp\n  qed\nnext\n  case (SCAndLeft A B p)\n  then show ?case by (auto intro: strict_cert_typing.strict_cert_and_left)\nnext\n  case (SCAndRight A B p)\n  then show ?case by (auto intro: strict_cert_typing.strict_cert_and_right)\nqed\nlemma strict_cert_bad_slot_rejected: \"\\<not> strict_cert_check [] (SCHyp 2) (SCAtom 0)\" by simp\nlemma strict_cert_bad_app_argument_rejected: \"\\<not> strict_cert_check [SCAtom 0, SCImp (SCAtom 1) (SCAtom 0)] (SCApp (SCAtom 1) (SCHyp 1) (SCHyp 0)) (SCAtom 0)\" by simp\nfun strict_cert_holds :: \"(nat \\<Rightarrow> bool) \\<Rightarrow> strict_cert_formula \\<Rightarrow> bool\" where\n  \"strict_cert_holds r (SCAtom n) = r n\"\n| \"strict_cert_holds r (SCImp A B) = (strict_cert_holds r A \\<longrightarrow> strict_cert_holds r B)\"\n| \"strict_cert_holds r (SCAnd A B) = (strict_cert_holds r A \\<and> strict_cert_holds r B)\"\nlemma strict_cert_typing_sound: \"strict_cert_typing G p A \\<Longrightarrow> (\\<forall>B \\<in> set G. strict_cert_holds r B) \\<Longrightarrow> strict_cert_holds r A\"\n  by (induction rule: strict_cert_typing.induct) (auto simp: nth_mem)\nlemma strict_cert_sound: \"strict_cert_check [] p A \\<Longrightarrow> strict_cert_holds r A\"\n  using strict_cert_typing_sound[OF strict_cert_check_sound] by simp\n"

const rawSort={kind:'sort',level:{kind:'zero'}}
const rawBvar=index=>({kind:'bvar',index:String(index)})
const rawForall=(name,domain,body)=>({kind:'forallE',name,binderInfo:'default',domain,body})
const rawLam=(name,domain,body)=>({kind:'lam',name,binderInfo:'default',domain,body})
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
(* SOURCE_TERM_CERTIFICATE_ACCEPT "strict_certificate" line 2 lemma l1 checker strict_cert_checked_l1 expr-schema strict-raw-expr-v1 type-raw-json ${JSON.stringify(typeRawJson)} value-raw-json ${JSON.stringify(valueRawJson)} formula ${JSON.stringify(formula)} proof ${JSON.stringify(proof)} *)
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
