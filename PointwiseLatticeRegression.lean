import Bridge
import Std.WP
import Lean.Meta.Sym.Arith.Poly

open Lean.Order Std.Internal.Order

noncomputable def regressionMeet (P Q : Nat → Prop) (s : Nat) : Prop := (P ⊓ Q) s

noncomputable def regressionJoin (P Q : Nat → Nat → Prop) (s t : Nat) : Prop := (P ⊔ Q) s t

noncomputable def regressionISup (P : Nat → Nat → Nat → Prop) (s t : Nat) : Prop :=
  (⨆ i, P i) s t

noncomputable def regressionBot (s t : Nat) : Prop := (⊥ : Nat → Nat → Prop) s t

def expectedMeet (P Q : Nat → Prop) (s : Nat) : Prop := P s ∧ Q s

def expectedJoin (P Q : Nat → Nat → Prop) (s t : Nat) : Prop := P s t ∨ Q s t

def expectedISup (P : Nat → Nat → Nat → Prop) (s t : Nat) : Prop := ∃ i, P i s t

def expectedBot (_s _t : Nat) : Prop := False

theorem regressionMeet_correct : regressionMeet = expectedMeet := by
  funext P Q s
  apply propext
  constructor
  · intro h
    simpa [regressionMeet, expectedMeet] using h
  · intro h
    simpa [regressionMeet, expectedMeet] using h

theorem regressionJoin_correct : regressionJoin = expectedJoin := by
  funext P Q s t
  apply propext
  constructor
  · intro h
    simpa [regressionJoin, expectedJoin] using h
  · intro h
    simpa [regressionJoin, expectedJoin] using h

theorem regressionISup_correct : regressionISup = expectedISup := by
  funext P s t
  apply propext
  constructor
  · intro h
    simpa [regressionISup, expectedISup] using h
  · intro h
    simpa [regressionISup, expectedISup] using h

theorem regressionBot_correct : regressionBot = expectedBot := by
  funext s t
  apply propext
  constructor
  · intro h
    simpa [regressionBot, expectedBot] using h
  · intro h
    simpa [regressionBot, expectedBot] using h

open Lean Elab Command Meta in
elab "#assert_lattice_rewrite " target:ident expected:ident op:ident arity:num : command => do
  let constant ← getConstInfo target.getId
  let value ← match constant with
    | .defnInfo info => pure info.value
    | _ => throwError "expected a definition"
  let expectedConstant ← getConstInfo expected.getId
  let expectedValue ← match expectedConstant with
    | .defnInfo info => pure info.value
    | _ => throwError "expected a definition"
  let some application := value.find? fun expression =>
      expression.isApp && expression.getAppFn.isConstOf op.getId && expression.getAppNumArgs == arity.getNat
    | throwError "expected an overapplied `{op.getId}` with {arity.getNat} arguments"
  let some _ := Bridge.PointwiseLattice.lower? application
    | throwError "lattice helper did not lower the overapplied operator"
  let rewritten := value.replace fun expression => Bridge.PointwiseLattice.lower? expression
  if rewritten == value then throwError "lattice helper did not rewrite `{target.getId}`"
  let (preservesType, matchesExpected, rewrittenType) ← liftTermElabM do
    let originalType ← inferType value
    let rewrittenType ← inferType rewritten
    let expectedType ← inferType expectedValue
    let preservesType ← isDefEq originalType rewrittenType
    let expectedHasType ← isDefEq rewrittenType expectedType
    let matchesExpected ← isDefEq rewritten expectedValue
    pure (preservesType && expectedHasType, matchesExpected, rewrittenType)
  unless preservesType do throwError "rewritten definition changed type"
  unless matchesExpected do throwError "lowered definition does not match the expected pointwise meaning"
  logInfo m!"rewrote `{target.getId}` with type {rewrittenType}"

#assert_lattice_rewrite regressionMeet expectedMeet Lean.Order.meet 5
#assert_lattice_rewrite regressionJoin expectedJoin Lean.Order.join 6
#assert_lattice_rewrite regressionISup expectedISup Lean.Order.iSup 6
#assert_lattice_rewrite regressionBot expectedBot Lean.Order.bot 4

section AbstractCompleteLattice

theorem propositionIndexedISupRegression (P : Prop) (f : P → Prop) (h : P) (hf : f h) :
    (⨆ h : P, f h) := le_iSup f h hf

theorem propositionEmptyFunctionRegression (P : Prop) (f g : P → Prop) (hn : ¬ P) : f = g := by
  funext h
  exact False.elim (hn h)

variable {l : Type} [CompleteLattice l]

theorem abstractCompleteLatticeRegression (x y : l) (Φ Ψ : Nat → l)
    (h : x ⊔ (⨆ i, Φ i) ⊑ y ⊓ (⨅ j, Ψ j)) : Φ 3 ⊑ Ψ 5 ∧ x ⊑ y := by
  grind

theorem abstractPiOrderRegression (f g : Nat → l) (h : f ⊑ g) : f 0 ⊑ g 0 := by
  exact h 0

theorem abstractPiMeetRegression (P Q : Nat → l) :
    (P ⊓ Q) = (fun i => P i ⊓ Q i) := by
  funext i
  exact meet_apply P Q i

theorem abstractPiJoinRegression (P Q : Nat → l) :
    (P ⊔ Q) = (fun i => P i ⊔ Q i) := by
  funext i
  exact join_apply P Q i

theorem abstractPiOfPropRegression (p : Prop) :
    (⌜p⌝ : Nat → l) = (fun _ => (⌜p⌝ : l)) := by
  funext i
  exact CompleteLattice.ofProp_apply p i

theorem abstractPredicateSupRegression (c : l → Prop) :
    Lean.Order.CompleteLattice.sup c = Lean.Order.CompleteLattice.sup c := rfl

theorem abstractPredicateInfRegression (c : l → Prop) :
    Lean.Order.inf c = Lean.Order.inf c := rfl

theorem abstractOfPropRegression (p q : Prop) (r : Nat → Prop) (x y : l) :
    (⌜True⌝ ⊓ x ⊔ (⨆ _ : Nat, ⊥) ⊔ ⌜False⌝ ⊓ y : l) = x ⊓ (⨅ _ : Nat, ⊤) ∧
      (⌜p⌝ ⊓ ⌜q⌝ ⊔ ⨆ i, ⌜r i⌝ : l) = ⌜(p ∧ q) ∨ ∃ i, r i⌝ := by
  grind

theorem abstractHeytingRegression [Heyting l] (p q r : Prop) (x y z : l)
    (h₁ : ⌜p⌝ ⊓ x ⊑ y ⊓ ⌜q⌝) (h₂ : (⊤ : l) ⊑ ⌜p⌝ ⇨ ⌜r⌝)
    (h₃ : ⊤ ⊑ y ⇨ z ⊔ ⊥) (hp : p) :
    x ⊑ y ∧ y ⊑ z ∧ ⊥ ⊑ z ∧ z ⊑ ⊤ ∧ (r ∨ (⊤ : l) ⊑ ⊥) := by
  grind

theorem singletonCompleteLatticeRegression (p : Prop) : (⌜p⌝ : Unit) = () := by
  simp [Lean.Order.CompleteLattice.ofProp]

theorem singletonCompleteLatticeOrderRegression (x y : Unit) : x ⊑ y := by
  trivial

theorem singletonCompleteLatticeOpsRegression (x y : Unit) : x ⊓ y = (⊤ : Unit) := by
  simp

theorem propositionHeytingImplicationRegression (P Q : Prop) (h : P → Q) : Lean.Order.himp P Q := by
  rw [Lean.Order.himp_prop_eq_imp]
  exact h

noncomputable def singletonPartialJoin : Unit → Unit → Unit :=
  @Lean.Order.join Unit Lean.Order.instCompleteLatticeUnit

end AbstractCompleteLattice

open Lean Elab Command in
elab "#assert_abstract_lattice_emits " target:ident expected:str : command => do
  let constant ← getConstInfo target.getId
  let emitted ← match Bridge.emit constant.type with
    | .ok text => pure text
    | .error reason => throwError "abstract lattice emission failed: {reason}"
  logInfo m!"abstract lattice emission {target.getId}: {emitted}"
  unless emitted.contains expected.getString do
    throwError "abstract lattice emission did not contain `{expected.getString}`; emitted: {emitted}"

#assert_abstract_lattice_emits abstractCompleteLatticeRegression "complete_lattice"
#assert_abstract_lattice_emits abstractCompleteLatticeRegression "Sup"
#assert_abstract_lattice_emits abstractCompleteLatticeRegression "Inf"
#assert_abstract_lattice_emits propositionIndexedISupRegression "(x0 \\<and> (x1 ()))"
#assert_abstract_lattice_emits propositionIndexedISupRegression "()"
#assert_abstract_lattice_emits propositionEmptyFunctionRegression "if x0 then UNIV else {}"
#assert_abstract_lattice_emits abstractPiOrderRegression "\\<le>"
#assert_abstract_lattice_emits abstractPiMeetRegression "inf"
#assert_abstract_lattice_emits abstractPiJoinRegression "sup"
#assert_abstract_lattice_emits abstractPiOfPropRegression "if"
#assert_abstract_lattice_emits abstractPredicateSupRegression "Sup {"
#assert_abstract_lattice_emits abstractPredicateInfRegression "Inf {"
#assert_abstract_lattice_emits abstractOfPropRegression "if"
#assert_abstract_lattice_emits abstractOfPropRegression "top::'a0::complete_lattice"
#assert_abstract_lattice_emits abstractOfPropRegression "bot::'a0::complete_lattice"
#assert_abstract_lattice_emits propositionHeytingImplicationRegression "x0 \\<longrightarrow> x1"
#assert_abstract_lattice_emits abstractHeytingRegression "image (inf a) S"
#assert_abstract_lattice_emits singletonCompleteLatticeRegression "()"
#assert_abstract_lattice_emits singletonCompleteLatticeOrderRegression "True"
#assert_abstract_lattice_emits singletonCompleteLatticeOpsRegression "()"

open Lean Elab Command in
elab "#assert_lattice_not_lowered " target:ident : command => do
  let constant ← getConstInfo target.getId
  let value ← match constant with
    | .defnInfo info => pure info.value
    | _ => throwError "expected a definition"
  if (Bridge.PointwiseLattice.lower? value).isSome then
    throwError "lattice helper lowered a partially applied operator"

#assert_lattice_not_lowered singletonPartialJoin

open Lean Elab Command in
elab "#assert_noncanonical_complete_sup_rejected" : command => do
  let fakeDictionary := mkFVar ⟨`fakeCompleteLattice⟩
  let predicate := mkLambda `x .default (mkConst ``Nat) (mkConst ``True)
  let application := mkAppN (mkConst ``Lean.Order.CompleteLattice.sup [Level.zero])
    #[mkConst ``Nat, fakeDictionary, predicate]
  match Bridge.emit application with
  | .error _ => pure ()
  | .ok output => throwError "accepted a noncanonical complete-lattice dictionary: {output}"

#assert_noncanonical_complete_sup_rejected

@[simp] theorem sourceSimpTrap (p : Prop) : (p ∨ True) = True := by
  simp

open Lean Elab Command Meta in
elab "#assert_predtrans_ignores_source_simp" : command => do
  let unchanged ← liftTermElabM do
    withLocalDeclD `p (mkSort .zero) fun p => do
      let expression := mkApp2 (mkConst ``Or) p (mkConst ``True)
      unless (← isDefEq (← inferType expression) (mkSort .zero)) do
        throwError "source-simp regression expression is not a proposition"
      let reduced ← Bridge.reducePredTrans expression
      pure (reduced == expression)
  unless unchanged do
    throwError "predicate-transformer reduction applied a source simp theorem"

#assert_predtrans_ignores_source_simp

theorem idTripleIffRegression (x : Id Nat) (post : Nat → Prop) :
    Std.WP.Triple x (post x.run) post () := by
  constructor
  simpa only [Std.WP.Id.wp_apply_eq] using
    (show post x.run ⊑ post x.run from PartialOrder.rel_refl)

theorem stateTripleIffRegression (x : StateM Nat Nat) :
    Std.WP.Triple x (fun _ => True) (fun _ _ => True) () := by
  constructor
  intro s
  simp only [Std.WP.StateT.wp_apply_eq, Std.WP.Id.wp_apply_eq]
  exact PartialOrder.rel_refl

theorem statePureTripleRegression :
    Std.WP.Triple (pure () : StateM Nat Unit) (fun _ => True) (fun _ _ => True) () := by
  constructor
  intro s
  simp only [Std.WP.StateT.wp_apply_eq, Std.WP.Id.wp_apply_eq]
  exact PartialOrder.rel_refl

theorem stateGetTripleRegression :
    Std.WP.Triple (get : StateM Nat Nat) (fun _ => True) (fun n s => n = s) () := by
  constructor
  intro s
  simp only [Std.WP.StateT.wp_apply_eq, Std.WP.Id.wp_apply_eq,
    StateT.run_get, Id.run_pure]
  exact PartialOrder.rel_refl

theorem stateSetTripleRegression :
    Std.WP.Triple (set 42 : StateM Nat PUnit) (fun _ => True) (fun _ s => s = 42) () := by
  constructor
  intro s
  simp only [Std.WP.StateT.wp_apply_eq, Std.WP.Id.wp_apply_eq,
    StateT.run_set, Id.run_pure]
  exact PartialOrder.rel_refl

def stateSetAlias : StateM Nat PUnit := set 42

theorem stateSetAliasTripleRegression :
    Std.WP.Triple stateSetAlias (fun _ => True) (fun _ s => s = 42) () := by
  constructor
  intro s
  simp only [Std.WP.StateT.wp_apply_eq, Std.WP.Id.wp_apply_eq,
    stateSetAlias, StateT.run_set, Id.run_pure]
  exact PartialOrder.rel_refl

def stateBranchProgram (b : Bool) : StateM Nat PUnit := do
  if b then set 1 else set 2

theorem stateBranchTripleRegression (b : Bool) :
    Std.WP.Triple (stateBranchProgram b) (fun _ => True) (fun _ _ => True) () := by
  constructor
  intro s
  simp [Std.WP.StateT.wp_apply_eq, Std.WP.Id.wp_apply_eq,
    stateBranchProgram, StateT.run_set, StateT.run_pure, Id.run_pure]

def stateMatchProgram (x : Option Nat) : StateM Nat PUnit := do
  match x with
  | some n => set n
  | none => set 0

theorem stateMatchTripleRegression (x : Option Nat) :
    Std.WP.Triple (stateMatchProgram x) (fun _ => True) (fun _ _ => True) () := by
  constructor
  intro s
  simp [Std.WP.StateT.wp_apply_eq, Std.WP.Id.wp_apply_eq,
    stateMatchProgram, StateT.run_set, StateT.run_pure, Id.run_pure]

def stateBindProgram : StateM Nat Nat := do
  let previous ← get
  set (previous + 1)
  pure previous

theorem stateBindTripleRegression :
    Std.WP.Triple stateBindProgram (fun _ => True) (fun n s => s = n + 1) () := by
  constructor
  intro s
  simp only [stateBindProgram, Std.WP.StateT.wp_apply_eq, Std.WP.Id.wp_apply_eq,
    StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, Id.run_pure, Id.run_bind]
  exact PartialOrder.rel_refl

open Lean Elab Command Meta in
elab "#assert_triple_iff_mapping " target:ident : command => do
  let constant ← getConstInfo target.getId
  let some (lowered, evidence) ← liftTermElabM do
      Bridge.lowerTripleType? constant.type
    | throwError "Triple.iff mapping was not produced"
  let (leftMatches, evidenceChecked) ← liftTermElabM do
    let env ← getEnv
    let evidenceType ← match Kernel.check env {} evidence with
      | .ok type => pure type
      | .error _ => throwError "Triple.iff evidence failed kernel checking"
    unless evidenceType.isAppOf ``Iff && evidenceType.getAppNumArgs == 2 do
      throwError "Triple.iff evidence did not prove an equivalence"
    let expected ← mkAppM ``Iff #[constant.type, lowered]
    let left := evidenceType.getAppArgs[0]!
    pure (← isDefEq left constant.type, ← isDefEq evidenceType expected)
  unless leftMatches && evidenceChecked do
    throwError "Triple.iff mapping evidence did not match the original source type"
  logInfo m!"checked Triple.iff mapping for {target.getId}"

#assert_triple_iff_mapping idTripleIffRegression
#assert_triple_iff_mapping stateTripleIffRegression
#assert_triple_iff_mapping statePureTripleRegression
#assert_triple_iff_mapping stateGetTripleRegression
#assert_triple_iff_mapping stateSetTripleRegression
#assert_triple_iff_mapping stateSetAliasTripleRegression
#assert_triple_iff_mapping stateBranchTripleRegression
#assert_triple_iff_mapping stateMatchTripleRegression
#assert_triple_iff_mapping stateBindTripleRegression

open Lean Elab Command Meta in
elab "#assert_unverified_triple_retry_blocked" : command => do
  let (unverifiedBlocked, verifiedAllowed, defeqOnlyAllowed) ← liftTermElabM do
    let verified := mkConst ``True
    let unverified := mkConst ``False
    let unverifiedBlocked :=
      !Bridge.selectedCandidateMappingAllowed true #[verified] unverified
    let verifiedAllowed := Bridge.selectedCandidateMappingAllowed true #[verified] verified
    let defeqOnlyAllowed := Bridge.selectedCandidateMappingAllowed false #[] unverified
    pure (unverifiedBlocked, verifiedAllowed, defeqOnlyAllowed)
  unless unverifiedBlocked && verifiedAllowed && defeqOnlyAllowed do
    throwError "relaxed or tagged retry did not enforce checked Triple mapping"

#assert_unverified_triple_retry_blocked

open Lean Elab Command Meta in
elab "#assert_state_m_wp_reduction " target:ident : command => do
  let constant ← getConstInfo target.getId
  let some (lowered, _) ← liftTermElabM do Bridge.lowerTripleType? constant.type
    | throwError "StateM Triple did not produce a checked WP mapping"
  let (recognized, reduced, equivalent, proofChecked, noWpHead) ← liftTermElabM do
    let pointwise ← Bridge.PointwiseLattice.normalizePointwiseRelations lowered
    let recognized := Bridge.hasPredicateTransformer pointwise
    let (reduced, reductionProof) ← Bridge.reducePredTransWithProof pointwise
    let sourceEquivalent ← isDefEq lowered pointwise
    let reducedEquivalent ← isDefEq pointwise reduced
    let proofType ← match Kernel.check (← getEnv) {} reductionProof with
      | .ok type => pure type
      | .error _ => throwError "StateM WP reduction evidence failed kernel checking"
    let expected ← mkAppM ``Eq #[pointwise, reduced]
    let proofChecked ← isDefEq proofType expected
    let noWpHead := (reduced.find? fun node =>
      node.isApp && node.getAppFn.isConstOf ``Std.WP.WP.wp).isNone
    pure (recognized, reduced, sourceEquivalent && reducedEquivalent, proofChecked, noWpHead)
  unless recognized && equivalent && proofChecked && noWpHead do
    throwError "StateM WP reduction did not preserve and expose the pinned semantics: {reduced}"

#assert_state_m_wp_reduction stateTripleIffRegression
#assert_state_m_wp_reduction stateGetTripleRegression
#assert_state_m_wp_reduction stateSetTripleRegression
#assert_state_m_wp_reduction stateSetAliasTripleRegression
#assert_state_m_wp_reduction stateBranchTripleRegression
#assert_state_m_wp_reduction stateMatchTripleRegression
#assert_state_m_wp_reduction stateBindTripleRegression

def regressionStrictNatComparison (n : Nat) : Prop := n > 0

open Lean Elab Command Meta in
elab "#assert_bounded_whnf_preserves_nat_comparison" : command => do
  let (equivalent, noBooleanComparison) ← liftTermElabM do
    let expr ← mkAppM ``regressionStrictNatComparison #[mkNatLit 3]
    let reduced ← Bridge.reducePredTransWhnf 32 expr
    let equivalent ← isDefEq expr reduced
    let noBooleanComparison := (reduced.find? fun node =>
      node.isApp && node.getAppFn.isConstOf ``Nat.ble).isNone
    pure (equivalent, noBooleanComparison)
  unless equivalent && noBooleanComparison do
    throwError "bounded WP reduction unfolded a Nat proposition into a Bool test"

#assert_bounded_whnf_preserves_nat_comparison

open Lean Elab Command Meta in
elab "#assert_state_m_run_reduced " target:ident : command => do
  let constant ← getConstInfo target.getId
  let some (lowered, _) ← liftTermElabM do Bridge.lowerTripleType? constant.type
    | throwError "StateM pure Triple did not produce a checked WP mapping"
  let (reduced, equivalent, noWpHead, noStateRun) ← liftTermElabM do
    let pointwise ← Bridge.PointwiseLattice.normalizePointwiseRelations lowered
    let reduced ← Bridge.reducePredTrans pointwise
    let reduced ← Bridge.reducePredTransWhnf 512 reduced
    let equivalent ← isDefEq lowered reduced
    let noWpHead := (reduced.find? fun node =>
      node.isApp && node.getAppFn.isConstOf ``Std.WP.WP.wp).isNone
    let noStateRun := (reduced.find? fun
      | .proj n i _ => n == ``StateT && i == 0
      | _ => false).isNone
    pure (reduced, equivalent, noWpHead, noStateRun)
  unless equivalent && noWpHead && noStateRun do
    throwError "StateM WP did not expose its pinned run equations: {reduced}"

#assert_state_m_run_reduced statePureTripleRegression
#assert_state_m_run_reduced stateGetTripleRegression
#assert_state_m_run_reduced stateSetTripleRegression
#assert_state_m_run_reduced stateSetAliasTripleRegression
#assert_state_m_run_reduced stateBranchTripleRegression
#assert_state_m_run_reduced stateMatchTripleRegression
#assert_state_m_run_reduced stateBindTripleRegression

inductive defeqAbuseExp where
  | lit (k : Nat)
  | add (a b : defeqAbuseExp)

def defeqAbuseEval : defeqAbuseExp → Nat
  | .lit k => k
  | .add a b => defeqAbuseEval a + defeqAbuseEval b

def defeqAbuseTagged (_n : Nat) (α : Type) := α

instance {n : Nat} : Std.WP.WP (defeqAbuseTagged n defeqAbuseExp) Nat
    (Fin (n + 1) → Prop) EStack⟨⟩ where
  trans e := PredTrans.mk (fun Q _ i => Q (defeqAbuseEval e) i)
    fun hQ _ i h => hQ _ i h

theorem defeqAbuseTripleRegression :
    Std.WP.Triple (Prog := defeqAbuseTagged 3 defeqAbuseExp)
      (defeqAbuseExp.add (.lit 1) (.lit 2)) (fun _ => True)
      (fun r _ => r = 3) (⊥ : EStack⟨⟩) := by
  apply Std.WP.Triple.iff.mpr
  intro i _
  rfl

theorem defeqAbuseForallTriple (n : Nat) :
    Std.WP.Triple (Prog := defeqAbuseTagged n defeqAbuseExp)
      (defeqAbuseExp.add (.lit 1) (.lit 2)) (fun _ => True)
      (fun r _ => r = 3) (⊥ : EStack⟨⟩) := by
  apply Std.WP.Triple.iff.mpr
  intro i _
  rfl

theorem defeqAbuseExpected : ∀ i : Fin 4, True → (3 : Nat) = 3 := by
  intro _ _
  rfl

theorem defeqAbuseWrongIndex : ∀ i : Fin 5, True → (3 : Nat) = 3 := by
  intro _ _
  rfl

theorem defeqAbuseForallExpected (n : Nat) :
    ∀ i : Fin (n + 1), True → (3 : Nat) = 3 := by
  intro _ _
  rfl

theorem defeqAbuseForallWrongIndex (n : Nat) :
    ∀ i : Fin (n + 2), True → (3 : Nat) = 3 := by
  intro _ _
  rfl

open Lean Elab Command Meta in
elab "#assert_triple_keeps_program_index" : command => do
  let source ← getConstInfo `defeqAbuseTripleRegression
  let expected ← getConstInfo `defeqAbuseExpected
  let wrong ← getConstInfo `defeqAbuseWrongIndex
  let forallSource ← getConstInfo `defeqAbuseForallTriple
  let forallExpected ← getConstInfo `defeqAbuseForallExpected
  let forallWrong ← getConstInfo `defeqAbuseForallWrongIndex
  let (mappingChecked, reducedMatchesIndex, wrongIndexRejected) ← liftTermElabM do
    let some (lowered, evidence) ← Bridge.lowerTripleType? source.type
      | throwError "tagged WP Triple did not produce its exact mapping"
    let env ← getEnv
    let evidenceType ← match Kernel.check env {} evidence with
      | .ok type => pure type
      | .error _ => throwError "tagged WP Triple mapping failed kernel checking"
    let expectedIff ← mkAppM ``Iff #[source.type, lowered]
    let mappingChecked ← isDefEq evidenceType expectedIff
    let normalized ← Bridge.PointwiseLattice.normalizePointwiseRelations lowered
    let (reduced, reductionProof) ← Bridge.reducePredTransWithProof normalized
    let reductionType ← match Kernel.check env {} reductionProof with
      | .ok type => pure type
      | .error _ => throwError "tagged WP reduction failed kernel checking"
    let expectedEq ← mkAppM ``Eq #[normalized, reduced]
    unless (← isDefEq reductionType expectedEq) do
      throwError "tagged WP reduction proof has the wrong endpoints"
    let expanded ← Bridge.reduceTaggedPredTransWhnf 512 reduced
    let reducedMatchesIndex ← isDefEq expanded expected.type
    let wrongIndexMatches ← isDefEq expanded wrong.type
    let noWpHead := (expanded.find? fun node =>
      node.isApp && node.getAppFn.isConstOf ``Std.WP.WP.wp).isNone
    let wrongIndexRejected := !wrongIndexMatches
    pure (mappingChecked, reducedMatchesIndex && noWpHead, wrongIndexRejected)
  unless mappingChecked && reducedMatchesIndex && wrongIndexRejected do
    throwError "tagged WP lowering changed or inferred the Fin index"
  let (forallMappingChecked, forallReducedMatchesIndex, forallWrongIndexRejected) ← liftTermElabM do
    let some (lowered, evidence) ← Bridge.lowerTripleType? forallSource.type
      | throwError "forall-wrapped tagged WP Triple did not produce its exact mapping"
    let env ← getEnv
    let evidenceType ← match Kernel.check env {} evidence with
      | .ok type => pure type
      | .error _ => throwError "forall-wrapped tagged mapping failed kernel checking"
    let expectedIff ← mkAppM ``Iff #[forallSource.type, lowered]
    let forallMappingChecked ← isDefEq evidenceType expectedIff
    let normalized ← Bridge.PointwiseLattice.normalizePointwiseRelations lowered
    let (reduced, reductionProof) ← Bridge.reducePredTransWithProof normalized
    let reductionType ← match Kernel.check env {} reductionProof with
      | .ok type => pure type
      | .error _ => throwError "forall-wrapped tagged reduction failed kernel checking"
    let expectedEq ← mkAppM ``Eq #[normalized, reduced]
    unless (← isDefEq reductionType expectedEq) do
      throwError "forall-wrapped tagged reduction proof has the wrong endpoints"
    let expanded ← Bridge.reduceTaggedPredTransWhnf 512 reduced
    let forallReducedMatchesIndex ← isDefEq expanded forallExpected.type
    let forallWrongIndexMatches ← isDefEq expanded forallWrong.type
    let noWpHead := (expanded.find? fun node =>
      node.isApp && node.getAppFn.isConstOf ``Std.WP.WP.wp).isNone
    let forallWrongIndexRejected := !forallWrongIndexMatches
    pure (forallMappingChecked, forallReducedMatchesIndex && noWpHead, forallWrongIndexRejected)
  unless forallMappingChecked && forallReducedMatchesIndex && forallWrongIndexRejected do
    throwError "forall-wrapped tagged WP lowering changed or inferred the Fin index"

#assert_triple_keeps_program_index
#assert_triple_iff_mapping defeqAbuseForallTriple

open Lean Elab Command Meta in
elab "#assert_tagged_program_alias_scope" : command => do
  let tagged ← getConstInfo `defeqAbuseTripleRegression
  let ordinary ← getConstInfo `idTripleIffRegression
  let (taggedAlias, ordinaryAlias) ← liftTermElabM do
    pure (← Bridge.tripleUsesDefeqProgramAlias? tagged.type,
      ← Bridge.tripleUsesDefeqProgramAlias? ordinary.type)
  unless taggedAlias && !ordinaryAlias do
    throwError "Tagged WP reduction scope included an ordinary Id Triple"

#assert_tagged_program_alias_scope

def RegressionOpaqueHeapProp : Type := Nat → Prop

instance : CompleteLattice RegressionOpaqueHeapProp :=
  inferInstanceAs (CompleteLattice (Nat → Prop))

def regressionOpaqueHeapLe (P Q : RegressionOpaqueHeapProp) : Prop := P ⊑ Q

def regressionOpaqueHeapLeExpected (P Q : RegressionOpaqueHeapProp) : Prop :=
  ∀ n, P n → Q n

def regressionOpaqueCustomOrder : PartialOrder RegressionOpaqueHeapProp where
  rel := Eq
  rel_refl := by intro x; rfl
  rel_trans := by intro x y z hxy hyz; exact hxy.trans hyz
  rel_antisymm := by intro x y hxy _; exact hxy

def regressionOpaqueCustomLe (P Q : RegressionOpaqueHeapProp) : Prop :=
  @Lean.Order.PartialOrder.rel RegressionOpaqueHeapProp regressionOpaqueCustomOrder P Q

open Lean Elab Command Meta in
elab "#assert_canonical_pointwise_relation " target:ident expected:ident : command => do
  let .defnInfo source ← getConstInfo target.getId | throwError "expected a relation definition"
  let .defnInfo expected ← getConstInfo expected.getId | throwError "expected a definition"
  let (sourceMatches, expectedMatches) ← liftTermElabM do
    let normalized ← Bridge.PointwiseLattice.normalizePointwiseRelations source.value
    pure (← isDefEq source.value normalized, ← isDefEq normalized expected.value)
  unless sourceMatches && expectedMatches do
    throwError "canonical pointwise relation was not exposed definitionally"

open Lean Elab Command Meta in
elab "#assert_custom_pointwise_relation_rejected " target:ident expected:ident : command => do
  let .defnInfo source ← getConstInfo target.getId | throwError "expected a relation definition"
  let .defnInfo expected ← getConstInfo expected.getId | throwError "expected a definition"
  let (sourceMatches, expectedMatches) ← liftTermElabM do
    let normalized ← Bridge.PointwiseLattice.normalizePointwiseRelations source.value
    pure (← isDefEq source.value normalized, ← isDefEq normalized expected.value)
  unless sourceMatches && !expectedMatches do
    throwError "custom PartialOrder was incorrectly treated as the canonical pointwise order"

#assert_canonical_pointwise_relation regressionOpaqueHeapLe regressionOpaqueHeapLeExpected
#assert_custom_pointwise_relation_rejected regressionOpaqueCustomLe regressionOpaqueHeapLeExpected

def RegressionOpaqueHeapUnit : Type := Nat → Unit

instance : CompleteLattice RegressionOpaqueHeapUnit :=
  inferInstanceAs (CompleteLattice (Nat → Unit))

def regressionOpaqueHeapUnitLe (P Q : RegressionOpaqueHeapUnit) : Prop := P ⊑ Q

open Lean Elab Command Meta in
elab "#assert_data_pointwise_order_untouched " target:ident : command => do
  let .defnInfo source ← getConstInfo target.getId | throwError "expected a relation definition"
  let (unchanged, equivalent) ← liftTermElabM do
    let normalized ← Bridge.PointwiseLattice.normalizePointwiseRelations source.value
    pure (normalized == source.value, ← isDefEq source.value normalized)
  unless unchanged && equivalent do
    throwError "data-valued function order was rewritten as a predicate order"

#assert_data_pointwise_order_untouched regressionOpaqueHeapUnitLe

inductive RegressionCustomProg (α : Type) where
  | mk : α → RegressionCustomProg α

instance : Std.WP.WP (RegressionCustomProg Nat) Nat Prop Unit where
  trans _ := Lean.Order.PredTrans.mk
    (fun _ _ => True)
    (by
      intro post post' eposts eposts' hpost heposts
      trivial)
theorem customWPTripleRegression :
    Std.WP.Triple (RegressionCustomProg.mk 1) True (fun _ => True) () := by
  constructor
  exact PartialOrder.rel_refl

#assert_triple_iff_mapping customWPTripleRegression

theorem proofIndexedImplicationRegression (P Q : Prop) (hpq : P → Q) (hqp : Q → P) :
    P ↔ Q := ⟨hpq, hqp⟩

def regressionPropWrapper (p : Prop) : Prop := p

theorem wrappedPlainImplicationRegression (Q R : Prop) (hq : Q) :
    regressionPropWrapper ((Q → R) → R) := by
  exact fun implication => implication hq

theorem negatedPropImplicationRegression (P : Prop) : ¬ P → P → False := by
  intro hn hp
  exact hn hp

open Lean Elab Command Meta in
elab "#assert_marked_implication_emits " target:ident expected:str : command => do
  let constant ← getConstInfo target.getId
  let marked ← liftTermElabM (Bridge.markLogicalImplications constant.type)
  match Bridge.emit marked with
  | .ok text =>
      unless text.contains expected.getString do
        throwError "marked implication did not emit the expected Isabelle implication: {text}"
  | .error error => throwError "marked implication failed to emit: {error}"

#assert_marked_implication_emits proofIndexedImplicationRegression "x0 \\<longrightarrow> x1"
#assert_marked_implication_emits wrappedPlainImplicationRegression "x0 \\<longrightarrow> ((x0 \\<longrightarrow> x1) \\<longrightarrow> x1)"

open Lean Elab Command Meta in
elab "#assert_negation_is_not_exposed_as_implication" : command => do
  let info ← getConstInfo ``negatedPropImplicationRegression
  let marked ← liftTermElabM (Bridge.markLogicalImplications info.type)
  match Bridge.emit marked with
  | .ok text =>
      unless text.contains "\\<not>" do
        throwError "negation was expanded while marking implications: {text}"
  | .error error => throwError "negation regression failed to emit: {error}"

#assert_negation_is_not_exposed_as_implication

theorem regressionNatGcdStep (a b : Nat) : Nat.gcd b (a % b) = Nat.gcd a b := by
  rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec, Nat.gcd_comm]

theorem regressionNatGcdStepExtra (ignored left right : Nat) :
    Nat.gcd right (left % right) = Nat.gcd left right := by
  rw [Nat.gcd_comm right (left % right), ← Nat.gcd_rec, Nat.gcd_comm]

@[implicit_reducible]
def regressionWrappedAddNat : Add Nat := inferInstance

theorem regressionNatAddInferInstance (a b : Nat) :
    @HAdd.hAdd Nat Nat Nat (@instHAdd Nat regressionWrappedAddNat) a b = a + b := by
  rfl

opaque regressionAlternativeAddNat : Add Nat := ⟨fun _ _ => 0⟩

def regressionAlternativeNatAddProp : Prop :=
  @HAdd.hAdd Nat Nat Nat (@instHAdd Nat regressionAlternativeAddNat) 2 3 = 0

open Lean Elab Command in
elab "#assert_nat_add_infer_instance_lowering" : command => do
  let env ← getEnv
  let .thmInfo wrapped ← getConstInfo `regressionNatAddInferInstance |
    throwError "wrapped Nat addition regression theorem is missing"
  let .defnInfo alternative ← getConstInfo `regressionAlternativeNatAddProp |
    throwError "alternative Nat addition regression proposition is missing"
  let some (wrappedText, _) := (Bridge.translateType env {} wrapped.type).toOption |
    throwError "explicit inferInstance wrapper around canonical Nat addition was not lowered"
  unless wrappedText.contains "+" do
    throwError "canonical Nat addition did not use the ordinary HOL addition operator"
  if (Bridge.translateType env {} alternative.value).isOk then
    throwError "alternative Nat addition dictionary was treated as the canonical dictionary"

#assert_nat_add_infer_instance_lowering

def regressionCustomPredicateOrder : Lean.Order.PartialOrder (Nat → Prop) where
  rel := fun p q => p = q
  rel_refl := fun {p} => Eq.refl p
  rel_trans := fun {p q r} hpq hqr => Eq.trans hpq hqr
  rel_antisymm := fun {p q} hpq _ => hpq

abbrev regressionFieldName := String
abbrev regressionAddress := Nat

theorem regressionAddressAliasEquality (address : regressionAddress) : address = address := rfl

inductive regressionCommand where
  | skip
  | call (name : regressionFieldName)
  | seq (left right : regressionCommand)

abbrev regressionCommandAlias := regressionCommand

inductive regressionCommandListBox where
  | box (commands : List regressionCommandAlias)

inductive regressionEnvironment where
  | nil
  | snoc (rest : regressionEnvironment) (name : regressionFieldName) (body : regressionCommand)

inductive regressionCharBox where
  | box (value : Char)

inductive regressionStringProduct where
  | box (value : String × Nat)

inductive regressionNestedCommandProduct where
  | box (value : regressionCommand × Nat)

def regressionCommandExists : Prop :=
  ∃ command : regressionCommand, command = regressionCommand.skip

def regressionCommandNegatedExists : Prop :=
  ¬ (∃ command : regressionCommand, command = regressionCommand.skip)

def regressionHeapPredicate : Type := (Nat → Option Nat) → Prop

instance : CompleteLattice regressionHeapPredicate :=
  inferInstanceAs (CompleteLattice ((Nat → Option Nat) → Prop))

open Lean Elab Command in
elab "#assert_abbrev_datatype_fields_lower" : command => do
  let env ← getEnv
  let some commandData := Bridge.DataEnv.extend {} env ``regressionCommand
    | throwError "recursive datatype with an aliased String field was not accepted"
  let some environmentData := Bridge.DataEnv.extend commandData env ``regressionEnvironment
    | throwError "recursive datatype referring to the lowered command type was not accepted"
  let some commandListData := Bridge.DataEnv.extend commandData env ``regressionCommandListBox
    | throwError "container field with an alias to a validated datatype was not accepted"
  unless (environmentData.symbols.contains ``regressionCommand) &&
      (environmentData.symbols.contains ``regressionEnvironment) do
    throwError "recursive aliases were not mapped to the same datatype environment"
  unless commandData.declarations.contains "fun bridge_data_valid0" &&
      environmentData.declarations.contains "bridge_data_valid0 field2" &&
      environmentData.declarations.contains "lists {c::nat. c < 55296" &&
      commandListData.declarations.contains "lists {x::bridge_data0. bridge_data_valid0 x}" do
    throwError "String fields lost their scalar-validity predicate"
  let some commandMarker := commandData.symbols.find? ``regressionCommand |
    throwError "translated command marker is missing"
  let some (commandDomain, _) := Bridge.carrier? commandMarker |
    throwError "validated command carrier was not emitted"
  unless commandDomain.contains "bridge_data_valid0" do
    throwError "recursive command carrier was not restricted to valid String fields"
  let allData := Bridge.DataEnv.extendAll {} env #[``regressionEnvironment, ``regressionCommand]
  unless allData.symbols.contains ``regressionEnvironment do
    throwError "datatype dependencies were not discovered across passes"
  let unusedOutput := environmentData.pruneUnusedDatatypeDeclarations
      (environmentData.declarations ++ "lemma l0: True\n")
  unless !unusedOutput.contains "datatype bridge_data0" &&
      !unusedOutput.contains "datatype bridge_data1" do
    throwError "unused discovered datatypes were retained in output"
  let usedOutput := environmentData.pruneUnusedDatatypeDeclarations
      (environmentData.declarations ++ "lemma l0: bridge_data1 x\n")
  unless usedOutput.contains "datatype bridge_data0" &&
      usedOutput.contains "datatype bridge_data1" do
    throwError "used datatype dependencies were not retained transitively"
  let some (.defnInfo existsDef) := env.find? ``regressionCommandExists |
    throwError "existential datatype regression definition is missing"
  let some (.defnInfo negatedExistsDef) := env.find? ``regressionCommandNegatedExists |
    throwError "negated existential datatype regression definition is missing"
  let some existsText := (Bridge.emit (environmentData.lower existsDef.value)).toOption |
    throwError "validated datatype existential failed to emit"
  let some negatedExistsText := (Bridge.emit (environmentData.lower negatedExistsDef.value)).toOption |
    throwError "negated validated datatype existential failed to emit"
  unless existsText.contains "bridge_data_valid0" && negatedExistsText.contains "bridge_data_valid0" do
    throwError "existential or negated existential lost the valid datatype guard"
  let some charData := Bridge.DataEnv.extend {} env ``regressionCharBox |
    throwError "Char field datatype was not accepted"
  unless charData.declarations.contains "c < 55296" &&
      charData.declarations.contains "57344 \\<le> c" do
    throwError "Char field datatype lost the Unicode scalar-value bounds"
  if (Bridge.DataEnv.extend {} env ``regressionStringProduct).isSome then
    throwError "unsupported composite String field was accepted without a scalar guard"
  if (Bridge.DataEnv.extend commandData env ``regressionNestedCommandProduct).isSome then
    throwError "unsupported composite validated-datatype field was accepted without a guard"
  let some (.thmInfo aliasInfo) := env.find? ``regressionAddressAliasEquality |
    throwError "address alias regression theorem is missing"
  let some (aliasText, _) := (Bridge.translateType env {} aliasInfo.type).toOption |
    throwError "transparent scalar type alias was not expanded after initial translation failure"
  unless aliasText.contains "nat" && !aliasText.contains "regressionAddress" do
    throwError "scalar type alias did not preserve its Nat representation"

#assert_abbrev_datatype_fields_lower

open Lean Elab Command in
elab "#assert_nat_gcd_red_dispatch" : command => do
  let info ← getConstInfo ``regressionNatGcdStep
  let .ok sample := Bridge.emit info.type |
    throwError "could not emit the nat gcd regression proposition"
  let fallback := "fallback-proof"
  let some script := Bridge.natGcdRedProof? sample fallback |
    throwError "nat gcd modulo dispatch was not selected"
  unless script.contains "gcd_red_nat[symmetric]" && script.contains fallback do
    throwError "nat gcd modulo dispatch lost its theorem or fallback"
  if (Bridge.natGcdRedProof? "(gcd x0 x1 ::nat) = gcd x1 x0" fallback).isSome then
    throwError "nat gcd dispatch selected a goal without modulo"
  let extraInfo ← getConstInfo ``regressionNatGcdStepExtra
  let .ok extraProp := Bridge.emit extraInfo.type |
    throwError "could not emit the alpha-renamed nat gcd regression proposition"
  unless (Bridge.natGcdRedProof? extraProp fallback).isSome do
    throwError "nat gcd dispatch rejected an extra-binder/renamed proposition"

#assert_nat_gcd_red_dispatch

open Lean Elab Command Meta in
elab "#assert_canonical_predicate_relation_lowering" : command => do
  let (predicateText, listPredicateText, functionDomainText, nestedPredicateText, aliasPredicateText,
      propositionText, rejectedCustom) ← liftTermElabM do
    let emitRelation (carrier dictionary : Expr) : MetaM String := do
      withLocalDeclD `P carrier fun p => withLocalDeclD `Q carrier fun q => do
        let relation ← Meta.mkAppOptM ``Lean.Order.PartialOrder.rel
          #[some carrier, some dictionary, some p, some q]
        let some lowered := Bridge.PointwiseLattice.lowerRelationApp? relation |
          throwError "canonical predicate relation was not lowered"
        unless (← Meta.isDefEq relation lowered) do
          throwError "canonical predicate relation lowering changed its meaning"
        let closed ← Meta.mkForallFVars #[p, q] lowered
        match Bridge.emit closed with
        | .ok text => pure text
        | .error error => throwError "canonical predicate relation failed to emit: {error}"
    let domain := mkConst ``Nat
    let predicateType := mkForall .anonymous .default domain (mkSort .zero)
    let family := mkLambda `i .default domain (mkSort .zero)
    let propComplete := mkConst ``Std.Internal.Order.instCompleteLatticeProp
    let instances := mkLambda `i .default domain propComplete
    let complete ← Meta.mkAppOptM ``Lean.Order.instCompleteLatticePi
      #[some domain, some family, some instances]
    let assertion ← Meta.mkAppOptM ``Std.WP.Assertion.mk #[some predicateType, some complete]
    let assertionComplete ← Meta.mkAppOptM ``Std.WP.Assertion.toCompleteLattice
      #[some predicateType, some assertion]
    let predicateOrder ← Meta.mkAppOptM ``Lean.Order.CompleteLattice.toPartialOrder
      #[some predicateType, some assertionComplete]
    let predicateText ← emitRelation predicateType predicateOrder
    let listDomain ← Meta.mkAppM ``List #[domain]
    let listPredicateType := mkForall .anonymous .default listDomain (mkSort .zero)
    let listFamily := mkLambda `i .default listDomain (mkSort .zero)
    let listInstances := mkLambda `i .default listDomain propComplete
    let listComplete ← Meta.mkAppOptM ``Lean.Order.instCompleteLatticePi
      #[some listDomain, some listFamily, some listInstances]
    let listAssertion ← Meta.mkAppOptM ``Std.WP.Assertion.mk
      #[some listPredicateType, some listComplete]
    let listAssertionComplete ← Meta.mkAppOptM ``Std.WP.Assertion.toCompleteLattice
      #[some listPredicateType, some listAssertion]
    let listPredicateOrder ← Meta.mkAppOptM ``Lean.Order.CompleteLattice.toPartialOrder
      #[some listPredicateType, some listAssertionComplete]
    let listPredicateText ← emitRelation listPredicateType listPredicateOrder
    let optionDomain ← Meta.mkAppM ``Option #[domain]
    let functionDomain := mkForall `x .default domain optionDomain
    let functionPredicateType := mkForall `f .default functionDomain (mkSort .zero)
    let functionFamily := mkLambda `f .default functionDomain (mkSort .zero)
    let functionInstances := mkLambda `f .default functionDomain propComplete
    let functionComplete ← Meta.mkAppOptM ``Lean.Order.instCompleteLatticePi
      #[some functionDomain, some functionFamily, some functionInstances]
    let functionAssertion ← Meta.mkAppOptM ``Std.WP.Assertion.mk
      #[some functionPredicateType, some functionComplete]
    let functionAssertionComplete ← Meta.mkAppOptM ``Std.WP.Assertion.toCompleteLattice
      #[some functionPredicateType, some functionAssertion]
    let functionPredicateOrder ← Meta.mkAppOptM ``Lean.Order.CompleteLattice.toPartialOrder
      #[some functionPredicateType, some functionAssertionComplete]
    let functionDomainText ← emitRelation functionPredicateType functionPredicateOrder
    let innerPredicateType := mkForall `x .default domain (mkSort .zero)
    let innerFamily := mkLambda `x .default domain (mkSort .zero)
    let innerInstances := mkLambda `x .default domain propComplete
    let innerComplete ← Meta.mkAppOptM ``Lean.Order.instCompleteLatticePi
      #[some domain, some innerFamily, some innerInstances]
    let nestedPredicateType := mkForall `x .default domain innerPredicateType
    let nestedFamily := mkLambda `x .default domain innerPredicateType
    let nestedInstances := mkLambda `x .default domain innerComplete
    let nestedComplete ← Meta.mkAppOptM ``Lean.Order.instCompleteLatticePi
      #[some domain, some nestedFamily, some nestedInstances]
    let nestedAssertion ← Meta.mkAppOptM ``Std.WP.Assertion.mk
      #[some nestedPredicateType, some nestedComplete]
    let nestedAssertionComplete ← Meta.mkAppOptM ``Std.WP.Assertion.toCompleteLattice
      #[some nestedPredicateType, some nestedAssertion]
    let nestedPredicateOrder ← Meta.mkAppOptM ``Lean.Order.CompleteLattice.toPartialOrder
      #[some nestedPredicateType, some nestedAssertionComplete]
    let nestedPredicateText ← emitRelation nestedPredicateType nestedPredicateOrder
    let aliasCarrier ← Meta.mkConstWithFreshMVarLevels ``regressionHeapPredicate
    let completeLatticeType ← Meta.mkAppOptM ``Lean.Order.CompleteLattice #[some aliasCarrier]
    let aliasComplete ← Meta.synthInstance completeLatticeType
    let aliasOrder ← Meta.mkAppOptM ``Lean.Order.CompleteLattice.toPartialOrder
      #[some aliasCarrier, some aliasComplete]
    let expandedAliasCarrier ← Meta.whnf aliasCarrier
    let aliasPredicateText ← withLocalDeclD `P expandedAliasCarrier fun p =>
        withLocalDeclD `Q expandedAliasCarrier fun q => do
          let relation ← Meta.mkAppOptM ``Lean.Order.PartialOrder.rel
            #[some aliasCarrier, some aliasOrder, some p, some q]
          let normalized ← Bridge.PointwiseLattice.normalizePointwiseRelations relation
          unless (← Meta.isDefEq relation normalized) do
            throwError "abbrev predicate relation normalization changed its meaning"
          let closed ← Meta.mkForallFVars #[p, q] normalized
          match Bridge.emit closed with
          | .ok text => pure text
          | .error error => throwError "abbrev predicate relation failed to emit: {error}"
    let propositionType := mkSort .zero
    let propositionAssertion ← Meta.mkAppOptM ``Std.WP.Assertion.mk
      #[some propositionType, some propComplete]
    let propositionComplete ← Meta.mkAppOptM ``Std.WP.Assertion.toCompleteLattice
      #[some propositionType, some propositionAssertion]
    let propositionOrder ← Meta.mkAppOptM ``Lean.Order.CompleteLattice.toPartialOrder
      #[some propositionType, some propositionComplete]
    let propositionText ← emitRelation propositionType propositionOrder
    let customOrder ← Meta.mkConstWithFreshMVarLevels ``regressionCustomPredicateOrder
    let rejectedCustom ← withLocalDeclD `P predicateType fun p =>
      withLocalDeclD `Q predicateType fun q => do
        let relation ← Meta.mkAppOptM ``Lean.Order.PartialOrder.rel
          #[some predicateType, some customOrder, some p, some q]
        let normalized ← Bridge.PointwiseLattice.normalizePointwiseRelations relation
        pure ((Bridge.PointwiseLattice.lowerRelationApp? relation).isNone && normalized == relation)
    pure (predicateText, listPredicateText, functionDomainText, nestedPredicateText,
      aliasPredicateText, propositionText, rejectedCustom)
  unless predicateText.contains "\\<longrightarrow>" && predicateText.contains "x2" do
    throwError "pointwise Prop relation was not emitted as a quantified implication: {predicateText}"
  unless listPredicateText.contains "\\<longrightarrow>" do
    throwError "List Nat predicate relation was not emitted pointwise: {listPredicateText}"
  unless functionDomainText.contains "\\<longrightarrow>" do
    throwError "function-domain predicate relation was not emitted pointwise: {functionDomainText}"
  unless nestedPredicateText.contains "\\<longrightarrow>" && nestedPredicateText.contains "x2" do
    throwError "nested predicate relation was not emitted with both pointwise binders: {nestedPredicateText}"
  unless aliasPredicateText.contains "\\<longrightarrow>" && aliasPredicateText.contains "x2" do
    throwError "abbrev predicate relation was not emitted pointwise after a defeq check: {aliasPredicateText}"
  unless propositionText.contains "x0 \\<longrightarrow> x1" do
    throwError "Prop assertion relation was not emitted as implication: {propositionText}"
  unless rejectedCustom do
    throwError "custom predicate order was incorrectly treated as pointwise implication"

#assert_canonical_predicate_relation_lowering

open Lean Elab Command Meta in
elab "#assert_source_implication_marker_is_untrusted" : command => do
  let emitted ← liftTermElabM do
    withLocalDeclD `P (mkSort .zero) fun p => do
      let functionType ← mkArrow p (mkConst ``Nat)
      withLocalDeclD `f functionType fun f => do
        let equality ← mkEq f f
        let sourceType ← Meta.mkForallFVars #[p, f] equality
        let forged := mkMData (KVMap.empty.setBool Bridge.logicalImplicationKey true) sourceType
        let cleaned ← Bridge.markLogicalImplications forged
        match Bridge.emit cleaned with
        | .ok text => pure text
        | .error error => throwError "marker sanitization regression failed to emit: {error}"
  unless emitted.contains "if x0 then UNIV else {}" do
    throwError "source metadata removed the guard from a proof-indexed data function: {emitted}"

#assert_source_implication_marker_is_untrusted

open Lean.Grind.CommRing

theorem monRevlexEmissionShape (m₁ m₂ : Mon) :
    (m₁.revlex m₂ = Ordering.eq) ↔ (m₁.revlex m₂ = Ordering.eq) := Iff.rfl

theorem monDivEmissionShape (m₁ m₂ : Mon) :
    m₁.div m₂ = m₁.div m₂ := rfl

theorem monDividesEmissionShape (m₁ m₂ : Mon) :
    m₁.divides m₂ = m₁.divides m₂ := rfl

theorem monLcmEmissionShape (m₁ m₂ : Mon) :
    m₁.lcm m₂ = m₁.lcm m₂ := rfl

theorem monRevlexZeroExponentRegression :
    (Mon.mult ⟨0, 0⟩ Mon.unit).revlex (Mon.mult ⟨0, 1⟩ Mon.unit) = Ordering.gt := rfl

theorem monDivTooLargeExponentRegression :
    Mon.div (Mon.mult ⟨0, 2⟩ Mon.unit) (Mon.mult ⟨0, 3⟩ Mon.unit) = Mon.unit := rfl

theorem monDivGreaterVariableRegression :
    Mon.div (Mon.mult ⟨1, 1⟩ Mon.unit) (Mon.mult ⟨0, 1⟩ Mon.unit) = Mon.unit := rfl

def monRevlexLookalike (_m₁ _m₂ : Mon) : Ordering := Ordering.eq

theorem monRevlexLookalikeShape (m₁ m₂ : Mon) :
    monRevlexLookalike m₁ m₂ = Ordering.eq := rfl

open Lean Elab Command in
elab "#assert_mon_order_emits " target:ident expected:str : command => do
  let info ← getConstInfo target.getId
  match Bridge.translateType (← getEnv) {} info.type with
  | .ok (text, _) =>
      unless text.contains expected.getString do
        throwError "monomial translator did not emit {expected.getString}: {text}"
  | .error error => throwError "monomial translation failed: {error}"

open Lean Elab Command in
elab "#assert_mon_order_avoids " target:ident forbidden:str : command => do
  let info ← getConstInfo target.getId
  match Bridge.translateType (← getEnv) {} info.type with
  | .ok (text, _) =>
      if text.contains forbidden.getString then
        throwError "unrelated monomial lookalike used {forbidden.getString}: {text}"
  | .error error => throwError "lookalike regression did not translate: {error}"

#assert_mon_order_emits monRevlexEmissionShape "bridge_mon_revlex"
#assert_mon_order_emits monDivEmissionShape "bridge_mon_div"

private def datatypePruneRegressionEnv : Bridge.DataEnv := {
  datatypeDeclarations := #["datatype bridge_data0 = BridgeC0_0 (bridge_field0_0: \"nat\")\n"]
  datatypeReferences := #[#["BridgeC0_0", "bridge_field0_0"]]
}

private def datatypePruneRegressionDecl :=
  "datatype bridge_data0 = BridgeC0_0 (bridge_field0_0: \"nat\")\n"

private def datatypePruneConstructorUse :=
  "lemma l0: \"BridgeC0_0 (1::nat) = BridgeC0_0 (1::nat)\"\n"

private def datatypePruneSelectorUse :=
  "lemma l0: \"bridge_field0_0 x = x\"\n"

#guard datatypePruneRegressionEnv.pruneUnusedDatatypeDeclarations
    (datatypePruneRegressionDecl ++ datatypePruneConstructorUse) =
  datatypePruneRegressionDecl ++ datatypePruneConstructorUse

#guard datatypePruneRegressionEnv.pruneUnusedDatatypeDeclarations
    (datatypePruneRegressionDecl ++ datatypePruneSelectorUse) =
  datatypePruneRegressionDecl ++ datatypePruneSelectorUse

#guard datatypePruneRegressionEnv.pruneUnusedDatatypeDeclarations
    (datatypePruneRegressionDecl ++ "lemma l0: True\n") = "lemma l0: True\n"

private def datatypeDependencyPruneEnv : Bridge.DataEnv := {
  datatypeDeclarations := #[
    "datatype bridge_data0 = BridgeC0_0 bridge_data1\n",
    "datatype bridge_data1 = BridgeC1_0 (bridge_field1_0: \"nat\")\n"]
  datatypeReferences := #[#["BridgeC0_0"], #["BridgeC1_0", "bridge_field1_0"]]
}

#guard datatypeDependencyPruneEnv.pruneUnusedDatatypeDeclarations
    ("datatype bridge_data0 = BridgeC0_0 bridge_data1\n" ++
      "datatype bridge_data1 = BridgeC1_0 (bridge_field1_0: \"nat\")\n" ++
      "lemma l0: \"BridgeC0_0 x = BridgeC0_0 x\"\n") =
  "datatype bridge_data0 = BridgeC0_0 bridge_data1\n" ++
    "datatype bridge_data1 = BridgeC1_0 (bridge_field1_0: \"nat\")\n" ++
    "lemma l0: \"BridgeC0_0 x = BridgeC0_0 x\"\n"
#assert_mon_order_emits monDividesEmissionShape "bridge_mon_divides"
#assert_mon_order_emits monLcmEmissionShape "bridge_mon_lcm"
#assert_mon_order_emits monRevlexZeroExponentRegression "bridge_mon_revlex"
#assert_mon_order_emits monDivTooLargeExponentRegression "bridge_mon_div"
#assert_mon_order_emits monDivGreaterVariableRegression "bridge_mon_div"
#assert_mon_order_avoids monRevlexLookalikeShape "bridge_mon_revlex"
