import Bridge
import Std.WP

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
