import Bridge
import Std.WP

open Lean.Order Std.Internal.Order

noncomputable def regressionMeet (P Q : Nat → Prop) (s : Nat) : Prop := (P ⊓ Q) s

noncomputable def regressionJoin (P Q : Nat → Nat → Prop) (s t : Nat) : Prop := (P ⊔ Q) s t

noncomputable def regressionISup (P : Nat → Nat → Nat → Prop) (s t : Nat) : Prop :=
  (⨆ i, P i) s t

noncomputable def regressionBot (s t : Nat) : Prop := (⊥ : Nat → Nat → Prop) s t

open Lean Elab Command Meta in
elab "#assert_lattice_rewrite " target:ident op:ident arity:num : command => do
  let constant ← getConstInfo target.getId
  let value ← match constant with
    | .defnInfo info => pure info.value
    | _ => throwError "expected a definition"
  let some application := value.find? fun expression =>
      expression.isApp && expression.getAppFn.isConstOf op.getId && expression.getAppNumArgs == arity.getNat
    | throwError "expected an overapplied `{op.getId}` with {arity.getNat} arguments"
  let some lowered := Bridge.PointwiseLattice.lower? application
    | throwError "lattice helper did not lower the overapplied operator"
  let preservesType ← liftTermElabM do
    let originalType ← inferType application
    let loweredType ← inferType lowered
    isDefEq originalType loweredType
  unless preservesType do throwError "lowered expression changed type"
  let rewritten := value.replace fun expression => Bridge.PointwiseLattice.lower? expression
  if rewritten == value then throwError "lattice helper did not rewrite `{target.getId}`"
  let rewrittenType ← liftTermElabM do inferType rewritten
  logInfo m!"rewrote `{target.getId}` with type {rewrittenType}"

#assert_lattice_rewrite regressionMeet Lean.Order.meet 5
#assert_lattice_rewrite regressionJoin Lean.Order.join 6
#assert_lattice_rewrite regressionISup Lean.Order.iSup 6
#assert_lattice_rewrite regressionBot Lean.Order.bot 4
