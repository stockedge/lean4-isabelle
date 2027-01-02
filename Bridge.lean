import Lean.Elab.Frontend
import Lean.Util.CollectAxioms
import Lean.Meta.Tactic.Simp
import Std.WP
import Lean.AutoDecl
open Lean

def abstractCompleteTypeIndex? (e : Expr) : Option Nat :=
  match e with
  | .fvar ⟨.str (.num .anonymous i) "abstractCompleteType"⟩ => some i
  | _ => none

def abstractCompleteDictIndex? (e : Expr) : Option Nat :=
  match e with
  | .fvar ⟨.str (.num .anonymous i) "abstractCompleteDict"⟩ => some i
  | _ => none

def abstractCompletePairIndex? (type dictionary : Expr) : Option Nat := do
  let i ← abstractCompleteTypeIndex? type
  let j ← abstractCompleteDictIndex? dictionary
  guard (i == j)
  return i

def abstractCompleteCCPOIndex? (type dictionary : Expr) : Option Nat := do
  guard (dictionary.isAppOfArity ``Lean.Order.instCCPOOfCompleteLattice 2)
  let args := dictionary.getAppArgs
  let i ← abstractCompleteTypeIndex? type
  guard (abstractCompleteTypeIndex? args[0]! == some i)
  guard (abstractCompleteDictIndex? args[1]! == some i)
  return i

private def pointwiseMarker (name : String) : Expr :=
  mkFVar ⟨.str .anonymous name⟩

namespace Bridge
def logicalImplicationKey : Name := `Bridge.logicalImplication
end Bridge

def abstractCompleteOrderIndex? (type dictionary : Expr) : Option Nat := do
  guard (dictionary.isAppOfArity ``Lean.Order.CompleteLattice.toPartialOrder 2)
  let args := dictionary.getAppArgs
  let i ← abstractCompleteTypeIndex? type
  guard (abstractCompleteTypeIndex? args[0]! == some i)
  guard (abstractCompleteDictIndex? args[1]! == some i)
  return i

namespace Bridge.PointwiseLattice

open Lean

inductive Binary where
  | join
  | meet
  deriving Inhabited, BEq

inductive Indexed where
  | sup
  | inf
  deriving Inhabited, BEq

inductive Extreme where
  | top
  | bottom
  deriving Inhabited, BEq

def isProp (type : Expr) : Bool := type.consumeMData == .sort .zero

def piParts? (type dictionary : Expr) : Option (Name × Expr × Expr × BinderInfo × Expr) :=
  let type := type.consumeMData
  let dictionary := dictionary.consumeMData
  match type with
  | .forallE name domain codomain binderInfo =>
    if dictionary.isAppOfArity ``Lean.Order.instCompleteLatticePi 3 then
      let args := dictionary.getAppArgs
      if args[0]!.consumeMData == domain.consumeMData then some (name, domain, codomain, binderInfo, args[2]!) else none
    else none
  | _ => none

def productParts? (type dictionary : Expr) : Option (Expr × Expr × Expr × Expr) :=
  let type := type.consumeMData
  let dictionary := dictionary.consumeMData
  if type.isAppOfArity ``Prod 2 && dictionary.isAppOfArity ``Lean.Order.instCompleteLatticeProd 4 then
    let argsType := type.getAppArgs
    let argsDict := dictionary.getAppArgs
    let α := argsType[0]!
    let β := argsType[1]!
    if argsDict[0]!.consumeMData == α.consumeMData && argsDict[1]!.consumeMData == β.consumeMData then
      some (α, β, argsDict[2]!, argsDict[3]!)
    else none
  else none

def productLevels? (type : Expr) : Option (Level × Level) :=
  match type.getAppFn with
  | .const ``Prod [u, v] => some (u, v)
  | _ => none

def productFst? (type value : Expr) : Option Expr :=
  match productLevels? type with
  | some (u, v) =>
    let args := type.getAppArgs
    some (mkAppN (mkConst ``Prod.fst [u, v]) #[args[0]!, args[1]!, value])
  | none => none

def productSnd? (type value : Expr) : Option Expr :=
  match productLevels? type with
  | some (u, v) =>
    let args := type.getAppArgs
    some (mkAppN (mkConst ``Prod.snd [u, v]) #[args[0]!, args[1]!, value])
  | none => none

def productMk? (type left right : Expr) : Option Expr :=
  match productLevels? type with
  | some (u, v) =>
    let args := type.getAppArgs
    some (mkAppN (mkConst ``Prod.mk [u, v]) #[args[0]!, args[1]!, left, right])
  | none => none

partial def lowerBinary (op : Binary) (type dictionary left right : Expr) : Option Expr := do
  let dictionary := dictionary.consumeMData
  if isProp type && dictionary.isConstOf ``Std.Internal.Order.instCompleteLatticeProp then
    return if op == .join then mkApp2 (mkConst ``Or) left right else mkApp2 (mkConst ``And) left right
  if let some (name, domain, codomain, binderInfo, pointwise) := piParts? type dictionary then
    let x := mkBVar 0
    let pointwise := (mkApp (pointwise.liftLooseBVars 0 1) x).headBeta
    let body ← lowerBinary op codomain pointwise
      (mkApp (left.liftLooseBVars 0 1) x)
      (mkApp (right.liftLooseBVars 0 1) x)
    return .lam name domain body binderInfo
  if let some (α, β, leftDictionary, rightDictionary) := productParts? type dictionary then
    let leftA ← productFst? type left
    let leftB ← productSnd? type left
    let rightA ← productFst? type right
    let rightB ← productSnd? type right
    let lowerA ← lowerBinary op α leftDictionary leftA rightA
    let lowerB ← lowerBinary op β rightDictionary leftB rightB
    return ← productMk? type lowerA lowerB
  if (abstractCompletePairIndex? type dictionary).isSome then
    let name := if op == .join then "abstractCompleteJoin" else "abstractCompleteMeet"
    return mkAppN (pointwiseMarker name) #[type, dictionary, left, right]
  none

partial def lowerIndexed (op : Indexed) (type dictionary indexType fn : Expr) (indexLevel : Level) : Option Expr := do
  let dictionary := dictionary.consumeMData
  if isProp type && dictionary.isConstOf ``Std.Internal.Order.instCompleteLatticeProp then
    let body := mkApp (fn.liftLooseBVars 0 1) (mkBVar 0)
    if op == .inf then return .forallE `i indexType body .default
    let predicate := .lam `i indexType body .default
    return mkApp2 (mkConst ``Exists [indexLevel]) indexType predicate
  if let some (name, domain, codomain, binderInfo, pointwise) := piParts? type dictionary then
    let x := mkBVar 0
    let pointwise := (mkApp (pointwise.liftLooseBVars 0 1) x).headBeta
    let indexBody := mkApp (mkApp (fn.liftLooseBVars 0 2) (mkBVar 0)) (mkBVar 1)
    let pointwiseFn := .lam `i indexType indexBody .default
    let body ← lowerIndexed op codomain pointwise indexType pointwiseFn indexLevel
    return .lam name domain body binderInfo
  if let some (α, β, leftDictionary, rightDictionary) := productParts? type dictionary then
    let leftBody ← productFst? type (mkApp (fn.liftLooseBVars 0 1) (mkBVar 0))
    let rightBody ← productSnd? type (mkApp (fn.liftLooseBVars 0 1) (mkBVar 0))
    let leftFn := .lam `i indexType leftBody .default
    let rightFn := .lam `i indexType rightBody .default
    let lowerA ← lowerIndexed op α leftDictionary indexType leftFn indexLevel
    let lowerB ← lowerIndexed op β rightDictionary indexType rightFn indexLevel
    return ← productMk? type lowerA lowerB
  none

partial def lowerExtreme (op : Extreme) (type dictionary : Expr) : Option Expr := do
  let dictionary := dictionary.consumeMData
  if isProp type && dictionary.isConstOf ``Std.Internal.Order.instCompleteLatticeProp then
    return mkConst (if op == .top then ``True else ``False)
  if let some (name, domain, codomain, binderInfo, pointwise) := piParts? type dictionary then
    let x := mkBVar 0
    let pointwise := (mkApp (pointwise.liftLooseBVars 0 1) x).headBeta
    let body ← lowerExtreme op codomain pointwise
    return .lam name domain body binderInfo
  if let some (α, β, leftDictionary, rightDictionary) := productParts? type dictionary then
    let left ← lowerExtreme op α leftDictionary
    let right ← lowerExtreme op β rightDictionary
    return ← productMk? type left right
  if (abstractCompletePairIndex? type dictionary).isSome then
    let name := if op == .top then "abstractCompleteTop" else "abstractCompleteBot"
    return mkAppN (pointwiseMarker name) #[type, dictionary]
  none

partial def lowerEmbedding (type dictionary proposition : Expr) : Option Expr := do
  let dictionary := dictionary.consumeMData
  if isProp type && dictionary.isConstOf ``Std.Internal.Order.instCompleteLatticeProp then
    return proposition
  if let some (name, domain, codomain, binderInfo, pointwise) := piParts? type dictionary then
    let x := mkBVar 0
    let childDictionary := (mkApp (pointwise.liftLooseBVars 0 1) x).headBeta
    let body ← lowerEmbedding codomain childDictionary (proposition.liftLooseBVars 0 1)
    return .lam name domain body binderInfo
  if let some (α, β, leftDictionary, rightDictionary) := productParts? type dictionary then
    let left ← lowerEmbedding α leftDictionary proposition
    let right ← lowerEmbedding β rightDictionary proposition
    return ← productMk? type left right
  if (abstractCompletePairIndex? type dictionary).isSome then
    return mkAppN (pointwiseMarker "abstractCompleteOfProp") #[type, dictionary, proposition]
  none

partial def lowerImplication (type dictionary left right : Expr) : Option Expr := do
  let dictionary := dictionary.consumeMData
  if isProp type && dictionary.isConstOf ``Std.Internal.Order.instCompleteLatticeProp then
    return mkMData (KVMap.empty.setBool logicalImplicationKey true)
      (.forallE `h left (right.liftLooseBVars 0 1) .default)
  if let some (name, domain, codomain, binderInfo, pointwise) := piParts? type dictionary then
    let x := mkBVar 0
    let childDictionary := (mkApp (pointwise.liftLooseBVars 0 1) x).headBeta
    let body ← lowerImplication codomain childDictionary
      (mkApp (left.liftLooseBVars 0 1) x)
      (mkApp (right.liftLooseBVars 0 1) x)
    return .lam name domain body binderInfo
  if let some (α, β, leftDictionary, rightDictionary) := productParts? type dictionary then
    let leftA ← productFst? type left
    let leftB ← productSnd? type left
    let rightA ← productFst? type right
    let rightB ← productSnd? type right
    let lowerA ← lowerImplication α leftDictionary leftA rightA
    let lowerB ← lowerImplication β rightDictionary leftB rightB
    return ← productMk? type lowerA lowerB
  if (abstractCompletePairIndex? type dictionary).isSome then
    return mkAppN (pointwiseMarker "abstractCompleteHimp") #[type, dictionary, left, right]
  none

partial def lowerBottom (type dictionary : Expr) : Option Expr := do
  let dictionary := dictionary.consumeMData
  if dictionary.isAppOfArity ``Lean.Order.instCCPOOfCompleteLattice 2 && dictionary.getAppArgs[0]!.consumeMData == type.consumeMData then
    return ← lowerExtreme .bottom type dictionary.getAppArgs[1]!
  if let .forallE name domain codomain binderInfo := type.consumeMData then
    if dictionary.isAppOfArity ``Lean.Order.instCCPOPi 3 && dictionary.getAppArgs[0]!.consumeMData == domain.consumeMData then
      let pointwise := dictionary.getAppArgs[2]!
      let x := mkBVar 0
      let childDictionary := (mkApp (pointwise.liftLooseBVars 0 1) x).headBeta
      let body ← lowerBottom codomain childDictionary
      return .lam name domain body binderInfo
  if type.isAppOfArity ``Prod 2 && dictionary.isAppOfArity ``Lean.Order.instCCPOProd 4 then
    let argsType := type.getAppArgs
    let argsDict := dictionary.getAppArgs
    if argsDict[0]! == argsType[0]! && argsDict[1]! == argsType[1]! then
      let left ← lowerBottom argsType[0]! argsDict[2]!
      let right ← lowerBottom argsType[1]! argsDict[3]!
      return ← productMk? type left right
  none

def applyTrailing (lowered : Expr) (args : Array Expr) (operatorArity : Nat) : Expr :=
  (args.extract operatorArity args.size).foldl (fun fn arg => (mkApp fn arg).headBeta) lowered

def lower? (expression : Expr) : Option Expr := do
  let args := expression.getAppArgs
  let fn := expression.getAppFn
  if args.size >= 2 && args[0]!.isConstOf ``Unit then
    let op := fn.constName?.getD .anonymous
    if args.size == 4 &&
        [``Lean.Order.join, ``Lean.Order.meet, ``Lean.Order.iSup, ``Lean.Order.iInf,
          ``Lean.Order.himp].contains op &&
        args[1]!.isConstOf ``Lean.Order.instCompleteLatticeUnit then
      return mkConst ``Unit.unit
    if op == ``Lean.Order.top && args.size == 2 &&
        args[1]!.isConstOf ``Lean.Order.instCompleteLatticeUnit then
      return mkConst ``Unit.unit
    if op == ``Lean.Order.CompleteLattice.ofProp && args.size == 3 &&
        args[1]!.isConstOf ``Lean.Order.instCompleteLatticeUnit then
      return mkConst ``Unit.unit
    if op == ``Lean.Order.bot && args.size == 2 &&
        args[1]!.isConstOf ``Lean.Order.instCCPOUnit then
      return mkConst ``Unit.unit
  if fn.isConstOf ``Lean.Order.join && args.size >= 4 then
    return applyTrailing (← lowerBinary .join args[0]! args[1]! args[2]! args[3]!) args 4
  if fn.isConstOf ``Lean.Order.meet && args.size >= 4 then
    return applyTrailing (← lowerBinary .meet args[0]! args[1]! args[2]! args[3]!) args 4
  if fn.isConstOf ``Lean.Order.iSup && args.size >= 4 then
    let .const _ levels := fn | none
    let some indexLevel := levels[1]? | none
    return applyTrailing (← lowerIndexed .sup args[0]! args[1]! args[2]! args[3]! indexLevel) args 4
  if fn.isConstOf ``Lean.Order.iInf && args.size >= 4 then
    let .const _ levels := fn | none
    let some indexLevel := levels[1]? | none
    return applyTrailing (← lowerIndexed .inf args[0]! args[1]! args[2]! args[3]! indexLevel) args 4
  if fn.isConstOf ``Lean.Order.top && args.size >= 2 then
    return applyTrailing (← lowerExtreme .top args[0]! args[1]!) args 2
  if fn.isConstOf ``Lean.Order.bot && args.size >= 2 then
    return applyTrailing (← lowerBottom args[0]! args[1]!) args 2
  if fn.isConstOf ``Lean.Order.CompleteLattice.ofProp && args.size >= 3 then
    return applyTrailing (← lowerEmbedding args[0]! args[1]! args[2]!) args 3
  if fn.isConstOf ``Lean.Order.himp && args.size >= 4 then
    return applyTrailing (← lowerImplication args[0]! args[1]! args[2]! args[3]!) args 4
  none

end Bridge.PointwiseLattice

namespace Bridge

-- Apply only the pinned WP/monad apply equations to expose predicate-transformer
-- semantics. In particular, do not use the ambient simp set: source declarations
-- may add rules that change the proposition being translated.
partial def exposeStateTRunComputations (fuel : Nat) (e : Expr) : MetaM Expr := do
  if fuel == 0 then return e
  let fuel := fuel - 1
  match e with
  | .app .. =>
      let fn ← exposeStateTRunComputations fuel e.getAppFn
      let mut args := e.getAppArgs
      for i in [:args.size] do
        args := args.set! i (← exposeStateTRunComputations fuel args[i]!)
      return mkAppN fn args
  | .lam .. => Meta.lambdaTelescope e fun xs body => do
      Meta.mkLambdaFVars xs (← exposeStateTRunComputations fuel body)
  | .forallE .. => Meta.forallTelescope e fun xs body => do
      Meta.mkForallFVars xs (← exposeStateTRunComputations fuel body)
  | .mdata md body => return .mdata md (← exposeStateTRunComputations fuel body)
  | .proj n i body => do
      let mut body ← exposeStateTRunComputations fuel body
      if n == ``StateT && i == 0 then
        let bodyType ← Meta.whnf (← Meta.inferType body)
        if bodyType.isAppOf ``StateT then
          body ← Meta.whnf body
      return .proj n i body
  | _ => return e

def reducePredTransWithProof (e : Expr) : MetaM (Expr × Expr) := do
  let mut theorems : Meta.SimpTheoremsArray := #[{}]
  for name in [``Std.WP.WP.trans_apply_eq, ``Std.WP.Id.wp_apply_eq,
      ``Std.WP.StateT.wp_apply_eq, ``StateT.run_pure, ``StateT.run_bind,
      ``StateT.run_get, ``StateT.run_set, ``Id.run_pure, ``Id.run_bind] do
    let proof ← Meta.mkConstWithFreshMVarLevels name
    theorems ← theorems.addTheorem (.decl name) proof
  let ctx ← Meta.Simp.mkContext (simpTheorems := theorems)
  let prepared ← exposeStateTRunComputations 512 e
  unless (← Meta.isDefEq e prepared) do
    throwError "StateT run exposure changed the WP expression"
  let (first, _) ← Meta.simp prepared ctx
  let exposed ← exposeStateTRunComputations 512 first.expr
  unless (← Meta.isDefEq first.expr exposed) do
    throwError "StateT run exposure changed the rewritten WP expression"
  let (second, _) ← Meta.simp exposed ctx
  let firstProof ← match first.proof? with
    | some proof => pure proof
    | none => Meta.mkEqRefl prepared
  let initialBridge ← Meta.mkEqRefl e
  let preparedToFirst ← Meta.mkAppM ``Eq.trans #[initialBridge, firstProof]
  let exposureBridge ← Meta.mkEqRefl first.expr
  let preparedToExposed ← Meta.mkAppM ``Eq.trans #[preparedToFirst, exposureBridge]
  let secondProof ← match second.proof? with
    | some proof => pure proof
    | none => Meta.mkEqRefl exposed
  let proof ← Meta.mkAppM ``Eq.trans #[preparedToExposed, secondProof]
  let expected ← Meta.mkAppM ``Eq #[e, second.expr]
  unless (← Meta.isDefEq (← Meta.inferType proof) expected) do
    throwError "StateT WP reduction evidence does not match its result"
  return (second.expr, ← instantiateMVars proof)

def reducePredTrans (e : Expr) : MetaM Expr := do
  return (← reducePredTransWithProof e).1

def hasPredicateTransformer (e : Expr) : Bool :=
  (e.find? fun node =>
    (node.isApp && node.getAppFn.isConstOf ``Lean.Order.PredTrans.apply) ||
    (node.isApp && node.getAppFn.isConstOf ``Std.WP.WP.wp)).isSome

-- Convert a forall-wrapped Hoare triple to its exact weakest-precondition
-- entailment using the pinned `Triple.iff` theorem. The equivalence proof is
-- retained as evidence, and the left side is checked against the source type.
def lowerTripleType? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  Meta.forallTelescope e fun xs body => do
    unless body.isAppOf ``Std.WP.Triple do return none
    let args := body.getAppArgs
    let sourceDecl ← getConstInfo ``Std.WP.Triple
    let theoremDecl ← getConstInfo ``Std.WP.Triple.iff
    let sourceArgCount ← Meta.forallTelescopeReducing sourceDecl.type fun sourceParams _ =>
      pure sourceParams.size
    let theoremArgCount ← Meta.forallTelescopeReducing theoremDecl.type fun theoremParams _ =>
      pure theoremParams.size
    unless args.size == 11 && sourceArgCount == args.size && theoremArgCount == args.size do
      throwError "pinned Triple and Triple.iff parameter layouts changed"
    let theoremLevels := body.getAppFn.constLevels!
    unless theoremLevels.length == theoremDecl.levelParams.length do
      throwError "Triple.iff universe levels do not match its declaration"
    -- `Triple` stores `x` before its WP instance, while `Triple.iff` takes
    -- the WP instance before `x`. Keep every source argument, especially the
    -- explicit Prog and WP instance, and only reorder those two positions.
    let theoremArgs := #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!,
      args[5]!, args[7]!, args[6]!, args[8]!, args[9]!, args[10]!]
    let iffProof := mkAppN (mkConst ``Std.WP.Triple.iff theoremLevels) theoremArgs
    let iffType ← Meta.inferType iffProof
    let iffArgs := iffType.getAppArgs
    unless iffType.isAppOf ``Iff && iffArgs.size == 2 do
      throwError "pinned Triple.iff did not produce an equivalence"
    unless (← Meta.isDefEq iffArgs[0]! body) do
      throwError "pinned Triple.iff does not match the source Triple instance"
    let lower := iffArgs[1]!
    let result ← Meta.mkForallFVars xs lower
    let forward ← Meta.withLocalDeclD `source e fun source => do
      let sourceAt := mkAppN source xs
      let lowerAt ← Meta.mkAppM ``Iff.mp #[iffProof, sourceAt]
      let lowerLambda ← Meta.mkLambdaFVars xs lowerAt
      Meta.mkLambdaFVars #[source] lowerLambda
    let backward ← Meta.withLocalDeclD `lowered result fun lowered => do
      let loweredAt := mkAppN lowered xs
      let sourceAt ← Meta.mkAppM ``Iff.mpr #[iffProof, loweredAt]
      let sourceLambda ← Meta.mkLambdaFVars xs sourceAt
      Meta.mkLambdaFVars #[lowered] sourceLambda
    let evidence ← Meta.mkAppM ``Iff.intro #[forward, backward]
    let expected ← Meta.mkAppM ``Iff #[e, result]
    let checkedEvidenceType ← match Kernel.check (← getEnv) {} evidence with
      | .ok type => pure type
      | .error _ => throwError "constructed Triple equivalence evidence failed kernel checking"
    unless (← Meta.isDefEq checkedEvidenceType expected) do
      throwError "constructed Triple equivalence evidence has the wrong type"
    return some (← instantiateMVars result, ← instantiateMVars evidence)

private def isCompleteLatticeOperator (e : Expr) : Bool :=
  let fn := e.getAppFn
  [``Lean.Order.join, ``Lean.Order.meet, ``Lean.Order.iSup, ``Lean.Order.iInf,
    ``Lean.Order.top, ``Lean.Order.bot, ``Lean.Order.CompleteLattice.ofProp,
    ``Lean.Order.CompleteLattice.sup, ``Lean.Order.inf, ``Lean.Order.himp].any
      (fun n => fn.isConstOf n)

private def isArithmeticPredicateBoundary (e : Expr) : Bool :=
  let fn := e.getAppFn
  [``Eq, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Nat.ble, ``Nat.blt].any
    (fun n => fn.isConstOf n)

-- Bounded definitional reduction is a secondary candidate for WP forms not
-- covered by the pinned equations. It never changes the accepted statement:
-- callers retain this result only after a kernel defeq check.
partial def reducePredTransWhnf (fuel : Nat) (e : Expr) : MetaM Expr := do
  if fuel == 0 || isCompleteLatticeOperator e || isArithmeticPredicateBoundary e then return e
  let e ← Meta.whnf e
  if isCompleteLatticeOperator e || isArithmeticPredicateBoundary e then return e
  let fuel := fuel - 1
  match e with
  | .app .. =>
    let f ← reducePredTransWhnf fuel e.getAppFn
    let mut args := e.getAppArgs
    for i in [:args.size] do
      let arg := args[i]!
      unless (← Meta.isProof arg) do
        args := args.set! i (← reducePredTransWhnf fuel arg)
    return mkAppN f args
  | .lam .. => Meta.lambdaTelescope e fun xs body => do
    Meta.mkLambdaFVars xs (← reducePredTransWhnf fuel body)
  | .forallE .. => Meta.forallTelescope e fun xs body => do
    Meta.mkForallFVars xs (← reducePredTransWhnf fuel body)
  | .mdata md b => return .mdata md (← reducePredTransWhnf fuel b)
  | .proj n i b => return .proj n i (← reducePredTransWhnf fuel b)
  | _ => return e

private def isTaggedWpArithmeticBoundary (e : Expr) : Bool :=
  let fn := e.getAppFn
  [``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Nat.ble, ``Nat.blt].any
    (fun n => fn.isConstOf n)

-- A definally equal, explicitly named program type can carry WP parameters
-- that cannot be inferred from the program's reduced type. Normalize only
-- these additional candidates, and only keep them after the caller verifies
-- the source-to-candidate Iff mapping with kernel-checked evidence.
partial def reduceTaggedPredTransWhnf (fuel : Nat) (e : Expr) : MetaM Expr := do
  if fuel == 0 || isCompleteLatticeOperator e || isTaggedWpArithmeticBoundary e then return e
  let e ← Meta.whnf e
  if isCompleteLatticeOperator e || isTaggedWpArithmeticBoundary e then return e
  let fuel := fuel - 1
  match e with
  | .app .. =>
    let f ← reduceTaggedPredTransWhnf fuel e.getAppFn
    let mut args := e.getAppArgs
    for i in [:args.size] do
      let arg := args[i]!
      unless (← Meta.isProof arg) do
        args := args.set! i (← reduceTaggedPredTransWhnf fuel arg)
    return mkAppN f args
  | .lam .. => return e
  | .forallE .. => Meta.forallTelescope e fun xs body => do
    Meta.mkForallFVars xs (← reduceTaggedPredTransWhnf fuel body)
  | .mdata md b => return .mdata md (← reduceTaggedPredTransWhnf fuel b)
  | .proj n i b => return .proj n i (← reduceTaggedPredTransWhnf fuel b)
  | _ => return e

def tripleUsesDefeqProgramAlias? (e : Expr) : MetaM Bool :=
  Meta.forallTelescopeReducing e fun _ body => do
    unless body.isAppOfArity ``Std.WP.Triple 11 do return false
    let args := body.getAppArgs
    let prog := args[2]!
    let programType ← Meta.inferType args[6]!
    if prog == programType then return false
    Meta.isDefEq prog programType

-- Remove source-provided markers before the emitter can interpret them. Most
-- expressions have no such marker, so keep the common path allocation-free.
private partial def stripLogicalImplicationMarkersCore (e : Expr) : Expr :=
  match e with
  | .forallE name domain body binderInfo =>
    .forallE name (stripLogicalImplicationMarkersCore domain)
      (stripLogicalImplicationMarkersCore body) binderInfo
  | .lam name domain body binderInfo =>
    .lam name (stripLogicalImplicationMarkersCore domain)
      (stripLogicalImplicationMarkersCore body) binderInfo
  | .app fn arg => mkApp (stripLogicalImplicationMarkersCore fn) (stripLogicalImplicationMarkersCore arg)
  | .letE name type value body nondep =>
    .letE name (stripLogicalImplicationMarkersCore type) (stripLogicalImplicationMarkersCore value)
      (stripLogicalImplicationMarkersCore body) nondep
  | .mdata data body =>
    let body := stripLogicalImplicationMarkersCore body
    if data.getBool logicalImplicationKey then body else .mdata data body
  | .proj name index body => .proj name index (stripLogicalImplicationMarkersCore body)
  | _ => e

private def stripLogicalImplicationMarkers (e : Expr) : Expr :=
  if (e.find? fun
    | .mdata data _ => data.getBool logicalImplicationKey
    | _ => false).isNone then e
  else stripLogicalImplicationMarkersCore e

private partial def markLogicalImplicationsCore (fuel : Nat) (e : Expr) : MetaM Expr := do
  if fuel == 0 then return e
  match e with
  | .forallE name domain body binderInfo =>
    let domain ← markLogicalImplicationsCore (fuel - 1) domain
    Meta.withLocalDecl name binderInfo domain fun x => do
      let originalBody := body.instantiate1 x
      let domainType ← Meta.whnf (← Meta.inferType domain)
      let bodyType ← Meta.whnf (← Meta.inferType originalBody)
      let isImplication := domainType == mkSort .zero && bodyType == mkSort .zero &&
        !body.hasLooseBVar 0
      let body ← markLogicalImplicationsCore (fuel - 1) originalBody
      let result ← Meta.mkForallFVars #[x] body
      if isImplication then
        return mkMData (KVMap.empty.setBool logicalImplicationKey true) result
      return result
  | .letE name type value body nondep =>
    let type ← markLogicalImplicationsCore (fuel - 1) type
    let value ← markLogicalImplicationsCore (fuel - 1) value
    Meta.withLetDecl name type value (nondep := nondep) fun x => do
      let body ← markLogicalImplicationsCore (fuel - 1) (body.instantiate1 x)
      Meta.mkLetFVars #[x] body (usedLetOnly := false) (generalizeNondepLet := false)
  | .app .. => do
    let type ← Meta.whnf (← Meta.inferType e)
    if type != mkSort .zero then return e
    let some directArg := e.getAppArgs.back? | return e
    let directArg := directArg.consumeMData
    unless directArg.isForall do return e
    let reduced ← Meta.whnf e
    if reduced != directArg then return e
    match reduced with
    | .forallE .. => markLogicalImplicationsCore (fuel - 1) reduced
    | _ => return e
  | .mdata data body => return .mdata data (← markLogicalImplicationsCore (fuel - 1) body)
  | _ => return e

-- Mark nondependent proposition-valued Pi binders. For a proposition-valued
-- application, expose only a Pi revealed by WHNF and otherwise keep its syntax,
-- so dictionary internals retain the forms expected by specialized translators.
def markLogicalImplications (e : Expr) : MetaM Expr :=
  markLogicalImplicationsCore 512 (stripLogicalImplicationMarkers e)

private def remainingHeartbeats : CoreM Nat := do
  let context ← readThe Core.Context
  if context.maxHeartbeats == 0 then return 1
  let start ← IO.getNumHeartbeats
  let spent := start - context.initHeartbeats
  return context.maxHeartbeats - min context.maxHeartbeats spent

private def runMetaBounded (userHeartbeats : Nat) (action : MetaM α) : CoreM α := do
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let spent := start - context.initHeartbeats
  let remaining := if context.maxHeartbeats == 0 then userHeartbeats * 1000
    else context.maxHeartbeats - min context.maxHeartbeats spent
  let budget := min (userHeartbeats * 1000) remaining
  if budget == 0 then throwError "translation heartbeat budget exhausted"
  withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := budget }) do
    Meta.MetaM.run' action

private def attemptBounded (action : CoreM α) : CoreM (Option α) :=
  tryCatchRuntimeEx action fun ex =>
    if ex.isMaxHeartbeat then pure none else throw ex

private def attemptMetaBounded (userHeartbeats : Nat) (action : MetaM α) : CoreM (Option α) := do
  if (← remainingHeartbeats) == 0 then return none
  attemptBounded (runMetaBounded userHeartbeats action)

def verifyTripleCandidateIff (env : Environment) (source lowered candidate tripleIff eqProof : Expr) : CoreM Bool := do
  let mapping? ← try
      attemptMetaBounded 5000 do
        let eqType ← Meta.inferType eqProof
        let expectedEq ← Meta.mkAppM ``Eq #[lowered, candidate]
        let reverseEq ← Meta.mkAppM ``Eq #[candidate, lowered]
        let orientedProof ←
          if (Kernel.isDefEq env {} eqType expectedEq).toOption == some true then pure (some eqProof)
          else
            if (Kernel.isDefEq env {} eqType reverseEq).toOption == some true then
              some <$> Meta.mkAppM ``Eq.symm #[eqProof]
            else pure none
        if let some orientedProof := orientedProof then
          let eqIff ← Meta.mkAppM ``Iff.of_eq #[orientedProof]
          let mapping ← Meta.mkAppM ``Iff.trans #[tripleIff, eqIff]
          pure (some mapping)
        else pure none
    catch _ => pure none
  match mapping? with
  | none => pure false
  | some none => pure false
  | some (some mapping) =>
    let expected := mkApp2 (mkConst ``Iff) source candidate
    match Kernel.check env {} mapping with
    | .ok mappingType =>
      let valid := (Kernel.isDefEq env {} mappingType expected).toOption == some true
      pure valid
    | .error _ => pure false

def selectedCandidateMappingAllowed (requiresIffEvidence : Bool) (verifiedCandidates : Array Expr)
    (candidate : Expr) : Bool :=
  !requiresIffEvidence || verifiedCandidates.contains candidate
-- Exact nanoseconds per fixed-length unit. Calendar months and years
-- have no fixed scale and are deliberately excluded.
def timeScales : List (Name × Nat) :=
  [(`Std.Time.Nanosecond,1), (`Std.Time.Millisecond,1000000),
   (`Std.Time.Second,1000000000), (`Std.Time.Minute,60000000000),
   (`Std.Time.Hour,3600000000000), (`Std.Time.Day,86400000000000),
   (`Std.Time.Week,604800000000000)]

def timeOffset? (t : Expr) : Option (Name × Nat) :=
  timeScales.find? fun (n,_) => t.isConstOf (.str n "Offset")

def timeBinary (add : Bool) (l r out inst : Expr) (x y : String) : Except String String := do
  let some (left,s) := timeOffset? l | throw "unknown left unit"
  let some (_,t) := timeOffset? r | throw "unknown right unit"
  let some (_,u) := timeOffset? out | throw "unknown result unit"
  unless u == min s t && s % u == 0 && t % u == 0 do throw "inexact time conversion"
  let op := if add then "Add" else "Sub"
  if s == t then
    unless inst.isAppOfArity (if add then ``instHAdd else ``instHSub) 2 &&
        inst.appArg!.isConstOf (.str left ("inst" ++ op ++ "Offset")) do throw "custom offset operation"
  else
    -- The 42 heterogeneous instances for the seven standard units.
    -- Their Lean types determine the two operands and the result scale.
    let base := "instH" ++ op ++ "OffsetOffset"
    unless (List.range 42).any (fun i =>
        inst.isConstOf (.str `Std.Time (if i == 0 then base else base ++ "_" ++ toString i))) do
      throw "custom mixed-unit operation"
  let sign := if add then "+" else "-"
  return s!"(({x} * {s/u}) {sign} ({y} * {t/u}))"

-- Follow projections from a particular Field dictionary. Class names
-- alone do not identify operations in the presence of local instances.
def projectionPath (t d : Expr) (path : List Name) : Bool :=
  match path with
  | [] => d == mkFVar ⟨`bridgeFieldDict⟩
  | n :: ns => d.isAppOfArity n 2 && d.appFn!.appArg! == t && projectionPath t d.appArg! ns

inductive RingKind where
  | ring | commRing | commSemiring
  deriving BEq

def ringKind? (t : Expr) : Option (RingKind × Bool) := do
  let .fvar ⟨.str .anonymous tag⟩ := t | none
  match tag with
  | "bridgeCommRing" => return (.commRing,false)
  | "bridgeRing" => return (.ring,false)
  | "bridgeTrivialCommRing" => return (.commRing,true)
  | "bridgeTrivialRing" => return (.ring,true)
  | "bridgeCommSemiring" => return (.commSemiring,false)
  | "bridgeTrivialCommSemiring" => return (.commSemiring,true)
  | _ => none

def intModuleType (t : Expr) : Bool := t == mkFVar ⟨`bridgeIntModule⟩

def hasNestedIntModuleBinder (e : Expr) : Bool :=
  e.getUsedConstants.contains ``Lean.Grind.IntModule &&
    (e.find? fun node =>
      match node with
      | .forallE _ domain _ _ => domain.isAppOfArity `Lean.Grind.IntModule 1
      | _ => false).isSome

def intModulePath (t d : Expr) (path : List Name) : Bool :=
  match path with
  | [] => d == mkFVar ⟨`bridgeIntModuleDict⟩
  | n :: ns => d.isAppOfArity n 2 && d.appFn!.appArg! == t && intModulePath t d.appArg! ns

def hasIntModuleNsmulEqAssumption (e : Expr) : Bool :=
  e.getUsedConstants.contains ``HSMul.hSMul &&
    (e.find? fun node => Id.run do
      let .forallE _ domain _ _ := node.consumeMData | return false
      let domain := domain.consumeMData
      if !domain.isAppOfArity ``Eq 3 then return false
      let args := domain.getAppArgs
      let left := args[1]!.consumeMData
      let right := args[2]!.consumeMData
      if !left.isAppOfArity ``HSMul.hSMul 6 || !right.isAppOfArity ``HSMul.hSMul 6 then return false
      let l := left.getAppArgs
      let r := right.getAppArgs
      return l[0]!.isConstOf ``Nat && r[0]!.isConstOf ``Nat && l[0]! == r[0]! &&
        l[1]! == r[1]! && l[2]! == r[2]! && l[4]! == r[4]!).isSome

def containsIntModuleNsmul (e : Expr) : Bool :=
  e.getUsedConstants.contains ``HSMul.hSMul &&
    (e.find? fun node => Id.run do
      let node := node.consumeMData
      if !node.isAppOfArity ``HSMul.hSMul 6 then return false
      return node.getAppArgs[0]!.isConstOf ``Nat).isSome

def hasIntModuleNsmulSumAssumption (e : Expr) : Bool :=
  e.getUsedConstants.contains ``HAdd.hAdd &&
    (e.find? fun node => Id.run do
      let .forallE _ domain _ _ := node.consumeMData | return false
      let domain := domain.consumeMData
      if !domain.isAppOfArity ``Eq 3 then return false
      let args := domain.getAppArgs
      let isNsmulSum (term : Expr) : Bool := Id.run do
        let term := term.consumeMData
        if !term.isAppOfArity ``HAdd.hAdd 6 then return false
        let addArgs := term.getAppArgs
        return containsIntModuleNsmul addArgs[4]! && containsIntModuleNsmul addArgs[5]!
      return isNsmulSum args[1]! || isNsmulSum args[2]!).isSome

def intModuleBodies? (b : Expr) : Option Expr := do
  let t := mkFVar ⟨`bridgeIntModuleParameter⟩
  let .forallE _ cls rest _ := b.instantiate1 t | none
  guard (cls.isAppOfArity `Lean.Grind.IntModule 1 && cls.appArg! == t)
  let body := rest.instantiate1 (mkFVar ⟨`bridgeIntModuleDict⟩)
  guard (!hasNestedIntModuleBinder body)
  return body.replace fun x => if x == t then some (mkFVar ⟨`bridgeIntModule⟩) else none

namespace PointwiseLattice

private partial def canonicalPropFunctionComplete? (type complete : Expr) : Option Unit := do
  let type := type.consumeMData
  let complete := complete.consumeMData
  if type == mkSort .zero then
    guard (complete.isConstOf ``Std.Internal.Order.instCompleteLatticeProp)
    return ()
  let .forallE _ domain codomain _ := type | none
  guard (complete.isAppOfArity ``Lean.Order.instCompleteLatticePi 3)
  let completeArgs := complete.getAppArgs
  guard (completeArgs[0]!.consumeMData == domain.consumeMData)
  let family := completeArgs[1]!.consumeMData
  guard (family.isLambda && family.bindingDomain!.consumeMData == domain.consumeMData &&
    family.bindingBody!.consumeMData == codomain.consumeMData)
  let instances := completeArgs[2]!.consumeMData
  guard (instances.isLambda && instances.bindingDomain!.consumeMData == domain.consumeMData)
  canonicalPropFunctionComplete? codomain instances.bindingBody!

private def canonicalAssertionOrder? (type dictionary : Expr) : Option Unit := do
  guard (dictionary.isAppOfArity ``Lean.Order.CompleteLattice.toPartialOrder 2)
  let orderArgs := dictionary.getAppArgs
  guard (orderArgs[0]!.consumeMData == type.consumeMData)
  let assertionLattice := orderArgs[1]!.consumeMData
  guard (assertionLattice.isAppOfArity ``Std.WP.Assertion.toCompleteLattice 2)
  let assertionArgs := assertionLattice.getAppArgs
  guard (assertionArgs[0]!.consumeMData == type.consumeMData)
  let assertion := assertionArgs[1]!.consumeMData
  guard (assertion.isAppOfArity ``Std.WP.Assertion.mk 2)
  let assertionFields := assertion.getAppArgs
  guard (assertionFields[0]!.consumeMData == type.consumeMData)
  let complete := assertionFields[1]!.consumeMData
  canonicalPropFunctionComplete? type complete

private partial def lowerPropFunctionRelation? (type left right : Expr) : Option Expr := do
  if type.consumeMData == mkSort .zero then
    return mkAppN (mkConst ``Lean.Order.PartialOrder.rel [Level.succ .zero])
      #[mkSort .zero, mkConst ``Std.Internal.Order.instPartialOrderProp, left, right]
  let .forallE name domain codomain binderInfo := type.consumeMData | none
  let index := mkBVar 0
  let left := (left.liftLooseBVars 0 1).app index |>.headBeta
  let right := (right.liftLooseBVars 0 1).app index |>.headBeta
  let body ← lowerPropFunctionRelation? codomain left right
  return .forallE name domain body binderInfo

private def lowerCanonicalAssertionRelation? (type dictionary left right : Expr)
    (_levels : List Level) : Option Expr := do
  canonicalAssertionOrder? type dictionary
  lowerPropFunctionRelation? type left right

partial def lowerRelation? (type dictionary left right : Expr) (levels : List Level) : Option Expr := do
  let type := type.consumeMData
  let dictionary := dictionary.consumeMData
  if let some lowered := lowerCanonicalAssertionRelation? type dictionary left right levels then
    return lowered
  if (abstractCompleteOrderIndex? type dictionary).isSome then
    return mkAppN (mkConst ``Lean.Order.PartialOrder.rel levels) #[type, dictionary, left, right]
  if isProp type && dictionary.isConstOf ``Std.Internal.Order.instPartialOrderProp then
    return mkAppN (mkConst ``Lean.Order.PartialOrder.rel levels) #[type, dictionary, left, right]
  if let .forallE name domain codomain binderInfo := type.consumeMData then
    if dictionary.isAppOfArity ``Lean.Order.instOrderPi 3 then
      let args := dictionary.getAppArgs
      if args[0]!.consumeMData == domain.consumeMData then
        let index := mkBVar 0
        let pointwise := (args[2]!.liftLooseBVars 0 1).app index |>.headBeta
        let body ← lowerRelation? codomain pointwise
          (left.liftLooseBVars 0 1 |>.app index)
          (right.liftLooseBVars 0 1 |>.app index) levels
        return .forallE name domain body binderInfo
  if type.isAppOfArity ``Prod 2 && dictionary.isAppOfArity ``Lean.Order.instPartialOrderProd 4 then
    let typeArgs := type.getAppArgs
    let dictArgs := dictionary.getAppArgs
    let leftA ← productFst? type left
    let leftB ← productSnd? type left
    let rightA ← productFst? type right
    let rightB ← productSnd? type right
    let first ← lowerRelation? typeArgs[0]! dictArgs[2]! leftA rightA levels
    let second ← lowerRelation? typeArgs[1]! dictArgs[3]! leftB rightB levels
    return mkApp2 (mkConst ``And) first second
  none

def lowerRelationApp? (e : Expr) : Option Expr := do
  let e := e.consumeMData
  unless e.isAppOfArity ``Lean.Order.PartialOrder.rel 4 do none
  let args := e.getAppArgs
  lowerRelation? args[0]! args[1]! args[2]! args[3]! e.getAppFn.constLevels!

-- Expose predicate aliases only when their order dictionary reduces to Lean's built-in
-- pointwise Pi order. The rebuilt relation must remain definitionally equal to the source.
def normalizePointwiseRelations (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun node => do
    unless node.isAppOfArity ``Lean.Order.PartialOrder.rel 4 do
      return .done node
    let args := node.getAppArgs
    if let some pointwise := lowerCanonicalAssertionRelation?
        args[0]! args[1]! args[2]! args[3]! node.getAppFn.constLevels! then
      if ← Meta.isDefEq node pointwise then
        return .done pointwise
    -- A local CompleteLattice alias can unfold to the canonical Pi lattice
    -- without passing through Std.WP.Assertion. Rebuild only Prop-valued
    -- function relations, and require the original relation to be defeq to
    -- the pointwise implication before exposing the candidate.
    try
      let carrier ← Meta.whnf args[0]!
      if let some pointwise := lowerPropFunctionRelation? carrier args[2]! args[3]! then
        if ← Meta.isDefEq node pointwise then
          return .done pointwise
    catch _ => pure ()
    try
      let carrier ← Meta.whnf args[0]!
      let dictionary ← Meta.whnf args[1]!
      unless carrier.isForall && dictionary.isAppOfArity ``Lean.Order.instOrderPi 3 do
        return .done node
      unless carrier.bindingBody!.consumeMData == mkSort .zero do
        return .done node
      let orderArgs := dictionary.getAppArgs
      unless (← Meta.isDefEq orderArgs[0]! carrier.bindingDomain!) do
        return .done node
      let pointwiseOrder := orderArgs[2]!
      unless pointwiseOrder.isLambda &&
          pointwiseOrder.bindingDomain!.consumeMData == carrier.bindingDomain!.consumeMData &&
          pointwiseOrder.bindingBody!.consumeMData.isConstOf ``Std.Internal.Order.instPartialOrderProp do
        return .done node
      let candidate := mkAppN node.getAppFn #[carrier, dictionary, args[2]!, args[3]!]
      if ← Meta.isDefEq node candidate then
        return .done candidate
      else
        return .done node
    catch _ =>
      return .done node)

end PointwiseLattice

-- Reuse the field projection paths, stopping at the actual dictionary.
def fieldPath (t d : Expr) (path : List Name) : Bool := Id.run do
  let some (kind,_) := ringKind? t | return projectionPath t d path
  let `Lean.Grind.Field.toCommRing :: rest := path.reverse | return false
  if kind == .commRing then return projectionPath t d rest.reverse
  if kind == .commSemiring then
    let `Lean.Grind.CommRing.toCommSemiring :: tail := rest | return false
    return projectionPath t d tail.reverse
  match rest with
  | `Lean.Grind.CommRing.toRing :: tail => return projectionPath t d tail.reverse
  | `Lean.Grind.CommRing.toCommSemiring :: `Lean.Grind.CommSemiring.toSemiring :: tail =>
    return projectionPath t d (`Lean.Grind.Ring.toSemiring :: tail).reverse
  | _ => return false

-- Fin exposes the same modular casts through the Grind ring hierarchy.
def finCastPath (t d : Expr) (path : List Name) : Bool :=
  match path with
  | [] => d.isAppOfArity ``Lean.Grind.Fin.instCommRingFinOfNeZeroNat 2 && d.appFn!.appArg! == t.appArg!
  | n :: ns => d.isAppOfArity n 2 && d.appFn!.appArg! == t && finCastPath t d.appArg! ns

def semiringPath := [`Lean.Grind.CommSemiring.toSemiring, `Lean.Grind.CommRing.toCommSemiring,
  `Lean.Grind.Field.toCommRing]
def ringPath := [`Lean.Grind.CommRing.toRing, `Lean.Grind.Field.toCommRing]

-- Both orders must belong to this very field. The preorder proof in
-- OrderedRing is proof irrelevant, but the two dictionaries are data.
def orderedFieldBody? (t body : Expr) : Option Expr := do
  let le := mkFVar ⟨`bridgeLE⟩
  let lt := mkFVar ⟨`bridgeLT⟩
  let .forallE _ a b _ := body | none
  guard (a.isAppOfArity ``LE 1 && a.appArg! == t)
  let .forallE _ c d _ := b.instantiate1 le | none
  guard (c.isAppOfArity ``LT 1 && c.appArg! == t)
  let .forallE _ law e _ := d.instantiate1 lt | none
  guard (law.isAppOfArity `Std.LawfulOrderLT 3 && law.getAppArgs == #[t,lt,le])
  let .forallE _ linear f _ := e | none
  guard (linear.isAppOfArity `Std.IsLinearOrder 2 && linear.getAppArgs == #[t,le])
  let .forallE _ ring g _ := f | none
  guard (ring.isAppOfArity `Lean.Grind.OrderedRing 5)
  let args := ring.getAppArgs
  guard (args[0]! == t && fieldPath t args[1]! semiringPath && args[2]! == le && args[3]! == lt)
  return g.replace fun x => if x == t then some (mkFVar ⟨`bridgeOrderedField⟩) else none

def fieldZeroChar (t law : Expr) : Bool := Id.run do
  if law.isAppOfArity `Lean.Grind.NoNatZeroDivisors 2 then
    return law.appFn!.appArg! == t && fieldPath t law.appArg! (`Lean.Grind.Semiring.toNatModule :: semiringPath)
  if law.isAppOfArity `Lean.Grind.IsCharP 3 then
    let a := law.getAppArgs
    return a[0]! == t && fieldPath t a[1]! semiringPath &&
      a[2]! == mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Nat) (mkRawNatLit 0)
        (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 0))
  return false

-- Proof terms have at most one inhabitant. Preserve their proposition as a
-- guard and represent the proof value by the singleton HOL type.
def proofDomain (t : Expr) : Bool :=
  t.isAppOfArity ``Not 1 || t.isAppOfArity ``Membership.mem 5 ||
  match t with
  | .fvar ⟨.str (.num .anonymous _) "propParam"⟩ => true
  | _ => false

def propParamIndex? (e : Expr) : Option Nat :=
  match e with
  | .fvar ⟨.str (.num .anonymous i) "propParam"⟩ => some i
  | _ => none

private def categoryObjectIndex? (e : Expr) : Option Nat :=
  match e with
  | .fvar ⟨.str (.num .anonymous i) "bridgeCategoryObject"⟩ => some i
  | _ => none

private def categoryDictionaryIndex? (e : Expr) : Option Nat :=
  match e with
  | .fvar ⟨.str (.num .anonymous i) "bridgeCategoryDictionary"⟩ => some i
  | _ => none

private def categoryFVar (name : Name) : Expr := mkFVar ⟨name⟩

private def categoryOpenPi? (e : Expr) (name : Name) : Option (Expr × Expr) := do
  let .forallE _ domain body _ := e.consumeMData | none
  return (domain.consumeMData, (body.instantiate1 (categoryFVar name)).consumeMData)

private def categorySame (a b : Expr) : Bool :=
  a.consumeMData == b.consumeMData

private def categoryTypeSort (e : Expr) : Bool :=
  match e.consumeMData with
  | .sort .zero => false
  | .sort _ => true
  | _ => false

private def categoryAutoParamBody (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.getAutoParamTactic?.isSome then e.getAppArgs[0]!.consumeMData else e

private def categoryFamilyType (family object : Expr) : Bool := Id.run do
  let some (xDomain, afterX) := categoryOpenPi? family `bridgeCategoryShapeX0 | return false
  let x := categoryFVar `bridgeCategoryShapeX0
  let some (yDomain, result) := categoryOpenPi? afterX `bridgeCategoryShapeY0 | return false
  return categorySame xDomain object && categorySame yDomain object && categoryTypeSort result

private def categoryProjectionTailFor? (env : Environment) (className name : Name) : Option (Expr × Expr × Expr) := do
  let some projection := env.find? name | none
  let some (objectType, afterObject) := categoryOpenPi? projection.type `bridgeCategoryProjectionObject | none
  guard (categoryTypeSort objectType)
  let object := categoryFVar `bridgeCategoryProjectionObject
  let some (dictionaryType, tail) := categoryOpenPi? afterObject `bridgeCategoryProjectionDictionary | none
  guard (dictionaryType.isAppOfArity className 1 &&
    categorySame dictionaryType.appArg! object)
  return (object, categoryFVar `bridgeCategoryProjectionDictionary, tail)

private def categoryProjectionTail? (env : Environment) (name : Name) : Option (Expr × Expr × Expr) :=
  categoryProjectionTailFor? env `CategoryTheory.Category name

private def categoryNamedApp (e : Expr) (name : Name) (args : Array Expr) : Bool :=
  e.isAppOfArity name args.size &&
    (e.getAppArgs.zip args).all fun (actual, expected) => categorySame actual expected

private def categoryProjectionMetadataMatches (env : Environment) (name ctor : Name) (field : Nat) : Bool :=
  match env.getProjectionFnInfo? name with
  | some info => info.ctorName == ctor && info.numParams == 1 &&
      info.i == field && info.fromClass
  | none => false

private def categoryClassCtorMatches (env : Environment) (className ctorName : Name)
    (fieldCount : Nat) : Bool := Id.run do
  let some (.inductInfo cls) := env.find? className | return false
  if cls.isUnsafe || cls.numParams != 1 || cls.numIndices != 0 || cls.ctors != [ctorName] then
    return false
  let some (.ctorInfo ctor) := env.find? ctorName | return false
  return !ctor.isUnsafe && ctor.induct == className && ctor.cidx == 0 &&
    ctor.numParams == 1 && ctor.numFields == fieldCount

private def categoryToStructApp? (e object dictionary : Expr) : Option Expr := do
  let e := e.consumeMData
  guard (e.isAppOfArity `CategoryTheory.Category.toCategoryStruct 2)
  let args := e.getAppArgs
  guard (categorySame args[0]! object && categorySame args[1]! dictionary)
  return e

private def categoryToQuiverApp? (e object structDictionary : Expr) : Option Expr := do
  let e := e.consumeMData
  guard (e.isAppOfArity `CategoryTheory.CategoryStruct.toQuiver 2)
  let args := e.getAppArgs
  guard (categorySame args[0]! object && categorySame args[1]! structDictionary)
  return e

private def categoryQuiverHomFromStruct? (e object structDictionary x y : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if !e.isAppOfArity `Quiver.Hom 4 then return false
  let args := e.getAppArgs
  let some _ := categoryToQuiverApp? args[1]! object structDictionary | return false
  return categorySame args[0]! object && categorySame args[2]! x && categorySame args[3]! y

private def categoryStructDictionaryFromHom? (e object dictionary x y : Expr) : Option Expr := do
  let e := e.consumeMData
  guard (e.isAppOfArity `Quiver.Hom 4)
  let args := e.getAppArgs
  guard (categorySame args[0]! object && categorySame args[2]! x && categorySame args[3]! y)
  guard (args[1]!.isAppOfArity `CategoryTheory.CategoryStruct.toQuiver 2)
  let qArgs := args[1]!.getAppArgs
  let some structDictionary := categoryToStructApp? qArgs[1]! object dictionary | none
  guard (categorySame qArgs[0]! object)
  return structDictionary

private def categoryQuiverHomFromCategory? (e object dictionary x y : Expr) : Bool :=
  (categoryStructDictionaryFromHom? e object dictionary x y).isSome

private def categoryClassShape? (env : Environment) : CoreM Bool := do
  let className := `CategoryTheory.Category
  let some (.inductInfo cls) := env.find? className | return false
  if !(!cls.isUnsafe && !cls.isRec && cls.numParams == 1 && cls.numIndices == 0 && cls.ctors.length == 1) then return false
  let some ctorName := cls.ctors[0]? | return false
  if !(ctorName == `CategoryTheory.Category.mk) then return false
  let some (.ctorInfo ctor) := env.find? ctorName | return false
  if !(!ctor.isUnsafe && ctor.induct == className && ctor.cidx == 0 &&
    ctor.numParams == 1 && ctor.numFields == 6) then return false

  let some (objectType, classResult) := categoryOpenPi? cls.type `bridgeCategoryShapeClassObject | return false
  if !(categoryTypeSort objectType && categoryTypeSort classResult) then return false
  let some (ctorObjectType, afterObject) := categoryOpenPi? ctor.type `bridgeCategoryShapeCtorObject | return false
  let object := categoryFVar `bridgeCategoryShapeCtorObject
  if !(categoryTypeSort ctorObjectType && categorySame ctorObjectType objectType) then return false
  let some (homType, afterHom) := categoryOpenPi? afterObject `bridgeCategoryShapeHomField | return false
  if !(categoryFamilyType homType object) then return false
  let hom := categoryFVar `bridgeCategoryShapeHomField
  let some (idType, afterId) := categoryOpenPi? afterHom `bridgeCategoryShapeIdField | return false
  let some (idObjectType, idBody) := categoryOpenPi? idType `bridgeCategoryShapeIdObject | return false
  let idObject := categoryFVar `bridgeCategoryShapeIdObject
  if !(categorySame idObjectType object && categorySame idBody (mkApp2 hom idObject idObject)) then return false
  let id := categoryFVar `bridgeCategoryShapeIdField
  let some (compType, afterComp) := categoryOpenPi? afterId `bridgeCategoryShapeCompField | return false

  let some (compXType, compAfterX) := categoryOpenPi? compType `bridgeCategoryShapeCompX | return false
  let compX := categoryFVar `bridgeCategoryShapeCompX
  let some (compYType, compAfterY) := categoryOpenPi? compAfterX `bridgeCategoryShapeCompY | return false
  let compY := categoryFVar `bridgeCategoryShapeCompY
  let some (compZType, compAfterZ) := categoryOpenPi? compAfterY `bridgeCategoryShapeCompZ | return false
  let compZ := categoryFVar `bridgeCategoryShapeCompZ
  let some (compFType, compAfterF) := categoryOpenPi? compAfterZ `bridgeCategoryShapeCompF | return false
  let compF := categoryFVar `bridgeCategoryShapeCompF
  let some (compGType, compResult) := categoryOpenPi? compAfterF `bridgeCategoryShapeCompG | return false
  let compG := categoryFVar `bridgeCategoryShapeCompG
  if !(categorySame compXType object && categorySame compYType object && categorySame compZType object &&
    categorySame compFType (mkApp2 hom compX compY) &&
    categorySame compGType (mkApp2 hom compY compZ) &&
    categorySame compResult (mkApp2 hom compX compZ)) then return false
  let comp := categoryFVar `bridgeCategoryShapeCompField
  let some (idCompType, afterIdComp) := categoryOpenPi? afterComp `bridgeCategoryShapeIdCompField | return false

  let checkIdentityLaw (lawType : Expr) (right : Bool) : Bool := Id.run do
    let lawType := categoryAutoParamBody lawType
    let some (xType, afterX) := categoryOpenPi? lawType `bridgeCategoryShapeLawX | return false
    let x := categoryFVar `bridgeCategoryShapeLawX
    let some (yType, afterY) := categoryOpenPi? afterX `bridgeCategoryShapeLawY | return false
    let y := categoryFVar `bridgeCategoryShapeLawY
    let some (fType, result) := categoryOpenPi? afterY `bridgeCategoryShapeLawF | return false
    let f := categoryFVar `bridgeCategoryShapeLawF
    let result := categoryAutoParamBody result
    if !categorySame xType object || !categorySame yType object || !categorySame fType (mkApp2 hom x y) then
      return false
    if !(result.isAppOfArity ``Eq 3) then return false
    let args := result.getAppArgs
    let lhs := if right then mkAppN comp #[x, y, y, f, mkApp id y]
      else mkAppN comp #[x, x, y, mkApp id x, f]
    return categorySame args[0]! (mkApp2 hom x y) && categorySame args[1]! lhs &&
      categorySame args[2]! f

  if !(checkIdentityLaw idCompType false) then return false
  let some (compIdType, afterCompId) := categoryOpenPi? afterIdComp `bridgeCategoryShapeCompIdField | return false
  if !(checkIdentityLaw compIdType true) then return false
  let some (assocType, afterAssoc) := categoryOpenPi? afterCompId `bridgeCategoryShapeAssocField | return false
  let assocType := categoryAutoParamBody assocType
  let assoc := categoryFVar `bridgeCategoryShapeAssocField
  let some (wType, afterW) := categoryOpenPi? assocType `bridgeCategoryShapeAssocW | return false
  let w := categoryFVar `bridgeCategoryShapeAssocW
  let some (xType, afterX) := categoryOpenPi? afterW `bridgeCategoryShapeAssocX | return false
  let x := categoryFVar `bridgeCategoryShapeAssocX
  let some (yType, afterY) := categoryOpenPi? afterX `bridgeCategoryShapeAssocY | return false
  let y := categoryFVar `bridgeCategoryShapeAssocY
  let some (zType, afterZ) := categoryOpenPi? afterY `bridgeCategoryShapeAssocZ | return false
  let z := categoryFVar `bridgeCategoryShapeAssocZ
  let some (fType, afterF) := categoryOpenPi? afterZ `bridgeCategoryShapeAssocF | return false
  let f := categoryFVar `bridgeCategoryShapeAssocF
  let some (gType, afterG) := categoryOpenPi? afterF `bridgeCategoryShapeAssocG | return false
  let g := categoryFVar `bridgeCategoryShapeAssocG
  let some (hType, assocResult) := categoryOpenPi? afterG `bridgeCategoryShapeAssocH | return false
  let h := categoryFVar `bridgeCategoryShapeAssocH
  let assocResult := categoryAutoParamBody assocResult
  if !(categorySame wType object && categorySame xType object && categorySame yType object &&
    categorySame zType object && categorySame fType (mkApp2 hom w x) &&
    categorySame gType (mkApp2 hom x y) && categorySame hType (mkApp2 hom y z) &&
    assocResult.isAppOfArity ``Eq 3) then return false
  let assocArgs := assocResult.getAppArgs
  let lhs := mkAppN comp #[w, y, z, mkAppN comp #[w, x, y, f, g], h]
  let rhs := mkAppN comp #[w, x, z, f, mkAppN comp #[x, y, z, g, h]]
  if !(categorySame assocArgs[0]! (mkApp2 hom w z) &&
    categorySame assocArgs[1]! lhs && categorySame assocArgs[2]! rhs) then return false
  let projectionMatches (name : Name) (fieldIndex : Nat) : Bool :=
    match env.getProjectionFnInfo? name with
    | some info => info.ctorName == ctorName && info.numParams == 1 &&
        info.i == fieldIndex && info.fromClass
    | none => false
  if !(projectionMatches `CategoryTheory.Category.Hom 0 &&
      projectionMatches `CategoryTheory.Category.id 1 &&
      projectionMatches `CategoryTheory.Category.comp 2 &&
      projectionMatches `CategoryTheory.Category.id_comp 3 &&
      projectionMatches `CategoryTheory.Category.comp_id 4 &&
      projectionMatches `CategoryTheory.Category.assoc 5) then return false
  let .const resultName _ := afterAssoc.getAppFn | return false
  return resultName == className && afterAssoc.getAppNumArgs == 1 && afterAssoc.appArg! == object

private def categoryProjectionTypeShape (env : Environment) : CoreM Bool := do
  let homName := `CategoryTheory.Category.Hom
  let idName := `CategoryTheory.Category.id
  let compName := `CategoryTheory.Category.comp
  let some (object, dictionary, homType) := categoryProjectionTail? env homName | return false
  if !(categoryFamilyType homType object) then return false
  let some (_, _, idType) := categoryProjectionTail? env idName | return false
  let some (xDomain, idResult) := categoryOpenPi? idType `bridgeCategoryProjectionIdObject | return false
  let x := categoryFVar `bridgeCategoryProjectionIdObject
  if !(categorySame xDomain object && categoryNamedApp idResult homName #[object,dictionary,x,x]) then return false

  let some (_, _, compType) := categoryProjectionTail? env compName | return false
  let some (xDomain, afterX) := categoryOpenPi? compType `bridgeCategoryProjectionCompX | return false
  let x := categoryFVar `bridgeCategoryProjectionCompX
  let some (yDomain, afterY) := categoryOpenPi? afterX `bridgeCategoryProjectionCompY | return false
  let y := categoryFVar `bridgeCategoryProjectionCompY
  let some (zDomain, afterZ) := categoryOpenPi? afterY `bridgeCategoryProjectionCompZ | return false
  let z := categoryFVar `bridgeCategoryProjectionCompZ
  let some (fDomain, afterF) := categoryOpenPi? afterZ `bridgeCategoryProjectionCompF | return false
  let f := categoryFVar `bridgeCategoryProjectionCompF
  let some (gDomain, compResult) := categoryOpenPi? afterF `bridgeCategoryProjectionCompG | return false
  let g := categoryFVar `bridgeCategoryProjectionCompG
  if !(categorySame xDomain object && categorySame yDomain object && categorySame zDomain object &&
    categoryNamedApp fDomain homName #[object,dictionary,x,y] &&
    categoryNamedApp gDomain homName #[object,dictionary,y,z] &&
    categoryNamedApp compResult homName #[object,dictionary,x,z]) then return false

  let checkIdentityLaw (name : Name) (right : Bool) : CoreM Bool := do
    let some (_, _, lawType) := categoryProjectionTail? env name | return false
    let lawType := categoryAutoParamBody lawType
    let some (xDomain, afterX) := categoryOpenPi? lawType `bridgeCategoryProjectionLawX | return false
    let x := categoryFVar `bridgeCategoryProjectionLawX
    let some (yDomain, afterY) := categoryOpenPi? afterX `bridgeCategoryProjectionLawY | return false
    let y := categoryFVar `bridgeCategoryProjectionLawY
    let some (fDomain, result) := categoryOpenPi? afterY `bridgeCategoryProjectionLawF | return false
    let f := categoryFVar `bridgeCategoryProjectionLawF
    let result := categoryAutoParamBody result
    if !(categorySame xDomain object && categorySame yDomain object &&
      categoryNamedApp fDomain homName #[object,dictionary,x,y] && result.isAppOfArity ``Eq 3) then return false
    let args := result.getAppArgs
    if !(categoryNamedApp args[0]! homName #[object,dictionary,x,y] &&
      args[1]!.isAppOfArity compName 7 && categorySame args[2]! f) then return false
    let c := args[1]!.getAppArgs
    if right then
      return categorySame c[0]! object && categorySame c[1]! dictionary &&
        categorySame c[2]! x && categorySame c[3]! y && categorySame c[4]! y &&
        categorySame c[5]! f && categoryNamedApp c[6]! idName #[object,dictionary,y]
    return categorySame c[0]! object && categorySame c[1]! dictionary &&
      categorySame c[2]! x && categorySame c[3]! x && categorySame c[4]! y &&
      categoryNamedApp c[5]! idName #[object,dictionary,x] && categorySame c[6]! f

  if !(← checkIdentityLaw `CategoryTheory.Category.id_comp false) then return false
  if !(← checkIdentityLaw `CategoryTheory.Category.comp_id true) then return false
  let some (_, _, assocType) := categoryProjectionTail? env `CategoryTheory.Category.assoc | return false
  let assocType := categoryAutoParamBody assocType
  let some (wDomain, afterW) := categoryOpenPi? assocType `bridgeCategoryProjectionAssocW | return false
  let w := categoryFVar `bridgeCategoryProjectionAssocW
  let some (xDomain, afterX) := categoryOpenPi? afterW `bridgeCategoryProjectionAssocX | return false
  let x := categoryFVar `bridgeCategoryProjectionAssocX
  let some (yDomain, afterY) := categoryOpenPi? afterX `bridgeCategoryProjectionAssocY | return false
  let y := categoryFVar `bridgeCategoryProjectionAssocY
  let some (zDomain, afterZ) := categoryOpenPi? afterY `bridgeCategoryProjectionAssocZ | return false
  let z := categoryFVar `bridgeCategoryProjectionAssocZ
  let some (fDomain, afterF) := categoryOpenPi? afterZ `bridgeCategoryProjectionAssocF | return false
  let f := categoryFVar `bridgeCategoryProjectionAssocF
  let some (gDomain, afterG) := categoryOpenPi? afterF `bridgeCategoryProjectionAssocG | return false
  let g := categoryFVar `bridgeCategoryProjectionAssocG
  let some (hDomain, result) := categoryOpenPi? afterG `bridgeCategoryProjectionAssocH | return false
  let h := categoryFVar `bridgeCategoryProjectionAssocH
  let result := categoryAutoParamBody result
  if !(categorySame wDomain object && categorySame xDomain object &&
    categorySame yDomain object && categorySame zDomain object &&
    categoryNamedApp fDomain homName #[object,dictionary,w,x] &&
    categoryNamedApp gDomain homName #[object,dictionary,x,y] &&
    categoryNamedApp hDomain homName #[object,dictionary,y,z] && result.isAppOfArity ``Eq 3) then return false
  let args := result.getAppArgs
  if !(categoryNamedApp args[0]! homName #[object,dictionary,w,z] &&
    args[1]!.isAppOfArity compName 7 && args[2]!.isAppOfArity compName 7) then return false
  let left := args[1]!.getAppArgs
  let leftInner := left[5]!
  let right := args[2]!.getAppArgs
  let rightInner := right[6]!
  if !(categorySame left[0]! object && categorySame left[1]! dictionary &&
    categorySame left[2]! w && categorySame left[3]! y && categorySame left[4]! z &&
    leftInner.isAppOfArity compName 7 && categorySame left[6]! h &&
    categorySame right[0]! object && categorySame right[1]! dictionary &&
    categorySame right[2]! w && categorySame right[3]! x && categorySame right[4]! z &&
    categorySame right[5]! f && rightInner.isAppOfArity compName 7) then return false
  let leftInnerArgs := leftInner.getAppArgs
  let rightInnerArgs := rightInner.getAppArgs
  return categorySame leftInnerArgs[0]! object && categorySame leftInnerArgs[1]! dictionary &&
    categorySame leftInnerArgs[2]! w && categorySame leftInnerArgs[3]! x &&
    categorySame leftInnerArgs[4]! y && categorySame leftInnerArgs[5]! f &&
    categorySame leftInnerArgs[6]! g && categorySame rightInnerArgs[0]! object &&
    categorySame rightInnerArgs[1]! dictionary && categorySame rightInnerArgs[2]! x &&
    categorySame rightInnerArgs[3]! y && categorySame rightInnerArgs[4]! z &&
    categorySame rightInnerArgs[5]! g && categorySame rightInnerArgs[6]! h

private def categoryInheritedShape? (env : Environment) : CoreM Bool := do
  let quiverName := `Quiver
  let quiverCtor := `Quiver.mk
  let structName := `CategoryTheory.CategoryStruct
  let structCtor := `CategoryTheory.CategoryStruct.mk
  let categoryName := `CategoryTheory.Category
  let categoryCtor := `CategoryTheory.Category.mk
  if !(categoryClassCtorMatches env quiverName quiverCtor 1 &&
      categoryClassCtorMatches env structName structCtor 3 &&
      categoryClassCtorMatches env categoryName categoryCtor 3) then return false
  if !(categoryProjectionMetadataMatches env `Quiver.Hom quiverCtor 0 &&
      categoryProjectionMetadataMatches env `CategoryTheory.CategoryStruct.toQuiver structCtor 0 &&
      categoryProjectionMetadataMatches env `CategoryTheory.CategoryStruct.id structCtor 1 &&
      categoryProjectionMetadataMatches env `CategoryTheory.CategoryStruct.comp structCtor 2 &&
      categoryProjectionMetadataMatches env `CategoryTheory.Category.toCategoryStruct categoryCtor 0 &&
      categoryProjectionMetadataMatches env `CategoryTheory.Category.id_comp categoryCtor 1 &&
      categoryProjectionMetadataMatches env `CategoryTheory.Category.comp_id categoryCtor 2) then return false

  let some (object, quiverDict, quiverHom) :=
      categoryProjectionTailFor? env quiverName `Quiver.Hom | return false
  if !(categoryFamilyType quiverHom object) then return false
  let some (structObject, _, structParent) :=
      categoryProjectionTailFor? env structName `CategoryTheory.CategoryStruct.toQuiver | return false
  if !(categorySame structObject object && categoryNamedApp structParent quiverName #[object]) then return false
  let some (categoryObject, _, categoryParent) :=
      categoryProjectionTailFor? env categoryName `CategoryTheory.Category.toCategoryStruct | return false
  if !(categorySame categoryObject object && categoryNamedApp categoryParent structName #[object]) then return false

  let some (_, structDict, structIdType) :=
      categoryProjectionTailFor? env structName `CategoryTheory.CategoryStruct.id | return false
  let some (idObjectType, idBody) := categoryOpenPi? structIdType `bridgeCategoryInheritedIdObject | return false
  let idObject := categoryFVar `bridgeCategoryInheritedIdObject
  if !(categorySame idObjectType object &&
      categoryQuiverHomFromStruct? idBody object structDict idObject idObject) then return false

  let some (_, _, structCompType) :=
      categoryProjectionTailFor? env structName `CategoryTheory.CategoryStruct.comp | return false
  let some (xType, afterX) := categoryOpenPi? structCompType `bridgeCategoryInheritedCompX | return false
  let x := categoryFVar `bridgeCategoryInheritedCompX
  let some (yType, afterY) := categoryOpenPi? afterX `bridgeCategoryInheritedCompY | return false
  let y := categoryFVar `bridgeCategoryInheritedCompY
  let some (zType, afterZ) := categoryOpenPi? afterY `bridgeCategoryInheritedCompZ | return false
  let z := categoryFVar `bridgeCategoryInheritedCompZ
  let some (fType, afterF) := categoryOpenPi? afterZ `bridgeCategoryInheritedCompF | return false
  let f := categoryFVar `bridgeCategoryInheritedCompF
  let some (gType, compResult) := categoryOpenPi? afterF `bridgeCategoryInheritedCompG | return false
  let g := categoryFVar `bridgeCategoryInheritedCompG
  if !(categorySame xType object && categorySame yType object && categorySame zType object &&
      categoryQuiverHomFromStruct? fType object structDict x y &&
      categoryQuiverHomFromStruct? gType object structDict y z &&
      categoryQuiverHomFromStruct? compResult object structDict x z) then return false

  let checkInheritedIdentity (lawName : Name) (right : Bool) : CoreM Bool := do
    let some (lawObject, dictionary, lawType) := categoryProjectionTailFor? env categoryName lawName | return false
    let lawType := categoryAutoParamBody lawType
    let some (xType, afterX) := categoryOpenPi? lawType `bridgeCategoryInheritedLawX | return false
    let x := categoryFVar `bridgeCategoryInheritedLawX
    let some (yType, afterY) := categoryOpenPi? afterX `bridgeCategoryInheritedLawY | return false
    let y := categoryFVar `bridgeCategoryInheritedLawY
    let some (fType, result) := categoryOpenPi? afterY `bridgeCategoryInheritedLawF | return false
    let f := categoryFVar `bridgeCategoryInheritedLawF
    let result := categoryAutoParamBody result
    if !(categorySame lawObject object && categorySame xType object && categorySame yType object &&
        categoryQuiverHomFromCategory? fType object dictionary x y && result.isAppOfArity ``Eq 3) then
      return false
    let args := result.getAppArgs
    if !(categoryQuiverHomFromCategory? args[0]! object dictionary x y &&
        args[1]!.isAppOfArity `CategoryTheory.CategoryStruct.comp 7 && categorySame args[2]! f) then
      return false
    let compArgs := args[1]!.getAppArgs
    let some structDictionary := categoryStructDictionaryFromHom? fType object dictionary x y | return false
    let idArg := if right then compArgs[6]! else compArgs[5]!
    if !idArg.isAppOfArity `CategoryTheory.CategoryStruct.id 3 then return false
    let idArgs := idArg.getAppArgs
    if !(categorySame idArgs[0]! object && categorySame idArgs[1]! structDictionary &&
        categorySame idArgs[2]! (if right then y else x)) then return false
    return categorySame compArgs[0]! object && categorySame compArgs[1]! structDictionary &&
      categorySame compArgs[2]! x && categorySame compArgs[3]! (if right then y else x) &&
      categorySame compArgs[4]! y && categorySame (if right then compArgs[5]! else compArgs[6]!) f

  if !(← checkInheritedIdentity `CategoryTheory.Category.id_comp false) then return false
  if !(← checkInheritedIdentity `CategoryTheory.Category.comp_id true) then return false
  return true

private def categoryInstanceFromStruct? (structDictionary : Expr) : Option (Nat × Expr × Expr) := do
  let structDictionary := structDictionary.consumeMData
  guard (structDictionary.isAppOfArity `CategoryTheory.Category.toCategoryStruct 2)
  let args := structDictionary.getAppArgs
  let i ← categoryObjectIndex? args[0]!
  guard (categoryDictionaryIndex? args[1]! == some i)
  return (i, args[0]!, args[1]!)

private def categoryProjection? (e : Expr) (field : Name) (arity : Nat) : Option (Nat × Array Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity field arity then
    let args := e.getAppArgs
    let i ← categoryObjectIndex? args[0]!
    guard (categoryDictionaryIndex? args[1]! == some i)
    return (i,args)
  if field == `CategoryTheory.Category.id && e.isAppOfArity `CategoryTheory.CategoryStruct.id 3 then
    let args := e.getAppArgs
    let some structDictionary := categoryInstanceFromStruct? args[1]! | none
    guard (categorySame args[0]! structDictionary.2.1)
    return (structDictionary.1, #[structDictionary.2.1, structDictionary.2.2, args[2]!])
  if field == `CategoryTheory.Category.comp && e.isAppOfArity `CategoryTheory.CategoryStruct.comp 7 then
    let args := e.getAppArgs
    let some structDictionary := categoryInstanceFromStruct? args[1]! | none
    guard (categorySame args[0]! structDictionary.2.1)
    return (structDictionary.1, #[structDictionary.2.1, structDictionary.2.2,
      args[2]!, args[3]!, args[4]!, args[5]!, args[6]!])
  none

private def categoryHomParts? (e : Expr) : Option (Nat × Expr × Expr) := do
  if let some (i,args) := categoryProjection? e `CategoryTheory.Category.Hom 4 then
    return (i,args[2]!,args[3]!)
  let e := e.consumeMData
  guard (e.isAppOfArity `Quiver.Hom 4)
  let args := e.getAppArgs
  guard (args[1]!.isAppOfArity `CategoryTheory.CategoryStruct.toQuiver 2)
  let quiverArgs := args[1]!.getAppArgs
  let some structDictionary := categoryInstanceFromStruct? quiverArgs[1]! | none
  guard (categorySame args[0]! structDictionary.2.1 &&
    categorySame quiverArgs[0]! structDictionary.2.1)
  return (structDictionary.1,args[2]!,args[3]!)

private def categoryObjKind (i : Nat) : String := s!"'catObj{i}::type"

private def categoryPayloadKind (i : Nat) : String := s!"'catHom{i}::type"

private def categoryHomKind (i : Nat) : String :=
  s!"({categoryObjKind i} \\<times> ({categoryObjKind i} \\<times> {categoryPayloadKind i}))"

private def categoryHomSet (i : Nat) (x y : String) : String :=
  s!"bridge_category_hom{i} {x} {y}"

private def categoryPayload (f : String) : String := s!"(snd (snd {f}))"

private def categorySource (f : String) : String := s!"(fst {f})"

private def categoryTarget (f : String) : String := s!"(fst (snd {f}))"

private def categoryMorphism (x y payload : String) : String := s!"({x}, ({y}, {payload}))"

private def categoryUsesDirectOperation (body : Expr) (i : Nat) : Bool :=
  (body.find? fun e => match e.getAppFn.constName? with
    | some name =>
      if ![`CategoryTheory.Category.Hom, `CategoryTheory.Category.id,
          `CategoryTheory.Category.comp, `CategoryTheory.Category.assoc].contains name then
        false
      else
        let args := e.getAppArgs
        args.size >= 2 && categoryDictionaryIndex? args[1]! == some i
    | none => false).isSome

private def categoryClassAssumption (i : Nat) (includeAssoc : Bool) : String := Id.run do
  let o := categoryObjKind i
  let m := categoryPayloadKind i
  let hom := fun x y => categoryHomSet i x y
  let id := s!"bridge_category_id{i}"
  let comp := s!"bridge_category_comp{i}"
  let idClosed := s!"(\\<forall>x::{o}. {id} x \\<in> {hom "x" "x"})"
  let compClosed := s!"(\\<forall>x y z::{o}. \\<forall>f g::{m}. f \\<in> {hom "x" "y"} \\<longrightarrow> g \\<in> {hom "y" "z"} \\<longrightarrow> {comp} x y z f g \\<in> {hom "x" "z"})"
  let idLeft := s!"(\\<forall>x y::{o}. \\<forall>f::{m}. f \\<in> {hom "x" "y"} \\<longrightarrow> {comp} x x y ({id} x) f = f)"
  let idRight := s!"(\\<forall>x y::{o}. \\<forall>f::{m}. f \\<in> {hom "x" "y"} \\<longrightarrow> {comp} x y y f ({id} y) = f)"
  let base := s!"({idClosed} \\<and> {compClosed} \\<and> {idLeft} \\<and> {idRight})"
  if includeAssoc then
    let assoc := s!"(\\<forall>w x y z::{o}. \\<forall>f g h::{m}. f \\<in> {hom "w" "x"} \\<longrightarrow> g \\<in> {hom "x" "y"} \\<longrightarrow> h \\<in> {hom "y" "z"} \\<longrightarrow> {comp} w y z ({comp} w x y f g) h = {comp} w x z f ({comp} x y z g h))"
    return s!"({base} \\<and> {assoc})"
  return base
private def categoryBodies? (body : Expr) (startIndex : Nat) : Option (Array Nat × Expr × Nat) := do
  let mut current := body
  let mut objects : Array (Nat × Expr) := #[]
  let mut categories : Array Nat := #[]
  let mut binders : Array (Option Nat) := #[]
  let mut consumed := 0
  repeat
    let .forallE _ domain rest _ := current.consumeMData | break
    if categoryTypeSort domain then
      let index := startIndex + consumed
      let objectTag := categoryFVar (.str (.num .anonymous index) "bridgeCategoryObject")
      objects := objects.push (index, objectTag)
      binders := binders.push (some index)
      current := rest.instantiate1 objectTag
      consumed := consumed + 1
      continue
    if current.isForall then
      let .forallE _ classType rest _ := current.consumeMData | break
      if classType.isAppOfArity `CategoryTheory.Category 1 then
        let object := classType.appArg!
        let index? := match categoryObjectIndex? object with
          | some index => some index
          | none => match object with
            | .bvar depth =>
              if depth < consumed then
                match binders[consumed - depth - 1]? with
                | some (some index) => some index
                | _ => none
              else none
            | _ => (objects.find? fun (_, tag) => categorySame tag object).map (·.1)
        let some index := index? | break
        if categories.contains index then break
        let dictionaryTag := categoryFVar (.str (.num .anonymous index) "bridgeCategoryDictionary")
        categories := categories.push index
        binders := binders.push none
        current := rest.instantiate1 dictionaryTag
        consumed := consumed + 1
        continue
    break
  guard (!categories.isEmpty && categories.size == objects.size)
  return (categories, current, consumed)

private def stripCategoryBinderIntroductions : Nat → List String → Option (List String)
  | 0, rules => some rules
  | count + 1, step :: rest =>
      if step == "rule allI" || step == "rule impI" then
        stripCategoryBinderIntroductions count rest
      else none
  | _, [] => none

partial def ty (e : Expr) : Except String String := do
  if let some (i,_,_) := categoryHomParts? e then return categoryHomKind i
  if let some i := categoryObjectIndex? e then return categoryObjKind i
  if let some i := abstractCompleteTypeIndex? e then
    return s!"'a{i}::complete_lattice"
  if intModuleType e then return "'a::ab_group_add"
  if let some (kind,trivial) := ringKind? e then
    if trivial then return "unit"
    return match kind with
      | .ring => "'r::ring_1"
      | .commRing => "'r::comm_ring_1"
      | .commSemiring => "'r::comm_semiring_1"
  if e == mkFVar ⟨`bridgeOrderedField⟩ then return "'f::linordered_field"
  if e == mkFVar ⟨`bridgeField⟩ then return "'f::field"
  if e == mkFVar ⟨`bridgeFieldZero⟩ then return "'f::field_char_0"
  if let .fvar ⟨.str (.num .anonymous arity) "finFiber"⟩ := e.getAppFn then
    if e.getAppNumArgs == arity then return "'fiber"
  if e.isAppOfArity ``Sum 2 then
    return s!"({← ty e.appFn!.appArg!} + {← ty e.appArg!})"
  if e.isAppOfArity ``Prod 2 then
    return s!"({← ty e.appFn!.appArg!} \\<times> {← ty e.appArg!})"
  if let .fvar ⟨.str (.num .anonymous i) kind⟩ := e then
    if kind == "datatype" || kind == "validatedDatatype" then return s!"bridge_data{i}"
  if let .forallE _ a b _ := e then
    unless b.hasLooseBVars do return s!"({← ty a} \\<Rightarrow> {← ty b})"
  if (propParamIndex? e).isSome then return "unit"
  if e.isConstOf ``Unit || e.isConstOf ``PUnit then return "unit"
  if e.isAppOfArity ``Id 1 then return ← ty e.appArg!
  if e.consumeMData == mkSort .zero then return "bool"
  if e.isConstOf ``Nat then return "nat"
  if e.isConstOf `Lean.Grind.CommRing.Var then return "nat"
  if e.isConstOf `Lean.Grind.CommRing.Power then return "(nat \\<times> nat)"
  if e.isConstOf `Lean.Grind.CommRing.Mon then return "((nat \\<times> nat) list)"
  if e.isConstOf ``Int then return "int"
  if (timeOffset? e).isSome then return "int"
  if e.isConstOf ``Rat then return "rat"
  if e.isConstOf ``Ordering then return "bridge_order"
  if e.isConstOf ``Bool then return "bool"
  if e.isConstOf ``Char then return "nat"
  if e.isConstOf ``String then return "(nat list)"
  if e.isAppOfArity ``List 1 || e.isAppOfArity ``Array 1 then return s!"({← ty e.appArg!} list)"
  if e.isAppOfArity ``Option 1 then return s!"({← ty e.appArg!} option)"
  throw s!"unsupported type {e}"

-- Unicode scalar values exclude surrogates and values above U+10FFFF.
def scalarSet := "{c::nat. c < 55296 \\<or> (57344 \\<le> c \\<and> c < 1114112)}"

-- Fresh free variables replace Lean type binders during translation only.
-- A HOL set can be empty even though the surrounding HOL type is inhabited.
partial def carrier? (a : Expr) : Option (String × String) := do
  if let some i := categoryObjectIndex? a then
    return ("UNIV", categoryObjKind i)
  if let some (i,_,_) := categoryHomParts? a then
    return ("UNIV", categoryHomKind i)
  if let some i := abstractCompleteTypeIndex? a then
    return ("UNIV", s!"'a{i}::complete_lattice")
  if intModuleType a then return ("UNIV", "'a::ab_group_add")
  if let .fvar ⟨.str (.num .anonymous i) "validatedDatatype"⟩ := a then
    return ("{" ++ s!"x::bridge_data{i}. bridge_data_valid{i} x" ++ "}", s!"bridge_data{i}")
  if a.isConstOf ``Char then return (scalarSet, "nat")
  if a.isConstOf ``String then return ("(lists " ++ scalarSet ++ ")", "(nat list)")
  if a.isAppOfArity ``Option 1 then
    let (d,t) ← carrier? a.appArg!
    return (s!"(insert None (image Some {d}))", s!"({t} option)")
  if a.isAppOfArity ``List 1 || a.isAppOfArity ``Array 1 then
    let (d,t) ← carrier? a.appArg!
    return (s!"(lists {d})", s!"({t} list)")
  if let .forallE _ src dst _ := a then
    guard (!dst.hasLooseBVars && (a.hasFVar ||
      (a.find? fun t => t.isConstOf ``String || t.isConstOf ``Char).isSome))
    let domain := fun e =>
      match propParamIndex? e with
      | some i => some ("(if x" ++ toString i ++ " then UNIV else {})", "unit")
      | none => carrier? e <|> ((ty e).toOption.map fun t => ("UNIV",t))
    let (d,s) ← domain src
    let (r,t) ← domain dst
    -- Canonical extensions make HOL function equality independent of values
    -- outside the Lean domain, including when the domain is empty.
    let set := "({f. (\\<forall>z. if z \\<in> " ++ d ++ " then f z \\<in> " ++ r ++
      " else f z = undefined)})"
    return (set, s!"({s} \\<Rightarrow> {t})")
  let .fvar ⟨.num .anonymous i⟩ := a | none
  return (s!"A{i}", s!"'a{i}")

partial def hasSupportedCompleteLattice (type dictionary : Expr) : Bool := Id.run do
  let type := type.consumeMData
  let dictionary := dictionary.consumeMData
  if (abstractCompletePairIndex? type dictionary).isSome then return true
  if type == .sort .zero && dictionary.isConstOf ``Std.Internal.Order.instCompleteLatticeProp then
    return true
  if type.isConstOf ``Unit && dictionary.isConstOf ``Lean.Order.instCompleteLatticeUnit then
    return true
  if let some (α, β, leftDictionary, rightDictionary) :=
      Bridge.PointwiseLattice.productParts? type dictionary then
    return hasSupportedCompleteLattice α leftDictionary &&
      hasSupportedCompleteLattice β rightDictionary
  if let some (_, _, codomain, _, pointwise) := Bridge.PointwiseLattice.piParts? type dictionary then
    let .lam _ _ childDictionary _ := pointwise.consumeMData | return false
    if codomain.hasLooseBVars || childDictionary.hasLooseBVars then return false
    return hasSupportedCompleteLattice codomain childDictionary
  return false

-- A Vector is represented by its elements, with both its length index and
-- any abstract element carrier enforced at the quantifier.
def vectorGuard (elem : Expr) (x n : String) : Except String (String × String) := do
  if let some (domain,t) := carrier? elem then
    return (s!"({t} list)", s!"({x} \\<in> lists {domain} \\<and> length {x} = {n})")
  return (s!"({← ty elem} list)", s!"length {x} = {n}")

-- BitVec and Fin values use their bounded natural representative. The
-- doubled-value sign test also gives zero the correct meaning at width zero.
def signedBits (w x : String) : String :=
  s!"(let u = ({x}::nat); m = (2 ^ {w}::nat) in if 2 * u < m then int u else int u - int m)"

def bitsOfInt (w x : String) : String :=
  s!"(nat ({x} mod (2 ^ {w}::int)))"

def bitAt (x i : String) : String :=
  s!"(({x} div (2 ^ {i})) mod 2 = (1::nat))"

-- Store machine integers as their bit patterns. The width marker is
-- specialized consistently across the entire proposition before HOL replay.
def platformWidth := "bridge_platform_bits"
def machineWidth? (name : Name) : Option (String × Bool) :=
  match name with
  | ``UInt8 => some ("8",false)
  | ``UInt16 => some ("16",false)
  | ``UInt32 => some ("32",false)
  | ``UInt64 => some ("64",false)
  | ``Int8 => some ("8",true)
  | ``Int16 => some ("16",true)
  | ``Int32 => some ("32",true)
  | ``Int64 => some ("64",true)
  | ``ISize => some (platformWidth,true)
  | ``USize => some (platformWidth,false)
  | _ => none

def machineType? (e : Expr) := e.constName?.bind machineWidth?

private def literalNatValue? (e : Expr) : Option Nat :=
  if let some value := e.rawNatLit? then some value
  else if e.isAppOfArity ``OfNat.ofNat 3 then do
    let #[type, value, inst] := e.getAppArgs | none
    guard (type.consumeMData.isConstOf ``Nat)
    guard (inst == mkApp (mkConst ``instOfNatNat) value)
    value.rawNatLit?
  else none

def standardMinMaxOperator? (fn inst t : Expr) : Option String := do
  let op ← if fn.isConstOf ``Min.min then pure "min"
    else if fn.isConstOf ``Max.max then pure "max"
    else none
  if t.isAppOfArity ``BitVec 1 then
    let instanceName := if op == "min" then ``BitVec.instMin else ``BitVec.instMax
    guard (inst.isAppOfArity instanceName 1 && inst.appArg! == t.appArg!)
    return op
  guard (machineType? t).isSome
  let instanceName := Name.mkSimple ((if op == "min" then "instMin" else "instMax") ++ t.constName!.toString)
  guard (inst.isConstOf instanceName)
  return op

def minMaxCommutativityOperator? (e : Expr) : Option String := Id.run do
  let .forallE _ firstDomain firstBody _ := e.consumeMData | return none
  let .forallE _ secondDomain body _ := firstBody.consumeMData | return none
  let firstDomain := firstDomain.consumeMData
  let secondDomain := secondDomain.consumeMData
  unless firstDomain == secondDomain do return none
  if let .forallE .. := body.consumeMData then return none
  let type := firstDomain
  if type.isAppOfArity ``BitVec 1 then
    unless (literalNatValue? type.appArg!).isSome do return none
  else unless (machineType? type).isSome do return none
  let body := body.consumeMData
  unless body.isAppOfArity ``Eq 3 do return none
  let #[eqType,left,right] := body.getAppArgs | return none
  unless eqType.consumeMData == type do return none
  unless left.isAppOfArity ``Min.min 4 || left.isAppOfArity ``Max.max 4 do return none
  let fn := if left.isAppOfArity ``Min.min 4 then ``Min.min else ``Max.max
  unless right.isAppOfArity fn 4 do return none
  let leftArgs := left.getAppArgs
  let rightArgs := right.getAppArgs
  unless leftArgs[2]!.isBVar && leftArgs[2]!.bvarIdx! == 1 &&
      leftArgs[3]!.isBVar && leftArgs[3]!.bvarIdx! == 0 do return none
  unless leftArgs[0]! == type && rightArgs[0]! == type && leftArgs[1]! == rightArgs[1]! &&
      leftArgs[2]! == rightArgs[3]! && leftArgs[3]! == rightArgs[2]! do return none
  standardMinMaxOperator? left.getAppFn leftArgs[1]! type

private def natBinaryOperands? (op inst : Name) (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity op 2 then
    let #[a,b] := e.getAppArgs | none
    return (a,b)
  guard (e.isAppOfArity (if op == ``Nat.mul then ``HMul.hMul else ``HDiv.hDiv) 6)
  let #[α,β,γ,dict,a,b] := e.getAppArgs | none
  guard (α.consumeMData.isConstOf ``Nat && β.consumeMData.isConstOf ``Nat && γ.consumeMData.isConstOf ``Nat)
  let className := if op == ``Nat.mul then ``instHMul else ``instHDiv
  guard (dict.isAppOfArity className 4)
  let #[instα,instβ,instγ,inner] := dict.getAppArgs | none
  guard (instα.consumeMData.isConstOf ``Nat && instβ.consumeMData.isConstOf ``Nat &&
    instγ.consumeMData.isConstOf ``Nat && inner.isConstOf inst)
  return (a,b)

private def natShiftOperands? (fn wrap natInst : Name) (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity (if fn == ``HShiftLeft.hShiftLeft then ``Nat.shiftLeft else ``Nat.shiftRight) 2 then
    let #[a,b] := e.getAppArgs | none
    return (a,b)
  guard (e.isAppOfArity fn 6)
  let #[t,u,v,inst,a,b] := e.getAppArgs | none
  guard (t.consumeMData.isConstOf ``Nat && u.consumeMData.isConstOf ``Nat &&
    v.consumeMData.isConstOf ``Nat)
  guard (inst.isAppOfArity wrap 2 && inst.appArg!.isConstOf natInst)
  return (a,b)

private def natPowOperands? (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Nat.pow 2 then
    let #[a,b] := e.getAppArgs | none
    return (a,b)
  guard (e.isAppOfArity ``HPow.hPow 6)
  let #[t,u,v,inst,a,b] := e.getAppArgs | none
  guard (t.consumeMData.isConstOf ``Nat && u.consumeMData.isConstOf ``Nat && v.consumeMData.isConstOf ``Nat)
  guard (inst.isAppOfArity ``instHPow 3 && inst.appArg!.isAppOfArity ``instPowNat 2 &&
    inst.appArg!.appArg!.isConstOf ``instNatPowNat)
  return (a,b)

partial def natLargeShiftCount? (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if let some value := literalNatValue? e then return value > 1024
  let some (base,exponent) := natPowOperands? e | return false
  unless literalNatValue? base == some 2 do return false
  if let some value := literalNatValue? exponent then return value >= 20
  return natLargeShiftCount? exponent

partial def natZeroReflexivityRule? (e : Expr) : Option String := do
  let e := e.consumeMData
  if let .forallE _ _ body _ := e then
    return ← natZeroReflexivityRule? body
  guard (e.isAppOfArity ``Eq 3)
  let #[type,lhs,rhs] := e.getAppArgs | none
  guard (type.consumeMData.isConstOf ``Nat && literalNatValue? rhs == some 0)
  if let some (a,count) := natBinaryOperands? ``Nat.mul ``instMulNat lhs then
    if literalNatValue? a == some 0 && natLargeShiftCount? count then return "mult_zero_left"
  if let some (a,count) := natShiftOperands? ``HShiftLeft.hShiftLeft ``instHShiftLeftOfShiftLeft ``Nat.instShiftLeft lhs then
    if literalNatValue? a == some 0 && natLargeShiftCount? count then return "mult_zero_left"
  if let some (a,count) := natBinaryOperands? ``Nat.div ``Nat.instDiv lhs then
    if literalNatValue? a == some 0 && natLargeShiftCount? count then return "div_0"
  if let some (a,count) := natShiftOperands? ``HShiftRight.hShiftRight ``instHShiftRightOfShiftRight ``Nat.instShiftRight lhs then
    if literalNatValue? a == some 0 && natLargeShiftCount? count then return "div_0"
  none

-- Distinguish data-valued Pi types from quantified propositions.
partial def guardedType (t : Expr) : Bool :=
  if (machineType? t).isSome || (carrier? t).isSome || t.isAppOfArity ``Subtype 2 || t.isAppOfArity ``Vector 2 ||
      t.isAppOfArity ``Fin 1 || t.isAppOfArity ``BitVec 1 then true
  else if t.isAppOfArity ``Prod 2 || t.isAppOfArity ``Sum 2 then
    guardedType t.appFn!.appArg! || guardedType t.appArg!
  else if t.isAppOfArity ``List 1 || t.isAppOfArity ``Array 1 || t.isAppOfArity ``Option 1 then
    guardedType t.appArg!
  else if let .forallE _ src dst _ := t then
    let a := guardedType src
    let b := guardedType dst
    (a || b) && (a || (ty src).isOk) && (b || (ty dst).isOk)
  else false

-- Each refinement contributes a predicate on the same underlying value.
-- The predicate is applied under a fresh binder so references to outer
-- indices (including another subtype) keep their original scope.
partial def domainGuard (render : Expr → List (Option String) → Except String String)
    (a : Expr) (x : String) (ctx : List (Option String)) (depth : Nat := 0) :
    Except String (String × Option String) := do
  if let some (i,src,dst) := categoryHomParts? a then
    let source ← render src ctx
    let target ← render dst ctx
    let guard := s!"({categorySource x} = {source} \\<and> {categoryTarget x} = {target} \\<and> {categoryPayload x} \\<in> {categoryHomSet i source target})"
    return (categoryHomKind i, some guard)
  if a.isAppOfArity ``Sum 2 then
    let z := s!"branch{ctx.length}_{depth}"
    let (s,l) ← domainGuard render a.appFn!.appArg! z ctx (depth+1)
    let (t,r) ← domainGuard render a.appArg! z ctx (depth+1)
    let kind := s!"({s} + {t})"
    if l.isNone && r.isNone then return (kind,none)
    let left := l.getD "True"
    let right := r.getD "True"
    return (kind,some s!"(case {x} of Inl {z} => {left} | Inr {z} => {right})")
  if a.isAppOfArity ``Prod 2 then
    let (s,l) ← domainGuard render a.appFn!.appArg! s!"(fst {x})" ctx (depth+1)
    let (t,r) ← domainGuard render a.appArg! s!"(snd {x})" ctx (depth+1)
    let condition := match l,r with
      | some p, some q => some s!"({p} \\<and> {q})"
      | _,_ => l <|> r
    return (s!"({s} \\<times> {t})",condition)
  -- Keep the existing set representation when carrier? can express it.
  if (carrier? a).isNone && guardedType a &&
      (a.isAppOfArity ``Option 1 || a.isAppOfArity ``List 1 || a.isAppOfArity ``Array 1 || a.isAppOfArity ``Vector 2) then
    let vec := a.isAppOfArity ``Vector 2
    let elem := if vec then a.appFn!.appArg! else a.appArg!
    if guardedType elem && (carrier? elem).isNone then
      let z := s!"z{ctx.length}_{depth}"
      let (t,some pred) ← domainGuard render elem z ctx (depth+1) | throw "missing element restriction"
      if a.isAppOfArity ``Option 1 then
        return (s!"({t} option)",some s!"(\\<forall>{z}::{t}. {x} = Some {z} \\<longrightarrow> {pred})")
      let g := s!"(\\<forall>{z}::{t}. {z} \\<in> set {x} \\<longrightarrow> {pred})"
      if vec then return (s!"({t} list)",some s!"({g} \\<and> length {x} = {← render a.appArg! ctx})")
      return (s!"({t} list)",some g)
  if a.isAppOfArity ``Subtype 2 then
    let (t,base) ← domainGuard render a.appFn!.appArg! x ctx depth
    let pred := (mkApp (a.appArg!.liftLooseBVars 0 1) (mkBVar 0)).headBeta
    let test ← render pred (some x :: ctx)
    if let some g := base then return (t,some s!"({g} \\<and> {test})")
    return (t,some test)
  if a.isAppOfArity ``Vector 2 then
    let (t,g) ← vectorGuard a.appFn!.appArg! x (← render a.appArg! ctx)
    return (t,some g)
  if let some (w,_) := machineType? a then
    return ("nat",some s!"{x} < 2 ^ {w}")
  if a.isAppOfArity ``BitVec 1 then
    return ("nat",some s!"{x} < 2 ^ {← render a.appArg! ctx}")
  if a.isAppOfArity ``Fin 1 then
    return ("nat",some s!"{x} < {← render a.appArg! ctx}")
  if let some (domain,t) := carrier? a then
    return (t,some s!"{x} \\<in> {domain}")
  if let .forallE _ src dst _ := a then
    if guardedType a then
      let z := s!"z{ctx.length}_{depth}"
      let (s,d) ← domainGuard render src z ctx (depth+1)
      let (t,r) ← domainGuard render dst s!"({x} {z})" (some z :: ctx) (depth+1)
      let range := r.getD "True"
      let point := match d with
        | some test => s!"(if {test} then {range} else ({x} {z}) = undefined)"
        | none => range
      return (s!"({s} \\<Rightarrow> {t})", some s!"(\\<forall>{z}::{s}. {point})")
  return (← ty a,none)

-- A bare universe parameter ranges over data universes as well as Prop.
-- Proving the set-parametric statement covers empty and singleton carriers.
-- A concrete Prop binder must keep its original logical interpretation.
def carrierBinder (t : Expr) : Bool :=
  match t with
  | .sort (.succ _) | .sort (.param _) => true
  | _ => false

-- A single lookup depth can use the HOL recursor directly. For nested
-- splits keep the result history, newest first, as the recursor state.
-- Fresh markers distinguish the outer scrutinee and table from nested binders.
def historyName? (e : Expr) : Option String := do
  let .fvar ⟨.str (.num .anonymous depth) "history"⟩ := e | none
  return s!"prior{depth}"

partial def historyIndex? (e : Expr) : Option (String × Nat) := do
  if let some name := historyName? e then return (name,0)
  let obj ← match e with
    | .proj name 1 obj => if name == ``PProd then some obj else none
    | _ => if e.isAppOfArity ``PProd.snd 3 then some e.appArg! else none
  let (name,k) ← historyIndex? obj
  return (name,k+1)

def primitiveBranches (f : Expr) (isList : Bool) (depth : Nat) (wf := false) : Except String (Expr × Expr × Bool) := do
  let index := mkFVar ⟨`bridgeIndex⟩
  let table := mkFVar ⟨`bridgeTable⟩
  let prior := mkFVar ⟨`bridgePrior⟩
  let mut body := (mkApp2 f index table).headBeta
  -- Open trailing parameters before extracting the constructor branches.
  -- Rebuild their lambdas inside the base and step at different depths.
  let mut params : Array (Expr × Expr) := #[]
  while body.isLambda do
    let t := body.bindingDomain!
    if t.containsFVar index.fvarId! || t.containsFVar table.fvarId! then
      throw "dependent accumulator type"
    let arg := mkFVar ⟨.num `bridgeAccumulator params.size⟩
    params := params.push (arg,t)
    body := (body.bindingBody!.instantiate1 arg).headBeta
  let close := fun (n : Nat) (value : Expr) => params.foldr (init := value) fun (arg,t) inner =>
    mkLambda .anonymous .default (t.liftLooseBVars 0 n)
      ((inner.liftLooseBVars 0 1).abstract #[arg])
  -- A literal guard can precede the structural split. Distribute the
  -- history argument only when neither branch uses equality evidence.
  if !wf && !isList && body.isAppOfArity ``dite 6 && body.appArg! == table then
    let a := body.getAppArgs
    let proof := mkFVar ⟨`bridgeGuard⟩
    let yes := (mkApp a[3]! proof).headBeta
    let no := (mkApp a[4]! proof).headBeta
    if yes.isAppOfArity ``Eq.ndrec_symm 6 && no.isAppOfArity ``Nat.casesOn 4 &&
        no.getAppArgs[1]! == index then
      let y := yes.getAppArgs
      let family := (mkApp y[2]! proof).headBeta.headBeta
      let hit := (mkApp y[3]! table).headBeta
      let base := (mkApp no.getAppArgs[2]! table).headBeta
      let pred := mkFVar ⟨`bridgePred⟩
      let step := (mkApp2 no.appArg! pred table).headBeta.headBeta
      let result := a[0]!.headBeta
      if result.isForall && result.bindingBody!.isConstOf ``Nat &&
          ![family,hit,no,a[1]!,a[2]!].any (·.containsFVar proof.fvarId!) then
        let guard := fun x => mkApp5 (mkConst ``ite [.succ .zero]) (mkConst ``Nat) a[1]! a[2]! hit x
        let zero := (guard base).replace fun e => if e == index then some (mkConst ``Nat.zero) else none
        let succ := (guard step).replace fun e => if e == index then some (mkApp (mkConst ``Nat.succ) pred) else none
        let simplified := succ.replace fun e => do
          if let .proj name 0 obj := e then
            if name == ``PProd && obj == table then return prior
          if e.isAppOfArity ``PProd.fst 3 && e.appArg! == table then return prior
          none
        unless zero.containsFVar table.fvarId! || simplified.containsFVar table.fvarId! do
          return (close 0 zero,close 2 ((simplified.liftLooseBVars 0 2).abstract #[pred,prior]),false)
  unless body.isAppOfArity (if isList then ``List.casesOn else ``Nat.casesOn)
      (if isList then 6 else 5) && body.appArg! == table do
    throw "unsupported course-of-values recursion"
  let cases := body.appFn!
  unless cases.appFn!.appFn!.appArg! == index do throw "nonstructural case split"
  let base := (mkApp cases.appFn!.appArg! table).headBeta.headBeta
  let step := cases.appArg!
  if wf then
    -- The relation justifies termination. Erase its proof argument only
    -- for calls on the immediate predecessor or list tail.
    let head := mkFVar ⟨`bridgeHead⟩
    let pred := mkFVar ⟨`bridgePred⟩
    let args := if isList then #[head,pred,table] else #[pred,table]
    let raw := (mkAppN step args).headBeta.headBeta
    let rhs := raw.replace fun t =>
      if t.isApp && t.appFn! == mkApp table pred then some prior else none
    if #[base,rhs].any (fun t => t.containsFVar table.fvarId! || t.containsFVar index.fvarId!) then
      throw "nonstructural well-founded recursion"
    let vars := if isList then #[head,pred,prior] else #[pred,prior]
    return (close 0 base,close vars.size ((rhs.liftLooseBVars 0 vars.size).abstract vars),false)
  let args := if isList then #[mkBVar 2, mkBVar 1, table] else #[mkBVar 1, table]
  let unfolded := (mkAppN (step.liftLooseBVars 0 args.size) args).headBeta.headBeta
  let simplified := unfolded.replace fun term => do
    if let .proj name 0 obj := term then
      if name == ``PProd && obj == table then return prior
    if term.isAppOfArity ``PProd.fst 3 && term.appArg! == table then return prior
    none
  if base.containsFVar index.fvarId! || base.containsFVar table.fvarId! ||
      simplified.containsFVar index.fvarId! then throw "unsupported recursive table access"
  if simplified.containsFVar table.fvarId! then
    let history := mkFVar ⟨.str (.num .anonymous depth) "history"⟩
    let stepBody := unfolded.replace fun t => if t == table then some history else none
    return (close 0 base,close args.size stepBody,true)
  return (close 0 base,close args.size (simplified.abstract #[prior]),false)

-- Structural instances compare by equality only if each component does.
-- A DecidableEq instance supplies evidence for equality or its negation.
partial def standardBEq (t p : Expr) : Bool := Id.run do
  if let .fvar ⟨.str (.num .anonymous _) "lawfulBEq"⟩ := p then return true
  if p.isAppOfArity ``instBEqOfDecidableEq 2 then return true
  if t.isConstOf `Lean.Grind.CommRing.Mon && p.isConstOf `Lean.Grind.CommRing.instBEqMon then
    return true
  if t.isConstOf `Lean.Grind.CommRing.Power && p.isConstOf `Lean.Grind.CommRing.instBEqPower then
    return true
  for (k,inst) in [(``List,``List.instBEq),(``Array,``Array.instBEq),(``Option,``instBEqOption)] do
    if t.isAppOfArity k 1 && p.isAppOfArity inst 2 then
      return standardBEq t.appArg! p.appArg!
  if t.isAppOfArity ``Subtype 2 && p.isAppOfArity ``Subtype.instBEq 3 then
    return standardBEq t.appFn!.appArg! p.appArg!
  if t.isAppOfArity ``Prod 2 && p.isAppOfArity ``instBEqProd 4 then
    return standardBEq t.appFn!.appArg! p.appFn!.appArg! && standardBEq t.appArg! p.appArg!
  return p.isAppOfArity ``Std.PreorderPackage.toBEq 2 &&
          p.appArg!.isAppOfArity ``Std.LinearPreorderPackage.toPreorderPackage 2 &&
          p.appArg!.appArg!.isAppOfArity ``Std.LinearOrderPackage.toLinearPreorderPackage 2 &&
          ((t.isAppOfArity ``Fin 1 && p.appArg!.appArg!.appArg!.isAppOfArity ``Fin.instLinearOrderPackage 1) ||
           (t.isAppOfArity ``BitVec 1 && p.appArg!.appArg!.appArg!.isAppOfArity ``BitVec.instLinearOrderPackage 1) ||
          [(``UInt8,``instLinearOrderPackageUInt8), (``UInt16,``instLinearOrderPackageUInt16),
           (``UInt32,``instLinearOrderPackageUInt32), (``UInt64,``instLinearOrderPackageUInt64),
           (``USize,``instLinearOrderPackageUSize), (``Int, ``Int.instLinearOrderPackage), (``String, ``String.instLinearOrderPackage),
           (``Char, ``Char.instLinearOrderPackage)].any (fun (kind,base) =>
             t.isConstOf kind && p.appArg!.appArg!.appArg!.isConstOf base))

-- Closed-start polymorphic ranges. Check the computational dictionaries
-- before using ordinal positions. Lawfulness and finiteness are proofs.
def renderRange? (e : Expr) (render : Expr → Except String String) :
    Except String (Option String) := do
  let .str owner op := e.getAppFn.constName?.getD .anonymous | return none
  unless op == "toList" || op == "size" do return none
  let .str (.str .anonymous "Std") shape := owner | return none
  unless ["Rco","Rcc","Rio","Rci","Rii"].contains shape do return none
  let t :: args := e.getAppArgs.toList | return none
  let some name := t.constName? | return none
  let machine := machineType? t
  let isInt := t.isConstOf ``Int
  unless machine.isSome || isInt || t.isConstOf ``Nat do return none
  let (w,signed) := machine.getD ("0",false)
  let full := s!"(2 ^ {w}::nat)"
  let half := s!"(2 ^ ({w} - 1)::nat)"
  let machineInst := fun (s : String) => Name.str name s
  let enumName := if machine.isSome then machineInst "instUpwardEnumerable"
    else Name.str `Std.PRange ("instUpwardEnumerable" ++ name.toString)
  let leastName := if signed then
      Name.str (.str (.num `_private.Init.Data.Range.Polymorphic.SInt 0) name.toString) "instLeast?"
    else machineInst "instLeast?"
  let closed := shape == "Rcc"
  let order := if closed then "LE" else "LT"
  let cmpName := if isInt then Name.str name ("inst" ++ order ++ "Int")
    else Name.mkSimple ("inst" ++ order ++ name.toString)
  let ordered := fun (cmp dec up : Expr) => cmp.isConstOf cmpName &&
    dec.isConstOf (machineInst (if closed then "decLe" else "decLt")) && up.isConstOf enumName
  let range ← match op, shape, args with
    | "toList", "Rco", [cmp,dec,up,_,_,r]
    | "toList", "Rcc", [cmp,dec,up,_,_,r] =>
      unless ordered cmp dec up do throw "nonstandard range enumeration"
      pure r
    | "toList", "Rio", [least,cmp,dec,up,_,_,r] =>
      unless machine.isSome && least.isConstOf leastName && ordered cmp dec up do
        throw "nonstandard initial range"
      pure r
    | "toList", "Rci", [up,_,_,r] =>
      unless machine.isSome && up.isConstOf enumName do throw "nonstandard final range"
      pure r
    | "toList", "Rii", [up,least,r,it,_] =>
      unless machine.isSome && up.isConstOf enumName && least.isConstOf leastName &&
          it.isAppOfArity `Std.Rxi.instIteratorIteratorIdOfUpwardEnumerable 2 &&
          it.appArg! == up do throw "nonstandard full range"
      pure r
    | "size", "Rii", [r,least,sz] =>
      unless machine.isSome && least.isConstOf leastName &&
          sz.isConstOf (machineInst (if signed then "instRxiHasSize" else "instHasSize_2")) do
        throw "nonstandard full range size"
      pure r
    | "size", "Rco", [sz,r]
    | "size", "Rcc", [sz,r] =>
      let suffix := if closed then "" else "_1"
      let sizeName := if signed then machineInst (if closed then "instRxcHasSize" else "instRxoHasSize")
        else if machine.isSome then machineInst ("instHasSize" ++ suffix)
        else Name.str `Std.PRange ("instHasSize" ++ name.toString ++ suffix)
      unless sz.isConstOf sizeName do throw "nonstandard range size"
      pure r
    | _, _, _ => return none
  unless range.isAppOf (.str owner "mk") do throw "unsupported range expression"
  let rank := fun (x : String) => if signed then s!"(({x} + {half}) mod {full})" else x
  let (lo,hi) ← match shape, range.getAppArgs.toList with
    | "Rco", [_,a,b] => pure (rank (← render a), rank (← render b))
    | "Rcc", [_,a,b] => pure (rank (← render a), s!"({rank (← render b)} + 1)")
    | "Rio", [_,b] => pure ("(0::nat)",rank (← render b))
    | "Rci", [_,a] => pure (rank (← render a),full)
    | "Rii", [_] => pure ("(0::nat)",full)
    | _, _ => throw "invalid range constructor"
  let count := if isInt then s!"(nat ({hi} - {lo}))" else s!"({hi} - {lo})"
  if op == "size" then return some count
  let decode := if isInt then s!"({lo} + int ri)"
    else if signed then s!"(({lo} + ri + {half}) mod {full})" else s!"({lo} + ri)"
  return some s!"(map (\\<lambda>ri::nat. {decode}) (bridge_indices {count}))"

-- Interpret a slice only through its observable sequence. The backing
-- storage and offsets are not a representation of equality on raw slices.
partial def sliceSequence (e : Expr) (render : Expr → Except String String)
    (shapeOnly : Bool) : Except String String := do
  if e.isAppOfArity `Subarray.take 3 then
    let xs ← sliceSequence e.appFn!.appArg! render shapeOnly
    return s!"(take {← render e.appArg!} {xs})"
  let .str (.str (.str (.str .anonymous "Std") shape) "Sliceable") "mkSlice" := e.getAppFn.constName?.getD .anonymous
    | throw "unsupported slice producer"
  let [src,idx,_,inst,xs,r] := e.getAppArgs.toList | throw "invalid slice application"
  let shapes := ["Rcc","Rco","Rci","Roc","Roo","Roi","Ric","Rio","Rii"]
  let i := shapes.idxOf shape
  unless i < shapes.length && idx.isConstOf ``Nat &&
      r.isAppOf (.str (.str `Std shape) "mk") do throw "unsupported slice bounds"
  let (stem,nested) ←
    if src.isAppOfArity ``Array 1 then pure ("ArrayNatSubarray",false)
    else if src.isAppOfArity ``List 1 then pure ("ListNatListSlice",false)
    else if src.isAppOfArity `Subarray 1 then pure ("SubarrayNat",true)
    else if src.isAppOfArity `ListSlice 1 then pure ("ListSliceNat",true)
    else throw "unsupported slice input"
  let suffix := if i == 0 then "" else s!"_{i}"
  unless inst.isAppOfArity (Name.mkSimple ("instSliceable" ++ stem ++ suffix)) 1 do
    throw "nonstandard slice instance"
  let mut seq ← if nested then sliceSequence xs render shapeOnly
    else if shapeOnly then do
      -- A constant map over a literal needs only its length. Do not
      -- interpret arbitrary type-valued elements as HOL data.
      let mut rest := if xs.isAppOfArity ``List.toArray 2 then xs.appArg! else xs
      let mut count := 0
      while rest.isAppOfArity ``List.cons 3 do
        count := count + 1
        rest := rest.appArg!
      unless rest.isAppOfArity ``List.nil 1 do throw "expected literal slice source"
      pure s!"(replicate {count} ())"
    else render xs
  let args := r.getAppArgs
  if i % 3 != 2 then
    let hi ← render args.back!
    let stop := if i % 3 == 0 then s!"(Suc {hi})" else hi
    seq := s!"(take {stop} {seq})"
  if i < 6 then
    let lo ← render args[1]!
    let start := if i < 3 then lo else s!"(Suc {lo})"
    seq := s!"(drop {start} {seq})"
  return seq

def sliceView (e : Expr) (render : Expr → Except String String)
    (shapeOnly := false) : Except String String := do
  if e.isAppOfArity `Std.Slice.size 3 then
    let inst := e.appArg!
    unless inst.isAppOfArity `Subarray.instSliceSizeSubarrayData 1 ||
        inst.isAppOfArity `instSliceSizeListSliceData 1 do throw "nonstandard slice size"
    return s!"(length {← sliceSequence e.appFn!.appArg! render shapeOnly})"
  let [_,_,_,view,it,xs] := e.getAppArgs.toList | throw "invalid slice view"
  if view.isAppOfArity `Subarray.instToIterator 1 then
    unless it.isAppOfArity `instIteratorSubarrayIteratorId 1 do throw "nonstandard array iterator"
  else if view.isAppOfArity `ListSlice.instToIterator 1 then
    unless it.isAppOfArity `Std.Iterators.Types.Take.instIterator 5 &&
        it.appFn!.appArg!.isConstOf `Id.instMonad &&
        it.appArg!.isAppOfArity `Std.Iterators.Types.ListIterator.instIterator 3 do
      throw "nonstandard list iterator"
    let pureInst := it.appArg!.appArg!
    unless pureInst.isAppOfArity `Applicative.toPure 2 &&
        pureInst.appArg!.isAppOfArity `Monad.toApplicative 2 &&
        pureInst.appArg!.appArg!.isConstOf `Id.instMonad do throw "nonstandard iterator monad"
  else throw "nonstandard slice iterator"
  sliceSequence xs render shapeOnly

def orderName? (e : Expr) : Option String := do
  let .fvar ⟨.str (.num .anonymous i) kind⟩ := e | none
  guard (kind == "ordLE" || kind == "ordLT")
  return s!"{kind}{i}"

def orderLaw (e : Expr) (render : Expr → List (Option String) → Except String String)
    (ctx : List (Option String)) : Except String String := do
  let cls := e.getAppFn.constName!
  let some le := orderName? e.appArg! | throw "unsupported order dictionary"
  let t := e.getAppArgs[0]!
  let bind := fun (v : String) => do
    let (kind,g) ← domainGuard render t v ctx
    let test := g.map (fun p => p ++ " \\<longrightarrow> ") |>.getD ""
    pure s!"\\<forall>{v}::{kind}. {test}"
  let one ← bind "oa"
  let two := one ++ "(" ++ (← bind "ob")
  if cls == ``Std.LawfulOrderLT then
    let some lt := orderName? e.appFn!.appArg! | throw "unsupported strict order dictionary"
    return s!"({two}({lt} oa ob \\<longleftrightarrow> {le} oa ob \\<and> \\<not> {le} ob oa)))"
  let three := two ++ "(" ++ (← bind "oc")
  let mut laws := [s!"({one}{le} oa oa)",
    s!"({three}{le} oa ob \\<longrightarrow> {le} ob oc \\<longrightarrow> {le} oa oc)))"]
  if cls == ``Std.IsPartialOrder || cls == ``Std.IsLinearOrder then
    laws := laws ++ [s!"({two}{le} oa ob \\<longrightarrow> {le} ob oa \\<longrightarrow> oa = ob))"]
  if cls == ``Std.IsLinearPreorder || cls == ``Std.IsLinearOrder then
    laws := laws ++ [s!"({two}{le} oa ob \\<or> {le} ob oa))"]
  return "(" ++ String.intercalate " \\<and> " laws ++ ")"

def natRangeSequence (shape : String) (r : Expr) (render : Expr → Except String String) : Except String String := do
    let initial := ["Rio","Ric"].contains shape
    let strict := ["Roo","Roc"].contains shape
    let closed := ["Rcc","Roc","Ric"].contains shape
    unless (closed || ["Rco","Rio","Roo"].contains shape) &&
        r.isAppOfArity (.str (.str `Std shape) "mk") (if initial then 2 else 3) &&
        r.getAppArgs[0]!.isConstOf ``Nat do throw "unsupported natural range"
    let a ← if initial then pure "(0::nat)" else render r.appFn!.appArg!
    let b ← render r.appArg!
    let lo := if strict then s!"(Suc {a})" else a
    let hi := if closed then s!"(Suc {b})" else b
    return s!"(map (\\<lambda>ri::nat. {lo} + ri) (bridge_indices ({hi} - {lo})))"

def idPure? (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``Pure.pure 4)
  let a := e.getAppArgs
  guard (a[0]!.isConstOf ``Id && a[1]!.isAppOfArity ``Applicative.toPure 2 &&
    a[1]!.appArg!.isAppOfArity ``Monad.toApplicative 2 && a[1]!.appArg!.appArg!.isConstOf `Id.instMonad)
  return a[3]!

def natForInShape (d : Expr) : Except String String := do
  let .str (.str (.str .anonymous "Std") shape) name := d.getAppFn.constName?.getD .anonymous
    | throw "unsupported ForIn producer"
  let le := ["Rcc","Rco","Roc","Ric"].contains shape
  let lt := ["Rco","Roc","Roo","Rio"].contains shape
  let least := ["Ric","Rio"].contains shape
  let expected := "instForIn'InferInstanceMembershipOfLawfulUpwardEnumerable" ++
    (if le then "OfLawfulUpwardEnumerableLE" else "") ++
    (if lt then "OfLawfulUpwardEnumerableLT" else "") ++
    (if least then "OfLawfulUpwardEnumerableLeast?" else "") ++ "OfMonadOfFiniteIteratorId"
  unless name == expected && d.isApp && d.appFn!.getAppArgs.all (fun a =>
      [`Nat,`Id,`Id.instMonad,`instLENat,`instLTNat,`Nat.decLe,`Nat.decLt,
       `Std.PRange.instUpwardEnumerableNat,`Std.PRange.instLeast?Nat,
       `Std.PRange.instLawfulUpwardEnumerableNat,`Std.PRange.instLawfulUpwardEnumerableLENat,
       `Std.PRange.instLawfulUpwardEnumerableLTNat,`Std.PRange.instLawfulUpwardEnumerableLeast?Nat].any a.isConstOf) do
    throw "nonstandard range enumeration"
  return shape

partial def stripLoopLets : Expr → Expr
  | .mdata _ e => stripLoopLets e
  | .letE _ _ v b _ => stripLoopLets (b.instantiate1 v)
  | e => e

-- Translate the result of an Id loop body only if every path yields.
-- Early exits need separate control flow and cannot use an ordinary fold.
partial def loopYield (body : Expr) (render : Expr → Except String String) : Except String String := do
  let b := stripLoopLets body
  if let some y := idPure? b then
    unless y.isAppOfArity ``ForInStep.yield 2 do throw "unsupported early exit"
    return ← render y.appArg!
  if b.isAppOfArity ``ite 5 then
    let a := b.getAppArgs
    let cond ← render a[1]!
    let yes ← loopYield a[3]! render
    let no ← loopYield a[4]! render
    return s!"(if {cond} then {yes} else {no})"
  if b.isAppOfArity ``Bind.bind 6 then
    let a := b.getAppArgs
    if a[0]!.isConstOf ``Id && a[1]!.isAppOfArity ``Monad.toBind 2 &&
        a[1]!.appArg!.isConstOf `Id.instMonad && a[5]!.isLambda then
      return ← loopYield (a[5]!.bindingBody!.instantiate1 a[4]!) render
  throw "unsupported range effects"

partial def iterSequence (it inst : Expr) (render : Expr → Except String String) : Except String String := do
  let fn := it.getAppFn.constName?.getD .anonymous
  let args := inst.getAppArgs
  let standard := fun (kind : String) => inst.isAppOf (.str (.str `Std.Iterators.Types kind) "instIterator")
  if it.isAppOfArity `List.iter 2 || it.isAppOfArity `Array.iter 2 then
    unless standard (if fn == `List.iter then "ListIterator" else "ArrayIterator") &&
        args.size == 3 && args[0]!.isConstOf `Id && args[2]!.isAppOfArity `Applicative.toPure 2 &&
        args[2]!.appArg!.isAppOfArity `Monad.toApplicative 2 &&
        args[2]!.appArg!.appArg!.isConstOf `Id.instMonad do throw "nonstandard sequence iterator"
    return ← render it.appArg!
  if let .str (.str (.str .anonymous "Std") shape) "iter" := fn then
    let closed := ["Rcc","Roc","Ric"].contains shape
    let ctor := if closed then `Std.Rxc.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE
                else `Std.Rxo.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT
    unless (closed || ["Rco","Roo","Rio"].contains shape) && inst.isAppOfArity ctor 4 &&
        args[0]!.isConstOf `Nat && args[1]!.isConstOf `Std.PRange.instUpwardEnumerableNat &&
        args[2]!.isConstOf (if closed then `instLENat else `instLTNat) &&
        args[3]!.isConstOf (if closed then `Nat.decLe else `Nat.decLt) do
      throw "unsupported range iterator"
    let initial := ["Rio","Ric"].contains shape
    let strict := ["Roo","Roc"].contains shape
    unless it.getAppNumArgs == (if initial || strict then 3 else 2) &&
        (!initial || it.appFn!.appArg!.isConstOf `Std.PRange.instLeast?Nat) &&
        (!strict || it.appFn!.appArg!.isConstOf `Std.PRange.instUpwardEnumerableNat) &&
        it.appArg!.isAppOfArity (.str (.str `Std shape) "mk") (if initial then 2 else 3) do
      throw "unsupported iterator bounds"
    return ← natRangeSequence shape it.appArg! render
  if let .str (.str (.str .anonymous "Std") "Iter") op := fn then
    if op == "flatMap" && standard "Flatten" && args.size == 7 &&
        args[4]!.isConstOf `Id.instMonad && args[5]!.isAppOfArity `Std.Iterators.Types.Map.instIterator 9 &&
        args[5]!.getAppArgs[5]!.isConstOf `Id.instMonad && it.getAppNumArgs == 8 &&
        it.getAppArgs[4]! == args[5]!.getAppArgs[6]! && it.getAppArgs[5]! == args[6]! then
      let .lam n t body bi := it.getAppArgs[6]! | throw "unsupported flatMap producer"
      unless body.isAppOfArity `List.iter 2 || body.isAppOfArity `Array.iter 2 do
        throw "unsupported flatMap result"
      -- Retain the input binder when rendering the inner sequence.
      let f ← iterSequence body args[6]! (fun seq => render (mkLambda n bi t seq))
      let xs ← iterSequence it.appArg! it.getAppArgs[4]! render
      return s!"(concat (map {f} {xs}))"
    if op == "zip" && standard "Zip" && args.size == 8 && args[7]!.isConstOf `Id.instMonad &&
        it.getAppNumArgs == 8 && it.getAppArgs[4]! == args[3]! && it.getAppArgs[5]! == args[6]! then
      let left ← iterSequence it.getAppArgs[6]! args[3]! render
      let right ← iterSequence it.appArg! args[6]! render
      return s!"(zip {left} {right})"
    let simple := ["take","drop","takeWhile","dropWhile"].contains op
    let mapping := ["map","filter","filterMap"].contains op
    unless simple || mapping do throw "unsupported iterator combinator"
    let kind := if op == "filter" then "FilterMap" else op.capitalize
    let pos := if simple then 4 else if kind == "FilterMap" then 7 else 6
    let monad := if kind == "FilterMap" then 8 else pos - 1
    unless standard kind && args.size > max pos monad && args[monad]!.isConstOf `Id.instMonad &&
        it.getAppNumArgs >= 4 do throw "nonstandard iterator combinator"
    if mapping || op == "take" then
      unless it.appFn!.appFn!.appArg! == args[pos]! do throw "inconsistent iterator instances"
    let xs ← iterSequence it.appArg! args[pos]! render
    let f ← render it.appFn!.appArg!
    if op == "filterMap" then
      return s!"(map the (filter (\\<lambda>v. v \\<noteq> None) (map {f} {xs})))"
    return s!"({op} {f} {xs})"
  throw "unsupported iterator source"

-- Observe slice contents only under standard BEq or an emptiness test.
-- The slice's backing string and offsets are not recoverable from this view.
partial def sliceArrayContents (e : Expr) (render : Expr → Except String String) : Except String String := do
  let full := fun (s : Expr) => do
    unless s.isAppOfArity `String.toSlice 1 do throw "unsupported slice value"
    render s.appArg!
  if e.isAppOfArity ``ite 5 then
    let a := e.getAppArgs
    return s!"(if {← render a[1]!} then {← sliceArrayContents a[3]! render} else {← sliceArrayContents a[4]! render})"
  if e.isAppOfArity ``Array.push 3 then
    return s!"({← sliceArrayContents e.appFn!.appArg! render} @ [{← full e.appArg!}])"
  if e.isAppOfArity ``List.toArray 2 then
    let mut xs := e.appArg!
    let mut items := #[]
    while xs.isAppOfArity ``List.cons 3 do
      items := items.push (← full xs.appFn!.appArg!)
      xs := xs.appArg!
    unless xs.isAppOfArity ``List.nil 1 do throw "nonliteral slice list"
    return "([" ++ String.intercalate "," items.toList ++ "]::nat list list)"
  unless e.isAppOfArity `Std.Iter.toArray 4 && e.appArg!.isAppOfArity `Std.Iter.map 6 do
    throw "unsupported slice array"
  let map := e.appArg!.getAppArgs
  let inst := e.appFn!.appArg!
  unless inst.isAppOfArity `Std.Iterators.Types.Map.instIterator 9 &&
      inst.getAppArgs[5]!.isConstOf `Id.instMonad && inst.getAppArgs[6]! == map[3]! &&
      map[3]!.isAppOfArity `Std.Iterators.Types.Drop.instIterator 5 &&
      map[3]!.getAppArgs[3]!.isConstOf `Id.instMonad && map[5]!.isAppOfArity `Std.Iter.drop 4 do
    throw "unsupported position traversal"
  let inner := map[3]!.appArg!
  unless inner.isAppOfArity `Std.Iterators.Types.Map.instIterator 9 &&
      inner.getAppArgs[5]!.isConstOf `Id.instMonad do throw "custom position mapping"
  let pos := inner.getAppArgs[6]!
  unless pos.isAppOfArity `String.Slice.PosIterator.instIteratorSubtypePosNeEndPosOfPure 3 &&
      pos.appArg!.isAppOfArity `Applicative.toPure 2 && pos.appArg!.appArg!.isAppOfArity `Monad.toApplicative 2 &&
      pos.appArg!.appArg!.appArg!.isConstOf `Id.instMonad && map[5]!.appArg!.isAppOfArity `String.positions 1 do
    throw "custom position iterator"
  let s := map[5]!.appArg!.appArg!
  let .lam _ _ body _ := map[4]! | throw "expected position lambda"
  unless body.isAppOfArity `String.sliceTo 2 && body.appFn!.appArg! == s.liftLooseBVars 0 1 &&
      body.appArg!.isAppOfArity ``Subtype.val 3 && body.appArg!.appArg! == mkBVar 0 do
    throw "expected initial substring"
  let text ← render s
  let skip ← render map[5]!.appFn!.appArg!
  return s!"(map (\\<lambda>k. take k {text}) (drop {skip} (bridge_indices (length {text}))))"

-- Only translate observations, never structural equality of hash tables.
-- With the standard Nat dictionaries, lookup after an update depends only
-- on whether the query key is the updated key. Capacity is unobservable.
def hashArgs (owner : Name) (op : String) (e : Expr) : Except String (List Expr) := do
  let set := owner == `Std.HashSet
  let dep := owner == `Std.DHashMap
  let a := e.getAppArgs
  let values := if set then 0 else if op == "map" || op == "filterMap" then 2 else 1
  unless a.size >= values + 3 && a[0]!.isConstOf ``Nat &&
      standardBEq a[0]! a[values+1]! && a[values+2]!.isConstOf `instHashableNat do
    throw "unsupported hash key or dictionary"
  for t in a.extract 1 (values+1) do
    unless (if dep then t.isLambda && t.bindingBody!.isConstOf ``Nat else t.isConstOf ``Nat) do
      throw "unsupported hash value family"
  let proof := dep && ["get?","get!","getD"].contains op
  return a.toList.drop (values + 3 + (if proof then 1 else 0))

partial def hashLookup (owner : Name) (e : Expr) (key : String)
    (render : Expr → Except String String) : Except String String := do
  let .str src op := e.getAppFn.constName?.getD .anonymous | throw "unknown hash source"
  unless owner == src do throw "unsupported hash producer"
  let noneVal := "(None::nat option)"
  let recLookup := fun x => hashLookup owner x key render
  match op, ← hashArgs owner op e with
  | "emptyWithCapacity", [_] => return noneVal
  | "insert", [xs,k,v] =>
    return s!"(if {key} = {← render k} then Some {← render v} else {← recLookup xs})"
  | "insert", [xs,k] =>
    unless owner == `Std.HashSet do throw "incomplete hash insertion"
    return s!"(if {key} = {← render k} then Some (0::nat) else {← recLookup xs})"
  | "erase", [xs,k] =>
    return s!"(if {key} = {← render k} then {noneVal} else {← recLookup xs})"
  | _, [f,xs] =>
    let apply := s!"({← render f} {key} hv)"
    let rhs ← match op with
      | "map" => pure s!"Some {apply}"
      | "filter" => pure s!"(if {apply} then Some hv else None)"
      | "filterMap" => pure apply
      | _ => throw "unknown hash transformation"
    return s!"(case {← recLookup xs} of None => None | Some hv => {rhs})"
  | _, _ => throw "unsupported hash expression"

def hashObservation (owner : Name) (op : String) (e : Expr)
    (render : Expr → Except String String) : Except String String := do
  let lookup := fun xs k => do hashLookup owner xs (← render k) render
  match op, ← hashArgs owner op e with
  | "contains", [xs,k] => return s!"({← lookup xs k} \\<noteq> None)"
  | "get?", [xs,k] => lookup xs k
  | "getD", [xs,k,d] => return s!"(case {← lookup xs k} of None => {← render d} | Some hv => hv)"
  | "get!", [a,b,c] =>
    let (xs,k,d) := if owner == `Std.DHashMap then (a,b,c) else (b,c,a)
    unless d.isConstOf `instInhabitedNat do throw "custom hash default"
    return s!"(case {← lookup xs k} of None => (0::nat) | Some hv => hv)"
  | _, _ => throw "unsupported hash observation"

-- Lean section variables can precede their ring instance. Open only
-- independent elements of the same carrier and restore their order.
-- HOL ring_1 excludes 0 = 1, so also check the singleton interpretation.
def ringBodies? (b : Expr) : Option (Expr × Expr) := do
  let t := mkFVar ⟨`bridgeRingParameter⟩
  let mut body := b.instantiate1 t
  let mut xs := #[]
  while body.isForall && body.bindingDomain! == t do
    let x := mkFVar ⟨.num `bridgeElement xs.size⟩
    xs := xs.push x
    body := body.bindingBody!.instantiate1 x
  let .forallE _ cls rest _ := body | none
  guard (cls.getAppNumArgs == 1 && cls.appArg! == t)
  let (tag,single) ← match cls.getAppFn.constName? with
    | some `Lean.Grind.CommSemiring => some (`bridgeCommSemiring,`bridgeTrivialCommSemiring)
    | some `Lean.Grind.CommRing => some (`bridgeCommRing,`bridgeTrivialCommRing)
    | some `Lean.Grind.Ring => some (`bridgeRing,`bridgeTrivialRing)
    | _ => none
  let term := (rest.instantiate1 (mkFVar ⟨`bridgeFieldDict⟩)).abstract xs
  let closed := xs.foldr (init := term) fun _ acc => mkForall .anonymous .default t acc
  let render := fun (k : Name) => closed.replace fun x => if x == t then some (mkFVar ⟨k⟩) else none
  return (render tag,render single)

def ringScalar (emit : Expr → List (Option String) → Except String String)
    (e : Expr) (ctx : List (Option String)) : Except String String := do
  let a := e.getAppArgs
  let t := a[1]!
  let some (_,trivial) := ringKind? t | throw "unsupported scalar carrier"
  let d := a[3]!
  unless a[2]! == t && d.isAppOfArity ``instHSMul 3 && d.getAppArgs[0]! == a[0]! &&
      d.getAppArgs[1]! == t do throw "custom scalar action"
  let cast ← if a[0]!.isConstOf ``Nat && fieldPath t d.appArg!
      ([`Lean.Grind.NatModule.nsmul,`Lean.Grind.Semiring.toNatModule] ++ semiringPath) then pure "of_nat"
    else if a[0]!.isConstOf ``Int && fieldPath t d.appArg!
      ([`Lean.Grind.IntModule.zsmul,`Lean.Grind.Ring.toIntModule] ++ ringPath) then pure "of_int"
    else throw "unsupported scalar dictionary"
  if trivial then return "()"
  return s!"(({cast} {← emit a[4]! ctx}::{← ty t}) * {← emit a[5]! ctx})"

def intModuleScalar (emit : Expr → List (Option String) → Except String String)
    (e : Expr) (ctx : List (Option String)) : Except String String := do
  let a := e.getAppArgs
  let t := a[1]!
  unless intModuleType t && a[2]! == t do throw "unsupported IntModule scalar carrier"
  let d := a[3]!
  unless d.isAppOfArity ``instHSMul 3 && d.getAppArgs[0]! == a[0]! &&
      d.getAppArgs[1]! == t do throw "custom IntModule scalar action"
  let scalar ← emit a[4]! ctx
  let value ← emit a[5]! ctx
  if a[0]!.isConstOf ``Nat &&
      intModulePath t d.appArg! [`Lean.Grind.NatModule.nsmul,`Lean.Grind.IntModule.toNatModule] then
    return s!"bridge_intmodule_nsmul {scalar} {value}"
  if a[0]!.isConstOf ``Int && intModulePath t d.appArg! [`Lean.Grind.IntModule.zsmul] then
    return s!"bridge_intmodule_zsmul {scalar} {value}"
  throw "unsupported IntModule scalar dictionary"

def emitIntModule (emit : Expr → List (Option String) → Except String String)
    (e t : Expr) (fn : Name) (ctx : List (Option String)) : Except String String := do
  let args := e.getAppArgs
  if fn == ``Neg.neg && args.size == 3 && args[0]! == t &&
      intModulePath t args[1]! [`Lean.Grind.AddCommGroup.toNeg,`Lean.Grind.IntModule.toAddCommGroup] then
    return s!"(- {← emit args[2]! ctx})"
  if fn == ``OfNat.ofNat && args.size == 3 && args[0]! == t &&
      args[1]!.rawNatLit? == some 0 &&
      intModulePath t args[2]! [`Zero.toOfNat0,`Lean.Grind.AddCommMonoid.toZero,
        `Lean.Grind.NatModule.toAddCommMonoid,`Lean.Grind.IntModule.toNatModule] then
    return s!"(0::{← ty t})"
  if args.size == 6 && args[2]! == t then
    for (name,op,path) in [
        (``HAdd.hAdd,"+",[`instHAdd,`Lean.Grind.AddCommMonoid.toAdd,
          `Lean.Grind.NatModule.toAddCommMonoid,`Lean.Grind.IntModule.toNatModule]),
        (``HSub.hSub,"-",[`instHSub,`Lean.Grind.AddCommGroup.toSub,
          `Lean.Grind.IntModule.toAddCommGroup])] do
      if fn == name && args[0]! == t && args[1]! == t && intModulePath t args[3]! path then
        return s!"({← emit args[4]! ctx} {op} {← emit args[5]! ctx})"
  throw s!"unsupported IntModule operation or dictionary ({fn}): {e}"

def emitField (emit : Expr → List (Option String) → Except String String)
    (e t : Expr) (fn : Name) (ctx : List (Option String)) : Except String String := do
  if t == mkFVar ⟨`bridgeOrderedField⟩ && e.getAppNumArgs == 4 then
    let d := e.getAppArgs[1]!
    for (name,dict,op) in [(``LT.lt,`bridgeLT,"<"), (``GT.gt,`bridgeLT,">"),
        (``LE.le,`bridgeLE,"\\<le>"), (``GE.ge,`bridgeLE,"\\<ge>")] do
      if fn == name && d == mkFVar ⟨dict⟩ then
        return s!"({← emit e.appFn!.appArg! ctx} {op} {← emit e.appArg! ctx})"
  let args := e.getAppArgs
  if fn == ``OfNat.ofNat && args.size == 3 then
    let d := args[2]!
    let some n := args[1]!.rawNatLit? | throw "nonliteral field numeral"
    let zero := [`Zero.toOfNat0,`Lean.Grind.AddCommMonoid.toZero,`Lean.Grind.NatModule.toAddCommMonoid,
      `Lean.Grind.Semiring.toNatModule] ++ semiringPath
    if (n == 0 && fieldPath t d zero) ||
        (d.isAppOfArity `Lean.Grind.Semiring.ofNat 3 && d.appArg! == args[1]! &&
          fieldPath t d.appFn! (`Lean.Grind.Semiring.ofNat :: semiringPath)) then
      return s!"({n}::{← ty t})"
  if args.size == 3 then
    if fn == ``Nat.cast && fieldPath t args[1]! (`Lean.Grind.Semiring.natCast :: semiringPath) then
      return s!"(of_nat {← emit args[2]! ctx}::{← ty t})"
    if fn == ``Int.cast && fieldPath t args[1]! (`Lean.Grind.Ring.intCast :: ringPath) then
      return s!"(of_int {← emit args[2]! ctx}::{← ty t})"
    if fn == ``Inv.inv && fieldPath t args[1]! [`Lean.Grind.Field.toInv] then
      return s!"(inverse {← emit args[2]! ctx})"
    if fn == ``Neg.neg && fieldPath t args[1]! (`Lean.Grind.Ring.toNeg :: ringPath) then
      return s!"(- {← emit args[2]! ctx})"
  if args.size == 6 && args[2]! == t then
    for (name,op,path) in [
        (``HAdd.hAdd,"+",[`instHAdd,`Lean.Grind.Semiring.toAdd] ++ semiringPath),
        (``HMul.hMul,"*",[`instHMul,`Lean.Grind.Semiring.toMul] ++ semiringPath),
        (``HSub.hSub,"-",[`instHSub,`Lean.Grind.Ring.toSub] ++ ringPath),
        (``HDiv.hDiv,"/",[`instHDiv,`Lean.Grind.Field.toDiv]),
        (``HPow.hPow,"^",`Lean.Grind.Semiring.npow :: semiringPath)] do
      if fn == name && args[1]! == (if op == "^" then mkConst ``Nat else t) && fieldPath t args[3]! path then
        return s!"({← emit args[4]! ctx} {op} {← emit args[5]! ctx})"
  throw "unsupported field operation or dictionary"

private inductive ArrayLowering where
  | foldl (f init xs start stop : Expr)
  | foldr (f init xs start stop : Expr)
  | flatMap (f xs : Expr)
  | filterMap (f xs start stop : Expr)

private def arrayLowering? (fn : Name) (args : List Expr) : Option ArrayLowering :=
  match fn, args with
  | ``Array.foldl, [_,_,f,init,xs,start,stop] => some (.foldl f init xs start stop)
  | ``Array.foldr, [_,_,f,init,xs,start,stop] => some (.foldr f init xs start stop)
  | ``Array.flatMap, [_,_,f,xs] => some (.flatMap f xs)
  | ``Array.filterMap, [_,_,f,xs,start,stop] => some (.filterMap f xs start stop)
  | _, _ => none

private def emitArrayLowering (op : ArrayLowering) (ctx : List (Option String))
    (emitExpr : Expr → List (Option String) → Except String String) : Except String String := do
  match op with
  | .foldl f init xs start stop =>
    return s!"(foldl {← emitExpr f ctx} {← emitExpr init ctx} (drop {← emitExpr start ctx} (take {← emitExpr stop ctx} {← emitExpr xs ctx})))"
  | .foldr f init xs start stop =>
    return s!"(foldr {← emitExpr f ctx} (drop {← emitExpr stop ctx} (take {← emitExpr start ctx} {← emitExpr xs ctx})) {← emitExpr init ctx})"
  | .flatMap f xs =>
    return s!"(concat (map {← emitExpr f ctx} {← emitExpr xs ctx}))"
  | .filterMap f xs start stop =>
    let input := s!"(drop {← emitExpr start ctx} (take {← emitExpr stop ctx} {← emitExpr xs ctx}))"
    return s!"(map the (filter (\\<lambda>v. v \\<noteq> None) (map {← emitExpr f ctx} {input})))"

def literalStringCharAtByteOffset? (value : String) (byteOffset : Nat) : Option Nat :=
  let utf8ByteSize (char : Char) :=
    let code := char.toNat
    if code ≤ 0x7f then 1 else if code ≤ 0x7ff then 2 else if code ≤ 0xffff then 3 else 4
  let rec go (chars : List Char) (offset : Nat) : Option Nat :=
    match chars with
    | [] => none
    | char :: rest =>
      if offset == byteOffset then some char.toNat
      else go rest (offset + utf8ByteSize char)
  go value.toList 0

private def literalStringPosGet? (e : Expr) : Option (String × Nat × Nat) := do
  unless e.isAppOfArity ``String.Pos.get 3 do none
  let args := e.getAppArgs
  let .lit (.strVal value) := args[0]! | none
  let pos := args[1]!
  unless pos.isAppOfArity ``String.pos 3 do none
  let posArgs := pos.getAppArgs
  unless posArgs[0]!.consumeMData == args[0]!.consumeMData do none
  let raw := posArgs[1]!
  unless raw.isAppOfArity ``String.Pos.Raw.mk 1 do none
  let some byteOffset := literalNatValue? raw.getAppArgs[0]! | none
  let some code := literalStringCharAtByteOffset? value byteOffset | none
  pure (value, byteOffset, code)

private partial def collectStringPosGetsCore (e : Expr) (found : Array Expr)
    (seen : Std.HashSet Expr) : Array Expr × Std.HashSet Expr := Id.run do
  if seen.contains e then return (found, seen)
  let seen := seen.insert e
  if e.isAppOfArity ``String.Pos.get 3 then return (found.push e, seen)
  match e with
  | .app f x =>
      let (found, seen) := collectStringPosGetsCore f found seen
      return collectStringPosGetsCore x found seen
  | .forallE _ t b _ | .lam _ t b _ =>
      let (found, seen) := collectStringPosGetsCore t found seen
      return collectStringPosGetsCore b found seen
  | .letE _ t v b _ =>
      let (found, seen) := collectStringPosGetsCore t found seen
      let (found, seen) := collectStringPosGetsCore v found seen
      return collectStringPosGetsCore b found seen
  | .mdata _ x | .proj _ _ x => return collectStringPosGetsCore x found seen
  | _ => return (found, seen)

private def collectStringPosGets (e : Expr) : Array Expr :=
  (collectStringPosGetsCore e #[] {}).1

private partial def lowerLiteralStringPosGets (e : Expr) : Except String Expr := do
  if e.isAppOfArity ``String.Pos.get 3 then
    let some (_, byteOffset, _) := literalStringPosGet? e
      | throw "unsupported String.Pos.get literal or UTF-8 byte offset"
    let marker := mkFVar ⟨.str .anonymous "stringPosGet"⟩
    return mkApp2 marker e.getAppArgs[0]! (mkNatLit byteOffset)
  match e with
  | .app f x => return mkApp (← lowerLiteralStringPosGets f) (← lowerLiteralStringPosGets x)
  | .forallE name type body binderInfo =>
    return .forallE name (← lowerLiteralStringPosGets type) (← lowerLiteralStringPosGets body) binderInfo
  | .lam name type body binderInfo =>
    return .lam name (← lowerLiteralStringPosGets type) (← lowerLiteralStringPosGets body) binderInfo
  | .letE name type value body nondep =>
    return .letE name (← lowerLiteralStringPosGets type) (← lowerLiteralStringPosGets value)
      (← lowerLiteralStringPosGets body) nondep
  | .mdata data value => return .mdata data (← lowerLiteralStringPosGets value)
  | .proj type index value => return .proj type index (← lowerLiteralStringPosGets value)
  | _ => return e

set_option maxHeartbeats 1000000 in
partial def emit (e : Expr) (ctx : List (Option String) := []) : Except String String := do
  if let some (i,args) := categoryProjection? e `CategoryTheory.Category.id 3 then
    let x ← emit args[2]! ctx
    return categoryMorphism x x s!"(bridge_category_id{i} {x})"
  if let some (i,args) := categoryProjection? e `CategoryTheory.Category.comp 7 then
    let x ← emit args[2]! ctx
    let y ← emit args[3]! ctx
    let z ← emit args[4]! ctx
    let f ← emit args[5]! ctx
    let g ← emit args[6]! ctx
    return categoryMorphism x z s!"(bridge_category_comp{i} {x} {y} {z} {categoryPayload f} {categoryPayload g})"
  if e.getAppFn == mkFVar ⟨.str .anonymous "stringPosGet"⟩ then
    let args := e.getAppArgs
    unless args.size == 2 do throw "invalid literal String.Pos.get marker"
    return s!"(the (bridge_string_pos_get {← emit args[0]! ctx} {← emit args[1]! ctx}))"
  let e := (Bridge.PointwiseLattice.lowerRelationApp? e).getD e
  let e := (Bridge.PointwiseLattice.lower? e).getD e
  if e.isConstOf `Lean.Grind.CommRing.Mon.unit then return "[]"
  if e.isAppOfArity `Lean.Grind.CommRing.Power.mk 2 then
    return s!"({← emit e.getAppArgs[0]! ctx}, {← emit e.getAppArgs[1]! ctx})"
  if e.isAppOfArity `Lean.Grind.CommRing.Mon.mult 2 then
    return s!"({← emit e.getAppArgs[0]! ctx} # {← emit e.getAppArgs[1]! ctx})"
  if e.isAppOfArity `Lean.Grind.CommRing.Mon.revlex 2 then
    return s!"(bridge_mon_revlex {← emit e.getAppArgs[0]! ctx} {← emit e.getAppArgs[1]! ctx})"
  if e.isAppOfArity `Lean.Grind.CommRing.Mon.divides 2 then
    return s!"(bridge_mon_divides {← emit e.getAppArgs[0]! ctx} {← emit e.getAppArgs[1]! ctx})"
  if e.isAppOfArity `Lean.Grind.CommRing.Mon.div 2 then
    return s!"(bridge_mon_div {← emit e.getAppArgs[0]! ctx} {← emit e.getAppArgs[1]! ctx})"
  if e.isAppOfArity `Lean.Grind.CommRing.Mon.lcm 2 then
    return s!"(bridge_mon_lcm {← emit e.getAppArgs[0]! ctx} {← emit e.getAppArgs[1]! ctx})"
  match e with
  | .mdata metadata a =>
    if metadata.getBool logicalImplicationKey then
      let .forallE _ antecedent consequent _ := a | throw "invalid logical implication marker"
      return s!"({← emit antecedent ctx} \\<longrightarrow> {← emit consequent (none :: ctx)})"
    emit a ctx
  | .bvar i =>
    let some (some x) := ctx[i]? | throw "dependent proof or loose variable"
    return x
  | .forallE _ a b _ =>
    if carrierBinder a then
      if let .forallE _ classType _ _ := b then
        if classType.isAppOfArity ``Lean.Order.CompleteLattice 1 &&
            classType.appArg! == mkBVar 0 then
          let i := ctx.length
          let typeTag := mkFVar ⟨.str (.num .anonymous i) "abstractCompleteType"⟩
          let dictTag := mkFVar ⟨.str (.num .anonymous i) "abstractCompleteDict"⟩
          let .forallE _ _ rest _ := b.instantiate1 typeTag | throw "missing complete-lattice dictionary"
          let inner := (rest.instantiate1 dictTag).liftLooseBVars 0 2
          -- A CompleteLattice instance makes its carrier nonempty, so use
          -- the full Isabelle type with the matching class constraint.
          return ← emit inner (none :: none :: ctx)
    if a.isAppOfArity ``Lean.Order.Heyting 2 then
      let heytingArgs := a.getAppArgs
      if let some i := abstractCompletePairIndex? heytingArgs[0]! heytingArgs[1]! then
        let evidence := mkFVar ⟨.str (.num .anonymous (ctx.length)) "abstractHeytingEvidence"⟩
        let inner := (b.instantiate1 evidence).liftLooseBVars 0 1
        let kind := s!"'a{i}::complete_lattice"
        let preserves := s!"(\\<forall>a::{kind}. (\\<forall>S::{kind} set. inf a (Sup S) = Sup (image (inf a) S)))"
        return s!"({preserves} \\<longrightarrow> {← emit inner (none :: ctx)})"
    -- Keep the two ring hypotheses used by grind in the translated theorem.
    -- IsCharP α 0 says natural casts are injective at zero; NoNatZeroDivisors
    -- says multiplication by a nonzero natural is injective. Both remain
    -- explicit assumptions, so the HOL ring is not strengthened to a domain.
    if a.isAppOfArity `Lean.Grind.IsCharP 3 &&
        fieldZeroChar a.getAppArgs[0]! a then
      let t := a.getAppArgs[0]!
      let i := ctx.length
      let tag := mkFVar ⟨.str (.num .anonymous i) "bridgeCharZero"⟩
      let inner := (b.instantiate1 tag).liftLooseBVars 0 1
      let some (_,trivial) := ringKind? t | throw "unsupported characteristic carrier"
      if trivial then return s!"(False \\<longrightarrow> {← emit inner (none :: ctx)})"
      let kind ← ty t
      return s!"((\\<forall>n::nat. ((of_nat n::{kind}) = (0::{kind}) \\<longrightarrow> n = 0)) \\<longrightarrow> {← emit inner (none :: ctx)})"
    if a.isAppOfArity `Lean.Grind.NoNatZeroDivisors 2 &&
        fieldZeroChar a.getAppArgs[0]! a then
      let t := a.getAppArgs[0]!
      let i := ctx.length
      let tag := mkFVar ⟨.str (.num .anonymous i) "bridgeNoNatZeroDivisors"⟩
      let inner := (b.instantiate1 tag).liftLooseBVars 0 1
      let some (_,trivial) := ringKind? t | throw "unsupported natural zero-divisor carrier"
      if trivial then return s!"(True \\<longrightarrow> {← emit inner (none :: ctx)})"
      let kind ← ty t
      return s!"((\\<forall>n::nat. (\\<forall>x::{kind}. n \\<noteq> 0 \\<longrightarrow> ((of_nat n::{kind}) * x = (0::{kind}) \\<longrightarrow> x = (0::{kind})))) \\<longrightarrow> {← emit inner (none :: ctx)})"
    if a.isAppOfArity `Lean.Grind.NoNatZeroDivisors 2 &&
        intModuleType a.getAppArgs[0]! &&
        intModulePath a.getAppArgs[0]! a.getAppArgs[1]! [`Lean.Grind.IntModule.toNatModule] then
      let t := a.getAppArgs[0]!
      let tag := mkFVar ⟨.str (.num .anonymous (ctx.length)) "bridgeIntModuleNoNatZeroDivisors"⟩
      let inner := (b.instantiate1 tag).liftLooseBVars 0 1
      let kind ← ty t
      let property := s!"(\\<forall>k::nat. (\\<forall>x y::{kind}. k \\<noteq> 0 \\<longrightarrow> bridge_intmodule_nsmul k x = bridge_intmodule_nsmul k y \\<longrightarrow> x = y))"
      return s!"({property} \\<longrightarrow> {← emit inner (none :: ctx)})"
    -- PLift is a one-field wrapper. Retain the carrier guard of its field.
    if a.isAppOfArity ``PLift 1 then
      return ← emit (mkForall .anonymous .default a.appArg! b) ctx
    -- Check equations in one fiber using arbitrary total extensions of
    -- the branch functions. The codomain is shared across all indices.
    if let .forallE _ dom cod _ := a then
      let arity := if dom.isAppOfArity ``Fin 1 && cod.isSort && cod != mkSort .zero then 1
        else if dom.isConstOf ``Nat && cod.isForall && cod.bindingDomain!.isAppOfArity ``Fin 1 &&
            cod.bindingBody!.isSort && cod.bindingBody! != mkSort .zero then 2 else 0
      if arity != 0 then
        let marker := mkFVar ⟨.str (.num .anonymous arity) "finFiber"⟩
        let inner := (b.instantiate1 marker).liftLooseBVars 0 1
        let inner := inner.replace fun e => if e.isApp && e.getAppFn.isLambda then some e.headBeta else none
        let inner := inner.replace fun e =>
          if e.isLambda && arity == 1 && e.bindingBody! == mkApp marker (mkBVar 0) then some marker
          else if e.isLambda && arity == 2 && e.bindingBody!.isLambda &&
              e.bindingBody!.bindingBody! == mkApp2 marker (mkBVar 1) (mkBVar 0) then some marker
          else none
        let mut goal := inner
        while goal.isForall do
          let mut branch := goal.bindingDomain!
          if (branch.find? (· == marker)).isSome then
            while branch.isForall do
              let arg := branch.bindingDomain!
              unless arg.isConstOf ``Nat || arg.isAppOfArity ``Fin 1 ||
                  (arg.getAppFn == marker && arg.getAppNumArgs == arity) do
                throw "unsupported indexed argument"
              branch := branch.bindingBody!
            unless branch.getAppFn == marker && branch.getAppNumArgs == arity do
              throw "unsupported indexed premise"
          goal := goal.bindingBody!
        unless goal.isAppOfArity ``Eq 3 && goal.getAppArgs[0]!.getAppFn == marker &&
            [``Fin.cases, ``Fin.lastCases, ``Fin.addCases, ``Fin.induction, ``Fin.reverseInduction,
              ``Fin.succRecOn].contains (goal.appFn!.appArg!.getAppFn.constName?.getD .anonymous) do
          throw "unsupported indexed motive"
        let erased := inner.replace fun e =>
          if e.getAppFn == marker && e.getAppNumArgs == arity then
            some (mkFVar ⟨.str (.num .anonymous 0) "finFiber"⟩)
          else none
        return ← emit erased (none :: ctx)
    if a.consumeMData == mkSort .zero then
      let i := ctx.length
      let tag := mkFVar ⟨.str (.num .anonymous i) "propParam"⟩
      let inner ← emit ((b.instantiate1 tag).liftLooseBVars 0 1) (none :: ctx)
      return s!"(\\<forall>x{i}::bool. {inner})"
    if proofDomain a then
      let premise ← emit a ctx
      let body ← emit (b.instantiate1 (mkConst ``Unit.unit)) ctx
      return s!"({premise} \\<longrightarrow> {body})"
    if let .forallE _ premise dst _ := a then
      if proofDomain premise && (dst.isAppOfArity ``List 1 || dst.isAppOfArity ``Fin 1) && !dst.hasLooseBVar 0 then
        -- A function from a proof has one value when the premise
        -- holds. Use a unique unused representative otherwise.
        let i := ctx.length
        let x := s!"choice{i}"
        let (kind,g) ← domainGuard (fun v c => emit v c) (dst.lowerLooseBVars 1 1) x ctx
        let pred ← emit premise ctx
        let guard' := s!"(if {pred} then {g.getD "True"} else {x} = undefined)"
        let tag := mkFVar ⟨.str (.num .anonymous i) "proofValue"⟩
        let inner ← emit ((b.instantiate1 tag).liftLooseBVars 0 1) (none :: ctx)
        return s!"(\\<forall>{x}::{kind}. {guard'} \\<longrightarrow> {inner})"
    if a.isAppOfArity ``Decidable 1 then return ← emit b (none :: ctx)
    if a.isAppOfArity ``Inhabited 1 then
      let i := ctx.length
      let x := s!"fallback{i}"
      let (kind,g) ← domainGuard (fun v c => emit v c) a.appArg! x ctx
      let tag := mkFVar ⟨.str (.num .anonymous i) "defaultValue"⟩
      let inner ← emit ((b.instantiate1 tag).liftLooseBVars 0 1) (none :: ctx)
      let body := match g with
        | none => inner
        | some test => s!"{test} \\<longrightarrow> {inner}"
      return s!"(\\<forall>{x}::{kind}. {body})"
    if a.isAppOfArity ``LE 1 || a.isAppOfArity ``LT 1 then
      let i := ctx.length
      let (kind,_) ← domainGuard (fun v c => emit v c) a.appArg! "oa" ctx
      let op := if a.isAppOf ``LE then "ordLE" else "ordLT"
      let marker := mkFVar ⟨.str (.num .anonymous i) op⟩
      let body := (b.instantiate1 marker).liftLooseBVars 0 1
      return s!"(\\<forall>{op}{i}::({kind} \\<Rightarrow> {kind} \\<Rightarrow> bool). {← emit body (none :: ctx)})"
    if a.isAppOfArity ``Ord 1 then
      let i := ctx.length
      let (kind,_) ← domainGuard (fun v c => emit v c) a.appArg! s!"ordArg{i}" ctx
      let tag := mkFVar ⟨.str (.num .anonymous i) "customOrd"⟩
      let body := (b.instantiate1 tag).liftLooseBVars 0 1
      return s!"(\\<forall>ord{i}::({kind} \\<Rightarrow> {kind} \\<Rightarrow> bridge_order). {← emit body (none :: ctx)})"
    if a.isAppOfArity ``LawfulBEq 2 then
      if let .fvar ⟨.str (.num .anonymous i) "customBEq"⟩ := a.appArg! then
        -- The law may follow premises that already mention the comparator.
        -- Retain those premises and state the law on the source domain.
        let t := a.appFn!.appArg!
        let (_,gx) ← domainGuard (fun v c => emit v c) t "lhs" ctx
        let (_,gy) ← domainGuard (fun v c => emit v c) t "rhs" ctx
        let eq := s!"(cmp{i} lhs rhs = (lhs = rhs))"
        let law := [gx,gy].foldr (init := eq) fun g rest =>
          match g with
          | none => rest
          | some test => s!"{test} \\<longrightarrow> {rest}"
        let tag := mkFVar ⟨.str (.num .anonymous i) "lawfulBEq"⟩
        let body := b.replace fun v => if v == a.appArg! then some tag else none
        return s!"((\\<forall>lhs rhs. {law}) \\<longrightarrow> {← emit body (none :: ctx)})"
    -- Only discharge the pair when the law concerns this exact dictionary.
    -- Keep both slots for de Bruijn references to the surrounding scope.
    if a.isAppOfArity ``BEq 1 then
      if let .forallE _ law _ _ := b then
        if law.isAppOfArity ``LawfulBEq 2 && law.appArg! == mkBVar 0 &&
            law.appFn!.appArg! == a.appArg!.liftLooseBVars 0 1 then
          let tag := mkFVar ⟨.str (.num .anonymous ctx.length) "lawfulBEq"⟩
          let inner := (b.instantiate1 tag).liftLooseBVars 0 1
          let .forallE _ _ rest _ := inner | throw "missing equality law"
          return ← emit rest (none :: none :: ctx)
      -- A bare BEq dictionary need not implement equality. Quantify its
      -- comparison function, and expose it only at recognized BEq uses.
      let i := ctx.length
      let (kind,_) ← domainGuard (fun v c => emit v c) a.appArg! s!"cmpArg{i}" ctx
      let tag := mkFVar ⟨.str (.num .anonymous i) "customBEq"⟩
      let body := (b.instantiate1 tag).liftLooseBVars 0 1
      return s!"(\\<forall>cmp{i}::({kind} \\<Rightarrow> {kind} \\<Rightarrow> bool). {← emit body (none :: ctx)})"
    if carrierBinder a && ctx.isEmpty then
      let categoryIndex := ctx.length
      if let some (categoryIndices, categoryBody, consumed) := categoryBodies? e categoryIndex then
        let inner ← emit categoryBody (List.replicate consumed none)
        let assumptions := categoryIndices.map fun i =>
          categoryClassAssumption i (categoryUsesDirectOperation categoryBody i)
        return assumptions.foldr (fun premise rest => s!"({premise} \\<longrightarrow> {rest})") inner
      if let some body := intModuleBodies? b then
        return ← emit body [none,none]
      if let some (main,singleton) := ringBodies? b then
        return s!"({← emit main [none,none]} \\<and> {← emit singleton [none,none]})"
      if let .forallE _ cls rest _ := b then
        if cls.isAppOfArity `Lean.Grind.IntModule 1 && cls.appArg! == mkBVar 0 &&
            hasNestedIntModuleBinder rest then
          throw "multiple IntModule dictionaries are unsupported"
        if cls.isAppOfArity `Lean.Grind.Field 1 && cls.appArg! == mkBVar 0 then
          let t := mkFVar ⟨`bridgeField⟩
          let body := rest.instantiateRev #[t,mkFVar ⟨`bridgeFieldDict⟩]
          if let some ordered := orderedFieldBody? t body then
            return ← emit ordered (List.replicate 7 none)
          if let .forallE _ law inner _ := body then
            if fieldZeroChar t law then
              let typed := inner.replace fun x => if x == t then some (mkFVar ⟨`bridgeFieldZero⟩) else none
              return ← emit typed [none,none,none]
            -- In a field the positive characteristic is the least
            -- positive integer whose image is zero. Bound expansion.
            if law.isAppOfArity `Lean.Grind.IsCharP 3 && law.getAppArgs[0]! == t &&
                fieldPath t law.getAppArgs[1]! semiringPath && law.appArg!.isAppOfArity ``OfNat.ofNat 3 then
              if let some p := law.appArg!.appFn!.appArg!.rawNatLit? then
                if p > 0 && p ≤ 64 && law.appArg!.appArg! == mkApp (mkConst ``instOfNatNat) (mkRawNatLit p) then
                  let mut tests := s!"({p}::'f::field) = 0"
                  for j in [2:p] do tests := tests ++ s!" \\<and> ({j}::'f::field) \\<noteq> 0"
                  return s!"(({tests}) \\<longrightarrow> {← emit inner [none,none,none]})"
          return ← emit body [none,none]
    if carrierBinder a then
      -- Eliminate a quantified type constrained by equality to an outer
      -- type. The second binder is proof irrelevant. Preserve both slots.
      if let .forallE _ eq _ _ := b then
        if eq.isAppOfArity ``Eq 3 && eq.appFn!.appFn!.appArg! == a then
          let lhs := eq.appFn!.appArg!
          let rhs := eq.appArg!
          if lhs == mkBVar 0 || rhs == mkBVar 0 then
            let other := if lhs == mkBVar 0 then rhs else lhs
            if !other.hasLooseBVar 0 then
              let body := (b.instantiate1 (other.lowerLooseBVars 1 1)).liftLooseBVars 0 1
              let .forallE _ _ rest _ := body | throw "missing type equality"
              return ← emit rest (none :: none :: ctx)
      let i := ctx.length
      let marker := mkFVar ⟨.num .anonymous i⟩
      let body := (b.instantiate1 marker).liftLooseBVars 0 1
      return s!"(\\<forall>A{i}::'a{i} set. {← emit body (none :: ctx)})"
    let x := s!"x{ctx.length}"
    if guardedType a || (ty a).isOk then
      let (t,g) ← domainGuard (fun v c => emit v c) a x ctx
      let out ← emit b (some x :: ctx)
      if let some test := g then return s!"(\\<forall>{x}::{t}. {test} \\<longrightarrow> {out})"
      return s!"(\\<forall>{x}::{t}. {out})"
    return s!"({← emit a ctx} \\<longrightarrow> {← emit b (none :: ctx)})"
  | .lam _ t b _ =>
    let x := s!"x{ctx.length}"
    let (kind,guard?) ← domainGuard (fun v c => emit v c) t x ctx
    let value ← emit b (some x :: ctx)
    if let some test := guard? then
      return s!"(\\<lambda>{x}::{kind}. if {test} then {value} else undefined)"
    return s!"(\\<lambda>{x}::{kind}. {value})"
  | .letE _ t v b _ =>
    -- Machine values are natural bit patterns. A local binding shares the
    -- translated value without adding a new universal or a range premise.
    if (machineType? t).isSome then
      let x := s!"x{ctx.length}"
      return s!"(let {x} = ({← emit v ctx} :: nat) in {← emit b (some x :: ctx)})"
    if let .ok kind := ty t then
      let x := s!"x{ctx.length}"
      return s!"(let {x} = ({← emit v ctx} :: {kind}) in {← emit b (some x :: ctx)})"
    emit (b.instantiate1 v) ctx
  | .lit (.strVal value) =>
    let codes := value.toList.map fun c => toString c.toNat
    return "([" ++ String.intercalate "," codes ++ "]::nat list)"
  | .lit (.natVal n) => return s!"({n}::nat)"
  | _ =>
    let args := e.getAppArgs
    let fn := e.getAppFn.constName?.getD .anonymous
    if e.getAppFn == pointwiseMarker "abstractCompleteJoin" then
      unless args.size == 4 do throw "invalid pointwise join marker"
      return s!"(sup {← emit args[2]! ctx} {← emit args[3]! ctx})"
    if e.getAppFn == pointwiseMarker "abstractCompleteMeet" then
      unless args.size == 4 do throw "invalid pointwise meet marker"
      return s!"(inf {← emit args[2]! ctx} {← emit args[3]! ctx})"
    if e.getAppFn == pointwiseMarker "abstractCompleteTop" then
      unless args.size == 2 do throw "invalid pointwise top marker"
      return s!"(top::{← ty args[0]!})"
    if e.getAppFn == pointwiseMarker "abstractCompleteBot" then
      unless args.size == 2 do throw "invalid pointwise bottom marker"
      return s!"(bot::{← ty args[0]!})"
    if e.getAppFn == pointwiseMarker "abstractCompleteOfProp" then
      unless args.size == 3 do throw "invalid pointwise ofProp marker"
      let kind ← ty args[0]!
      return s!"(if {← emit args[2]! ctx} then (top::{kind}) else (bot::{kind}))"
    if e.getAppFn == pointwiseMarker "abstractCompleteHimp" then
      unless args.size == 4 do throw "invalid pointwise implication marker"
      let kind ← ty args[0]!
      let left ← emit args[2]! ctx
      let right ← emit args[3]! ctx
      let value := s!"latticeValue{ctx.length}"
      return "(Sup {" ++ value ++ "::" ++ kind ++ ". inf " ++ left ++ " " ++ value ++
        " \\<le> " ++ right ++ "})"
    if fn == ``Lean.Order.bot && args.size == 2 then
      if let some i := abstractCompleteCCPOIndex? args[0]! args[1]! then
        return s!"(bot::'a{i}::complete_lattice)"
    if (fn == ``Lean.Order.CompleteLattice.sup || fn == ``Lean.Order.inf) && args.size == 3 then
      unless hasSupportedCompleteLattice args[0]! args[1]! do
        throw "unsupported complete lattice predicate dictionary"
      let kind ← ty args[0]!
      let carrier := match carrier? args[0]! with
        | some (domain, _) => domain
        | none => "UNIV"
      let predicate ← emit args[2]! ctx
      let value := s!"latticeValue{ctx.length}"
      let operation := if fn == ``Lean.Order.CompleteLattice.sup then "Sup" else "Inf"
      return "(" ++ operation ++ " {" ++ value ++ "::" ++ kind ++ ". " ++ value ++
        " \\<in> " ++ carrier ++ " \\<and> (" ++ predicate ++ " " ++ value ++ ")})"
    if args.size >= 2 && (abstractCompletePairIndex? args[0]! args[1]!).isSome then
      let kind ← ty args[0]!
      if fn == ``Lean.Order.join && args.size == 4 then
        return s!"(sup {← emit args[2]! ctx} {← emit args[3]! ctx})"
      if fn == ``Lean.Order.meet && args.size == 4 then
        return s!"(inf {← emit args[2]! ctx} {← emit args[3]! ctx})"
      if fn == ``Lean.Order.top && args.size == 2 then return s!"(top::{kind})"
      if fn == ``Lean.Order.CompleteLattice.ofProp && args.size == 3 then
        return s!"(if {← emit args[2]! ctx} then (top::{kind}) else (bot::{kind}))"
      if fn == ``Lean.Order.iSup && args.size == 4 then
        let index := s!"latticeIndex{ctx.length}"
        let value := s!"latticeValue{ctx.length}"
        let (indexKind, guard?) ← domainGuard (fun v c => emit v c) args[2]! index ctx
        let f ← emit args[3]! ctx
        let set := match guard? with
          | none => s!"(range ({f}))"
          | some guard => "{" ++ value ++ "::" ++ kind ++ ". \\<exists>" ++ index ++ "::" ++ indexKind ++
              ". " ++ guard ++ " \\<and> " ++ value ++ " = (" ++ f ++ " " ++ index ++ ") }"
        return s!"(Sup {set})"
      if fn == ``Lean.Order.iInf && args.size == 4 then
        let index := s!"latticeIndex{ctx.length}"
        let value := s!"latticeValue{ctx.length}"
        let (indexKind, guard?) ← domainGuard (fun v c => emit v c) args[2]! index ctx
        let f ← emit args[3]! ctx
        let set := match guard? with
          | none => s!"(range ({f}))"
          | some guard => "{" ++ value ++ "::" ++ kind ++ ". \\<exists>" ++ index ++ "::" ++ indexKind ++
              ". " ++ guard ++ " \\<and> " ++ value ++ " = (" ++ f ++ " " ++ index ++ ") }"
        return s!"(Inf {set})"
      if fn == ``Lean.Order.himp && args.size == 4 then
        let left ← emit args[2]! ctx
        let right ← emit args[3]! ctx
        let value := s!"latticeValue{ctx.length}"
        return "(Sup {" ++ value ++ "::" ++ kind ++ ". inf " ++ left ++ " " ++ value ++
          " \\<le> " ++ right ++ "})"
    if let .fvar ⟨.str (.num .anonymous i) "propParam"⟩ := e then return s!"x{i}"
    if let .app (.fvar ⟨.str (.num .anonymous i) "proofValue"⟩) _ := e then
      return s!"choice{i}"
    if let .fvar ⟨.str (.num (.num .anonymous i) count) "ctorIndex"⟩ := e.getAppFn then
      let args := e.getAppArgs
      unless args.size == count + 1 do throw "missing constructor index argument"
      let mut alts := #[]
      for j in [:args.size - 1] do
        let .lit (.natVal arity) := args[j]! | throw "invalid constructor index metadata"
        let slots := String.join (List.replicate arity " _")
        alts := alts.push s!"BridgeC{i}_{j}{slots} => ({j}::nat)"
      return "(case " ++ (← emit args.back! ctx) ++ " of " ++ String.intercalate " | " alts.toList ++ ")"
    if let .fvar ⟨.str (.num (.num .anonymous i) j) "field"⟩ := e.getAppFn then
      unless e.getAppNumArgs == 1 do throw "invalid projection"
      return s!"(bridge_field{i}_{j} {← emit e.appArg! ctx})"
    if e.getAppFn == mkFVar ⟨.str .anonymous "rtc"⟩ then
      let [a,r,x,y] := e.getAppArgs.toList | throw "partially applied closure"
      let some (domain,_) := carrier? a | throw "unsupported closure carrier"
      return s!"(bridge_rtc {domain} {← emit r ctx} {← emit x ctx} {← emit y ctx})"
    if let .fvar ⟨.str (.num .anonymous i) "treeRel"⟩ := e.getAppFn then
      let args ← e.getAppArgs.toList.mapM fun arg => emit arg ctx
      return "(" ++ String.intercalate " " (s!"bridge_rel{i}" :: args) ++ ")"
    if e.getAppFn == mkFVar ⟨.str .anonymous "interp"⟩ then
      let args ← e.getAppArgs.toList.mapM fun arg => emit arg ctx
      return "(" ++ String.intercalate " " ("bridge_interp" :: args) ++ ")"
    if let .fvar ⟨.str (.num .anonymous i) "treeOp"⟩ := e.getAppFn then
      let args ← e.getAppArgs.toList.mapM fun arg => emit arg ctx
      return "(" ++ String.intercalate " " (s!"bridge_tree_op{i}" :: args) ++ ")"
    if let .fvar ⟨.str (.num (.num .anonymous i) j) "ctor"⟩ := e.getAppFn then
      let args ← e.getAppArgs.toList.mapM fun arg => emit arg ctx
      return "(" ++ String.intercalate " " (s!"BridgeC{i}_{j}" :: args) ++ ")"
    if e.isApp && e.getAppFn.isLambda then
      if let .ok result := emit e.headBeta ctx then return result
    if e.isApp && (e.getAppFn.isBVar || e.getAppFn.isLambda) then
      return s!"({← emit e.appFn! ctx} {← emit e.appArg! ctx})"
    -- Eta-expand known partial applications through the ordinary lambda
    -- renderer, including its guards for potentially empty source types.
    let eta := fun (domain : Expr) =>
      mkLambda .anonymous .default domain (mkApp (e.liftLooseBVars 0 1) (mkBVar 0))
    if e.isAppOfArity ``Fin.cast 3 || e.isAppOfArity ``Fin.castLE 3 ||
        e.isAppOfArity ``Fin.castAdd 2 || e.isAppOfArity ``Fin.natAdd 2 then
      return ← emit (eta (mkApp (mkConst ``Fin) e.getAppArgs[0]!)) ctx
    if e.isAppOfArity ``id 1 || e.isAppOfArity ``Option.some 1 ||
        e.isAppOfArity ``List.cons 1 then
      return ← emit (eta e.appArg!) ctx
    if e.isAppOfArity ``List.cons 2 || e.isAppOfArity ``List.map 3 ||
        e.isAppOfArity ``List.filterMap 3 || e.isAppOfArity ``List.filter 2 ||
        e.isAppOfArity ``List.reverse 1 || e.isAppOfArity ``List.length 1 ||
        e.isAppOfArity ``List.flatten 1 then
      let list := mkConst ``List [e.getAppFn.constLevels!.head!]
      let t := mkApp list e.getAppArgs[0]!
      return ← emit (eta (if e.isAppOfArity ``List.flatten 1 then mkApp list t else t)) ctx
    if e.isAppOfArity ``Prod.map 6 || e.isAppOfArity ``Prod.swap 2 ||
        e.isAppOfArity ``Prod.fst 2 || e.isAppOfArity ``Prod.snd 2 then
      -- Prod.map orders parameters as source1, target1, source2, target2.
      let second := if e.isAppOf ``Prod.map then 2 else 1
      let lv := e.getAppFn.constLevels!
      let args := e.getAppArgs
      return ← emit (eta (mkApp2 (mkConst ``Prod [lv[0]!,lv[second]!]) args[0]! args[second]!)) ctx
    if e.isAppOfArity ``Prod.swap 3 then
      let pair ← emit e.appArg! ctx
      return s!"((snd {pair}), (fst {pair}))"
    if e.isAppOfArity ``Prod.map 7 then
      let args := e.getAppArgs
      let lv := e.getAppFn.constLevels!
      let proj := fun name => mkApp3 (mkConst name [lv[0]!,lv[2]!]) args[0]! args[2]! args[6]!
      let left ← emit (mkApp args[4]! (proj ``Prod.fst)).headBeta ctx
      let right ← emit (mkApp args[5]! (proj ``Prod.snd)).headBeta ctx
      return s!"({left}, {right})"
    if (e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd) && e.getAppNumArgs > 3 then
      return s!"({← emit e.appFn! ctx} {← emit e.appArg! ctx})"
    if e.isAppOfArity ``Function.comp 5 then
      let args := e.getAppArgs
      let g := args[4]!.liftLooseBVars 0 1
      let f := args[3]!.liftLooseBVars 0 1
      return ← emit (mkLambda .anonymous .default args[0]! (mkApp f (mkApp g (mkBVar 0)))) ctx
    if e.isAppOfArity ``Function.comp 6 then
      let args := e.getAppArgs
      return ← emit (mkApp args[3]! (mkApp args[4]! args[5]!)) ctx
    if e.isAppOfArity ``Exists 2 then
      let a := e.appFn!.appArg!
      let x := s!"x{ctx.length}"
      let b := e.appArg!.liftLooseBVars 0 1
      let body := (mkApp b (mkBVar 0)).headBeta
      if proofDomain a then
        return s!"({← emit a ctx} \\<and> {← emit body (some "()" :: ctx)})"
      let (t,g) ← domainGuard (fun v c => emit v c) a x ctx
      let out ← emit body (some x :: ctx)
      if let some test := g then return s!"(\\<exists>{x}::{t}. {test} \\<and> {out})"
      return s!"(\\<exists>{x}::{t}. {out})"
    if e.isAppOfArity ``Fin.mk 3 then return ← emit e.appFn!.appArg! ctx
    if let [n,m,z,f,i] := e.getAppArgs.toList then
      if m == mkFVar ⟨.str (.num .anonymous 1) "finFiber"⟩ then
        let x ← emit i ctx
        let base ← emit z ctx
        let step ← emit f ctx
        if e.isAppOf ``Fin.cases then
          return s!"(case {x} of 0 \\<Rightarrow> {base} | Suc j \\<Rightarrow> {step} j)"
        if e.isAppOf ``Fin.lastCases then
          return s!"(if {x} = {← emit n ctx} then {base} else {step} {x})"
        if e.isAppOf ``Fin.induction then return s!"(rec_nat {base} {step} {x})"
        if e.isAppOf ``Fin.reverseInduction then
          let k ← emit n ctx
          return s!"(rec_nat {base} (\\<lambda>j. {step} ({k} - Suc j)) ({k} - {x}))"
    if e.isAppOfArity ``Fin.addCases 6 then
      let args := e.getAppArgs
      if args[2]! == mkFVar ⟨.str (.num .anonymous 1) "finFiber"⟩ then
        let m ← emit args[0]! ctx
        let x ← emit args[5]! ctx
        return s!"(if {x} < {m} then {← emit args[3]! ctx} {x} else {← emit args[4]! ctx} ({x} - {m}))"
    if e.isAppOfArity ``Fin.succRecOn 5 then
      let args := e.getAppArgs
      if args[2]! == mkFVar ⟨.str (.num .anonymous 2) "finFiber"⟩ then
        let z ← emit args[3]! ctx
        let f ← emit args[4]! ctx
        return s!"(rec_nat (\\<lambda>k. {z} (k - 1)) (\\<lambda>j prev k. {f} (k - 1) j (prev (k - 1))) {← emit args[1]! ctx} {← emit args[0]! ctx})"
    if e.isAppOfArity ``Fin.succ 2 then return s!"(Suc {← emit e.appArg! ctx})"
    if e.isAppOfArity ``Subtype.val 3 then return ← emit e.appArg! ctx
    if e.isAppOfArity ``Subtype.mk 4 then return ← emit e.appFn!.appArg! ctx
    let fn := e.getAppFn.constName?.getD .anonymous
    if e.isAppOfArity ``HSMul.hSMul 6 then
      if intModuleType e.getAppArgs[1]! then
        return ← intModuleScalar (fun x c => emit x c) e ctx
      if (ringKind? e.getAppArgs[1]!).isSome then
        return ← ringScalar (fun x c => emit x c) e ctx
    if e.isAppOfArity ``optParam 2 then return ← emit e.appFn!.appArg! ctx
    if e.isAppOfArity ``Nonempty 1 && e.appArg!.isAppOfArity ``Fin 1 then
      return s!"((0::nat) < {← emit e.appArg!.appArg! ctx})"
    if e.isAppOfArity ``Nonempty 1 || e.isAppOfArity ``Option.choice 1 then
      let some (domain,t) := carrier? e.appArg! | throw "unsupported choice carrier"
      let empty := "(" ++ domain ++ " = {})"
      if fn == ``Nonempty then return s!"(\\<not> {empty})"
      return s!"(if {empty} then None else Some (SOME v::{t}. v \\<in> {domain}))"
    if e.isAppOfArity ``Nat.ctorIdx 1 then
      return s!"(if {← emit e.appArg! ctx} = 0 then (0::nat) else 1)"
    if e.isAppOfArity ``Bool.ctorIdx 1 then
      return s!"(if {← emit e.appArg! ctx} then (1::nat) else 0)"
    if e.isAppOfArity ``List.ctorIdx 2 || e.isAppOfArity ``Option.ctorIdx 2 then
      let empty := if fn == ``List.ctorIdx then "[]" else "None"
      return s!"(if {← emit e.appArg! ctx} = {empty} then (0::nat) else 1)"
    if e.isAppOfArity ``Sum.ctorIdx 3 then
      return s!"(case {← emit e.appArg! ctx} of Inl _ => (0::nat) | Inr _ => 1)"
    if e.isAppOfArity ``Sum.inl 3 || e.isAppOfArity ``Sum.inr 3 then
      let tag := if fn == ``Sum.inl then "Inl" else "Inr"
      let sum := mkApp2 (mkConst ``Sum) e.getAppArgs[0]! e.getAppArgs[1]!
      let (t,_) ← domainGuard (fun v c => emit v c) sum "unused" ctx
      return s!"({tag} {← emit e.appArg! ctx} :: {t})"

    -- In Lean's below table .1 selects a result and .2 skips one entry.
    -- Never interpret arbitrary projections or the table itself as a result.
    if let .proj name 0 obj := e then
      if name == ``PProd then
        if let some (r,k) := historyIndex? obj then return s!"({r} ! {k})"
    if e.isAppOfArity ``PProd.fst 3 then
      if let some (r,k) := historyIndex? e.appArg! then return s!"({r} ! {k})"
    -- The represented value of an attached element is unchanged.
    -- Keep its membership guard at subtype binders and erase only proofs.
    if e.isAppOfArity ``List.attach 2 then return ← emit e.appArg! ctx
    if e.isAppOfArity ``Subtype.casesOn 5 then
      let args := e.getAppArgs
      let levels := e.getAppFn.constLevels!.drop 1
      let project := fun name => mkApp3 (mkConst name levels) args[0]! args[1]! args[3]!
      return ← emit (mkApp2 args[4]! (project ``Subtype.val) (project ``Subtype.property)).headBeta ctx
    -- A product has one constructor. Substitute both projections into its
    -- branch, keeping any arguments passed to the result of the match.
    if fn == ``Prod.casesOn && e.getAppNumArgs >= 5 then
      let args := e.getAppArgs
      let levels := e.getAppFn.constLevels!.drop 1
      let project := fun name => mkApp3 (mkConst name levels) args[0]! args[1]! args[3]!
      let branch := mkApp2 args[4]! (project ``Prod.fst) (project ``Prod.snd)
      return ← emit (mkAppN branch (args.extract 5 args.size)).headBeta.headBeta ctx
    if e.isAppOfArity ``Nat.casesOn 5 || e.isAppOfArity ``List.casesOn 6 then
      let table := e.appArg!
      unless (historyName? table).isSome do throw "unsupported case continuation"
      let c := e.appFn!
      let x ← emit c.appFn!.appFn!.appArg! ctx
      let z ← emit (mkApp c.appFn!.appArg! table).headBeta.headBeta ctx
      let k := s!"item{ctx.length}"
      if fn == ``Nat.casesOn then
        let branch := (mkApp2 (c.appArg!.liftLooseBVars 0 1) (mkBVar 0) table).headBeta.headBeta
        let step ← emit branch (some k :: ctx)
        return s!"(case {x} of 0 \\<Rightarrow> {z} | Suc {k} \\<Rightarrow> {step})"
      let t := s!"tail{ctx.length}"
      let branch := (mkApp3 (c.appArg!.liftLooseBVars 0 2) (mkBVar 1) (mkBVar 0) table).headBeta.headBeta
      let step ← emit branch (some t :: some k :: ctx)
      return s!"(case {x} of [] \\<Rightarrow> {z} | {k} # {t} \\<Rightarrow> {step})"
    -- The structural argument may precede accumulators or other inputs.
    -- Translate the recursor at its own arity before applying those inputs.
    if (fn == ``List.brecOn && e.getAppNumArgs > 4) ||
       (fn == ``Nat.brecOn && e.getAppNumArgs > 3) then
      return s!"({← emit e.appFn! ctx} {← emit e.appArg! ctx})"
    let wf := e.isAppOfArity ``WellFounded.Nat.fix 5 || e.isAppOfArity ``WellFounded.fix 6
    if wf || e.isAppOfArity ``Nat.brecOn 3 || e.isAppOfArity ``List.brecOn 4 then
      let isList := if wf then e.getAppArgs[0]!.isAppOfArity ``List 1 else fn == ``List.brecOn
      if wf && !isList && !e.getAppArgs[0]!.isConstOf ``Nat then throw "unsupported recursion domain"
      let motive := if wf then e.getAppArgs[1]! else e.appFn!.appFn!.appArg!
      let .lam _ _ result _ := motive | throw "missing recursion motive"
      if result.hasLooseBVar 0 then
        if wf then throw "dependent well-founded recursion"
        unless !isList && result.isAppOfArity ``Fin 1 && !motive.hasFVar && !e.appArg!.hasFVar do
          throw "dependent recursion motive"
      let stepFn := if wf then e.appFn!.appArg! else e.appArg!
      let (base,body,history) ← primitiveBranches stepFn isList ctx.length wf
      let z ← emit base ctx
      let arg := if wf then e.appArg! else e.appFn!.appArg!
      let x ← emit arg ctx
      let k := s!"arg{ctx.length}"
      let t := s!"rest{ctx.length}"
      let r := s!"prior{ctx.length}"
      -- Constructor forms let the HOL simplifier unfold short recursions
      -- without globally expanding unrelated numerals.
      let mut target := x
      if !isList && arg.isAppOfArity ``OfNat.ofNat 3 then
        if let some n := arg.appFn!.appArg!.rawNatLit? then
          if n ≤ 64 then
            target := "0"
            for _ in [:n] do target := s!"(Suc {target})"
      if history then
        let stepCtx := if isList then some t :: some k :: ctx else some k :: ctx
        let step ← emit body (none :: stepCtx)
        let recursor := if isList then "rec_list" else "rec_nat"
        let args := if isList then s!"{k} {t}" else k
        return s!"(hd ({recursor} [{z}] (\\<lambda>{args} {r}. {step} # {r}) {target}))"
      if isList then
        let step ← emit body (some r :: some t :: some k :: ctx)
        return s!"(rec_list {z} (\\<lambda>{k} {t} {r}. {step}) {target})"
      let step ← emit body (some r :: some k :: ctx)
      return s!"(rec_nat {z} (\\<lambda>{k} {r}. {step}) {target})"
    if e.isConstOf ``Unit.unit || e.isConstOf ``PUnit.unit then return "()"
    if let [_,x] := e.getAppArgs.toList then
      if fn == ``id || fn == ``Id.run then return ← emit x ctx
    -- The match compiler supplies the default branch after the scrutinee.
    -- Lift each continuation past the new pattern variables before applying it.
    if (fn == ``Option.rec || fn == ``Option.recOn || fn == ``Option.casesOn ||
        (fn == ``List.rec && e.getAppNumArgs > 5)) && e.getAppNumArgs >= 5 then
      let args := e.getAppArgs
      let recOrder := fn == ``Option.rec || fn == ``List.rec
      let target ← emit args[if recOrder then 4 else 2]! ctx
      let more := args.extract 5 args.size
      let base ← emit (mkAppN args[if recOrder then 2 else 3]! more).headBeta.headBeta ctx
      let step := args[if recOrder then 3 else 4]!
      let item := s!"item{ctx.length}"
      if fn == ``List.rec then
        let branch := (mkApp2 (step.liftLooseBVars 0 2) (mkBVar 1) (mkBVar 0)).headBeta
        let .lam _ _ body _ := branch | throw "expected a list recursion binder"
        if body.hasLooseBVar 0 then throw "recursive list continuation"
        let applied := mkAppN (body.lowerLooseBVars 1 1) (more.map (·.liftLooseBVars 0 2))
        let tail := s!"tail{ctx.length}"
        let rhs ← emit applied.headBeta.headBeta (some tail :: some item :: ctx)
        return s!"(case {target} of [] \\<Rightarrow> {base} | {item} # {tail} \\<Rightarrow> {rhs})"
      let branch := mkApp (step.liftLooseBVars 0 1) (mkBVar 0)
      let applied := mkAppN branch (more.map (·.liftLooseBVars 0 1))
      let rhs ← emit applied.headBeta.headBeta (some item :: ctx)
      return s!"(case {target} of None \\<Rightarrow> {base} | Some {item} \\<Rightarrow> {rhs})"
    -- Sparse Boolean matches pass a continuation to the recursor result.
    -- Push every trailing application through both branches before emission.
    if fn == ``Bool.rec && e.getAppNumArgs >= 4 then
      let args := e.getAppArgs
      let more := args.extract 4 args.size
      let left := (mkAppN args[1]! more).headBeta
      let right := (mkAppN args[2]! more).headBeta
      return s!"(if {← emit args[3]! ctx} then {← emit right ctx} else {← emit left ctx})"
    if let [_,x,z,f] := e.getAppArgs.toList then
      if fn == ``Bool.casesOn then return s!"(if {← emit x ctx} then {← emit f ctx} else {← emit z ctx})"
      if fn == ``Nat.casesOn then
        let k := s!"pred{ctx.length}"
        let body := (mkApp (f.liftLooseBVars 0 1) (mkBVar 0)).headBeta
        return s!"(case {← emit x ctx} of 0 \\<Rightarrow> {← emit z ctx} | Suc {k} \\<Rightarrow> {← emit body (some k :: ctx)})"
      if fn == ``Nat.recOn then return s!"(rec_nat {← emit z ctx} {← emit f ctx} {← emit x ctx})"
      if fn == ``Nat.rec then return s!"(rec_nat {← emit x ctx} {← emit z ctx} {← emit f ctx})"
    if let [_,_,x,z,f] := e.getAppArgs.toList then
      if fn == ``List.recOn then return s!"(rec_list {← emit z ctx} {← emit f ctx} {← emit x ctx})"
      if fn == ``List.rec then return s!"(rec_list {← emit x ctx} {← emit z ctx} {← emit f ctx})"
      if fn == ``List.casesOn then
        let h := s!"item{ctx.length}"
        let t := s!"tail{ctx.length}"
        let body := (mkApp2 (f.liftLooseBVars 0 2) (mkBVar 1) (mkBVar 0)).headBeta
        return s!"(case {← emit x ctx} of [] \\<Rightarrow> {← emit z ctx} | {h} # {t} \\<Rightarrow> {← emit body (some t :: some h :: ctx)})"
    if let [x] := e.getAppArgs.toList then
      if fn == ``Fin.last then return ← emit x ctx
    if let [n,x] := e.getAppArgs.toList then
      if fn == ``Fin.rev then return s!"({← emit n ctx} - 1 - {← emit x ctx})"
      if fn == ``Fin.castSucc then return ← emit x ctx
    if let [n,a,b] := e.getAppArgs.toList then
      if fn == ``Fin.ofNat then return s!"({← emit b ctx} mod {← emit n ctx})"
      if fn == ``Fin.modn then return s!"({← emit a ctx} mod {← emit b ctx})"
      if fn == ``Fin.castAdd then return ← emit b ctx
      if fn == ``Fin.addNat || fn == ``Fin.natAdd then return s!"({← emit a ctx} + {← emit b ctx})"
      if fn == ``Fin.pred then return s!"({← emit a ctx} - 1)"
      if fn == ``Neg.neg && n.isAppOfArity ``Fin 1 && a.isAppOfArity ``Fin.neg 1 then
        let m ← emit n.appArg! ctx
        return s!"(({m} - {← emit b ctx}) mod {m})"
    if let [_,m,a,b] := e.getAppArgs.toList then
      if fn == ``Fin.castLT then return ← emit a ctx
      if fn == ``Fin.castLE || fn == ``Fin.cast then return ← emit b ctx
      if fn == ``Fin.subNat then return s!"({← emit a ctx} - {← emit m ctx})"
    if let .str owner op := fn then
      if [`Std.HashMap,`Std.HashSet,`Std.DHashMap].contains owner &&
          ["contains","get?","get!","getD"].contains op then
        return ← hashObservation owner op e (fun x => emit x ctx)
    if let [t,n,d] := e.getAppArgs.toList then
      if let some (unit,_) := timeOffset? t then
        if fn == ``OfNat.ofNat && d.isAppOfArity (.str unit "instOfNatOffset") 1 then
          if let some k := n.rawNatLit? then return s!"({k}::int)"
        if fn == ``Neg.neg && n.isConstOf (.str unit "instNegOffset") then
          return s!"(- {← emit d ctx})"
    if fn == ``HAdd.hAdd || fn == ``HSub.hSub then
      if let [l,r,out,d,x,y] := e.getAppArgs.toList then
        if (timeOffset? out).isSome then
          return ← timeBinary (fn == ``HAdd.hAdd) l r out d (← emit x ctx) (← emit y ctx)
    if e.isAppOfArity `Std.Time.Internal.UnitVal.toInt 2 then return ← emit e.appArg! ctx
    if let .str (.str unit "Offset") op := fn then
      if e.getAppNumArgs == 1 && timeScales.any (fun p => p.1 == unit) then
        if op == "ofInt" then return ← emit e.appArg! ctx
        if op == "ofNat" then return s!"(int {← emit e.appArg! ctx})"
    if e.isAppOfArity `Std.Time.Internal.Bounded.LE.toFin 4 ||
        e.isAppOfArity `Std.Time.Internal.Bounded.LE.toNat 3 ||
        e.isAppOfArity `Std.Time.Internal.Bounded.LE.toInt 3 then
      let a := e.getAppArgs
      let v := a[2]!
      if v.isAppOfArity `Std.Time.Second.Ordinal.ofInt 3 then
        let x ← emit v.appFn!.appArg! ctx
        if fn == `Std.Time.Internal.Bounded.LE.toInt then return x
        return s!"(nat {x})"
      if v.isAppOfArity ``OfNat.ofNat 3 then
        let .str unit "Ordinal" := v.getAppArgs[0]!.getAppFn.constName?.getD .anonymous
          | throw "unknown ordinal"
        unless (timeScales.take 6).any (fun p => p.1 == unit) || unit == `Std.Time.Week.OfYear do
          throw "unsupported time ordinal"
        unless v.appArg!.isAppOfArity (.str unit "instOfNatOrdinal") (if unit == `Std.Time.Second then 2 else 1) do
          throw "custom ordinal literal"
        let some k := v.appFn!.appArg!.rawNatLit? | throw "nonliteral ordinal"
        let lo ← emit a[0]! ctx
        -- Second.Ordinal true widens the carrier after the ordinary
        -- modulo-60 literal conversion (Std.Time.Time.Unit.Second).
        let hi ← if unit == `Std.Time.Second then pure "(59::int)" else emit a[1]! ctx
        let wrapped := s!"((({k}::int) - {lo}) mod ({hi} - {lo} + 1) + {lo})"
        if fn == `Std.Time.Internal.Bounded.LE.toInt then return wrapped
        return s!"(nat {wrapped})"
    if e.isAppOfArity `Lean.Order.PartialOrder.rel 4 && e.getAppArgs[0]! == mkSort .zero &&
        e.getAppArgs[1]!.isConstOf `Std.Internal.Order.instPartialOrderProp then
      return s!"({← emit e.appFn!.appArg! ctx} \\<longrightarrow> {← emit e.appArg! ctx})"
    if e.isAppOfArity `Lean.Order.PartialOrder.rel 4 &&
        e.getAppArgs[0]!.isConstOf ``Unit &&
        e.getAppArgs[1]!.isConstOf ``Lean.Order.instPartialOrderUnit then
      return "True"
    if e.isAppOfArity `Lean.Order.PartialOrder.rel 4 &&
        (abstractCompleteOrderIndex? e.getAppArgs[0]! e.getAppArgs[1]!).isSome then
      return s!"({← emit e.getAppArgs[2]! ctx} \\<le> {← emit e.getAppArgs[3]! ctx})"
    if e.isAppOfArity ``PLift.down 2 || e.isAppOfArity ``PLift.up 2 then
      return ← emit e.appArg! ctx
    if e.isAppOfArity ``String.map 2 then
      return s!"(map {← emit e.appFn!.appArg! ctx} {← emit e.appArg! ctx})"
    if e.isAppOfArity ``Rat.ceil 1 then return s!"(ceiling {← emit e.appArg! ctx})"
    if e.isAppOfArity ``OfScientific.ofScientific 5 then
      let a := e.getAppArgs
      if a[0]!.isConstOf ``Rat && a[1]!.isConstOf ``Rat.instOfScientific then
        let some m := a[2]!.rawNatLit? | throw "nonliteral scientific mantissa"
        let some k := a[4]!.rawNatLit? | throw "nonliteral scientific exponent"
        let op ← if a[3]!.isConstOf ``Bool.true then pure "/"
          else if a[3]!.isConstOf ``Bool.false then pure "*" else throw "unknown exponent sign"
        return s!"(({m}::rat) {op} (10 ^ ({k}::nat)))"
    if e.isAppOfArity ``String.foldl 4 then
      let a := e.getAppArgs
      return s!"(foldl {← emit a[1]! ctx} {← emit a[2]! ctx} {← emit a[3]! ctx})"
    if e.isAppOfArity ``String.toNat? 1 then
      if let .lit (.strVal s) := e.appArg! then
        if s.toList.all Char.isDigit then
          let xs ← emit e.appArg! ctx
          return s!"(if {xs} = [] then None else Some (foldl (\\<lambda>n c. n * 10 + (c - 48)) (0::nat) {xs}))"
    if e.isAppOfArity ``Array.filter 5 then
      let a := e.getAppArgs
      return s!"(filter {← emit a[1]! ctx} (drop {← emit a[3]! ctx} (take {← emit a[4]! ctx} {← emit a[2]! ctx})))"
    if e.isAppOfArity ``String.contains 7 then
      let a := e.getAppArgs
      let xs ← emit a[4]! ctx
      let p := a[5]!
      let search := a[6]!
      if search.isAppOfArity `String.Slice.Pattern.ForwardSliceSearcher.instToForwardSearcher_1 1 &&
          a[2]!.isConstOf `String.Slice.Pattern.ForwardSliceSearcher.instIteratorIdSearchStep &&
          a[3]!.isConstOf `String.Slice.Pattern.ForwardSliceSearcher.instIteratorLoopIdSearchStep then
        return s!"(bridge_contains {← emit p ctx} {xs})"
      let std := fun (d : Expr) (name : Name) => d.isLambda && d.bindingBody!.isAppOfArity name 4 &&
        d.bindingBody!.appArg!.isAppOfArity `String.Slice.Pattern.CharPred.instForwardPatternForallCharBool 1
      unless std a[2]! `String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern &&
          std a[3]! `String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep do
        throw "nonstandard string search"
      if search.isAppOfArity `String.Slice.Pattern.Char.instToForwardSearcherCharDefaultForwardSearcherForallBoolBeq 1 then
        return s!"({← emit p ctx} \\<in> set {xs})"
      if search.isAppOfArity `String.Slice.Pattern.CharPred.instToForwardSearcherForallCharBoolDefaultForwardSearcher 1 then
        let v := s!"x{ctx.length}"
        let test ← emit (mkApp (p.liftLooseBVars 0 1) (mkBVar 0)).headBeta (some v :: ctx)
        return s!"(\\<exists>{v}\\<in>set {xs}. {test})"
    if let some x := idPure? e then return ← emit x ctx
    if e.isAppOfArity ``Bind.bind 6 then
      let args := e.getAppArgs
      if args[0]!.isConstOf ``Id && args[1]!.isAppOfArity ``Monad.toBind 2 &&
          args[1]!.appArg!.isConstOf `Id.instMonad && args[5]!.isLambda then
        let x := s!"x{ctx.length}"
        return s!"(let {x} = {← emit args[4]! ctx} in {← emit args[5]!.bindingBody! (some x :: ctx)})"
    if let some t := e.getAppArgs[0]? then
      if intModuleType t && [``Neg.neg,``OfNat.ofNat,``HAdd.hAdd,``HSub.hSub].contains fn then
        return ← emitIntModule (fun x c => emit x c) e t fn ctx
      if t == mkFVar ⟨`bridgeField⟩ || t == mkFVar ⟨`bridgeFieldZero⟩ ||
          (ringKind? t).isSome || t == mkFVar ⟨`bridgeOrderedField⟩ then
        if [``LE.le,``GE.ge,``LT.lt,``GT.gt,``OfNat.ofNat,``Nat.cast,``Int.cast,``Inv.inv,
            ``Neg.neg,``HAdd.hAdd,``HMul.hMul,``HSub.hSub,``HDiv.hDiv,``HPow.hPow].contains fn then
          let term ← emitField (fun x c => emit x c) e t fn ctx
          if let some (_,true) := ringKind? t then return "()"
          return term
    if e.isConstOf ``Ordering.eq then return "BridgeEQ"
    if e.isConstOf ``Ordering.lt then return "BridgeLT"
    if e.isConstOf ``Ordering.gt then return "BridgeGT"
    if e.isAppOfArity ``Std.ReflCmp 2 || e.isAppOfArity ``Std.LawfulEqCmp 2 then
      let t := e.appFn!.appArg!
      let (_,gx) ← domainGuard (fun v c => emit v c) t "lhs" ctx
      let (_,gy) ← domainGuard (fun v c => emit v c) t "rhs" ctx
      let op ← emit e.appArg! ctx
      let guard := fun (g : Option String) (rest : String) =>
        match g with
        | none => rest
        | some p => s!"{p} \\<longrightarrow> {rest}"
      if fn == ``Std.ReflCmp then
        return s!"(\\<forall>lhs. {guard gx (op ++ " lhs lhs = BridgeEQ")})"
      let law := s!"(({op} lhs rhs = BridgeEQ) = (lhs = rhs))"
      return s!"(\\<forall>lhs rhs. {guard gx (guard gy law)})"
    if [``Ord.compare,``List.compareLex,``Array.compareLex,``Vector.compareLex].contains fn then
      let args := e.getAppArgs
      let n := if fn == ``Vector.compareLex then 3 else 2
      if args.size >= n && args.size <= n+2 then
        let cmp := args[n-1]!
        let mut op ← if fn != ``Ord.compare then pure s!"(bridge_lex {← emit cmp ctx})"
          else if cmp.isConstOf `instOrdNat && args[0]!.isConstOf ``Nat then pure "bridge_nat_cmp"
          else if let .fvar ⟨.str (.num .anonymous i) "customOrd"⟩ := cmp then pure s!"ord{i}"
          else throw "unsupported order dictionary"
        for x in args.extract n args.size do op := s!"({op} {← emit x ctx})"
        return op
    if e.isAppOf ``Ordering.casesOn && e.getAppNumArgs >= 5 then
      let a := e.getAppArgs
      let cmp := a[1]!.headBeta
      if cmp.isAppOfArity ``Ord.compare 4 && cmp.getAppArgs[0]!.isConstOf ``Nat &&
          cmp.getAppArgs[1]!.isConstOf `instOrdNat then
        let x ← emit cmp.appFn!.appArg! ctx
        let y ← emit cmp.appArg! ctx
        let branch := fun (i : Nat) => emit (mkAppN a[i]! (a.extract 5 a.size)).headBeta ctx
        return s!"(if {x} < {y} then {← branch 2} else if {x} = {y} then {← branch 3} else {← branch 4})"
    if e.isAppOfArity `Break.runK.match_1 5 then
      let a := e.getAppArgs
      let v := s!"item{ctx.length}"
      let hit := mkApp (a[3]!.liftLooseBVars 0 1) (mkBVar 0)
      let miss := mkApp a[4]! (mkConst ``Unit.unit)
      return s!"(case {← emit a[2]! ctx} of None => {← emit miss.headBeta ctx} | Some {v} => {← emit hit.headBeta (some v :: ctx)})"
    if e.isAppOfArity ``ForInStep.done 2 || e.isAppOfArity ``ForInStep.yield 2 then
      let stop := if fn == ``ForInStep.done then "True" else "False"
      return s!"({stop}, {← emit e.appArg! ctx})"
    if e.isAppOfArity ``Rat.abs 1 then return s!"(abs {← emit e.appArg! ctx})"
    if e.isAppOfArity ``Array.mergeSort 3 && e.getAppArgs[0]!.isConstOf ``Rat then
      let .lam _ _ (.lam _ _ cmp _) _ := e.appArg! | throw "unknown sort order"
      unless cmp.isAppOfArity ``Decidable.decide 2 do throw "unknown sort predicate"
      let le := cmp.appFn!.appArg!
      unless le.isAppOfArity ``LE.le 4 && le.getAppArgs[1]!.isConstOf ``Rat.instLE &&
          le.appFn!.appArg! == mkBVar 1 && le.appArg! == mkBVar 0 do throw "nonstandard sort order"
      return s!"(sort {← emit e.appFn!.appArg! ctx})"
    if e.isAppOfArity ``ForIn.forIn 8 || e.isAppOfArity ``ForIn'.forIn' 9 then
      let withProof := e.getAppNumArgs == 9
      let args := if withProof then e.getAppArgs.eraseIdx! 3 else e.getAppArgs
      if args[0]!.isConstOf ``Id && args[2]!.isConstOf ``Nat then
        let dict := args[3]!
        let xs ← if dict.isAppOfArity `instForInOfForIn' 5 &&
            dict.appArg!.isAppOfArity `List.instForIn'InferInstanceMembershipOfMonad 3 &&
            dict.appArg!.appArg!.isConstOf `Id.instMonad then
            emit args[5]! ctx
          else if args[3]!.isAppOfArity `instForInSubarrayOfMonad 3 &&
            args[3]!.appArg!.isConstOf `Id.instMonad then
            sliceSequence args[5]! (fun x => emit x ctx) false
          else do
            unless withProof || dict.isAppOfArity `instForInOfForIn' 5 do throw "custom ForIn"
            let shape ← natForInShape (if withProof then dict else dict.appArg!)
            natRangeSequence shape args[5]! (fun x => emit x ctx)
        let .lam _ _ (.lam _ _ tail _) _ := args[7]! | throw "unsupported range body"
        let b ← if withProof then do
            unless tail.isLambda do throw "expected state binder"
            pure tail.bindingBody!
          else pure tail
        let i := s!"x{ctx.length}"
        let acc := s!"x{ctx.length+1}"
        let inner := if withProof then some acc :: none :: some i :: ctx else some acc :: some i :: ctx
        -- Once the stop flag is set, retain the state at every remaining element.
        if (b.find? (·.isConstOf ``ForInStep.done)).isSome then
          let pair := s!"state{ctx.length}"
          let step ← emit b inner
          let init ← emit args[6]! ctx
          return s!"(snd (foldl (\\<lambda>{pair} {i}. if fst {pair} then {pair} else let {acc} = snd {pair} in {step}) (False, {init}) {xs}))"
        let step ← loopYield b (fun x => emit x inner)
        return s!"(foldl (\\<lambda>{acc} {i}. {step}) {← emit args[6]! ctx} {xs})"
    if [`Std.Iter.toList,`Std.Iter.toArray].contains fn && e.getAppNumArgs == 4 then
      return ← iterSequence e.appArg! e.appFn!.appArg! (fun x => emit x ctx)
    if e.isAppOfArity `Std.Iter.fold 8 then
      let args := e.getAppArgs
      if args[7]!.isAppOfArity `String.revChars 1 &&
          args[3]!.isAppOfArity `Std.Iterators.Types.Map.instIterator 9 &&
          args[4]!.isAppOfArity `Std.Iterators.Types.Map.instIteratorLoop 11 then
        let inner := args[3]!.getAppArgs[6]!
        unless inner.isAppOfArity `String.Slice.RevPosIterator.instIteratorSubtypePosNeEndPosOfPure 3 &&
            inner == args[4]!.getAppArgs[8]! && inner.appArg!.isAppOfArity `Applicative.toPure 2 &&
            inner.appArg!.appArg!.isAppOfArity `Monad.toApplicative 2 &&
            inner.appArg!.appArg!.appArg!.isConstOf `Id.instMonad &&
            args[3]!.getAppArgs[5]!.isConstOf `Id.instMonad &&
            args[4]!.getAppArgs[6]!.isConstOf `Id.instMonad &&
            args[4]!.getAppArgs[7]!.isConstOf `Id.instMonad do throw "custom reverse iterator"
        return s!"(foldl {← emit args[5]! ctx} {← emit args[6]! ctx} (rev {← emit args[7]!.appArg! ctx}))"
      if args[7]!.isAppOfArity `Std.Iter.map 6 &&
          args[3]!.isAppOfArity `Std.Iterators.Types.Map.instIterator 9 &&
          args[4]!.isAppOfArity `Std.Iterators.Types.Map.instIteratorLoop 11 &&
          args[4]!.getAppArgs[6]!.isConstOf `Id.instMonad &&
          args[4]!.getAppArgs[7]!.isConstOf `Id.instMonad &&
          args[4]!.getAppArgs[8]! == args[3]!.getAppArgs[6]! then
        let xs ← iterSequence args[7]! args[3]! (fun x => emit x ctx)
        return s!"(foldl {← emit args[5]! ctx} {← emit args[6]! ctx} {xs})"
      if args[7]!.isAppOfArity `List.iter 2 && args[4]!.isAppOfArity `Std.Iterators.Types.ListIterator.instIteratorLoop 5 &&
          args[4]!.getAppArgs[2]!.isConstOf `Id.instMonad && args[4]!.appArg!.isConstOf `Id.instMonad then
        let xs ← iterSequence args[7]! args[3]! (fun x => emit x ctx)
        return s!"(foldl {← emit args[5]! ctx} {← emit args[6]! ctx} {xs})"
    if [`Std.Slice.toList,`Std.Slice.toArray,`Std.Slice.size].contains fn then
      return ← sliceView e (fun x => emit x ctx)
    if e.isAppOfArity ``List.map 4 && e.appArg!.isAppOfArity `Std.Slice.toList 6 then
      if let .lam _ t body _ := e.appFn!.appArg! then
        if t.isSort && !body.hasLooseBVar 0 then
          let seq ← sliceView e.appArg! (fun x => emit x ctx) true
          return s!"(replicate (length {seq}) {← emit body (none :: ctx)})"
    if let [t,op] := e.getAppArgs.toList then
      for (cls,pred) in [(``Std.Associative,"bridge_assoc"), (``Std.Commutative,"bridge_comm"),
          (``Std.IdempotentOp,"bridge_idem")] do
        if fn == cls then
          let some (domain,_) := carrier? t | throw "unsupported algebra carrier"
          return s!"({pred} {domain} {← emit op ctx})"
    if e.isAppOfArity ``Std.LawfulIdentity 3 then
      let some (domain,_) := carrier? e.getAppArgs[0]! | throw "unsupported identity carrier"
      return s!"(bridge_unit {domain} {← emit e.appFn!.appArg! ctx} {← emit e.appArg! ctx})"
    if e.isAppOfArity ``Std.LawfulOrderLT 3 ||
        (e.getAppNumArgs == 2 && [``Std.IsPreorder,``Std.IsPartialOrder,``Std.IsLinearPreorder,``Std.IsLinearOrder].contains fn) then
      return ← orderLaw e (fun v c => emit v c) ctx
    if let some result ← renderRange? e (fun x => emit x ctx) then return result
    if e.isConstOf ``System.Platform.numBits then return s!"({platformWidth}::nat)"
    if let .str owner op := fn then
      if let some (w,signed) := machineWidth? owner then
        let m := s!"(2 ^ {w}::nat)"
        if e.isConst && op == "size" then return m
        if e.isConst && signed then
          let top := if w == platformWidth then s!"({w} - 1)" else toString (w.toNat! - 1)
          if op == "minValue" then return s!"(2 ^ {top}::nat)"
          if op == "maxValue" then return s!"((2 ^ {top}::nat) - 1)"
        if let [arg] := e.getAppArgs.toList then
          let x ← emit arg ctx
          if ["toBitVec","ofBitVec"].contains op then return x
          if signed && op == (if w == platformWidth then "toUSize" else s!"toUInt{w}") then return x
          if !signed && (["toFin","ofFin","toNat"].contains op || op == (if w == platformWidth then "toISize" else s!"toInt{w}")) then return x
          if op == "ofNat" then return s!"({x} mod {m})"
          if signed && op == "ofInt" then return bitsOfInt w x
          if signed then
            let i := signedBits w x
            if op == "toInt" then return i
            if op == "toNatClampNeg" then return s!"(nat {i})"
            if op == "abs" then return s!"(nat (abs {i}) mod {m})"
          if w != platformWidth then
            if signed && op == "toISize" then return bitsOfInt platformWidth (signedBits w x)
            if !signed && op == "toUSize" then return s!"({x} mod (2 ^ {platformWidth}))"
          for v in ["8","16","32","64"] do
            if v == w then continue
            if signed && op == s!"toInt{v}" then
              return bitsOfInt v (signedBits w x)
            if !signed && op == s!"toUInt{v}" then return s!"({x} mod (2 ^ {v}))"
    let as := e.getAppArgs.toList
    if let some op := arrayLowering? fn as then
      return ← emitArrayLowering op ctx (fun arg context => emit arg context)
    if let t :: _ := as then
      if let some (w,signed) := machineType? t then
        let name := t.constName!
        let std := fun (op : String) => Name.mkSimple ("inst" ++ op ++ name.toString)
        let m := s!"(2 ^ {w}::nat)"
        if let [_,n,inst] := as then
          if fn == ``OfNat.ofNat && inst.isAppOfArity (.str name "instOfNat") 1 then
            return s!"({← emit n ctx} mod {m})"
          if fn == ``Complement.complement && n.isConstOf (std "Complement") then
            return s!"({m} - 1 - {← emit inst ctx})"
          if fn == ``Neg.neg && n.isConstOf (if signed then .str name "instNeg" else std "Neg") then
            return s!"(({m} - {← emit inst ctx}) mod {m})"
        if let [_,inst,a,b] := as then
          for (k,c,op) in [(``LT.lt,"LT","<"),(``LE.le,"LE","\\<le>")] do
            if fn == k && inst.isConstOf (std c) then
              let repr := fun x => if signed then signedBits w x else x
              return s!"({repr (← emit a ctx)} {op} {repr (← emit b ctx)})"
        if let [_,u,v,inst,a,b] := as then
          if fn == ``HPow.hPow && u.isConstOf ``Nat && v == t &&
              inst.isAppOfArity ``instHPow 3 &&
              inst.appArg!.isConstOf (Name.mkSimple ("instPow" ++ name.toString ++ "Nat")) then
            return s!"(({← emit a ctx} ^ {← emit b ctx}) mod {m})"
          if u == t && v == t then
            for (k,wrap,c,op) in [
                (``HDiv.hDiv,``instHDiv,"Div","div"), (``HMod.hMod,``instHMod,"Mod","mod"),
                (``HAnd.hAnd,``instHAndOfAndOp,"AndOp","AND"), (``HOr.hOr,``instHOrOfOrOp,"OrOp","OR"),
                (``HXor.hXor,``instHXorOfXorOp,"XorOp","XOR"),
                (``HShiftLeft.hShiftLeft,``instHShiftLeftOfShiftLeft,"ShiftLeft","left"),
                (``HShiftRight.hShiftRight,``instHShiftRightOfShiftRight,"ShiftRight","right")] do
              if fn == k && inst.isAppOfArity wrap 2 && inst.appArg!.isConstOf (std c) then
                let x ← emit a ctx
                let y ← emit b ctx
                -- All supported widths divide 2^w. Taking the residue of the
                -- bit pattern gives the signed shift count modulo w as well.
                let factor := s!"(2 ^ ({y} mod {w}))"
                if op == "left" then return s!"(({x} * {factor}) mod {m})"
                if op == "right" then
                  if signed then return bitsOfInt w s!"({signedBits w x} div {factor})"
                  return s!"({x} div {factor})"
                if signed && (op == "div" || op == "mod") then
                  let i := signedBits w x
                  let j := signedBits w y
                  let sign := if op == "div" then s!"sgn {i} * sgn {j}" else s!"sgn {i}"
                  return bitsOfInt w s!"({sign} * (abs {i} {op} abs {j}))"
                return s!"({x} {op} {y})"
            for (k,wrap,c,op) in [(``HAdd.hAdd,``instHAdd,"Add","+"),(``HSub.hSub,``instHSub,"Sub","-"),
                (``HMul.hMul,``instHMul,"Mul","*")] do
              if fn == k && inst.isAppOfArity wrap 2 && inst.appArg!.isConstOf (std c) then
                let x ← emit a ctx
                let y ← emit b ctx
                if op == "-" then return s!"(({x} + {m} - {y}) mod {m})"
                return s!"(({x} {op} {y}) mod {m})"
    if fn == ``List.range' then
      if let [start,len,step] := as then
        if (← emit step ctx) == "(1::nat)" then
          let k ← emit start ctx
          return s!"[{k}..<{k} + {← emit len ctx}]"
    if let [x] := as then
      if [``String.toList,``String.ofList,``Char.toNat].contains fn then return ← emit x ctx
      if fn == ``String.length then return s!"(length {← emit x ctx})"
      if fn == ``String.isEmpty then return s!"({← emit x ctx} = [])"
      if fn == ``String.singleton then return s!"[{← emit x ctx}]"
      if fn == ``List.range then
        if x.isAppOfArity ``OfNat.ofNat 3 && x.appArg!.getAppFn.isConstOf ``instOfNatNat then
          if let some k := x.appFn!.appArg!.rawNatLit? then
            if k ≤ 64 then return "([" ++ String.intercalate "," ((List.range k).map toString) ++ "]::nat list)"
        return s!"[0..<{← emit x ctx}]"
      if fn == ``Nat.digitChar then return s!"(bridge_digit_char {← emit x ctx})"
      if fn == ``Char.val then return ← emit x ctx
      if fn == ``Int.negSucc then return s!"(- int (Suc {← emit x ctx}))"
      if [``Char.toLower,``Char.toUpper,``Char.isUpper,``Char.isLower,``Char.isAlpha,
          ``Char.isAlphanum,``Char.isDigit,``Char.isWhitespace].contains fn then
        let c ← emit x ctx
        let upper := s!"(65 \\<le> {c} \\<and> {c} \\<le> 90)"
        let lower := s!"(97 \\<le> {c} \\<and> {c} \\<le> 122)"
        let digit := s!"(48 \\<le> {c} \\<and> {c} \\<le> 57)"
        if fn == ``Char.toLower then return s!"(if {upper} then {c} + 32 else {c})"
        if fn == ``Char.toUpper then return s!"(if {lower} then {c} - 32 else {c})"
        if fn == ``Char.isUpper then return upper
        if fn == ``Char.isLower then return lower
        if fn == ``Char.isAlpha then return s!"({upper} \\<or> {lower})"
        if fn == ``Char.isDigit then return digit
        if fn == ``Char.isAlphanum then return s!"({upper} \\<or> {lower} \\<or> {digit})"
        return s!"({c} = 32 \\<or> {c} = 9 \\<or> {c} = 13 \\<or> {c} = 10)"
      if fn == ``Char.ofNat then
        if let some n := x.rawNatLit? then return s!"({(Char.ofNat n).toNat}::nat)"
        let n ← emit x ctx
        return s!"(if {n} \\<in> {scalarSet} then {n} else 0)"
    if let [x,y] := as then
      if fn == ``Nat.gcd then return s!"(gcd {← emit x ctx} {← emit y ctx})"
      if fn == ``Char.ofNatAux then return ← emit x ctx
      if fn == ``Inhabited.default then
        if let .fvar ⟨.str (.num .anonymous i) "defaultValue"⟩ := y then
          return s!"fallback{i}"
      if fn == ``Inhabited.default && x.isAppOfArity ``Option 1 && y.isAppOfArity `instInhabitedOption 1 then
        let (t,_) ← domainGuard (fun v c => emit v c) x.appArg! "unused" ctx
        return s!"(None::{t} option)"
      if fn == ``Inhabited.default && x.isConstOf ``Nat && y.isConstOf ``instInhabitedNat then
        return "(0::nat)"
      if fn == ``Inhabited.default && x.isConstOf ``Char && y.isConstOf ``Char.instInhabited then
        return "(65::nat)"
      if fn == ``Int.bdiv || fn == ``Int.bmod then
        let a ← emit x ctx
        let m := s!"(int {← emit y ctx})"
        let r := s!"({a} mod {m})"
        let q := s!"({a} div {m})"
        let low := s!"({r} < ({m} + 1) div 2)"
        if fn == ``Int.bdiv then return s!"(if {m} = 0 then 0 else if {low} then {q} else {q} + 1)"
        return s!"(if {low} then {r} else {r} - {m})"
      if fn == ``String.push then return s!"({← emit x ctx} @ [{← emit y ctx}])"
      if fn == ``String.append then return s!"({← emit x ctx} @ {← emit y ctx})"
    if let [t,u,v,inst,x,y] := as then
      if fn == ``HAppend.hAppend && t.isConstOf ``String && t == u && t == v &&
          inst.isAppOfArity ``instHAppendOfAppend 2 && inst.appArg!.isConstOf ``instAppendString then
        return s!"({← emit x ctx} @ {← emit y ctx})"
    if e.isConstOf ``Nat.succ then return "Suc"
    if let [_,xs] := as then
      for (k,op) in [(``List.flatten,"concat"),(``List.tail,"tl"),(``List.dropLast,"butlast")] do
        if fn == k then return s!"({op} {← emit xs ctx})"
      if fn == ``Option.isSome then return s!"({← emit xs ctx} \\<noteq> None)"
      if fn == ``Option.isNone then return s!"({← emit xs ctx} = None)"
      if fn == ``Option.toList || fn == ``Option.toArray then
        let o' ← emit xs ctx
        return s!"(if {o'} = None then [] else [the {o'}])"
      if fn == ``List.isEmpty then return s!"({← emit xs ctx} = [])"
      if fn == ``List.tail? then
        let l ← emit xs ctx
        return s!"(if {l} = [] then None else Some (tl {l}))"
      if fn == ``List.head? || fn == ``List.getLast? then
        let op := if fn == ``List.head? then "hd" else "last"
        let l ← emit xs ctx
        return s!"(if {l} = [] then None else Some ({op} {l}))"
    if let [_,a,b] := as then
      if fn == ``List.headD || fn == ``List.tailD || fn == ``List.getLastD then
        let op := if fn == ``List.headD then "hd" else if fn == ``List.tailD then "tl" else "last"
        let l ← emit a ctx
        return s!"(if {l} = [] then {← emit b ctx} else {op} {l})"
      if fn == ``Option.get then return s!"(the {← emit a ctx})"
      if fn == ``Option.guard then
        let test ← emit (mkApp a b).headBeta ctx
        return s!"(if {test} then Some {← emit b ctx} else None)"
      if fn == ``Option.or then
        let o' ← emit a ctx
        return s!"(if {o'} = None then {← emit b ctx} else {o'})"
      if fn == ``Option.any || fn == ``Option.all then
        let o' ← emit b ctx
        let fallback := if fn == ``Option.any then "False" else "True"
        return s!"(if {o'} = None then {fallback} else {← emit a ctx} (the {o'}))"
      if fn == ``Option.getD then
        let o' ← emit a ctx
        return s!"(if {o'} = None then {← emit b ctx} else the {o'})"
      if fn == ``List.take || fn == ``List.drop then
        let op := if fn == ``List.take then "take" else "drop"
        return s!"({op} {← emit a ctx} {← emit b ctx})"
      if fn == ``List.partition then
        let p ← emit a ctx
        let l ← emit b ctx
        let v := s!"item{ctx.length}"
        return s!"(filter {p} {l}, filter (\\<lambda>{v}. \\<not> ({p} {v})) {l})"
      if fn == ``List.getLast! || fn == ``List.head! then
        let fallback ← emit (mkApp2 (mkConst ``Inhabited.default) e.getAppArgs[0]! a) ctx
        let op := if fn == ``List.head! then "hd" else "last"
        let l ← emit b ctx
        return s!"(if {l} = [] then {fallback} else {op} {l})"
      if fn == ``List.get then return s!"({← emit a ctx} ! {← emit b ctx})"
      if fn == ``List.reverseAux then return s!"(rev {← emit a ctx} @ {← emit b ctx})"
      if fn == ``List.head then return s!"(hd {← emit a ctx})"
      if fn == ``List.getLast then return s!"(last {← emit a ctx})"
      if fn == ``List.filter then return s!"(filter {← emit a ctx} {← emit b ctx})"
      if fn == ``List.countP then return s!"(length (filter {← emit a ctx} {← emit b ctx}))"
      if fn == ``List.findIdx then
        let v := s!"item{ctx.length}"
        return s!"(length (takeWhile (\\<lambda>{v}. \\<not> ({← emit a ctx} {v})) {← emit b ctx}))"
      if fn == ``List.all || fn == ``List.any then
        let v := s!"item{ctx.length}"
        let q := if fn == ``List.all then "\\<forall>" else "\\<exists>"
        return s!"({q}{v}\\<in>set {← emit a ctx}. {← emit b ctx} {v})"
    if let [t,a,b,c] := as then
      if fn == ``Option.bind then
        let opt ← emit b ctx
        return s!"(if {opt} = None then None else {← emit c ctx} (the {opt}))"
      if fn == ``List.findSome? then
        let v := s!"found{ctx.length}"
        return s!"(let {v} = filter (\\<lambda>o'. o' \\<noteq> None) (map {← emit b ctx} {← emit c ctx}) in if {v} = [] then None else hd {v})"
      if fn == ``Option.map then return s!"(map_option {← emit b ctx} {← emit c ctx})"
      if fn == ``List.insert then
        let mem := mkAppN (mkConst ``List.contains e.getAppFn.constLevels!) #[t,a,c,b]
        let xs ← emit c ctx
        return s!"(if {← emit mem ctx} then {xs} else {← emit b ctx} # {xs})"
      if fn == ``List.sum && t.isConstOf ``Int && a.isConstOf ``Int.instAdd &&
          b.isAppOfArity ``Zero.ofOfNat0 2 && b.appArg!.isAppOfArity `instOfNat 1 then
        return s!"(sum_list {← emit c ctx})"
      if fn == ``List.sum && t.isConstOf ``Nat && a.isConstOf ``instAddNat &&
          b.isAppOfArity ``Zero.ofOfNat0 2 && b.appArg!.isAppOfArity ``instOfNatNat 1 then
        return s!"(sum_list {← emit c ctx})"
      if fn == ``List.contains || fn == ``List.elem then
        let (item,xs) := if fn == ``List.contains then (c,b) else (b,c)
        if standardBEq t a then return s!"({← emit item ctx} \\<in> set {← emit xs ctx})"
        let v := s!"item{ctx.length}"
        let cmp ← if let .fvar ⟨.str (.num .anonymous i) "customBEq"⟩ := a then
            pure s!"cmp{i}"
          else if a.isAppOfArity ``BEq.mk 2 then emit a.appArg! ctx
          else throw "unsupported list comparison"
        return s!"(\\<exists>{v}\\<in>set {← emit xs ctx}. {cmp} {← emit item ctx} {v})"
      if fn == ``List.count && standardBEq t a then
        return s!"(count_list {← emit c ctx} {← emit b ctx})"
      if fn == ``List.getD then
        let l ← emit a ctx
        let i ← emit b ctx
        return s!"(if {i} < length {l} then {l} ! {i} else {← emit c ctx})"
      if fn == ``List.zip then return s!"(zip {← emit b ctx} {← emit c ctx})"
      if fn == ``List.set then return s!"({← emit a ctx}[{← emit b ctx} := {← emit c ctx}])"
      if fn == ``List.flatMap then return s!"(concat (map {← emit b ctx} {← emit c ctx}))"
      if fn == ``List.filterMap then
        return s!"(map the (filter (\\<lambda>v. v \\<noteq> None) (map {← emit b ctx} {← emit c ctx})))"
    if let [_,_,_,f,xs,ys] := as then
      if fn == ``List.zipWith then
        return s!"(map (case_prod {← emit f ctx}) (zip {← emit xs ctx} {← emit ys ctx}))"
    if let [_,_,f,z,xs] := as then
      if fn == ``List.foldl then return s!"(foldl {← emit f ctx} {← emit z ctx} {← emit xs ctx})"
      if fn == ``List.foldr then return s!"(foldr {← emit f ctx} {← emit xs ctx} {← emit z ctx})"
    if let [_,xs] := as then
      if [``List.toArray,``Array.toList,``Array.mk].contains fn then return ← emit xs ctx
      if fn == ``Array.size then return s!"(length {← emit xs ctx})"
      if fn == ``Array.reverse then return s!"(rev {← emit xs ctx})"
      if fn == ``Array.pop then return s!"(butlast {← emit xs ctx})"
    if let [_,xs,v] := as then
      if fn == ``Vector.toList || fn == ``Vector.toArray then return ← emit v ctx
      if fn == ``Array.push then return s!"({← emit xs ctx} @ [{← emit v ctx}])"
      if fn == ``Array.replicate then return s!"(replicate {← emit xs ctx} {← emit v ctx})"
    if let [_,a,b,c] := as then
      if fn == ``Vector.mk then return ← emit b ctx
      if fn == ``Array.map || fn == ``List.map then return s!"(map {← emit b ctx} {← emit c ctx})"
      if fn == ``Array.extract then return s!"(drop {← emit b ctx} (take {← emit c ctx} {← emit a ctx}))"
      if fn == ``Array.setIfInBounds || fn == ``Array.set! || fn == ``Array.modify then
        let xs ← emit a ctx
        let i ← emit b ctx
        let v ← emit c ctx
        let value := if fn == ``Array.modify then s!"({v} ({xs} ! {i}))" else v
        return s!"(list_update {xs} {i} {value})"
    if let [t,inst,xs,a,b] := as then
      if fn == ``List.replace then
        let cmp ← if standardBEq t inst then pure "(=)"
          else if let .fvar ⟨.str (.num .anonymous i) "customBEq"⟩ := inst then pure s!"cmp{i}"
          else if inst.isAppOfArity ``BEq.mk 2 then emit inst.appArg! ctx
          else throw "unsupported replacement comparator"
        return s!"(bridge_replace {cmp} {← emit a ctx} {← emit b ctx} {← emit xs ctx})"
    if let [_,xs,i,v,_] := as then
      if fn == ``Array.set then return s!"(list_update {← emit xs ctx} {← emit i ctx} {← emit v ctx})"
    if let [_,_,_,f,xs] := as then
      if fn == ``Vector.map then return s!"(map {← emit f ctx} {← emit xs ctx})"
    if let [_,_,t,_,inst,inh,a,i] := as then
      if fn == ``GetElem?.getElem! &&
          (inst.isAppOfArity ``Array.instGetElem?NatLtSize 1 || inst.isAppOfArity ``List.instGetElem?NatLtLength 1) then
        let xs ← emit a ctx
        let index ← emit i ctx
        let fallback ← emit (mkApp2 (mkConst ``Inhabited.default) t inh) ctx
        return s!"(if {index} < length {xs} then {xs} ! {index} else {fallback})"
    if let [_,_,_,_,inst,a,i,_] := as then
      if fn == ``GetElem.getElem && (inst.isAppOfArity ``Array.instGetElemNatLtSize 1 ||
          inst.isAppOfArity ``List.instGetElemNatLtLength 1) then return s!"({← emit a ctx} ! {← emit i ctx})"
    if let [_,_,_,_,inst,a,i] := as then
      if fn == ``GetElem?.getElem? && (inst.isAppOfArity ``Array.instGetElem?NatLtSize 1 ||
          inst.isAppOfArity ``List.instGetElem?NatLtLength 1) then
        let xs ← emit a ctx
        let idx ← emit i ctx
        return s!"(if {idx} < length {xs} then Some ({xs} ! {idx}) else None)"
    if let [t,inst,x] := as then
      if t.isConstOf ``Rat then
        if fn == ``Neg.neg && inst.isConstOf ``Rat.instNeg then return s!"(- {← emit x ctx})"
        if fn == ``Inv.inv && inst.isConstOf ``Rat.instInv then return s!"(inverse {← emit x ctx})"
        if fn == ``OfNat.ofNat && x.isAppOfArity ``Rat.instOfNat 1 then
          if let some n := inst.rawNatLit? then return s!"({n}::rat)"
    if let [t,inst,a,b] := as then
      if t.isConstOf ``Rat then
        for (k,base,op) in [(``LT.lt,``Rat.instLT,"<"),(``LE.le,``Rat.instLE,"\\<le>"),
            (``GT.gt,``Rat.instLT,">"),(``GE.ge,``Rat.instLE,"\\<ge>")] do
          if fn == k && inst.isConstOf base then return s!"({← emit a ctx} {op} {← emit b ctx})"
    if let [t,u,v,inst,a,b] := as then
      if fn == ``HPow.hPow && u.isConstOf ``Nat && t == v && inst.isAppOfArity ``instHPow 3 then
        let pow := inst.appArg!
        if t.isAppOfArity ``Fin 1 && pow.isAppOfArity ``instPowNat 2 &&
            pow.appArg!.isAppOfArity ``Fin.instNatPow 1 then
          return s!"(({← emit a ctx} ^ {← emit b ctx}) mod {← emit t.appArg! ctx})"
        if t.isAppOfArity ``BitVec 1 && pow.isAppOfArity ``BitVec.instPowNat 1 then
          return s!"(({← emit a ctx} ^ {← emit b ctx}) mod (2 ^ {← emit t.appArg! ctx}))"
      if t.isConstOf ``Rat && v == t then
        if fn == ``HPow.hPow && u.isConstOf ``Nat && inst.isAppOfArity ``instHPow 3 &&
            inst.appArg!.isConstOf ``Rat.instPowNat then return s!"({← emit a ctx} ^ {← emit b ctx})"
        if t == u then
          for (k,wrap,base,op) in [(``HAdd.hAdd,``instHAdd,``Rat.instAdd,"+"),
              (``HSub.hSub,``instHSub,``Rat.instSub,"-"), (``HMul.hMul,``instHMul,``Rat.instMul,"*"),
              (``HDiv.hDiv,``instHDiv,``Rat.instDiv,"/")] do
            if fn == k && inst.isAppOfArity wrap 2 && inst.appArg!.isConstOf base then
              return s!"({← emit a ctx} {op} {← emit b ctx})"
    if let [x] := as then
      if fn == ``Int.toNat then return s!"(nat {← emit x ctx})"
      if fn == ``Int.natAbs then return s!"(nat (abs {← emit x ctx}))"
      if fn == ``Int.ofNat then return s!"(int {← emit x ctx})"
    if let [_,container,inst,xs,x] := as then
      if fn == ``Membership.mem && container.isAppOfArity ``Option 1 &&
          inst.isAppOfArity ``Option.instMembership 1 then
        return s!"({← emit xs ctx} = Some {← emit x ctx})"
      if fn == ``Membership.mem &&
          ((container.isAppOfArity ``List 1 && inst.isAppOfArity ``List.instMembership 1) ||
           (container.isAppOfArity ``Array 1 && inst.isAppOfArity ``Array.instMembership 1)) then
        return s!"({← emit x ctx} \\<in> set {← emit xs ctx})"
    if fn == ``Eq.rec then
      if let _ :: a :: _ :: value :: b :: _ :: rest := as then
        if a == b then return ← emit (mkAppN value rest.toArray).headBeta ctx
    if fn == ``HEq then
      if let [t,a,u,b] := as then
        if t == u && (guardedType t || (ty t).isOk) then
          return s!"({← emit a ctx} = {← emit b ctx})"
    if fn == ``Eq.ndrec_symm || fn == ``Eq.ndrec then
      if let _ :: _ :: motive :: value :: _ :: _ :: rest := as then
        -- Transport across equality is the identity for a constant family.
        let family := (mkApp (motive.liftLooseBVars 0 1) (mkBVar 0)).headBeta.headBeta
        unless family.hasLooseBVar 0 do
          return ← emit (mkAppN value rest.toArray).headBeta ctx
        -- A named discriminant introduces a dependent equality premise.
        -- Transport leaves the result unchanged when both the proof and
        -- the transported index disappear from the result type.
        if let .forallE _ premise result _ := family then
          if premise.isAppOfArity ``Eq 3 && !rest.isEmpty then
            let kind := result.headBeta.headBeta
            if !kind.hasLooseBVar 0 && !kind.hasLooseBVar 1 then
              if let .lam _ _ rhs _ := value.headBeta then
                unless rhs.hasLooseBVar 0 do
                  return ← emit (mkAppN (rhs.lowerLooseBVars 1 1) rest.tail!.toArray).headBeta ctx
    if fn == ``dite || fn == ``ite then
      if let _ :: p :: _ :: a :: b :: rest := as then
        -- Match compilation can leave branch continuations partially applied.
        -- Push trailing arguments under the proof binder before beta reduction.
        let branch := fun (f : Expr) => Id.run do
          if fn == ``ite then return ((mkAppN f rest.toArray).headBeta,ctx)
          let args := mkBVar 0 :: rest.map (fun x => x.liftLooseBVars 0 1)
          return ((mkAppN (f.liftLooseBVars 0 1) args.toArray).headBeta,none :: ctx)
        let (yes,c) := branch a
        let (no,d) := branch b
        return s!"(if {← emit p ctx} then {← emit yes c} else {← emit no d})"
    if let [t,p,a,b] := as then
      for (k,natInst,intInst,op) in [(``Min.min,``instMinNat,``Int.instMin,"min"),
          (``Max.max,``Nat.instMax,``Int.instMax,"max")] do
        if fn == k && ((t.isConstOf ``Nat && p.isConstOf natInst) ||
            (t.isConstOf ``Int && p.isConstOf intInst)) then
          return s!"({op} {← emit a ctx} {← emit b ctx})"
        if fn == k && t.isAppOfArity ``Option 1 &&
            p.isAppOfArity (if k == ``Max.max then ``Option.instMax else ``Option.instMin) 2 &&
            ((t.appArg!.isConstOf ``Nat && p.appArg!.isConstOf natInst) ||
             (t.appArg!.isConstOf ``Int && p.appArg!.isConstOf intInst)) then
          let l ← emit a ctx
          let r ← emit b ctx
          let both := s!"Some ({op} (the {l}) (the {r}))"
          if k == ``Min.min then return s!"(if {l} = None \\<or> {r} = None then None else {both})"
          return s!"(if {l} = None then {r} else if {r} = None then {l} else {both})"
      if fn == ``cond then return s!"(if {← emit p ctx} then {← emit a ctx} else {← emit b ctx})"
      if fn == ``Prod.mk then return s!"({← emit a ctx}, {← emit b ctx})"
      if fn == ``bne then
        let eq := mkAppN (mkConst ``BEq.beq e.getAppFn.constLevels!) e.getAppArgs
        return s!"(\\<not> {← emit eq ctx})"
      if fn == ``BEq.beq then
        if t.isAppOfArity ``Array 1 && t.appArg!.isConstOf `String.Slice &&
            p.isAppOfArity `Array.instBEq 2 && p.appArg!.isConstOf `String.Slice.instBEq then
          let view := fun s => sliceArrayContents s (fun x => emit x ctx)
          return s!"({← view a} = {← view b})"
        if let .fvar ⟨.str (.num .anonymous i) "customBEq"⟩ := p then
          return s!"(cmp{i} {← emit a ctx} {← emit b ctx})"
        if p.isAppOfArity ``instBEqOption 2 then
          if let .fvar ⟨.str (.num .anonymous i) "customBEq"⟩ := p.appArg! then
            let l ← emit a ctx
            let r ← emit b ctx
            return s!"(if {l} = None then {r} = None else if {r} = None then False else cmp{i} (the {l}) (the {r}))"
        if p.isAppOfArity ``List.instBEq 2 then
          if let .fvar ⟨.str (.num .anonymous i) "customBEq"⟩ := p.appArg! then
            return s!"(list_all2 cmp{i} {← emit a ctx} {← emit b ctx})"
        if p.isAppOfArity ``BEq.mk 2 then
          return ← emit (mkApp2 p.appArg! a b).headBeta ctx
        if standardBEq t p then
          unless guardedType t do
            let _ ← ty t
          return s!"({← emit a ctx} = {← emit b ctx})"
    if let [t,n,inst] := as then
      if t.isAppOfArity ``Fin 1 then
        if (fn == ``Nat.cast || fn == ``NatCast.natCast) &&
            (n.isAppOfArity ``Fin.NatCast.instNatCast 2 || finCastPath t n
              [`Lean.Grind.Semiring.natCast,`Lean.Grind.CommSemiring.toSemiring,`Lean.Grind.CommRing.toCommSemiring]) then
          return s!"({← emit inst ctx} mod {← emit t.appArg! ctx})"
        if (fn == ``Int.cast || fn == ``IntCast.intCast) &&
            (n.isAppOfArity ``Fin.IntCast.instIntCast 2 || finCastPath t n
              [`Lean.Grind.Ring.intCast,`Lean.Grind.CommRing.toRing]) then
          let x ← emit inst ctx
          let m ← emit t.appArg! ctx
          let r := s!"((nat (abs {x})) mod {m})"
          return s!"(if (0::int) \\<le> {x} then {r} else (({m} - {r}) mod {m}))"
      if fn == ``Nat.powMod then
        return s!"(bridge_powmod {← emit t ctx} {← emit n ctx} {← emit inst ctx})"
      -- NeZero refers to the selected Zero instance. Only use HOL's
      -- natural zero when the source instance denotes that same value.
      if fn == ``NeZero && t.isConstOf ``Nat && n.isAppOfArity ``Zero.ofOfNat0 2 &&
          n.appArg!.isAppOfArity ``instOfNatNat 1 then
        return s!"({← emit inst ctx} \\<noteq> (0::nat))"
      if fn == ``List.replicate then
        let mut count ← emit n ctx
        if n.isAppOfArity ``OfNat.ofNat 3 then
          if let some k := n.appFn!.appArg!.rawNatLit? then
            if k ≤ 64 then
              count := "0"
              for _ in [:k] do count := s!"(Suc {count})"
        return s!"(replicate {count} {← emit inst ctx})"
      if fn == ``ToString.toString && t.isConstOf ``Char && n.isConstOf ``instToStringChar then
        return s!"[{← emit inst ctx}]"
      if fn == ``Prod.fst then return s!"(fst {← emit inst ctx})"
      if fn == ``Prod.snd then return s!"(snd {← emit inst ctx})"
      if fn == ``OfNat.ofNat && t.isAppOfArity ``Fin 1 && inst.isAppOfArity ``Fin.instOfNat 3 then
        return s!"({← emit n ctx} mod {← emit t.appArg! ctx})"
      if fn == ``OfNat.ofNat && t.isAppOfArity ``BitVec 1 && inst.isAppOfArity ``BitVec.instOfNat 2 then
        return s!"({← emit n ctx} mod (2 ^ {← emit t.appArg! ctx}))"
    if let [w] := as then
      if fn == ``Nat.log2 then return s!"(bridge_log {← emit w ctx})"
      if fn == ``Nat.trailingZeros then return s!"(bridge_tz {← emit w ctx})"
      if fn == ``Int.trailingZeros then return s!"(bridge_tz (nat (abs {← emit w ctx})))"
      if fn == ``BitVec.ofBool then return s!"(if {← emit w ctx} then (1::nat) else 0)"
      if fn == ``BitVec.intMin || fn == ``BitVec.intMax then
        let n ← emit w ctx
        let high := s!"((2::nat) ^ ({n} - 1))"
        if fn == ``BitVec.intMin then return s!"({high} mod (2 ^ {n}))"
        return s!"({high} - 1)"
    if let [w,x] := as then
      if fn == ``BitVec.twoPow then return s!"(((2::nat) ^ {← emit x ctx}) mod (2 ^ {← emit w ctx}))"
      if fn == ``BitVec.ofNatClamp then return s!"(min {← emit x ctx} ((2::nat) ^ {← emit w ctx} - 1))"
      if fn == ``BitVec.fill then return s!"(if {← emit x ctx} then (2::nat) ^ {← emit w ctx} - 1 else 0)"
      if fn == ``BitVec.negOverflow then
        let n ← emit w ctx
        return s!"({signedBits n (← emit x ctx)} = - ((2::int) ^ ({n} - 1)))"
    if let [w,x,y] := as then
      if fn == ``BitVec.ofNatLT then return ← emit x ctx
      if fn == ``BitVec.cons then
        return s!"((if {← emit x ctx} then (2::nat) ^ {← emit w ctx} else 0) + {← emit y ctx})"
      if fn == ``BitVec.concat || fn == ``BitVec.shiftConcat then
        let z := s!"(2 * {← emit x ctx} + (if {← emit y ctx} then (1::nat) else 0))"
        if fn == ``BitVec.concat then return z
        return s!"({z} mod (2 ^ {← emit w ctx}))"
      if fn == ``BitVec.usubOverflow then return s!"({← emit x ctx} < {← emit y ctx})"
      if fn == ``BitVec.uaddOverflow || fn == ``BitVec.umulOverflow then
        let op := if fn == ``BitVec.uaddOverflow then "+" else "*"
        return s!"((2::nat) ^ {← emit w ctx} \\<le> {← emit x ctx} {op} {← emit y ctx})"
      for (k,op) in [(``BitVec.saddOverflow,"+"),(``BitVec.ssubOverflow,"-"),(``BitVec.smulOverflow,"*")] do
        if fn == k then
          let n ← emit w ctx
          let z := s!"({signedBits n (← emit x ctx)} {op} {signedBits n (← emit y ctx)})"
          return s!"(let v = {z}; bound = (2::int) ^ ({n} - 1) in bound \\<le> v \\<or> v < - bound)"
    if let [w,hi,lo,x] := as then
      if fn == ``BitVec.extractLsb then
        let start ← emit lo ctx
        return s!"(({← emit x ctx} div (2 ^ {start})) mod (2 ^ ({← emit hi ctx} - {start} + 1)))"
      if fn == ``BitVec.sshiftRight' then
        let n ← emit w ctx
        return bitsOfInt n s!"({signedBits n (← emit lo ctx)} div (2 ^ {← emit x ctx}))"
    if let [w] := as then
      if fn == ``BitVec.allOnes then return s!"((2 ^ {← emit w ctx}::nat) - 1)"
    if let [_,_,_,_,inst,a,i,_] := as then
      if fn == ``GetElem.getElem && inst.isAppOfArity ``BitVec.instGetElemNatBoolLt 1 then
        return bitAt (← emit a ctx) (← emit i ctx)
    if let [_,t,_,inst,a,b] := as then
      if fn == ``HAppend.hAppend && t.isAppOfArity ``BitVec 1 && inst.isAppOfArity ``BitVec.instHAppendHAddNat 2 then
        return s!"({← emit a ctx} * 2 ^ {← emit t.appArg! ctx} + {← emit b ctx})"
    if let [_,m,a,b] := as then
      if fn == ``BitVec.append then return s!"({← emit a ctx} * 2 ^ {← emit m ctx} + {← emit b ctx})"
      if fn == ``BitVec.setWidth' || fn == ``BitVec.cast then return ← emit b ctx
    if let [w,a] := as then
      if fn == ``BitVec.abs then
        let n ← emit w ctx
        return s!"(nat (abs {signedBits n (← emit a ctx)}) mod (2 ^ {n}))"
      if fn == ``BitVec.ctz then
        let x ← emit a ctx
        return s!"(if {x} = 0 then {← emit w ctx} else bridge_tz {x})"
      if [``BitVec.cpop,``BitVec.clz,``BitVec.reverse].contains fn then
        let n ← emit w ctx
        let bit := bitAt (← emit a ctx) "idx"
        -- Enumerate short literal ranges directly. Keep the HOL range for
        -- symbolic or large widths to avoid unbounded theory expansion.
        let width? := if w.isAppOfArity ``OfNat.ofNat 3 then w.appFn!.appArg!.rawNatLit? else w.rawNatLit?
        if fn == ``BitVec.clz && width?.getD 65 > 64 then
          let x ← emit a ctx
          return s!"(if {x} = 0 then {n} else {n} - (bridge_log {x} + 1))"
        let indices := match width? with
          | some k => if k ≤ 64 then "[" ++ String.intercalate "," ((List.range k).map toString) ++ "]"
                      else s!"[0..<{n}]"
          | none => s!"[0..<{n}]"
        if fn == ``BitVec.reverse then
          return s!"(foldl (\\<lambda>acc idx. 2 * acc + (if {bit} then 1 else 0)) (0::nat) {indices})"
        if fn == ``BitVec.cpop then return s!"(length (filter (\\<lambda>idx. {bit}) {indices}))"
        return s!"(length (takeWhile (\\<lambda>idx. \\<not> {bit}) (rev {indices})))"
    if let [w,a,b] := as then
      if [``BitVec.udiv,``BitVec.umod,``BitVec.smtUDiv,``BitVec.sdiv,``BitVec.smtSDiv,``BitVec.srem,
          ``BitVec.smod,``BitVec.ult,``BitVec.ule,``BitVec.slt,``BitVec.sle,``BitVec.rotateLeft,
          ``BitVec.rotateRight,``BitVec.shiftLeft,``BitVec.ushiftRight,``BitVec.sshiftRight,
          ``BitVec.shiftLeftZeroExtend,``BitVec.replicate].contains fn then
        let n ← emit w ctx
        let x ← emit a ctx
        let y ← emit b ctx
        let m := s!"(2 ^ {n}::nat)"
        let i := signedBits n x
        let j := signedBits n y
        if fn == ``BitVec.ult then return s!"({x} < {y})"
        if fn == ``BitVec.ule then return s!"({x} \\<le> {y})"
        if fn == ``BitVec.slt then return s!"({i} < {j})"
        if fn == ``BitVec.sle then return s!"({i} \\<le> {j})"
        if fn == ``BitVec.udiv then return s!"({x} div {y})"
        if fn == ``BitVec.umod then return s!"({x} mod {y})"
        if fn == ``BitVec.smtUDiv then return s!"(if {y} = 0 then {m} - 1 else {x} div {y})"
        if fn == ``BitVec.smod then return bitsOfInt n s!"({i} mod {j})"
        if fn == ``BitVec.srem then return bitsOfInt n s!"(sgn {i} * (abs {i} mod abs {j}))"
        if fn == ``BitVec.sdiv || fn == ``BitVec.smtSDiv then
          let q := s!"(sgn {i} * sgn {j} * (abs {i} div abs {j}))"
          if fn == ``BitVec.sdiv then return bitsOfInt n q
          return bitsOfInt n s!"(if {y} = 0 then (if {i} < 0 then 1 else -1) else {q})"
        if fn == ``BitVec.shiftLeftZeroExtend then return s!"({x} * 2 ^ {y})"
        if fn == ``BitVec.shiftLeft then return s!"(({x} * 2 ^ {y}) mod {m})"
        if fn == ``BitVec.ushiftRight then return s!"({x} div (2 ^ {y}))"
        if fn == ``BitVec.sshiftRight then return bitsOfInt n s!"({i} div (2 ^ {y}))"
        if fn == ``BitVec.replicate then
          return s!"({y} * ((2 ^ ({n} * {x}) - 1) div ({m} - 1)))"
        let r := s!"({y} mod {n})"
        let l := if fn == ``BitVec.rotateLeft then r else s!"({n} - {r})"
        return s!"((({x} * 2 ^ {l}) mod {m}) + ({x} div (2 ^ ({n} - {l}))))"
    if let [_w,start,len,x] := as then
      if fn == ``BitVec.extractLsb' then
        return s!"(({← emit x ctx} div (2 ^ {← emit start ctx})) mod (2 ^ {← emit len ctx}))"
    if let [w,v,x] := as then
      if [``BitVec.setWidth,``BitVec.zeroExtend,``BitVec.truncate].contains fn then
        return s!"({← emit x ctx} mod (2 ^ {← emit v ctx}))"
      if fn == ``BitVec.signExtend then
        return bitsOfInt (← emit v ctx) (signedBits (← emit w ctx) (← emit x ctx))
      if fn == ``BitVec.getLsbD then return bitAt (← emit v ctx) (← emit x ctx)
      if fn == ``BitVec.getMsbD then
        let width ← emit w ctx
        let i ← emit x ctx
        let bit := bitAt (← emit v ctx) s!"({width} - 1 - {i})"
        return s!"({i} < {width} \\<and> {bit})"
    if let [w,x] := as then
      -- A Decidable witness gives exactly the truth value of the proposition.
      if fn == ``Decidable.decide then return ← emit w ctx
      if fn == ``Int.tmod then return s!"(sgn {← emit w ctx} * (abs {← emit w ctx} mod abs {← emit x ctx}))"
      if fn == ``Int.tdiv then return s!"(sgn {← emit w ctx} * sgn {← emit x ctx} * (abs {← emit w ctx} div abs {← emit x ctx}))"
      if fn == ``Int.fdiv then return s!"({← emit w ctx} div {← emit x ctx})"
      if fn == ``Int.fmod then return s!"({← emit w ctx} mod {← emit x ctx})"
      if [``BitVec.toNat,``BitVec.toFin,``BitVec.ofFin].contains fn then return ← emit x ctx
      if fn == ``BitVec.toInt then return signedBits (← emit w ctx) (← emit x ctx)
      if fn == ``BitVec.ofInt then return bitsOfInt (← emit w ctx) (← emit x ctx)
      if fn == ``BitVec.msb then return s!"(2 * {← emit x ctx} \\<ge> (2 ^ {← emit w ctx}::nat))"
      if fn == ``Nat.hasNotBit then return s!"(\\<not> {bitAt (← emit w ctx) (← emit x ctx)})"
      if fn == ``Nat.testBit then return bitAt (← emit w ctx) (← emit x ctx)
      if fn == ``BitVec.ofNat then return s!"({← emit x ctx} mod (2 ^ {← emit w ctx}))"
    if let [t,u,v,inst,a,b] := as then
      let bv := t.isAppOfArity ``BitVec 1
      if t == v && (bv || t.isConstOf ``Nat) then
        if t == u then
          for (k,wrap,natOp,bvOp,op) in
              [(``HAnd.hAnd,``instHAndOfAndOp,``Nat.instAndOp,``BitVec.instAndOp,"AND"),
               (``HOr.hOr,``instHOrOfOrOp,``Nat.instOrOp,``BitVec.instOrOp,"OR"),
               (``HXor.hXor,``instHXorOfXorOp,``Nat.instXorOp,``BitVec.instXorOp,"XOR")] do
            if fn == k && inst.isAppOfArity wrap 2 &&
                (if bv then inst.appArg!.isAppOfArity bvOp 1 else inst.appArg!.isConstOf natOp) then
              return s!"({← emit a ctx} {op} {← emit b ctx})"
        for (k,wrap,natOp,bvNat,bvShift,op) in
            [(``HShiftLeft.hShiftLeft,``instHShiftLeftOfShiftLeft,``Nat.instShiftLeft,``BitVec.instHShiftLeftNat,``BitVec.instHShiftLeft,"*"),
             (``HShiftRight.hShiftRight,``instHShiftRightOfShiftRight,``Nat.instShiftRight,``BitVec.instHShiftRightNat,``BitVec.instHShiftRight,"div")] do
          if fn == k && (if bv then
                (u.isConstOf ``Nat && inst.isAppOfArity bvNat 1) ||
                (u.isAppOfArity ``BitVec 1 && inst.isAppOfArity bvShift 2)
              else t == u && inst.isAppOfArity wrap 2 && inst.appArg!.isConstOf natOp) then
            let shifted := s!"({← emit a ctx} {op} (2 ^ {← emit b ctx}))"
            if bv && op == "*" then return s!"({shifted} mod (2 ^ {← emit t.appArg! ctx}))"
            return shifted
      if t.isAppOfArity ``BitVec 1 && t == u && u == v then
        for (k,wrap,base,op) in [(``HDiv.hDiv,``instHDiv,``BitVec.instDiv,"div"),
            (``HMod.hMod,``instHMod,``BitVec.instMod,"mod")] do
          if fn == k && inst.isAppOfArity wrap 2 && inst.appArg!.isAppOfArity base 1 then
            return s!"({← emit a ctx} {op} {← emit b ctx})"
        for (k,wrap,base,op) in [(``HAdd.hAdd,``instHAdd,``BitVec.instAdd,"+"),
            (``HSub.hSub,``instHSub,``BitVec.instSub,"-"),(``HMul.hMul,``instHMul,``BitVec.instMul,"*")] do
          if fn == k && inst.isAppOfArity wrap 2 && inst.appArg!.isAppOfArity base 1 then
            let modulus := s!"(2 ^ {← emit t.appArg! ctx})"
            let x ← emit a ctx
            let y ← emit b ctx
            if op == "-" then return s!"(({x} + {modulus} - {y}) mod {modulus})"
            return s!"(({x} {op} {y}) mod {modulus})"
    if e.isConstOf ``Bool.true then return "True"
    if e.isConstOf ``Bool.false then return "False"
    if let [a] := as then
      if fn == ``Bool.not then return s!"(\\<not> {← emit a ctx})"
      if fn == ``List.nil then
        let (t,_) ← domainGuard (fun v c => emit v c) a "unused" ctx
        return s!"([]::{t} list)"
      if fn == ``Option.none then
        let (t,_) ← domainGuard (fun v c => emit v c) a "unused" ctx
        return s!"(None::{t} option)"
    if let [a,b] := as then
      if fn == ``Bool.xor then return s!"({← emit a ctx} \\<noteq> {← emit b ctx})"
      if fn == ``Bool.and then return s!"({← emit a ctx} \\<and> {← emit b ctx})"
      if fn == ``Bool.or then return s!"({← emit a ctx} \\<or> {← emit b ctx})"
      if fn == ``List.reverse then return s!"(rev {← emit b ctx})"
      if fn == ``List.length then return s!"(length {← emit b ctx})"
      if fn == ``Option.some then return s!"(Some {← emit b ctx})"
    if let [_,a,b] := as then
      if fn == ``List.concat then return s!"({← emit a ctx} @ [{← emit b ctx}])"
      if fn == ``List.cons then return s!"({← emit a ctx} # {← emit b ctx})"
    if let [t,u,v,inst,a,b] := as then
      if fn == ``HAppend.hAppend && t == u && u == v && t.isAppOfArity ``Array 1 &&
          inst.isAppOfArity ``instHAppendOfAppend 2 && inst.appArg!.isAppOfArity ``Array.instAppend 1 then
        return s!"({← emit a ctx} @ {← emit b ctx})"
      if fn == ``HAppend.hAppend && t == u && u == v && t.isAppOfArity ``List 1 &&
          inst.isAppOfArity ``instHAppendOfAppend 2 && inst.appArg!.isAppOfArity ``List.instAppend 1 then
        return s!"({← emit a ctx} @ {← emit b ctx})"
      if fn == ``HPow.hPow && u.isConstOf ``Nat && t == v.consumeMData &&
          inst.isAppOfArity ``instHPow 3 && inst.appArg!.isAppOfArity ``instPowNat 2 &&
          ((t.isConstOf ``Nat && inst.appArg!.appArg!.isConstOf ``instNatPowNat) ||
           (t.isConstOf ``Int && inst.appArg!.appArg!.isConstOf ``Int.instNatPow)) then
        return s!"({← emit a ctx} ^ {← emit b ctx})"
    if e.isConstOf ``True then return "True"
    if e.isConstOf ``False then return "False"
    if e.isConstOf ``Nat.zero then return "(0::nat)"
    if let [a] := as then
      if fn == ``Not then return s!"(\\<not> {← emit a ctx})"
      if fn == ``Nat.succ then return s!"(Suc {← emit a ctx})"
    if let [t,inst,x] := as then
      if t.isAppOfArity ``BitVec 1 then
        if fn == ``Complement.complement && inst.isAppOfArity ``BitVec.instComplement 1 then
          return s!"((2 ^ {← emit t.appArg! ctx}) - 1 - {← emit x ctx})"
        if fn == ``Neg.neg && inst.isAppOfArity ``BitVec.instNeg 1 then
          let m := s!"(2 ^ {← emit t.appArg! ctx})"
          return s!"(({m} - {← emit x ctx}) mod {m})"
      if fn == ``Neg.neg && t.isConstOf ``Int && inst.isConstOf ``Int.instNegInt then
        return s!"(- {← emit x ctx})"
      if (fn == ``Nat.cast || fn == ``NatCast.natCast) && t.isConstOf ``Int && inst.isConstOf ``instNatCastInt then
        return s!"(int {← emit x ctx})"
      if (fn == ``Nat.cast || fn == ``NatCast.natCast) && t.isConstOf ``Rat && inst.isConstOf ``Rat.instNatCast then
        return s!"(of_nat {← emit x ctx}::rat)"
      if (fn == ``Int.cast || fn == ``IntCast.intCast) && t.isConstOf ``Rat && inst.isConstOf ``Rat.instIntCast then
        return s!"(of_int {← emit x ctx}::rat)"
    if let [t,n,inst] := as then
      if fn == ``OfNat.ofNat && t.consumeMData.isConstOf ``Int && inst.getAppFn.isConstOf ``instOfNat then
        if let some k := n.rawNatLit? then return s!"({k}::int)"
      if fn == ``OfNat.ofNat &&
          (t.consumeMData.isConstOf ``Nat || t.consumeMData.isConstOf `Lean.Grind.CommRing.Var) &&
          inst.getAppFn.isConstOf ``instOfNatNat then
        return ← emit n ctx
    if let [t,u,v,inst,a,b] := as then
      if t.isAppOfArity ``Fin 1 && t == u && t == v then
        for (k,wrap,base,op) in [(``HAdd.hAdd,``instHAdd,``Fin.instAdd,"+"),
            (``HSub.hSub,``instHSub,``Fin.instSub,"-"), (``HDiv.hDiv,``instHDiv,``Fin.instDiv,"div"),
            (``HAnd.hAnd,``instHAndOfAndOp,``Fin.instAndOp,"AND"),
            (``HOr.hOr,``instHOrOfOrOp,``Fin.instOrOp,"OR"),
            (``HXor.hXor,``instHXorOfXorOp,``Fin.instXorOp,"XOR"),
            (``HShiftLeft.hShiftLeft,``instHShiftLeftOfShiftLeft,``Fin.instShiftLeft,"left"),
            (``HShiftRight.hShiftRight,``instHShiftRightOfShiftRight,``Fin.instShiftRight,"right"),
            (``HMul.hMul,``instHMul,``Fin.instMul,"*"), (``HMod.hMod,``instHMod,``Fin.instMod,"mod")] do
          if fn == k && inst.isAppOfArity wrap 2 && inst.appArg!.isAppOfArity base 1 then
            let x ← emit a ctx
            let y ← emit b ctx
            let n ← emit t.appArg! ctx
            let body := match op with
              | "-" => s!"({n} - {y} + {x})"
              | "left" => s!"({x} * (2 ^ {y}))"
              | "right" => s!"({x} div (2 ^ {y}))"
              | _ => s!"({x} {op} {y})"
            if op == "mod" || op == "div" then return body
            return s!"({body} mod {n})"
      if [t,u,v].all (·.isConstOf ``Int) then
        for (k,wrap,base,op) in [(``HAdd.hAdd,``instHAdd,``Int.instAdd,"+"),
            (``HMul.hMul,``instHMul,``Int.instMul,"*"), (``HSub.hSub,``instHSub,``Int.instSub,"-"),
            (``HDiv.hDiv,``instHDiv,``Int.instDiv,"div"), (``HMod.hMod,``instHMod,``Int.instMod,"mod")] do
          if fn == k && inst.isAppOfArity wrap 2 && inst.appArg!.isConstOf base then
            if op == "div" || op == "mod" then
              unless b.isAppOfArity ``OfNat.ofNat 3 && b.appFn!.appArg!.rawNatLit?.getD 0 > 0 do
                -- Lean Euclidean remainders stay nonnegative for negative divisors.
                let dividend ← emit a ctx
                let divisor ← emit b ctx
                if op == "mod" then return s!"({dividend} mod (abs {divisor}))"
                return s!"(sgn {divisor} * ({dividend} div (abs {divisor})))"
            return s!"({← emit a ctx} {op} {← emit b ctx})"
      if [t,u,v].all (·.isConstOf ``Nat) then
        for (k,wrap,base,op) in [(``HAdd.hAdd,``instHAdd,``instAddNat,"+"),
            (``HDiv.hDiv,``instHDiv,``Nat.instDiv,"div"), (``HMod.hMod,``instHMod,``Nat.instMod,"mod"),
            (``HMul.hMul,``instHMul,``instMulNat,"*"), (``HSub.hSub,``instHSub,``instSubNat,"-")] do
          if fn == k && inst.isAppOfArity wrap 2 && inst.appArg!.isConstOf base then
            return s!"({← emit a ctx} {op} {← emit b ctx})"
    if let [t,inst,a,b] := as then
      if let some op := standardMinMaxOperator? e.getAppFn inst t then
        let x ← emit a ctx
        let y ← emit b ctx
        if t.isAppOfArity ``BitVec 1 then return s!"({op} {x} {y})"
        let some (w,signed) := machineType? t | throw "standard machine Min/Max type changed"
        if signed then return bitsOfInt w s!"({op} {signedBits w x} {signedBits w y})"
        return s!"({op} {x} {y})"
      if let some rel := orderName? inst then
        if fn == ``LE.le || fn == ``LT.lt then return s!"({rel} {← emit a ctx} {← emit b ctx})"
        if fn == ``GE.ge || fn == ``GT.gt then return s!"({rel} {← emit b ctx} {← emit a ctx})"
      -- An explicit order dictionary may define a different relation.
      -- Apply the stored function instead of assuming the built-in order.
      if (fn == ``LE.le && inst.isAppOfArity ``LE.mk 2) ||
          (fn == ``LT.lt && inst.isAppOfArity ``LT.mk 2) then
        return ← emit (mkApp2 inst.appArg! a b).headBeta ctx
      if t.isAppOfArity ``Fin 1 || t.isAppOfArity ``BitVec 1 then
        let (lt,le) := if t.isAppOfArity ``Fin 1 then (``instLTFin,``instLEFin)
          else (``instLTBitVec,``instLEBitVec)
        for (k,base,op) in [(``LT.lt,lt,"<"),(``LE.le,le,"\\<le>"),
            (``GT.gt,lt,">"),(``GE.ge,le,"\\<ge>")] do
          if fn == k && inst.isAppOfArity base 1 then
            return s!"({← emit a ctx} {op} {← emit b ctx})"
      if t.isConstOf ``Int then
        for (k,base,op) in [(``Dvd.dvd,``Int.instDvd,"dvd"),(``LT.lt,``Int.instLTInt,"<"),(``LE.le,``Int.instLEInt,"\\<le>"),
            (``GE.ge,``Int.instLEInt,"\\<ge>"),(``GT.gt,``Int.instLTInt,">")] do
          if fn == k && inst.isConstOf base then
            return s!"({← emit a ctx} {op} {← emit b ctx})"
      if t.isConstOf ``Nat then
        for (k,base,op) in [(``Dvd.dvd,``Nat.instDvd,"dvd"), (``GE.ge,``instLENat,"\\<ge>"),
            (``GT.gt,``instLTNat,">"), (``LT.lt,``instLTNat,"<"),(``LE.le,``instLENat,"\\<le>")] do
          if fn == k && inst.isConstOf base then
            return s!"({← emit a ctx} {op} {← emit b ctx})"
        if fn == ``Max.max && inst.isConstOf ``Nat.instMax then
          return s!"(max {← emit a ctx} {← emit b ctx})"
    if e.isAppOfArity ``Fin.val 2 then return ← emit e.appArg! ctx
    if let [a,b] := as then
      for (k,op) in [(``And,"\\<and>"),(``Or,"\\<or>"),(``Iff,"\\<longleftrightarrow>"),
          (``Int.le,"\\<le>"),(``Int.lt,"<"),
          (``Nat.add,"+"),(``Nat.mul,"*"),(``Nat.sub,"-"),(``Nat.lt,"<"),(``Nat.le,"\\<le>")] do
        if fn == k then return s!"({← emit a ctx} {op} {← emit b ctx})"
    if let [t,a,b] := as then
      if fn == ``Eq || fn == ``Ne then
        if t.isAppOfArity ``Array 1 && t.appArg!.isConstOf `String.Slice && fn == ``Eq &&
            b.isAppOfArity ``List.toArray 2 && b.appArg!.isAppOfArity ``List.nil 1 then
          return s!"({← sliceArrayContents a (fun x => emit x ctx)} = [])"
        unless guardedType t do
          let _ ← ty t
        let op := if fn == ``Eq then "=" else "\\<noteq>"
        return s!"({← emit a ctx} {op} {← emit b ctx})"
    throw s!"unsupported expression {e}"

partial def steps (e : Expr) : Option (List String) := do
  match e with
  | .mdata _ body => steps body
  | .lam _ t body _ =>
    let t := t.consumeMData
    if t.isAppOfArity ``Decidable 1 || t.isAppOfArity ``BEq 1 then none
    if t.isAppOfArity ``LE 1 || t.isAppOfArity ``LT 1 then none
    if t.isAppOfArity `Lean.Grind.IntModule 1 then
      return ← steps body
    if t.isAppOfArity `Lean.Grind.NoNatZeroDivisors 2 then
      return "rule impI" :: (← steps body)
    if t.isAppOfArity ``Eq 3 then
      return "rule impI" :: (← steps body)
    if t.isAppOfArity ``Inhabited 1 then
      let (_,g) ← (domainGuard (fun v c => emit v c) t.appArg! "fallback" []).toOption
      return ["rule allI"] ++ (if g.isSome then ["rule impI"] else []) ++ (← steps body)
    if carrierBinder t then
      if let .lam _ cls inner _ := body then
        let cls := cls.consumeMData
        if cls.isAppOfArity `Lean.Grind.IntModule 1 then
          let inner := inner.instantiateRev #[mkFVar ⟨`bridgeIntModule⟩,
            mkFVar ⟨`bridgeIntModuleDict⟩]
          return ← steps inner
      -- Replace the type binder by the same marker shape used by emit.
      -- Only carrier recognition is needed here, never a printed set name.
      return "rule allI" :: (← steps (body.instantiate1 (mkFVar ⟨.num .anonymous 0⟩)))
    if t.isSort && t != mkSort .zero then none
    if guardedType t then
      return ["rule allI", "rule impI"] ++ (← steps body)
    -- A local type synonym may have unfolded to a function domain.
    let rule := if (ty t).isOk then "allI" else if t.isConst then "impI | rule allI" else "impI"
    return ("rule " ++ rule) :: (← steps body)
  | .letE _ _ v body _ => steps (body.instantiate1 v)
  | .bvar _ => return ["assumption | simp"]
  | _ =>
    if e.isAppOfArity ``Exists.intro 4 then
      let t := e.getAppArgs[0]!
      if guardedType t then
        -- Solve the witness equation before checking the domain restriction.
        guard (e.appArg!.isAppOfArity ``rfl 2 || e.appArg!.isAppOfArity ``Eq.refl 2)
        return ["rule exI", "rule conjI[rotated]", "rule refl",
          "assumption | (simp only: mem_Collect_eq if_bool_eq_conj; blast)"]
      guard (ty t).isOk
      return "rule exI" :: (← steps e.appArg!)
    if e.isAppOfArity ``False.elim 2 then
      return "rule FalseE" :: (← steps e.appArg!)
    if e.isAppOfArity ``Classical.byContradiction 2 then
      match e.appArg! with
      | .lam _ _ body _ =>
        if body.isApp then
          if let .bvar 0 := body.appFn! then
            return ["rule ccontr", "rule notE", "assumption"] ++ (← steps body.appArg!)
        return "rule ccontr" :: (← steps body)
      | _ => none
    if e.isAppOfArity ``Or.symm 2 then
      return ["rule impI", "erule disjE", "rule disjI2", "assumption", "rule disjI1", "assumption"]
    -- The valuation rules are reflexivity after lowering to residues.
    if e.isAppOfArity ``Fin.val_pow 3 || e.isAppOfArity ``BitVec.toNat_pow 3 then
      return ["rule refl"]
    if e.isAppOfArity ``Nat.powMod_def 3 then return ["simp only: bridge_powmod_def"]
    if e.isAppOfArity ``Nat.le_refl 1 then return ["rule order_refl"]
    if e.isAppOfArity ``Nat.add_assoc 3 then return ["rule add.assoc"]
    if e.isAppOfArity ``Nat.mul_assoc 3 then return ["rule mult.assoc"]
    for (name,arity,rule) in [(``Nat.le_trans,5,"order_trans"),
        (``Nat.lt_trans,5,"less_trans"), (``Nat.lt_of_lt_of_le,5,"less_le_trans"),
        (``Nat.lt_of_le_of_lt,5,"le_less_trans"), (``Nat.le_antisymm,4,"order_antisym"),
        (``Iff.mp,4,"iffD1"), (``Iff.mpr,4,"iffD2")] do
      if e.isAppOfArity name arity then
        return ("rule " ++ rule) :: ((← steps e.appFn!.appArg!) ++ (← steps e.appArg!))
    if e.isAppOfArity ``Nat.add_comm 2 then return ["rule add.commute"]
    if e.isAppOfArity ``Nat.mul_comm 2 then return ["rule mult.commute"]
    if e.isAppOfArity ``Nat.le_of_lt 2 then return ["rule impI", "erule less_imp_le"]
    if e.isAppOfArity ``Nat.le_of_lt 3 then return "rule less_imp_le" :: (← steps e.appArg!)
    if e.isAppOfArity ``Nat.succ_ne_zero 1 then return ["rule Suc_not_Zero"]
    -- Boolean proof reflection carries propositions through equalities with
    -- true/false; replay the corresponding source premise explicitly.
    if e.isAppOfArity ``eq_true 2 then return "rule bridge_eq_true" :: (← steps e.appArg!)
    if e.isAppOfArity ``eq_false 2 then return "rule bridge_eq_false" :: (← steps e.appArg!)
    -- Both propositional equality and iff are equality on HOL bool.
    -- Eq.mp at higher universes transports data, not a proof of a proposition.
    if e.isAppOfArity ``propext 3 then return ← steps e.appArg!
    if e.isAppOfArity ``Iff.rfl 1 then return ["rule refl"]
    if e.isAppOfArity ``Iff.symm 3 then return "rule HOL.sym" :: (← steps e.appArg!)
    if e.isAppOfArity ``Iff.trans 5 then
      return "rule HOL.trans" :: ((← steps e.appFn!.appArg!) ++ (← steps e.appArg!))
    if e.isAppOfArity ``Eq.mp 4 || e.isAppOfArity ``Eq.mpr 4 then
      guard (e.getAppFn.constLevels! == [.zero])
      let rule := if e.isAppOf ``Eq.mp then "rule iffD1" else "rule iffD2"
      -- A congruence rewrite can simplify the transported reflexive
      -- equivalence to True before the final introduction step.
      let finalSteps ← steps e.appArg!
      let last := if e.appArg!.isAppOfArity ``Iff.rfl 1 then ["rule refl | rule TrueI"] else finalSteps
      let transport ← steps e.appFn!.appArg!
      -- A bare arg_cong leaves the predicate schematic. Replay the source
      -- equation directly when its direction and arithmetic law are known.
      if let "rule arg_cong" :: eqSteps := transport then
        let reversed := eqSteps.head? == some "rule HOL.sym"
        let eqSteps := if reversed then eqSteps.drop 1 else eqSteps
        if let [law] := eqSteps then
          if ["rule add.commute", "rule mult.commute", "rule add.assoc", "rule mult.assoc"].contains law then
            let dir := if reversed != e.isAppOf ``Eq.mp then "[symmetric]" else ""
            return ("subst " ++ (law.drop 5).toString ++ dir) :: last
          if law == "assumption | simp" && last == ["rule refl | simp"] then
            return ["assumption | simp"]
      return rule :: (transport ++ last)
    if e.isAppOfArity ``And.left 3 && !e.appArg!.isBVar then
      return "rule conjunct1" :: (← steps e.appArg!)
    if e.isAppOfArity ``And.right 3 && !e.appArg!.isBVar then
      return "rule conjunct2" :: (← steps e.appArg!)
    if e.isAppOfArity ``Eq.symm 4 then return "rule HOL.sym" :: (← steps e.appArg!)
    if e.isAppOfArity ``Eq.trans 6 then
      return "rule HOL.trans" :: ((← steps e.appFn!.appArg!) ++ (← steps e.appArg!))
    if e.isAppOfArity ``congrArg 6 then return "rule arg_cong" :: (← steps e.appArg!)
    if e.isAppOfArity ``Iff.intro 4 then
      return "rule iffI" :: (("rule mp" :: (← steps e.appFn!.appArg!)) ++
        ["assumption", "rule mp"] ++ (← steps e.appArg!) ++ ["assumption"])
    if e.isAppOfArity ``Or.inl 2 then return ["rule impI", "rule disjI1", "assumption | simp"]
    if e.isAppOfArity ``Or.inr 2 then return ["rule impI", "rule disjI2", "assumption | simp"]
    if e.isAppOfArity ``Or.inl 3 then return "rule disjI1" :: (← steps e.appArg!)
    if e.isAppOfArity ``Or.inr 3 then return "rule disjI2" :: (← steps e.appArg!)
    if e.isAppOfArity ``And.intro 4 then
      return "rule conjI" :: ((← steps e.appFn!.appArg!) ++ (← steps e.appArg!))
    if e.isAppOfArity ``rfl 2 then
      let t := e.getAppArgs[0]!
      guard ((ty t).isOk || guardedType t)
      return ["rule refl | simp"]
    if e.isAppOfArity ``Eq.refl 2 then return ["rule refl | simp"]
    if e.isAppOfArity ``True.intro 0 then return ["rule TrueI"]
    if e.isAppOfArity ``id 1 then return ["rule impI", "assumption | simp"]
    if e.isAppOfArity ``And.left 3 then return ["erule conjunct1"]
    if e.isAppOfArity ``And.right 3 then return ["erule conjunct2"]
    if e.isAppOfArity ``id 2 then return ← steps e.appArg!
    none

def isProofDeclaration (env : Environment) (type : Expr) : Bool :=
  match Kernel.check env {} type with
  | .ok sort => (Kernel.isDefEq env {} sort (mkSort .zero)).toOption == some true
  | .error _ => false

partial def ownedProofHelperName (owner candidate : Name) : Bool :=
  match candidate with
  | .str parent component =>
    owner.isPrefixOf parent && component.startsWith "_proof_" &&
      (parent == owner || ownedProofHelperName owner parent)
  | _ => false

def sourceProofBody? (env : Environment) (name : Name) (levels : List Level) : Option Expr := do
  let some info := env.constants.map₂.find? name | none
  guard (isProofDeclaration env info.type)
  let (body, levelParams) ← match info with
    | .defnInfo defn => if defn.safety == .safe then some (defn.value, defn.levelParams) else none
    | .thmInfo thm => some (thm.value, thm.levelParams)
    | _ => none
  return body.instantiateLevelParams levelParams levels

-- Inline only safe definitions and theorem values nested under the current source owner.
-- This exposes Lean-generated `_proof_*` helpers without unfolding imported
-- library declarations or unrelated user definitions. The fuel bounds every
-- path; Isabelle still checks the resulting tactic against the original goal.
partial def expandProofHelpers (env : Environment) (owner : Name) (e : Expr) (fuel : Nat) : Expr × Nat := Id.run do
  if fuel == 0 then return (e, 0)
  let fuel := fuel - 1
  let fn := e.getAppFn
  if let some name := fn.constName? then
    if ownedProofHelperName owner name then
      if let some body := sourceProofBody? env name fn.constLevels! then
        let expanded := (mkAppN body e.getAppArgs).headBeta
        if expanded != e then return expandProofHelpers env owner expanded fuel
  match e with
  | .app f a =>
    let (f, fuel) := expandProofHelpers env owner f fuel
    let (a, fuel) := expandProofHelpers env owner a fuel
    return (mkApp f a, fuel)
  | .forallE n t b bi =>
    let (t, fuel) := expandProofHelpers env owner t fuel
    let (b, fuel) := expandProofHelpers env owner b fuel
    return (.forallE n t b bi, fuel)
  | .lam n t b bi =>
    let (t, fuel) := expandProofHelpers env owner t fuel
    let (b, fuel) := expandProofHelpers env owner b fuel
    return (.lam n t b bi, fuel)
  | .letE n t v b nondep =>
    let (t, fuel) := expandProofHelpers env owner t fuel
    let (v, fuel) := expandProofHelpers env owner v fuel
    let (b, fuel) := expandProofHelpers env owner b fuel
    return (.letE n t v b nondep, fuel)
  | .mdata md b =>
    let (b, fuel) := expandProofHelpers env owner b fuel
    return (.mdata md b, fuel)
  | .proj n i b =>
    let (b, fuel) := expandProofHelpers env owner b fuel
    return (.proj n i b, fuel)
  | _ => return (e, fuel)

-- An unparameterized data type with nullary constructors is in bijection
-- with the initial segment of the naturals indexed by constructor order.
def enumSize? (env : Environment) (n : Name) : Option Nat := do
  let some (.inductInfo d) := env.constants.map₂.find? n | none
  let .sort (.succ _) := d.type | none
  guard (d.numParams == 0 && d.numIndices == 0 && d.all.length == 1 && !d.isUnsafe)
  for ctor in d.ctors do
    let some (.ctorInfo c) := env.find? ctor | none
    guard (c.numFields == 0 && c.type.isConstOf n)
  return d.ctors.length

def lowerEnums (env : Environment) (e : Expr) : Expr :=
  e.replace fun node => do
    let .const n _ := node | none
    if let some size := enumSize? env n then
      return mkApp (mkConst ``Fin) (mkRawNatLit size)
    let some (.ctorInfo c) := env.constants.map₂.find? n | none
    let _ ← enumSize? env c.induct
    return mkRawNatLit c.cidx

private def unfoldAbbrevTypes (env : Environment) (input : Expr) : Expr := Id.run do
  let mut current := input
  for _ in [:32] do
    let next := current.replace fun node => do
      let .const n levels := node.getAppFn | none
      let some (.defnInfo d) := env.constants.map₂.find? n | none
      guard (d.safety == .safe && d.hints == .abbrev && d.levelParams.length == levels.length)
      return (mkAppN (d.value.instantiateLevelParams d.levelParams levels) node.getAppArgs).headBeta
    if next == current || next.approxDepth > 512 then break
    current := next
  return current

structure DataEnv where
  symbols : NameMap Expr := {}
  phantom : NameMap Expr := {}
  functions : Nat := 0
  derivations : NameMap Expr := {}
  interp : Option Name := none
  relations : Nat := 0
  relInfo : Array (String × Nat × String) := #[]
  declarations : String := ""
  datatypeDeclarations : Array String := #[]
  datatypeReferences : Array (Array String) := #[]
  count : Nat := 0

private def datatypeMarker? (e : Expr) : Option (Nat × Bool) := do
  let .fvar ⟨.str (.num .anonymous i) kind⟩ := e | none
  if kind == "datatype" then return (i, false)
  if kind == "validatedDatatype" then return (i, true)
  none

private def registeredDatatypeMarker? (ds : DataEnv) (e : Expr) : Option (Nat × Bool) := do
  let n ← e.getAppFn.constName?
  let marker ← ds.symbols.find? n
  datatypeMarker? marker

private partial def containsUnicodeScalarType : Expr → Bool
  | .const n _ => n == ``Char || n == ``String
  | .app f a => containsUnicodeScalarType f || containsUnicodeScalarType a
  | .forallE _ t b _ | .lam _ t b _ => containsUnicodeScalarType t || containsUnicodeScalarType b
  | .letE _ t v b _ => containsUnicodeScalarType t || containsUnicodeScalarType v || containsUnicodeScalarType b
  | .mdata _ b | .proj _ _ b => containsUnicodeScalarType b
  | _ => false

private partial def containsValidatedDatatypeMarker : Expr → Bool
  | e@(.fvar _) => (datatypeMarker? e).map (·.2) |>.getD false
  | .app f a => containsValidatedDatatypeMarker f || containsValidatedDatatypeMarker a
  | .forallE _ t b _ | .lam _ t b _ =>
      containsValidatedDatatypeMarker t || containsValidatedDatatypeMarker b
  | .letE _ t v b _ =>
      containsValidatedDatatypeMarker t || containsValidatedDatatypeMarker v ||
        containsValidatedDatatypeMarker b
  | .mdata _ b | .proj _ _ b => containsValidatedDatatypeMarker b
  | _ => false

def pinnedCommMonFunction (name : Name) : Bool :=
  [`Lean.Grind.CommRing.Mon.revlex, `Lean.Grind.CommRing.Mon.div,
    `Lean.Grind.CommRing.Mon.divides, `Lean.Grind.CommRing.Mon.lcm].contains name

def DataEnv.lower (ds : DataEnv) (e : Expr) : Expr :=
  -- A derivation in Type conveys only inhabitation when its binder
  -- is unused. Never replace a derivation value or an indexed type itself.
  let e := if ds.derivations.isEmpty then e else e.replace fun node => do
    let .forallE x dom body bi := node | none
    guard (!body.hasLooseBVar 0)
    let some n := dom.getAppFn.constName? | none
    let some mark := ds.derivations.find? n | none
    return mkForall x bi (mkAppN mark dom.getAppArgs) body
  let marked := e.replace fun node => do
    if let .app (.const n _) _ := node then
      if let some v := ds.phantom.find? n then return v
    let .const n _ := node | none
    ds.symbols.find? n
  Id.run do
    let mut term := marked
    for _ in [:32] do
      let next := term.replace fun node => do
        let .proj n j obj := node | none
        let some marker := ds.symbols.find? n | none
        let some (i, _) := datatypeMarker? marker | none
        return mkApp (mkFVar ⟨.str (.num (.num .anonymous i) j) "field"⟩) obj
      if next == term then break
      term := next
    return term

-- Verify every branch on arbitrary fields before replacing a local
-- constructor index with a HOL case expression. Never trust the suffix alone.
private def indexMarker? (env : Environment) (d : InductiveVal) (key : Name) : Option Expr := do
  let idx := mkCtorIdxName d.name
  let some (.defnInfo defn) := env.find? idx | none
  guard (defn.levelParams.isEmpty && defn.safety == .safe &&
    defn.type == mkForall .anonymous .default (mkConst d.name) (mkConst ``Nat))
  let mut marker := mkFVar ⟨.str (.num key d.ctors.length) "ctorIndex"⟩
  for k in d.ctors do
    let some (.ctorInfo c) := env.find? k | none
    guard c.levelParams.isEmpty
    let mut t := c.type
    let mut fields := #[]
    let mut obj := mkConst k
    for j in [:c.numFields] do
      let .forallE _ a b _ := t | none
      fields := fields.push a
      obj := mkApp obj (mkBVar (c.numFields - j - 1))
      t := b
    let close := fun body => fields.foldr (fun a b => mkLambda .anonymous .default a b) body
    let lhs := close (mkApp (mkConst idx) obj)
    let rhs := close (mkRawNatLit c.cidx)
    guard ((Kernel.isDefEq env {} lhs rhs).toOption == some true)
    marker := mkApp marker (mkRawNatLit c.numFields)
  return marker

-- Only first-order, monomorphic datatypes with an inhabited base case.
-- Never interpolate a user-supplied identifier into the target grammar.
def DataEnv.extend (ds : DataEnv) (env : Environment) (n : Name) : Option DataEnv := do
  guard ((ds.symbols.find? n).isNone)
  let some (.inductInfo d) := env.constants.map₂.find? n | none
  let .sort (.succ _) := d.type | none
  guard (d.numParams == 0 && d.numIndices == 0 && d.all.length == 1 && !d.isUnsafe)
  guard (enumSize? env n).isNone
  let i := ds.count
  let key := Name.num .anonymous i
  let mut symbols := ds.symbols
  let mut cases := #[]
  let mut datatypeReferences := #[]
  let mut validityCases : Array (String × Array String × Array (Option String)) := #[]
  let mut needsValidity := false
  let mut base := false
  for k in d.ctors do
    let some (.ctorInfo c) := env.find? k | none
    let mut t := c.type
    let mut recursive := false
    let mut fields := ""
    let mut fieldVars : Array String := #[]
    let mut fieldGuards : Array (Option String) := #[]
    for j in [:c.numFields] do
      let .forallE _ a b _ := t | none
      guard (!b.hasLooseBVars && !a.isForall)
      let fieldVar := s!"field{j}"
      if a.isConstOf n then
        recursive := true
        fields := fields ++ s!" bridge_data{i}"
        fieldVars := fieldVars.push fieldVar
        fieldGuards := fieldGuards.push (some s!"bridge_data_valid{i} {fieldVar}")
      else
        -- Expand transparent aliases before the final pass that replaces
        -- already-discovered datatype dependencies with their markers.
        let fieldType := ds.lower (unfoldAbbrevTypes env (ds.lower a))
        let field ← (ty fieldType).toOption
        let fieldGuard? := if let some (fieldIndex, true) := datatypeMarker? fieldType then
            some s!"bridge_data_valid{fieldIndex} {fieldVar}"
          else match carrier? fieldType with
            | some (domain, _) =>
                if domain == "UNIV" then none else some s!"{fieldVar} \\<in> {domain}"
            | none => none
        if containsUnicodeScalarType fieldType || containsValidatedDatatypeMarker fieldType then
          guard (fieldGuard?.isSome)
        if let some _ := registeredDatatypeMarker? ds fieldType then
          if let some (fieldIndex, true) := registeredDatatypeMarker? ds fieldType then
            fieldGuards := fieldGuards.push (some s!"bridge_data_valid{fieldIndex} {fieldVar}")
            needsValidity := true
          else
            fieldGuards := fieldGuards.push none
        else
          fieldGuards := fieldGuards.push fieldGuard?
          if fieldGuard?.isSome then needsValidity := true
        fieldVars := fieldVars.push fieldVar
        if d.ctors.length == 1 then
          fields := fields ++ s!" (bridge_field{i}_{j}: \"{field}\")"
          datatypeReferences := datatypeReferences.push s!"bridge_field{i}_{j}"
        else
          fields := fields ++ " \"" ++ field ++ "\""
      t := b
    guard (t.isConstOf n)
    base := base || !recursive
    let ctorName := s!"BridgeC{i}_{c.cidx}"
    cases := cases.push (ctorName ++ fields)
    datatypeReferences := datatypeReferences.push ctorName
    validityCases := validityCases.push (ctorName, fieldVars, fieldGuards)
    symbols := symbols.insert k (mkFVar ⟨.str (.num key c.cidx) "ctor"⟩)
  guard base
  let markerKind := if needsValidity then "validatedDatatype" else "datatype"
  symbols := symbols.insert n (mkFVar ⟨.str key markerKind⟩)
  if let some idx := indexMarker? env d key then
    symbols := symbols.insert (mkCtorIdxName n) idx
  let line := s!"datatype bridge_data{i} = " ++ String.intercalate " | " cases.toList
  let mut declarations := ds.declarations ++ line ++ "\n"
  if needsValidity then
    let clauses := validityCases.map fun (ctor, vars, guards) => Id.run do
      let pattern := if vars.isEmpty then ctor else s!"({ctor} {String.intercalate " " vars.toList})"
      let active := guards.filterMap id
      let body := if active.isEmpty then "True" else "(" ++ String.intercalate " \\<and> " active.toList ++ ")"
      return s!"\"bridge_data_valid{i} {pattern} = {body}\""
    declarations := declarations ++ s!"fun bridge_data_valid{i} :: \"bridge_data{i} \\<Rightarrow> bool\" where\n" ++
      String.intercalate " |\n" clauses.toList ++ "\n"
  let datatypeDeclaration := (declarations.drop ds.declarations.length).toString
  let next := {ds with symbols, declarations, count := i+1}
  return {next with
    datatypeDeclarations := next.datatypeDeclarations.push datatypeDeclaration
    datatypeReferences := next.datatypeReferences.push datatypeReferences}

def DataEnv.extendAll (ds : DataEnv) (env : Environment) (names : Array Name) : DataEnv := Id.run do
  let candidates := names.filter fun n =>
    match env.constants.map₂.find? n with
    | some (.inductInfo _) => true
    | _ => false
  let ordered := candidates.mergeSort Name.lt
  let mut out := ds
  for _ in [:ordered.size + 1] do
    let previousCount := out.count
    for n in ordered do
      if let some next := out.extend env n then out := next
    if out.count == previousCount then break
  return out

private def hasBridgeDataReference (text : String) (index : Nat) : Bool := Id.run do
  let marker := s!"bridge_data{index}"
  for suffix in (text.splitOn marker).drop 1 do
    if !(suffix.toList.head?.map Char.isDigit).getD false then return true
  return false

private def hasGeneratedNameReference (text name : String) : Bool := Id.run do
  let chars := text.toList.toArray
  let needle := name.toList.toArray
  if needle.isEmpty || chars.size < needle.size then return false
  for i in [:chars.size - needle.size + 1] do
    let sameName := (List.range needle.size).all fun j => chars[i+j]! == needle[j]!
    if !sameName then continue
    let ident : Char → Bool := fun c => c.isAlphanum || c == '_'
    let leftBoundary := i == 0 || !ident chars[i-1]!
    let after := i + needle.size
    let rightBoundary := after == chars.size || !ident chars[after]!
    if leftBoundary && rightBoundary then return true
  return false

def DataEnv.pruneUnusedDatatypeDeclarations (ds : DataEnv) (output : String) : String := Id.run do
  let allData := String.join ds.datatypeDeclarations.toList
  if allData.isEmpty then return output
  let withoutData := output.replace allData ""
  let mut keep := Array.replicate ds.datatypeDeclarations.size false
  for i in [:keep.size] do
    let references := ds.datatypeReferences[i]?.getD #[]
    if hasBridgeDataReference withoutData i || references.any (hasGeneratedNameReference withoutData) then
      keep := keep.set! i true
  for _ in [:keep.size] do
    let previous := keep
    for i in [:keep.size] do
      if previous[i]! then
        for j in [:keep.size] do
          if hasBridgeDataReference ds.datatypeDeclarations[i]! j then keep := keep.set! j true
    if keep == previous then break
  let mut retained := #[]
  for i in [:keep.size] do
    if keep[i]! then retained := retained.push ds.datatypeDeclarations[i]!
  let pruned := output.replace allData (String.join retained.toList)
  for i in [:keep.size] do
    if !keep[i]! then
      let references := ds.datatypeReferences[i]?.getD #[]
      if hasBridgeDataReference pruned i || references.any (hasGeneratedNameReference pruned) then
        return output
  return pruned

-- Erase a single type parameter only when every constructor field is
-- either Nat or a direct recursive occurrence at that same parameter.
def DataEnv.addTree (ds : DataEnv) (env : Environment) (n : Name) : Option DataEnv := do
  let some (.inductInfo d) := env.constants.map₂.find? n | none
  let u := mkSort (.succ .zero)
  guard (d.numParams == 1 && d.numIndices == 0 && d.all.length == 1 && d.isRec &&
    !d.isUnsafe && d.levelParams.isEmpty && d.type.isForall &&
    d.type.bindingDomain! == u && d.type.bindingBody! == u)
  let tag := mkFVar ⟨`treeParameter⟩
  let self := mkApp (mkConst n) tag
  let i := ds.count
  let key := Name.num .anonymous i
  let mut phantom := ds.phantom.insert n (mkFVar ⟨.str key "datatype"⟩)
  let mut cases := #[]
  let mut base := false
  for k in d.ctors do
    let some (.ctorInfo c) := env.find? k | none
    let mut t := c.type.bindingBody!.instantiate1 tag
    let mut recursive := false
    let mut fields := ""
    for _ in [:c.numFields] do
      let .forallE _ a b _ := t | none
      guard (!b.hasLooseBVars)
      if a == self then
        recursive := true
        fields := fields ++ s!" bridge_data{i}"
      else
        guard (a.isConstOf ``Nat)
        fields := fields ++ " nat"
      t := b
    guard (t == self)
    base := base || !recursive
    cases := cases.push (s!"BridgeC{i}_{c.cidx}" ++ fields)
    phantom := phantom.insert k (mkFVar ⟨.str (.num key c.cidx) "ctor"⟩)
  guard base
  let line := s!"datatype bridge_data{i} = " ++ String.intercalate " | " cases.toList
  return {ds with phantom, count := i+1, declarations := ds.declarations ++ line ++ "\n"}

-- Require a full constructor partition and independently check each
-- defining equation by conversion, without adding any HOL axioms.
def DataEnv.addTreeOp (ds : DataEnv) (env : Environment) (n : Name) : Option DataEnv := do
  let some (.defnInfo d) := env.constants.map₂.find? n | none
  guard (d.levelParams.isEmpty && d.safety == .safe && d.type.isForall &&
    d.type.bindingDomain! == mkSort (.succ .zero) && (ds.phantom.find? n).isNone)
  let tag := mkFVar ⟨`treeParameter⟩
  let mut t := d.type.bindingBody!.instantiate1 tag
  let mut kinds := #[]
  let mut owner := Name.anonymous
  while t.isForall do
    let a := t.bindingDomain!
    if !a.isConstOf ``Nat then
      let elem := if a.isAppOfArity ``List 1 then a.appArg! else a
      let k ← elem.getAppFn.constName?
      guard (elem == mkApp (mkConst k) tag && (ds.phantom.find? k).isSome &&
        (owner == .anonymous || owner == k))
      owner := k
    kinds := kinds.push (← (ty (ds.lower a)).toOption)
    t := t.bindingBody!
    guard (!t.hasLooseBVars)
  let some (.inductInfo ind) := env.find? owner | none
  guard (t.isConstOf ``Nat || t == mkApp (mkConst owner) tag)
  kinds := kinds.push (← (ty (ds.lower t)).toOption)
  let i := ds.functions
  let mark := mkFVar ⟨.str (.num .anonymous i) "treeOp"⟩
  let next := {ds with phantom := ds.phantom.insert n mark, functions := i+1}
  let mut lines := #[]
  let mut position := none
  for k in ind.ctors do
    let some (.ctorInfo c) := env.find? k | none
    let some (.thmInfo eq) := env.find? (.str n s!"eq_{c.cidx+1}") | none
    guard (eq.levelParams.isEmpty && eq.type.isForall &&
      eq.type.bindingDomain! == mkSort (.succ .zero))
    let mut goal := eq.type
    let mut ctx := []
    let mut args := #[]
    while goal.isForall do
      let dom := goal.bindingDomain!
      args := args.push dom
      ctx := some s!"v{ctx.length}" :: ctx
      goal := goal.bindingBody!
    guard (goal.isAppOfArity ``Eq 3)
    let lhs := goal.appFn!.appArg!
    let rhs := goal.appArg!
    let close := fun x => args.foldr (fun a b => mkLambda .anonymous .default a b) x
    guard (lhs.isAppOfArity n kinds.size && lhs.getAppArgs[0]! == mkBVar (args.size-1) &&
      (Kernel.isDefEq env {} (close lhs) (close rhs)).toOption == some true)
    let mut seen := #[]
    let mut found := false
    for (x,j) in (lhs.getAppArgs.toList.drop 1).zipIdx do
      if x.isAppOfArity k (c.numFields+1) then
        guard (!found && position.getD j == j && x.getAppArgs[0]! == lhs.getAppArgs[0]!)
        position := some j
        found := true
        seen := seen ++ (x.getAppArgs.extract 1 x.getAppNumArgs)
      else seen := seen.push x
    guard (found && seen.size + 1 == args.size &&
      (List.range seen.size).all (fun j => seen.contains (mkBVar j)))
    let l ← (emit (next.lower lhs) ctx).toOption
    -- Expand local wrappers around List.map before erasing tree parameters.
    let expanded := rhs.replace fun app => do
      let some name := app.getAppFn.constName? | none
      let some (.defnInfo wrapper) := env.constants.map₂.find? name | none
      guard (wrapper.safety == .safe && wrapper.levelParams.isEmpty && name != n)
      let body := (mkAppN wrapper.value app.getAppArgs).headBeta
      guard (body.isAppOfArity ``List.map 4)
      return body
    let r ← (emit (next.lower expanded) ctx).toOption
    lines := lines.push ("\"" ++ l ++ " = " ++ r ++ "\"")
  let decl := s!"fun bridge_tree_op{i} :: \"" ++ String.intercalate " \\<Rightarrow> " kinds.toList ++
    "\" where\n  " ++ String.intercalate "\n| " lines.toList ++ "\n"
  return {next with declarations := ds.declarations ++ decl}

-- Only unfold definitions in this input. Never delta-reduce library primitives
-- or interpret an opaque declaration by consulting executable code.
-- Quantify over every natural input, even when the source statement uses
-- only a single numeral. Each dependent recursor must prove its own range.
structure BoundCollection where
  seen : Std.HashSet (Expr × List Expr) := {}
  calls : Array (Expr × List (Option Expr)) := #[]

-- A shared expression may occur under distinct binder types. Memoize the
-- scope as well as the term, and reject any unverified capture.
partial def collectBounds (e : Expr) (scope : List Expr) :
    StateT BoundCollection (Except String) Unit := do
  if (← get).seen.contains (e,scope) then return
  modify fun st => { st with seen := st.seen.insert (e,scope) }
  if e.isAppOfArity ``Nat.brecOn 3 then
    let motive := e.appFn!.appFn!.appArg!
    if let .lam _ _ result _ := motive then
      if result.hasLooseBVar 0 && result.isAppOfArity ``Fin 1 then
        -- Introduce the universally quantified index without capturing any
        -- free parameter in the return family or the recursive step.
        let call := mkApp2 (e.appFn!.appFn!.liftLooseBVars 0 1) (mkBVar 0)
          (e.appArg!.liftLooseBVars 0 1)
        -- A captured parameter may itself depend on older binders. Walk
        -- outward, retaining holes so de Bruijn indices stay aligned.
        let mut needed : Std.HashSet Nat := {}
        for i in [1:call.looseBVarRange] do
          if call.hasLooseBVar i then needed := needed.insert i
        let mut types := []
        let mut last := 0
        for i in [1:scope.length+1] do
          if needed.contains i then
            let some t := scope[i-1]? | throw "missing recursive parameter"
            for j in [:t.looseBVarRange] do
              if t.hasLooseBVar j then needed := needed.insert (i+j+1)
            types := some t :: types
            last := i
          else types := none :: types
        if needed.toList.any (· > scope.length) then throw "unbound recursive parameter"
        let entry := (call,types.reverse.take last)
        modify fun st => if st.calls.contains entry then st else { st with calls := st.calls.push entry }
  match e with
  | .app f x => collectBounds f scope; collectBounds x scope
  | .forallE _ t b _ | .lam _ t b _ =>
    collectBounds t scope
    collectBounds b (t :: scope)
  | .letE _ t v b _ =>
    collectBounds t scope
    collectBounds v scope
    collectBounds b (t :: scope)
  | .mdata _ x | .proj _ _ x => collectBounds x scope
  | _ => pure ()

def renderTerm (term : Expr) : Except String (String × Array (List String × String)) := do
  let prop ← emit term
  if (term.find? (·.isAppOfArity ``Nat.brecOn 3)).isNone then return (prop,#[])
  let (_,st) ← (collectBounds term []).run {}
  let mut bounds := #[]
  for (call,types) in st.calls do
    let .lam _ _ result _ := call.appFn!.appFn!.appArg! | throw "missing index"
    let mut ctx := []
    let mut params := []
    let mut guards := []
    for t in types.reverse do
      if let some a := t then
        let name := s!"param{types.length - ctx.length}"
        let (kind,g) ← domainGuard (fun v c => emit v c) a name ctx
        if let some p := g then guards := p :: guards
        ctx := some name :: ctx
        params := (name ++ " :: " ++ kind) :: params
      else ctx := none :: ctx
    ctx := some "idx" :: ctx
    params := params.reverse ++ ["idx :: nat"]
    let value ← emit call ctx
    -- Instantiate the motive at the same index as the generalized call.
    let limit ← emit (result.appArg!.instantiate1 (mkBVar 0)) ctx
    let bound := guards.foldl (fun b g => s!"({g} \\<longrightarrow> {b})") s!"({value} < {limit})"
    -- Specialize the complete guarded proposition, including restrictions
    -- inherited through the types of captured parameters.
    if bound.contains platformWidth then
      for w in ["32","64"] do
        bounds := bounds.push (params,bound.replace platformWidth w)
    else
      bounds := bounds.push (params,bound)
  return (prop,bounds)

-- Collect dependencies before their users, including an opaque type
-- mentioned only by the type of a predicate. Lean declarations are acyclic.
private partial def opaqueOrder (env : Environment) (seen : Array Name) (n : Name) : Array Name := Id.run do
  if seen.contains n then return seen
  let some (.opaqueInfo decl) := env.constants.map₂.find? n | return seen
  unless decl.levelParams.isEmpty do return seen
  let deps := decl.type.getUsedConstants.foldl (opaqueOrder env) seen
  return deps.push n

-- Interpret each local opaque value or function universally at
-- the translated type. Quantify it once across the entire statement.
def abstractOpaqueValues (env : Environment) (input : Expr) : Expr := Id.run do
  let mut term := input
  let ordered := input.getUsedConstants.reverse.foldl (opaqueOrder env) #[]
  for n in ordered.reverse do
    let some (.opaqueInfo decl) := env.constants.map₂.find? n | continue
    let x := mkFVar ⟨n⟩
    let body := term.replace fun e => if e.isConstOf n then some x else none
    term := mkForall n .default decl.type (body.abstract #[x])
  return term

-- Project only emptiness observations onto sets of key equivalence classes.
-- Universal HOL sets overapproximate the finite supports of Lean collections.
structure KeyModel where
  owner : Name
  carrier : Expr
  ext : Bool
  hash : Bool
  vars : List Nat
  rawHash : Option (Expr × Expr)

partial def KeyModel.keys (m : KeyModel) (e : Expr) : Option String := do
  if e.isBVar && m.vars.contains e.bvarIdx! then return s!"keys{e.bvarIdx!}"
  let union := e.isAppOfArity ``Union.union 4
  guard (union || e.isAppOfArity ``Inter.inter 4)
  let a := e.getAppArgs
  let op := if union then "instUnion" else "instInter"
  let suffix ← match m.rawHash with
    | some (eq,hash) => do
      guard (a[1]!.getAppNumArgs == m.carrier.getAppNumArgs + 2 &&
        a[1]!.appFn!.appArg! == eq && a[1]!.appArg! == hash)
      pure "OfBEqOfHashable"
    | none => pure (if !m.ext then "" else if m.hash then "OfEquivBEqOfLawfulHashable" else "OfTransCmp")
  guard (a[0]! == m.carrier && a[1]!.isAppOf (.str m.owner (op ++ suffix)))
  let symbol := if union then "\\<union>" else "\\<inter>"
  return s!"({← m.keys a[2]!} {symbol} {← m.keys a[3]!})"

partial def KeyModel.formula (m : KeyModel) (e : Expr) : Option String := do
  let a := e.getAppArgs
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Bool.and 2 then
    return s!"({← m.formula a[0]!} \\<and> {← m.formula a[1]!})"
  if e.isAppOfArity ``Iff 2 || (e.isAppOfArity ``Eq 3 && a[0]!.isConstOf ``Bool) then
    return s!"({← m.formula e.appFn!.appArg!} = {← m.formula e.appArg!})"
  if e.isAppOf (.str m.owner "isEmpty") && e.isApp then
    return s!"({← m.keys e.appArg!} = " ++ "{})"
  guard ((m.ext && e.isAppOfArity ``Eq 3 && a[0]! == m.carrier) ||
    (e.isAppOf (.str m.owner "Equiv") && a.size >= 2))
  let empty := e.appArg!
  guard (empty.isAppOfArity ``EmptyCollection.emptyCollection 2 &&
    empty.appFn!.appArg! == m.carrier && empty.appArg!.isAppOf (.str m.owner "instEmptyCollection"))
  return s!"({← m.keys e.appFn!.appArg!} = " ++ "{})"

def keyFormula? (input : Expr) : Option String := do
  let mut goal := input
  let mut domains := #[]
  while goal.isForall do
    domains := domains.push goal.bindingDomain!
    goal := goal.bindingBody!
  let types := domains.reverse.toList.zipIdx |>.map fun (t,i) => t.liftLooseBVars 0 (i+1)
  let names := [`Std.HashSet,`Std.HashMap,`Std.DHashMap,`Std.TreeSet,`Std.TreeMap,`Std.DTreeMap]
  let exts := [`Std.ExtHashSet,`Std.ExtHashMap,`Std.ExtDHashMap,`Std.ExtTreeSet,`Std.ExtTreeMap,`Std.ExtDTreeMap]
  let owners := names ++ exts ++ names.map (fun n => .str n "Raw")
  let t ← types.find? fun t => t.isApp && owners.contains (t.getAppFn.constName?.getD .anonymous)
  let owner ← t.getAppFn.constName?
  let vars := (List.range types.length).filter fun i => types[i]! == t
  let hash := owner.toString.contains "Hash"
  let a := t.getAppArgs
  let mut rawHash := none
  if hash then
    let raw := owner.getString! == "Raw"
    let dicts ← if raw then do
        let wf ← types.find? fun d => d.isAppOfArity (.str owner "WF") (a.size+3)
        pure wf.appFn!
      else pure t
    guard (dicts.getAppNumArgs >= 3)
    let beq := dicts.appFn!.appArg!
    if raw then rawHash := some (beq,dicts.appArg!)
    guard (types.any fun d => d.isAppOfArity ``EquivBEq 2 && d.appArg! == beq && d.appFn!.appArg! == a[0]!)
    guard (types.any fun d => d.isAppOfArity ``LawfulHashable 3 &&
      d.appArg! == dicts.appArg! && d.appFn!.appArg! == beq && d.getAppArgs[0]! == a[0]!)
  else
    guard (types.any fun d => d.isAppOfArity `Std.TransCmp 2 &&
      d.appArg! == t.appArg! && d.appFn!.appArg! == a[0]!)
  if owner.getString! == "Raw" then
    for i in vars do
      guard (types.any fun d => d.isAppOf (.str owner "WF") && d.isApp && d.appArg! == mkBVar i &&
        match rawHash with
        | none => true
        | some (eq,h) => d.getAppNumArgs == a.size+3 && d.appFn!.appArg! == h && d.appFn!.appFn!.appArg! == eq)
  let model : KeyModel := ⟨owner,t,exts.contains owner,hash,vars,rawHash⟩
  let mut prop ← model.formula goal
  for i in vars do
    prop := s!"(\\<forall>keys{i}::'key set. {prop})"
  return prop

-- A closed fragment of Type 0 with explicit HOL codes for primitive types.
-- Reduce the name constructors structurally, leaving the string decisions
-- and both branches for Isabelle. Never ask the Lean kernel for the answer.
partial def typeCode? (env : Environment) (e : Expr) (fuel : Nat) : Option String := do
  guard (fuel > 0)
  let go := fun x => typeCode? env x (fuel-1)
  if e.getAppFn.isLambda then return ← go e.headBeta
  if let .mdata _ x := e then return ← go x
  if let .letE _ _ v b _ := e then return ← go (b.instantiate1 v)
  let .const n levels := e.getAppFn | none
  if e.isConst && [``Nat,``Int,``Unit,``Bool,``Empty,``String,``Char].contains n then
    return "BridgeTy" ++ n.toString
  let a := e.getAppArgs
  if n == ``Lean.Name.rec && a.size >= 5 then
    let mut name := a[4]!.headBeta
    if name.isAppOfArity ``Lean.Name.mkStr1 1 then
      name := mkApp2 (mkConst ``Lean.Name.str) (mkConst ``Lean.Name.anonymous) name.appArg!
    let rest := a.extract 5 a.size
    if name.isConstOf ``Lean.Name.anonymous then return ← go (mkAppN a[1]! rest)
    let str := name.isAppOfArity ``Lean.Name.str 2
    guard (str || name.isAppOfArity ``Lean.Name.num 2)
    let parent := name.appFn!.appArg!
    let ih := mkApp (mkAppN e.getAppFn (a.extract 0 4)) parent
    let branch := mkApp3 a[if str then 2 else 3]! parent name.appArg! ih
    return ← go (mkAppN branch rest)
  if (n == ``Eq.ndrec_symm || n == ``Eq.ndrec) && a.size == 6 then
    let family := (mkApp (a[2]!.liftLooseBVars 0 1) (mkBVar 0)).headBeta.headBeta
    guard (!family.hasLooseBVar 0)
    return ← go a[3]!
  if (n == ``ite || n == ``dite) && a.size == 5 then
    let eq := a[1]!.headBeta
    guard (eq.isAppOfArity ``Eq 3 && eq.getAppArgs[0]!.isConstOf ``String)
    let x := eq.appFn!.appArg!.headBeta
    let y := eq.appArg!.headBeta
    guard (x.isLit && y.isLit)
    let branch := fun b => if n == ``ite then b else mkApp b (mkFVar ⟨`ignoredTypeProof⟩)
    return s!"(if {(← (emit x).toOption)} = {(← (emit y).toOption)} then {← go (branch a[3]!)} else {← go (branch a[4]!)})"
  let some (.defnInfo d) := env.constants.map₂.find? n | none
  guard (d.safety == .safe)
  return ← go (mkAppN (d.value.instantiateLevelParams d.levelParams levels) a)

def typeEquation? (env : Environment) (e : Expr) : Option String := do
  guard (e.isAppOfArity ``Eq 3 && e.getAppArgs[0]! == mkSort (.succ .zero))
  return s!"({← typeCode? env e.appFn!.appArg! 96} = {← typeCode? env e.appArg! 96})"

-- `autoParam` is reducible to its proposition argument. Its syntax payload
-- controls Lean's default-argument elaboration and has no logical content.
-- Erase only this wrapper before translating a declaration type, retaining
-- the proposition as an ordinary premise for the independent HOL proof.
partial def stripAutoParams (e : Expr) : Expr :=
  e.replace fun sub =>
    if sub.isAppOfArity ``autoParam 2 then some sub.getAppArgs[0]!
    else none

-- `emit` represents a top-level abstract Grind ring declaration in both its
-- ordinary ring model and the singleton model. Recognize that exact source
-- shape so a source proof can be replayed on the ordinary conjunct while the
-- generated singleton conjunct is discharged separately.
def singletonRingSplit (input : Expr) : Bool := Id.run do
  let input := stripAutoParams input
  let .forallE _ carrier body _ := input | return false
  return carrierBinder carrier && (ringBodies? body).isSome

-- The source theorem abstracts over the carrier and its Grind ring instance,
-- but the two-case HOL translation has already fixed both interpretations.
-- Drop exactly those two proof lambdas after checking them against the source
-- theorem's binder types.
def stripSingletonRingProofBinders (input proof : Expr) : Expr := Id.run do
  let input := stripAutoParams input
  let .forallE _ carrier rest _ := input | return proof
  let .forallE _ ringInstance _ _ := rest | return proof
  let .lam _ proofCarrier (.lam _ proofRingInstance body _) _ := proof | return proof
  if carrierBinder carrier && proofCarrier == carrier && proofRingInstance == ringInstance then
    return body
  return proof

def translateType (env : Environment) (ds : DataEnv) (input : Expr) (generalize := false) : Except String (String × Array (List String × String)) := do
  let input := stripAutoParams input
  if let some prop := typeEquation? env input then return (prop, #[])
  if let some prop := keyFormula? input then return (prop, #[])
  -- Abstract after each unfolding step. A local alias can hide a second
  -- occurrence of the same constant, so never unfold an abstracted term.
  let attempt := fun (e : Expr) => do
    let t := if generalize then abstractOpaqueValues env e else e
    let t := ds.lower (lowerEnums env t)
    let t ← if (collectStringPosGets t).isEmpty then pure t else lowerLiteralStringPosGets t
    renderTerm t
  let mut term := input
  for _ in [:12] do
    if let .ok result := attempt term then return result
    let next := term.replace fun e => do
      -- Kernel projection reduction. Constructor parameters precede the
      -- fields. Preserve applications when the field itself is a function.
      if let .proj owner i obj := e.getAppFn then
        let .const ctor _ := obj.getAppFn | none
        let some (.ctorInfo c) := env.find? ctor | none
        guard (!c.isUnsafe && c.induct == owner && i < c.numFields)
        let fields := obj.getAppArgs
        guard (fields.size == c.numParams + c.numFields)
        return (mkAppN fields[c.numParams + i]! e.getAppArgs).headBeta
      let .const n levels := e.getAppFn | none
      if (ds.phantom.find? n).isSome || ds.interp == some n then failure
      if pinnedCommMonFunction n then failure
      -- A proposition with precisely the constructor (p : Prop) → p → C p
      -- is logically equivalent to its parameter. Check the entire shape,
      -- including the result, before removing the wrapper.
      if let some (.inductInfo d) := env.constants.map₂.find? n then
        guard (!d.isUnsafe && !d.isRec && d.numParams == 1 && d.numIndices == 0 &&
          d.ctors.length == 1 && e.getAppNumArgs == 1 && levels.isEmpty &&
          d.type.isForall && d.type.bindingDomain! == mkSort .zero && d.type.bindingBody! == mkSort .zero)
        let some (.ctorInfo c) := env.find? d.ctors.head! | none
        guard (!c.isUnsafe && c.numFields == 1 && c.numParams == 1 && c.type.isForall)
        let field := c.type.bindingBody!
        guard (field.isForall && field.bindingDomain! == mkBVar 0 &&
          field.bindingBody! == mkApp (mkConst n) (mkBVar 1))
        return e.appArg!
      -- Instantiate the kernel computation rule only on a visible constructor.
      -- Indices and the major premise are consumed, not passed to the minor.
      if let some (.recInfo r) := env.constants.map₂.find? n then
        guard (!r.isUnsafe)
        let args := e.getAppArgs
        let major := r.getMajorIdx
        let some obj := args[major]? | none
        let .const ctor _ := obj.getAppFn | none
        let some rule := r.rules.find? (·.ctor == ctor) | none
        let fields := obj.getAppArgs
        guard (fields.size == r.numParams + rule.nfields)
        let rhs := rule.rhs.instantiateLevelParams r.levelParams levels
        let inputs := args.extract 0 (r.numParams + r.numMotives + r.numMinors)
        return (mkAppN rhs (inputs ++ fields.extract r.numParams fields.size ++
          args.extract (major+1) args.size)).headBeta.headBeta
      let some (.defnInfo d) := env.constants.map₂.find? n | none
      guard (d.safety == .safe)
      let value := d.value.instantiateLevelParams d.levelParams levels
      return (mkAppN value e.getAppArgs).headBeta
    if next == term then break
    if next.approxDepth > 512 then throw "local definition expansion too deep"
    term := next
  -- The ordinary expansion loop handles aliases as they become visible. Keep
  -- one bounded final alias pass for chains longer than the loop budget.
  let aliasesExpanded := unfoldAbbrevTypes env term
  if aliasesExpanded != term then
    if let .ok result := attempt aliasesExpanded then return result
  attempt term

-- Expand local aliases and predicate combinators but keep previously
-- translated constants intact. Each recursion equation is checked before
-- lowering; no equation theorem is imported into HOL as an assumption.
private def DataEnv.expandLocal (ds : DataEnv) (env : Environment) (e : Expr) : Expr := Id.run do
  let mut t := ds.lower e
  for _ in [:12] do
    let u := t.replace fun x => do
      if x.isApp && x.getAppFn.isLambda then return x.headBeta
      let .const k levels := x.getAppFn | none
      if pinnedCommMonFunction k then failure
      let some (.defnInfo d) := env.constants.map₂.find? k | none
      guard (d.safety == .safe && d.levelParams.length == levels.length)
      return (mkAppN (d.value.instantiateLevelParams d.levelParams levels) x.getAppArgs).headBeta
    if u == t || u.approxDepth > 256 then break
    t := ds.lower u
  return t

private def DataEnv.addInterp (ds : DataEnv) (env : Environment) (n : Name) : Option DataEnv := do
  guard (ds.interp.isNone && (env.find? (.str n "eq_1")).isSome)
  let some (.defnInfo d) := env.constants.map₂.find? n | none
  guard (d.levelParams.isEmpty && d.safety == .safe && d.type.isForall && d.type.bindingDomain!.isForall)
  let t := ds.expandLocal env d.type
  guard (t.isForall && t.bindingBody!.isForall)
  let tree ← (ty t.bindingBody!.bindingDomain!).toOption
  guard (tree.startsWith "bridge_data")
  let pred := s!"({tree} \\<Rightarrow> bool)"
  let context := s!"(nat \\<Rightarrow> {pred})"
  guard ((ty t.bindingDomain!).toOption == some context && (ty t.bindingBody!.bindingBody!).toOption == some pred)
  let next := {ds with interp := some n, symbols := ds.symbols.insert n (mkFVar ⟨.str .anonymous "interp"⟩)}
  let mut lines := #[]
  let mut owner := Name.anonymous
  for i in [:3] do
    let some (.thmInfo eq) := env.find? (.str n s!"eq_{i+1}") | none
    let mut goal := eq.type
    let mut args := #[]
    let mut ctx := []
    while goal.isForall do
      args := args.push goal.bindingDomain!
      ctx := some s!"v{ctx.length}" :: ctx
      goal := goal.bindingBody!
    guard (goal.isAppOfArity ``Eq 3 && args.size >= 2)
    let lhs := goal.appFn!.appArg!
    let rhs := goal.appArg!
    guard (lhs.isAppOfArity n 2 && lhs.appFn!.appArg! == mkBVar (args.size-1))
    let pat := lhs.appArg!
    let some k := pat.getAppFn.constName? | none
    let some (.ctorInfo c) := env.find? k | none
    let some (.inductInfo ind) := env.find? c.induct | none
    guard (ind.ctors.length == 3 && c.cidx == i && c.numParams == 1 && c.numFields+1 == args.size &&
      pat.getAppNumArgs == args.size && (ds.phantom.find? c.induct).isSome &&
      (owner == .anonymous || owner == c.induct))
    owner := c.induct
    guard ((List.range c.numFields).all fun j => pat.getAppArgs[j+1]! == mkBVar (c.numFields-1-j))
    let close := fun x => args.foldr (fun a b => mkLambda .anonymous .default a b) x
    guard ((Kernel.isDefEq env {} (close lhs) (close rhs)).toOption == some true)
    let l ← (emit (next.lower lhs) ctx).toOption
    let r ← (emit (next.expandLocal env rhs) ctx).toOption
    lines := lines.push s!"\"{l} = {r}\""
  let decl := s!"fun bridge_interp :: \"{context} \\<Rightarrow> {tree} \\<Rightarrow> {pred}\" where\n  " ++
    String.intercalate "\n| " lines.toList ++ "\n"
  return {next with declarations := ds.declarations ++ decl}

-- Translate parameter-free indexed propositions and derivation families over concrete trees.
-- Free variables of each introduction rule are implicitly universal in HOL.
private def DataEnv.addRelation (ds : DataEnv) (env : Environment) (n : Name) : Option DataEnv := do
  let some (.inductInfo ind) := env.constants.map₂.find? n | none
  guard (!ind.isUnsafe && ind.all == [n] && (ind.numParams == 0 || (ds.interp.isSome && ind.numParams == 1)) && ind.numIndices > 0 &&
    ind.levelParams.isEmpty && !ind.ctors.isEmpty && (ds.symbols.find? n).isNone && (ds.derivations.find? n).isNone)
  let i := ds.relations
  let sym := mkFVar ⟨.str (.num .anonymous i) "treeRel"⟩
  let next := {ds with symbols := ds.symbols.insert n sym, relations := i+1}
  let lower := fun (e : Expr) => Id.run do
    let mut t := next.lower e
    for _ in [:8] do
      let u := t.replace fun x => do
        let .const k [] := x.getAppFn | none
        let some (.defnInfo d) := env.constants.map₂.find? k | none
        guard (d.safety == .safe && d.levelParams.isEmpty && d.hints == .abbrev)
        return (mkAppN d.value x.getAppArgs).headBeta
      if u == t then break
      t := next.lower u
    return t
  let concrete := fun (k : String) => k.startsWith "bridge_data" ||
    (k.startsWith "(bridge_data" && k.endsWith " list)")
  let mut t := lower ind.type
  let mut kinds := #[]
  while t.isForall do
    let kind ← (ty t.bindingDomain!).toOption
    guard (concrete kind || (ind.numParams == 1 && kinds.isEmpty &&
      kind.startsWith "(nat \\<Rightarrow> (bridge_data" && kind.endsWith " \\<Rightarrow> bool))"))
    kinds := kinds.push kind
    t := t.bindingBody!
  let derivation := t == mkSort (.succ .zero)
  guard ((t == mkSort .zero || (derivation && kinds.size == 3 && kinds[0]!.endsWith " list)")) &&
    kinds.size == ind.numIndices + ind.numParams)
  let mut rules := #[]
  for k in ind.ctors do
    let some (.ctorInfo c) := env.find? k | none
    let mut goal := lower c.type
    let mut ctx := []
    let mut premises := ""
    let mut vars := #[]
    while goal.isForall do
      let dom := goal.bindingDomain!
      if let some kind := (ty dom).toOption then
        guard (concrete kind || kind == "nat" || (ind.numParams == 1 && ctx.isEmpty && kind == kinds[0]!))
        -- Isabelle parses a trailing digit as a schematic index in [where].
        let v := if derivation then s!"v{ctx.length}x" else s!"v{ctx.length}"
        vars := vars.push v
        ctx := some v :: ctx
      else
        guard (!goal.bindingBody!.hasLooseBVar 0)
        if derivation then guard (dom.getAppFn == sym && dom.getAppNumArgs == kinds.size)
        let p ← (emit dom ctx).toOption
        guard (p.contains "bridge_rel" || p.contains "bridge_interp")
        premises := premises ++ p ++ " \\<Longrightarrow> "
        ctx := none :: ctx
      goal := goal.bindingBody!
    guard (goal.getAppFn == sym && goal.getAppNumArgs == kinds.size)
    let rule := premises ++ (← (emit goal ctx).toOption)
    guard (vars.all fun v => rule.contains v)
    rules := rules.push s!"intro{c.cidx}: \"{rule}\""
  let typ := String.intercalate " \\<Rightarrow> " (kinds.toList ++ ["bool"])
  let decl := s!"inductive bridge_rel{i} :: \"{typ}\" where\n  " ++ String.intercalate "\n| " rules.toList ++ "\n"
  let next := if derivation then {next with symbols := ds.symbols, derivations := ds.derivations.insert n sym} else next
  return {next with declarations := ds.declarations ++ decl, relInfo := ds.relInfo.push (kinds[0]!, kinds.size, decl)}

def filterLemmas : String :=
  r#"lemma bridge_filter_le:
  "(\<And>x. x \<in> set xs \<Longrightarrow> P x \<Longrightarrow> Q x) \<Longrightarrow> length (filter P xs) \<le> length (filter Q xs)"
  by (induction xs) (auto split: if_splits)
lemma bridge_filter_lt:
  assumes mono: "\<And>x. x \<in> set xs \<Longrightarrow> P x \<Longrightarrow> Q x"
      and witness: "y \<in> set xs" "\<not> P y" "Q y"
  shows "length (filter P xs) < length (filter Q xs)"
proof -
  have "filter P (filter Q xs) = filter P xs"
    by (simp only: filter_filter; rule filter_cong; auto intro: mono)
  moreover have "length (filter P (filter Q xs)) < length (filter Q xs)"
    by (rule length_filter_less[of y]) (use witness in auto)
  ultimately show ?thesis by simp
qed
"#

def zeroCountLemmas : String :=
  r#"definition bridge_log :: "nat \<Rightarrow> nat" where
  "bridge_log n = (LEAST k. n < 2 ^ Suc k)"
definition bridge_tz :: "nat \<Rightarrow> nat" where
  "bridge_tz n = (if n = 0 then 0 else (LEAST k. \<not> (2 ^ Suc k) dvd n))"
lemma bridge_log_pow [simp]: "bridge_log (2 ^ k) = k"
  unfolding bridge_log_def by (rule Least_equality) (simp_all del: power_Suc)
lemma bridge_tz_pow [simp]: "bridge_tz (2 ^ k) = k"
  unfolding bridge_tz_def by (simp del: power_Suc; rule Least_equality; simp add: dvd_power_iff_le del: power_Suc)
lemma bridge_tz_odd [simp]: "odd n \<Longrightarrow> bridge_tz n = 0"
  unfolding bridge_tz_def by (auto intro: Least_equality)
lemma bridge_log_one [simp]: "bridge_log (Suc 0) = 0"
  using bridge_log_pow[of 0] by simp
lemma bridge_small: "n \<le> w \<Longrightarrow> n mod 2 ^ w = (n::nat)"
  by (rule mod_less) (meson le_less_trans less_exp)
lemma bridge_pow_mod: "k < w \<Longrightarrow> 2 ^ k mod 2 ^ w = (2::nat) ^ k"
  by (rule mod_less) simp
lemma bridge_tz_zero [simp]: "bridge_tz 0 = 0"
  by (simp add: bridge_tz_def)
lemma bridge_tz_cert:
  assumes d: "2 ^ k dvd n" and nd: "\<not> 2 ^ Suc k dvd n"
  shows "bridge_tz n = k"
proof -
  have nz: "n \<noteq> 0" using nd by (metis dvd_0_right)
  have "(LEAST i. \<not> 2 ^ Suc i dvd n) = k"
  proof (rule Least_equality)
    show "\<not> 2 ^ Suc k dvd n" by (rule nd)
  next
    fix i assume a: "\<not> 2 ^ Suc i dvd n"
    show "k \<le> i" by (metis a d dvd_trans le_imp_power_dvd not_less_eq_eq)
  qed
  then show ?thesis by (simp add: bridge_tz_def nz)
qed
lemma bridge_tz_shift [simp]: "odd n \<Longrightarrow> bridge_tz (n * 2 ^ k) = k"
  by (rule bridge_tz_cert) (simp_all add: power_Suc2 mult.commute)
lemma bridge_tz_mod: "n < 2 ^ w \<Longrightarrow> bridge_tz n mod 2 ^ w = bridge_tz n"
proof (cases "n = 0")
  case False
  assume lt: "n < 2 ^ w"
  have nd: "\<not> 2 ^ Suc w dvd n"
    using dvd_imp_le[of "2 ^ Suc w" n] lt False by (auto; linarith)
  have "bridge_tz n \<le> w" unfolding bridge_tz_def by (simp only: False if_False; rule Least_le; rule nd)
  then show ?thesis by (rule bridge_small)
qed simp
lemma bridge_tz_pair [simp]: "i < j \<Longrightarrow> bridge_tz (2^i + 2^j) = i"
proof (rule bridge_tz_cert)
  assume a: "i < j"
  show "2^i dvd (2::nat)^i + 2^j" using a by (simp add: dvd_power_iff_le)
  have "2 ^ Suc i dvd (2::nat)^j" using a by (simp add: dvd_power_iff_le del: power_Suc)
  then show "\<not> 2 ^ Suc i dvd (2::nat)^i + 2^j"
    by (simp add: dvd_add_left_iff dvd_power_iff_le del: power_Suc)
qed
lemma bridge_mod_shift: "n + k \<le> w \<Longrightarrow> n * 2^k mod 2^w = (n::nat) * 2^k"
proof -
  assume h: "n + k \<le> w"
  have "n * 2^k < (2::nat)^(n+k)" by (simp add: power_add)
  also have "... \<le> 2^w" using h by simp
  finally show ?thesis by (rule mod_less)
qed
lemma bridge_tz_double: "n > 0 \<Longrightarrow> bridge_tz (2 * n) = Suc (bridge_tz n)"
proof -
  assume pos: "n > 0"
  let ?P = "\<lambda>i. \<not> 2 ^ Suc i dvd n"
  have eq: "bridge_tz n = (LEAST i. ?P i)" using pos by (simp add: bridge_tz_def)
  have aux: "?P n" using pos less_exp[of n] dvd_imp_le[of "2^Suc n" n] by (auto; linarith)
  have nd: "?P (bridge_tz n)" unfolding eq by (rule LeastI[where k=n]) (rule aux)
  have d: "2 ^ bridge_tz n dvd n"
  proof (cases "bridge_tz n")
    case (Suc i)
    have "\<not> ?P i" using Suc eq Least_le[of ?P i] by auto
    then show ?thesis using Suc by simp
  qed simp
  show ?thesis using d nd by (intro bridge_tz_cert) (simp_all add: power_Suc)
qed
lemma bridge_tz_even [simp]: "bridge_tz (numeral (Num.Bit0 m)) = Suc (bridge_tz (numeral m))"
  using bridge_tz_double[of "numeral m"] by simp
"#

def lowDigits : String :=
  "lemma low_digits:\n" ++
  "  fixes a b c d r :: int and m n k :: nat\n" ++
  "  assumes eq: \"a * 2^m + b * 2^n + c * 2^k + d = r * 2^n\"\n" ++
  "    and hc: \"0 <= c & c < 2^k\" and hd: \"0 <= d & d < 2^k\"\n" ++
  "    and m: \"m = k+k+k\" and n: \"n = k+k\"\n" ++
  "  shows \"c = 0 & d = 0\"\n" ++
  "proof -\n" ++
  "  let ?B = \"(2::int)^k\"\n" ++
  "  have zero: \"c * ?B + d = (r - b - a * ?B) * (?B * ?B)\"\n" ++
  "    using eq by (simp add: m n power_add algebra_simps; linarith)\n" ++
  "  have upper: \"(c+1) * ?B <= ?B * ?B\" using hc by (intro mult_right_mono; auto)\n" ++
  "  have small: \"c * ?B + d < ?B * ?B\" using upper hd by (simp add: algebra_simps; linarith)\n" ++
  "  have nn: \"0 <= c * ?B\" using hc by (intro mult_nonneg_nonneg; auto)\n" ++
  "  have rem: \"(c * ?B + d) mod (?B * ?B) = c * ?B + d\"\n" ++
  "    by (rule mod_pos_pos_trivial; use nn hd small in auto)\n" ++
  "  have z: \"c * ?B + d = 0\" using rem by (simp only: zero mod_mult_self2_is_0)\n" ++
  "  have \"c * ?B = 0 & d = 0\" using z nn hd by linarith\n" ++
  "  then show ?thesis by simp\n" ++
  "qed\n"

-- A single interval or sign constraint can settle a goal even in a large
-- context. Use syntax only to choose a tactic. Isabelle still checks the
-- original quantified formula and every application of the selected premise.
-- Split integer quantifiers only when several Euclidean operations share
-- a small positive modulus. The bound limits the number of proof branches.
def commonModulus? (prop : String) : Option (Nat × Nat) := do
  let vars := (prop.splitOn "\\<forall>").length - 1
  guard (vars == 1 || vars == 2)
  guard (prop.startsWith "(\\<forall>x0::int. ")
  if vars == 2 then guard (prop.startsWith "(\\<forall>x0::int. (\\<forall>x1::int. ")
  let terms := ((prop.replace " div " " mod ").splitOn " mod ").drop 1
  guard (terms.length ≥ 3)
  for d in [2:9] do
    if terms.all (·.startsWith s!"({d}::int)") then return (d,vars)
  none

def residueCases (d : Nat) : String :=
  let rs := List.range d
  let cases := String.intercalate " " (rs.map fun r => s!"\"\\<And>k. P ({d}*k + {r})\"")
  let cover := String.intercalate " \\<or> " (rs.map fun r => s!"x mod {d} = {r}")
  s!"lemma bridge_cases_{d}:\n  fixes P :: \"int \\<Rightarrow> bool\"\n  assumes {cases}\n  shows \"\\<forall>x. P x\"\nproof\n  fix x :: int\n  have eq: \"x = {d} * (x div {d}) + x mod {d}\" by (simp add: mult.commute)\n  have bounds: \"0 \\<le> x mod {d}\" \"x mod {d} < {d}\" by simp_all\n  have \"{cover}\" using bounds by linarith\n  then show \"P x\" by (subst eq; elim disjE; simp only: assms)\nqed\n"

-- Abstract quotients and remainders after deriving their bounds in HOL.
-- Reconstruction proves a universally quantified linear implication. Matching
-- instantiates that theorem at the original terms before using its premises.
def mixedDivision : String :=
  r#"declare [[smt_oracle = false]]
lemma bridge_div:
  fixes a b :: int assumes "0 < b"
  shows "b * (a div b) \<le> a \<and> a < b * (a div b) + b"
proof -
  have "b * (a div b) + a mod b = a" by (simp add: mult.commute)
  with pos_mod_bound[OF assms, of a] pos_mod_sign[OF assms, of a] show ?thesis by linarith
qed
lemma bridge_mod:
  fixes a b :: int assumes "0 < b"
  shows "0 \<le> a mod b \<and> a mod b < b \<and> (0 \<le> a \<longrightarrow> a mod b \<le> a)"
  using assms by (auto intro: zmod_le_nonneg_dividend)
lemma bridge_rem:
  fixes a b :: int assumes "0 < b"
  shows "0 \<le> a mod b \<and> a mod b < b \<and> b * (a div b) + a mod b = a"
  using assms by (simp add: mult.commute)

method_setup bridge_bounds = \<open>
  Scan.succeed (fn ctxt => SIMPLE_METHOD' (Subgoal.FOCUS (fn {context, prems, concl, ...} =>
    let
      fun fact (f $ a $ b) fs =
            let
              val th = if f aconv @{term "(div) :: int \<Rightarrow> int \<Rightarrow> int"} then SOME @{thm bridge_div}
                else if f aconv @{term "(mod) :: int \<Rightarrow> int \<Rightarrow> int"} then SOME (if is_Free a then @{thm bridge_mod} else @{thm bridge_rem})
                else NONE
            in
              (case th of NONE => fs | SOME rule =>
                let
                  val inst = Drule.infer_instantiate context
                    [(("a",0),Thm.cterm_of context a),(("b",0),Thm.cterm_of context b)] rule
                  val pos = Goal.prove context [] [] (Thm.term_of (Thm.cprem_of inst 1))
                    (fn _ => simp_tac context 1)
                in Thm.add_thm (inst OF [pos]) fs end)
            end
        | fact _ fs = fs
      fun visit t fs = (case t of f $ x => visit x (visit f (fact t fs)) | _ => fs)
      val fs = fold visit (Thm.term_of concl :: map Thm.prop_of prems) []
      fun split th = if (case HOLogic.dest_Trueprop (Thm.prop_of th) of Const (@{const_name HOL.conj}, _) $ _ $ _ => true | _ => false)
        then split (th RS @{thm conjunct1}) @ split (th RS @{thm conjunct2}) else [th]
      fun gather (f $ a $ b) ts =
            if f aconv @{term "(div) :: int \<Rightarrow> int \<Rightarrow> int"} orelse
               f aconv @{term "(mod) :: int \<Rightarrow> int \<Rightarrow> int"}
            then insert (op aconv) (f $ a $ b) ts else gather (f $ a) (gather b ts)
        | gather (f $ x) ts = gather f (gather x ts)
        | gather _ ts = ts
      val facts = maps split fs @ prems
      val goal = Logic.list_implies (map Thm.prop_of facts, Thm.term_of concl)
      val orig = gather goal []
      val (names,_) = Variable.variant_fixes (map (K "qr") orig) context
      val vars = map (fn s => Free (s,@{typ int})) names
      val linear = fold_rev Logic.all vars (Term.subst_free (orig ~~ vars) goal)
      val result = Goal.prove context [] [] linear (fn {context,...} => SMT_Solver.smt_tac' context [] 1)
      val spec = Thm.instantiate (Thm.match (Thm.cprop_of result, Thm.cterm_of context goal)) result
    in resolve_tac context [spec OF facts] 1 end) ctxt))
\<close>
"#

def residueAlgebra : String :=
  r#"lemma bridge_div_add: "(n*k+r) div n = k + r div n" if "n \<noteq> 0" for n k r :: int
  using that by (simp add: add.commute mult.commute)
lemma bridge_mul: "a * (n*k + r) = n*(a*k) + a*r" for a n k r :: int
  by (simp add: algebra_simps)
lemma bridge_add: "(n*k + r) + (n*j + s) = n*(k+j) + (r+s)" for n k r j s :: int
  by (simp add: algebra_simps)
"#

def signedBitNormalizers : String :=
  r#"lemma bridge_signed_abs_nat:
  "nat (abs (if 2*u < m then int u else int u - int m)) =
    (if 2*u < m then u else m-u)" if "u < m" for u m :: nat
  using that by (cases "2*u < m"; auto simp: of_nat_diff)
lemma bridge_signed_abs_nat_mod:
  "nat (abs (if 2*u < m then int u else int u - int m)) mod m =
    (if 2*u < m then u else m-u)" if "u < m" for u m :: nat
proof (cases "2*u < m")
  case True
  then show ?thesis using that by (simp add: bridge_signed_abs_nat)
next
  case False
  have pos: "0 < u" using False that by arith
  have mpos: "0 < m" using pos that by arith
  have small: "m-u < m" using pos mpos by arith
  show ?thesis using False that small by (simp add: bridge_signed_abs_nat)
qed
definition bridge_signed_nat :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "bridge_signed_nat x m = (if 2*x < m then int x else int x - int m)"
lemma bridge_signed_nat_inline:
  "(if 2*x < m then int x else int x - int m) = bridge_signed_nat x m" for x m :: nat
  by (simp add: bridge_signed_nat_def)
lemma bridge_signed_nat_all_ones:
  "(if 2 * ((2::nat)^w - 1) < (2::nat)^w then int ((2::nat)^w - 1) else int ((2::nat)^w - 1) - int ((2::nat)^w)) = (if 0 < w then -1 else 0)"
proof (cases w)
  case 0 then show ?thesis by simp
next
  case (Suc k)
  have hp: "0 < (2::nat)^k" by simp
  have h: "2 * ((2::nat)^Suc k - 1) \<ge> (2::nat)^Suc k"
    using hp by (simp only: power_Suc; arith)
  then show ?thesis using Suc by simp
qed

lemma bridge_signed_abs_midpoint:
  assumes "m = 2*h" "0 < h" "x < m"
  shows "(if 2*(if 2*x < m then x else m-x) < m
      then int (if 2*x < m then x else m-x)
      else int (if 2*x < m then x else m-x) - int m) =
    (if x = h then (if 2*h < m then int h else int h - int m)
      else int (if 2*x < m then x else m-x))"
proof (cases "x < h")
  case True
  have low: "2*x < m" using assms(1) True by arith
  have neq: "x \<noteq> h" using True by arith
  show ?thesis using low neq by simp
next
  case False
  show ?thesis
  proof (cases "x = h")
    case True
    then show ?thesis using assms(1) by simp
  next
    case False
    have high: "m < 2*x" using assms(1) False \<open>\<not> x < h\<close> by arith
    have small: "2*(m-x) < m" using assms(1,3) False \<open>\<not> x < h\<close> by arith
    show ?thesis using high small False by simp
  qed
qed
lemma bridge_signed_abs_pow:
  "bridge_signed_nat (nat (abs (bridge_signed_nat x (2^w))) mod (2^w)) (2^w) =
    (if x = 2^(w - 1) mod (2^w)
      then bridge_signed_nat (2^(w - 1) mod (2^w)) (2^w)
      else int (nat (abs (bridge_signed_nat x (2^w)))))"
    if "x < 2^w" for x w :: nat
proof (cases w)
  case 0
  then show ?thesis using that by (simp add: bridge_signed_nat_def)
next
  case (Suc k)
  let ?m = "(2::nat)^(Suc k)"
  let ?h = "(2::nat)^k"
  have m_eq: "?m = 2*?h" by (simp add: power_Suc mult.commute)
  have hpos: "0 < ?h" by simp
  have hlt: "?h < ?m" using m_eq hpos by arith
  have bounded: "x < ?m" using that Suc by simp
  have abs_nat: "nat (abs (bridge_signed_nat x ?m)) = (if 2*x < ?m then x else ?m-x)"
    using bounded by (simp only: bridge_signed_nat_def; rule bridge_signed_abs_nat; fact)
  have abs_bound: "nat (abs (bridge_signed_nat x ?m)) < ?m"
  proof (cases "2*x < ?m")
    case True
    then show ?thesis using abs_nat bounded by simp
  next
    case False
    have xpos: "0 < x" using False m_eq hpos by arith
    have mpos: "0 < ?m" using bounded xpos by arith
    have eq: "nat (abs (bridge_signed_nat x ?m)) = ?m-x" using abs_nat False by simp
    show ?thesis using eq xpos mpos by arith
  qed
  have midpoint: "2^(Suc k - 1) mod ?m = ?h" using hlt by simp
  have abs_mod: "nat (abs (bridge_signed_nat x ?m)) mod ?m = (if 2*x < ?m then x else ?m-x)"
    using abs_bound abs_nat by (simp add: mod_less)
  have middle: "(if 2*(if 2*x < ?m then x else ?m-x) < ?m
      then int (if 2*x < ?m then x else ?m-x)
      else int (if 2*x < ?m then x else ?m-x) - int ?m) =
    (if x = ?h then (if 2*?h < ?m then int ?h else int ?h - int ?m)
      else int (if 2*x < ?m then x else ?m-x))"
    using bridge_signed_abs_midpoint[of ?m ?h x] m_eq hpos bounded by blast
  show ?thesis
  proof -
    show ?thesis using middle Suc midpoint abs_mod abs_nat
    apply (simp only: Suc midpoint abs_mod abs_nat)
    apply (simp only: bridge_signed_nat_def)
    done
  qed
qed
lemma bridge_bit_at:
  "((x div 2^i) mod 2 = 1) \<longleftrightarrow> bit x i" for x i :: nat
  by (simp add: bit_iff_odd odd_iff_mod_2_eq_one)
lemma bridge_bit_mod_pow:
  "bit (x mod (2::nat)^w) i = (i < w \<and> bit x i)" for x w i :: nat
  by (simp flip: take_bit_eq_mod add: bit_take_bit_iff)

lemma bridge_bit_and_at:
  "(((x AND y) div 2^i) mod 2 = 1) \<longleftrightarrow>
    (((x div 2^i) mod 2 = 1) \<and> ((y div 2^i) mod 2 = 1))" for x y i :: nat
  by (simp only: bridge_bit_at bit_and_iff)
lemma bridge_bit_or_at:
  "(((x OR y) div 2^i) mod 2 = 1) \<longleftrightarrow>
    (((x div 2^i) mod 2 = 1) \<or> ((y div 2^i) mod 2 = 1))" for x y i :: nat
  by (simp only: bridge_bit_at bit_or_iff)
lemma bridge_lt_two_mod:
  "(1 \<le> q) = (q mod 2 = 1)" if "q < 2" for q :: nat
proof -
  have q01: "q = 0 \<or> q = 1" using that by arith
  show ?thesis using q01 by auto
qed
lemma bridge_bit_top:
  "2^k \<le> x \<longleftrightarrow> bit x k" if "x < 2^(Suc k)" for x k :: nat
proof -
  have qpos: "0 < (2::nat)^k" by simp
  have qbound: "x div (2::nat)^k < (2::nat)" using that by (simp add: div_less_iff_less_mult)
  have threshold: "2^k \<le> x \<longleftrightarrow> 1 \<le> x div 2^k"
    using qpos by (simp add: less_eq_div_iff_mult_less_eq)
  have high: "1 \<le> x div 2^k \<longleftrightarrow> (x div 2^k) mod 2 = 1"
    using bridge_lt_two_mod[OF qbound] .
  have bit: "bit x k \<longleftrightarrow> (x div 2^k) mod 2 = 1"
    by (simp add: bit_iff_odd odd_iff_mod_2_eq_one)
  show ?thesis using threshold high bit by blast
qed
lemma bridge_pow_bit_top:
  "2^(w - 1) \<le> x \<longleftrightarrow> bit x (w - 1)" if "x < 2^w" for x w :: nat
proof (cases w)
  case 0
  then show ?thesis using that by simp
next
  case (Suc k)
  then show ?thesis using that by (simp add: bridge_bit_top)
qed
lemma bridge_bit_last_iff:
  "((x div 2^(w - 1)) mod 2 = 1) = (2^(w - 1) \<le> x)"
    if "x < 2^w" for x w :: nat
  using that by (simp only: bridge_bit_at bridge_pow_bit_top)
lemma bridge_msb_bit:
  "2*x \<ge> 2^w \<longleftrightarrow> bit x (w - 1)" if "x < 2^w" for x w :: nat
proof (cases w)
  case 0
  then show ?thesis using that by simp
next
  case (Suc k)
  then show ?thesis using that
    by (simp add: bridge_bit_top power_Suc mult.commute; arith)
qed
lemma bridge_bit_reverse_index:
  "((x div 2^i) mod 2 = 1) \<longleftrightarrow>
    (i < w \<and> (w - 1 - i < w \<and>
      ((x div 2^(w - 1 - (w - 1 - i))) mod 2 = 1)))"
    if "x < 2^w" for x i w :: nat
proof (cases "i < w")
  case True
  have inner: "w - 1 - (w - 1 - i) = i" using True by arith
  have bound: "w - 1 - i < w" using True by arith
  show ?thesis using True inner bound by simp
next
  case False
  have wi: "w \<le> i" using False by arith
  have pow: "(2::nat)^w \<le> (2::nat)^i" using wi by (rule power_increasing; simp)
  have xi: "x < 2^i" using that pow by arith
  have qlt: "x div 2^i < 1" using xi by (simp add: div_less_iff_less_mult)
  have zero: "x div 2^i = 0" using qlt by simp
  show ?thesis using False zero by simp
qed
"#

private def natModAddLaws : String := r#"lemma bridge_nat_mod_add_cancel:
  "((c+a) mod m = (c+b) mod m) = (a=b)"
  if "a < m" "b < m" for a b c m :: nat
proof -
  have mpos: "0 < int m" using that(1) by linarith
  have forward: "(c+a) mod m = (c+b) mod m \<Longrightarrow> a=b"
  proof -
    assume eq: "(c+a) mod m = (c+b) mod m"
    have eqi: "int (c+a) mod int m = int (c+b) mod int m"
      using eq by (simp only: of_nat_mod[symmetric] eq)
    have dvd: "int m dvd int a - int b"
      using eqi by (simp add: mod_eq_dvd_iff algebra_simps)
    have lower: "- int m < int a - int b" using that(2) by linarith
    have upper: "int a - int b < int m" using that(1) by linarith
    have small: "abs (int a - int b) < int m"
      using lower upper by (simp add: abs_less_iff)
    have zero: "int a - int b = 0"
    proof (rule ccontr)
      assume nz: "int a - int b \<noteq> 0"
      have dvd_abs: "int m dvd abs (int a - int b)" using dvd by simp
      have nz_abs: "abs (int a - int b) \<noteq> 0" using nz by simp
      have le': "abs (int m) \<le> abs (abs (int a - int b))"
        using dvd_imp_le_int[OF nz_abs dvd_abs] .
      have le: "int m \<le> abs (int a - int b)" using le' mpos by simp
      with small show False by linarith
    qed
    then show "a=b" by simp
  qed
  show ?thesis using forward by auto
qed
lemma bridge_nat_mod_add_zero:
  "((a+b) mod m = a) = (b=0)"
  if "a < m" "b < m" for a b m :: nat
proof -
  have mpos: "0 < m" using that(1) by arith
  have eq: "((a+b) mod m = (a+0) mod m) = (b=0)"
    using that(2) mpos by (rule bridge_nat_mod_add_cancel)
  show ?thesis using eq that by (simp add: mod_less)
qed
lemma bridge_nat_mod_add_cancel_right:
  "((a+c) mod m = (b+c) mod m) = (a=b)"
  if "a < m" "b < m" for a b c m :: nat
proof -
  have h: "((c+a) mod m = (c+b) mod m) = (a=b)"
    using that by (rule bridge_nat_mod_add_cancel)
  show ?thesis using h
    by (simp only: add.commute[of a c] add.commute[of b c] h)
qed
lemma bridge_nat_mod_add_cancel_mixed:
  "((c+a) mod m = (b+c) mod m) = (a=b)"
  if "a < m" "b < m" for a b c m :: nat
proof -
  have h: "((c+a) mod m = (c+b) mod m) = (a=b)"
    using that by (rule bridge_nat_mod_add_cancel)
  show ?thesis using h by (simp only: add.commute[of b c] h)
qed
"#

def focusedArith? (prop : String) : Option String := do
  let parts := prop.splitOn "\\<longrightarrow>"
  let goal := parts.getLast!
  let enumeration := (goal.splitOn "\\<or>").length > 5
  let cast := goal.contains "(int (nat "
  let bounds := goal.contains "\\<and>" && goal.contains "\\<le>"
  guard (enumeration || cast || bounds)
  let subject := if cast then (goal.splitOn "(int (nat ").getLast! else goal
  let some suffix := (subject.splitOn "x")[1]? | none
  let digits := String.ofList (suffix.toList.takeWhile Char.isDigit)
  guard (!digits.isEmpty)
  let x := "x" ++ digits
  let mut i := 0
  for h in parts.dropLast do
    i := i + 1
    let interval := enumeration && h.contains ("\\<le> " ++ x ++ ")") && h.contains (x ++ " < ")
    let sign := cast && (h.contains ("(0::int) \\<le> " ++ x ++ ")") ||
      h.contains ("(0::int) \\<le> (" ++ x ++ " div "))
    let cases := bounds && h.contains ("(" ++ x ++ " = ") && h.contains "\\<or>"
    if interval || sign || cases then
      let tac := if sign then "(simp add: ac_simps; linarith)" else "presburger"
      return s!"  apply (rule allI | rule impI)+\n  subgoal premises p using p({i}) by {tac}\n  done"
  none

def natGcdRedProof? (prop oldBody : String) : Option String := do
  guard (prop.contains "::nat" && prop.contains "(gcd " && prop.contains " mod ")
  pure <| "  by ((intro allI impI; rule gcd_red_nat[symmetric]) | (" ++ oldBody ++ "))"

partial def containsDvd (e : Expr) : Bool := Id.run do
  if e.isAppOfArity ``Dvd.dvd 4 then return true
  match e with
  | .app f a => return containsDvd f || containsDvd a
  | .forallE _ t b _ | .lam _ t b _ => return containsDvd t || containsDvd b
  | .letE _ t v b _ => return containsDvd t || containsDvd v || containsDvd b
  | .mdata _ b | .proj _ _ b => return containsDvd b
  | _ => return false

partial def hasOnlyNumeralDivisors (e : Expr) : Bool := Id.run do
  if e.isAppOfArity ``Dvd.dvd 4 then
    let divisor := e.getAppArgs[2]!
    unless divisor.isAppOfArity ``OfNat.ofNat 3 && (divisor.appFn!.appArg!.rawNatLit?.getD 0) > 0 do
      return false
  match e with
  | .app f a => return hasOnlyNumeralDivisors f && hasOnlyNumeralDivisors a
  | .forallE _ t b _ | .lam _ t b _ => return hasOnlyNumeralDivisors t && hasOnlyNumeralDivisors b
  | .letE _ t v b _ => return hasOnlyNumeralDivisors t && hasOnlyNumeralDivisors v && hasOnlyNumeralDivisors b
  | .mdata _ b | .proj _ _ b => return hasOnlyNumeralDivisors b
  | _ => return true

partial def hasOnlyPositiveRatDivisors (e : Expr) : Bool := Id.run do
  if e.isAppOfArity ``HDiv.hDiv 6 then
    let args := e.getAppArgs
    let divisor := args[5]!
    unless args[0]!.isConstOf ``Rat && args[1]!.isConstOf ``Rat && args[2]!.isConstOf ``Rat &&
        args[3]!.isAppOfArity ``instHDiv 2 && args[3]!.appArg!.isConstOf ``Rat.instDiv &&
        divisor.isAppOfArity ``OfNat.ofNat 3 && divisor.getAppArgs[0]!.isConstOf ``Rat &&
        (divisor.appFn!.appArg!.rawNatLit?.getD 0) > 0 do
      return false
  match e with
  | .app f a => return hasOnlyPositiveRatDivisors f && hasOnlyPositiveRatDivisors a
  | .forallE _ t b _ | .lam _ t b _ => return hasOnlyPositiveRatDivisors t && hasOnlyPositiveRatDivisors b
  | .letE _ t v b _ => return hasOnlyPositiveRatDivisors t && hasOnlyPositiveRatDivisors v && hasOnlyPositiveRatDivisors b
  | .mdata _ b | .proj _ _ b => return hasOnlyPositiveRatDivisors b
  | _ => return true

partial def numeralLiteral (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then return e.appFn!.appArg!.rawNatLit?.isSome
  if e.isAppOfArity ``Neg.neg 3 then return numeralLiteral e.appArg!
  return false

partial def hasUnsupportedPresburgerOp (e : Expr) : Bool := Id.run do
  if e.isAppOfArity ``HMul.hMul 6 then
    if !numeralLiteral (e.appFn!.appArg!) && !numeralLiteral e.appArg! then return true
  if e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6 then
    if !numeralLiteral e.appArg! then return true
  if e.isAppOfArity ``HPow.hPow 6 then return true
  if e.isAppOfArity ``Dvd.dvd 4 && !numeralLiteral e.getAppArgs[2]! then return true
  match e with
  | .app f a => return hasUnsupportedPresburgerOp f || hasUnsupportedPresburgerOp a
  | .forallE _ t b _ | .lam _ t b _ => return hasUnsupportedPresburgerOp t || hasUnsupportedPresburgerOp b
  | .letE _ t v b _ => return hasUnsupportedPresburgerOp t || hasUnsupportedPresburgerOp v || hasUnsupportedPresburgerOp b
  | .mdata _ b | .proj _ _ b => return hasUnsupportedPresburgerOp b
  | _ => return false

partial def intLinearAtomCounts (e : Expr) : Nat × Nat := Id.run do
  let e := e.consumeMData
  let args := e.getAppArgs
  let intComparison :=
    (e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4 ||
      e.isAppOfArity ``GE.ge 4 || e.isAppOfArity ``GT.gt 4) &&
      args[0]!.isConstOf ``Int
  if intComparison then return (1, 0)
  if e.isAppOfArity ``Dvd.dvd 4 && args[0]!.isConstOf ``Int then return (0, 1)
  match e with
  | .app f a =>
      let (fb, fd) := intLinearAtomCounts f
      let (ab, ad) := intLinearAtomCounts a
      return (fb + ab, fd + ad)
  | .forallE _ t b _ | .lam _ t b _ =>
      let (tb, td) := intLinearAtomCounts t
      let (bb, bd) := intLinearAtomCounts b
      return (tb + bb, td + bd)
  | .letE _ t v b _ =>
      let (tb, td) := intLinearAtomCounts t
      let (vb, vd) := intLinearAtomCounts v
      let (bb, bd) := intLinearAtomCounts b
      return (tb + vb + bb, td + vd + bd)
  | .mdata _ b | .proj _ _ b => return intLinearAtomCounts b
  | _ => return (0, 0)

partial def conclusionIsFalse (e : Expr) : Bool := Id.run do
  match e.consumeMData with
  | .forallE _ _ body _ => return conclusionIsFalse body
  | .const name _ => return name == ``False
  | _ => return false

private partial def intNumeralValue? (e : Expr) : Option Int := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let args := e.getAppArgs
    if !args[0]!.isConstOf ``Int then return none
    let some value := args[1]!.rawNatLit? | return none
    return Int.ofNat value
  if e.isAppOfArity ``Neg.neg 3 then
    match intNumeralValue? e.appArg! with
    | some value => return some (-value)
    | none => return none
  return none

private def intLinearCoefficient? (e : Expr) : Option Int := do
  guard (e.isAppOfArity ``HMul.hMul 6)
  let args := e.getAppArgs
  guard (args[0]!.isConstOf ``Int && args[1]!.isConstOf ``Int && args[2]!.isConstOf ``Int)
  match intNumeralValue? args[4]!, intNumeralValue? args[5]! with
  | some coefficient, none => some coefficient
  | none, some coefficient => some coefficient
  | _, _ => none

private def intTwoTermEquation? (e : Expr) : Option (Int × Int × Int) := do
  guard (e.isAppOfArity ``Eq 3)
  let args := e.getAppArgs
  guard (args[0]!.isConstOf ``Int)
  let inspect (sum rhs : Expr) := do
    guard (sum.isAppOfArity ``HAdd.hAdd 6)
    let terms := sum.getAppArgs
    guard (terms[0]!.isConstOf ``Int && terms[1]!.isConstOf ``Int && terms[2]!.isConstOf ``Int)
    let a ← intLinearCoefficient? terms[4]!
    let b ← intLinearCoefficient? terms[5]!
    let c ← intNumeralValue? rhs
    return (a,b,c)
  match inspect args[1]! args[2]! with
  | some equation => return equation
  | none => inspect args[2]! args[1]!

private partial def findIntGcdAssumption? (e : Expr) : Option (Int × Int × Int × Nat) := Id.run do
  match e.consumeMData with
  | .forallE _ domain body _ =>
      if let some (a,b,c) := intTwoTermEquation? domain then
        let divisor := Nat.gcd a.natAbs b.natAbs
        if divisor > 1 then
          if c.natAbs % divisor != 0 then return some (a,b,c,divisor)
      return findIntGcdAssumption? body
  | .letE _ _ _ body _ => return findIntGcdAssumption? body
  | .mdata _ body => return findIntGcdAssumption? body
  | _ => return none

def intGcdContradiction? (e : Expr) : Option (Int × Int × Int × Nat) :=
  if conclusionIsFalse e then findIntGcdAssumption? e else none

def isCooperLinearContradiction (e : Expr) : Bool :=
  let (bounds, divisors) := intLinearAtomCounts e
  conclusionIsFalse e && (bounds >= 4 || (bounds >= 2 && divisors >= 1))

-- Extract only a direct native_decide certificate for this exact statement.
-- Discard the certificate and require HOL to prove the statement from scratch.
-- No other use of an extra axiom is permitted.
def nativeCertificate? (env : Environment) (n : Name) (prop proof : Expr) : Option Name := do
  let p := proof.consumeMData
  guard (p.isAppOfArity ``of_decide_eq_true 3)
  let #[goal, inst, cert] := p.getAppArgs | none
  guard (goal == prop)
  let .const ax [] := cert.consumeMData | none
  let .str parent suffix := ax | none
  guard (parent == n ++ `_native.native_decide && suffix.startsWith "ax_")
  let some (.axiomInfo decl) := env.constants.map₂.find? ax | none
  let test := mkApp2 (mkConst ``Decidable.decide) prop inst
  let expected := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) test (mkConst ``Bool.true)
  guard (decl.type == expected)
  return ax

partial def nativeReflectUsesAxiom (e : Expr) (reflect ax : Name) : Bool :=
  if e.isApp && e.getAppFn.isConstOf reflect && e.getAppArgs.size == 3 &&
      e.getAppArgs[2]!.getUsedConstants.contains ax then true
  else match e with
    | .app f a => nativeReflectUsesAxiom f reflect ax || nativeReflectUsesAxiom a reflect ax
    | .lam _ t b _ | .forallE _ t b _ => nativeReflectUsesAxiom t reflect ax || nativeReflectUsesAxiom b reflect ax
    | .letE _ t v b _ => nativeReflectUsesAxiom t reflect ax || nativeReflectUsesAxiom v reflect ax || nativeReflectUsesAxiom b reflect ax
    | .mdata _ b => nativeReflectUsesAxiom b reflect ax
    | .proj _ _ b => nativeReflectUsesAxiom b reflect ax
    | _ => false

def nativeBvReflectName : Name :=
  Name.str (Name.str (Name.str (Name.str (Name.str Name.anonymous "Std")
    "Tactic") "BVDecide") "Reflect") "unsat_of_verifyBVExpr_eq_true"

def nativeBvDecideCertificate? (env : Environment) (n : Name) (proof : Expr)
    (axs : Array Name) : Option (Array Name) := do
  let standardAxioms := [``propext, ``Classical.choice, ``Quot.sound]
  let untrusted := axs.filter fun ax => !standardAxioms.contains ax
  guard (!untrusted.isEmpty)
  for ax in untrusted do
    let .str parent suffix := ax | none
    guard (parent == n ++ `_native.bv_decide)
    let parts := suffix.splitOn "_"
    let "ax" :: indices := parts | none
    guard (!indices.isEmpty && indices.all fun index => index.toNat?.isSome)
  let reflect := nativeBvReflectName
  let direct := untrusted.all fun ax => nativeReflectUsesAxiom proof reflect ax
  if direct then return untrusted
  let (expanded, fuel) := expandProofHelpers env n proof 4096
  guard (fuel > 0)
  guard (untrusted.all fun ax =>
    nativeReflectUsesAxiom expanded reflect ax)
  return untrusted

def statementUsesForbiddenAxiom (env : Environment) (statement : Expr) : Bool :=
  statement.getUsedConstants.any fun name =>
    match env.find? name with
    | some (.axiomInfo _) => ![``propext, ``Classical.choice, ``Quot.sound].contains name
    | _ => false

-- A sufficient HOL obligation for the fragment that observes an indexed
-- value only via ctorIdx. Quantifying over all naturals overapproximates
-- the possible tags. HEq gives equality of tags only at matching indices.
private structure TagBinder where
  value : Expr
  family : Expr
  tag : Expr
  indexFn : Expr

private def tagPremise? (env : Environment) (lc : LocalContext)
    (tags : Array TagBinder) (typeEqs : Array (Expr × Expr)) (h : Expr) : Option Expr := do
  guard (h.isAppOfArity ``HEq 4)
  let #[a,x,b,y] := h.getAppArgs | none
  let some t := tags.find? (fun t => t.value == x && t.family == a) | none
  guard (a.getAppFn == b.getAppFn)
  let some (.inductInfo d) := env.find? a.getAppFn.constName! | none
  let some (.ctorInfo ctor) := env.find? (← y.getAppFn.constName?) | none
  guard (ctor.induct == d.name && a.getAppNumArgs == b.getAppNumArgs)
  let mut guards := #[]
  let mut kind := d.type.instantiateLevelParams d.levelParams a.getAppFn.constLevels!
  for u in a.getAppArgs, v in b.getAppArgs do
    let .forallE _ dom body _ := kind | none
    if u != v then
      if dom.isConstOf ``Nat then
        guards := guards.push (mkApp3 (mkConst ``Eq [.succ .zero]) dom u v)
      else if dom.isSort then
        guard (typeEqs.contains (u,v) || typeEqs.contains (v,u))
      else
        -- Equality proofs are unique once previous indices agree.
        guard (dom.isAppOfArity ``Eq 3)
    kind := body.instantiate1 u
  let rhs := mkApp (mkAppN t.indexFn b.getAppArgs) y
  guard ((Kernel.check env lc rhs).toOption == some (mkConst ``Nat))
  let ordinal := mkRawNatLit ctor.cidx
  guard ((Kernel.isDefEq env lc rhs ordinal).toOption == some true)
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) t.tag ordinal
  return guards.foldr (fun g rest => mkForall .anonymous .default g rest) eq

private def tagObligation? (env : Environment) (input : Expr) : Option Expr := do
  guard (input.find? (·.isAppOfArity ``HEq 4)).isSome
  let mut lc : LocalContext := {}
  let mut tags : Array TagBinder := #[]
  let mut typeEqs : Array (Expr × Expr) := #[]
  let mut binders : Array (Expr × Expr) := #[]
  let mut term := input
  let mut used := false
  while term.isForall do
    let .forallE n a body _ := term | none
    let id : FVarId := ⟨.num `source binders.size⟩
    let x := mkFVar id
    let mut binder := (x,a)
    if a.isAppOfArity ``HEq 4 then
      guard (!body.hasLooseBVar 0)
      binder := (x, ← tagPremise? env lc tags typeEqs a)
      used := true
    else if a.isAppOfArity ``Eq 3 && a.getAppArgs[0]!.isSort then
      guard (!body.hasLooseBVar 0)
      typeEqs := typeEqs.push (a.appFn!.appArg!,a.appArg!)
      binder := (x,mkConst ``True)
    else if let some name := a.getAppFn.constName? then
      if let some (.inductInfo d) := env.constants.map₂.find? name then
        if d.numIndices > 0 && !d.isUnsafe && a.getAppNumArgs == d.numIndices + d.numParams then
          let tag := mkFVar ⟨.num `ordinal binders.size⟩
          let idx := mkConst (mkCtorIdxName name) a.getAppFn.constLevels!
          tags := tags.push ⟨x,a,tag,idx⟩
          binder := (tag,mkConst ``Nat)
    binders := binders.push binder
    lc := lc.mkLocalDecl id n a
    term := body.instantiate1 x
  guard used
  for t in tags do
    let app := mkApp (mkAppN t.indexFn t.family.getAppArgs) t.value
    term := term.replace fun e => if e == app then some t.tag else none
    binders := binders.map fun (x,a) => (x,a.replace fun e => if e == app then some t.tag else none)
  for (x,a) in binders.reverse do
    term := mkForall .anonymous .default a (term.abstract #[x])
  -- Any other use of a family value leaves an unbound source variable.
  guard (!term.hasFVar && (Kernel.check env {} term).toOption == some (mkSort .zero))
  return term

-- Keep each proof self-contained when the survey bisects a failing theory.
-- Signatures suggest candidate laws only. HOL must prove each one locally.
private def treeLaws (ds : DataEnv) (prop : String) (trees : Nat) : String × String := Id.run do
  let mapped := prop.contains "(map (bridge_tree_op"
  if trees < 2 && !mapped then return ("", "")
  let mut shift := ""
  let mut subst := ""
  for i in [:ds.functions] do
    let op := s!"bridge_tree_op{i}"
    if !prop.contains ("(" ++ op ++ " ") then continue
    let some line := (ds.declarations.splitOn "\n").find? (·.startsWith ("fun " ++ op ++ " :: \"nat ")) | continue
    match (line.splitOn "\\<Rightarrow>").length with
    | 3 => shift := op
    | 4 => if !line.contains " list)" then subst := op
    | _ => pure ()
  if shift.isEmpty || (!mapped && (subst.isEmpty || ((prop.splitOn ("(" ++ shift ++ " ")).length < 4 && trees < 3))) then
    return ("", "")
  let comm := s!"  have comm: \"d \\<le> n \\<Longrightarrow> {shift} d ({shift} n t) = {shift} (Suc n) ({shift} d t)\" for d n t\n    by (induction t arbitrary: n d; auto split: if_splits; presburger)\n"
  if mapped && subst.isEmpty then return (comm, "simp: comm ")
  if !mapped && trees == 2 then return (comm, "simp: comm ")
  let lift := s!"  have lift_sub: \"{subst} (Suc n) ({shift} d t) ({shift} d u) = {shift} d ({subst} n t u)\" if \"d \\<le> n\" for n d t u\n    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)\n"
  let cancel := s!"  have cancel_sub: \"{subst} n ({shift} n t) u = t\" for n t u\n    by (induction t arbitrary: n u; auto split: if_splits; presburger)\n"
  if mapped then
    let maps := s!"  have maps: \"{shift} 0 \\<circ> {shift} n = {shift} (Suc n) \\<circ> {shift} 0\" for n by (auto simp: fun_eq_iff comm)\n"
    return (comm ++ cancel ++ maps, "simp: cancel_sub maps nth_Cons' ")
  return (comm ++ lift ++ cancel, "simp: comm lift_sub cancel_sub ")

-- Prove the interaction laws locally so split survey theories do not
-- depend on the order in which the source module presents its lemmas.
private def redlaws : String := r#"  have comm: "d \<le> n \<Longrightarrow> @S@ d (@S@ n t) = @S@ (Suc n) (@S@ d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "@S@ d (@U@ n t u) = @U@ n (@S@ (Suc d) t) (@S@ d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
"#

private def redcomp : String := r#"  have lift_sub: "@U@ (Suc n) (@S@ d t) (@S@ d u) = @S@ d (@U@ n t u)" if "d \<le> n" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have cancel_sub: "@U@ n (@S@ n t) u = t" for n t u
    by (induction t arbitrary: n u; auto split: if_splits; presburger)
  have comp: "@U@ m (@U@ n t u) v = @U@ n (@U@ (Suc m) t (@S@ n v)) (@U@ m u v)" if "n \<le> m" for n m t u v
    using that by (induction t arbitrary: n m u v; auto simp: comm lift_sub cancel_sub split: if_splits; presburger)
"#

private def redshift : String := r#"  have shift: "@R@ t u \<Longrightarrow> @R@ (@S@ d t) (@S@ d u)" for t u d
    by (induction arbitrary: d rule: @R@.induct; auto simp: shift_sub intro: @R@.intros split: if_splits)
"#

private def redsubst : String := r#"  have subst: "@R@ t u \<Longrightarrow> @R@ v w \<Longrightarrow> @R@ (@U@ n t v) (@U@ n u w)" for t u n v w
    by (induction arbitrary: n v w rule: @R@.induct; auto simp: comp intro: @R@.intros shift split: if_splits; (rule @R@.intro1 | rule @R@.intro2); metis shift)
"#

private def redbeta : String := r#"  have beta: "@B@ t u \<Longrightarrow> @B@ (@U@ n t v) (@U@ n u v)" for t u n v
    by (induction arbitrary: n v rule: @B@.induct; auto simp: comp intro: @B@.intros)
"#

private def redjoin : String := r#"  have inv: "@R@ (@C@1 a) b \<Longrightarrow> \<exists>u. b = @C@1 u \<and> @R@ a u" for a b
    by (erule @R@.cases; auto)
  have app: "@R@ (@C@2 a b) z \<Longrightarrow>
    (\<exists>x y. @R@ a x \<and> @R@ b y \<and> z = @C@2 x y) \<or>
    (\<exists>t x y. a = @C@1 t \<and> @R@ t x \<and> @R@ b y \<and> z = @U@ 0 x y)" for a b z
    by (erule @R@.cases; auto)
  have diamond: "@R@ t u \<Longrightarrow> @R@ t v \<Longrightarrow> \<exists>w. @R@ u w \<and> @R@ v w" for t u v
  proof (induction t arbitrary: u v)
    case (@C@0 n)
    have leaf: "@R@ (@C@0 n) x \<Longrightarrow> x = @C@0 n" for x by (erule @R@.cases; simp)
    then show ?case using @C@0 by (metis)
  next
    case (@C@1 t)
    then show ?case by (metis inv @R@.intro2)
  next
    case (@C@2 a b)
    have under: "\<And>t x y. a = @C@1 t \<Longrightarrow> @R@ t x \<Longrightarrow> @R@ t y \<Longrightarrow> \<exists>w. @R@ x w \<and> @R@ y w"
    proof -
      fix t x y
      assume a: "a = @C@1 t" and x: "@R@ t x" and y: "@R@ t y"
      obtain w where "@R@ (@C@1 x) w" "@R@ (@C@1 y) w"
        using @C@2.IH(1)[unfolded a, OF @R@.intro2[OF x] @R@.intro2[OF y]] by blast
      then show "\<exists>w. @R@ x w \<and> @R@ y w" by (metis inv @T@.inject)
    qed
    have mixed: "\<And>t x y p q. a = @C@1 t \<Longrightarrow> @R@ t x \<Longrightarrow> @R@ b y \<Longrightarrow> @R@ a p \<Longrightarrow> @R@ b q \<Longrightarrow>
      \<exists>w. @R@ (@U@ 0 x y) w \<and> @R@ (@C@2 p q) w"
    proof -
      fix t x y p q
      assume a: "a = @C@1 t" and x: "@R@ t x" and y: "@R@ b y" and p: "@R@ a p" and q: "@R@ b q"
      obtain r where eq: "p = @C@1 r" and r: "@R@ t r" using inv[OF p[unfolded a]] by blast
      obtain i where i: "@R@ x i" "@R@ r i" using under[OF a x r] by blast
      obtain j where j: "@R@ y j" "@R@ q j" using @C@2.IH(2)[OF y q] by blast
      show "\<exists>w. @R@ (@U@ 0 x y) w \<and> @R@ (@C@2 p q) w"
        unfolding eq by (rule exI, rule conjI, rule subst[OF i(1) j(1)], rule @R@.intro1[OF i(2) j(2)])
    qed
    from app[OF @C@2.prems(1)] app[OF @C@2.prems(2)] show ?case
      apply (elim disjE exE conjE)
      subgoal using @C@2.IH by (blast intro: @R@.intro3)
      subgoal by (metis mixed)
      subgoal by (metis mixed)
      subgoal using under @C@2.IH(2) by (blast intro: subst)
      done
  qed
"#

private def redinv := r#"  have leaf: "\<not> @B@ (@C@0 i) y" for i y by (rule notI; erule @B@.cases; simp)
  have abs_inv: "@B@ (@C@1 t) y \<Longrightarrow> \<exists>z. @B@ t z \<and> y = @C@1 z" for t y
    by (erule @B@.cases; auto)
  have app_inv: "@B@ (@C@2 a b) z \<Longrightarrow>
    (\<exists>t. a = @C@1 t \<and> z = @U@ 0 t b) \<or>
    (\<exists>x. @B@ a x \<and> z = @C@2 x b) \<or> (\<exists>y. @B@ b y \<and> z = @C@2 a y)" for a b z
    by (erule @B@.cases; auto)
"#

private def redrestore := r#"  have undo: "@U@ (Suc n) (@S@ p (@U@ p t (@C@0 n))) (@C@0 p) = t" if "@F@ t \<le> n" for t p n
    using that by (induction t arbitrary: p n; auto split: if_splits; presburger)
  have restore: "(\<forall>n. @N@ (@U@ 0 t (@C@0 n))) \<Longrightarrow> @N@ t" for t
  proof -
    assume h: "\<forall>n. @N@ (@U@ 0 t (@C@0 n))"
    have a: "@N@ (@S@ 0 (@U@ 0 t (@C@0 (@F@ t))))" by (rule preserve; simp add: h)
    have b: "@N@ (@U@ (Suc (@F@ t)) (@S@ 0 (@U@ 0 t (@C@0 (@F@ t)))) (@C@0 0))" by (rule preserve_leaf[OF a])
    from b show ?thesis by (simp only: undo[OF order_refl])
  qed
"#

-- Reflection through a shift and through substitution of a variable
-- share the same argument. The latter increments both indices at binders.
private def redreflect (leaf norm : Bool) : String := Id.run do
  let mut s := r#"  have shifted: "@OP@ d a@ARG@ = @C@1 t \<Longrightarrow> \<exists>z. a = @C@1 z \<and> t = @OP@ (Suc d) z@NEXT@" for d a t@Q@
    by (cases a; auto split: if_splits)
  have reflect: "@B@ (@OP@ d t@ARG@) y \<Longrightarrow> \<exists>z. @B@ t z \<and> y = @OP@ d z@ARG@" for t d@Q@ y
  proof (induction t arbitrary: d@Q@ y)
    case (@C@0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (@C@1 t)
    obtain u where u: "@B@ (@OP@ (Suc d) t@NEXT@) u" "y = @C@1 u" using abs_inv[OF @C@1.prems[simplified]] by blast
    obtain w where w: "@B@ t w" "u = @OP@ (Suc d) w@NEXT@" using @C@1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule @B@.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (@C@2 a b)
    consider (beta) t where "@OP@ d a@ARG@ = @C@1 t" "y = @U@ 0 t (@OP@ d b@ARG@)"
      | (left) x where "@B@ (@OP@ d a@ARG@) x" "y = @C@2 x (@OP@ d b@ARG@)"
      | (right) x where "@B@ (@OP@ d b@ARG@) x" "y = @C@2 (@OP@ d a@ARG@) x"
      using app_inv[OF @C@2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = @C@1 w" "t = @OP@ (Suc d) w@NEXT@" using shifted[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule @B@.intro0, simp add: beta(2) w(2) @LAW@)
    next
      case (left x)
      obtain w where w: "@B@ a w" "x = @OP@ d w@ARG@" using @C@2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule @B@.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "@B@ b w" "x = @OP@ d w@ARG@" using @C@2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule @B@.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
"#
  if norm then s := s ++ r#"  have preserve: "@N@ t \<Longrightarrow> @N@ (@OP@ d t@ARG@)" for t d@Q@
    by (induction rule: @N@.induct; rule @N@.intro0; metis reflect)
"#
  if leaf then
    s := ((s.replace "@Q@" " q").replace "@ARG@" " (@C@0 q)").replace "@NEXT@" " (@C@0 (Suc q))"
    s := ((s.replace "shifted" "shifted_leaf").replace "preserve" "preserve_leaf").replace "reflect" "reflect_leaf"
    return (s.replace "@OP@" "@U@").replace "@LAW@" "comp"
  s := ((s.replace "@Q@" "").replace "@ARG@" "").replace "@NEXT@" ""
  return (s.replace "@OP@" "@S@").replace "@LAW@" "shift_sub"

private def candidateDefinition := r#"  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> @N@ t) \<and>
    (\<forall>t u. X t \<longrightarrow> @B@ t u \<longrightarrow> X u) \<and>
    (\<forall>t. @V@ t \<longrightarrow> (\<forall>u. @B@ t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
"#

private def candidateRules := candidateDefinition ++ r#"  have sn: "cand X \<Longrightarrow> X t \<Longrightarrow> @N@ t" for X t unfolding cand_def by blast
  have closed: "cand X \<Longrightarrow> X t \<Longrightarrow> @B@ t u \<Longrightarrow> X u" for X t u unfolding cand_def by blast
  have sat: "cand X \<Longrightarrow> @V@ t \<Longrightarrow> (\<And>u. @B@ t u \<Longrightarrow> X u) \<Longrightarrow> X t" for X t unfolding cand_def by blast
  have var: "cand X \<Longrightarrow> X (@C@0 n)" for X n by (rule sat[OF _ @V@.intro0]; simp add: leaf)
"#

private def candidateInsert := candidateDefinition ++ r#"  have insert: "cand X \<Longrightarrow> (\<forall>m. cand (f m)) \<Longrightarrow>
    cand (\<lambda>t. if n < (0::nat) then f n t else if n = 0 then X t else f (n-1) t)" for X f n
    by (cases n; simp)
  show ?thesis by (intro allI impI; rule insert[unfolded cand_def]; assumption)
"#

private def candidateArrowLaw := r#"  have left_sn: "@N@ s \<Longrightarrow> s = @C@2 t u \<Longrightarrow> @N@ t" for s t u
    by (induction s arbitrary: t u rule: @N@.induct; rule @N@.intro0; blast intro: @B@.intro2)
  have arrow: "cand (\<lambda>a. \<forall>b. X b \<longrightarrow> Y (@C@2 a b))" if cx: "cand X" and cy: "cand Y" for X Y
  proof -
    have norm: "@N@ a" if h: "\<forall>b. X b \<longrightarrow> Y (@C@2 a b)" for a
    proof -
      have y: "Y (@C@2 a (@C@0 0))" using h var[OF cx] by blast
      show ?thesis by (rule left_sn[OF sn[OF cy y] refl])
    qed
    have cl: "Y (@C@2 a' b)" if h: "\<forall>b. X b \<longrightarrow> Y (@C@2 a b)" and r: "@B@ a a'" and x: "X b" for a a' b
      by (rule closed[OF cy _ @B@.intro2[OF r]]; use h x in blast)
    have saturation: "Y (@C@2 a b)" if v: "@V@ a" and h: "\<forall>u. @B@ a u \<longrightarrow> (\<forall>z. X z \<longrightarrow> Y (@C@2 u z))" and xb: "X b" for a b
    proof -
      have no: "a \<noteq> @C@1 t" for t using v by (cases rule: @V@.cases; simp)
      from sn[OF cx xb] xb show ?thesis
      proof (induction rule: @N@.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy @V@.intro1])
          fix u assume r: "@B@ (@C@2 a b) u"
          from app_inv[OF r] show "Y u"
            using no h intro0 closed[OF cx intro0.prems] by blast
        qed
      qed
    qed
    show ?thesis unfolding cand_def by (intro conjI allI impI; (rule norm, assumption | rule cl, assumption, assumption, assumption | rule saturation, assumption+))
  qed
"#

private def candidateArrow := candidateArrowLaw ++ r#"  show ?thesis by (intro allI impI; rule arrow[unfolded cand_def]; assumption)
"#

private def candidateSubstitutionLaw := r#"  have abstraction: "Y (@C@2 (@C@1 a) b)" if cx: "cand X" and cy: "cand Y"
    and h: "\<forall>v. X v \<longrightarrow> Y (@U@ 0 a v)" and xb: "X b" for X Y a b
  proof -
    have na: "@N@ a" by (rule restore; intro allI; rule sn[OF cy]; use h var[OF cx] in blast)
    from na h xb show ?thesis
    proof (induction arbitrary: b rule: @N@.induct)
      case (intro0 a)
      have left: "Y (@C@2 p b')" if r: "@B@ (@C@1 a) p" and x: "X b'" for p b'
      proof -
        obtain a' where s: "@B@ a a'" and p: "p = @C@1 a'" using abs_inv[OF r] by blast
        have h': "\<forall>v. X v \<longrightarrow> Y (@U@ 0 a' v)"
          by (intro allI impI; rule closed[OF cy _ beta[OF s]]; use intro0.prems(1) in blast)
        show ?thesis unfolding p using intro0 s h' x by blast
      qed
      note body = intro0.prems(1)
      from sn[OF cx intro0.prems(2)] intro0.prems(2) show ?case
      proof (induction rule: @N@.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy @V@.intro1])
          fix u assume r: "@B@ (@C@2 (@C@1 a) b) u"
          from app_inv[OF r] show "Y u"
            apply (elim disjE exE conjE)
            subgoal using body intro0.prems by auto
            subgoal using left intro0.prems by blast
            subgoal using intro0 closed[OF cx intro0.prems] by blast
            done
        qed
      qed
    qed
  qed
"#

private def candidateSubstitution := candidateSubstitutionLaw ++ r#"  show ?thesis by (intro allI impI; rule abstraction[unfolded cand_def]; assumption)
"#

private def interpContext := r#"  define ins where "ins d f X = (\<lambda>n::nat. if n < d then f n else if n = d then (X::@T@ \<Rightarrow> bool) else f (n - 1))" for d f X
  have bind: "@I@ f (@C@1 a) = (\<lambda>t. \<forall>X. cand X \<longrightarrow> @I@ (ins 0 f X) a t)" for f a
    by (simp only: @I@.simps(2) cand_def ins_def; simp)
  have valid: "\<forall>n. cand (ins d f X n)" if "\<forall>n. cand (f n)" "cand X" for d f X
    using that by (auto simp: ins_def)
"#

private def interpCand := r#"  have all_cand: "cand (\<lambda>t. \<forall>X. cand X \<longrightarrow> Y X t)" if h: "\<And>X. cand X \<Longrightarrow> cand (Y X)" and c: "cand A" for Y A
  proof -
    have n: "@N@ t" if p: "\<forall>X. cand X \<longrightarrow> Y X t" for t by (rule sn[OF h[OF c]]; use p c in blast)
    have r: "Y X u" if p: "\<forall>X. cand X \<longrightarrow> Y X t" and b: "@B@ t u" and x: "cand X" for t u X
      by (rule closed[OF h[OF x] _ b]; use p x in blast)
    have s: "Y X t" if v: "@V@ t" and p: "\<forall>u. @B@ t u \<longrightarrow> (\<forall>X. cand X \<longrightarrow> Y X u)" and x: "cand X" for t X
      by (rule sat[OF h[OF x] v]; use p x in blast)
    show ?thesis by (subst cand_def; intro conjI allI impI; (rule n, assumption | rule r, assumption, assumption, assumption | rule s, assumption+))
  qed
  have interp: "(\<forall>n. cand (f n)) \<Longrightarrow> cand (@I@ f a)" for a f
  proof (induction a arbitrary: f)
    case (@C@0 i)
    then show ?case by simp
  next
    case (@C@1 a)
    show ?case unfolding bind by (rule all_cand[where A="f 0"]; (rule @C@1.IH, rule valid[OF @C@1.prems], assumption | use @C@1.prems in blast))
  next
    case (@C@2 a b)
    show ?case by (simp only: @I@.simps(3); rule arrow; (rule @C@2.IH; fact))
  qed
"#

private def interpShift := r#"  have swap: "ins (Suc d) (ins 0 f Y) X = ins 0 (ins d f X) Y" for d f X Y
    by (auto simp: ins_def fun_eq_iff split: if_splits; presburger)
  have sh: "@I@ (ins d f X) (@S@ d a) = @I@ f a" for d f X a
  proof (induction a arbitrary: d f)
    case (@C@0 n)
    then show ?case by (auto simp: ins_def)
  next
    case (@C@1 a)
    show ?case by (simp add: bind swap[symmetric] @C@1.IH del: @I@.simps(2))
  next
    case (@C@2 a b)
    then show ?case by simp
  qed
"#

private def interpSub := r#"  have sub: "@I@ (ins d f (@I@ f b)) a = @I@ f (@U@ d a b)" for a f b d
  proof (induction a arbitrary: f b d)
    case (@C@0 n)
    then show ?case by (auto simp: ins_def)
  next
    case (@C@1 a)
    have eq: "ins 0 (ins d f (@I@ f b)) X = ins (Suc d) (ins 0 f X) (@I@ (ins 0 f X) (@S@ 0 b))" for X
      by (simp only: sh swap)
    show ?case by (simp add: bind eq @C@1.IH del: @I@.simps(2))
  next
    case (@C@2 a c)
    then show ?case by simp
  qed
"#

private def compatibleShift := r#"  have compat_shift: "@K@ f xs ys \<Longrightarrow> @K@ (ins 0 f X) (map (@S@ 0) xs) ys" for f xs ys X
    by (induction rule: @K@.induct; simp; (rule @K@.intro0 | rule @K@.intro1, assumption, simp only: sh))
"#

private def compatibleIdentity := r#"  have ids: "@K@ f xs (map @C@0 [k..<k + length xs])" if ctx: "\<forall>n. cand (f n)" for f xs k
  proof (induction xs arbitrary: k)
    case Nil
    show ?case by (simp add: @K@.intro0)
  next
    case (Cons a xs)
    have eq: "[k..<k + length (a # xs)] = k # [Suc k..<Suc k + length xs]" by (subst upt_rec; simp)
    show ?case by (simp only: eq list.map; rule @K@.intro1[OF Cons.IH var[OF interp[OF ctx]]])
  qed
"#

private def fundamental := r#"  have maps: "@S@ 0 \<circ> @S@ n = @S@ (Suc n) \<circ> @S@ 0" for n by (auto simp: fun_eq_iff comm)
  have cons: "@L@ n t (v # vs) = @U@ n (@L@ (n + 1) t (map (@S@ n) vs)) v" for n t v vs
    by (induction t arbitrary: n vs v; auto simp: cancel_sub maps nth_Cons' split: if_splits; presburger)
  have fundamental: "@D@ xs t a \<Longrightarrow> (\<forall>n. cand (f n)) \<Longrightarrow> @K@ f xs ys \<Longrightarrow> @I@ f a (@L@ 0 t ys)" for xs t a f ys
  proof (induction arbitrary: f ys rule: @D@.induct)
    case intro0
    from intro0.prems(2) show ?case by (cases rule: @K@.cases; simp)
  next
    case intro1
    from intro1.prems(2) show ?case
      by (cases rule: @K@.cases; use intro1.IH[OF intro1.prems(1)] in force)
  next
    case intro2
    show ?case
      apply (simp only: @I@.simps(3) @L@.simps(2))
      apply (intro allI impI)
      apply (rule abstraction[OF interp[OF intro2.prems(1)] interp[OF intro2.prems(1)]])
       apply (intro allI impI)
       apply (subst cons[symmetric])
       apply (rule intro2.IH[OF intro2.prems(1) @K@.intro1[OF intro2.prems(2)]], assumption)
      by assumption
  next
    case intro3
    from intro3.IH(1)[OF intro3.prems] intro3.IH(2)[OF intro3.prems] show ?case
      by (simp only: @I@.simps(3) @L@.simps(3); blast)
  next
    case intro4
    show ?case by (simp only: bind; intro allI impI; rule intro4.IH[OF valid[OF intro4.prems(1)] compat_shift[OF intro4.prems(2)]]; assumption)
  next
    case intro5
    from intro5.IH[OF intro5.prems] show ?case
      by (simp only: bind sub[symmetric]; meson interp[OF intro5.prems(1)])
  qed
"#

private def normalization := r#"  have lift_ids: "@S@ 0 \<circ> (\<lambda>i. @C@0 (d + i)) = (\<lambda>i. @C@0 (Suc d + i))" for d by (auto simp: fun_eq_iff)
  have same: "@F@ t \<le> d + n \<Longrightarrow> @L@ d t (map (\<lambda>i. @C@0 (d + i)) [0..<n]) = t" for t d n
  proof (induction t arbitrary: d n)
    case (@C@1 t)
    then have "@F@ t \<le> Suc d + n" by simp
    from @C@1.IH[OF this] show ?case by (simp add: lift_ids)
  qed (auto split: if_splits)
  have bound: "@D@ xs t a \<Longrightarrow> @F@ t \<le> length xs" for xs t a
    by (induction rule: @D@.induct; auto; presburger)
  have step: "@N@ t \<Longrightarrow> @B@ t u \<Longrightarrow> @N@ u" for t u by (erule @N@.cases; blast)
  have normal: "cand @N@" unfolding cand_def
    by (intro conjI allI impI; (assumption | rule step, assumption, assumption | rule @N@.intro0, assumption))
  have ctx: "\<forall>n::nat. cand ((\<lambda>_. @N@) n)" using normal by simp
  have typed_normal: "@N@ t" if deriv: "@D@ xs t a" for xs t a
  proof -
    have h: "@I@ (\<lambda>_. @N@) a (@L@ 0 t (map @C@0 [0..<length xs]))"
      by (rule fundamental[OF deriv ctx ids[OF ctx, where k=0, simplified]])
    have eq: "@L@ 0 t (map @C@0 [0..<length xs]) = t" using same[where d=0 and n="length xs" and t=t] bound[OF deriv] by simp
    show ?thesis by (rule sn[OF interp[OF ctx] h[unfolded eq]])
  qed
  show ?thesis by (intro allI impI; rule typed_normal; assumption)"#

-- Assemble independent HOL derivations from the translated relation and
-- function signatures. Each auxiliary fact is proved within its use site.
private def interpretationProof? (ds : DataEnv) (prop : String) : Option String := do
  guard (ds.interp.isSome && prop.contains "bridge_rel")
  let relation : Nat → (String → Bool) → Option String := fun (arity : Nat) (test : String → Bool) => do
    let some (_,i) := ds.relInfo.toList.zipIdx.find? (fun ((_,a,r),_) => a == arity && test r) | none
    some s!"bridge_rel{i}"
  let compat ← relation 3 (·.contains "bridge_interp")
  let typing ← relation 3 (·.contains " :: \"(bridge_data")
  let used := fun (s : String) => prop.contains ("(" ++ s ++ " ")
  guard (used compat || used "bridge_interp" || (used typing && !prop.contains "(length "))
  let some ((tree,_,decl),i) := ds.relInfo.toList.zipIdx.find? (fun ((_,a,r),_) => a == 1 && r.contains "\\<forall>") | none
  let norm := s!"bridge_rel{i}"
  let ctor := "BridgeC" ++ (tree.drop 11).toString ++ "_"
  let neutral ← relation 1 (·.contains (ctor ++ "0"))
  let some j := (List.range ds.relations).find? (fun j => i != j && decl.contains s!"(bridge_rel{j} ") | none
  let op : List String → Option String := fun types => do
    let sig := " :: \"" ++ String.intercalate " \\<Rightarrow> " types ++ "\" where"
    let some k := (List.range ds.functions).find? (fun k => ds.declarations.contains s!"fun bridge_tree_op{k}{sig}") | none
    some s!"bridge_tree_op{k}"
  let size ← op [tree,"nat"]
  let shift ← op ["nat",tree,tree]
  let sub ← op ["nat",tree,tree,tree]
  let many ← op ["nat",tree,"(" ++ tree ++ " list)",tree]
  let names := [("@I@", "bridge_interp"), ("@K@",compat), ("@D@",typing), ("@B@",s!"bridge_rel{j}"),
    ("@V@",neutral), ("@N@",norm), ("@C@",ctor), ("@T@",tree), ("@S@",shift), ("@U@",sub), ("@L@",many), ("@F@",size)]
  let candidates := candidateRules ++ candidateArrowLaw ++ interpContext ++ interpCand
  let shifts := candidateDefinition ++ interpContext ++ interpShift
  let script ← if used typing then do
      let laws := redlaws ++ redcomp ++ redinv ++ redreflect false true ++ redreflect true true ++
        redrestore ++ redbeta ++ candidates ++ candidateSubstitutionLaw ++ interpShift ++ interpSub ++ compatibleShift ++ fundamental
      if used compat && used many then
        some (laws ++ "  show ?thesis by (intro allI impI; rule fundamental[unfolded cand_def]; assumption)")
      else
        guard (used norm)
        some (laws ++ compatibleIdentity ++ normalization)
    else if used compat then do
      if used shift then
        some (shifts ++ compatibleShift ++ "  show ?thesis by (intro allI impI; rule compat_shift[unfolded ins_def]; assumption)")
      else if prop.contains "(map " then
        let rule := if prop.contains "[0..<" then "where k=0, simplified, unfolded cand_def" else "unfolded cand_def"
        some (redinv ++ candidates ++ compatibleIdentity ++ s!"  show ?thesis by (intro allI impI; rule ids[{rule}]; assumption)")
      else
        guard (prop.contains "(length ")
        some "  show ?thesis by (intro allI impI; erule @K@.induct; simp)"
    else if used shift then some (shifts ++ "  show ?thesis by (intro allI impI; simp only: sh[unfolded ins_def])")
    else if used sub then some (shifts ++ interpSub ++ "  show ?thesis by (intro allI impI; simp only: sub[unfolded ins_def])")
    else some (redinv ++ candidates ++ "  show ?thesis by (intro allI impI; rule interp[unfolded cand_def]; assumption)")
  return "proof -\n" ++ names.foldl (fun s pair => s.replace pair.1 pair.2) script ++ "\nqed"

private def derivationBound? (ds : DataEnv) (prop : String) : Option String := do
  guard (prop.contains "(length " && !ds.derivations.isEmpty)
  let some ((kind,_,_),i) := ds.relInfo.toList.zipIdx.find? (fun ((k,arity,_),j) =>
    arity == 3 && k.endsWith " list)" && prop.contains s!"(bridge_rel{j} ") | none
  let tree := ((kind.drop 1).dropEnd 6).toString
  let some j := (List.range ds.functions).find? (fun j =>
    ds.declarations.contains s!"fun bridge_tree_op{j} :: \"{tree} \\<Rightarrow> nat\"") | none
  return s!"proof -\n  have bound: \"bridge_rel{i} xs t ty \\<Longrightarrow> bridge_tree_op{j} t \\<le> length xs\" for xs t ty\n    by (induction rule: bridge_rel{i}.induct; auto; presburger)\n  show ?thesis by (intro allI impI; drule bound; simp_all)\nqed"

private def reductionProof? (ds : DataEnv) (prop : String) : Option String := do
  guard (prop.contains "bridge_rel")
  let norms := ds.relInfo.toList.zipIdx.filterMap fun ((_,arity,decl),i) =>
    let name := s!"bridge_rel{i}"
    if arity == 1 && decl.contains "\\<forall>" && prop.contains (name ++ " ") then some (name,decl) else none
  let (norm, dependency) := norms.headD ("","")
  let [(tree, _, decl, rel)] := ds.relInfo.toList.zipIdx.filterMap (fun ((tree,arity,decl),i) =>
    let rel := s!"bridge_rel{i}"
    if arity == 2 && (prop ++ dependency).contains ("(" ++ rel ++ " ") then some (tree,arity,decl,rel) else none) | none
  let ctor := "BridgeC" ++ (tree.drop 11).toString ++ "_"
  let parallel := decl.contains (rel ++ " (" ++ ctor ++ "0")
  let find : List String → String → Option String := fun (types : List String) (uses : String) => do
    let sig := " :: \"" ++ String.intercalate " \\<Rightarrow> " types ++ "\" where"
    let some i := (List.range ds.functions).find? (fun i =>
      ds.declarations.contains ("fun bridge_tree_op" ++ toString i ++ sig) &&
      uses.contains (s!"(bridge_tree_op{i} ")) | none
    some s!"bridge_tree_op{i}"
  let sub ← find ["nat",tree,tree,tree] decl
  let shift ← find ["nat",tree,tree] ds.declarations
  let fill := fun (s : String) =>
    let s := s.replace "@N@" norm
    (((((s.replace "@S@" shift).replace "@U@" sub).replace "@R@" rel).replace "@B@" rel).replace "@C@" ctor).replace "@T@" tree
  let count := fun (name : String) => (prop.splitOn ("(" ++ name ++ " ")).length - 1
  if !norm.isEmpty && !parallel && prop.contains "if " && prop.contains "< (0::nat)" &&
      prop.contains "(nat \\<Rightarrow> (bridge_data" then
    let some (_,i) := ds.relInfo.toList.zipIdx.find? (fun ((k,arity,r),j) =>
      k == tree && arity == 1 && r.contains (ctor ++ "0") && prop.contains s!"(bridge_rel{j} ") | none
    return "proof -\n" ++ fill (candidateInsert.replace "@V@" s!"bridge_rel{i}") ++ "qed"
  if !norm.isEmpty && !parallel && (prop.splitOn " \\<in> ({f.").length == 3 &&
      prop.contains (ctor ++ "2") then
    let some (_,i) := ds.relInfo.toList.zipIdx.find? (fun ((k,arity,r),j) =>
      k == tree && arity == 1 && r.contains (ctor ++ "0") && prop.contains s!"(bridge_rel{j} ") | none
    let proof ← if count sub == 0 then some (redinv ++ candidateRules ++ candidateArrow)
      else do
        guard (count sub == 1 && prop.contains (ctor ++ "1"))
        let size ← find [tree,"nat"] ds.declarations
        some (redlaws ++ redcomp ++ redinv ++ redreflect false true ++ redreflect true true ++
          redrestore.replace "@F@" size ++ redbeta ++ candidateRules ++ candidateSubstitution)
    return "proof -\n" ++ fill (proof.replace "@V@" s!"bridge_rel{i}") ++ "qed"
  let (laws, result) ← if parallel && count rel == 4 && prop.contains "\\<exists>" && !prop.contains "bridge_tree_op" then
      some (redlaws ++ redcomp ++ redshift ++ redsubst ++ redjoin, "diamond")
    else if parallel && count rel == 2 && count shift == 2 then some (redlaws ++ redshift, "shift")
    else if parallel && count rel == 3 && count sub == 2 then some (redlaws ++ redcomp ++ redshift ++ redsubst, "subst")
    else if !parallel && count rel == 2 && prop.contains "\\<exists>" && count shift == 2 then
      some (redlaws ++ redinv ++ redreflect false false, "reflect")
    else if !parallel && count rel == 2 && prop.contains "\\<exists>" && count sub == 2 && prop.contains (ctor ++ "0") then
      some (redlaws ++ redcomp ++ redinv ++ redreflect true false, "reflect_leaf")
    else if !norm.isEmpty && count norm == 2 && count shift == 1 then
      some (redlaws ++ redinv ++ redreflect false true, "preserve")
    else if !norm.isEmpty && count norm == 2 && count sub == 1 && prop.contains (ctor ++ "0") then do
      let laws := redlaws ++ redcomp ++ redinv
      if prop.contains ("(" ++ norm ++ " x0) \\<longrightarrow>") then
        some (laws ++ redreflect true true, "preserve_leaf")
      else
        let size ← find [tree,"nat"] ds.declarations
        some (laws ++ redreflect false true ++ redreflect true true ++ redrestore.replace "@F@" size, "restore")
    else if !parallel && count rel == 2 && !prop.contains "\\<exists>" && count sub == 2 then some (redlaws ++ redcomp ++ redbeta, "beta")
    else none
  return "proof -\n" ++ fill laws ++ "  show ?thesis by (intro allI impI; rule " ++ result ++ "; assumption)\nqed"

-- Select tactics by arity, rule dependencies and the translated conclusion.
-- All candidate auxiliary laws are established inside the current HOL proof.
private def relationProof? (ds : DataEnv) (prop : String) : Option String := do
  guard (prop.contains "bridge_rel" && !prop.contains "bridge_tree_op" && !prop.contains "(\\<lambda>")
  let mut norm := ""
  let mut step := ""
  let mut neutral := ""
  let mut parallel := ""
  let mut tree := ""
  for ((kind, arity, decl), i) in ds.relInfo.toList.zipIdx do
    let name := s!"bridge_rel{i}"
    let leaf := "BridgeC" ++ (kind.drop 11).toString ++ "_0"
    if prop.contains (name ++ " ") then tree := kind
    if arity == 1 && decl.contains "\\<forall>" && prop.contains (name ++ " ") then
      norm := name
      for j in [:ds.relations] do
        let dep := s!"bridge_rel{j}"
        if i != j && decl.contains ("(" ++ dep ++ " ") then step := dep
    else if arity == 1 && decl.contains leaf && prop.contains (name ++ " ") then
      neutral := name
    else if arity == 2 && prop.contains (name ++ " ") then
      if decl.contains (name ++ " (" ++ leaf) then parallel := name else step := name
  guard (!tree.isEmpty)
  let ctor := "BridgeC" ++ (tree.drop 11).toString ++ "_"
  let fill := fun (s : String) =>
    ((((s.replace "@N@" norm).replace "@B@" step).replace "@R@" parallel).replace "@V@" neutral).replace "@C@" ctor |>.replace "@T@" tree
  if !parallel.isEmpty && !step.isEmpty && norm.isEmpty then return fill r#"proof -
  have refl: "@R@ t t" for t by (induction t; (assumption | rule @R@.intros)+)
  show ?thesis by (intro allI impI; erule @B@.induct; (assumption | rule refl | rule @R@.intros)+)
qed"#
  if !parallel.isEmpty && step.isEmpty && norm.isEmpty &&
      prop == s!"(\\<forall>x0::{tree}. ({parallel} x0 x0))" then return fill r#"by (rule allI; rule @T@.induct; (assumption | rule @R@.intros)+)"#
  guard (!norm.isEmpty && !step.isEmpty)
  if !neutral.isEmpty && prop.contains (ctor ++ "0") then return fill r#"proof -
  have no: "\<not> @B@ (@C@0 n) t" for n t by (rule notI; erule @B@.cases; simp)
  show ?thesis by (simp; meson no @V@.intro0)
qed"#
  if !neutral.isEmpty && prop.contains "UNIV" then
    guard ((prop.splitOn " \\<in> ({f.").length == 2 && !prop.contains "BridgeC")
    return fill r#"by (rule allI; rule impI; rule impI; elim conjE; assumption)"#
  if !neutral.isEmpty then return fill r#"proof -
  have step: "@N@ t \<Longrightarrow> @B@ t u \<Longrightarrow> @N@ u" for t u by (erule @N@.cases; blast)
  show ?thesis by (intro conjI allI impI; (assumption | rule step, assumption, assumption | rule @N@.intro0, assumption))
qed"#
  if prop.contains (ctor ++ "0") then return fill r#"by (intro allI; rule @N@.intro0; intro allI impI; erule @B@.cases; simp)"#
  if prop.contains (ctor ++ "2") then return fill r#"proof -
  have aux: "@N@ s \<Longrightarrow> s = @C@2 t u \<Longrightarrow> @N@ t \<and> @N@ u" for s t u
    by (induction s arbitrary: t u rule: @N@.induct; rule conjI; rule @N@.intro0; blast intro: @B@.intro2 @B@.intro3)
  show ?thesis by (metis aux)
qed"#
  if prop.contains ("longrightarrow> (" ++ norm ++ " (" ++ ctor ++ "1") then return fill r#"by (intro allI impI; erule @N@.induct; rule @N@.intro0; intro allI impI; erule @B@.cases; simp)"#
  if prop.contains (ctor ++ "1") then return fill r#"proof -
  have aux: "@N@ s \<Longrightarrow> s = @C@1 t \<Longrightarrow> @N@ t" for s t
    by (induction s arbitrary: t rule: @N@.induct; rule @N@.intro0; blast intro: @B@.intro1)
  show ?thesis by (metis aux)
qed"#
  if prop.contains ("(" ++ step ++ " ") then
    return fill r#"by (intro allI impI; erule @N@.cases; blast)"#
  none

-- The list of successive indices acts as the identity below the bound.
-- Generalize the starting index before descending under a binder.
private def treeIdentity? (ds : DataEnv) (prop : String) : Option String := do
  guard (prop.contains "[0..<" && prop.contains "(map " && prop.contains "BridgeC")
  for j in [:ds.count] do
    let tree := s!"bridge_data{j}"
    let ctor := s!"BridgeC{j}_"
    unless prop.contains (ctor ++ "0") && ds.declarations.contains (ctor ++ "1 " ++ tree) do continue
    let findOp : List String → Bool → Option String := fun types inGoal => do
      let sig := " :: \"" ++ String.intercalate " \\<Rightarrow> " types ++ "\" where"
      let some i := (List.range ds.functions).find? (fun i =>
        ds.declarations.contains ("fun bridge_tree_op" ++ toString i ++ sig) &&
        (!inGoal || prop.contains (s!"(bridge_tree_op{i} "))) | none
      some s!"bridge_tree_op{i}"
    let size ← findOp [tree,"nat"] true
    let shift ← findOp ["nat",tree,tree] false
    let sub ← findOp ["nat",tree,"(" ++ tree ++ " list)",tree] true
    let script := r#"proof -
  have lift_ids: "@shift@ 0 \<circ> (\<lambda>i. @ctor@0 (d + i)) = (\<lambda>i. @ctor@0 (Suc d + i))" for d by (auto simp: fun_eq_iff)
  have ids: "@size@ t \<le> d + n \<Longrightarrow> @sub@ d t (map (\<lambda>i. @ctor@0 (d + i)) [0..<n]) = t" for t d n
    proof (induction t arbitrary: d n)
    case (@ctor@1 t)
    then have "@size@ t \<le> Suc d + n" by simp
    from @ctor@1.IH[OF this] show ?case by (simp add: lift_ids)
  qed (auto split: if_splits)
  show ?thesis by (auto intro: ids simp: ids[where d=0, simplified])
qed"#
    return (((script.replace "@ctor@" ctor).replace "@size@" size).replace "@shift@" shift).replace "@sub@" sub
  none

private def treeInduction? (ds : DataEnv) (prop : String) : Option String := do
  guard (prop.contains "(bridge_tree_op")
  let mut trees := 0
  let head := "(\\<forall>"
  let mut body := prop
  let mut target := ""
  let mut others := #[]
  let mut script := "proof (intro allI)\n"
  while body.startsWith head do
    let some decl := ((body.drop head.length).toString.splitOn ". ").head? | none
    let [name, kind] := decl.splitOn "::" | none
    guard (kind == "nat" || kind.startsWith "bridge_data" || kind.endsWith " set" ||
      (kind.startsWith "(bridge_data" && kind.endsWith " list)"))
    script := script ++ s!"  fix {name} :: \"{kind}\"\n"
    if kind.startsWith "bridge_data" then trees := trees + 1
    if target.isEmpty && kind.startsWith "bridge_data" then
      target := name
    else if !kind.endsWith " set" then
      others := others.push name
    body := ((body.drop (head.length + decl.length + 2)).dropEnd 1).toString
  if prop.contains "(bridge_data" && prop.contains " list)" then
    if target.isEmpty && (prop.splitOn "(map (bridge_tree_op").length >= 5 then
      let (laws, _) := treeLaws ds prop trees
      guard (!laws.isEmpty)
      return "proof -\n" ++ laws ++ "  show ?thesis by (auto simp: comm)\nqed"
    guard (trees >= 2 && prop.contains " # " && !prop.contains "BridgeC")
  guard (!target.isEmpty && (!prop.contains "BridgeC" || (prop.splitOn "(bridge_tree_op").length >= 5))
  let (laws, simpArgs) := treeLaws ds prop trees
  let arb := if others.isEmpty then "" else " arbitrary: " ++ String.intercalate " " others.toList
  return script ++ laws ++ s!"  show \"{body}\"\n    by (induction {target}{arb}; auto {simpArgs}split: if_splits; presburger)\nqed"

-- Match the complete type and both constructors, including edge orientation
-- and endpoints. The names of the source relation and its rules are immaterial.
private def isClosure (env : Environment) (n : Name) : Bool := Id.run do
  let some (.inductInfo d) := env.constants.map₂.find? n | return false
  unless !d.isUnsafe && d.all == [n] && d.levelParams.isEmpty &&
      d.numParams == 2 && d.numIndices == 2 && d.ctors.length == 2 do return false
  let bind := fun (a b : Expr) => mkForall .anonymous .default a b
  let rel := fun i => bind (mkBVar i) (bind (mkBVar (i+1)) (mkSort .zero))
  let params := fun body => bind (mkSort (.succ .zero)) (bind (rel 0) body)
  let rtc := fun i j k => mkApp4 (mkConst n) (mkBVar i) (mkBVar (i-1)) (mkBVar j) (mkBVar k)
  let same := fun a b => (Kernel.isDefEq env {} a b).toOption == some true
  unless same d.type (params (rel 1)) do return false
  let base := params (bind (mkBVar 1) (rtc 2 0 0))
  let edge := mkApp2 (mkBVar 3) (mkBVar 2) (mkBVar 1)
  let step := params (bind (mkBVar 1) (bind (mkBVar 2) (bind (mkBVar 3)
    (bind edge (bind (rtc 5 2 1) (rtc 6 4 2))))))
  return [base,step].all fun typ => d.ctors.any fun c =>
    match env.find? c with
    | some (.ctorInfo k) => !k.isUnsafe && k.induct == n && same k.type typ
    | _ => false

private def closureLemmas : String := r#"inductive bridge_rtc :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  for A R where
  base: "x \<in> A \<Longrightarrow> bridge_rtc A R x x"
| step: "x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> R x y \<Longrightarrow> bridge_rtc A R y z \<Longrightarrow> bridge_rtc A R x z"

lemma bridge_rtc_end: "bridge_rtc A R x y \<Longrightarrow> y \<in> A"
  by (induction rule: bridge_rtc.induct) assumption+
lemma bridge_rtc_trans: "bridge_rtc A R x y \<Longrightarrow> bridge_rtc A R y z \<Longrightarrow> bridge_rtc A R x z"
  by (induction rule: bridge_rtc.induct) (auto intro: bridge_rtc.step)
lemma bridge_rtc_incl:
  assumes h: "\<And>x y. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> R x y \<Longrightarrow> bridge_rtc A S x y"
  shows "bridge_rtc A R x y \<Longrightarrow> bridge_rtc A S x y"
  by (induction rule: bridge_rtc.induct) (auto intro: bridge_rtc.base dest: h elim: bridge_rtc_trans)

lemma bridge_rtc_diamond:
  assumes diam: "\<And>x y z. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> z \<in> A \<Longrightarrow> R x y \<Longrightarrow> R x z \<Longrightarrow> \<exists>u. u \<in> A \<and> R y u \<and> R z u"
    and left: "bridge_rtc A R x y" and right: "bridge_rtc A R x z"
  shows "\<exists>u. u \<in> A \<and> bridge_rtc A R y u \<and> bridge_rtc A R z u"
proof -
  have strip: "bridge_rtc A R a b \<Longrightarrow> c \<in> A \<Longrightarrow> R a c \<Longrightarrow> \<exists>u. u \<in> A \<and> R b u \<and> bridge_rtc A R c u" for a b c
  proof (induction arbitrary: c rule: bridge_rtc.induct)
    case (base x)
    then show ?case by (blast intro: bridge_rtc.base)
  next
    case (step x y z)
    obtain w where w: "w \<in> A" "R y w" "R c w" using diam[OF step.hyps(1,2) step.prems(1) step.hyps(3) step.prems(2)] by blast
    from step.IH[OF w(1,2)] show ?case using step.prems w by (blast intro: bridge_rtc.step)
  qed
  from right left show ?thesis
  proof (induction arbitrary: y rule: bridge_rtc.induct)
    case (base x)
    then show ?case by (blast intro: bridge_rtc.base dest: bridge_rtc_end)
  next
    case (step x b z)
    obtain w where w: "w \<in> A" "R y w" "bridge_rtc A R b w" using strip[OF step.prems step.hyps(2,3)] by blast
    from step.IH[OF w(3)] show ?case using w bridge_rtc_end[OF step.prems] by (blast intro: bridge_rtc.step)
  qed
qed
"#

private def completeLatticeRangeBoundLemma : String := r#"lemma bridge_complete_lattice_range_bound:
  fixes x y :: "'a::complete_lattice" and f g :: "'i \<Rightarrow> 'a" and i j
  assumes h: "sup x (Sup (range f)) \<le> inf y (Inf (range g))"
  shows "f i \<le> g j \<and> x \<le> y"
proof
  have ranges: "Sup (range f) \<le> Inf (range g)"
  proof -
    have "Sup (range f) \<le> sup x (Sup (range f))" by (rule sup_ge2)
    also have "... \<le> inf y (Inf (range g))" by (rule h)
    also have "... \<le> Inf (range g)" by (rule inf_le2)
    finally show ?thesis .
  qed
  show "f i \<le> g j"
  proof -
    have "f i \<le> Sup (range f)" by (rule Sup_upper) (rule rangeI)
    also have "... \<le> Inf (range g)" by (rule ranges)
    also have "... \<le> g j" by (rule Inf_lower) (rule rangeI)
    finally show ?thesis .
  qed
  show "x \<le> y"
  proof -
    have "x \<le> sup x (Sup (range f))" by simp
    also have "... \<le> inf y (Inf (range g))" by (rule h)
    also have "... \<le> y" by simp
    finally show ?thesis .
  qed
qed
"#

private def completeLatticeHeytingBoundLemma : String := r#"lemma bridge_himp_top:
  fixes a b :: "'a::complete_lattice"
  assumes distribution: "\<forall>a::'a::complete_lattice. \<forall>S::'a::complete_lattice set. inf a (Sup S) = Sup (image (inf a) S)"
    and top_le: "top \<le> Sup {x. inf a x \<le> b}"
  shows "a \<le> b"
proof -
  let ?S = "{x::'a. inf a x \<le> b}"
  have sup_top: "Sup ?S = top"
  proof (rule order.antisym)
    show "top \<le> Sup ?S" using top_le .
    show "Sup ?S \<le> top" by simp
  qed
  have dist: "inf a (Sup ?S) = Sup (image (inf a) ?S)"
    using distribution by blast
  have "a \<le> inf a (Sup ?S)" by (simp add: sup_top)
  also have "... = Sup (image (inf a) ?S)" by (rule dist)
  also have "... \<le> b"
  proof (rule Sup_least)
    fix z
    assume z: "z \<in> image (inf a) ?S"
    then obtain x where x: "x \<in> ?S" "z = inf a x" by (auto simp: image_iff)
    show "z \<le> b" using x by auto
  qed
  finally show ?thesis .
qed
"#

private def completeLatticeSupImageLemmas : String := r#"lemma bridge_Sup_bool:
  fixes p :: "'i \<Rightarrow> bool"
  shows "Sup (range (\<lambda>i. if p i then (top::'a::complete_lattice) else (bot::'a))) =
    (if \<exists>i. p i then (top::'a) else (bot::'a))"
proof (cases "\<exists>i. p i")
  case True
  then obtain i where pi: "p i" by blast
  have top_mem: "(top::'a::complete_lattice) \<in>
      range (\<lambda>i. if p i then (top::'a) else (bot::'a))"
    using pi by (auto intro: rangeI)
  have top_le: "(top::'a) \<le> Sup (range (\<lambda>i. if p i then (top::'a) else (bot::'a)))"
    by (rule Sup_upper[OF top_mem])
  have "Sup (range (\<lambda>i. if p i then (top::'a) else (bot::'a))) = (top::'a)"
  proof (rule order.antisym)
    show "Sup (range (\<lambda>i. if p i then (top::'a) else (bot::'a))) \<le> (top::'a)" by simp
    show "(top::'a) \<le> Sup (range (\<lambda>i. if p i then (top::'a) else (bot::'a)))" using top_le .
  qed
  then show ?thesis using True by simp
next
  case False
  have sup_le: "Sup (range (\<lambda>i. if p i then (top::'a::complete_lattice) else (bot::'a))) \<le> (bot::'a)"
    by (rule Sup_least) (use False in auto)
  have "Sup (range (\<lambda>i. if p i then (top::'a) else (bot::'a))) = (bot::'a)"
  proof (rule order.antisym)
    show "Sup (range (\<lambda>i. if p i then (top::'a) else (bot::'a))) \<le> (bot::'a)" using sup_le .
    show "(bot::'a) \<le> Sup (range (\<lambda>i. if p i then (top::'a) else (bot::'a)))" by simp
  qed
  then show ?thesis using False by simp
qed

lemma bridge_Sup_bool_split [simp]:
  fixes p :: "'i \<Rightarrow> bool"
  shows "Sup (((\<lambda>i. (top::'a::complete_lattice)) ` {i. p i}) \<union>
      ((\<lambda>i. (bot::'a)) ` {i. \<not> p i})) =
    (if \<exists>i. p i then (top::'a) else (bot::'a))"
proof (cases "\<exists>i. p i")
  case True
  then obtain i where pi: "p i" by blast
  have top_mem: "(top::'a::complete_lattice) \<in>
      ((\<lambda>i. (top::'a)) ` {i. p i}) \<union>
      ((\<lambda>i. (bot::'a)) ` {i. \<not> p i})" using pi by blast
  have top_le: "(top::'a) \<le> Sup
      (((\<lambda>i. (top::'a)) ` {i. p i}) \<union>
       ((\<lambda>i. (bot::'a)) ` {i. \<not> p i}))"
    by (rule Sup_upper[OF top_mem])
  have "Sup (((\<lambda>i. (top::'a)) ` {i. p i}) \<union>
      ((\<lambda>i. (bot::'a)) ` {i. \<not> p i})) = (top::'a)"
  proof (rule order.antisym)
    show "Sup (((\<lambda>i. (top::'a)) ` {i. p i}) \<union>
        ((\<lambda>i. (bot::'a)) ` {i. \<not> p i})) \<le> (top::'a)" by simp
    show "(top::'a) \<le> Sup
        (((\<lambda>i. (top::'a)) ` {i. p i}) \<union>
         ((\<lambda>i. (bot::'a)) ` {i. \<not> p i}))" using top_le .
  qed
  then show ?thesis using True by simp
next
  case False
  have bot_le: "(bot::'a::complete_lattice) \<le> Sup
      (((\<lambda>i. (top::'a)) ` {i. p i}) \<union>
       ((\<lambda>i. (bot::'a)) ` {i. \<not> p i}))" by simp
  have sup_le: "Sup (((\<lambda>i. (top::'a)) ` {i. p i}) \<union>
      ((\<lambda>i. (bot::'a)) ` {i. \<not> p i})) \<le> (bot::'a)"
    by (rule Sup_least) (use False in auto)
  have "Sup (((\<lambda>i. (top::'a)) ` {i. p i}) \<union>
      ((\<lambda>i. (bot::'a)) ` {i. \<not> p i})) = (bot::'a)"
    by (rule order.antisym[OF sup_le bot_le])
  then show ?thesis using False by simp
qed

lemma bridge_Sup_singleton:
  fixes f :: "'i \<Rightarrow> 'a::complete_lattice" and k :: 'i
  shows "Sup (range (\<lambda>i. inf (if i = k then top else bot) (f i))) = f k"
proof (rule order.antisym)
  show "Sup (range (\<lambda>i. inf (if i = k then top else bot) (f i))) \<le> f k"
  proof (rule Sup_least)
    fix z
    assume z: "z \<in> range (\<lambda>i. inf (if i = k then top else bot) (f i))"
    then obtain i where "z = inf (if i = k then top else bot) (f i)" by auto
    then show "z \<le> f k" by (cases "i = k") auto
  qed
  show "f k \<le> Sup (range (\<lambda>i. inf (if i = k then top else bot) (f i)))"
  proof -
    have "inf (if k = k then top else bot) (f k) \<in>
      range (\<lambda>i. inf (if i = k then top else bot) (f i))" by (rule rangeI)
    then have "inf (if k = k then top else bot) (f k) \<le>
      Sup (range (\<lambda>i. inf (if i = k then top else bot) (f i)))"
      by (rule Sup_upper)
    then show ?thesis by simp
  qed
qed

lemma bridge_Sup_singleton_rev:
  fixes f :: "'i \<Rightarrow> 'a::complete_lattice" and k :: 'i
  shows "Sup (range (\<lambda>i. inf (if k = i then top else bot) (f i))) = f k"
proof -
  have eq: "(\<lambda>i. inf (if k = i then top else bot) (f i)) =
      (\<lambda>i. inf (if i = k then top else bot) (f i))"
    by (rule ext) (auto split: if_splits)
  show ?thesis by (simp only: eq bridge_Sup_singleton)
qed

lemma bridge_Sup_singleton_right:
  fixes f :: "'i \<Rightarrow> 'a::complete_lattice" and k :: 'i
  shows "Sup (range (\<lambda>i. inf (f i) (if i = k then top else bot))) = f k"
proof -
  have eq: "(\<lambda>i. inf (f i) (if i = k then top else bot)) =
      (\<lambda>i. inf (if i = k then top else bot) (f i))"
    by (rule ext) (simp add: inf_commute)
  show ?thesis by (simp only: eq bridge_Sup_singleton)
qed

lemma bridge_Sup_singleton_rev_right:
  fixes f :: "'i \<Rightarrow> 'a::complete_lattice" and k :: 'i
  shows "Sup (range (\<lambda>i. inf (f i) (if k = i then top else bot))) = f k"
proof -
  have eq: "(\<lambda>i. inf (f i) (if k = i then top else bot)) =
      (\<lambda>i. inf (if i = k then top else bot) (f i))"
    by (rule ext) (auto split: if_splits)
  show ?thesis by (simp only: eq bridge_Sup_singleton)
qed
"#

-- Reconstruct a closed value of an indexed derivation family as a proof
-- of inhabitation. Every use of a constructor is replayed separately.
private partial def derivationSteps (ds : DataEnv) (env : Environment) (owner : Name)
    (mark : Expr) (rel : String) (value : Expr) (start : Nat) : Option (String × Nat) := do
  let term := value.consumeMData.headBeta.consumeMData
  let some k := term.getAppFn.constName? | none
  let some (.ctorInfo c) := env.find? k | none
  guard (c.induct == owner && c.numParams == 0 && term.getAppNumArgs == c.numFields)
  let mut goal := c.type
  let mut args := #[]
  let mut facts := #[]
  let mut script := ""
  let mut index := start
  for arg in term.getAppArgs do
    guard goal.isForall
    if goal.bindingDomain!.isAppOf owner then
      let (part,idx) ← derivationSteps ds env owner mark rel arg index
      script := script ++ part
      facts := facts.push s!"deriv{idx}"
      index := idx+1
    else
      let a ← (emit (ds.expandLocal env arg)).toOption
      args := args.push s!"v{args.size+facts.size}x=\"{a}\""
    goal := goal.bindingBody!.instantiate1 arg
  guard (goal.isAppOf owner)
  let stmt ← (emit (ds.expandLocal env (mkAppN mark goal.getAppArgs))).toOption
  let inst := if args.isEmpty then "" else "[where " ++ String.intercalate " and " args.toList ++ "]"
  let rule := s!"{rel}.intro{c.cidx}{inst}"
  let usingFacts := String.intercalate " " (rule :: facts.toList)
  return (script ++ s!"  have deriv{index}: \"{stmt}\" using {usingFacts} by (simp_all; blast)\n",index)

private def closedDerivation? (ds : DataEnv) (env : Environment) (typ value : Expr) : Option (String × String) := do
  let some owner := typ.getAppFn.constName? | none
  let some mark := ds.derivations.find? owner | none
  let .fvar ⟨.str (.num .anonymous i) "treeRel"⟩ := mark | none
  let actual ← (Kernel.check env {} value).toOption
  guard ((Kernel.isDefEq env {} actual typ).toOption == some true)
  let stmt ← (emit (ds.expandLocal env (mkAppN mark typ.getAppArgs))).toOption
  let (steps,last) ← derivationSteps ds env owner mark s!"bridge_rel{i}" value 0
  return (stmt,"proof -\n" ++ steps ++ s!"  show ?thesis using deriv{last} by simp\nqed")

-- Select normalization from the source expression. The ordinary emitter
-- separately checks the dictionaries used by the operations.
partial def intPolynomial (term : Expr) : Bool := Id.run do
  let e := term.consumeMData
  if e.isBVar then return true
  if e.isAppOfArity ``OfNat.ofNat 3 then return e.appFn!.appArg!.rawNatLit?.isSome
  if e.isAppOfArity ``Neg.neg 3 then return intPolynomial e.appArg!
  if e.isAppOfArity ``HPow.hPow 6 then
    let n := e.appArg!.consumeMData
    return n.isAppOfArity ``OfNat.ofNat 3 && n.appFn!.appArg!.rawNatLit?.isSome &&
      intPolynomial e.appFn!.appArg!
  if [``HAdd.hAdd,``HSub.hSub,``HMul.hMul].any (fun f => e.isAppOfArity f 6) then
    return intPolynomial e.appFn!.appArg! && intPolynomial e.appArg!
  return false

partial def intPolynomialEq (term : Expr) : Bool := Id.run do
  let e := term.consumeMData
  if e.isForall then return e.bindingDomain!.isConstOf ``Int && intPolynomialEq e.bindingBody!
  return e.isAppOfArity ``Eq 3 && e.getAppArgs[0]!.isConstOf ``Int &&
    intPolynomial e.appFn!.appArg! && intPolynomial e.appArg!

partial def hasRingIdealClass (e : Expr) : Bool := Id.run do
  if e.isAppOfArity `Lean.Grind.IsCharP 3 || e.isAppOfArity `Lean.Grind.NoNatZeroDivisors 2 then
    return true
  match e with
  | .app f a => return hasRingIdealClass f || hasRingIdealClass a
  | .forallE _ t b _ | .lam _ t b _ => return hasRingIdealClass t || hasRingIdealClass b
  | .letE _ t v b _ => return hasRingIdealClass t || hasRingIdealClass v || hasRingIdealClass b
  | .mdata _ b => return hasRingIdealClass b
  | .proj _ _ b => return hasRingIdealClass b
  | _ => return false

def hasBitModOne (prop : String) : Bool :=
  prop.contains "mod 2 = (1::nat)" || prop.contains "mod (2::nat)) = (1::nat)"

def bitModOneOccurrences (prop : String) : Nat :=
  (prop.splitOn "mod 2 = (1::nat)").length - 1 +
    (prop.splitOn "mod (2::nat)) = (1::nat)").length - 1

def hasBitParityRewrite (prop : String) : Bool :=
  (prop.contains " AND " || prop.contains " OR ") && bitModOneOccurrences prop >= 3

partial def containsNatMod (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``HMod.hMod 6 then
    let args := e.getAppArgs
    if args[3]!.isAppOfArity ``instHMod 2 && args[3]!.appArg!.isConstOf ``Nat.instMod then
      return true
  match e with
  | .app f a => return containsNatMod f || containsNatMod a
  | .forallE _ t b _ | .lam _ t b _ => return containsNatMod t || containsNatMod b
  | .letE _ t v b _ => return containsNatMod t || containsNatMod v || containsNatMod b
  | .mdata _ b | .proj _ _ b => return containsNatMod b
  | _ => return false

partial def hasNatAndNumeralMask (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``HAnd.hAnd 6 then
    let #[α,β,γ,inst,a,b] := e.getAppArgs | return false
    let natAnd := α.consumeMData.isConstOf ``Nat && β.consumeMData.isConstOf ``Nat &&
      γ.consumeMData.isConstOf ``Nat && inst.isAppOfArity ``instHAndOfAndOp 2 &&
      inst.appArg!.isConstOf ``Nat.instAndOp
    if natAnd && ((literalNatValue? a).isSome || (literalNatValue? b).isSome) then
      return true
  match e with
  | .app f a => return hasNatAndNumeralMask f || hasNatAndNumeralMask a
  | .forallE _ t b _ | .lam _ t b _ => return hasNatAndNumeralMask t || hasNatAndNumeralMask b
  | .letE _ t v b _ => return hasNatAndNumeralMask t || hasNatAndNumeralMask v || hasNatAndNumeralMask b
  | .mdata _ b | .proj _ _ b => return hasNatAndNumeralMask b
  | _ => return false

partial def containsNatAdd (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let args := e.getAppArgs
    if args[3]!.isAppOfArity ``instHAdd 2 && args[3]!.appArg!.isConstOf ``instAddNat then
      return true
  match e with
  | .app f a => return containsNatAdd f || containsNatAdd a
  | .forallE _ t b _ | .lam _ t b _ => return containsNatAdd t || containsNatAdd b
  | .letE _ t v b _ => return containsNatAdd t || containsNatAdd v || containsNatAdd b
  | .mdata _ b | .proj _ _ b => return containsNatAdd b
  | _ => return false

partial def hasNatModAddEquivalence (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``Eq 3 then
    let args := e.getAppArgs
    if args[1]!.isAppOfArity ``Eq 3 && args[2]!.isAppOfArity ``Eq 3 &&
        containsNatMod e && containsNatAdd e then
      return true
  match e with
  | .app f a => return hasNatModAddEquivalence f || hasNatModAddEquivalence a
  | .forallE _ t b _ | .lam _ t b _ => return hasNatModAddEquivalence t || hasNatModAddEquivalence b
  | .letE _ t v b _ => return hasNatModAddEquivalence t || hasNatModAddEquivalence v || hasNatModAddEquivalence b
  | .mdata _ b | .proj _ _ b => return hasNatModAddEquivalence b
  | _ => return false

partial def containsBitVecType (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec 1 then return true
  match e with
  | .app f a => return containsBitVecType f || containsBitVecType a
  | .forallE _ t b _ | .lam _ t b _ => return containsBitVecType t || containsBitVecType b
  | .letE _ t v b _ => return containsBitVecType t || containsBitVecType v || containsBitVecType b
  | .mdata _ b | .proj _ _ b => return containsBitVecType b
  | _ => return false

partial def hasBitVecAllOnesToInt (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toInt 2 then
    let args := e.getAppArgs
    if args[1]!.isAppOfArity ``BitVec.allOnes 1 then return true
  match e with
  | .app f a => return hasBitVecAllOnesToInt f || hasBitVecAllOnesToInt a
  | .forallE _ t b _ | .lam _ t b _ => return hasBitVecAllOnesToInt t || hasBitVecAllOnesToInt b
  | .letE _ t v b _ => return hasBitVecAllOnesToInt t || hasBitVecAllOnesToInt v || hasBitVecAllOnesToInt b
  | .mdata _ b | .proj _ _ b => return hasBitVecAllOnesToInt b
  | _ => return false

partial def hasBitVecGetLsbDOfNat (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.getLsbD 3 then
    let args := e.getAppArgs
    if args[1]!.isAppOfArity ``BitVec.ofNat 2 then return true
  match e with
  | .app f a => return hasBitVecGetLsbDOfNat f || hasBitVecGetLsbDOfNat a
  | .forallE _ t b _ | .lam _ t b _ => return hasBitVecGetLsbDOfNat t || hasBitVecGetLsbDOfNat b
  | .letE _ t v b _ => return hasBitVecGetLsbDOfNat t || hasBitVecGetLsbDOfNat v || hasBitVecGetLsbDOfNat b
  | .mdata _ b | .proj _ _ b => return hasBitVecGetLsbDOfNat b
  | _ => return false

partial def hasBitVecAllOnesToIntConclusion (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``Eq 3 then
    let args := e.getAppArgs
    if args[0]!.isConstOf ``Int then
      return hasBitVecAllOnesToInt args[1]! || hasBitVecAllOnesToInt args[2]!
  match e with
  | .forallE _ _ body _ | .lam _ _ body _ => return hasBitVecAllOnesToIntConclusion body
  | .letE _ _ _ body _ => return hasBitVecAllOnesToIntConclusion body
  | .mdata _ body | .proj _ _ body => return hasBitVecAllOnesToIntConclusion body
  | _ => return false

partial def hasBitVecGetLsbDOfNatConclusion (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``Eq 3 then
    let args := e.getAppArgs
    if args[0]!.isConstOf ``Bool then
      return hasBitVecGetLsbDOfNat args[1]! || hasBitVecGetLsbDOfNat args[2]!
  match e with
  | .forallE _ _ body _ | .lam _ _ body _ => return hasBitVecGetLsbDOfNatConclusion body
  | .letE _ _ _ body _ => return hasBitVecGetLsbDOfNatConclusion body
  | .mdata _ body | .proj _ _ body => return hasBitVecGetLsbDOfNatConclusion body
  | _ => return false

partial def hasBoolEqConclusion (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``Eq 3 && e.getAppArgs[0]!.isConstOf ``Bool then return true
  match e with
  | .forallE _ _ body _ => return hasBoolEqConclusion body
  | .letE _ _ _ body _ => return hasBoolEqConclusion body
  | .mdata _ body | .proj _ _ body => return hasBoolEqConclusion body
  | _ => return false

def hasBitVecModAddEquivalence (e : Expr) (prop : String) : Bool :=
  containsBitVecType e && hasBoolEqConclusion e && prop.contains " mod " && prop.contains " + " &&
    prop.contains ") = (" && prop.contains "::nat"

partial def hasNonNumeralNatDiv (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``HDiv.hDiv 6 then
    let args := e.getAppArgs
    if args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``Nat && args[2]!.isConstOf ``Nat &&
        !numeralLiteral args[4]! then
      return true
  match e with
  | .app f a => return hasNonNumeralNatDiv f || hasNonNumeralNatDiv a
  | .forallE _ t b _ | .lam _ t b _ => return hasNonNumeralNatDiv t || hasNonNumeralNatDiv b
  | .letE _ t v b _ => return hasNonNumeralNatDiv t || hasNonNumeralNatDiv v || hasNonNumeralNatDiv b
  | .mdata _ b | .proj _ _ b => return hasNonNumeralNatDiv b
  | _ => return false

partial def hasBitVecLastBitTest (e : Expr) : Bool := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.getLsbD 3 then
    let args := e.getAppArgs
    let width := args[0]!
    let index := args[2]!.consumeMData
    if index.isAppOfArity ``HSub.hSub 6 then
      let sub := index.getAppArgs
      if sub[0]!.isConstOf ``Nat && sub[4]! == width &&
          sub[5]!.isAppOfArity ``OfNat.ofNat 3 &&
          sub[5]!.appFn!.appArg!.rawNatLit? == some 1 then
        return true
  match e with
  | .app f a => return hasBitVecLastBitTest f || hasBitVecLastBitTest a
  | .forallE _ t b _ | .lam _ t b _ => return hasBitVecLastBitTest t || hasBitVecLastBitTest b
  | .letE _ t v b _ => return hasBitVecLastBitTest t || hasBitVecLastBitTest v || hasBitVecLastBitTest b
  | .mdata _ b | .proj _ _ b => return hasBitVecLastBitTest b
  | _ => return false

private inductive StrictCertNatTerm where
  | variable (index : Nat)
  | zero
  | ofNat (value : Nat)
  | literal (value : Nat)
  | succ (term : StrictCertNatTerm)
  deriving Inhabited, Repr, BEq

private structure StrictProofBinder where
  fvarId : FVarId
  valueName : String
  proofName : Option String
  letValue : Option Expr := none
  natValue : Option StrictCertNatTerm := none
  deriving Inhabited

private def strictProofEmit (expression : Expr) (context : Array StrictProofBinder) : Except String String :=
  if context.any fun binder => binder.proofName.isSome &&
      (expression.find? (fun node => node == mkFVar binder.fvarId)).isSome then
    .error "goal depends on a proof-valued binder"
  else
    emit (expression.abstract (context.map fun binder => mkFVar binder.fvarId))
      (context.toList.reverse.map (fun binder => some binder.valueName))

private partial def strictLevelHasMVar : Level → Bool
  | .mvar _ => true
  | .succ level => strictLevelHasMVar level
  | .max left right | .imax left right => strictLevelHasMVar left || strictLevelHasMVar right
  | .zero | .param _ => false

private partial def strictDataExpr? (env : Environment) (context : Array StrictProofBinder) (expression : Expr) : MetaM (Except String Unit) := do
  match expression with
  | .fvar id =>
      match context.find? (fun binder => binder.fvarId == id) with
      | some binder => pure <| if binder.proofName.isNone then .ok () else .error "proof binder used as data"
      | none => pure <| .error "data term refers to a local variable outside its exact binder context"
  | .const name levels =>
      let some info := env.find? name | return .error "unknown data constant"
      unless info.levelParams.length == levels.length do
        return .error "data constructor universe arity mismatch"
      if levels.any strictLevelHasMVar then
        return .error "data constructor contains an unresolved universe level"
      if env.isConstructor name then return .ok ()
      return .error "unsupported data constant"
  | .lit _ => pure (.ok ())
  | .app fn arg => do
      let arguments := expression.getAppArgs
      if expression.isAppOfArity ``OfNat.ofNat 3 && arguments[1]!.rawNatLit?.isSome then
        let numeral := arguments[1]!
        let canonical := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Nat) numeral
          (mkApp (mkConst ``instOfNatNat) numeral)
        if expression.consumeMData == canonical then return .ok ()
      match ← strictDataExpr? env context fn with
      | .error error => return .error error
      | .ok () => pure ()
      match ← strictDataExpr? env context arg with
      | .error error => return .error error
      | .ok () => pure ()
      let functionType ← Meta.inferType fn
      let .forallE _ domain _ _ := functionType
        | return .error "data application head is not a function"
      let argumentType ← Meta.inferType arg
      unless ← Meta.isDefEq argumentType domain do
        return .error "data application argument does not match its exact domain"
      let resultType ← Meta.inferType expression
      if resultType.hasMVar then return .error "data application result contains a metavariable"
      return .ok ()
  | .letE name domain value body _ => do
      let valueType ← Meta.inferType value
      unless valueType.consumeMData == domain.consumeMData do
        return .error "let data value does not have its exact declared type"
      match ← strictDataExpr? env context value with
      | .error error => return .error error
      | .ok () =>
          Meta.withLetDecl name domain value fun fvar => do
            let binder : StrictProofBinder := {
              fvarId := fvar.fvarId!, valueName := "", proofName := none, letValue := some value }
            strictDataExpr? env (context.push binder) (body.instantiate1 fvar)
  | .mdata _ body => strictDataExpr? env context body
  | _ => pure (.error "unsupported data expression form")

private partial def strictLeadingLetReduction? (env : Environment)
    (context : Array StrictProofBinder) (expression : Expr) : MetaM (Except String (Option Expr)) := do
  match expression with
  | .mdata _ body => strictLeadingLetReduction? env context body
  | .letE _ domain value body _ => do
      let domainSort ← Meta.inferType domain
      if ← Meta.isDefEq domainSort (mkSort .zero) then
        return .error "proof-valued let conversion is unsupported"
      let valueType ← Meta.inferType value
      unless ← Meta.isDefEq valueType domain do
        return .error "let value does not have its exact declared type"
      match ← strictDataExpr? env context value with
      | .error error => return .error s!"unsupported let value: {error}"
      | .ok () => pure ()
      let reduced := body.instantiate1 value
      match ← strictLeadingLetReduction? env context reduced with
      | .error error => return .error error
      | .ok (some nested) => return .ok (some nested)
      | .ok none => return .ok (some reduced)
  | _ => return .ok none

private def strictTermEmit (env : Environment) (expression : Expr) (context : Array StrictProofBinder) : MetaM (Except String String) := do
  match ← strictDataExpr? env context expression with
  | .error error => pure (.error error)
  | .ok () => pure (strictProofEmit expression context)

private def strictEqArgs? (expression : Expr) : Option (Expr × Expr × Expr) := do
  guard (expression.isAppOfArity ``Eq 3)
  let args := expression.getAppArgs
  return (args[0]!, args[1]!, args[2]!)

private def strictGtLtSwap? (source target : Expr) : Bool := Id.run do
  if !source.isAppOfArity ``GT.gt 4 || !target.isAppOfArity ``LT.lt 4 then return false
  let .const sourceHead sourceLevels := source.getAppFn | return false
  let .const targetHead targetLevels := target.getAppFn | return false
  if sourceHead != ``GT.gt || targetHead != ``LT.lt ||
      sourceLevels != [Level.zero] || targetLevels != [Level.zero] then return false
  let sourceArgs := source.getAppArgs
  let targetArgs := target.getAppArgs
  return sourceArgs[0]!.consumeMData == mkConst ``Nat &&
    targetArgs[0]!.consumeMData == mkConst ``Nat &&
    sourceArgs[1]!.consumeMData == mkConst ``instLTNat &&
    targetArgs[1]!.consumeMData == mkConst ``instLTNat &&
    sourceArgs[1]!.consumeMData == targetArgs[1]!.consumeMData &&
    sourceArgs[2]!.consumeMData == targetArgs[3]!.consumeMData &&
    sourceArgs[3]!.consumeMData == targetArgs[2]!.consumeMData

private def strictIdentityBodyCertified (env : Environment) : Bool :=
  match env.find? ``id with
  | some (.defnInfo info) =>
      if info.levelParams.length != 1 then false else
        let universeLevel := Level.param info.levelParams[0]!
        match info.type.consumeMData, info.value.consumeMData with
        | .forallE _ typeDomain typeRest _, .lam _ valueDomain valueRest _ =>
            if typeDomain.consumeMData != .sort universeLevel || valueDomain.consumeMData != .sort universeLevel then
              false
            else
              match typeRest.consumeMData, valueRest.consumeMData with
              | .forallE _ typeArgumentDomain typeResult _, .lam _ valueArgumentDomain value _ =>
                  typeArgumentDomain.consumeMData == .bvar 0 &&
                    valueArgumentDomain.consumeMData == .bvar 0 &&
                    typeResult.consumeMData == .bvar 1 && value.consumeMData == .bvar 0
              | _, _ => false
        | _, _ => false
  | _ => false

private def strictIdentityArgument? (env : Environment) (proof goal : Expr) : Option Expr := do
  guard (strictIdentityBodyCertified env)
  guard (proof.isAppOfArity ``id 2)
  let .const name levels := proof.getAppFn | failure
  guard (name == ``id && levels == [Level.zero])
  let args := proof.getAppArgs
  guard (args[0]!.consumeMData == goal.consumeMData)
  return args[1]!

private partial def strictIdentityNatTermValue? (expression : Expr) : Option Nat := Id.run do
  match expression.consumeMData with
  | .lit (.natVal value) => return some value
  | .const ``Nat.zero [] => return some 0
  | _ => pure ()
  if expression.isAppOfArity ``Nat.succ 1 then
    return (strictIdentityNatTermValue? expression.getAppArgs[0]!).map (· + 1)
  if expression.isAppOfArity ``OfNat.ofNat 3 then
    let .const name levels := expression.getAppFn | return none
    let args := expression.getAppArgs
    if name != ``OfNat.ofNat || levels != [Level.zero] ||
        args[0]!.consumeMData != mkConst ``Nat ||
        args[2]!.consumeMData != mkApp (mkConst ``instOfNatNat) args[1]! then return none
    return args[1]!.rawNatLit?
  if expression.isAppOfArity ``HAdd.hAdd 6 then
    let .const name levels := expression.getAppFn | return none
    let args := expression.getAppArgs
    if name != ``HAdd.hAdd || levels != [Level.zero, Level.zero, Level.zero] ||
        args[0]!.consumeMData != mkConst ``Nat || args[1]!.consumeMData != mkConst ``Nat ||
        args[2]!.consumeMData != mkConst ``Nat then return none
    let .app (.app (.const instanceName instanceLevels) carrier) dictionary := args[3]!.consumeMData
      | return none
    if instanceName != ``instHAdd || instanceLevels != [Level.zero] ||
        carrier.consumeMData != mkConst ``Nat || dictionary.consumeMData != mkConst ``instAddNat then
      return none
    let some left := strictIdentityNatTermValue? args[4]! | return none
    let some right := strictIdentityNatTermValue? args[5]! | return none
    return some (left + right)
  return none

private partial def strictIdentityHasNatAddition (expression : Expr) : Bool :=
  if expression.isAppOfArity ``HAdd.hAdd 6 then true
  else match expression with
    | .app fn arg => strictIdentityHasNatAddition fn || strictIdentityHasNatAddition arg
    | .lam _ domain body _ | .forallE _ domain body _ =>
        strictIdentityHasNatAddition domain || strictIdentityHasNatAddition body
    | .letE _ type value body _ => strictIdentityHasNatAddition type ||
        strictIdentityHasNatAddition value || strictIdentityHasNatAddition body
    | .mdata _ body => strictIdentityHasNatAddition body
    | _ => false

private def strictIdentityNatTermEquivalent (left right : Expr) : Bool := Id.run do
  if left.consumeMData == right.consumeMData then return true
  let canonicalOne := fun expression => Id.run do
    if !expression.isAppOfArity ``OfNat.ofNat 3 then return false
    let .const name levels := expression.getAppFn | return false
    let args := expression.getAppArgs
    return name == ``OfNat.ofNat && levels == [Level.zero] &&
      args[0]!.consumeMData == mkConst ``Nat && args[1]!.rawNatLit? == some 1 &&
      args[2]!.consumeMData == mkApp (mkConst ``instOfNatNat) args[1]!
  let plusOneSuccessor? : Expr → Option Expr := fun expression => do
    if !expression.isAppOfArity ``HAdd.hAdd 6 then none else
    let .const head levels := expression.getAppFn | none
    let args := expression.getAppArgs
    let .app (.app (.const instanceName instanceLevels) carrier) dictionary := args[3]!.consumeMData
      | none
    if head == ``HAdd.hAdd && levels == [Level.zero, Level.zero, Level.zero] &&
      args[0]!.consumeMData == mkConst ``Nat && args[1]!.consumeMData == mkConst ``Nat &&
      args[2]!.consumeMData == mkConst ``Nat && instanceName == ``instHAdd &&
      instanceLevels == [Level.zero] && carrier.consumeMData == mkConst ``Nat &&
      (match dictionary.consumeMData with | .const ``instAddNat [] => true | _ => false) &&
      (match args[4]!.consumeMData with | .fvar _ => true | _ => false) && canonicalOne args[5]! then
      some (mkApp (mkConst ``Nat.succ) args[4]!)
    else none
  if let some normalized := plusOneSuccessor? left then
    if normalized.consumeMData == right.consumeMData then return true
  if let some normalized := plusOneSuccessor? right then
    if normalized.consumeMData == left.consumeMData then return true
  if !strictIdentityHasNatAddition left && !strictIdentityHasNatAddition right then return false
  match strictIdentityNatTermValue? left, strictIdentityNatTermValue? right with
  | some leftValue, some rightValue => return leftValue == rightValue
  | _, _ => return false

private def strictIdentityNatEqConversionAllowed (source target : Expr) : Bool := Id.run do
  if source.consumeMData == target.consumeMData then return true
  let .const sourceHead sourceLevels := source.getAppFn | return false
  let .const targetHead targetLevels := target.getAppFn | return false
  if sourceHead != ``Eq || targetHead != ``Eq ||
      sourceLevels != [Level.succ .zero] || targetLevels != [Level.succ .zero] then return false
  let sourceArgs := source.getAppArgs
  let targetArgs := target.getAppArgs
  if sourceArgs.size != 3 || targetArgs.size != 3 ||
      sourceArgs[0]!.consumeMData != mkConst ``Nat || targetArgs[0]!.consumeMData != mkConst ``Nat then
    return false
  strictIdentityNatTermEquivalent sourceArgs[1]! targetArgs[1]! &&
    strictIdentityNatTermEquivalent sourceArgs[2]! targetArgs[2]!

private def strictTrivialBodyCertified (env : Environment) : Bool :=
  match env.find? ``trivial with
  | some (.thmInfo info) =>
      info.levelParams.isEmpty && info.type.consumeMData == mkConst ``True &&
        info.value.consumeMData == mkConst ``True.intro
  | _ => false

private def strictRflBodyCertified (env : Environment) : Bool :=
  match env.find? ``rfl with
  | some (.defnInfo info) =>
      if info.levelParams.length != 1 then false else
      let u := Level.param info.levelParams[0]!
      let alpha := mkSort u
      let expectedType := mkForall `α .implicit alpha <|
        mkForall `a .implicit (.bvar 0) <|
          mkApp3 (mkConst ``Eq [u]) (.bvar 1) (.bvar 0) (.bvar 0)
      let expectedValue := mkLambda `α .implicit alpha <|
        mkLambda `a .implicit (.bvar 0) <|
          mkApp2 (mkConst ``Eq.refl [u]) (.bvar 1) (.bvar 0)
      info.type.consumeMData == expectedType && info.value.consumeMData == expectedValue
  | _ => false

private def strictSourceDependencyCertified (env : Environment) (name : Name) : Bool :=
  match name with
  | ``trivial => strictTrivialBodyCertified env
  | ``rfl => strictRflBodyCertified env
  | _ => false

private def strictGeneratedProofAuxName (name : Name) : Bool := Id.run do
  let pieces := name.toString.splitOn "_proof_"
  if pieces.length != 2 then return false
  let suffixParts := pieces[1]!.splitOn "_"
  return !suffixParts.isEmpty && suffixParts.all fun part =>
    !part.isEmpty && part.toList.all fun character => character >= '0' && character <= '9'

private def strictTrivialApplication? (env : Environment) (proof goal : Expr) : Bool :=
  proof.consumeMData == mkConst ``trivial && strictSourceDependencyCertified env ``trivial &&
    goal.consumeMData == mkConst ``True

private def strictRflApplication? (env : Environment) (proof goal : Expr) : Option Expr := do
  guard (strictSourceDependencyCertified env ``rfl)
  guard (proof.isAppOfArity ``rfl 2)
  let .const name levels := proof.getAppFn | failure
  guard (name == ``rfl && levels == [Level.succ .zero])
  let args := proof.getAppArgs
  guard (args.size == 2)
  let listNatType := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  guard (args[0]!.consumeMData == mkConst ``Nat || args[0]!.consumeMData == listNatType ||
    args[0]!.consumeMData == mkConst ``String)
  guard (goal.isAppOfArity ``Eq 3)
  let .const goalName goalLevels := goal.getAppFn | failure
  guard (goalName == ``Eq && goalLevels == [Level.succ .zero])
  let goalArgs := goal.getAppArgs
  guard (goalArgs[0]!.consumeMData == args[0]!.consumeMData)
  guard (args[1]!.consumeMData == goalArgs[1]!.consumeMData)
  guard (args[1]!.consumeMData == goalArgs[2]!.consumeMData)
  return args[1]!

private def strictArrayRflApplication? (env : Environment) (proof goal : Expr) : Option Expr := do
  guard (strictSourceDependencyCertified env ``rfl)
  guard (proof.isAppOfArity ``rfl 2)
  let .const name levels := proof.getAppFn | failure
  guard (name == ``rfl && levels == [Level.succ .zero])
  let args := proof.getAppArgs
  guard (args.size == 2)
  let arrayNatType := mkApp (mkConst ``Array [Level.zero]) (mkConst ``Nat)
  guard (args[0]!.consumeMData == arrayNatType)
  guard (goal.isAppOfArity ``Eq 3)
  let .const goalName goalLevels := goal.getAppFn | failure
  guard (goalName == ``Eq && goalLevels == [Level.succ .zero])
  let goalArgs := goal.getAppArgs
  guard (goalArgs[0]!.consumeMData == arrayNatType)
  guard (args[1]!.consumeMData == goalArgs[1]!.consumeMData)
  guard (args[1]!.consumeMData == goalArgs[2]!.consumeMData)
  return args[1]!

private def strictBoolRflApplication? (env : Environment) (proof goal : Expr) : Option Expr := do
  guard (strictSourceDependencyCertified env ``rfl)
  guard (proof.isAppOfArity ``rfl 2)
  let .const name levels := proof.getAppFn | failure
  guard (name == ``rfl && levels == [Level.succ .zero])
  let args := proof.getAppArgs
  guard (args.size == 2 && args[0]!.consumeMData == mkConst ``Bool)
  guard (goal.isAppOfArity ``Eq 3)
  let .const goalName goalLevels := goal.getAppFn | failure
  guard (goalName == ``Eq && goalLevels == [Level.succ .zero])
  let goalArgs := goal.getAppArgs
  guard (goalArgs[0]!.consumeMData == mkConst ``Bool)
  guard (args[1]!.consumeMData == goalArgs[1]!.consumeMData)
  guard (args[1]!.consumeMData == goalArgs[2]!.consumeMData)
  return args[1]!

private def strictIffProjectionBodyCertified (env : Environment) (name : Name) (field : Nat) : Bool :=
  match env.find? name with
  | some (.thmInfo info) =>
      if !info.levelParams.isEmpty then false else
        match info.value.consumeMData with
        | .lam _ _ rest _ =>
            match rest.consumeMData with
            | .lam _ _ rest _ =>
                match rest.consumeMData with
                | .lam _ _ projection _ =>
                    match projection.consumeMData with
                    | .proj structureName index (.bvar 0) => structureName == ``Iff && index == field
                    | _ => false
                | _ => false
            | _ => false
        | _ => false
  | _ => false

private def strictPropextSignatureCertified (env : Environment) : Bool :=
  match env.find? ``propext with
  | some (.axiomInfo info) =>
      if !info.levelParams.isEmpty then false else
        match info.type.consumeMData with
        | .forallE _ firstType secondRest _ =>
            if firstType.consumeMData != mkSort .zero then false else
              match secondRest.consumeMData with
              | .forallE _ secondType premiseRest _ =>
                  if secondType.consumeMData != mkSort .zero then false else
                    match premiseRest.consumeMData with
                    | .forallE _ iffType resultType _ =>
                        let iffExpected := mkApp2 (mkConst ``Iff) (.bvar 1) (.bvar 0)
                        let eqExpected := mkApp3 (mkConst ``Eq [Level.succ .zero])
                          (mkSort .zero) (.bvar 2) (.bvar 1)
                        iffType.consumeMData == iffExpected && resultType.consumeMData == eqExpected
                    | _ => false
              | _ => false
        | _ => false
  | _ => false

private def strictOfEqTrueSignatureCertified (env : Environment) : Bool :=
  match env.find? ``of_eq_true with
  | some (.thmInfo info) =>
      if !info.levelParams.isEmpty then false else
        match info.type.consumeMData with
        | .forallE _ proposition premise _ =>
            if proposition.consumeMData != mkSort .zero then false else
              match premise.consumeMData with
              | .forallE _ equality result _ =>
                  let expectedEquality := mkApp3 (mkConst ``Eq [Level.succ .zero])
                    (mkSort .zero) (.bvar 0) (mkConst ``True)
                  equality.consumeMData == expectedEquality && result.consumeMData == .bvar 1
              | _ => false
        | _ => false
  | _ => false

private def strictEqTrueSignatureCertified (env : Environment) : Bool :=
  match env.find? ``eq_true with
  | some (.thmInfo info) =>
      info.levelParams.isEmpty &&
        match info.type.consumeMData with
        | .forallE _ propositionDomain premiseRest _ =>
            propositionDomain.consumeMData == mkSort .zero &&
              match premiseRest.consumeMData with
              | .forallE _ premiseDomain result _ =>
                  premiseDomain.consumeMData == .bvar 0 &&
                    result.consumeMData == mkApp3 (mkConst ``Eq [Level.succ .zero])
                      (mkSort .zero) (.bvar 1) (mkConst ``True)
              | _ => false
        | _ => false
  | _ => false

private def strictEqTrueBodyCertified (env : Environment) : Bool :=
  match env.find? ``eq_true with
  | some (.thmInfo info) =>
      if !strictEqTrueSignatureCertified env || !strictPropextSignatureCertified env then false else
        match info.value.consumeMData with
        | .lam _ propositionDomain propositionRest propositionBinderInfo =>
            if propositionBinderInfo != .implicit || propositionDomain.consumeMData != mkSort .zero then
              false
            else
              match propositionRest.consumeMData with
              | .lam _ premiseDomain body premiseBinderInfo =>
                  if premiseBinderInfo != .default || premiseDomain.consumeMData != .bvar 0 then
                    false
                  else
                    let bodyArgs := body.getAppArgs
                    let exactPropext := match body.getAppFn with
                      | .const head levels => head == ``propext && levels.isEmpty
                      | _ => false
                    if !body.isAppOfArity ``propext 3 || !exactPropext ||
                        bodyArgs[0]!.consumeMData != .bvar 1 ||
                        bodyArgs[1]!.consumeMData != mkConst ``True ||
                        !bodyArgs[2]!.isAppOfArity ``Iff.intro 4 then
                      false
                    else
                      let iffArgs := bodyArgs[2]!.getAppArgs
                      let exactIff := match bodyArgs[2]!.getAppFn with
                        | .const head levels => head == ``Iff.intro && levels.isEmpty
                        | _ => false
                      if !exactIff || iffArgs[0]!.consumeMData != .bvar 1 ||
                          iffArgs[1]!.consumeMData != mkConst ``True then false else
                        match iffArgs[2]!.consumeMData, iffArgs[3]!.consumeMData with
                        | .lam _ forwardDomain forwardBody .default,
                            .lam _ backwardDomain backwardBody .default =>
                            forwardDomain.consumeMData == .bvar 1 &&
                              forwardBody.consumeMData == mkConst ``trivial &&
                              backwardDomain.consumeMData == mkConst ``True &&
                              backwardBody.consumeMData == .bvar 1 &&
                              strictTrivialBodyCertified env
                        | _, _ => false
              | _ => false
        | _ => false
  | _ => false

private def strictEqSelfBodyCertified (env : Environment) : Bool :=
  match env.find? ``eq_self with
  | some (.thmInfo info) =>
      if info.levelParams.length != 1 then false else
        let level := Level.param info.levelParams[0]!
        match info.type.consumeMData, info.value.consumeMData with
        | .forallE _ typeDomain typeRest _, .lam _ valueDomain valueRest _ =>
            if typeDomain.consumeMData != .sort level || valueDomain.consumeMData != .sort level then
              false
            else
              match typeRest.consumeMData, valueRest.consumeMData with
              | .forallE _ typeArgDomain typeResult _, .lam _ valueArgDomain value _ =>
                  let expectedInner := mkApp3 (mkConst ``Eq [level]) (.bvar 1) (.bvar 0) (.bvar 0)
                  let expectedResult := mkApp3 (mkConst ``Eq [Level.succ .zero])
                    (mkSort .zero) expectedInner (mkConst ``True)
                  if typeArgDomain.consumeMData != .bvar 0 ||
                      valueArgDomain.consumeMData != .bvar 0 ||
                      typeResult.consumeMData != expectedResult then false else
                    let bodyArgs := value.getAppArgs
                    let eqTrueHeadCertified := match value.getAppFn with
                      | .const eqTrueHead eqTrueLevels => eqTrueHead == ``eq_true &&
                        eqTrueLevels.isEmpty && strictEqTrueBodyCertified env
                      | _ => false
                    if !value.isAppOfArity ``eq_true 2 || !eqTrueHeadCertified ||
                        bodyArgs[0]!.consumeMData != expectedInner then
                      false
                    else
                      let refl := bodyArgs[1]!
                    if !strictRflBodyCertified env || !refl.isAppOfArity ``rfl 2 then false else
                        (match refl.getAppFn with
                         | .const reflHead reflLevels =>
                             let reflArgs := refl.getAppArgs
                             reflHead == ``rfl && reflLevels == [level] &&
                               reflArgs[0]!.consumeMData == .bvar 1 &&
                               reflArgs[1]!.consumeMData == .bvar 0
                         | _ => false)
              | _, _ => false
        | _, _ => false
  | _ => false

private def strictUniqueNames (names : Array Name) : Array Name :=
  names.foldl (fun found name => if found.contains name then found else found.push name) #[]

private partial def strictProofAxiomUses : Expr → Array Name
  | .mdata _ body => strictProofAxiomUses body
  | .lam _ _ body _ => strictProofAxiomUses body
  | .app fn arg =>
      let application := mkApp fn arg
      let args := application.getAppArgs
      match fn.getAppFn.constName? with
      | some name =>
          if name == ``propext && args.size == 3 then #[``propext]
          else if name == ``of_eq_true && args.size == 2 then
            strictProofAxiomUses args[1]!
          else if name == ``eq_self && args.size == 2 then #[``propext]
          else if name == ``Eq.symm && args.size == 4 then strictProofAxiomUses args[3]!
          else if name == ``Eq.trans && args.size == 6 then
            strictProofAxiomUses args[4]! ++ strictProofAxiomUses args[5]!
          else if name == ``congrArg && args.size == 6 then strictProofAxiomUses args[5]!
          else if name == ``And.intro && args.size == 4 then
            strictProofAxiomUses args[2]! ++ strictProofAxiomUses args[3]!
          else if (name == ``And.left || name == ``And.right) && args.size == 3 then
            strictProofAxiomUses args[2]!
          else if (name == ``Or.inl || name == ``Or.inr) && args.size == 3 then
            strictProofAxiomUses args[2]!
          else if name == ``Exists.intro && args.size == 4 then strictProofAxiomUses args[3]!
          else if name == ``False.elim && args.size == 2 then strictProofAxiomUses args[1]!
          else if name == ``Iff.intro && args.size == 4 then
            strictProofAxiomUses args[2]! ++ strictProofAxiomUses args[3]!
          else if (name == ``Iff.mp || name == ``Iff.mpr) && args.size == 4 then
            strictProofAxiomUses args[2]! ++ strictProofAxiomUses args[3]!
          else if (name == ``Eq.mp || name == ``Eq.mpr) && args.size == 4 then
            strictProofAxiomUses args[2]! ++ strictProofAxiomUses args[3]!
          else if name == ``id && args.size == 2 then strictProofAxiomUses args[1]!
          else #[]
      | none => #[]
  | _ => #[]

private partial def strictDataHead? (env : Environment) : Expr → Option String
  | .mdata _ body => strictDataHead? env body
  | .app fn arg =>
      match strictDataHead? env fn with
      | some head => some head
      | none => strictDataHead? env arg
  | .const name _ => if env.isConstructor name then none else some name.toString
  | _ => none

private partial def strictProofHead? (env : Environment) : Expr → Option String
  | .mdata _ body => strictProofHead? env body
  | .lam _ _ body _ => strictProofHead? env body
  | .letE .. => some "<let>"
  | .app fn arg =>
      match fn.getAppFn.constName? with
      | some name =>
          let args := (mkApp fn arg).getAppArgs
          if name == ``Eq.symm then
            if args.size == 4 then strictProofHead? env args[3]! else some name.toString
          else if name == ``Eq.trans then
            if args.size == 6 then strictProofHead? env args[4]! <|> strictProofHead? env args[5]!
            else some name.toString
          else if name == ``congrArg then
            if args.size == 6 then strictDataHead? env args[4]! <|> strictProofHead? env args[5]!
            else some name.toString
          else if name == ``rfl || name == ``Eq.refl then
            if args.size == 2 then strictDataHead? env args[1]! else some name.toString
          else if name == ``And.intro then
            if args.size == 4 then strictProofHead? env args[2]! <|> strictProofHead? env args[3]!
            else some name.toString
          else if name == ``And.left || name == ``And.right then
            if args.size == 3 then strictProofHead? env args[2]! else some name.toString
          else if name == ``Or.inl || name == ``Or.inr then
            if args.size == 3 then strictProofHead? env args[2]! else some name.toString
          else if name == ``Exists.intro then
            if args.size == 4 then strictDataHead? env args[2]! <|> strictProofHead? env args[3]!
            else some name.toString
          else if name == ``False.elim then
            if args.size == 2 then strictProofHead? env args[1]! else some name.toString
          else if name == ``True.intro then none
          else if env.isConstructor name then strictDataHead? env (mkApp fn arg)
          else some name.toString
      | none =>
          match fn with
          | .fvar _ => strictProofHead? env arg
          | .lam .. => some "<lambda>"
          | .letE .. => some "<let>"
          | _ => strictProofHead? env arg
  | .const name _ =>
      if name == ``rfl || name == ``Eq.refl || name == ``True.intro || env.isConstructor name then none
      else some name.toString
  | _ => none

private def strictIndent (text : String) (spaces : Nat) : String :=
  let indentation := String.ofList (List.replicate spaces ' ')
  String.intercalate "\n" ((text.splitOn "\n").map fun line => indentation ++ line)

private def strictSafeJson (json : String) : String :=
  (json.replace "(*" "\\u0028*" |>.replace "*)" "*\\u0029")

private def strictJsonString (text : String) : String :=
  strictSafeJson (Json.str text).compress

private partial def strictCertLevelJson : Level → Json
  | .zero => Json.mkObj [("kind", Json.str "zero")]
  | .succ level => Json.mkObj [("kind", Json.str "succ"), ("of", strictCertLevelJson level)]
  | .max left right => Json.mkObj [("kind", Json.str "max"), ("left", strictCertLevelJson left),
      ("right", strictCertLevelJson right)]
  | .imax left right => Json.mkObj [("kind", Json.str "imax"), ("left", strictCertLevelJson left),
      ("right", strictCertLevelJson right)]
  | .param name => Json.mkObj [("kind", Json.str "param"), ("name", Json.str name.toString)]
  | .mvar id => Json.mkObj [("kind", Json.str "mvar"), ("id", Json.str id.name.toString)]

private def strictCertBinderInfoJson (binder : BinderInfo) : Json :=
  Json.str <| match binder with
    | .default => "default"
    | .implicit => "implicit"
    | .strictImplicit => "strictImplicit"
    | .instImplicit => "instImplicit"

private partial def strictCertExprJson : Expr → Json
  | .bvar index => Json.mkObj [("kind", Json.str "bvar"), ("index", Json.str index.repr)]
  | .fvar id => Json.mkObj [("kind", Json.str "fvar"), ("id", Json.str id.name.toString)]
  | .mvar id => Json.mkObj [("kind", Json.str "mvar"), ("id", Json.str id.name.toString)]
  | .sort level => Json.mkObj [("kind", Json.str "sort"), ("level", strictCertLevelJson level)]
  | .const name levels => Json.mkObj [("kind", Json.str "const"), ("name", Json.str name.toString),
      ("levels", Json.arr (levels.toArray.map strictCertLevelJson))]
  | .proj typeName index structureExpr => Json.mkObj [("kind", Json.str "proj"),
      ("typeName", Json.str typeName.toString), ("index", Json.str index.repr),
      ("structure", strictCertExprJson structureExpr)]
  | .app function argument => Json.mkObj [("kind", Json.str "app"),
      ("function", strictCertExprJson function), ("argument", strictCertExprJson argument)]
  | .lam name domain body binderInfo => Json.mkObj [("kind", Json.str "lam"),
      ("name", Json.str name.toString), ("binderInfo", strictCertBinderInfoJson binderInfo),
      ("domain", strictCertExprJson domain), ("body", strictCertExprJson body)]
  | .forallE name domain body binderInfo => Json.mkObj [("kind", Json.str "forallE"),
      ("name", Json.str name.toString), ("binderInfo", strictCertBinderInfoJson binderInfo),
      ("domain", strictCertExprJson domain), ("body", strictCertExprJson body)]
  | .letE name domain value body nondep => Json.mkObj [("kind", Json.str "letE"),
      ("name", Json.str name.toString), ("domain", strictCertExprJson domain),
      ("value", strictCertExprJson value), ("body", strictCertExprJson body), ("nondep", toJson nondep)]
  | .lit (.natVal value) => Json.mkObj [("kind", Json.str "lit"), ("literalKind", Json.str "nat"),
      ("value", Json.str value.repr)]
  | .lit (.strVal value) => Json.mkObj [("kind", Json.str "lit"), ("literalKind", Json.str "string"),
      ("value", Json.str value)]
  | .mdata metadata body => Json.mkObj [("kind", Json.str "mdata"),
      ("metadataRepr", Json.str (reprStr metadata)), ("body", strictCertExprJson body)]

private def strictCertExprJsonField (expression : Expr) : String :=
  strictJsonString (strictCertExprJson expression).compress

private partial def strictCertContainsLet (expression : Expr) : Bool :=
  match expression.consumeMData with
  | .letE .. => true
  | .app function argument => strictCertContainsLet function || strictCertContainsLet argument
  | .lam _ domain body _ => strictCertContainsLet domain || strictCertContainsLet body
  | .forallE _ domain body _ => strictCertContainsLet domain || strictCertContainsLet body
  | .proj _ _ structureExpr => strictCertContainsLet structureExpr
  | _ => false

private def strictKnownNonPropTypeName? (expression : Expr) : Option Name :=
  match expression.consumeMData with
  | .const name levels =>
      if levels.isEmpty && [``Nat, ``Int, ``Bool, ``String].contains name then some name else none
  | _ => none

private def strictSourceTypeEvidenceComment? (env : Environment) (name : String) (line : Nat)
    (declarationType : Expr) : Option String := do
  let constantName ← strictKnownNonPropTypeName? declarationType
  let constantInfo ← env.find? constantName
  let declarationTypeJson := (strictCertExprJson declarationType.consumeMData).compress
  let constantTypeJson := (strictCertExprJson constantInfo.type.consumeMData).compress
  pure <| s!"(* SOURCE_DECL_TYPE {strictJsonString name} line {line} expr-schema strict-raw-expr-v1 declaration-type-raw-json {strictJsonString declarationTypeJson} constant-name {strictJsonString constantName.toString} constant-type-raw-json {strictJsonString constantTypeJson} *)"

private def strictProofRejectComment (env : Environment) (name reason : String) (line : Nat)
    (axioms : Array Name) (type proof : Expr) : String :=
  let dependencies := Json.arr (axioms.map fun ax => Json.str ax.toString)
  let head? := strictProofHead? env proof <|> strictDataHead? env type
  let headJson := (head?.map Json.str).getD Json.null
  let dependenciesJson := strictSafeJson dependencies.compress
  let headJson := strictSafeJson headJson.compress
  let reject := s!"(* PROOF_TERM_REJECT {strictJsonString name} {strictJsonString reason} line {line} deps {dependenciesJson} head {headJson} *)"
  match strictSourceTypeEvidenceComment? env name line type with
  | some evidence => evidence ++ "\n" ++ reject
  | none => reject

private def strictGoalProof (goal proof : String) : String :=
  "  show \"" ++ goal ++ "\"\n" ++ strictIndent proof 4

private partial def strictProofTermBody (env : Environment) (ds : DataEnv)
    (goal proof : Expr) (context : Array StrictProofBinder)
    (dependencyStack : Array Name := #[]) : MetaM (Except String String) := do
  let actualType ← Meta.inferType proof
  if actualType.consumeMData != goal.consumeMData then
    match ← strictLeadingLetReduction? env context goal with
    | .error error => return .error error
    | .ok (some reduced) =>
        if reduced.consumeMData == actualType.consumeMData then
          let child ← strictProofTermBody env ds reduced proof context dependencyStack
          match child with
          | .error error => return .error error
          | .ok body =>
              let goalText ← match strictProofEmit goal context with
                | .ok text => pure text
                | .error _ => return .error "unsupported goal containing let conversion"
              return .ok ("proof -\n  show \"" ++ goalText ++ "\"\n    unfolding Let_def\n" ++
                strictIndent body 4 ++ "\nqed")
        return .error "leading let conversion does not match the exact proof type"
    | .ok none => pure ()
  unless ← Meta.isDefEq actualType goal do
    return .error "proof subterm type does not match its exact goal"
  match goal, proof with
  | .forallE name domain codomain binderInfo, .lam proofName proofDomain proofBody _ => do
      unless ← Meta.isDefEq domain proofDomain do
        return .error "lambda binder type differs from its source goal"
      let domainSort ← Meta.inferType domain
      let isProof ← Meta.isDefEq domainSort (mkSort .zero)
      let proofName? := if isProof then some s!"H{(context.filter (·.proofName.isSome)).size}" else none
      let valueName := proofName?.getD s!"x{(context.filter (·.proofName.isNone)).size}"
      let domainText ← if isProof then
          match strictProofEmit domain context with
          | .ok text => pure text
          | .error error => return .error s!"unsupported proof premise: {error}"
        else
          match ty domain with
          | .ok text => pure text
          | .error error => return .error s!"unsupported data binder type: {error}"
      Meta.withLocalDecl name binderInfo domain fun fvar => do
        let binder : StrictProofBinder := {
          fvarId := fvar.fvarId!
          valueName := if isProof then "()" else valueName
          proofName := proofName?
        }
        let childGoal := codomain.instantiate1 fvar
        let childContext := context.push binder
        let childGoalText ← match strictProofEmit childGoal childContext with
          | .ok text => pure text
          | .error _ => return .error "unsupported-child-goal"
        let child ← strictProofTermBody env ds childGoal
          (proofBody.instantiate1 fvar) childContext dependencyStack
        match child with
        | .error error => return .error error
        | .ok body =>
            if isProof then
              return .ok ("proof (rule impI)\n  assume " ++ proofName?.get! ++ ": \"" ++ domainText ++ "\"\n" ++
                strictGoalProof childGoalText body ++ "\nqed")
            else
              return .ok ("proof (rule allI)\n  fix " ++ valueName ++ " :: \"" ++ domainText ++ "\"\n" ++
                strictGoalProof childGoalText body ++ "\nqed")
  | _, .fvar id =>
      if strictGtLtSwap? actualType goal then
        match context.find? (fun binder => binder.fvarId == id) with
        | some binder =>
            match binder.proofName with
            | some name => return .ok s!"by (rule {name})"
            | none => return .error "a data binder was used as a proof"
        | none => return .error "proof refers to a local variable outside its exact binder context"
      unless actualType.consumeMData == goal.consumeMData do
        return .error "local proof reference requires unsupported definitional conversion"
      match context.find? (fun binder => binder.fvarId == id) with
      | some binder =>
          match binder.proofName with
          | some name => return .ok s!"by (rule {name})"
          | none => return .error "a data binder was used as a proof"
      | none => return .error "proof refers to a local variable outside its exact binder context"
  | _, .mdata _ body => strictProofTermBody env ds goal body context dependencyStack
  | _, _ =>
      if let .const name levels := proof.consumeMData then
        if strictGeneratedProofAuxName name then
          if dependencyStack.contains name then
            return .error "generated proof auxiliary dependency cycle"
          unless levels.isEmpty do
            return .error "generated proof auxiliary has unsupported universe arguments"
          match env.find? name with
          | some (.thmInfo info) =>
              unless info.levelParams.isEmpty && info.type.consumeMData == goal.consumeMData do
                return .error "generated proof auxiliary has a different exact declaration type"
              if info.value.hasSorry || info.value.hasMVar || info.value.hasFVar then
                return .error "generated proof auxiliary body is not a closed kernel term"
              return ← strictProofTermBody env ds goal info.value context (dependencyStack.push name)
          | _ => return .error "generated proof auxiliary is not a theorem declaration"
      else
        let head := proof.getAppFn
        if let some name := head.constName? then
          if strictGeneratedProofAuxName name then
            return .error "generated proof auxiliary applications are unsupported"
      if proof.isAppOfArity ``Eq.symm 4 then
        unless goal.isAppOfArity ``Eq 3 do
          return .error "equality symmetry has a non-equality goal"
        let args := proof.getAppArgs
        let goalArgs := goal.getAppArgs
        unless ← Meta.isDefEq args[0]! goalArgs[0]! do
          return .error "symmetry carrier differs from its exact goal"
        unless ← Meta.isDefEq args[1]! goalArgs[2]! do
          return .error "symmetry left endpoint differs from its exact goal"
        unless ← Meta.isDefEq args[2]! goalArgs[1]! do
          return .error "symmetry right endpoint differs from its exact goal"
        let leftText ← match ← strictTermEmit env args[1]! context with
          | .ok text => pure text
          | .error _ => return .error "unsupported symmetry endpoint"
        let rightText ← match ← strictTermEmit env args[2]! context with
          | .ok text => pure text
          | .error _ => return .error "unsupported symmetry endpoint"
        let premise ← Meta.inferType args[3]!
        let some (premiseCarrier, premiseLeft, premiseRight) := strictEqArgs? premise
          | return .error "symmetry premise is not an exact equality"
        unless ← Meta.isDefEq premiseCarrier args[0]! do
          return .error "symmetry premise carrier differs from its exact source"
        unless ← Meta.isDefEq premiseLeft args[1]! do
          return .error "symmetry premise left endpoint differs from its exact source"
        unless ← Meta.isDefEq premiseRight args[2]! do
          return .error "symmetry premise right endpoint differs from its exact source"
        let premiseText ← match strictProofEmit premise context with
          | .ok text => pure text
          | .error _ => return .error "unsupported symmetry premise"
        let child ← strictProofTermBody env ds premise args[3]! context dependencyStack
        match child with
        | .error error => return .error error
        | .ok body =>
            let goalText ← match strictProofEmit goal context with
              | .ok text => pure text
              | .error _ => return .error "unsupported symmetry target"
            return .ok ("proof -\n  have strict_eq_premise: \"" ++ premiseText ++ "\"\n" ++
              strictIndent body 4 ++ "\n  show \"" ++ goalText ++
              "\" by (rule HOL.sym[OF strict_eq_premise])\nqed")
      if proof.isAppOfArity ``Eq.trans 6 then
        unless goal.isAppOfArity ``Eq 3 do
          return .error "equality transitivity has a non-equality goal"
        let args := proof.getAppArgs
        let goalArgs := goal.getAppArgs
        unless ← Meta.isDefEq args[0]! goalArgs[0]! do
          return .error "transitivity carrier differs from its exact goal"
        unless ← Meta.isDefEq args[1]! goalArgs[1]! do
          return .error "transitivity source differs from its exact goal"
        unless ← Meta.isDefEq args[3]! goalArgs[2]! do
          return .error "transitivity target differs from its exact goal"
        let sourceText ← match ← strictTermEmit env args[1]! context with
          | .ok text => pure text
          | .error _ => return .error "unsupported transitivity source"
        let middleText ← match ← strictTermEmit env args[2]! context with
          | .ok text => pure text
          | .error _ => return .error "unsupported transitivity intermediate"
        let targetText ← match ← strictTermEmit env args[3]! context with
          | .ok text => pure text
          | .error _ => return .error "unsupported transitivity target"
        let firstType ← Meta.inferType args[4]!
        let secondType ← Meta.inferType args[5]!
        let some (firstCarrier, firstLeft, firstRight) := strictEqArgs? firstType
          | return .error "first transitivity premise is not an exact equality"
        let some (secondCarrier, secondLeft, secondRight) := strictEqArgs? secondType
          | return .error "second transitivity premise is not an exact equality"
        unless ← Meta.isDefEq firstCarrier args[0]! do
          return .error "first transitivity carrier differs from its source"
        unless ← Meta.isDefEq firstLeft args[1]! do
          return .error "first transitivity source differs from its exact term"
        unless ← Meta.isDefEq firstRight args[2]! do
          return .error "first transitivity intermediate differs from its exact term"
        unless ← Meta.isDefEq secondCarrier args[0]! do
          return .error "second transitivity carrier differs from its source"
        unless ← Meta.isDefEq secondLeft args[2]! do
          return .error "second transitivity intermediate differs from its exact term"
        unless ← Meta.isDefEq secondRight args[3]! do
          return .error "second transitivity target differs from its exact term"
        let first ← strictProofTermBody env ds firstType args[4]! context dependencyStack
        let second ← strictProofTermBody env ds secondType args[5]! context dependencyStack
        let firstText ← match strictProofEmit firstType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported first transitivity premise"
        let secondText ← match strictProofEmit secondType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported second transitivity premise"
        match first, second with
        | .ok firstProof, .ok secondProof =>
            let goalText ← match strictProofEmit goal context with
              | .ok text => pure text
              | .error _ => return .error "unsupported transitivity target"
            return .ok ("proof -\n  have strict_eq_first: \"" ++ firstText ++ "\"\n" ++
              strictIndent firstProof 4 ++ "\n  have strict_eq_second: \"" ++ secondText ++ "\"\n" ++
              strictIndent secondProof 4 ++ "\n  show \"" ++ goalText ++
              "\" by (rule HOL.trans[OF strict_eq_first strict_eq_second])\nqed")
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if proof.isAppOfArity ``congrArg 6 then
        unless goal.isAppOfArity ``Eq 3 do
          return .error "congruence has a non-equality goal"
        let args := proof.getAppArgs
        let functionType ← Meta.inferType args[4]!
        let .forallE _ domain range _ := functionType
          | return .error "congruence function is not a simple function"
        unless ← Meta.isDefEq args[0]! domain do
          return .error "congruence carrier differs from its function domain"
        let firstType ← Meta.inferType args[2]!
        let secondType ← Meta.inferType args[3]!
        unless ← Meta.isDefEq firstType domain do
          return .error "congruence first argument has the wrong function domain"
        unless ← Meta.isDefEq secondType domain do
          return .error "congruence second argument has the wrong function domain"
        let firstResult := range.instantiate1 args[3]!
        let secondResult := range.instantiate1 args[4]!
        let goalArgs := goal.getAppArgs
        unless ← Meta.isDefEq args[1]! goalArgs[0]! do
          return .error "congruence result carrier differs from its exact goal"
        unless ← Meta.isDefEq args[1]! firstResult do
          return .error "congruence target carrier differs from its function result"
        unless ← Meta.isDefEq goalArgs[1]! (mkApp args[4]! args[2]!) do
          return .error "congruence left endpoint differs from its exact function application"
        unless ← Meta.isDefEq goalArgs[2]! (mkApp args[4]! args[3]!) do
          return .error "congruence right endpoint differs from its exact function application"
        unless ← Meta.isDefEq firstResult secondResult do
          return .error "congruence function result depends on its input"
        let functionText ← match ← strictTermEmit env args[4]! context with
          | .ok text => pure text
          | .error _ => return .error "unsupported congruence function expression"
        let firstText ← match ← strictTermEmit env args[2]! context with
          | .ok text => pure text
          | .error _ => return .error "unsupported congruence input"
        let secondText ← match ← strictTermEmit env args[3]! context with
          | .ok text => pure text
          | .error _ => return .error "unsupported congruence input"
        let premise ← Meta.inferType args[5]!
        let some (premiseCarrier, premiseLeft, premiseRight) := strictEqArgs? premise
          | return .error "congruence premise is not an exact equality"
        unless ← Meta.isDefEq premiseCarrier args[0]! do
          return .error "congruence premise carrier differs from its exact source"
        unless ← Meta.isDefEq premiseLeft args[2]! do
          return .error "congruence premise left endpoint differs from its exact source"
        unless ← Meta.isDefEq premiseRight args[3]! do
          return .error "congruence premise right endpoint differs from its exact source"
        let premiseText ← match strictProofEmit premise context with
          | .ok text => pure text
          | .error _ => return .error "unsupported congruence premise"
        let child ← strictProofTermBody env ds premise args[5]! context dependencyStack
        match child with
        | .error error => return .error error
        | .ok body =>
            let goalText ← match strictProofEmit goal context with
              | .ok text => pure text
              | .error _ => return .error "unsupported congruence target"
            return .ok ("proof -\n  have strict_eq_premise: \"" ++ premiseText ++ "\"\n" ++
              strictIndent body 4 ++ "\n  show \"" ++ goalText ++
              "\" by (rule arg_cong[OF strict_eq_premise])\nqed")
      if proof.isAppOfArity ``propext 3 then
        let .const head levels := proof.getAppFn
          | return .error "propext application has no exact constant head"
        unless head == ``propext && levels.isEmpty do
          return .error "propext universe instantiation is unsupported"
        unless strictPropextSignatureCertified env do
          return .error "propext declaration signature is not the exact proposition extensionality axiom"
        unless goal.isAppOfArity ``Eq 3 do
          return .error "propext has a non-equality target"
        let args := proof.getAppArgs
        let goalArgs := goal.getAppArgs
        let leftSort ← Meta.inferType args[0]!
        let rightSort ← Meta.inferType args[1]!
        unless ← Meta.isDefEq leftSort (mkSort .zero) do
          return .error "propext left endpoint is not a proposition"
        unless ← Meta.isDefEq rightSort (mkSort .zero) do
          return .error "propext right endpoint is not a proposition"
        unless goalArgs[0]!.consumeMData == mkSort .zero do
          return .error "propext target is not equality of propositions"
        unless args[0]!.consumeMData == goalArgs[1]!.consumeMData &&
            args[1]!.consumeMData == goalArgs[2]!.consumeMData do
          return .error "propext endpoints differ from its exact equality target"
        let iffGoal := mkApp2 (mkConst ``Iff) args[0]! args[1]!
        let iffType ← Meta.inferType args[2]!
        unless iffType.consumeMData == iffGoal.consumeMData do
          return .error "propext premise is not the exact endpoint equivalence"
        return ← strictProofTermBody env ds iffGoal args[2]! context dependencyStack
      if proof.isAppOfArity ``eq_self 2 then
        let .const head levels := proof.getAppFn
          | return .error "eq_self application has no exact constant head"
        unless head == ``eq_self && strictEqSelfBodyCertified env do
          return .error "eq_self declaration body is not the exact eq_true reflexivity proof"
        let args := proof.getAppArgs
        let alphaType ← Meta.inferType args[0]!
        let .sort level := alphaType.consumeMData
          | return .error "eq_self carrier is not a type"
        unless levels == [level] do
          return .error "eq_self universe does not match its exact carrier"
        let expectedInner := mkApp3 (mkConst ``Eq [level]) args[0]! args[1]! args[1]!
        let expectedGoal := mkApp3 (mkConst ``Eq [Level.succ .zero])
          (mkSort .zero) expectedInner (mkConst ``True)
        unless goal.consumeMData == expectedGoal.consumeMData do
          return .error "eq_self does not prove the exact equality-to-True goal"
        let proofType ← Meta.inferType proof
        unless proofType.consumeMData == goal.consumeMData do
          return .error "eq_self proof type differs from its exact goal"
        let child ← strictProofTermBody env ds expectedInner
          (mkApp2 (mkConst ``Eq.refl [level]) args[0]! args[1]!) context dependencyStack
        match child with
        | .error error => return .error error
        | .ok childBody =>
            let premiseText ← match strictProofEmit expectedInner context with
              | .ok text => pure text
              | .error _ => return .error "unsupported eq_self reflexivity premise"
            let goalText ← match strictProofEmit goal context with
              | .ok text => pure text
              | .error _ => return .error "unsupported eq_self goal"
            return .ok ("proof -\n  have strict_eq_self_premise: \"" ++ premiseText ++ "\"\n" ++
              strictIndent childBody 4 ++ "\n  show \"" ++ goalText ++
              "\" by (rule eqTrueI[OF strict_eq_self_premise])\nqed")
      if proof.isAppOfArity ``of_eq_true 2 then
        let .const head levels := proof.getAppFn
          | return .error "of_eq_true application has no exact constant head"
        unless head == ``of_eq_true && levels.isEmpty do
          return .error "of_eq_true universe instantiation is unsupported"
        unless strictOfEqTrueSignatureCertified env do
          return .error "of_eq_true declaration has an unsupported signature"
        let args := proof.getAppArgs
        let proposition := args[0]!
        unless (← Meta.inferType proposition).consumeMData == mkSort .zero do
          return .error "of_eq_true target is not a proposition"
        unless proposition.consumeMData == goal.consumeMData do
          return .error "of_eq_true proposition differs from its exact goal"
        let premiseType ← Meta.inferType args[1]!
        let expectedPremise := mkApp3 (mkConst ``Eq [Level.succ .zero])
          (mkSort .zero) proposition (mkConst ``True)
        unless premiseType.consumeMData == expectedPremise.consumeMData do
          return .error "of_eq_true premise is not the exact proposition equality"
        let premiseText ← match strictProofEmit premiseType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported of_eq_true premise"
        let child ← strictProofTermBody env ds premiseType args[1]! context dependencyStack
        match child with
        | .error error => return .error error
        | .ok body =>
            let goalText ← match strictProofEmit goal context with
              | .ok text => pure text
              | .error _ => return .error "unsupported of_eq_true target"
            return .ok ("proof -\n  have strict_of_eq_true_premise: \"" ++ premiseText ++ "\"\n" ++
              strictIndent body 4 ++ "\n  show \"" ++ goalText ++
              "\" by (rule eqTrueE[OF strict_of_eq_true_premise])\nqed")
      if proof.isAppOfArity ``Iff.intro 4 then
        let .const head levels := proof.getAppFn
          | return .error "iff introduction has no exact constant head"
        unless head == ``Iff.intro && levels.isEmpty do
          return .error "iff introduction universe instantiation is unsupported"
        unless goal.isAppOfArity ``Iff 2 do
          return .error "iff introduction has a non-equivalence goal"
        let args := proof.getAppArgs
        let goalArgs := goal.getAppArgs
        unless args[0]!.consumeMData == goalArgs[0]!.consumeMData &&
            args[1]!.consumeMData == goalArgs[1]!.consumeMData do
          return .error "iff introduction endpoints differ from its exact goal"
        let forwardType ← Meta.inferType args[2]!
        let backwardType ← Meta.inferType args[3]!
        let exactDirection (sourceType domain codomain : Expr) : Bool :=
          match sourceType.consumeMData with
          | .forallE _ sourceDomain sourceCodomain _ =>
              sourceDomain.consumeMData == domain.consumeMData &&
                sourceCodomain.consumeMData == codomain.consumeMData
          | _ => false
        unless exactDirection forwardType goalArgs[0]! goalArgs[1]! &&
            exactDirection backwardType goalArgs[1]! goalArgs[0]! do
          return .error "iff introduction directions do not have their exact source types"
        let forward ← strictProofTermBody env ds forwardType args[2]! context dependencyStack
        let backward ← strictProofTermBody env ds backwardType args[3]! context dependencyStack
        let forwardText ← match strictProofEmit forwardType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported forward iff direction"
        let backwardText ← match strictProofEmit backwardType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported backward iff direction"
        match forward, backward with
        | .ok forwardBody, .ok backwardBody =>
            let leftText ← match strictProofEmit goalArgs[0]! context with
              | .ok text => pure text
              | .error _ => return .error "unsupported left iff endpoint"
            let rightText ← match strictProofEmit goalArgs[1]! context with
              | .ok text => pure text
              | .error _ => return .error "unsupported right iff endpoint"
            return .ok ("proof (rule iffI)\n" ++
              "  assume strict_left: \"" ++ leftText ++ "\"\n" ++
              "  have strict_forward: \"" ++ forwardText ++ "\"\n" ++ strictIndent forwardBody 4 ++ "\n" ++
              "  from strict_forward strict_left show \"" ++ rightText ++ "\" by (rule mp)\n" ++
              "next\n" ++
              "  assume strict_right: \"" ++ rightText ++ "\"\n" ++
              "  have strict_backward: \"" ++ backwardText ++ "\"\n" ++ strictIndent backwardBody 4 ++ "\n" ++
              "  from strict_backward strict_right show \"" ++ leftText ++ "\" by (rule mp)\n" ++
              "qed")
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if proof.isAppOfArity ``Iff.mp 4 || proof.isAppOfArity ``Iff.mpr 4 then
        let forward := proof.isAppOfArity ``Iff.mp 4
        let name := if forward then ``Iff.mp else ``Iff.mpr
        let field := if forward then 0 else 1
        let .const head levels := proof.getAppFn
          | return .error "iff projection has no exact constant head"
        unless head == name && levels.isEmpty do
          return .error "iff projection universe instantiation is unsupported"
        unless strictIffProjectionBodyCertified env name field do
          return .error "iff projection declaration body is not the exact constructor projection"
        let args := proof.getAppArgs
        let iffType := mkApp2 (mkConst ``Iff) args[0]! args[1]!
        let premiseType ← Meta.inferType args[2]!
        unless premiseType.consumeMData == iffType.consumeMData do
          return .error "iff projection premise has different exact endpoints"
        let expectedArgumentType := if forward then args[0]! else args[1]!
        let expectedGoal := if forward then args[1]! else args[0]!
        let argumentType ← Meta.inferType args[3]!
        unless argumentType.consumeMData == expectedArgumentType.consumeMData &&
            goal.consumeMData == expectedGoal.consumeMData do
          return .error "iff projection argument or result has a different exact endpoint"
        let iffBody ← strictProofTermBody env ds iffType args[2]! context dependencyStack
        let argumentBody ← strictProofTermBody env ds expectedArgumentType args[3]! context dependencyStack
        let iffText ← match strictProofEmit iffType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported iff projection premise"
        let argumentText ← match strictProofEmit expectedArgumentType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported iff projection argument"
        let goalText ← match strictProofEmit goal context with
          | .ok text => pure text
          | .error _ => return .error "unsupported iff projection result"
        match iffBody, argumentBody with
        | .ok iffProof, .ok argumentProof =>
            let rule := if forward then "iffD1" else "iffD2"
            return .ok ("proof -\n  have strict_iff_premise: \"" ++ iffText ++ "\"\n" ++
              strictIndent iffProof 4 ++ "\n  have strict_iff_argument: \"" ++ argumentText ++ "\"\n" ++
              strictIndent argumentProof 4 ++ "\n  show \"" ++ goalText ++
              s!"\" by (rule {rule}[OF strict_iff_premise strict_iff_argument])\nqed")
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if proof.isAppOfArity ``Eq.mp 4 || proof.isAppOfArity ``Eq.mpr 4 then
        let forward := proof.isAppOfArity ``Eq.mp 4
        let name := if forward then ``Eq.mp else ``Eq.mpr
        let .const head levels := proof.getAppFn
          | return .error "equality transport has no exact constant head"
        unless head == name && levels == [Level.zero] do
          return .error "equality transport universe instantiation is unsupported"
        let args := proof.getAppArgs
        let leftSort ← Meta.inferType args[0]!
        let rightSort ← Meta.inferType args[1]!
        unless leftSort.consumeMData == mkSort .zero && rightSort.consumeMData == mkSort .zero do
          return .error "equality transport is restricted to propositions"
        let equalityType ← Meta.inferType args[2]!
        let .const equalityHead equalityLevels := equalityType.getAppFn
          | return .error "equality transport premise has no exact equality head"
        unless equalityHead == ``Eq && equalityLevels == [Level.succ .zero] do
          return .error "equality transport premise has an unsupported equality universe"
        let some (carrier, equalityLeft, equalityRight) := strictEqArgs? equalityType
          | return .error "equality transport premise is not a fully applied equality"
        unless carrier.consumeMData == mkSort .zero &&
            equalityLeft.consumeMData == args[0]!.consumeMData &&
            equalityRight.consumeMData == args[1]!.consumeMData do
          return .error "equality transport premise has different exact proposition endpoints"
        let expectedArgumentType := if forward then args[0]! else args[1]!
        let expectedGoal := if forward then args[1]! else args[0]!
        let argumentType ← Meta.inferType args[3]!
        unless argumentType.consumeMData == expectedArgumentType.consumeMData &&
            goal.consumeMData == expectedGoal.consumeMData do
          return .error "equality transport argument or result has a different exact endpoint"
        let equalityBody ← strictProofTermBody env ds equalityType args[2]! context dependencyStack
        let argumentBody ← strictProofTermBody env ds expectedArgumentType args[3]! context dependencyStack
        let equalityText ← match strictProofEmit equalityType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported proposition equality premise"
        let argumentText ← match strictProofEmit expectedArgumentType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported equality transport argument"
        let goalText ← match strictProofEmit goal context with
          | .ok text => pure text
          | .error _ => return .error "unsupported equality transport result"
        match equalityBody, argumentBody with
        | .ok equalityProof, .ok argumentProof =>
            let rule := if forward then "iffD1" else "iffD2"
            return .ok ("proof -\n  have strict_eq_premise: \"" ++ equalityText ++ "\"\n" ++
              strictIndent equalityProof 4 ++ "\n  have strict_eq_argument: \"" ++ argumentText ++ "\"\n" ++
              strictIndent argumentProof 4 ++ "\n  show \"" ++ goalText ++
              s!"\" by (rule {rule}[OF strict_eq_premise strict_eq_argument])\nqed")
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if proof.isAppOfArity ``id 2 then
        let .const name levels := proof.getAppFn
          | return .error "identity wrapper has no exact constant head"
        unless name == ``id && levels == [Level.zero] && strictIdentityBodyCertified env do
          return .error "identity wrapper failed exact declaration/application checks"
        let args := proof.getAppArgs
        let argument := args[1]!
        let argumentType ← Meta.inferType argument
        unless strictIdentityNatEqConversionAllowed argumentType args[0]! do
          return .error "identity wrapper type argument differs outside the exact closed Nat addition conversion"
        unless strictIdentityNatEqConversionAllowed args[0]! goal do
          return .error "identity wrapper goal differs outside the exact closed Nat addition conversion"
        if argumentType.consumeMData == goal.consumeMData then
          return ← strictProofTermBody env ds goal argument context dependencyStack
        unless strictIdentityNatEqConversionAllowed argumentType goal do
          return .error "identity wrapper result differs outside the exact closed Nat addition conversion"
        let argumentBody ← strictProofTermBody env ds argumentType argument context dependencyStack
        let argumentText ← match strictProofEmit argumentType context with
          | .ok text => pure text
          | .error _ => return .error "identity wrapper exact argument type has unsupported syntax"
        let goalText ← match strictProofEmit goal context with
          | .ok text => pure text
          | .error _ => return .error "identity wrapper converted goal has unsupported syntax"
        match argumentBody with
        | .error error => return .error error
        | .ok body =>
            return .ok ("proof -\n  have strict_id_source: \"" ++ argumentText ++ "\"\n" ++
              strictIndent body 4 ++ "\n  have strict_id_conversion: \"(" ++ argumentText ++
              ") = (" ++ goalText ++")\" by (simp only: One_nat_def numeral_plus_numeral add_num_simps add_Suc_right add_0_right add_0; rule refl)\n" ++
              "  show \"" ++ goalText ++
              "\" by (simp only: strict_id_conversion[symmetric]; rule strict_id_source)\nqed")
      else if proof.isConstOf ``trivial then
        unless strictTrivialApplication? env proof goal do
          return .error "trivial theorem failed exact declaration/application checks"
        return ← strictProofTermBody env ds goal (mkConst ``True.intro) context dependencyStack
      else if proof.isAppOfArity ``rfl 2 then
        let some value := strictRflApplication? env proof goal
          | return .error "rfl application has unsupported exact universe, carrier, or equality endpoints"
        let _valueText ← match ← strictTermEmit env value context with
          | .ok text => pure text
          | .error _ => return .error "unsupported reflexivity value expression"
        return .ok "by (rule refl)"
      else if proof.isAppOfArity ``Eq.refl 2 then
        let args := proof.getAppArgs
        let .const reflName reflLevels := proof.getAppFn
          | return .error "Eq.refl has an unsupported application head"
        unless reflName == ``Eq.refl && reflLevels == [Level.succ .zero] do
          return .error "Eq.refl has an unsupported exact universe"
        unless goal.isAppOfArity ``Eq 3 do
          return .error "reflexivity proof has a non-equality goal"
        let goalArgs := goal.getAppArgs
        let listNatType := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
        unless args[0]!.consumeMData == mkConst ``Nat || args[0]!.consumeMData == listNatType ||
            args[0]!.consumeMData == mkConst ``String do
          return .error "reflexivity carrier is outside exact Nat, List Nat, or String support"
        unless args[0]!.consumeMData == goalArgs[0]!.consumeMData do
          return .error "reflexivity carrier is not syntactically identical to its exact goal"
        let valueType ← Meta.inferType args[1]!
        unless ← Meta.isDefEq valueType args[0]! do
          return .error "reflexivity value differs from its carrier"
        unless args[1]!.consumeMData == goalArgs[1]!.consumeMData &&
            args[1]!.consumeMData == goalArgs[2]!.consumeMData do
          return .error "reflexivity endpoints rely on unsupported definitional reduction"
        let _valueText ← match ← strictTermEmit env args[1]! context with
          | .ok text => pure text
          | .error _ => return .error "unsupported reflexivity value expression"
        return .ok "by (rule refl)"
      if let .app fn arg := proof then
        if let .fvar functionId := fn then
          let some functionBinder := context.find? (fun binder => binder.fvarId == functionId) | return .error "application function is not an exact local premise"
          let some functionName := functionBinder.proofName | return .error "application function is a data binder"
          let functionType ← Meta.inferType fn
          let .forallE _ domain codomain _ := functionType
            | return .error "local premise application is not implication elimination"
          if codomain.hasLooseBVars then
            return .error "dependent local premise application is unsupported"
          let domainSort ← Meta.inferType domain
          let codomainSort ← Meta.inferType codomain
          unless ← Meta.isDefEq domainSort (mkSort .zero) do
            return .error "local premise application argument is not a proposition"
          unless ← Meta.isDefEq codomainSort (mkSort .zero) do
            return .error "local premise application result is not a proposition"
          let argumentType ← Meta.inferType arg
          unless ← Meta.isDefEq argumentType domain do
            return .error "local premise application argument has the wrong exact type"
          unless ← Meta.isDefEq codomain goal do
            return .error "local premise application result differs from its exact goal"
          let domainText ← match strictProofEmit domain context with
            | .ok text => pure text
            | .error _ => return .error "unsupported implication premise"
          let child ← strictProofTermBody env ds domain arg context dependencyStack
          match child with
          | .error error => return .error error
          | .ok body =>
              if let .fvar argumentId := arg then
                if let some argumentBinder := context.find? (fun binder => binder.fvarId == argumentId) then
                  if let some argumentName := argumentBinder.proofName then
                    return .ok s!"by (rule mp[OF {functionName} {argumentName}])"
              let goalText ← match strictProofEmit goal context with
                | .ok text => pure text
                | .error _ => return .error "unsupported local implication result"
              return .ok ("proof -\n  have strict_mp_premise: \"" ++ domainText ++ "\"\n" ++
                strictIndent body 4 ++ "\n  show \"" ++ goalText ++
                s!"\" by (rule mp[OF {functionName} strict_mp_premise])\nqed")
      if proof.isConstOf ``True.intro then
        unless goal.consumeMData == mkConst ``True do
          return .error "True introduction requires unsupported definitional conversion"
        return .ok "by (rule TrueI)"
      if proof.isAppOfArity ``And.intro 4 then
        unless goal.isAppOfArity ``And 2 do
          return .error "conjunction introduction has a non-conjunction goal"
        let args := proof.getAppArgs
        let goalArgs := goal.getAppArgs
        unless ← Meta.isDefEq args[0]! goalArgs[0]! do
          return .error "conjunction left parameter differs from its exact goal"
        unless ← Meta.isDefEq args[1]! goalArgs[1]! do
          return .error "conjunction right parameter differs from its exact goal"
        let leftType := goalArgs[0]!
        let rightType := goalArgs[1]!
        let left ← strictProofTermBody env ds leftType args[2]! context dependencyStack
        let right ← strictProofTermBody env ds rightType args[3]! context dependencyStack
        let leftText ← match strictProofEmit leftType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported-conjunction-goal"
        let rightText ← match strictProofEmit rightType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported-conjunction-goal"
        match left, right with
        | .ok leftProof, .ok rightProof =>
            return .ok ("proof (rule conjI)\n" ++ strictGoalProof leftText leftProof ++ "\nnext\n" ++
              strictGoalProof rightText rightProof ++ "\nqed")
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if proof.isAppOfArity ``Or.inl 3 || proof.isAppOfArity ``Or.inr 3 then
        unless goal.isAppOfArity ``Or 2 do
          return .error "disjunction introduction has a non-disjunction goal"
        let args := proof.getAppArgs
        let leftInjection := proof.isAppOfArity ``Or.inl 3
        let goalArgs := goal.getAppArgs
        unless ← Meta.isDefEq args[0]! goalArgs[0]! do
          return .error "disjunction left parameter differs from its exact goal"
        unless ← Meta.isDefEq args[1]! goalArgs[1]! do
          return .error "disjunction right parameter differs from its exact goal"
        let childType := if leftInjection then goalArgs[0]! else goalArgs[1]!
        let child ← strictProofTermBody env ds childType args[2]! context dependencyStack
        let childText ← match strictProofEmit childType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported-disjunction-goal"
        match child with
        | .error error => return .error error
        | .ok body =>
            let rule := if leftInjection then "disjI1" else "disjI2"
            return .ok (s!"proof (rule {rule})\n" ++ strictGoalProof childText body ++ "\nqed")
      if proof.isAppOfArity ``Exists.intro 4 then
        unless goal.isAppOfArity ``Exists 2 do
          return .error "existential introduction has a non-existential goal"
        let args := proof.getAppArgs
        let goalArgs := goal.getAppArgs
        unless ← Meta.isDefEq args[0]! goalArgs[0]! do
          return .error "existential carrier differs from its exact goal"
        unless ← Meta.isDefEq args[1]! goalArgs[1]! do
          return .error "existential predicate differs from its exact goal"
        let witnessType ← Meta.inferType args[2]!
        unless ← Meta.isDefEq witnessType args[0]! do
          return .error "existential witness type differs from its exact carrier"
        let witness ← match ← strictTermEmit env args[2]! context with
          | .ok text => pure text
          | .error error => return .error s!"unsupported existential witness: {error}"
        let childType := mkApp goalArgs[1]! args[2]!
        let child ← strictProofTermBody env ds childType args[3]! context dependencyStack
        let childText ← match strictProofEmit childType context with
          | .ok text => pure text
          | .error _ => return .error "unsupported-existential-goal"
        match child with
        | .error error => return .error error
        | .ok body =>
            return .ok (s!"proof (rule exI[where x = ‹{witness}›])\n" ++ strictGoalProof childText body ++ "\nqed")
      if proof.isAppOfArity ``False.elim 2 then
        let args := proof.getAppArgs
        unless ← Meta.isDefEq args[0]! goal do
          return .error "False elimination target differs from its exact goal"
        let child ← strictProofTermBody env ds (mkConst ``False) args[1]! context dependencyStack
        match child with
        | .error error => return .error error
        | .ok body =>
            return .ok ("proof (rule FalseE)\n" ++ strictGoalProof "False" body ++ "\nqed")
      if proof.isAppOfArity ``And.left 3 || proof.isAppOfArity ``And.right 3 then
        let args := proof.getAppArgs
        let .fvar id := args[2]! | return .error "conjunction elimination requires an exact local proof reference"
        let some binder := context.find? (fun binder => binder.fvarId == id) | return .error "conjunction elimination references an unknown proof"
        let some name := binder.proofName | return .error "conjunction elimination references a data binder"
        let inputType ← Meta.inferType args[2]!
        unless inputType.isAppOfArity ``And 2 do
          return .error "conjunction elimination input is not an exact And premise"
        unless ← Meta.isDefEq args[0]! inputType.appFn!.appArg! do
          return .error "conjunction elimination left premise differs from its exact input"
        unless ← Meta.isDefEq args[1]! inputType.appArg! do
          return .error "conjunction elimination right premise differs from its exact input"
        let rule := if proof.isAppOfArity ``And.left 3 then "conjunct1" else "conjunct2"
        return .ok s!"by (rule {rule}[OF {name}])"
      return .error s!"unsupported proof-term node: {proof.getAppFn}"

def strictProofTermScript? (env : Environment) (ds : DataEnv) (type proof : Expr) : MetaM (Except String String) := do
  if type.hasMVar || proof.hasMVar then return .error "source-proof-contains-metavariable"
  let actualType ← Meta.inferType proof
  unless ← Meta.isDefEq actualType type do
    return .error "source proof term does not have the exact declaration type"
  try
    strictProofTermBody env ds type proof #[]
  catch _ =>
    return .error "proof-term-inspection-failed"

private partial def strictProofGoalText (type : Expr) (context : Array StrictProofBinder)
    (arrayAsDistinct : Bool := false) : MetaM (Except String String) := do
  match type with
  | .forallE name domain codomain binderInfo => do
      let domainSort ← Meta.inferType domain
      let isProof ← Meta.isDefEq domainSort (mkSort .zero)
      let proofName? := if isProof then some s!"H{(context.filter (·.proofName.isSome)).size}" else none
      let valueName := proofName?.getD s!"x{(context.filter (·.proofName.isNone)).size}"
      let arrayNatType := mkApp (mkConst ``Array [Level.zero]) (mkConst ``Nat)
      let domainText ← if isProof then
          match strictProofEmit domain context with
          | .ok text => pure text
          | .error _ => return .error "unsupported-proof-binder-type"
        else if arrayAsDistinct && domain.consumeMData == arrayNatType then
          pure "strict_cert_array"
        else
          match ty domain with
          | .ok text => pure text
          | .error _ => return .error "unsupported-data-binder-type"
      Meta.withLocalDecl name binderInfo domain fun fvar => do
        let binder : StrictProofBinder := {
          fvarId := fvar.fvarId!
          valueName := if isProof then "()" else valueName
          proofName := proofName?
        }
        let child ← strictProofGoalText (codomain.instantiate1 fvar) (context.push binder) arrayAsDistinct
        match child with
        | .error error => return .error error
        | .ok childText =>
            if isProof then
              return .ok s!"({domainText} \\<longrightarrow> {childText})"
            else
              return .ok s!"(\\<forall>{valueName}::{domainText}. {childText})"
  | _ =>
      match strictProofEmit type context with
      | .ok text => pure (.ok text)
      | .error _ => pure (.error "unsupported-strict-goal-type")

private def strictProofTermTranslation? (env : Environment) (ds : DataEnv)
    (type proof : Expr) : MetaM (Except String (String × String)) := do
  match ← strictProofGoalText type #[] with
  | .error error => return .error error
  | .ok goalText =>
      match ← strictProofTermScript? env ds type proof with
      | .error error => return .error error
      | .ok proofText => return .ok (goalText, proofText)

/-! A deliberately small source-term certificate fragment.  It accepts only
   proposition parameters, implication premises, and exact references to
   those premises.  The Isabelle side checks this term and derives the
   emitted theorem from the checker soundness theorem. -/
private inductive StrictCertListTerm where
  | variable (index : Nat)
  deriving Inhabited, Repr, BEq

private inductive StrictCertArrayTerm where
  | variable (index : Nat)
  deriving Inhabited, Repr, BEq

/- String certificate terms have their own syntax.  The scalar sequence is
   payload inside this datatype; it is never a List Nat source carrier. -/
private inductive StrictCertStringTerm where
  | literal (scalars : Array Nat)
  deriving Inhabited, Repr, BEq

private inductive StrictCertBoolTerm where
  | variable (index : Nat)
  | literal (value : Bool)
  deriving Inhabited, Repr, BEq

private inductive StrictCertFormula where
  | atom (index : Nat)
  | true
  | false
  | natEq (left right : StrictCertNatTerm)
  | boolEq (left right : StrictCertBoolTerm)
  | listEq (left right : StrictCertListTerm)
  | arrayEq (left right : StrictCertArrayTerm)
  | stringEq (left right : StrictCertStringTerm)
  | propEq (left right : StrictCertFormula)
  | propEqTrue (proposition : StrictCertFormula)
  | imp (left right : StrictCertFormula)
  | and (left right : StrictCertFormula)
  | or (left right : StrictCertFormula)
  | iff (left right : StrictCertFormula)
  deriving Inhabited, Repr, BEq

private inductive StrictCertProof where
  | hyp (index : Nat)
  | trueIntro
  | trivial
  | rflNatRefl (term : StrictCertNatTerm)
  | boolRefl (term : StrictCertBoolTerm)
  | listRefl (term : StrictCertListTerm)
  | listEqRefl (term : StrictCertListTerm)
  | arrayRefl (term : StrictCertArrayTerm)
  | arrayEqRefl (term : StrictCertArrayTerm)
  | stringRefl (term : StrictCertStringTerm)
  | stringRfl (term : StrictCertStringTerm)
  | dependency (name : Name) (argumentProofs : Array StrictCertProof)
      (proof : StrictCertProof)
  | falseElim (target : StrictCertFormula) (proof : StrictCertProof)
  | id (proof : StrictCertProof)
  | natRefl (term : StrictCertNatTerm)
  | natSuccCongr (proof : StrictCertProof)
  | natSymm (left right : StrictCertNatTerm) (proof : StrictCertProof)
  | natTrans (left middle right : StrictCertNatTerm) (leftProof rightProof : StrictCertProof)
  | propMpr (left right : StrictCertFormula) (equalityProof argumentProof : StrictCertProof)
  | propMp (left right : StrictCertFormula) (equalityProof argumentProof : StrictCertProof)
  | eqSelf (proof : StrictCertProof)
  | ofEqTrue (proof : StrictCertProof)
  | lam (body : StrictCertProof)
  | app (domain : StrictCertFormula) (function argument : StrictCertProof)
  | andIntro (left right : StrictCertProof)
  | andLeft (left right : StrictCertFormula) (proof : StrictCertProof)
  | andRight (left right : StrictCertFormula) (proof : StrictCertProof)
  | orLeft (left right : StrictCertFormula) (proof : StrictCertProof)
  | orRight (left right : StrictCertFormula) (proof : StrictCertProof)
  | iffIntro (left right : StrictCertFormula) (forward backward : StrictCertProof)
  deriving Inhabited, Repr

private structure StrictCertData where
  formula : StrictCertFormula
  proof : StrictCertProof
  dataNames : Array String
  propNames : Array String
  natNames : Array String
  listNames : Array String
  arrayNames : Array String
  boolNames : Array String
  deriving Inhabited, Repr

private partial def strictCertDependencies : StrictCertProof → Array Name
  | .trivial => #[``trivial]
  | .rflNatRefl _ => #[``rfl]
  | .listRefl _ => #[``rfl]
  | .listEqRefl _ => #[]
  | .arrayRefl _ => #[``rfl]
  | .arrayEqRefl _ => #[]
  | .stringRefl _ => #[]
  | .stringRfl _ => #[``rfl]
  | .boolRefl _ => #[]
  | .eqSelf proof => strictCertDependencies proof ++ #[``eq_self, ``eq_true, ``propext, ``trivial]
  | .ofEqTrue proof => strictCertDependencies proof ++ #[``of_eq_true, ``Eq.symm, ``trivial]
  | .dependency name argumentProofs proof =>
      #[name] ++ argumentProofs.flatMap strictCertDependencies ++ strictCertDependencies proof
  | .falseElim _ proof => strictCertDependencies proof
  | .id proof => #[``id] ++ strictCertDependencies proof
  | .natSuccCongr proof => #[``congrArg] ++ strictCertDependencies proof
  | .lam body => strictCertDependencies body
  | .app _ function argument => strictCertDependencies function ++ strictCertDependencies argument
  | .andIntro left right => strictCertDependencies left ++ strictCertDependencies right
  | .andLeft _ _ proof => strictCertDependencies proof
  | .andRight _ _ proof => strictCertDependencies proof
  | .orLeft _ _ proof => strictCertDependencies proof
  | .orRight _ _ proof => strictCertDependencies proof
  | .iffIntro _ _ forward backward => strictCertDependencies forward ++ strictCertDependencies backward
  | .natSymm _ _ proof => #[``Eq.symm, ``rfl] ++ strictCertDependencies proof
  | .natTrans _ _ _ leftProof rightProof => #[``Eq.trans] ++
      strictCertDependencies leftProof ++ strictCertDependencies rightProof
  | .propMp _ _ equalityProof argumentProof =>
      #[``Eq.mp] ++ strictCertDependencies equalityProof ++ strictCertDependencies argumentProof
  | .propMpr _ _ equalityProof argumentProof =>
      #[``Eq.mpr] ++ strictCertDependencies equalityProof ++ strictCertDependencies argumentProof
  | .hyp _ | .trueIntro | .natRefl _ => #[]

private def strictCertRecoveredDependencyEvidence (env : Environment)
    (sourceEnv? : Option Environment) (name : Name) : Option Json := do
  if name == ``propext then
    let some (.axiomInfo declaration) := env.find? name | failure
    guard (strictPropextSignatureCertified env)
    return Json.mkObj [
      ("name", Json.str name.toString), ("kind", Json.str "axiom"),
      ("levelParams", Json.arr (declaration.levelParams.toArray.map fun param => Json.str param.toString)),
      ("type", strictCertExprJson declaration.type.consumeMData)]
  guard (name == ``Eq.symm || name == ``Eq.trans || name == ``rfl)
  let sourceEnv ← sourceEnv?
  let some (.axiomInfo publicDecl) := env.find? name | failure
  let sourceInfo ← sourceEnv.find? name
  -- `Declaration.all` is a mutual group, not an axiom/dependency list.
  -- `Declaration.all` is a mutual group, not an axiom/dependency list.
  let (sourceKind, levelParams, type, value, sourceDeclarationGroup) ← match sourceInfo with
    | .thmInfo declaration => pure ("theorem", declaration.levelParams, declaration.type, declaration.value,
        declaration.all.map Name.toString)
    | .defnInfo declaration => pure ("definition", declaration.levelParams, declaration.type, declaration.value, [])
    | _ => failure
  guard (publicDecl.levelParams == levelParams && publicDecl.type.consumeMData == type.consumeMData)
  let some visibleModuleIdx := env.getModuleIdxFor? name | failure
  let some sourceModuleIdx := sourceEnv.getModuleIdxFor? name | failure
  let some visibleOrigin := env.header.moduleNames[visibleModuleIdx]? | failure
  let some sourceOrigin := sourceEnv.header.moduleNames[sourceModuleIdx]? | failure
  guard (visibleOrigin == `Init.Prelude && sourceOrigin == visibleOrigin)
  return Json.mkObj [
    ("name", Json.str name.toString), ("kind", Json.str "recovered"),
    ("sourceKind", Json.str sourceKind),
    ("sourceDeclarationGroup", toJson sourceDeclarationGroup),
    ("levelParams", Json.arr (levelParams.toArray.map fun param => Json.str param.toString)),
    ("type", strictCertExprJson type.consumeMData),
    ("value", strictCertExprJson value.consumeMData),
    ("publicKind", Json.str "axiom"),
    ("publicLevelParams", Json.arr (publicDecl.levelParams.toArray.map fun param => Json.str param.toString)),
    ("publicType", strictCertExprJson publicDecl.type.consumeMData),
    ("visibleOrigin", Json.str visibleOrigin.toString),
    ("sourceOrigin", Json.str sourceOrigin.toString),
    ("visibleModuleIndex", toJson visibleModuleIdx.toNat),
    ("sourceModuleIndex", toJson sourceModuleIdx.toNat),
    ("sourceImportMode", Json.str "OLeanLevel.private"),
    ("sourceVersion", Json.str "leanprover/lean4:v4.37.1")]

private def strictCertDependencyEvidence (env : Environment) (sourceEnv? : Option Environment)
    (name : Name) : Option Json := do
  let info ← env.find? name
  match info with
  | .thmInfo declaration =>
      return Json.mkObj [
        ("name", Json.str name.toString), ("kind", Json.str "theorem"),
        ("levelParams", Json.arr (declaration.levelParams.toArray.map fun param => Json.str param.toString)),
        ("type", strictCertExprJson declaration.type.consumeMData),
        ("value", strictCertExprJson declaration.value.consumeMData)]
  | .defnInfo declaration =>
      return Json.mkObj [
        ("name", Json.str name.toString), ("kind", Json.str "definition"),
        ("levelParams", Json.arr (declaration.levelParams.toArray.map fun param => Json.str param.toString)),
        ("type", strictCertExprJson declaration.type.consumeMData),
        ("value", strictCertExprJson declaration.value.consumeMData)]
  | .axiomInfo _ => strictCertRecoveredDependencyEvidence env sourceEnv? name
  | _ => none

private def strictCertDependencyExpressions (env : Environment) (sourceEnv? : Option Environment)
    (name : Name) : Array Expr :=
  let declaration? := match env.find? name with
    | some (.thmInfo declaration) => some (declaration.type, declaration.value)
    | some (.defnInfo declaration) => some (declaration.type, declaration.value)
    | some (.axiomInfo _) => do
        let sourceEnv ← sourceEnv?
        match sourceEnv.find? name with
        | some (.thmInfo declaration) => some (declaration.type, declaration.value)
        | some (.defnInfo declaration) => some (declaration.type, declaration.value)
        | _ => none
    | _ => none
  match declaration? with
  | some (type, value) => #[type, value]
  | none => #[]

private def strictCertDependencyClosure (env : Environment) (sourceEnv? : Option Environment)
    (roots : Array Name) : Array Name := Id.run do
  let mut pending := roots
  let mut seen : Array Name := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if !seen.contains name then
      seen := seen.push name
      for expression in strictCertDependencyExpressions env sourceEnv? name do
        for dependency in expression.getUsedConstants do
          if !seen.contains dependency then pending := pending.push dependency
  return seen

private def strictCertDependenciesJsonField (env : Environment) (sourceEnv? : Option Environment)
    (proof : StrictCertProof) (extraNames : Array Name := #[]) : String := Id.run do
  let proofNames := strictCertDependencyClosure env sourceEnv? (strictCertDependencies proof)
  -- The Nat.add implementation chain is validated as one exact source unit by
  -- strictNatAddInstanceCertified and the independent raw-expression checker.
  -- Do not turn implementation-internal recursor constants into new axioms.
  let allNames := proofNames ++ extraNames
  let hasSymmDefinition := allNames.contains ``Eq.symm &&
    match (sourceEnv?.getD env).find? ``Eq.symm with
    | some (.thmInfo declaration) => declaration.value.getUsedConstants.contains ``rfl
    | _ => false
  let allNames := if hasSymmDefinition then allNames.push ``rfl else allNames
  let mut seen : Array Name := #[]
  for name in allNames do
    if !seen.contains name then seen := seen.push name
  let names := seen.mergeSort fun left right => left.toString < right.toString
  let evidence := names.filterMap (strictCertDependencyEvidence env sourceEnv?)
  return strictJsonString (Json.arr evidence).compress

private def strictPreludeBodyAvailable (env sourceEnv : Environment) (name : Name) : Bool := Id.run do
  let sourceDeclaration? := match sourceEnv.find? name with
    | some (.thmInfo declaration) => some (declaration.levelParams, declaration.type, some declaration.value)
    | some (.defnInfo declaration) => some (declaration.levelParams, declaration.type, some declaration.value)
    | _ => none
  let some (sourceLevelParams, sourceType, sourceValue?) := sourceDeclaration? | return false
  let visibleDeclarationMatches : Bool := match env.find? name with
    | some (.axiomInfo publicDecl) =>
        publicDecl.levelParams == sourceLevelParams &&
          publicDecl.type.consumeMData == sourceType.consumeMData
    | some (.thmInfo publicDecl) =>
        publicDecl.levelParams == sourceLevelParams &&
          publicDecl.type.consumeMData == sourceType.consumeMData &&
          (match sourceValue? with
          | some sourceValue => sourceValue.consumeMData == publicDecl.value.consumeMData
          | none => false)
    | some (.defnInfo publicDecl) =>
        publicDecl.levelParams == sourceLevelParams &&
          publicDecl.type.consumeMData == sourceType.consumeMData &&
          (match sourceValue? with
          | some sourceValue => sourceValue.consumeMData == publicDecl.value.consumeMData
          | none => false)
    | _ => false
  unless visibleDeclarationMatches do return false
  let some visibleModuleIdx := env.getModuleIdxFor? name | return false
  let some sourceModuleIdx := sourceEnv.getModuleIdxFor? name | return false
  let some visibleOrigin := env.header.moduleNames[visibleModuleIdx]? | return false
  let some sourceOrigin := sourceEnv.header.moduleNames[sourceModuleIdx]? | return false
  let expectedOrigin := if name == ``Eq.mpr || name == ``Eq.mp then `Init.Core else `Init.Prelude
  return visibleOrigin == expectedOrigin && sourceOrigin == visibleOrigin

private def strictProofHasVisibleEqBodies (env : Environment) (sourceEnv? : Option Environment)
    (proof : Expr) : Bool := Id.run do
  let constants := proof.getUsedConstants
  for name in #[``Eq.symm, ``Eq.trans, ``Eq.mp, ``Eq.mpr, ``rfl] do
    if constants.contains name then
      let some sourceEnv := sourceEnv? | return false
      unless strictPreludeBodyAvailable env sourceEnv name do return false
  return true

private def strictDependencyNamesHaveVisibleEqBodies (env : Environment)
    (sourceEnv? : Option Environment) (names : Array Name) : Bool := Id.run do
  for name in #[``Eq.symm, ``Eq.trans, ``Eq.mp, ``Eq.mpr, ``rfl] do
    if names.contains name then
      let some sourceEnv := sourceEnv? | return false
      unless strictPreludeBodyAvailable env sourceEnv name do return false
  return true

private def strictConstExact (expression : Expr) (name : Name)
    (levels : List Level := []) : Bool :=
  match expression with
  | .const actual actualLevels => actual == name && actualLevels == levels
  | _ => false

private def strictNatAddInstanceCertified (env : Environment) (instanceExpr : Expr) : Bool := Id.run do
  let .app (.app (.const instanceHead instanceLevels) carrier) dictionary := instanceExpr.consumeMData
    | return false
  unless instanceHead == ``instHAdd && instanceLevels == [Level.zero] &&
      carrier.consumeMData == mkConst ``Nat && strictConstExact dictionary ``instAddNat do
    return false
  let some (.defnInfo addInstance) := env.find? ``instAddNat | return false
  let expectedType := mkApp (mkConst ``Add [Level.zero]) (mkConst ``Nat)
  unless addInstance.type.consumeMData == expectedType do return false
  let addArgs := addInstance.value.consumeMData.getAppArgs
  let addHead := addInstance.value.consumeMData.getAppFn
  unless strictConstExact addHead ``Add.mk [Level.zero] && addArgs.size == 2 &&
      addArgs[0]!.consumeMData == mkConst ``Nat && strictConstExact addArgs[1]! ``Nat.add do
    return false
  let some (.defnInfo natAdd) := env.find? ``Nat.add | return false
  let some (.defnInfo natAddStep) := env.find? ``Nat.add._f | return false
  let some (.defnInfo natAddMatch) := env.find? ``Nat.add.match_1 | return false
  let natType := mkConst ``Nat
  let .forallE _ firstDomain secondBinder _ := natAdd.type.consumeMData | return false
  let .forallE _ secondDomain resultType _ := secondBinder.consumeMData | return false
  unless firstDomain.consumeMData == natType && secondDomain.consumeMData == natType &&
      resultType.consumeMData == natType do
    return false
  let .lam _ valueDomain valueBody _ := natAdd.value.consumeMData | return false
  let .lam _ secondValueDomain addBody _ := valueBody | return false
  unless valueDomain.consumeMData == natType && secondValueDomain.consumeMData == natType do
    return false
  let addHead := addBody.getAppFn
  let addArgs := addBody.getAppArgs
  unless strictConstExact addHead ``Nat.brecOn [Level.succ .zero] && addArgs.size == 4 &&
      addArgs[1]!.isBVar && addArgs[1]!.bvarIdx! == 0 &&
      strictConstExact addArgs[2]! ``Nat.add._f && addArgs[3]!.isBVar && addArgs[3]!.bvarIdx! == 1 do
    return false
  let .lam _ motiveDomain motiveBody _ := addArgs[0]! | return false
  let .forallE _ motiveArgDomain motiveResult _ := motiveBody.consumeMData | return false
  unless motiveDomain.consumeMData == natType && motiveArgDomain.consumeMData == natType &&
      motiveResult.consumeMData == natType do
    return false
  let .forallE _ stepNatDomain stepRest _ := natAddStep.type.consumeMData | return false
  let .forallE _ stepRecDomain stepFinal _ := stepRest.consumeMData | return false
  let .forallE _ stepArgDomain stepResult _ := stepFinal.consumeMData | return false
  unless stepNatDomain.consumeMData == natType && stepArgDomain.consumeMData == natType &&
      stepResult.consumeMData == natType && stepRecDomain.getAppFn.isConstOf ``Nat.below &&
      natAddStep.value.consumeMData.getUsedConstants.contains ``Nat.add.match_1 &&
      !natAddStep.value.hasMVar && !natAddMatch.value.hasMVar do
    return false
  return true

private def strictCertClosedNatValue : StrictCertNatTerm → Option Nat
  | .zero => some 0
  | .ofNat value | .literal value => some value
  | .succ term => (strictCertClosedNatValue term).map Nat.succ
  | .variable _ => none

private partial def strictCertNatTerm? (context : Array StrictProofBinder)
    (expression : Expr) : MetaM (Except String StrictCertNatTerm) := do
  let actualType ← Meta.inferType expression
  unless actualType.consumeMData == mkConst ``Nat do
    return .error "natural certificate term does not have the exact Nat type"
  match expression.consumeMData with
  | .letE _ domain value body _ =>
      unless domain.consumeMData == mkConst ``Nat do
        return .error "natural let binder does not have the exact Nat domain"
      match ← strictCertNatTerm? context value with
      | .error error => return .error error
      | .ok _ => strictCertNatTerm? context (body.instantiate1 value)
  | .fvar id =>
      match context.findIdx? (fun binder => binder.fvarId == id) with
      | none => return .error "natural variable is outside its exact binder context"
      | some index =>
          let some binder := context[index]? | return .error "missing natural binder"
          if let some value := binder.natValue then
            return .ok value
          if let some value := binder.letValue then
            return ← strictCertNatTerm? context value
          if binder.proofName.isSome then
            return .error "proof binder used as a natural variable"
          let mut natIndex := 0
          for prior in context.extract 0 (index + 1) do
            if prior.proofName.isNone && prior.letValue.isNone && prior.natValue.isNone then
              let priorType ← Meta.inferType (mkFVar prior.fvarId)
              if priorType.consumeMData == mkConst ``Nat then natIndex := natIndex + 1
          unless natIndex > 0 do
            return .error "natural variable has no typed data slot"
          return .ok (.variable (natIndex - 1))
  | .lit (.natVal value) => return .ok (.literal value)
  | .const ``Nat.zero [] => return .ok .zero
  | expression =>
      let head := expression.getAppFn
      let args := expression.getAppArgs
      if strictConstExact head ``Nat.succ && args.size == 1 then
        match ← strictCertNatTerm? context args[0]! with
        | .ok term => return .ok (.succ term)
        | .error error => return .error error
      if strictConstExact head ``HAdd.hAdd [Level.zero, Level.zero, Level.zero] && args.size == 6 then
        unless args[0]!.consumeMData == mkConst ``Nat && args[1]!.consumeMData == mkConst ``Nat &&
            args[2]!.consumeMData == mkConst ``Nat do
          return .error "Nat addition has non-Nat carrier parameters"
        unless strictNatAddInstanceCertified (← getEnv) args[3]! do
          return .error "Nat addition does not use the exact standard instAddNat definition"
        let leftType ← Meta.inferType args[4]!
        let rightType ← Meta.inferType args[5]!
        unless leftType.consumeMData == mkConst ``Nat && rightType.consumeMData == mkConst ``Nat do
          return .error "Nat addition operand is not exactly Nat"
        let leftTerm ← match ← strictCertNatTerm? context args[4]! with
          | .ok term => pure term
          | .error error => return .error error
        let rightTerm ← match ← strictCertNatTerm? context args[5]! with
          | .ok term => pure term
          | .error error => return .error error
        if rightTerm == .ofNat 1 then
          if let .variable _ := leftTerm then
            return .ok (.succ leftTerm)
        let some leftValue := strictCertClosedNatValue leftTerm
          | return .error "Nat addition left operand is not closed"
        let some rightValue := strictCertClosedNatValue rightTerm
          | return .error "Nat addition right operand is not closed"
        return .ok (.ofNat (leftValue + rightValue))
      if strictConstExact head ``OfNat.ofNat [Level.zero] && args.size == 3 &&
          args[1]!.rawNatLit?.isSome then
        let numeral := args[1]!
        let canonical := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Nat) numeral
          (mkApp (mkConst ``instOfNatNat) numeral)
        if expression.consumeMData == canonical then
          return .ok (.ofNat (numeral.rawNatLit?.getD 0))
      return .error "natural term is outside the exact literal/successor/OfNat fragment"

private def strictCertNatListType? (type : Expr) : Bool :=
  type.consumeMData == mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)

private def strictCertNatArrayType? (type : Expr) : Bool :=
  type.consumeMData == mkApp (mkConst ``Array [Level.zero]) (mkConst ``Nat)

private partial def strictCertLeadingDataBinderCount (expression : Expr) : Nat :=
  match expression.consumeMData with
  | .letE _ _ _ body _ => strictCertLeadingDataBinderCount body
  | .forallE _ domain body _ =>
      let domain := domain.consumeMData
      if domain == mkSort .zero || domain == mkConst ``Nat || domain == mkConst ``Bool ||
          strictCertNatListType? domain || strictCertNatArrayType? domain then
        1 + strictCertLeadingDataBinderCount body
      else 0
  | _ => 0

private partial def strictCertListTerm? (context : Array StrictProofBinder)
    (expression : Expr) : MetaM (Except String StrictCertListTerm) := do
  let expectedType := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let actualType ← Meta.inferType expression
  unless actualType.consumeMData == expectedType do
    return .error "list certificate term does not have the exact List Nat type"
  let .fvar id := expression.consumeMData
    | return .error "List Nat term is outside the exact local-variable fragment"
  match context.findIdx? (fun binder => binder.fvarId == id) with
  | none => return .error "List Nat variable is outside its exact binder context"
  | some index =>
      let some binder := context[index]? | return .error "missing List Nat binder"
      if let some value := binder.letValue then
        return ← strictCertListTerm? context value
      if binder.proofName.isSome then
        return .error "proof binder used as a List Nat variable"
      let mut listIndex := 0
      for prior in context.extract 0 (index + 1) do
        if prior.proofName.isNone && prior.letValue.isNone && prior.natValue.isNone then
          let priorType ← Meta.inferType (mkFVar prior.fvarId)
          if strictCertNatListType? priorType then listIndex := listIndex + 1
      unless listIndex > 0 do
        return .error "List Nat variable has no typed data slot"
      return .ok (.variable (listIndex - 1))

private partial def strictCertArrayTerm? (context : Array StrictProofBinder)
    (expression : Expr) : MetaM (Except String StrictCertArrayTerm) := do
  let expectedType := mkApp (mkConst ``Array [Level.zero]) (mkConst ``Nat)
  let actualType ← Meta.inferType expression
  unless actualType.consumeMData == expectedType do
    return .error "array certificate term does not have the exact Array Nat type"
  let .fvar id := expression.consumeMData
    | return .error "Array Nat term is outside the exact local-variable fragment"
  match context.findIdx? (fun binder => binder.fvarId == id) with
  | none => return .error "Array Nat variable is outside its exact binder context"
  | some index =>
      let some binder := context[index]? | return .error "missing Array Nat binder"
      if let some value := binder.letValue then
        return ← strictCertArrayTerm? context value
      if binder.proofName.isSome then
        return .error "proof binder used as an Array Nat variable"
      let mut arrayIndex := 0
      for prior in context.extract 0 (index + 1) do
        if prior.proofName.isNone && prior.letValue.isNone && prior.natValue.isNone then
          let priorType ← Meta.inferType (mkFVar prior.fvarId)
          if strictCertNatArrayType? priorType then arrayIndex := arrayIndex + 1
      unless arrayIndex > 0 do
        return .error "Array Nat variable has no typed data slot"
      return .ok (.variable (arrayIndex - 1))

private def strictCertStringTerm? (expression : Expr) : MetaM (Except String StrictCertStringTerm) := do
  let actualType ← Meta.inferType expression
  unless actualType.consumeMData == mkConst ``String do
    return .error "String certificate term does not have the exact String type"
  match expression.consumeMData with
  | .lit (.strVal value) =>
      return .ok (.literal (value.toList.toArray.map Char.toNat))
  | _ => return .error "String certificate term is outside the exact raw literal fragment"

private partial def strictCertBoolTerm? (context : Array StrictProofBinder)
    (expression : Expr) : MetaM (Except String StrictCertBoolTerm) := do
  let actualType ← Meta.inferType expression
  unless actualType.consumeMData == mkConst ``Bool do
    return .error "Bool certificate term does not have the exact Bool type"
  match expression.consumeMData with
  | .const ``Bool.true [] => return .ok (.literal true)
  | .const ``Bool.false [] => return .ok (.literal false)
  | .const name _ =>
      if name == ``Bool.true || name == ``Bool.false then
        return .error "Bool literal has an unsupported universe shape"
      else
        return .error "Bool term is outside the exact variable/true/false fragment"
  | .fvar id =>
      match context.findIdx? (fun binder => binder.fvarId == id) with
      | none => return .error "Bool variable is outside its exact binder context"
      | some index =>
          let some binder := context[index]? | return .error "missing Bool binder"
          if let some value := binder.letValue then
            return ← strictCertBoolTerm? context value
          if binder.proofName.isSome then
            return .error "proof binder used as a Bool variable"
          let mut boolIndex := 0
          for prior in context.extract 0 (index + 1) do
            if prior.proofName.isNone && prior.letValue.isNone && prior.natValue.isNone then
              let priorType ← Meta.inferType (mkFVar prior.fvarId)
              if priorType.consumeMData == mkConst ``Bool then boolIndex := boolIndex + 1
          unless boolIndex > 0 do
            return .error "Bool variable has no typed data slot"
          return .ok (.variable (boolIndex - 1))
  | _ => return .error "Bool term is outside the exact variable/true/false fragment"

private partial def strictCertFormula? (context : Array StrictProofBinder)
    (expression : Expr) : MetaM (Except String StrictCertFormula) := do
  match expression.consumeMData with
  | .letE _ domain value body _ => do
      if domain.consumeMData == mkSort .zero then
        match ← strictCertFormula? context value with
        | .error error => return .error error
        | .ok _ => strictCertFormula? context (body.instantiate1 value)
      else if domain.consumeMData == mkConst ``Nat then
        match ← strictCertNatTerm? context value with
        | .error error => return .error error
        | .ok _ => strictCertFormula? context (body.instantiate1 value)
      else if domain.consumeMData == mkConst ``Bool then
        match ← strictCertBoolTerm? context value with
        | .error error => return .error error
        | .ok _ => strictCertFormula? context (body.instantiate1 value)
      else if strictCertNatListType? domain then
        match ← strictCertListTerm? context value with
        | .error error => return .error error
        | .ok _ => strictCertFormula? context (body.instantiate1 value)
      else if strictCertNatArrayType? domain then
        match ← strictCertArrayTerm? context value with
        | .error error => return .error error
        | .ok _ => strictCertFormula? context (body.instantiate1 value)
      else if domain.consumeMData == mkConst ``String then
        match ← strictCertStringTerm? value with
        | .error error => return .error error
        | .ok _ => strictCertFormula? context (body.instantiate1 value)
      else
        return .error "let certificate binder is outside the exact supported carrier fragment"
  | .const name levels =>
      if name == ``True && levels.isEmpty then return .ok .true
      if name == ``False && levels.isEmpty then return .ok .false
      return .error "proposition constant has unsupported universe arguments"
  | .fvar id =>
      match context.findIdx? (fun binder => binder.fvarId == id) with
      | some index =>
          let some binder := context[index]? | return .error "missing proposition binder"
          if let some value := binder.letValue then
            return ← strictCertFormula? context value
          if binder.proofName.isSome then
            return .error "proof assumption used as a proposition atom"
          let actualType ← Meta.inferType expression
          unless actualType.consumeMData == mkSort .zero do
            return .error "non-proposition data used as a proposition atom"
          let mut atomCount := 0
          for prior in context.extract 0 (index + 1) do
            if prior.proofName.isNone && prior.letValue.isNone && prior.natValue.isNone then
              let priorType ← Meta.inferType (mkFVar prior.fvarId)
              if priorType.consumeMData == mkSort .zero then atomCount := atomCount + 1
          let atomIndex := atomCount - 1
          return .ok (.atom atomIndex)
      | none => return .error "proposition atom is outside its exact binder context"
  | .forallE name domain codomain binderInfo => do
      let left ← strictCertFormula? context domain
      match left with
      | .error error => return .error error
      | .ok leftFormula =>
          let domainSort ← Meta.inferType domain
          unless ← Meta.isDefEq domainSort (mkSort .zero) do
            return .error "only implication binders are supported inside proposition formulas"
          Meta.withLocalDecl name binderInfo domain fun fvar => do
            let proofName := s!"H{(context.filter (·.proofName.isSome)).size}"
            let binder : StrictProofBinder := {
              fvarId := fvar.fvarId!, valueName := "()", proofName := some proofName }
            match ← strictCertFormula? (context.push binder) (codomain.instantiate1 fvar) with
            | .error error => return .error error
            | .ok rightFormula => return .ok (.imp leftFormula rightFormula)
  | expression =>
      if strictConstExact expression.getAppFn ``Eq [Level.succ .zero] &&
          expression.getAppArgs.size == 3 then
        let args := expression.getAppArgs
        if args[0]!.consumeMData == mkConst ``Nat then
          let left ← strictCertNatTerm? context args[1]!
          let right ← strictCertNatTerm? context args[2]!
          match left, right with
          | .ok leftTerm, .ok rightTerm => return .ok (.natEq leftTerm rightTerm)
          | .error error, _ => return .error error
          | _, .error error => return .error error
        if args[0]!.consumeMData == mkConst ``Bool then
          let left ← strictCertBoolTerm? context args[1]!
          let right ← strictCertBoolTerm? context args[2]!
          match left, right with
          | .ok leftTerm, .ok rightTerm => return .ok (.boolEq leftTerm rightTerm)
          | .error error, _ => return .error error
          | _, .error error => return .error error
        if strictCertNatListType? args[0]! then
          let left ← strictCertListTerm? context args[1]!
          let right ← strictCertListTerm? context args[2]!
          match left, right with
          | .ok leftTerm, .ok rightTerm => return .ok (.listEq leftTerm rightTerm)
          | .error error, _ => return .error error
          | _, .error error => return .error error
        if strictCertNatArrayType? args[0]! then
          let left ← strictCertArrayTerm? context args[1]!
          let right ← strictCertArrayTerm? context args[2]!
          match left, right with
          | .ok leftTerm, .ok rightTerm => return .ok (.arrayEq leftTerm rightTerm)
          | .error error, _ => return .error error
          | _, .error error => return .error error
        if strictConstExact args[0]! ``String then
          let left ← strictCertStringTerm? args[1]!
          let right ← strictCertStringTerm? args[2]!
          match left, right with
          | .ok leftTerm, .ok rightTerm => return .ok (.stringEq leftTerm rightTerm)
          | .error error, _ => return .error error
          | _, .error error => return .error error
        if args[0]!.consumeMData == mkSort .zero then
          let left ← strictCertFormula? context args[1]!
          let right ← strictCertFormula? context args[2]!
          match left, right with
          | .ok leftFormula, .ok rightFormula => return .ok (.propEq leftFormula rightFormula)
          | .error error, _ => return .error error
          | _, .error error => return .error error
        return .error "equality carrier is not exactly Nat, Bool, List Nat, Array Nat, or String"
      if expression.getAppFn.isConstOf ``Eq then
        return .error "Nat equality has an unsupported exact universe or application shape"
      if strictConstExact expression.getAppFn ``And && expression.getAppArgs.size == 2 then
        let args := expression.getAppArgs
        let left ← strictCertFormula? context args[0]!
        let right ← strictCertFormula? context args[1]!
        match left, right with
        | .ok leftFormula, .ok rightFormula => return .ok (.and leftFormula rightFormula)
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if strictConstExact expression.getAppFn ``Or && expression.getAppArgs.size == 2 then
        let args := expression.getAppArgs
        let left ← strictCertFormula? context args[0]!
        let right ← strictCertFormula? context args[1]!
        match left, right with
        | .ok l, .ok r => return .ok (.or l r)
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if strictConstExact expression.getAppFn ``Iff && expression.getAppArgs.size == 2 then
        let args := expression.getAppArgs
        let left ← strictCertFormula? context args[0]!
        let right ← strictCertFormula? context args[1]!
        match left, right with
        | .ok l, .ok r => return .ok (.iff l r)
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if let .mdata _ body := expression then strictCertFormula? context body
      else return .error "proposition is outside the atom/implication/conjunction fragment"

private partial def strictCertNatAddSourceTerm? (context : Array StrictProofBinder)
    (expression : Expr) : MetaM (Except String String) := do
  let expression := expression.consumeMData
  match expression with
  | .letE _ domain value body _ =>
      unless domain.consumeMData == mkConst ``Nat do
        return .error "Nat addition source has a non-Nat let binder"
      match ← strictCertNatTerm? context value with
      | .error error => return .error error
      | .ok _ => strictCertNatAddSourceTerm? context (body.instantiate1 value)
  | _ =>
      let head := expression.getAppFn
      let args := expression.getAppArgs
      if strictConstExact head ``HAdd.hAdd [Level.zero, Level.zero, Level.zero] && args.size == 6 then
        unless args[0]!.consumeMData == mkConst ``Nat && args[1]!.consumeMData == mkConst ``Nat &&
            args[2]!.consumeMData == mkConst ``Nat && strictNatAddInstanceCertified (← getEnv) args[3]! do
          return .error "Nat addition source does not use the exact standard Nat instance"
        let left ← strictCertNatAddSourceTerm? context args[4]!
        let right ← strictCertNatAddSourceTerm? context args[5]!
        match left, right with
        | .ok leftText, .ok rightText => return .ok s!"({leftText} + {rightText})"
        | .error error, _ => return .error error
        | _, .error error => return .error error
      let term ← strictCertNatTerm? context expression
      match term with
      | .error error => return .error error
      | .ok term =>
          let some value := strictCertClosedNatValue term
            | return .error "Nat addition source operand is not closed"
          return .ok s!"({value}::nat)"

private partial def strictCertNatGoalText (natNames : Array String) :
    StrictCertNatTerm → Except String String
  | .variable index =>
      match natNames[index]? with
      | some name => .ok name
      | none => .error "certificate Nat term has no source Nat binder"
  | .zero => .ok "(0::nat)"
  | .ofNat value => .ok s!"({value}::nat)"
  | .literal value => .ok s!"({value}::nat)"
  | .succ term => do
      let termText ← strictCertNatGoalText natNames term
      return s!"(Suc {termText})"

private partial def strictCertNatAddNormalizationFactsVisit (expression : Expr)
    (context : Array StrictProofBinder) : MetaM (Except String (Array (String × String))) := do
  let expression := expression.consumeMData
  let mut facts : Array (String × String) := #[]
  if expression.isAppOfArity ``HAdd.hAdd 6 then
    let args := expression.getAppArgs
    if strictConstExact args[0]! ``Nat && strictConstExact args[1]! ``Nat &&
        strictConstExact args[2]! ``Nat && strictNatAddInstanceCertified (← getEnv) args[3]! then
      let leftTerm ← match ← strictCertNatTerm? context args[4]! with
        | .ok term => pure term
        | .error error => return .error error
      let rightTerm ← match ← strictCertNatTerm? context args[5]! with
        | .ok term => pure term
        | .error error => return .error error
      if rightTerm == .ofNat 1 then
        if let .variable _ := leftTerm then
          let mut natNames : Array String := #[]
          let mut dataIndex := 0
          for binder in context do
            if binder.proofName.isNone && binder.letValue.isNone && binder.natValue.isNone then
              let binderType ← Meta.inferType (mkFVar binder.fvarId)
              let binderType := binderType.consumeMData
              if binderType == mkConst ``Nat then
                natNames := natNames.push s!"x{dataIndex}"
                dataIndex := dataIndex + 1
              else if binderType == mkSort .zero || binderType == mkConst ``Bool ||
                  strictCertNatListType? binderType || strictCertNatArrayType? binderType ||
                  binderType == mkConst ``String then
                dataIndex := dataIndex + 1
          let leftSource ← match strictCertNatGoalText natNames leftTerm with
            | .ok text => pure text
            | .error error => return .error error
          let source := s!"(({leftSource} + (1::nat)) = (Suc {leftSource}))"
          facts := facts.push (source, "One_nat_def add_Suc_right add_0_right")
          let children := expression.getAppArgs
          for child in children do
            let childFacts ← strictCertNatAddNormalizationFactsVisit child context
            match childFacts with
            | .error error => return .error error
            | .ok nested => facts := facts ++ nested
          return .ok facts
      let some leftValue := strictCertClosedNatValue leftTerm | return .error "Nat addition left operand is not closed"
      let some rightValue := strictCertClosedNatValue rightTerm | return .error "Nat addition right operand is not closed"
      let result := leftValue + rightValue
      let leftSource ← match ← strictCertNatAddSourceTerm? context args[4]! with
        | .ok text => pure text
        | .error error => return .error error
      let rightSource ← match ← strictCertNatAddSourceTerm? context args[5]! with
        | .ok text => pure text
        | .error error => return .error error
      let source := s!"(({leftSource} + {rightSource}) = ({result}::nat))"
      let smallLiteral := leftValue <= 1 || rightValue <= 1
      let rules := if smallLiteral then
          "One_nat_def numeral_2_eq_2 numeral_3_eq_3 add_Suc_right add_0_right add_0"
        else "numeral_plus_numeral add_num_simps"
      facts := facts.push (source, rules)
  let mut children : Array Expr := #[]
  match expression with
  | .app fn arg => children := #[fn, arg]
  | .mdata _ body | .proj _ _ body => children := #[body]
  | .forallE name domain body binderInfo =>
      let domainFacts ← strictCertNatAddNormalizationFactsVisit domain context
      let childFacts ← match domainFacts with
        | .ok domainFactsArray => pure domainFactsArray
        | .error error => return .error error
      let bodyFacts ← Meta.withLocalDecl name binderInfo domain fun fvar => do
        let domainType ← Meta.inferType domain
        let proofName := if domainType.consumeMData == mkSort .zero then some "H" else none
        let binder : StrictProofBinder := {
          fvarId := fvar.fvarId!, valueName := "", proofName }
        strictCertNatAddNormalizationFactsVisit (body.instantiate1 fvar) (context.push binder)
      match bodyFacts with
      | .error error => return .error error
      | .ok nested => facts := facts ++ childFacts ++ nested
      return .ok facts
  | .lam name domain body binderInfo =>
      let domainFacts ← strictCertNatAddNormalizationFactsVisit domain context
      let childFacts ← match domainFacts with
        | .ok domainFactsArray => pure domainFactsArray
        | .error error => return .error error
      let bodyFacts ← Meta.withLocalDecl name binderInfo domain fun fvar => do
        let domainType ← Meta.inferType domain
        let proofName := if domainType.consumeMData == mkSort .zero then some "H" else none
        let binder : StrictProofBinder := {
          fvarId := fvar.fvarId!, valueName := "", proofName }
        strictCertNatAddNormalizationFactsVisit (body.instantiate1 fvar) (context.push binder)
      match bodyFacts with
      | .error error => return .error error
      | .ok nested => facts := facts ++ childFacts ++ nested
      return .ok facts
  | .letE _ domain value body _ =>
      let natValue? ← if domain.consumeMData == mkConst ``Nat then
          match ← strictCertNatTerm? context value with
          | .ok term => pure (some term)
          | .error error => return .error error
        else pure none
      let validated ← if domain.consumeMData == mkSort .zero then
          match ← strictCertFormula? context value with
          | .ok _ => pure true
          | .error error => return .error error
        else if domain.consumeMData == mkConst ``Nat then pure true
        else if domain.consumeMData == mkConst ``Bool then
          match ← strictCertBoolTerm? context value with
          | .ok _ => pure true
          | .error error => return .error error
        else if strictCertNatListType? domain then
          match ← strictCertListTerm? context value with
          | .ok _ => pure true
          | .error error => return .error error
        else if strictCertNatArrayType? domain then
          match ← strictCertArrayTerm? context value with
          | .ok _ => pure true
          | .error error => return .error error
        else if domain.consumeMData == mkConst ``String then
          match ← strictCertStringTerm? value with
          | .ok _ => pure true
          | .error error => return .error error
        else return .error "Nat addition normalization encountered an unsupported exact let carrier"
      if validated then
        let valueFacts ← strictCertNatAddNormalizationFactsVisit value context
        let .ok valueFacts := valueFacts | return .error "Nat addition let value is unsupported"
        return ← Meta.withLetDecl `_ domain value fun fvar => do
          let binder : StrictProofBinder := {
            fvarId := fvar.fvarId!, valueName := "", proofName := none,
            letValue := if natValue?.isSome then none else some value,
            natValue := natValue? }
          match ← strictCertNatAddNormalizationFactsVisit (body.instantiate1 fvar) (context.push binder) with
          | .error error => return .error error
          | .ok nested => return .ok (facts ++ valueFacts ++ nested)
  | _ => pure ()
  for child in children do
    let childFacts ← strictCertNatAddNormalizationFactsVisit child context
    match childFacts with
    | .error error => return .error error
    | .ok nested => facts := facts ++ nested
  return .ok facts

private def strictCertNatAddNormalizationFacts (type : Expr) : MetaM (Except String (Array (String × String))) := do
  unless type.getUsedConstants.contains ``HAdd.hAdd do
    return .ok #[]
  match ← strictCertNatAddNormalizationFactsVisit type #[] with
  | .error error => return .error error
  | .ok facts =>
      let sorted := facts.mergeSort fun left right => compare left.1 right.1 == .lt
      let mut unique : Array (String × String) := #[]
      for fact in sorted do
        if !(unique.any fun current => current.1 == fact.1) then unique := unique.push fact
      return .ok unique

private partial def strictCertProof? (env : Environment) (context : Array StrictProofBinder)
    (goal proof : Expr) (dependencyStack : Array Name := #[]) : MetaM (Except String StrictCertProof) := do
  let actualType ← Meta.inferType proof
  unless ← Meta.isDefEq actualType goal do
    return .error "source proof subterm differs from its exact certificate goal"
  match proof.consumeMData with
  | .fvar id =>
      match context.findIdx? (fun binder => binder.fvarId == id) with
      | some index =>
          let some binder := context[index]? | return .error "missing source proof binder"
          if binder.proofName.isNone then return .error "proposition parameter was used as a proof"
          let newer := context.extract (index + 1) context.size
          let slot := newer.foldl (fun count (b : StrictProofBinder) =>
            if b.proofName.isSome then count + 1 else count) 0
          return .ok (.hyp slot)
      | none => return .error "proof reference is outside its exact binder context"
  | .mdata _ body => strictCertProof? env context goal body dependencyStack
  | .lam name domain body binderInfo => do
      let .forallE _ expectedDomain expectedBody expectedBinderInfo := goal.consumeMData
        | return .error "source proof lambda has a non-implication exact goal"
      unless binderInfo == expectedBinderInfo do
        return .error "source proof lambda binder info differs from its exact implication type"
      unless domain.consumeMData == expectedDomain.consumeMData do
        return .error "source proof lambda domain differs from its exact implication type"
      let domainSort ← Meta.inferType domain
      unless ← Meta.isDefEq domainSort (mkSort .zero) do
        return .error "source proof lambda domain is not an exact proposition premise"
      let premise ← strictCertFormula? context domain
      match premise with
      | .error error => return .error s!"source proof lambda premise: {error}"
      | .ok _ =>
          Meta.withLocalDecl name binderInfo domain fun fvar => do
            let binder : StrictProofBinder := {
              fvarId := fvar.fvarId!, valueName := "()", proofName := some "H" }
            let child ← strictCertProof? env (context.push binder) (expectedBody.instantiate1 fvar)
              (body.instantiate1 fvar) dependencyStack
            match child with
            | .ok proof => return .ok (.lam proof)
            | .error error => return .error error
  | _ =>
      let head := proof.getAppFn
      let args := proof.getAppArgs
      if let .const name levels := head.consumeMData then
        if strictGeneratedProofAuxName name then
          if dependencyStack.contains name then
            return .error "generated proof auxiliary dependency cycle"
          unless levels.isEmpty do
            return .error "generated proof auxiliary has unsupported universe arguments"
          match env.find? name with
          | some (.thmInfo info) =>
              unless info.levelParams.isEmpty do
                return .error "generated proof auxiliary has declaration universe parameters"
              if info.value.hasSorry || info.value.hasMVar || info.value.hasFVar then
                return .error "generated proof auxiliary body is not a closed kernel term"
              let mut helperType := info.type.consumeMData
              let mut helperValue := info.value.consumeMData
              let mut argumentProofs : Array StrictCertProof := #[]
              let mut argumentIndex := 0
              while let .forallE _ domain codomain binderInfo := helperType do
                unless argumentIndex < args.size do
                  return .error "generated proof auxiliary application is under-applied"
                let some argument := args[argumentIndex]? | return .error "missing generated auxiliary argument"
                let .lam _ valueDomain valueBody valueBinderInfo := helperValue
                  | return .error "generated proof auxiliary value does not preserve its declaration binders"
                unless domain.consumeMData == valueDomain.consumeMData && binderInfo == valueBinderInfo do
                  return .error "generated proof auxiliary lambda domain differs from its exact declaration binder"
                let argumentType ← Meta.inferType argument
                unless argumentType.consumeMData == domain.consumeMData do
                  return .error "generated proof auxiliary argument has a different exact binder type"
                if domain.consumeMData == mkSort .zero then
                  match ← strictCertFormula? context argument with
                  | .error error => return .error s!"generated proof auxiliary proposition argument: {error}"
                  | .ok _ => pure ()
                else if domain.consumeMData == mkConst ``Nat then
                  match ← strictCertNatTerm? context argument with
                  | .error error => return .error s!"generated proof auxiliary Nat argument: {error}"
                  | .ok _ => pure ()
                else if domain.consumeMData == mkConst ``Bool then
                  match ← strictCertBoolTerm? context argument with
                  | .error error => return .error s!"generated proof auxiliary Bool argument: {error}"
                  | .ok _ => pure ()
                else
                  let domainSort ← Meta.inferType domain
                  unless ← Meta.isDefEq domainSort (mkSort .zero) do
                    return .error "generated proof auxiliary has an unsupported data or instance binder"
                  let expectedFormula ← strictCertFormula? context domain
                  match expectedFormula with
                  | .error error => return .error s!"generated proof auxiliary proof binder: {error}"
                  | .ok _ => pure ()
                  match ← strictCertProof? env context domain argument (dependencyStack.push name) with
                  | .error error => return .error s!"generated proof auxiliary proof argument: {error}"
                  | .ok argumentProof => argumentProofs := argumentProofs.push argumentProof
                helperType := codomain.instantiate1 argument
                helperValue := valueBody.instantiate1 argument
                argumentIndex := argumentIndex + 1
              unless argumentIndex == args.size do
                return .error "generated proof auxiliary application has extra arguments"
              if helperValue.isLambda then
                return .error "generated proof auxiliary value has unmatched lambda binders"
              unless helperType.consumeMData == goal.consumeMData do
                return .error "generated proof auxiliary application has a different exact result type"
              let child ← strictCertProof? env context goal helperValue (dependencyStack.push name)
              match child with
              | .ok term => return .ok (.dependency name argumentProofs term)
              | .error error => return .error error
          | _ => return .error "generated proof auxiliary is not a theorem declaration"
      if strictConstExact head ``True.intro && args.isEmpty then
        unless goal.isConstOf ``True do
          return .error "True.intro has a non-True exact goal"
        return .ok .trueIntro
      if strictConstExact proof ``trivial then
        unless strictTrivialApplication? env proof goal do
          return .error "trivial declaration body/type differs from exact True.intro"
        return .ok .trivial
      if strictConstExact head ``of_eq_true && args.size == 2 then
        unless strictOfEqTrueSignatureCertified env do
          return .error "of_eq_true declaration does not have its exact proposition-equality signature"
        unless strictEqSelfBodyCertified env do
          return .error "eq_self/eq_true/rfl transitive declaration bodies are not exact"
        unless ← Meta.isDefEq args[0]! goal do
          return .error "of_eq_true proposition differs from its exact goal"
        let .const selfHead selfLevels := args[1]!.getAppFn
          | return .error "of_eq_true premise is not the exact eq_self application"
        unless selfHead == ``eq_self && selfLevels == [Level.succ .zero] &&
            args[1]!.getAppArgs.size == 2 do
          return .error "of_eq_true premise is not exact Nat eq_self"
        let selfArgs := args[1]!.getAppArgs
        let proposition ← match ← strictCertFormula? context args[0]! with
          | .ok formula => pure formula
          | .error error => return .error error
        let selfProof ← if selfArgs[0]!.consumeMData == mkConst ``Nat then do
            let term ← match ← strictCertNatTerm? context selfArgs[1]! with
              | .ok term => pure term
              | .error error => return .error error
            unless proposition == .natEq term term do
              return .error "eq_self value differs from the exact Nat proposition endpoints"
            pure (.rflNatRefl term)
          else if strictConstExact selfArgs[0]! ``String then do
            let term ← match ← strictCertStringTerm? selfArgs[1]! with
              | .ok term => pure term
              | .error error => return .error error
            unless proposition == .stringEq term term do
              return .error "eq_self value differs from the exact String proposition endpoints"
            pure (.stringRefl term)
          else return .error "eq_self premise carrier is not exactly Nat or String"
        let selfType ← Meta.inferType args[1]!
        let exactSelfType := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkSort .zero)
          args[0]! (mkConst ``True)
        unless selfType.consumeMData == exactSelfType.consumeMData do
          return .error "eq_self proof does not have the exact proposition-equality premise type"
        return .ok (.ofEqTrue (.eqSelf selfProof))
      if head.isConstOf ``rfl then
        unless strictSourceDependencyCertified env ``rfl do
          return .error "rfl declaration body/type differs from exact Eq.refl"
        if let some value := strictBoolRflApplication? env proof goal then
          match ← strictCertFormula? context goal with
          | .ok (.boolEq left right) =>
              let term ← match ← strictCertBoolTerm? context value with
                | .ok term => pure term
                | .error error => return .error error
              unless left == term && right == term do
                return .error "rfl value differs from its exact Bool equality endpoints"
              return .ok (.boolRefl term)
          | .error error => return .error error
          | .ok _ => return .error "rfl has an unsupported exact Bool equality goal"
        if let some value := strictArrayRflApplication? env proof goal then
          match ← strictCertFormula? context goal with
          | .ok (.arrayEq left right) =>
              let term ← match ← strictCertArrayTerm? context value with
                | .ok term => pure term
                | .error error => return .error error
              unless left == term && right == term do
                return .error "rfl value differs from its exact Array Nat equality endpoints"
              return .ok (.arrayRefl term)
          | .error error => return .error error
          | .ok _ => return .error "rfl has an unsupported exact Array Nat equality goal"
        let value? := strictRflApplication? env proof goal <|>
          if strictConstExact head ``rfl [Level.succ .zero] && args.size == 2 then some args[1]! else none
        let some value := value?
          | return .error "rfl application is not exact Nat or List Nat reflexivity"
        match ← strictCertFormula? context goal with
        | .ok (.natEq left right) =>
            let term ← match ← strictCertNatTerm? context value with
              | .ok term => pure term
              | .error error => return .error error
            unless left == term && right == term do
              return .error "rfl value differs from its exact Nat equality endpoints"
            return .ok (.rflNatRefl term)
        | .ok (.listEq left right) =>
            let term ← match ← strictCertListTerm? context value with
              | .ok term => pure term
              | .error error => return .error error
            unless left == term && right == term do
              return .error "rfl value differs from its exact List Nat equality endpoints"
            return .ok (.listRefl term)
        | .ok (.arrayEq _ _) => return .error "array rfl application failed its exact Array Nat shape check"
        | .ok (.stringEq left right) =>
            let term ← match ← strictCertStringTerm? value with
              | .ok term => pure term
              | .error error => return .error error
            unless left == term && right == term do
              return .error "rfl value differs from its exact String equality endpoints"
            return .ok (.stringRfl term)
        | .error error => return .error error
        | .ok _ => return .error "rfl has an unsupported exact equality goal"
      if head.isConstOf ``id then
        unless strictConstExact head ``id [Level.zero] && args.size == 2 do
          return .error "id wrapper has unsupported universe or application shape"
        unless strictIdentityBodyCertified env do
          return .error "id declaration body/type differs from its exact identity shape"
        let argumentType ← Meta.inferType args[1]!
        let declaredFormula ← match ← strictCertFormula? context args[0]! with
          | .ok formula => pure formula
          | .error error => return .error s!"id wrapper declared type is outside the exact certificate conversion fragment: {error}"
        let argumentFormula ← match ← strictCertFormula? context argumentType with
          | .ok formula => pure formula
          | .error error => return .error s!"id wrapper argument type is outside the exact certificate conversion fragment: {error}"
        let goalFormula ← match ← strictCertFormula? context goal with
          | .ok formula => pure formula
          | .error error => return .error s!"id wrapper goal is outside the exact certificate conversion fragment: {error}"
        unless declaredFormula == argumentFormula && argumentFormula == goalFormula do
          return .error "id wrapper proof and goal differ after exact certificate conversion"
        let argument ← strictCertProof? env context argumentType args[1]! dependencyStack
        match argument with
        | .ok term => return .ok (.id term)
        | .error error => return .error error
      if head.isConstOf ``Eq.refl then
        unless strictConstExact head ``Eq.refl [Level.succ .zero] && args.size == 2 do
          return .error "Eq.refl has an unsupported universe or application shape"
        if args[0]!.consumeMData == mkConst ``Nat then
          let value ← strictCertNatTerm? context args[1]!
          match value with
          | .error error => return .error error
          | .ok term =>
              match ← strictCertFormula? context goal with
              | .ok (.natEq left right) =>
                  unless left == term && right == term do
                    return .error "Eq.refl value differs from its exact Nat equality endpoints"
                  return .ok (.natRefl term)
              | .error error => return .error error
              | .ok _ => return .error "Eq.refl has a non-Nat-equality exact goal"
        if args[0]!.consumeMData == mkConst ``Bool then
          let value ← strictCertBoolTerm? context args[1]!
          match value with
          | .error error => return .error error
          | .ok term =>
              match ← strictCertFormula? context goal with
              | .ok (.boolEq left right) =>
                  unless left == term && right == term do
                    return .error "Eq.refl value differs from its exact Bool equality endpoints"
                  return .ok (.boolRefl term)
              | .error error => return .error error
              | .ok _ => return .error "Eq.refl has a non-Bool-equality exact goal"
        if strictCertNatListType? args[0]! then
          let value ← strictCertListTerm? context args[1]!
          match value with
          | .error error => return .error error
          | .ok term =>
              match ← strictCertFormula? context goal with
              | .ok (.listEq left right) =>
                  unless left == term && right == term do
                    return .error "Eq.refl value differs from its exact List Nat equality endpoints"
                  return .ok (.listEqRefl term)
              | .error error => return .error error
              | .ok _ => return .error "Eq.refl has a non-List-Nat-equality exact goal"
        if strictCertNatArrayType? args[0]! then
          let value ← strictCertArrayTerm? context args[1]!
          match value with
          | .error error => return .error error
          | .ok term =>
              match ← strictCertFormula? context goal with
              | .ok (.arrayEq left right) =>
                  unless left == term && right == term do
                    return .error "Eq.refl value differs from its exact Array Nat equality endpoints"
                  return .ok (.arrayEqRefl term)
              | .error error => return .error error
              | .ok _ => return .error "Eq.refl has a non-Array-Nat-equality exact goal"
        if strictConstExact args[0]! ``String then
          let value ← strictCertStringTerm? args[1]!
          match value with
          | .error error => return .error error
          | .ok term =>
              match ← strictCertFormula? context goal with
              | .ok (.stringEq left right) =>
                  unless left == term && right == term do
                    return .error "Eq.refl value differs from its exact String equality endpoints"
                  return .ok (.stringRefl term)
              | .error error => return .error error
              | .ok _ => return .error "Eq.refl has a non-String-equality exact goal"
        return .error "Eq.refl carrier is not exactly Nat, Bool, List Nat, Array Nat, or String"
      if head.isConstOf ``congrArg then
        unless strictConstExact head ``congrArg [Level.succ .zero, Level.succ .zero] && args.size == 6 do
          return .error "congrArg has an unsupported exact universe or application shape"
        unless args[0]!.consumeMData == mkConst ``Nat && args[1]!.consumeMData == mkConst ``Nat &&
            strictConstExact args[4]! ``Nat.succ do
          return .error "congrArg is supported only for the exact Nat.succ function"
        let left ← strictCertNatTerm? context args[2]!
        let right ← strictCertNatTerm? context args[3]!
        match left, right with
        | .error error, _ => return .error error
        | _, .error error => return .error error
        | .ok leftTerm, .ok rightTerm =>
            let premiseType ← Meta.inferType args[5]!
            match ← strictCertFormula? context premiseType with
            | .ok (.natEq premiseLeft premiseRight) =>
                unless premiseLeft == leftTerm && premiseRight == rightTerm do
                  return .error "congrArg premise does not match its exact Nat endpoints"
            | .error error => return .error error
            | .ok _ => return .error "congrArg premise is not an exact Nat equality"
            let resultFormula ← match ← strictCertFormula? context actualType with
              | .ok formula => pure formula
              | .error error => return .error error
            let expectedFormula := StrictCertFormula.natEq (.succ leftTerm) (.succ rightTerm)
            unless resultFormula == expectedFormula do
              return .error "congrArg result differs from its exact Nat.succ endpoints"
            let goalFormula ← match ← strictCertFormula? context goal with
              | .ok formula => pure formula
              | .error error => return .error error
            unless goalFormula == expectedFormula do
              return .error "congrArg proof does not have the exact normalized goal"
            let premiseType := mkAppN (mkConst ``Eq [Level.succ .zero])
              #[mkConst ``Nat, args[2]!, args[3]!]
            let premise ← strictCertProof? env context premiseType args[5]! dependencyStack
            match premise with
            | .ok term => return .ok (.natSuccCongr term)
            | .error error => return .error error
      if head.isConstOf ``Eq.symm then
        unless strictConstExact head ``Eq.symm [Level.succ .zero] && args.size == 4 do
          return .error "Eq.symm has an unsupported exact universe or application shape"
        unless args[0]!.consumeMData == mkConst ``Nat do
          return .error "Eq.symm is supported only at the exact Nat carrier"
        let left ← strictCertNatTerm? context args[1]!
        let right ← strictCertNatTerm? context args[2]!
        match left, right with
        | .error error, _ => return .error error
        | _, .error error => return .error error
        | .ok leftTerm, .ok rightTerm =>
            let premiseType ← Meta.inferType args[3]!
            match ← strictCertFormula? context premiseType with
            | .ok (.natEq premiseLeft premiseRight) =>
                unless premiseLeft == leftTerm && premiseRight == rightTerm do
                  return .error "Eq.symm premise does not match its exact Nat endpoints"
            | .error error => return .error error
            | .ok _ => return .error "Eq.symm premise is not an exact Nat equality"
            match ← strictCertFormula? context actualType with
            | .ok (.natEq resultLeft resultRight) =>
                unless resultLeft == rightTerm && resultRight == leftTerm do
                  return .error "Eq.symm result differs from its exact swapped Nat endpoints"
            | .error error => return .error error
            | .ok _ => return .error "Eq.symm result is not an exact Nat equality"
            let premiseType := mkAppN (mkConst ``Eq [Level.succ .zero])
              #[mkConst ``Nat, args[1]!, args[2]!]
            let premise ← strictCertProof? env context premiseType args[3]! dependencyStack
            match premise with
            | .ok term => return .ok (.natSymm leftTerm rightTerm term)
            | .error error => return .error error
      if head.isConstOf ``Eq.trans then
        unless strictConstExact head ``Eq.trans [Level.succ .zero] && args.size == 6 do
          return .error "Eq.trans has an unsupported exact universe or application shape"
        unless args[0]!.consumeMData == mkConst ``Nat do
          return .error "Eq.trans is supported only at the exact Nat carrier"
        let left ← strictCertNatTerm? context args[1]!
        let middle ← strictCertNatTerm? context args[2]!
        let right ← strictCertNatTerm? context args[3]!
        match left, middle, right with
        | .error error, _, _ => return .error error
        | _, .error error, _ => return .error error
        | _, _, .error error => return .error error
        | .ok leftTerm, .ok middleTerm, .ok rightTerm =>
            let leftPremiseType ← Meta.inferType args[4]!
            let rightPremiseType ← Meta.inferType args[5]!
            match ← strictCertFormula? context leftPremiseType with
            | .ok (.natEq premiseLeft premiseRight) =>
                unless premiseLeft == leftTerm && premiseRight == middleTerm do
                  return .error "Eq.trans first premise does not match its exact Nat endpoints and middle term"
            | .error error => return .error error
            | .ok _ => return .error "Eq.trans first premise is not an exact Nat equality"
            match ← strictCertFormula? context rightPremiseType with
            | .ok (.natEq premiseLeft premiseRight) =>
                unless premiseLeft == middleTerm && premiseRight == rightTerm do
                  return .error "Eq.trans second premise does not match its exact Nat middle term and endpoint"
            | .error error => return .error error
            | .ok _ => return .error "Eq.trans second premise is not an exact Nat equality"
            match ← strictCertFormula? context actualType with
            | .ok (.natEq resultLeft resultRight) =>
                unless resultLeft == leftTerm && resultRight == rightTerm do
                  return .error "Eq.trans result differs from its exact Nat endpoints"
            | .error error => return .error error
            | .ok _ => return .error "Eq.trans result is not an exact Nat equality"
            let leftPremise := mkAppN (mkConst ``Eq [Level.succ .zero])
              #[mkConst ``Nat, args[1]!, args[2]!]
            let rightPremise := mkAppN (mkConst ``Eq [Level.succ .zero])
              #[mkConst ``Nat, args[2]!, args[3]!]
            let first ← strictCertProof? env context leftPremise args[4]! dependencyStack
            let second ← strictCertProof? env context rightPremise args[5]! dependencyStack
            match first, second with
            | .ok firstTerm, .ok secondTerm =>
                return .ok (.natTrans leftTerm middleTerm rightTerm firstTerm secondTerm)
            | .error error, _ => return .error error
            | _, .error error => return .error error
      if head.isConstOf ``Eq.mpr then
        unless strictConstExact head ``Eq.mpr [Level.zero] && args.size == 4 do
          return .error "Eq.mpr has an unsupported exact universe or application shape"
        let leftSort ← Meta.inferType args[0]!
        let rightSort ← Meta.inferType args[1]!
        unless leftSort.consumeMData == mkSort .zero && rightSort.consumeMData == mkSort .zero do
          return .error "Eq.mpr certificate is restricted to proposition endpoints"
        let equalityType ← Meta.inferType args[2]!
        let some (carrier, equalityLeft, equalityRight) := strictEqArgs? equalityType
          | return .error "Eq.mpr premise is not a fully applied exact equality"
        let exactEqualityType := mkAppN (mkConst ``Eq [Level.succ .zero])
          #[mkSort .zero, args[0]!, args[1]!]
        unless equalityType.consumeMData == exactEqualityType.consumeMData &&
            carrier.consumeMData == mkSort .zero &&
            equalityLeft.consumeMData == args[0]!.consumeMData &&
            equalityRight.consumeMData == args[1]!.consumeMData do
          return .error "Eq.mpr premise differs from the exact proposition equality endpoints"
        let argumentType ← Meta.inferType args[3]!
        unless argumentType.consumeMData == args[1]!.consumeMData &&
            actualType.consumeMData == args[0]!.consumeMData &&
            goal.consumeMData == args[0]!.consumeMData do
          return .error "Eq.mpr argument or result differs from its exact proposition endpoint"
        let leftFormula ← match ← strictCertFormula? context args[0]! with
          | .ok formula => pure formula
          | .error error => return .error s!"Eq.mpr left proposition: {error}"
        let rightFormula ← match ← strictCertFormula? context args[1]! with
          | .ok formula => pure formula
          | .error error => return .error s!"Eq.mpr right proposition: {error}"
        let equalityProof ← strictCertProof? env context exactEqualityType args[2]! dependencyStack
        let argumentProof ← strictCertProof? env context args[1]! args[3]! dependencyStack
        match equalityProof, argumentProof with
        | .ok equalityTerm, .ok argumentTerm =>
            return .ok (.propMpr leftFormula rightFormula equalityTerm argumentTerm)
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if head.isConstOf ``Eq.mp then
        unless strictConstExact head ``Eq.mp [Level.zero] && args.size == 4 do
          return .error "Eq.mp has an unsupported exact universe or application shape"
        let leftSort ← Meta.inferType args[0]!
        let rightSort ← Meta.inferType args[1]!
        unless leftSort.consumeMData == mkSort .zero && rightSort.consumeMData == mkSort .zero do
          return .error "Eq.mp certificate is restricted to proposition endpoints"
        let equalityType ← Meta.inferType args[2]!
        let some (carrier, equalityLeft, equalityRight) := strictEqArgs? equalityType
          | return .error "Eq.mp premise is not a fully applied exact equality"
        let exactEqualityType := mkAppN (mkConst ``Eq [Level.succ .zero])
          #[mkSort .zero, args[0]!, args[1]!]
        unless equalityType.consumeMData == exactEqualityType.consumeMData &&
            carrier.consumeMData == mkSort .zero &&
            equalityLeft.consumeMData == args[0]!.consumeMData &&
            equalityRight.consumeMData == args[1]!.consumeMData do
          return .error "Eq.mp premise differs from the exact proposition equality endpoints"
        let argumentType ← Meta.inferType args[3]!
        unless argumentType.consumeMData == args[0]!.consumeMData &&
            actualType.consumeMData == args[1]!.consumeMData &&
            goal.consumeMData == args[1]!.consumeMData do
          return .error "Eq.mp argument or result differs from its exact proposition endpoint"
        let leftFormula ← match ← strictCertFormula? context args[0]! with
          | .ok formula => pure formula
          | .error error => return .error s!"Eq.mp left proposition: {error}"
        let rightFormula ← match ← strictCertFormula? context args[1]! with
          | .ok formula => pure formula
          | .error error => return .error s!"Eq.mp right proposition: {error}"
        let equalityProof ← strictCertProof? env context exactEqualityType args[2]! dependencyStack
        let argumentProof ← strictCertProof? env context args[0]! args[3]! dependencyStack
        match equalityProof, argumentProof with
        | .ok equalityTerm, .ok argumentTerm =>
            return .ok (.propMp leftFormula rightFormula equalityTerm argumentTerm)
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if strictConstExact head ``False.elim [Level.zero] && args.size == 2 then
        unless ← Meta.isDefEq args[0]! goal do
          return .error "False.elim target differs from its exact goal"
        let falseFormula ← strictCertFormula? context (mkConst ``False)
        let targetFormula ← strictCertFormula? context args[0]!
        match falseFormula, targetFormula with
        | .ok .false, .ok target =>
            let contradiction ← strictCertProof? env context (mkConst ``False) args[1]! dependencyStack
            match contradiction with
            | .ok term => return .ok (.falseElim target term)
            | .error error => return .error error
        | .error error, _ => return .error error
        | _, .error error => return .error error
        | _, _ => return .error "False.elim target is outside the certificate fragment"
      if strictConstExact head ``And.intro && args.size == 4 then
        unless goal.isAppOfArity ``And 2 do
          return .error "conjunction introduction has a non-conjunction goal"
        let goalArgs := goal.getAppArgs
        unless ← Meta.isDefEq args[0]! goalArgs[0]! do
          return .error "conjunction introduction left premise differs from its exact goal"
        unless ← Meta.isDefEq args[1]! goalArgs[1]! do
          return .error "conjunction introduction right premise differs from its exact goal"
        let leftExpr ← Meta.inferType args[2]!
        let rightExpr ← Meta.inferType args[3]!
        unless ← Meta.isDefEq leftExpr goalArgs[0]! do
          return .error "conjunction introduction left proof has the wrong exact type"
        unless ← Meta.isDefEq rightExpr goalArgs[1]! do
          return .error "conjunction introduction right proof has the wrong exact type"
        let leftFormula ← strictCertFormula? context leftExpr
        let rightFormula ← strictCertFormula? context rightExpr
        match leftFormula, rightFormula with
        | .ok left, .ok right =>
            let leftProof ← strictCertProof? env context leftExpr args[2]! dependencyStack
            let rightProof ← strictCertProof? env context rightExpr args[3]! dependencyStack
            match leftProof, rightProof with
            | .ok leftTerm, .ok rightTerm => return .ok (.andIntro leftTerm rightTerm)
            | .error error, _ => return .error error
            | _, .error error => return .error error
        | .error error, _ => return .error error
        | _, .error error => return .error error
      if (strictConstExact head ``And.left || strictConstExact head ``And.right) && args.size == 3 then
        let premiseExpr ← Meta.inferType args[2]!
        unless premiseExpr.isAppOfArity ``And 2 do
          return .error "conjunction projection input is not an exact conjunction premise"
        let pairArgs := premiseExpr.getAppArgs
        let leftFormula ← strictCertFormula? context pairArgs[0]!
        let rightFormula ← strictCertFormula? context pairArgs[1]!
        let premiseFormula ← strictCertFormula? context premiseExpr
        match leftFormula, rightFormula, premiseFormula with
        | .ok left, .ok right, .ok pair =>
            let premise ← strictCertProof? env context premiseExpr args[2]! dependencyStack
            match premise with
            | .error error => return .error error
            | .ok term =>
                if strictConstExact head ``And.left then
                  unless ← Meta.isDefEq actualType pairArgs[0]! do
                    return .error "left projection result differs from its exact premise"
                  return .ok (.andLeft left right term)
                else
                  unless ← Meta.isDefEq actualType pairArgs[1]! do
                    return .error "right projection result differs from its exact premise"
                  return .ok (.andRight left right term)
        | .error error, _, _ => return .error error
        | _, .error error, _ => return .error error
        | _, _, .error error => return .error error
      if (strictConstExact head ``Or.inl || strictConstExact head ``Or.inr) && args.size == 3 then
        unless goal.isAppOfArity ``Or 2 do
          return .error "Or introduction has a non-disjunction goal"
        let goalArgs := goal.getAppArgs
        let isLeft := strictConstExact head ``Or.inl
        let selected := if isLeft then goalArgs[0]! else goalArgs[1]!
        unless ← Meta.isDefEq args[0]! goalArgs[0]! do
          return .error "Or introduction left proposition differs from its exact goal"
        unless ← Meta.isDefEq args[1]! goalArgs[1]! do
          return .error "Or introduction right proposition differs from its exact goal"
        let proofType ← Meta.inferType args[2]!
        unless ← Meta.isDefEq proofType selected do
          return .error "Or introduction proof differs from its exact selected side"
        let left ← strictCertFormula? context goalArgs[0]!
        let right ← strictCertFormula? context goalArgs[1]!
        let child ← strictCertProof? env context selected args[2]! dependencyStack
        match left, right, child with
        | .ok l, .ok r, .ok p => return .ok (if isLeft then .orLeft l r p else .orRight l r p)
        | .error error, _, _ => return .error error
        | _, .error error, _ => return .error error
        | _, _, .error error => return .error error
      if strictConstExact head ``Iff.intro && args.size == 4 then
        unless goal.isAppOfArity ``Iff 2 do
          return .error "Iff.intro has a non-iff goal"
        let goalArgs := goal.getAppArgs
        unless ← Meta.isDefEq args[0]! goalArgs[0]! do
          return .error "Iff.intro left proposition differs from its exact goal"
        unless ← Meta.isDefEq args[1]! goalArgs[1]! do
          return .error "Iff.intro right proposition differs from its exact goal"
        let forwardType ← Meta.inferType args[2]!
        let backwardType ← Meta.inferType args[3]!
        let left ← strictCertFormula? context goalArgs[0]!
        let right ← strictCertFormula? context goalArgs[1]!
        let forward ← strictCertFormula? context forwardType
        let backward ← strictCertFormula? context backwardType
        match left, right, forward, backward with
        | .ok l, .ok r, .ok f, .ok b =>
            unless f == .imp l r && b == .imp r l do
              return .error "Iff.intro directions differ from its exact proposition endpoints"
            let fp ← strictCertProof? env context forwardType args[2]! dependencyStack
            let bp ← strictCertProof? env context backwardType args[3]! dependencyStack
            match fp, bp with
            | .ok fproof, .ok bproof => return .ok (.iffIntro l r fproof bproof)
            | .error error, _ => return .error error
            | _, .error error => return .error error
        | .error error, _, _, _ => return .error error
        | _, .error error, _, _ => return .error error
        | _, _, .error error, _ => return .error error
        | _, _, _, .error error => return .error error
      if proof.isApp then
        unless args.size == 1 do
          return .error "fully applied local implication use must have one exact argument"
        let functionExpr := head
        let functionType ← Meta.inferType functionExpr
        let .forallE _ domain codomain _ := functionType
          | return .error "implication elimination head is not a local function premise"
        let domainFormula ← strictCertFormula? context domain
        match domainFormula with
        | .error error => return .error error
        | .ok domainCertificate =>
            let expected := codomain.instantiate1 args[0]!
            unless ← Meta.isDefEq actualType expected do
              return .error "implication elimination result differs from its exact function codomain"
            let functionTerm ← strictCertProof? env context functionType functionExpr dependencyStack
            let argumentTerm ← strictCertProof? env context domain args[0]! dependencyStack
            match functionTerm, argumentTerm with
            | .ok function, .ok argument => return .ok (.app domainCertificate function argument)
            | .error error, _ => return .error error
            | _, .error error => return .error error
      return .error "source proof term is outside the exact supported logical fragment"

private partial def strictCertSource? (env : Environment) (type proof : Expr)
    (context : Array StrictProofBinder) (dataNames : Array String)
    (propNames natNames listNames arrayNames boolNames : Array String) (assumptions : Array StrictCertFormula) :
    MetaM (Except String StrictCertData) := do
  match type.consumeMData, proof.consumeMData with
  | .letE _ domain value body _, _ => do
      if domain.consumeMData == mkSort .zero then
        match ← strictCertFormula? context value with
        | .error error => return .error error
        | .ok _ => Meta.withLetDecl `_ domain value fun fvar => do
            let binder : StrictProofBinder := {
              fvarId := fvar.fvarId!, valueName := "", proofName := none, letValue := some value }
            strictCertSource? env (body.instantiate1 fvar) proof (context.push binder)
              dataNames propNames natNames listNames arrayNames boolNames assumptions
      else if domain.consumeMData == mkConst ``Nat then
        match ← strictCertNatTerm? context value with
        | .error error => return .error error
        | .ok natValue => do
            let proofBody? := match proof.consumeMData with
              | .letE _ proofDomain proofValue proofBody _ =>
                  some (proofDomain, proofValue, proofBody)
              | _ => none
            let mut nextProofBody? := none
            if let some (proofDomain, proofValue, proofBody) := proofBody? then
              unless proofDomain.consumeMData == domain.consumeMData do
                return .error "source proof let domain differs from its exact source type let"
              match ← strictCertNatTerm? context proofValue with
              | .error error => return .error error
              | .ok _ =>
                  unless ← Meta.isDefEq proofValue value do
                    return .error "source proof let value differs from its exact source type let value"
                  nextProofBody? := some proofBody
            Meta.withLetDecl `_ domain value fun fvar => do
              let binder : StrictProofBinder := {
                fvarId := fvar.fvarId!, valueName := "", proofName := none, natValue := some natValue }
              let nextProof := match nextProofBody? with
                | some proofBody => proofBody.instantiate1 fvar
                | none => proof
              strictCertSource? env (body.instantiate1 fvar) nextProof (context.push binder)
                dataNames propNames natNames listNames arrayNames boolNames assumptions
      else if domain.consumeMData == mkConst ``Bool then
        match ← strictCertBoolTerm? context value with
        | .error error => return .error error
        | .ok _ => Meta.withLetDecl `_ domain value fun fvar => do
            let binder : StrictProofBinder := {
              fvarId := fvar.fvarId!, valueName := "", proofName := none, letValue := some value }
            strictCertSource? env (body.instantiate1 fvar) proof (context.push binder)
              dataNames propNames natNames listNames arrayNames boolNames assumptions
      else if strictCertNatListType? domain then
        match ← strictCertListTerm? context value with
        | .error error => return .error error
        | .ok _ => Meta.withLetDecl `_ domain value fun fvar => do
            let binder : StrictProofBinder := {
              fvarId := fvar.fvarId!, valueName := "", proofName := none, letValue := some value }
            strictCertSource? env (body.instantiate1 fvar) proof (context.push binder)
              dataNames propNames natNames listNames arrayNames boolNames assumptions
      else if strictCertNatArrayType? domain then
        match ← strictCertArrayTerm? context value with
        | .error error => return .error error
        | .ok _ => Meta.withLetDecl `_ domain value fun fvar => do
            let binder : StrictProofBinder := {
              fvarId := fvar.fvarId!, valueName := "", proofName := none, letValue := some value }
            strictCertSource? env (body.instantiate1 fvar) proof (context.push binder)
              dataNames propNames natNames listNames arrayNames boolNames assumptions
      else if domain.consumeMData == mkConst ``String then
        match ← strictCertStringTerm? value with
        | .error error => return .error error
        | .ok _ => return ← strictCertSource? env (body.instantiate1 value) proof context dataNames propNames natNames listNames arrayNames boolNames assumptions
      else
        return .error "source type let binder is outside the exact supported carrier fragment"
  | .forallE name domain codomain binderInfo, .lam proofName proofDomain proofBody _ => do
      let domainsMatch ← if domain.consumeMData == proofDomain.consumeMData then
          pure true
        else do
          let domainSort ← Meta.inferType domain
          let proofDomainSort ← Meta.inferType proofDomain
          if domainSort.consumeMData == mkSort .zero && proofDomainSort.consumeMData == mkSort .zero then
            match ← strictCertFormula? context domain, ← strictCertFormula? context proofDomain with
            | .ok domainFormula, .ok proofFormula => pure (domainFormula == proofFormula)
            | _, _ => pure false
          else
            pure false
      unless domainsMatch do
        return .error "source lambda domain differs from its declaration binder"
      let isPropData := domain.consumeMData == mkSort .zero
      let isNatData := domain.consumeMData == mkConst ``Nat
      let isListNatData := strictCertNatListType? domain
      let isArrayNatData := strictCertNatArrayType? domain
      let isBoolData := domain.consumeMData == mkConst ``Bool
      let domainSort ← Meta.inferType domain
      let isProof ← Meta.isDefEq domainSort (mkSort .zero)
      unless isPropData || isNatData || isListNatData || isArrayNatData || isBoolData || isProof do
        return .error "only proposition parameters, Nat/Bool/List Nat/Array Nat data parameters, and implication premises are supported"
      Meta.withLocalDecl name binderInfo domain fun fvar => do
        if isPropData || isNatData || isListNatData || isArrayNatData || isBoolData then
          let binder : StrictProofBinder := {
            fvarId := fvar.fvarId!, valueName := s!"x{dataNames.size}", proofName := none }
          strictCertSource? env (codomain.instantiate1 fvar) (proofBody.instantiate1 fvar)
            (context.push binder) (dataNames.push binder.valueName)
            (if isPropData then propNames.push binder.valueName else propNames)
            (if isNatData then natNames.push binder.valueName else natNames)
            (if isListNatData then listNames.push binder.valueName else listNames)
            (if isArrayNatData then arrayNames.push binder.valueName else arrayNames)
            (if isBoolData then boolNames.push binder.valueName else boolNames) assumptions
        else
          let premise ← strictCertFormula? context domain
          match premise with
          | .error error => return .error s!"unsupported implication premise: {error}"
          | .ok premiseFormula =>
              let binder : StrictProofBinder := {
                fvarId := fvar.fvarId!, valueName := "()",
                proofName := some s!"H{assumptions.size}" }
              strictCertSource? env (codomain.instantiate1 fvar) (proofBody.instantiate1 fvar)
                (context.push binder) dataNames propNames natNames listNames arrayNames boolNames (assumptions.push premiseFormula)
  | target, .letE name domain value body _ => do
      if domain.consumeMData == mkConst ``Nat then
        match ← strictCertNatTerm? context value with
        | .error error => return .error error
        | .ok natValue =>
            Meta.withLetDecl name domain value fun fvar => do
              let binder : StrictProofBinder := {
                fvarId := fvar.fvarId!, valueName := "", proofName := none, natValue := some natValue }
              strictCertSource? env target (body.instantiate1 fvar) (context.push binder)
                dataNames propNames natNames listNames arrayNames boolNames assumptions
      else
        return .error "source proof let binder is outside the exact supported Nat carrier"
  | .forallE .., _ => return .error "source proof does not preserve declaration binder structure"
  | _, .lam .. => return .error "source proof has an extra lambda"
  | target, source => do
      let conclusion ← strictCertFormula? context target
      match conclusion with
      | .error error => return .error s!"unsupported conclusion: {error}"
      | .ok conclusionFormula =>
          let mut formula := conclusionFormula
          for premise in assumptions.reverse do formula := .imp premise formula
          let sourceProof ← strictCertProof? env context target source
          match sourceProof with
          | .error error => return .error error
          | .ok body =>
              let mut term := body
              for _ in assumptions do term := .lam term
              return .ok { formula, proof := term, dataNames, propNames, natNames, listNames, arrayNames, boolNames }

private partial def strictCertNatText (index : Nat) : String :=
  if index == 0 then "0" else s!"(Suc {strictCertNatText (index - 1)})"

private partial def strictCertNatTermText : StrictCertNatTerm → String
  | .variable index => s!"SCNatVariable ({strictCertNatText index})"
  | .zero => "SCNatZero"
  | .ofNat value => s!"SCNatOfNat {value}"
  | .literal value => s!"SCNatLiteral {value}"
  | .succ term => s!"SCNatSuccessor ({strictCertNatTermText term})"

private partial def strictCertListTermText : StrictCertListTerm → String
  | .variable index => s!"SCListVariable ({strictCertNatText index})"

private partial def strictCertArrayTermText : StrictCertArrayTerm → String
  | .variable index => s!"SCArrayVariable ({strictCertNatText index})"

private def strictCertStringTermText : StrictCertStringTerm → String
  | .literal scalars => "SCStringLiteral [" ++ String.intercalate ", " (scalars.toList.map toString) ++ "]"

private partial def strictCertBoolTermText : StrictCertBoolTerm → String
  | .variable index => s!"SCBoolVariable ({strictCertNatText index})"
  | .literal true => "SCBoolLiteral True"
  | .literal false => "SCBoolLiteral False"

private partial def strictCertFormulaText : StrictCertFormula → String
  | .atom index => s!"SCAtom {strictCertNatText index}"
  | .true => "SCTrue"
  | .false => "SCFalse"
  | .natEq left right => s!"SCNatEq ({strictCertNatTermText left}) ({strictCertNatTermText right})"
  | .boolEq left right => s!"SCBoolEq ({strictCertBoolTermText left}) ({strictCertBoolTermText right})"
  | .listEq left right => s!"SCListEq ({strictCertListTermText left}) ({strictCertListTermText right})"
  | .arrayEq left right => s!"SCArrayEq ({strictCertArrayTermText left}) ({strictCertArrayTermText right})"
  | .stringEq left right => s!"SCStringEq ({strictCertStringTermText left}) ({strictCertStringTermText right})"
  | .propEq left right => s!"SCPropEq ({strictCertFormulaText left}) ({strictCertFormulaText right})"
  | .propEqTrue proposition => s!"SCPropEqTrue ({strictCertFormulaText proposition})"
  | .imp left right => s!"SCImp ({strictCertFormulaText left}) ({strictCertFormulaText right})"
  | .and left right => s!"SCAnd ({strictCertFormulaText left}) ({strictCertFormulaText right})"
  | .or left right => s!"SCOr ({strictCertFormulaText left}) ({strictCertFormulaText right})"
  | .iff left right => s!"SCAnd (SCImp ({strictCertFormulaText left}) ({strictCertFormulaText right})) (SCImp ({strictCertFormulaText right}) ({strictCertFormulaText left}))"

private partial def strictCertProofText : StrictCertProof → String
  | .hyp index => s!"SCHyp {strictCertNatText index}"
  | .trueIntro => "SCTrueIntro"
  | .trivial => "SCTrueIntro"
  | .rflNatRefl term => s!"SCNatRefl ({strictCertNatTermText term})"
  | .boolRefl term => s!"SCBoolRefl ({strictCertBoolTermText term})"
  | .listRefl term => s!"SCListRefl ({strictCertListTermText term})"
  | .listEqRefl term => s!"SCListRefl ({strictCertListTermText term})"
  | .arrayRefl term => s!"SCArrayRefl ({strictCertArrayTermText term})"
  | .arrayEqRefl term => s!"SCArrayRefl ({strictCertArrayTermText term})"
  | .stringRefl term => s!"SCStringRefl ({strictCertStringTermText term})"
  | .stringRfl term => s!"SCStringRefl ({strictCertStringTermText term})"
  | .dependency _ _ proof => strictCertProofText proof
  | .falseElim target proof => s!"SCFalseElim ({strictCertFormulaText target}) ({strictCertProofText proof})"
  | .id proof => s!"SCId ({strictCertProofText proof})"
  | .natRefl term => s!"SCNatRefl ({strictCertNatTermText term})"
  | .natSuccCongr proof => s!"SCNatSuccCongr ({strictCertProofText proof})"
  | .natSymm left right proof =>
      s!"SCNatSymm ({strictCertNatTermText left}) ({strictCertNatTermText right}) ({strictCertProofText proof})"
  | .natTrans left middle right leftProof rightProof =>
      s!"SCNatTrans ({strictCertNatTermText left}) ({strictCertNatTermText middle}) ({strictCertNatTermText right}) ({strictCertProofText leftProof}) ({strictCertProofText rightProof})"
  | .propMpr left right equalityProof argumentProof =>
      s!"SCPropMpr ({strictCertFormulaText left}) ({strictCertFormulaText right}) ({strictCertProofText equalityProof}) ({strictCertProofText argumentProof})"
  | .propMp left right equalityProof argumentProof =>
      s!"SCPropMp ({strictCertFormulaText left}) ({strictCertFormulaText right}) ({strictCertProofText equalityProof}) ({strictCertProofText argumentProof})"
  | .eqSelf proof => s!"SCEqSelf ({strictCertProofText proof})"
  | .ofEqTrue proof => s!"SCOfEqTrue ({strictCertProofText proof})"
  | .lam body => s!"SCLam ({strictCertProofText body})"
  | .app domain function argument =>
      s!"SCApp ({strictCertFormulaText domain}) ({strictCertProofText function}) ({strictCertProofText argument})"
  | .andIntro left right => s!"SCAndIntro ({strictCertProofText left}) ({strictCertProofText right})"
  | .andLeft left right proof =>
      s!"SCAndLeft ({strictCertFormulaText left}) ({strictCertFormulaText right}) ({strictCertProofText proof})"
  | .andRight left right proof =>
      s!"SCAndRight ({strictCertFormulaText left}) ({strictCertFormulaText right}) ({strictCertProofText proof})"
  | .orLeft left right proof =>
      s!"SCOrLeft ({strictCertFormulaText left}) ({strictCertFormulaText right}) ({strictCertProofText proof})"
  | .orRight left right proof =>
      s!"SCOrRight ({strictCertFormulaText left}) ({strictCertFormulaText right}) ({strictCertProofText proof})"
  | .iffIntro _ _ forward backward =>
      s!"SCAndIntro ({strictCertProofText forward}) ({strictCertProofText backward})"

private partial def strictCertHasIff : StrictCertFormula → Bool
  | .iff _ _ => true
  | .imp left right | .and left right | .or left right =>
      strictCertHasIff left || strictCertHasIff right
  | .propEq left right => strictCertHasIff left || strictCertHasIff right
  | .propEqTrue proposition => strictCertHasIff proposition
  | _ => false

private def strictCertListGoalText (listNames : Array String) : StrictCertListTerm → Except String String
  | .variable index =>
      match listNames[index]? with
      | some name => .ok name
      | none => .error "certificate List Nat term has no source List Nat binder"

private def strictCertArrayGoalText (arrayNames : Array String) : StrictCertArrayTerm → Except String String
  | .variable index =>
      match arrayNames[index]? with
      | some name => .ok name
      | none => .error "certificate Array Nat term has no source Array Nat binder"

private def strictCertStringGoalText : StrictCertStringTerm → String
  | .literal scalars => strictCertStringTermText (.literal scalars)


private def strictCertBoolGoalText (boolNames : Array String) : StrictCertBoolTerm → Except String String
  | .variable index =>
      match boolNames[index]? with
      | some name => .ok name
      | none => .error "certificate Bool term has no source Bool binder"
  | .literal true => .ok "True"
  | .literal false => .ok "False"

private partial def strictCertGoalBodyText (propNames natNames listNames arrayNames boolNames : Array String) :
    StrictCertFormula → Except String String
  | .atom index =>
      match propNames[index]? with
      | some name => .ok name
      | none => .error "certificate atom has no source proposition binder"
  | .true => .ok "True"
  | .false => .ok "False"
  | .natEq left right => do
      let leftText ← strictCertNatGoalText natNames left
      let rightText ← strictCertNatGoalText natNames right
      return s!"({leftText} = {rightText})"
  | .boolEq left right => do
      let leftText ← strictCertBoolGoalText boolNames left
      let rightText ← strictCertBoolGoalText boolNames right
      return s!"({leftText} = {rightText})"
  | .listEq left right => do
      let leftText ← strictCertListGoalText listNames left
      let rightText ← strictCertListGoalText listNames right
      return s!"({leftText} = {rightText})"
  | .arrayEq left right => do
      let leftText ← strictCertArrayGoalText arrayNames left
      let rightText ← strictCertArrayGoalText arrayNames right
      return s!"({leftText} = {rightText})"
  | .stringEq left right =>
      return s!"({strictCertStringGoalText left} = {strictCertStringGoalText right})"
  | .propEq left right => do
      let leftText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames left
      let rightText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames right
      return s!"({leftText} = {rightText})"
  | .propEqTrue proposition => do
      let propositionText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames proposition
      return s!"({propositionText} = True)"
  | .imp left right => do
      let leftText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames left
      let rightText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames right
      return s!"({leftText} \\<longrightarrow> {rightText})"
  | .and left right => do
      let leftText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames left
      let rightText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames right
      return s!"({leftText} \\<and> {rightText})"
  | .or left right => do
      let leftText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames left
      let rightText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames right
      return s!"({leftText} \\<or> {rightText})"
  | .iff left right => do
      let leftText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames left
      let rightText ← strictCertGoalBodyText propNames natNames listNames arrayNames boolNames right
      return s!"({leftText} \\<longleftrightarrow> {rightText})"

private def strictCertIsabellePreamble : String :=
  "datatype strict_cert_nat = SCNatVariable nat | SCNatZero | SCNatOfNat nat | SCNatLiteral nat | SCNatSuccessor strict_cert_nat\n" ++
  "datatype strict_cert_list = SCListVariable nat\n" ++
  "datatype strict_cert_array = SCArrayVariable nat\n" ++
  "datatype strict_cert_bool = SCBoolVariable nat | SCBoolLiteral bool\n" ++
  "datatype strict_cert_string = SCStringLiteral \"nat list\"\n" ++
  "datatype strict_cert_formula = SCAtom nat | SCTrue | SCFalse | SCNatEq strict_cert_nat strict_cert_nat | SCBoolEq strict_cert_bool strict_cert_bool | SCListEq strict_cert_list strict_cert_list | SCArrayEq strict_cert_array strict_cert_array | SCStringEq strict_cert_string strict_cert_string | SCPropEq strict_cert_formula strict_cert_formula | SCPropEqTrue strict_cert_formula | SCImp strict_cert_formula strict_cert_formula | SCAnd strict_cert_formula strict_cert_formula | SCOr strict_cert_formula strict_cert_formula\n" ++
  "datatype strict_cert_proof = SCHyp nat | SCTrueIntro | SCFalseElim strict_cert_formula strict_cert_proof | SCId strict_cert_proof | SCNatRefl strict_cert_nat | SCNatSuccCongr strict_cert_proof | SCBoolRefl strict_cert_bool | SCListRefl strict_cert_list | SCArrayRefl strict_cert_array | SCStringRefl strict_cert_string | SCNatSymm strict_cert_nat strict_cert_nat strict_cert_proof | SCNatTrans strict_cert_nat strict_cert_nat strict_cert_nat strict_cert_proof strict_cert_proof | SCPropMpr strict_cert_formula strict_cert_formula strict_cert_proof strict_cert_proof | SCPropMp strict_cert_formula strict_cert_formula strict_cert_proof strict_cert_proof | SCEqSelf strict_cert_proof | SCOfEqTrue strict_cert_proof | SCLam strict_cert_proof | SCApp strict_cert_formula strict_cert_proof strict_cert_proof | SCAndIntro strict_cert_proof strict_cert_proof | SCAndLeft strict_cert_formula strict_cert_formula strict_cert_proof | SCAndRight strict_cert_formula strict_cert_formula strict_cert_proof | SCOrLeft strict_cert_formula strict_cert_formula strict_cert_proof | SCOrRight strict_cert_formula strict_cert_formula strict_cert_proof\n" ++

  "fun strict_cert_nat_closed_value :: \"strict_cert_nat \\<Rightarrow> nat option\" where\n" ++
  "  \"strict_cert_nat_closed_value SCNatZero = Some 0\"\n" ++
  "| \"strict_cert_nat_closed_value (SCNatOfNat n) = Some n\"\n" ++
  "| \"strict_cert_nat_closed_value (SCNatLiteral n) = Some n\"\n" ++
  "| \"strict_cert_nat_closed_value (SCNatSuccessor n) = map_option Suc (strict_cert_nat_closed_value n)\"\n" ++
  "| \"strict_cert_nat_closed_value (SCNatVariable n) = None\"\n" ++
  "fun strict_cert_check :: \"strict_cert_formula list \\<Rightarrow> strict_cert_proof \\<Rightarrow> strict_cert_formula \\<Rightarrow> bool\" where\n" ++
  "  \"strict_cert_check G (SCHyp n) A = (n < length G \\<and> nth G n = A)\"\n" ++
  "| \"strict_cert_check G SCTrueIntro A = (A = SCTrue)\"\n" ++
  "| \"strict_cert_check G (SCFalseElim A p) B = (A = B \\<and> strict_cert_check G p SCFalse)\"\n" ++
  "| \"strict_cert_check G (SCId p) A = strict_cert_check G p A\"\n" ++
  "| \"strict_cert_check G (SCNatRefl n) (SCNatEq left right) = (left = n \\<and> right = n \\<or> (\\<exists>v. strict_cert_nat_closed_value left = Some v \\<and> strict_cert_nat_closed_value right = Some v \\<and> strict_cert_nat_closed_value n = Some v))\"\n" ++
  "| \"strict_cert_check G (SCNatRefl n) A = False\"\n" ++
  "| \"strict_cert_check G (SCNatSuccCongr p) (SCNatEq (SCNatSuccessor left) (SCNatSuccessor right)) = strict_cert_check G p (SCNatEq left right)\"\n" ++
  "| \"strict_cert_check G (SCNatSuccCongr p) A = False\"\n" ++
  "| \"strict_cert_check G (SCBoolRefl b) (SCBoolEq left right) = (left = b \\<and> right = b)\"\n" ++
  "| \"strict_cert_check G (SCBoolRefl b) A = False\"\n" ++
  "| \"strict_cert_check G (SCListRefl xs) (SCListEq left right) = (left = xs \\<and> right = xs)\"\n" ++
  "| \"strict_cert_check G (SCListRefl xs) A = False\"\n" ++
  "| \"strict_cert_check G (SCArrayRefl xs) (SCArrayEq left right) = (left = xs \\<and> right = xs)\"\n" ++
  "| \"strict_cert_check G (SCArrayRefl xs) A = False\"\n" ++
  "| \"strict_cert_check G (SCStringRefl s) (SCStringEq left right) = (left = s \\<and> right = s)\"\n" ++
  "| \"strict_cert_check G (SCStringRefl s) A = False\"\n" ++
  "| \"strict_cert_check G (SCNatSymm left right p) (SCNatEq outLeft outRight) = (outLeft = right \\<and> outRight = left \\<and> strict_cert_check G p (SCNatEq left right))\"\n" ++
  "| \"strict_cert_check G (SCNatSymm left right p) A = False\"\n" ++
  "| \"strict_cert_check G (SCNatTrans left middle right p q) (SCNatEq outLeft outRight) = (outLeft = left \\<and> outRight = right \\<and> strict_cert_check G p (SCNatEq left middle) \\<and> strict_cert_check G q (SCNatEq middle right))\"\n" ++
  "| \"strict_cert_check G (SCNatTrans left middle right p q) A = False\"\n" ++
  "| \"strict_cert_check G (SCPropMpr P Q h q) A = (A = P \\<and> strict_cert_check G h (SCPropEq P Q) \\<and> strict_cert_check G q Q)\"\n" ++
  "| \"strict_cert_check G (SCPropMp P Q h p) A = (A = Q \\<and> strict_cert_check G h (SCPropEq P Q) \\<and> strict_cert_check G p P)\"\n" ++
  "| \"strict_cert_check G (SCEqSelf p) (SCPropEqTrue A) = strict_cert_check G p A\"\n" ++
  "| \"strict_cert_check G (SCEqSelf p) A = False\"\n" ++
  "| \"strict_cert_check G (SCOfEqTrue p) A = strict_cert_check G p (SCPropEqTrue A)\"\n" ++
  "| \"strict_cert_check G (SCLam p) (SCImp A B) = strict_cert_check (A # G) p B\"\n" ++
  "| \"strict_cert_check G (SCLam p) (SCAnd A B) = False\"\n" ++
  "| \"strict_cert_check G (SCApp A f x) B = (strict_cert_check G f (SCImp A B) \\<and> strict_cert_check G x A)\"\n" ++
  "| \"strict_cert_check G (SCAndIntro p q) (SCAnd A B) = (strict_cert_check G p A \\<and> strict_cert_check G q B)\"\n" ++
  "| \"strict_cert_check G (SCAndIntro p q) A = False\"\n" ++
  "| \"strict_cert_check G (SCAndLeft A B p) C = (C = A \\<and> strict_cert_check G p (SCAnd A B))\"\n" ++
  "| \"strict_cert_check G (SCAndRight A B p) C = (C = B \\<and> strict_cert_check G p (SCAnd A B))\"\n" ++
  "| \"strict_cert_check G (SCOrLeft A B p) (SCOr X Y) = (A = X \\<and> B = Y \\<and> strict_cert_check G p A)\"\n" ++
  "| \"strict_cert_check G (SCOrLeft A B p) C = False\"\n" ++
  "| \"strict_cert_check G (SCOrRight A B p) (SCOr X Y) = (A = X \\<and> B = Y \\<and> strict_cert_check G p B)\"\n" ++
  "| \"strict_cert_check G (SCOrRight A B p) C = False\"\n" ++
  "| \"strict_cert_check G (SCLam p) A = False\"\n" ++
  "inductive strict_cert_typing :: \"strict_cert_formula list \\<Rightarrow> strict_cert_proof \\<Rightarrow> strict_cert_formula \\<Rightarrow> bool\" where\n" ++
  "  strict_cert_hyp: \"n < length G \\<Longrightarrow> nth G n = A \\<Longrightarrow> strict_cert_typing G (SCHyp n) A\"\n" ++
  "| strict_cert_true: \"strict_cert_typing G SCTrueIntro SCTrue\"\n" ++
  "| strict_cert_false_elim: \"strict_cert_typing G p SCFalse \\<Longrightarrow> strict_cert_typing G (SCFalseElim A p) A\"\n" ++
  "| strict_cert_id: \"strict_cert_typing G p A \\<Longrightarrow> strict_cert_typing G (SCId p) A\"\n" ++
  "| strict_cert_nat_refl: \"strict_cert_typing G (SCNatRefl n) (SCNatEq n n)\"\n" ++
  "| strict_cert_nat_closed_refl: \"strict_cert_nat_closed_value left = Some v \\<Longrightarrow> strict_cert_nat_closed_value right = Some v \\<Longrightarrow> strict_cert_nat_closed_value n = Some v \\<Longrightarrow> strict_cert_typing G (SCNatRefl n) (SCNatEq left right)\"\n" ++
  "| strict_cert_nat_succ_congr: \"strict_cert_typing G p (SCNatEq left right) \\<Longrightarrow> strict_cert_typing G (SCNatSuccCongr p) (SCNatEq (SCNatSuccessor left) (SCNatSuccessor right))\"\n" ++
  "| strict_cert_bool_refl: \"strict_cert_typing G (SCBoolRefl b) (SCBoolEq b b)\"\n" ++
  "| strict_cert_list_refl: \"strict_cert_typing G (SCListRefl xs) (SCListEq xs xs)\"\n" ++
  "| strict_cert_array_refl: \"strict_cert_typing G (SCArrayRefl xs) (SCArrayEq xs xs)\"\n" ++
  "| strict_cert_string_refl: \"strict_cert_typing G (SCStringRefl s) (SCStringEq s s)\"\n" ++
  "| strict_cert_nat_symm: \"strict_cert_typing G p (SCNatEq left right) \\<Longrightarrow> strict_cert_typing G (SCNatSymm left right p) (SCNatEq right left)\"\n" ++
  "| strict_cert_nat_trans: \"strict_cert_typing G p (SCNatEq left middle) \\<Longrightarrow> strict_cert_typing G q (SCNatEq middle right) \\<Longrightarrow> strict_cert_typing G (SCNatTrans left middle right p q) (SCNatEq left right)\"\n" ++
  "| strict_cert_prop_mpr: \"strict_cert_typing G h (SCPropEq P Q) \\<Longrightarrow> strict_cert_typing G q Q \\<Longrightarrow> strict_cert_typing G (SCPropMpr P Q h q) P\"\n" ++
  "| strict_cert_prop_mp: \"strict_cert_typing G h (SCPropEq P Q) \\<Longrightarrow> strict_cert_typing G p P \\<Longrightarrow> strict_cert_typing G (SCPropMp P Q h p) Q\"\n" ++
  "| strict_cert_eq_self: \"strict_cert_typing G p A \\<Longrightarrow> strict_cert_typing G (SCEqSelf p) (SCPropEqTrue A)\"\n" ++
  "| strict_cert_of_eq_true: \"strict_cert_typing G p (SCPropEqTrue A) \\<Longrightarrow> strict_cert_typing G (SCOfEqTrue p) A\"\n" ++
  "| strict_cert_lam: \"strict_cert_typing (A # G) p B \\<Longrightarrow> strict_cert_typing G (SCLam p) (SCImp A B)\"\n" ++
  "| strict_cert_app: \"strict_cert_typing G f (SCImp A B) \\<Longrightarrow> strict_cert_typing G x A \\<Longrightarrow> strict_cert_typing G (SCApp A f x) B\"\n" ++
  "| strict_cert_and: \"strict_cert_typing G p A \\<Longrightarrow> strict_cert_typing G q B \\<Longrightarrow> strict_cert_typing G (SCAndIntro p q) (SCAnd A B)\"\n" ++
  "| strict_cert_and_left: \"strict_cert_typing G p (SCAnd A B) \\<Longrightarrow> strict_cert_typing G (SCAndLeft A B p) A\"\n" ++
  "| strict_cert_or_left: \"strict_cert_typing G p A \\<Longrightarrow> strict_cert_typing G (SCOrLeft A B p) (SCOr A B)\"\n" ++
  "| strict_cert_or_right: \"strict_cert_typing G p B \\<Longrightarrow> strict_cert_typing G (SCOrRight A B p) (SCOr A B)\"\n" ++
  "| strict_cert_and_right: \"strict_cert_typing G p (SCAnd A B) \\<Longrightarrow> strict_cert_typing G (SCAndRight A B p) B\"\n" ++
  "lemma strict_cert_check_sound: \"strict_cert_check G p A \\<Longrightarrow> strict_cert_typing G p A\"\n" ++
  "proof (induction p arbitrary: G A)\n" ++
  "  case (SCHyp n)\n" ++
  "  then show ?case by (auto intro: strict_cert_typing.strict_cert_hyp)\n" ++
  "next\n" ++
  "  case SCTrueIntro\n" ++
  "  then show ?case by (auto intro: strict_cert_typing.strict_cert_true)\n" ++
  "next\n" ++
  "  case (SCFalseElim A p)\n" ++
  "  then show ?case by (auto intro: strict_cert_typing.strict_cert_false_elim)\n" ++
  "next\n" ++
  "  case (SCId p)\n" ++
  "  then show ?case by (auto intro: strict_cert_typing.strict_cert_id)\n" ++
  "next\n" ++
  "  case (SCNatRefl n)\n" ++
  "  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_nat_refl strict_cert_typing.strict_cert_nat_closed_refl)\n" ++
  "next\n" ++
  "  case (SCNatSuccCongr p)\n" ++
  "  then show ?case\n" ++
  "  proof (cases A)\n" ++
  "    case (SCNatEq left right)\n" ++
  "    then show ?thesis using SCNatSuccCongr by (cases left; cases right) (auto intro: strict_cert_typing.strict_cert_nat_succ_congr)\n" ++
  "  qed (use SCNatSuccCongr in auto)\n" ++
  "next\n" ++
  "  case (SCBoolRefl b)\n" ++
  "  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_bool_refl)\n" ++
  "next\n" ++
  "  case (SCListRefl xs)\n" ++
  "  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_list_refl)\n" ++
  "next\n" ++
  "  case (SCArrayRefl xs)\n" ++
  "  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_array_refl)\n" ++
  "next\n" ++
  "  case (SCStringRefl s)\n" ++
  "  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_string_refl)\n" ++
  "next\n" ++
  "  case (SCNatSymm left right p)\n" ++
  "  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_nat_symm)\n" ++
  "next\n" ++
  "  case (SCNatTrans left middle right p q)\n" ++
  "  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_nat_trans)\n" ++
  "next\n" ++
  "  case (SCPropMpr P Q h q)\n" ++
  "  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_prop_mpr)\n" ++
  "next\n" ++
  "  case (SCPropMp P Q h p)\n" ++
  "  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_prop_mp)\n" ++
  "next\n" ++
  "  case (SCEqSelf p)\n" ++
  "  then show ?case by (cases A) (auto intro: strict_cert_typing.strict_cert_eq_self)\n" ++
  "next\n" ++
  "  case (SCOfEqTrue p)\n" ++
  "  then show ?case by (auto intro: strict_cert_typing.strict_cert_of_eq_true)\n" ++
  "next\n" ++
  "  case (SCLam p)\n" ++
  "  then show ?case\n" ++
  "  proof (cases A)\n" ++
  "    case (SCAtom n)\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case SCTrue\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case SCFalse\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case (SCNatEq n m)\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case (SCBoolEq n m)\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case (SCListEq n m)\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case (SCArrayEq n m)\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case (SCStringEq n m)\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case (SCPropEq B C)\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case (SCPropEqTrue B)\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case (SCAnd B C)\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case (SCOr B C)\n" ++
  "    then show ?thesis using SCLam.prems by simp\n" ++
  "  next\n" ++
  "    case (SCImp B C)\n" ++
  "    have body: \"strict_cert_typing (B # G) p C\"\n" ++
  "      using SCLam.IH[of \"B # G\" C] SCLam.prems SCImp by simp\n" ++
  "    show ?thesis using strict_cert_typing.strict_cert_lam[OF body] SCImp by simp\n" ++
  "  qed\n" ++
  "next\n" ++
  "  case (SCApp A f x)\n" ++
  "  then show ?case by (auto intro: strict_cert_typing.strict_cert_app)\n" ++
  "next\n" ++
  "  case (SCAndIntro p q)\n" ++
  "  show ?case\n" ++
  "  proof (cases A)\n" ++
  "    case (SCAtom n)\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case SCTrue\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case SCFalse\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case (SCNatEq n m)\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case (SCBoolEq n m)\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case (SCListEq n m)\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case (SCArrayEq n m)\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case (SCStringEq n m)\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case (SCPropEq B C)\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case (SCPropEqTrue B)\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case (SCImp B C)\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case (SCOr B C)\n" ++
  "    then show ?thesis using SCAndIntro.prems by simp\n" ++
  "  next\n" ++
  "    case (SCAnd B C)\n" ++
  "    have left: \"strict_cert_typing G p B\"\n" ++
  "      using SCAndIntro.IH(1)[of G B] SCAndIntro.prems SCAnd by simp\n" ++
  "    have right: \"strict_cert_typing G q C\"\n" ++
  "      using SCAndIntro.IH(2)[of G C] SCAndIntro.prems SCAnd by simp\n" ++
  "    show ?thesis using strict_cert_typing.strict_cert_and[OF left right] SCAnd by simp\n" ++
  "  qed\n" ++
  "next\n" ++
  "  case (SCAndLeft A B p)\n" ++
  "  then show ?case by (auto intro: strict_cert_typing.strict_cert_and_left)\n" ++
  "next\n" ++
  "  case (SCAndRight A B p)\n" ++
  "  then show ?case by (auto intro: strict_cert_typing.strict_cert_and_right)\n" ++
  "next\n" ++
  "  case (SCOrLeft A B p)\n" ++
  "  then show ?case by (cases A) (auto simp: strict_cert_check.simps intro: strict_cert_typing.strict_cert_or_left)\n" ++
  "next\n" ++
  "  case (SCOrRight A B p)\n" ++
  "  then show ?case by (cases A) (auto simp: strict_cert_check.simps intro: strict_cert_typing.strict_cert_or_right)\n" ++
  "qed\n" ++
  "lemma strict_cert_bad_slot_rejected: \"\\<not> strict_cert_check [] (SCHyp 2) (SCAtom 0)\" by simp\n" ++
  "lemma strict_cert_bad_app_argument_rejected: \"\\<not> strict_cert_check [SCAtom 0, SCImp (SCAtom 1) (SCAtom 0)] (SCApp (SCAtom 1) (SCHyp 1) (SCHyp 0)) (SCAtom 0)\" by simp\n" ++
  "lemma strict_cert_bad_false_elim_rejected: \"\\<not> strict_cert_check [SCFalse] (SCFalseElim (SCAtom 0) (SCHyp 0)) (SCAtom 1)\" by simp\n" ++
  "lemma strict_cert_bad_id_rejected: \"\\<not> strict_cert_check [] (SCId (SCHyp 0)) (SCAtom 0)\" by simp\n" ++
  "lemma strict_cert_bad_nat_refl_rejected: \"\\<not> strict_cert_check [] (SCNatRefl (SCNatLiteral 0)) (SCNatEq (SCNatLiteral 0) (SCNatLiteral 1))\" by simp\n" ++
  "lemma strict_cert_bad_bool_refl_rejected: \"\\<not> strict_cert_check [] (SCBoolRefl (SCBoolLiteral True)) (SCBoolEq (SCBoolLiteral True) (SCBoolLiteral False))\" by simp\n" ++
  "lemma strict_cert_bad_nat_symm_rejected: \"\\<not> strict_cert_check [SCNatEq (SCNatLiteral 0) (SCNatLiteral 1)] (SCNatSymm (SCNatLiteral 0) (SCNatLiteral 1) (SCHyp 0)) (SCNatEq (SCNatLiteral 1) (SCNatLiteral 2))\" by simp\n" ++
  "lemma strict_cert_bad_nat_trans_middle_rejected: \"\\<not> strict_cert_check [SCNatEq (SCNatLiteral 0) (SCNatLiteral 1), SCNatEq (SCNatLiteral 2) (SCNatLiteral 3)] (SCNatTrans (SCNatLiteral 0) (SCNatLiteral 1) (SCNatLiteral 3) (SCHyp 0) (SCHyp 1)) (SCNatEq (SCNatLiteral 0) (SCNatLiteral 3))\" by simp\n" ++
  "lemma strict_cert_bad_prop_mpr_rejected: \"\\<not> strict_cert_check [SCPropEq (SCAtom 0) (SCAtom 1), SCAtom 1] (SCPropMpr (SCAtom 0) (SCAtom 1) (SCHyp 0) (SCHyp 1)) (SCAtom 1)\" by simp\n" ++
  "lemma strict_cert_bad_prop_mp_rejected: \"\\<not> strict_cert_check [SCPropEq (SCAtom 0) (SCAtom 1), SCAtom 0] (SCPropMp (SCAtom 0) (SCAtom 1) (SCHyp 0) (SCHyp 1)) (SCAtom 0)\" by simp\n" ++
  "fun strict_cert_nat_value :: \"nat list \\<Rightarrow> strict_cert_nat \\<Rightarrow> nat\" where\n" ++
  "  \"strict_cert_nat_value xs (SCNatVariable n) = nth xs n\"\n" ++
  "| \"strict_cert_nat_value xs SCNatZero = 0\"\n| \"strict_cert_nat_value xs (SCNatOfNat n) = n\"\n| \"strict_cert_nat_value xs (SCNatLiteral n) = n\"\n| \"strict_cert_nat_value xs (SCNatSuccessor n) = Suc (strict_cert_nat_value xs n)\"\n" ++
  "lemma strict_cert_nat_closed_value_correct: \"strict_cert_nat_closed_value t = Some n \\<Longrightarrow> strict_cert_nat_value xs t = n\"\nproof (induction t arbitrary: n)\n  case (SCNatVariable i)\n  then show ?case by simp\nnext\n  case SCNatZero\n  then show ?case by simp\nnext\n  case (SCNatOfNat k)\n  then show ?case by simp\nnext\n  case (SCNatLiteral k)\n  then show ?case by simp\nnext\n  case (SCNatSuccessor t)\n  show ?case\n  proof (cases \"strict_cert_nat_closed_value t\")\n    case None\n    then show ?thesis using SCNatSuccessor.prems by simp\n  next\n    case (Some k)\n    have \"strict_cert_nat_value xs t = k\" using SCNatSuccessor.IH[OF Some] .\n    moreover have \"n = Suc k\" using SCNatSuccessor.prems Some by simp\n    ultimately show ?thesis by simp\n  qed\nqed\n" ++
  "fun strict_cert_list_value :: \"nat list list \\<Rightarrow> strict_cert_list \\<Rightarrow> nat list\" where\n" ++
  "  \"strict_cert_list_value ys (SCListVariable n) = nth ys n\"\n" ++
  "fun strict_cert_array_value :: \"strict_cert_array list \\<Rightarrow> strict_cert_array \\<Rightarrow> strict_cert_array\" where\n" ++
  "  \"strict_cert_array_value zs (SCArrayVariable n) = nth zs n\"\n" ++
  "fun strict_cert_bool_value :: \"bool list \\<Rightarrow> strict_cert_bool \\<Rightarrow> bool\" where\n" ++
  "  \"strict_cert_bool_value ws (SCBoolVariable n) = nth ws n\"\n" ++
  "| \"strict_cert_bool_value ws (SCBoolLiteral b) = b\"\n" ++
  "fun strict_cert_holds :: \"(nat \\<Rightarrow> bool) \\<Rightarrow> nat list \\<Rightarrow> nat list list \\<Rightarrow> strict_cert_array list \\<Rightarrow> bool list \\<Rightarrow> strict_cert_formula \\<Rightarrow> bool\" where\n" ++
  "  \"strict_cert_holds r xs ys zs ws (SCAtom n) = r n\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws (SCOr A B) = (strict_cert_holds r xs ys zs ws A \\<or> strict_cert_holds r xs ys zs ws B)\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws (SCNatEq a b) = (strict_cert_nat_value xs a = strict_cert_nat_value xs b)\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws (SCBoolEq a b) = (strict_cert_bool_value ws a = strict_cert_bool_value ws b)\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws (SCListEq a b) = (strict_cert_list_value ys a = strict_cert_list_value ys b)\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws (SCArrayEq a b) = (strict_cert_array_value zs a = strict_cert_array_value zs b)\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws (SCStringEq a b) = (a = b)\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws (SCPropEq A B) = (strict_cert_holds r xs ys zs ws A = strict_cert_holds r xs ys zs ws B)\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws (SCPropEqTrue A) = (strict_cert_holds r xs ys zs ws A = True)\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws (SCImp A B) = (strict_cert_holds r xs ys zs ws A \\<longrightarrow> strict_cert_holds r xs ys zs ws B)\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws (SCAnd A B) = (strict_cert_holds r xs ys zs ws A \\<and> strict_cert_holds r xs ys zs ws B)\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws SCTrue = True\"\n" ++
  "| \"strict_cert_holds r xs ys zs ws SCFalse = False\"\n" ++
  "lemma strict_cert_nat_symm_holds: \"strict_cert_holds r xs ys zs ws (SCNatEq left right) \\<Longrightarrow> strict_cert_holds r xs ys zs ws (SCNatEq right left)\"\n" ++

  "  unfolding strict_cert_holds.simps by (rule HOL.sym)\n" ++
  "lemma strict_cert_nat_trans_holds: \"strict_cert_holds r xs ys zs ws (SCNatEq left middle) \\<Longrightarrow> strict_cert_holds r xs ys zs ws (SCNatEq middle right) \\<Longrightarrow> strict_cert_holds r xs ys zs ws (SCNatEq left right)\"\n" ++
  "  unfolding strict_cert_holds.simps by (rule HOL.trans)\n" ++
  "lemma strict_cert_nat_succ_congr_holds: \"strict_cert_holds r xs ys zs ws (SCNatEq left right) \\<Longrightarrow> strict_cert_holds r xs ys zs ws (SCNatEq (SCNatSuccessor left) (SCNatSuccessor right))\"\n" ++
  "  unfolding strict_cert_holds.simps by simp\n" ++
  "lemma strict_cert_prop_mp_holds: \"strict_cert_holds r xs ys zs ws (SCPropEq P Q) \\<Longrightarrow> strict_cert_holds r xs ys zs ws P \\<Longrightarrow> strict_cert_holds r xs ys zs ws Q\"\n" ++
  "  unfolding strict_cert_holds.simps by blast\n" ++
  "lemma strict_cert_prop_mpr_holds: \"strict_cert_holds r xs ys zs ws (SCPropEq P Q) \\<Longrightarrow> strict_cert_holds r xs ys zs ws Q \\<Longrightarrow> strict_cert_holds r xs ys zs ws P\"\n" ++
  "  unfolding strict_cert_holds.simps by blast\n" ++
  "lemma strict_cert_list_refl_holds: \"strict_cert_holds r xs ys zs ws (SCListEq value value)\" by simp\n" ++
  "lemma strict_cert_array_refl_holds: \"strict_cert_holds r xs ys zs ws (SCArrayEq value value)\" by simp\n" ++
  "lemma strict_cert_bool_refl_holds: \"strict_cert_holds r xs ys zs ws (SCBoolEq b b)\" by simp\n" ++
  "lemma strict_cert_string_refl_holds: \"strict_cert_holds r xs ys zs ws (SCStringEq value value)\" by simp\n" ++
  "lemma strict_cert_typing_sound: \"strict_cert_typing G p A \\<Longrightarrow> (\\<forall>B \\<in> set G. strict_cert_holds r xs ys zs ws B) \\<Longrightarrow> strict_cert_holds r xs ys zs ws A\"\n" ++
  "  by (induction rule: strict_cert_typing.induct) (auto simp: nth_mem strict_cert_nat_closed_value_correct intro: strict_cert_nat_symm_holds strict_cert_nat_trans_holds strict_cert_nat_succ_congr_holds strict_cert_prop_mpr_holds strict_cert_prop_mp_holds strict_cert_list_refl_holds strict_cert_array_refl_holds strict_cert_bool_refl_holds strict_cert_string_refl_holds)\n" ++
  "lemma strict_cert_sound: \"strict_cert_check [] p A \\<Longrightarrow> strict_cert_holds r xs ys zs ws A\"\n" ++
  "  using strict_cert_typing_sound[OF strict_cert_check_sound] by simp\n"

private def strictProofMutationCheck (env : Environment) (ds : DataEnv) : MetaM Bool := do
  let topMismatch ← strictProofTermScript? env ds (mkConst ``False) (mkConst ``True.intro)
  let malformedAnd ← Meta.withLocalDecl `P .default (mkSort .zero) fun p => do
    Meta.withLocalDecl `Q .default (mkSort .zero) fun q => do
      Meta.withLocalDecl `h .default p fun h => do
        let binder : StrictProofBinder := { fvarId := h.fvarId!, valueName := "()", proofName := some "H0" }
        let proof := mkAppN (mkConst ``And.intro) #[p, p, mkFVar h.fvarId!, mkFVar h.fvarId!]
        strictProofTermBody env ds (mkApp2 (mkConst ``And) p q) proof #[binder]
  let malformedCertAndRejected ← Meta.withLocalDecl `P .default (mkSort .zero) fun p => do
    Meta.withLocalDecl `Q .default (mkSort .zero) fun q => do
      Meta.withLocalDecl `h .default p fun h => do
        let context : Array StrictProofBinder := #[
          { fvarId := p.fvarId!, valueName := "x0", proofName := none },
          { fvarId := q.fvarId!, valueName := "x1", proofName := none },
          { fvarId := h.fvarId!, valueName := "()", proofName := some "H0" }]
        let proof := mkAppN (mkConst ``And.intro) #[p, q, mkFVar h.fvarId!, mkFVar h.fvarId!]
        try
          let result ← strictCertProof? env context (mkApp2 (mkConst ``And) p q) proof
          pure (match result with | .error _ => true | .ok _ => false)
        catch _ => pure true
  let malformedCertAppRejected ← Meta.withLocalDecl `P .default (mkSort .zero) fun p => do
    Meta.withLocalDecl `Q .default (mkSort .zero) fun q => do
      Meta.withLocalDecl `hImp .default (mkForall `x .default p q) fun hImp => do
        Meta.withLocalDecl `hQ .default q fun hQ => do
          let context : Array StrictProofBinder := #[
            { fvarId := p.fvarId!, valueName := "x0", proofName := none },
            { fvarId := q.fvarId!, valueName := "x1", proofName := none },
            { fvarId := hImp.fvarId!, valueName := "()", proofName := some "H0" },
            { fvarId := hQ.fvarId!, valueName := "()", proofName := some "H1" }]
          let malformed := mkApp (mkFVar hImp.fvarId!) (mkFVar hQ.fvarId!)
          try
            let result ← strictCertProof? env context q malformed
            pure (match result with | .error _ => true | .ok _ => false)
          catch _ => pure true
  let malformedCertSlotRejected ← Meta.withLocalDecl `P .default (mkSort .zero) fun p => do
    Meta.withLocalDecl `outside .default p fun outside => do
      try
        let result ← strictCertProof? env #[] p (mkFVar outside.fvarId!)
        pure (match result with | .error _ => true | .ok _ => false)
      catch _ => pure true
  let exactNatReflPositive ← Meta.withLocalDecl `n .default (mkConst ``Nat) fun n => do
    let context : Array StrictProofBinder := #[
      { fvarId := n.fvarId!, valueName := "x0", proofName := none }]
    let value := mkFVar n.fvarId!
    let goal := mkAppN (mkConst ``Eq [Level.succ .zero]) #[mkConst ``Nat, value, value]
    let proof := mkAppN (mkConst ``Eq.refl [Level.succ .zero]) #[mkConst ``Nat, value]
    try
      let result ← strictCertProof? env context goal proof
      pure (match result with | .ok (.natRefl (.variable 0)) => true | _ => false)
    catch _ => pure false
  let exactCanonicalNatReflPositive ← do
    let numeral := mkRawNatLit 7
    let ofNat := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Nat) numeral
      (mkApp (mkConst ``instOfNatNat) numeral)
    let goal := mkAppN (mkConst ``Eq [Level.succ .zero]) #[mkConst ``Nat, ofNat, ofNat]
    let proof := mkAppN (mkConst ``Eq.refl [Level.succ .zero]) #[mkConst ``Nat, ofNat]
    let result ← strictCertProof? env #[] goal proof
    pure (match result with | .ok (.natRefl (.ofNat 7)) => true | _ => false)
  let exactRflAliasPositive ← Meta.withLocalDecl `n .default (mkConst ``Nat) fun n => do
    let value := mkFVar n.fvarId!
    let goal := mkAppN (mkConst ``Eq [Level.succ .zero]) #[mkConst ``Nat, value, value]
    let proof := mkAppN (mkConst ``rfl [Level.succ .zero]) #[mkConst ``Nat, value]
    let result ← strictCertProof? env #[{ fvarId := n.fvarId!, valueName := "x0", proofName := none }] goal proof
    pure (strictRflBodyCertified env &&
      (match result with | .ok (.rflNatRefl (.variable 0)) => true | _ => false))
  let malformedRflAliasRejected ← Meta.withLocalDecl `n .default (mkConst ``Nat) fun n => do
    let value := mkFVar n.fvarId!
    let goal := mkAppN (mkConst ``Eq [Level.succ .zero]) #[mkConst ``Nat, value, value]
    let proof := mkAppN (mkConst ``rfl [Level.zero]) #[mkConst ``Nat, value]
    let result ← strictCertProof? env #[{ fvarId := n.fvarId!, valueName := "x0", proofName := none }] goal proof
    pure (match result with | .error _ => true | _ => false)
  let malformedNatReflUniverseRejected ← Meta.withLocalDecl `n .default (mkConst ``Nat) fun n => do
    let value := mkFVar n.fvarId!
    let context : Array StrictProofBinder := #[
      { fvarId := n.fvarId!, valueName := "x0", proofName := none }]
    let goal := mkAppN (mkConst ``Eq [Level.succ .zero]) #[mkConst ``Nat, value, value]
    let proof := mkAppN (mkConst ``Eq.refl [Level.zero]) #[mkConst ``Nat, value]
    try
      let result ← strictCertProof? env context goal proof
      pure (match result with | .error _ => true | _ => false)
    catch _ => pure true
  let malformedComputedNatReflRejected ← Meta.withLocalDecl `n .default (mkConst ``Nat) fun n => do
    let value := mkApp2 (mkConst ``Nat.add) (mkFVar n.fvarId!) (mkNatLit 0)
    let context : Array StrictProofBinder := #[
      { fvarId := n.fvarId!, valueName := "x0", proofName := none }]
    let goal := mkAppN (mkConst ``Eq [Level.succ .zero]) #[mkConst ``Nat, value, value]
    let proof := mkAppN (mkConst ``Eq.refl [Level.succ .zero]) #[mkConst ``Nat, value]
    try
      let result ← strictCertProof? env context goal proof
      pure (match result with | .error _ => true | _ => false)
    catch _ => pure true
  let malformedUniverseHeadsRejected :=
    !strictConstExact (mkConst ``True.intro [Level.zero]) ``True.intro &&
    !strictConstExact (mkConst ``And.intro [Level.zero]) ``And.intro &&
    !strictConstExact (mkConst ``And.left [Level.zero]) ``And.left &&
    !strictConstExact (mkConst ``False.elim [Level.succ .zero]) ``False.elim [Level.zero] &&
    !strictConstExact (mkConst ``id [Level.succ .zero]) ``id [Level.zero]
  let nestedIdWrapperAccepted ← Meta.withLocalDecl `P .default (mkSort .zero) fun p => do
    Meta.withLocalDecl `h .default p fun h => do
      let context : Array StrictProofBinder := #[
        { fvarId := p.fvarId!, valueName := "x0", proofName := none },
        { fvarId := h.fvarId!, valueName := "()", proofName := some "H0" }]
      let nested := mkAppN (mkConst ``id [Level.zero])
        #[p, mkAppN (mkConst ``id [Level.zero]) #[p, mkFVar h.fvarId!]]
      try
        let result ← strictCertProof? env context p nested
        pure (match result with
          | .ok (.id (.id (.hyp 0))) => true
          | _ => false)
      catch _ => pure false
  let malformedPremise ← Meta.withLocalDecl `P .default (mkSort .zero) fun p => do
    Meta.withLocalDecl `Q .default (mkSort .zero) fun q => do
      Meta.withLocalDecl `h .default p fun h => do
        let binder : StrictProofBinder := { fvarId := h.fvarId!, valueName := "()", proofName := some "H0" }
        strictProofTermBody env ds q (mkFVar h.fvarId!) #[binder]
  let malformedRefl ← Meta.withLocalDecl `a (BinderInfo.default) (mkConst ``Nat) fun a => do
    let type := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) (mkFVar a.fvarId!) (mkNatLit 0)
    let proof := mkApp2 (mkConst ``rfl [Level.succ .zero]) (mkConst ``Nat) (mkFVar a.fvarId!)
    strictProofTermBody env ds type proof #[]
  let nonPropEqMpRejected ← try
      Meta.withLocalDecl `A .default (mkSort (.succ .zero)) fun a => do
        Meta.withLocalDecl `B .default (mkSort (.succ .zero)) fun b => do
          let equalityType := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkSort (.succ .zero))
            (mkFVar a.fvarId!) (mkFVar b.fvarId!)
          Meta.withLocalDecl `h .default equalityType fun h => do
            Meta.withLocalDecl `x .default (mkFVar a.fvarId!) fun x => do
              let proof := mkAppN (mkConst ``Eq.mp [Level.succ .zero])
                #[mkFVar a.fvarId!, mkFVar b.fvarId!, mkFVar h.fvarId!, mkFVar x.fvarId!]
              let result ← strictProofTermBody env ds (mkFVar b.fvarId!) proof #[]
              pure (match result with | .error _ => true | .ok _ => false)
    catch _ => pure true
  let wrongEqMpArgumentRejected ← try
      Meta.withLocalDecl `P .default (mkSort .zero) fun p => do
        Meta.withLocalDecl `Q .default (mkSort .zero) fun q => do
          let equalityType := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkSort .zero)
            (mkFVar p.fvarId!) (mkFVar q.fvarId!)
          Meta.withLocalDecl `h .default equalityType fun h => do
            Meta.withLocalDecl `hQ .default (mkFVar q.fvarId!) fun hQ => do
              let proof := mkAppN (mkConst ``Eq.mp [Level.zero])
                #[mkFVar p.fvarId!, mkFVar q.fvarId!, mkFVar h.fvarId!, mkFVar hQ.fvarId!]
              let result ← strictProofTermBody env ds (mkFVar q.fvarId!) proof #[]
              pure (match result with | .error _ => true | .ok _ => false)
    catch _ => pure true
  let malformedDataApp := mkApp (mkConst ``Nat.succ) (mkConst ``Bool.true)
  let malformedDataAppRejected ← match ← strictDataExpr? env #[] malformedDataApp with
    | .error _ => pure true
    | .ok _ => pure false
  let malformedUniverse := mkConst ``Nat.succ [Level.zero]
  let malformedUniverseRejected ← match ← strictDataExpr? env #[] malformedUniverse with
    | .error _ => pure true
    | .ok _ => pure false
  let malformedNatNumeral := mkApp3 (mkConst ``OfNat.ofNat [Level.succ .zero]) (mkConst ``Nat)
    (mkRawNatLit 1) (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 1))
  let malformedNatNumeralRejected ← match ← strictDataExpr? env #[] malformedNatNumeral with
    | .error _ => pure true
    | .ok _ => pure false
  let malformedNestedReflRejected ← try
      let invalidType := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
        malformedDataApp malformedDataApp
      let invalidProof := mkApp2 (mkConst ``rfl [Level.succ .zero]) (mkConst ``Nat) malformedDataApp
      let result ← strictProofTermBody env ds invalidType invalidProof #[]
      pure (match result with | .error _ => true | .ok _ => false)
    catch _ => pure true
  let partialEqSymmDiagnosticSafe :=
    (strictProofHead? env (mkApp (mkConst ``Eq.symm [Level.succ .zero]) (mkConst ``Nat))).isSome
  let gtLtSource := mkAppN (mkConst ``GT.gt [Level.zero])
    #[mkConst ``Nat, mkConst ``instLTNat, mkNatLit 1, mkNatLit 2]
  let gtLtTarget := mkAppN (mkConst ``LT.lt [Level.zero])
    #[mkConst ``Nat, mkConst ``instLTNat, mkNatLit 2, mkNatLit 1]
  let gtLtWrongEndpoint := mkAppN (mkConst ``LT.lt [Level.zero])
    #[mkConst ``Nat, mkConst ``instLTNat, mkNatLit 1, mkNatLit 2]
  let gtLtWrongInstance := mkAppN (mkConst ``LT.lt [Level.zero])
    #[mkConst ``Nat, mkConst ``Nat, mkNatLit 2, mkNatLit 1]
  let gtLtWrongUniverse := mkAppN (mkConst ``LT.lt [Level.succ .zero])
    #[mkConst ``Nat, mkConst ``instLTNat, mkNatLit 2, mkNatLit 1]
  let gtLtMutationSafe := strictGtLtSwap? gtLtSource gtLtTarget &&
    !strictGtLtSwap? gtLtSource gtLtWrongEndpoint && !strictGtLtSwap? gtLtSource gtLtWrongInstance &&
    !strictGtLtSwap? gtLtSource gtLtWrongUniverse
  let idGoal := mkConst ``True
  let idProof := mkAppN (mkConst ``id [Level.zero]) #[idGoal, mkConst ``True.intro]
  let idWrongUniverse := mkAppN (mkConst ``id [Level.succ .zero])
    #[idGoal, mkConst ``True.intro]
  let idWrongTypeArgument := mkAppN (mkConst ``id [Level.zero])
    #[mkConst ``Nat, mkConst ``True.intro]
  let idPositiveAvailable := (strictIdentityArgument? env idProof idGoal).isSome
  let idMutationSafe := idPositiveAvailable == strictIdentityBodyCertified env &&
    (strictIdentityArgument? env idWrongUniverse idGoal).isNone &&
    (strictIdentityArgument? env idWrongTypeArgument idGoal).isNone
  let trivialProof := mkConst ``trivial
  let trivialPositiveAvailable := strictTrivialApplication? env trivialProof (mkConst ``True)
  let trivialMutationSafe := trivialPositiveAvailable == strictTrivialBodyCertified env &&
    !strictTrivialApplication? env (mkConst ``trivial [Level.zero]) (mkConst ``True)
  let reducibleReflRejected ← Meta.withLocalDecl `n (BinderInfo.default) (mkConst ``Nat) fun n => do
    let value := mkApp2 (mkConst ``Nat.add) (mkFVar n.fvarId!) (mkNatLit 0)
    let target := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) value (mkFVar n.fvarId!)
    let proof := mkApp2 (mkConst ``rfl [Level.succ .zero]) (mkConst ``Nat) value
    let binder : StrictProofBinder := { fvarId := n.fvarId!, valueName := "x0", proofName := none }
    let result ← strictProofTermBody env ds target proof #[binder]
    pure (match result with | .error _ => true | .ok _ => false)
  let isRejected : Except String String → Bool
    | .error _ => true
    | .ok _ => false
  pure (isRejected topMismatch && isRejected malformedAnd && isRejected malformedPremise &&
    isRejected malformedRefl && nonPropEqMpRejected && wrongEqMpArgumentRejected &&
    malformedDataAppRejected && malformedUniverseRejected &&
    malformedNatNumeralRejected && malformedNestedReflRejected && reducibleReflRejected &&
    partialEqSymmDiagnosticSafe && gtLtMutationSafe && idMutationSafe && trivialMutationSafe &&
    malformedCertAndRejected && malformedCertAppRejected && malformedCertSlotRejected &&
    malformedUniverseHeadsRejected && nestedIdWrapperAccepted && exactNatReflPositive &&
    exactRflAliasPositive && malformedRflAliasRejected &&
    exactCanonicalNatReflPositive && malformedNatReflUniverseRejected && malformedComputedNatReflRejected)

def render (env : Environment) (survey : Bool) (wanted : Option (Array Nat))
    (recoveredExamples : Array (Name × Nat) := #[]) (recoverySupport : Array Name := #[])
    (statementReplay : Bool := false) (strictProofTerms : Bool := false) : CoreM String := do
  let mut out := if strictProofTerms then
      "theory Replay imports Main begin\nunbundle bit_operations_syntax\n"
    else
      "theory Replay imports Main begin\nunbundle bit_operations_syntax\nlemma residue_mono: \"m dvd n \\<Longrightarrow> x mod m \\<le> x mod n\" for m n x :: nat\n  by (metis mod_mod_cancel mod_less_eq_dividend)\n"
  if strictProofTerms then
    unless ← runMetaBounded 5000 (strictProofMutationCheck env {}) do
      throwError "strict proof mutation rejection self-check failed"
    out := out ++ "(* PROOF_TERM_SELFTEST_REJECT \"invalid-mutation\" \"source proof type mismatch\" *)\n"
  let mut stringPosGetDefined := false
  let mut strictCertificateDefined := false
  let mut count := 0
  let names := env.constants.map₂.toList.map Prod.fst
  let mut ds : DataEnv := DataEnv.extendAll {} env names.toArray
  for n in names.mergeSort Name.lt do
    if let some ext := ds.addTree env n then ds := ext
  if !ds.phantom.isEmpty then
    -- Equation theorems are lazy. Request them only for functions that
    -- recurse on an accepted tree. Keep the original source inventory.
    for n in names do
      let some (.defnInfo d) := env.constants.map₂.find? n | continue
      unless d.levelParams.isEmpty && d.type.isForall &&
          (d.type.bindingDomain! == mkSort (.succ .zero) || d.type.bindingDomain!.isForall) do continue
      if (d.value.find? fun x => match x.constName? with
          | some (.str k "brecOn") => (ds.phantom.find? k).isSome
          | _ => false).isSome then
        try
          discard <| Meta.MetaM.run' (Meta.getEqnsFor? n)
        catch _ => pure ()
    let eqEnv ← getEnv
    for _ in [:2] do
      for n in names.mergeSort Name.lt do
        if let some ext := ds.addTreeOp eqEnv n then
          IO.println s!"TREE {n}"
          ds := ext
    for _ in [:3] do
      for n in names.mergeSort Name.lt do
        if let some ext := ds.addRelation env n then
          IO.println s!"REL {n} {ds.relations}"
          ds := ext
    for n in names.mergeSort Name.lt do
      if let some ext := ds.addInterp eqEnv n then
        IO.println s!"INTERP {n}"
        ds := ext
    if ds.interp.isSome then
      for n in names.mergeSort Name.lt do
        if let some ext := ds.addRelation env n then
          IO.println s!"REL {n} {ds.relations}"
          ds := ext
  for n in names do
    if isClosure env n then
      ds := {ds with symbols := ds.symbols.insert n (mkFVar ⟨.str .anonymous "rtc"⟩)}
  out := out ++ ds.declarations
  let mut strictSourceEnv? : Option Environment := none
  let mut strictSourceEnvAttempted := false
  for n in names.mergeSort Name.lt do
    if recoverySupport.contains n then continue
    let some info := env.find? n | continue
    let stringPosGets := collectStringPosGets info.type
    let hasStringPosGet := !stringPosGets.isEmpty
    let recoveredExampleLine? := (recoveredExamples.find? (·.1 == n)).map (·.2)
    let namedExample := wanted.isSome && info.isDefinition &&
      (match n with | .str _ s => s.startsWith "SurveyExample" | _ => false)
    unless info.isTheorem || namedExample do continue
    let some value := info.value? true | continue
    let mut sourceLine := 0
    if let some lines := wanted then
      let line? ← match recoveredExampleLine? with
        | some line => pure (some line)
        | none => do
          let some ranges ← findDeclarationRangesCore? n | pure none
          let selection := ranges.selectionRange.pos.line
          let start := ranges.range.pos.line
          if lines.contains selection then pure (some selection)
          else if lines.contains start then pure (some start)
          else pure none
      let some line := line? | do
        IO.println s!"UNMAPPED {n}"
        continue
      unless lines.contains line do
        IO.println s!"UNMAPPED {n}"
        continue
      sourceLine := line
      IO.println s!"SOURCE {line} {n}"
    else if n.isInternal then continue
    if strictProofTerms then
      let axs ← collectAxioms n
      if value.hasSorry then
        let why := "proof-hole"
        out := out ++ strictProofRejectComment env n.toString why sourceLine axs info.type value ++ "\n"
        IO.println s!"PROOF_TERM_REJECT {n} {why}"
        continue
      let constants := value.getUsedConstants
      let usesPreludeBody := constants.contains ``Eq.symm || constants.contains ``Eq.trans ||
        constants.contains ``Eq.mp || constants.contains ``Eq.mpr || constants.contains ``rfl
      if usesPreludeBody && !strictSourceEnvAttempted then
        strictSourceEnvAttempted := true
        try
          let opts ← getOptions
          let sourceEnv ← Lean.Core.liftIOCore <| importModules env.header.imports opts env.header.trustLevel
            (level := .private)
          strictSourceEnv? := some sourceEnv
        catch _ => pure ()
      let nameText := strictJsonString n.toString
      let proofAxioms := strictUniqueNames (strictProofAxiomUses value)
      let axiomUsesMatch := proofAxioms == strictUniqueNames axs
      let onlyDeclaredPropext := axs.size == 1 && axs[0]! == ``propext && strictPropextSignatureCertified env
      let propextOnly := onlyDeclaredPropext && proofAxioms == #[``propext]
      if !strictProofHasVisibleEqBodies env strictSourceEnv? value then
        let why := "missing-exported-declaration-body"
        out := out ++ strictProofRejectComment env n.toString why sourceLine axs info.type value ++ "\n"
        IO.println s!"PROOF_TERM_REJECT {n} {why}"
        continue
      if !axiomUsesMatch || (!axs.isEmpty && !propextOnly) then
        let why := if !axs.isEmpty && !onlyDeclaredPropext then "axiom-dependency"
          else "axiom-use-mismatch"
        out := out ++ strictProofRejectComment env n.toString why sourceLine axs info.type value ++ "\n"
        IO.println s!"PROOF_TERM_REJECT {n} {why}"
        continue
      let certificate? ← attemptMetaBounded 5000 do
        strictCertSource? env info.type value #[] #[] #[] #[] #[] #[] #[] #[]
      if let some (.ok certificate) := certificate? then
        let certificateDependencies := strictCertDependencyClosure env strictSourceEnv?
          (strictCertDependencies certificate.proof)
        let certificateUsesPreludeBody := certificateDependencies.contains ``Eq.symm ||
          certificateDependencies.contains ``Eq.trans || certificateDependencies.contains ``Eq.mp || certificateDependencies.contains ``Eq.mpr ||
          certificateDependencies.contains ``rfl
        if certificateUsesPreludeBody && !strictSourceEnvAttempted then
          strictSourceEnvAttempted := true
          try
            let opts ← getOptions
            let sourceEnv ← Lean.Core.liftIOCore <| importModules env.header.imports opts env.header.trustLevel
              (level := .private)
            strictSourceEnv? := some sourceEnv
          catch _ => pure ()
        let certificateDependencies := strictCertDependencyClosure env strictSourceEnv?
          (strictCertDependencies certificate.proof)
        if !strictDependencyNamesHaveVisibleEqBodies env strictSourceEnv? certificateDependencies then
          let why := "missing-exported-declaration-body"
          out := out ++ strictProofRejectComment env n.toString why sourceLine axs info.type value ++ "\n"
          IO.println s!"PROOF_TERM_REJECT {n} {why}"
          continue
        let goalText? ← attemptMetaBounded 5000 (strictProofGoalText info.type #[] true)
        if let some (.ok goalText) := goalText? then
          let lemmaName := s!"l{count}"
          let formulaText := strictCertFormulaText certificate.formula
          let proofTermText := strictCertProofText certificate.proof
          let checkerName := s!"strict_cert_checked_{lemmaName}"
          let bodyGoalText ← match strictCertGoalBodyText certificate.propNames certificate.natNames
              certificate.listNames certificate.arrayNames certificate.boolNames certificate.formula with
            | .ok text => pure text
            | .error _ => continue
          let hasNatAddNormalization := info.type.getUsedConstants.contains ``HAdd.hAdd
          let sourceBodyGoalText := certificate.dataNames.foldl (fun body name =>
            let sort := if certificate.listNames.contains name then "(nat list)"
              else if certificate.arrayNames.contains name then "strict_cert_array"
              else if certificate.natNames.contains name then "nat" else "bool"
            let quantifierPrefix := s!"(\\<forall>{name}::{sort}. "
            if body.startsWith quantifierPrefix then
              ((body.drop quantifierPrefix.length).dropEnd 1).toString else body) goalText
          let letGoalText := certificate.dataNames.reverse.foldl (fun body name =>
            let sort := if certificate.listNames.contains name then "(nat list)"
              else if certificate.arrayNames.contains name then "strict_cert_array"
              else if certificate.natNames.contains name then "nat" else "bool"
            s!"(\\<forall>{name}::{sort}. {body})") bodyGoalText
          let goalText := if strictCertContainsLet info.type && hasNatAddNormalization then goalText
            else if strictCertContainsLet info.type then letGoalText else
            match certificate.formula with
            | .stringEq _ _ => bodyGoalText
            | _ => goalText
          let emittedDataNames := if strictCertContainsLet info.type && hasNatAddNormalization then
              certificate.dataNames.extract 0 (min certificate.dataNames.size (strictCertLeadingDataBinderCount info.type))
            else certificate.dataNames
          let valuation := "(\\<lambda>i. nth [" ++
            String.intercalate ", " (certificate.propNames.map fun name => if emittedDataNames.contains name then name else "True").toList ++ "] i)"
          let natValuation := "[" ++ String.intercalate ", " (certificate.natNames.map fun name => if emittedDataNames.contains name then name else "(0::nat)").toList ++ "]"
          let listValuation := "[" ++ String.intercalate ", " (certificate.listNames.map fun name => if emittedDataNames.contains name then name else "([]::nat list)").toList ++ "]"
          let arrayValuation := "[" ++ String.intercalate ", " (certificate.arrayNames.map fun name => if emittedDataNames.contains name then name else "[]").toList ++ "]"
          let boolValuation := "[" ++ String.intercalate ", " (certificate.boolNames.map fun name => if emittedDataNames.contains name then name else "False").toList ++ "]"
          let listValueUnfolding := if certificate.listNames.isEmpty then "" else " strict_cert_list_value.simps"
          let arrayValueUnfolding := if certificate.arrayNames.isEmpty then "" else " strict_cert_array_value.simps"
          let boolValueUnfolding := " strict_cert_bool_value.simps"
          let fixed := String.intercalate "\n" <| emittedDataNames.toList.map fun name =>
            s!"  fix {name} :: {if certificate.listNames.contains name then "\"(nat list)\"" else if certificate.arrayNames.contains name then "\"strict_cert_array\"" else if certificate.natNames.contains name then "nat" else "bool"}"
          let checker := s!"lemma {checkerName}: \"strict_cert_check [] ({proofTermText}) ({formulaText})\"\n" ++
            "  by (simp add: strict_cert_check.simps)\n"
          let proofStart := if emittedDataNames.isEmpty then "proof -\n" else "proof (rule allI)+\n"
          let normalizationName := s!"strict_cert_normalization_{lemmaName}"
          let useNatAddNormalization := hasNatAddNormalization && sourceBodyGoalText != bodyGoalText
          let normalizationFacts? ← attemptMetaBounded 5000 (strictCertNatAddNormalizationFacts info.type)
          let normalizationFacts := match normalizationFacts? with
            | some (.ok facts) => facts
            | _ => #[]
          if useNatAddNormalization && normalizationFacts.isEmpty then
            let why := match normalizationFacts? with
              | some (.error error) => s!"closed Nat addition normalization witness unavailable: {error}"
              | _ => "closed Nat addition normalization witness unavailable"
            out := out ++ strictProofRejectComment env n.toString why sourceLine axs info.type value ++ "\n"
            IO.println s!"PROOF_TERM_REJECT {n} {why}"
            continue
          let normalization := if !useNatAddNormalization then "" else
            let hasSourceLet := sourceBodyGoalText.contains "let "
            let normalizationFinish := if hasSourceLet then
                s!"\n    unfolding Let_def\n    by ({String.intercalate "; " (normalizationFacts.toList.zipIdx.map fun (_, index) => s!"simp only: {normalizationName}_add_{index}")}; simp only: HOL.simp_thms; rule refl)\n"
              else
                s!" by ({String.intercalate "; " (normalizationFacts.toList.zipIdx.map fun (_, index) => s!"simp only: {normalizationName}_add_{index}")}; rule refl)\n"
            String.join (normalizationFacts.toList.zipIdx.map fun ((source, rules), index) =>
              s!"  have {normalizationName}_add_{index}: \"{source}\" by (simp only: {rules})\n") ++
            s!"  have {normalizationName}: \"({sourceBodyGoalText}) = ({bodyGoalText})\"" ++ normalizationFinish
          let normalizedShow := if useNatAddNormalization then
              if sourceBodyGoalText.contains "let " then
                s!"  show \"{sourceBodyGoalText}\" by (rule iffD2[OF {normalizationName} strict_cert_valid_{lemmaName}])\nqed"
              else
                s!"  show \"{sourceBodyGoalText}\" using strict_cert_valid_{lemmaName} unfolding {normalizationName} .\nqed"
            else if strictCertHasIff certificate.formula then
                s!"  show \"{bodyGoalText}\" using strict_cert_valid_{lemmaName} unfolding iff_conv_conj_imp .\nqed"
              else
                s!"  show \"{bodyGoalText}\" using strict_cert_valid_{lemmaName} .\nqed"
          if !strictCertificateDefined then
            out := out ++ strictCertIsabellePreamble
            strictCertificateDefined := true
          let proof := proofStart ++ fixed ++ "\n" ++ normalization ++
            s!"  have strict_cert_valid_{lemmaName}: \"strict_cert_holds {valuation} {natValuation} {listValuation} {arrayValuation} {boolValuation} ({formulaText})\"\n" ++
            s!"    by (rule strict_cert_sound[OF {checkerName}])\n" ++
            s!"  note strict_cert_valid_{lemmaName} = strict_cert_valid_{lemmaName}[unfolded strict_cert_holds.simps strict_cert_nat_value.simps{listValueUnfolding}{arrayValueUnfolding}{boolValueUnfolding} nth_Cons_Suc nth_Cons_0]\n" ++
            normalizedShow
          let typeExpr := strictCertExprJsonField info.type
          let valueExpr := strictCertExprJsonField value
          let normalizationDependencies := if hasNatAddNormalization then
              #[``instAddNat, ``Nat.add, ``Nat.add._f, ``Nat.add.match_1]
            else #[]
          let dependencyEnv := strictCertDependenciesJsonField env strictSourceEnv? certificate.proof normalizationDependencies
          let formulaJson := strictJsonString formulaText
          let proofJson := strictJsonString proofTermText
          let comment := s!"(* SOURCE_TERM_CERTIFICATE_ACCEPT {nameText} line {sourceLine} lemma {lemmaName} checker {checkerName} expr-schema strict-raw-expr-v1 type-raw-json {typeExpr} value-raw-json {valueExpr} dependency-env-raw-json {dependencyEnv} formula {formulaJson} proof {proofJson} *)"
          let proofComment := s!"(* PROOF_TERM_ACCEPT {nameText} {lemmaName} line {sourceLine} *)"
          out := out ++ checker ++ s!"lemma {lemmaName}: \"{goalText}\"\n{proofComment}\n{comment}\n{proof}\n"
          out := out ++ "ML \\<open>if null (Thm_Deps.all_oracles @{thms " ++ lemmaName ++
            " " ++ checkerName ++ "}) then () else error \"oracle dependency: " ++ lemmaName ++ "\"\\<close>\n"
          IO.println s!"MAP {lemmaName} {n} {axs} true"
          IO.println s!"PROOF_TERM_ACCEPT {n} {lemmaName}"
          IO.println s!"SOURCE_TERM_CERTIFICATE_ACCEPT {n} {lemmaName}"
          count := count + 1
          continue
      let translated? ← attemptMetaBounded 5000
        (strictProofTermTranslation? env ds info.type value)
      match translated? with
      | none =>
          let error := "strict-translation-timeout"
          out := out ++ strictProofRejectComment env n.toString error sourceLine axs info.type value ++ "\n"
          IO.println s!"PROOF_TERM_REJECT {n} {error}"
          continue
      | some (.error error) =>
          out := out ++ strictProofRejectComment env n.toString error sourceLine axs info.type value ++ "\n"
          IO.println s!"PROOF_TERM_REJECT {n} {error}"
          continue
      | some (.ok (goalText, proofText)) =>
          let lemmaName := s!"l{count}"
          let proofComment := s!"(* PROOF_TERM_ACCEPT {nameText} {lemmaName} line {sourceLine} *)"
          out := out ++ s!"lemma {lemmaName}: \"{goalText}\"\n{proofComment}\n  {proofText}\n"
          out := out ++ "ML \\<open>if null (Thm_Deps.all_oracles @{thms " ++ lemmaName ++
            "}) then () else error \"oracle dependency: " ++ lemmaName ++ "\"\\<close>\n"
          IO.println s!"MAP {lemmaName} {n} {axs} true"
          IO.println s!"PROOF_TERM_ACCEPT {n} {lemmaName}"
          count := count + 1
          continue
    let mut deriv := none
    if namedExample then
      let .ok sort := Kernel.check env {} info.type | do
        IO.println s!"REJECT unsupported {n} cannot infer example sort"
        continue
      match Kernel.isDefEq env {} sort (mkSort .zero) with
      | .ok true => pure ()
      | .ok false =>
        deriv := closedDerivation? ds env info.type value
        if deriv.isNone then
          IO.println s!"PROGRAM {n}"
          continue
      | .error _ =>
        IO.println s!"REJECT unsupported {n} cannot decide example sort"
        continue
    let parent := n.getPrefix
    let generated := (env.isConstructor parent && [parent ++ `inj, parent ++ `injEq, parent ++ `sizeOf_spec].contains n) ||
        (n == parent.getPrefix ++ `brecOn.eq)
    if generated && (ds.symbols.contains parent || ds.symbols.contains parent.getPrefix) &&
        (← isAutoDeclOrPrivate_Internal n) then
      IO.println s!"AUX {n} (datatype metadata)"
      continue
    if let .str ctor "sizeOf_spec" := n then
      if let some (.ctorInfo c) := env.find? ctor then
        if (enumSize? env c.induct).isSome && info.type.isAppOfArity ``Eq 3 &&
            info.type.appFn!.appArg!.isAppOfArity ``SizeOf.sizeOf 3 &&
            info.type.appFn!.appArg!.appArg!.isConstOf ctor && !value.hasSorry &&
            (Kernel.isDefEq env {} info.type.appFn!.appArg! info.type.appArg!).toOption == some true then
          IO.println s!"AUX {n} (enum size metadata)"
          continue
    let axs ← collectAxioms n
    let native? := nativeCertificate? env n info.type value
    let nativeBv? := nativeBvDecideCertificate? env n value axs
    if statementReplay then
      let standardAxioms := [``propext, ``Classical.choice, ``Quot.sound]
      let untrusted := axs.filter fun ax => !standardAxioms.contains ax
      IO.println s!"STATEMENT-AXIOMS {n} {String.intercalate "," (untrusted.toList.map toString)}"
    let statementOnly := statementReplay && nativeBv?.isSome &&
      (minMaxCommutativityOperator? info.type).isSome &&
      !statementUsesForbiddenAxiom env info.type
    if let some ax := axs.find? (fun a => native? != some a && ![``propext, ``Classical.choice, ``Quot.sound].contains a) then
      if statementOnly then
        IO.println s!"REJECT axiom {n} forbidden axiom {ax}"
      else
        unless survey do throwError "{n}: forbidden axiom {ax}"
        IO.println s!"REJECT axiom {n} forbidden axiom {ax}"
        continue
    if statementReplay && !statementOnly then continue
    -- Triple.iff is an explicit equivalence conversion. Predicate-transformer
    -- normalization remains defeq-only and tries the pinned simp rules first.
    let tripleLowering? ← if (info.type.find? fun e => e.isAppOf ``Std.WP.Triple).isSome then
        try
          match ← attemptMetaBounded 5000 (lowerTripleType? info.type) with
          | some result => pure result
          | none => pure none
        catch _ => pure none
      else pure none
    let tripleMappingVerified ← match tripleLowering? with
      | some (lowered, evidence) => do
          let expected := mkApp2 (mkConst ``Iff) info.type lowered
          match Kernel.check env {} evidence with
          | .ok evidenceType => pure ((Kernel.isDefEq env {} evidenceType expected).toOption == some true)
          | .error _ => pure false
      | none => pure false
    let taggedProgramAlias ← if tripleMappingVerified then
        try
          match ← attemptMetaBounded 3000 (tripleUsesDefeqProgramAlias? info.type) with
          | some result => pure result
          | none => pure false
        catch _ => pure false
      else pure false
    let rawBaseType := if tripleMappingVerified then
        match tripleLowering? with
        | some (lowered, _) => lowered
        | none => info.type
      else info.type
    let sanitizedBaseType := stripLogicalImplicationMarkers rawBaseType
    let baseType ← try
        match ← attemptMetaBounded 5000
            (markLogicalImplicationsCore 512 sanitizedBaseType) with
        | some marked => pure marked
        | none => pure sanitizedBaseType
      catch _ => pure sanitizedBaseType
    let hasPointwiseOrder := (baseType.find? fun e =>
      e.isAppOfArity ``Lean.Order.PartialOrder.rel 4).isSome
    let baseType ← if hasPointwiseOrder then
        try
          match ← attemptMetaBounded 5000 (PointwiseLattice.normalizePointwiseRelations baseType) with
          | some normalized => pure normalized
          | none => pure baseType
        catch _ => pure baseType
      else pure baseType
    let hasPredTrans := hasPredicateTransformer baseType
    let needsWpReduction := tripleMappingVerified || hasPredTrans
    let mut candidates := #[baseType]
    let mut candidateEqProofs : Array (Expr × Expr) := #[]
    if baseType != sanitizedBaseType then
      candidates := candidates.push sanitizedBaseType
    if needsWpReduction then
      let pinned? ← try
          attemptMetaBounded 20000 do
            let (reduced, eqProof) ← reducePredTransWithProof baseType
            let cleaned := stripLogicalImplicationMarkers reduced
            let candidate ← markLogicalImplicationsCore 512 cleaned
            if tripleMappingVerified ||
                (Kernel.isDefEq env {} baseType candidate).toOption == some true then
              pure (some (candidate, eqProof))
            else pure none
        catch _ => pure none
      let mut reducedCandidates := #[]
      if let some (some (candidate, eqProof)) := pinned? then
        reducedCandidates := reducedCandidates.push candidate
        candidateEqProofs := candidateEqProofs.push (candidate, eqProof)
        let whnf? ← if taggedProgramAlias && hasPredicateTransformer candidate then try
            attemptMetaBounded 20000 do
              let reduced ← reduceTaggedPredTransWhnf 512 candidate
              let cleaned := stripLogicalImplicationMarkers reduced
              let expanded ← markLogicalImplicationsCore 512 cleaned
              let mappingVerified ← if (Kernel.isDefEq env {} candidate expanded).toOption != some true then
                  pure false
                else if tripleMappingVerified then
                  match tripleLowering? with
                  | some (lowered, tripleIff) => do
                      verifyTripleCandidateIff env info.type lowered expanded tripleIff eqProof
                  | none => pure false
                else pure ((Kernel.isDefEq env {} baseType expanded).toOption == some true)
              if mappingVerified then pure (some (expanded, eqProof)) else pure none
          catch _ => pure none
          else pure none
        if let some (some (expanded, expandedProof)) := whnf? then
          if expanded != candidate then
            reducedCandidates := reducedCandidates.push expanded
            candidateEqProofs := candidateEqProofs.push (expanded, expandedProof)
      candidates := reducedCandidates ++ candidates
    let baseMappingVerified ← if tripleMappingVerified then
        match tripleLowering? with
        | some (lowered, tripleIff) => do
            let eqProof? ← if (Kernel.isDefEq env {} lowered baseType).toOption == some true then
                attemptMetaBounded 3000 (Meta.mkEqRefl lowered)
              else pure none
            match eqProof? with
            | some eqProof => verifyTripleCandidateIff env info.type lowered baseType tripleIff eqProof
            | _ => pure false
        | none => pure false
      else pure false
    let mut original : Except String (String × Array (List String × String)) :=
      if !tripleMappingVerified then
        match deriv with
        | some (stmt, _) => .ok (stmt, #[])
        | none => translateType env ds baseType
      else if baseMappingVerified then translateType env ds baseType
      else .error "unverified Triple candidate mapping"
    let mut translationType := baseType
    let mut verifiedCandidates : Array Expr := #[]
    for candidate in candidates do
      let candidateMappingVerified ← if tripleMappingVerified then
          match tripleLowering? with
          | some (lowered, tripleIff) => do
              let eqProof? := (candidateEqProofs.find? fun row => row.1 == candidate).map Prod.snd
              let eqProof? ← match eqProof? with
                | some proof => pure (some proof)
                | none =>
                  if (Kernel.isDefEq env {} lowered candidate).toOption == some true then
                    attemptMetaBounded 3000 (Meta.mkEqRefl lowered)
                  else pure none
              match eqProof? with
              | some proof => verifyTripleCandidateIff env info.type lowered candidate tripleIff proof
              | _ => pure false
          | none => pure false
        else pure true
      if candidateMappingVerified then
        verifiedCandidates := verifiedCandidates.push candidate
      let direct := match deriv with
        | some (stmt, _) =>
          if tripleMappingVerified then
            if candidateMappingVerified then translateType env ds candidate
            else .error "unverified Triple candidate mapping"
          else .ok (stmt, #[])
        | none => if candidateMappingVerified then translateType env ds candidate else .error "unverified Triple candidate mapping"
      if let .ok _ := direct then
        original := direct
        translationType := candidate
        break
    let selectedMappingVerified :=
      selectedCandidateMappingAllowed tripleMappingVerified verifiedCandidates translationType
    let mut ordinary := match original with
      | .ok _ => original
      | .error _ =>
        if needsWpReduction && !selectedMappingVerified then
          .error "unverified selected WP candidate mapping"
        else translateType env ds translationType true
    if let .error _ := ordinary then
      for candidate in candidates do
        if !selectedCandidateMappingAllowed tripleMappingVerified verifiedCandidates candidate then
          continue
        let relaxed := translateType env ds candidate true
        if let .ok _ := relaxed then
          ordinary := relaxed
          translationType := candidate
          break
    if needsWpReduction then
      if let .error _ := ordinary then
        let fallback? ← try
            attemptMetaBounded 20000 do
              let reduced ← reducePredTransWhnf 512 baseType
              let cleaned := stripLogicalImplicationMarkers reduced
              let fallback ← markLogicalImplicationsCore 512 cleaned
              if (Kernel.isDefEq env {} baseType fallback).toOption == some true then
                pure (some fallback)
              else pure none
          catch _ => pure none
        if let some (some fallback) := fallback? then
          let fallbackMappingVerified ← if tripleMappingVerified then
              match tripleLowering? with
              | some (lowered, tripleIff) => do
                  let eqProof? ← if (Kernel.isDefEq env {} lowered fallback).toOption == some true then
                      attemptMetaBounded 3000 (Meta.mkEqRefl lowered)
                    else pure none
                  match eqProof? with
                  | some proof => verifyTripleCandidateIff env info.type lowered fallback tripleIff proof
                  | none => pure false
              | none => pure false
            else pure true
          let direct := match deriv with
            | some (stmt, _) =>
              if tripleMappingVerified then
                if fallbackMappingVerified then translateType env ds fallback
                else .error "unverified Triple fallback mapping"
              else .ok (stmt, #[])
            | none =>
              if !fallbackMappingVerified then .error "unverified Triple fallback mapping"
              else translateType env ds fallback
          let relaxed := if fallbackMappingVerified then
              match direct with
              | .ok _ => direct
              | .error _ => translateType env ds fallback true
            else direct
          if let .ok _ := relaxed then
            if let .error _ := original then original := direct
            ordinary := relaxed
            translationType := fallback
            if fallbackMappingVerified then
              verifiedCandidates := verifiedCandidates.push fallback
    let usesCategoryClass := (info.type.find? fun e => e.isAppOf `CategoryTheory.Category).isSome
    if usesCategoryClass then
      let categoryClassOK ← categoryClassShape? env
      let categoryShapeOK ← if categoryClassOK then categoryProjectionTypeShape env else categoryInheritedShape? env
      if !categoryShapeOK then
        if !survey then throwError "{n}: unsupported CategoryTheory.Category source shape"
        IO.println s!"REJECT unsupported {n} unsupported CategoryTheory.Category source shape"
        continue
    let translated := match ordinary with
      | .ok _ => ordinary
      | .error _ =>
        let tagMappingVerified :=
          selectedCandidateMappingAllowed tripleMappingVerified verifiedCandidates translationType
        if needsWpReduction && !tagMappingVerified then ordinary
        else
          let tagInput := if needsWpReduction then translationType else sanitizedBaseType
          match tagObligation? env tagInput with
          | some obligation => translateType env ds obligation true
          | none => ordinary
    let stringPosGetChecks := stringPosGets.all fun get =>
      match literalStringPosGet? get with
      | none => false
      | some (_, _, code) =>
        let expected := mkApp (mkConst ``Char.ofNat) (mkNatLit code)
        (Kernel.isDefEq env {} get expected).toOption == some true
    if !stringPosGetChecks then
      unless survey do throwError "{n}: unsupported String.Pos.get expression shape"
      IO.println s!"REJECT unsupported {n} unsupported String.Pos.get expression shape"
      continue
    let .ok (prop,bounds) := translated | do
      unless survey do throwError "{n}: {repr translated}"
      IO.println s!"REJECT unsupported {n} {(repr translated).pretty.take 160}"
      continue
    let relProof := deriv.map Prod.snd <|> interpretationProof? ds prop <|> derivationBound? ds prop <|> reductionProof? ds prop <|> relationProof? ds prop
    if prop.contains "bridge_rel" && relProof.isNone then
      unless survey do throwError "{n}: no induction scheme for relation"
      IO.println s!"REJECT unsupported {n} no induction scheme for relation"
      continue
    -- System.Platform.numBits_eq permits precisely these two cases.
    -- Both are independent HOL obligations, even on a 64-bit build host.
    let portable := prop.contains platformWidth
    let prop := if portable then
        "((" ++ prop.replace platformWidth "32" ++ ") \\<and> (" ++ prop.replace platformWidth "64" ++ "))"
      else prop
    let counts := prop.contains "bridge_log " || prop.contains "bridge_tz "
    let sourceProof := if statementOnly then info.type else (expandProofHelpers env n value 1024).1
    let translatedWithUnitCase := singletonRingSplit info.type
    let sourceProof := if translatedWithUnitCase then stripSingletonRingProofBinders info.type sourceProof else sourceProof
    let rules? := if statementOnly || !original.isOk || tripleMappingVerified || counts || portable || native?.isSome || prop.contains "bridge_rtc" || prop.contains "bridge_rel" || prop.contains "(bridge_tree_op" then none else steps sourceProof
    let rules? := match categoryBodies? info.type 0, rules? with
      | some (_, _, consumed), some rules =>
        match stripCategoryBinderIntroductions consumed rules with
        | some remaining => some remaining
        | none => some rules
      | _, _ => rules?
    -- String.Pos.get has already passed the kernel correspondence check above.
    -- Keep source proof expansion and step extraction for auditability, but the
    -- literal lookup's translated HOL statement is a direct computation and
    -- should not enter the later source-shape proof heuristics.
    let proof := if !statementOnly && hasStringPosGet && prop.contains "bridge_string_pos_get" && rules?.isNone && deriv.isNone then
        "  by simp"
      else if statementOnly then
        match minMaxCommutativityOperator? info.type with
        | some "min" => "  by (simp add: min.commute)"
        | some "max" => "  by (simp add: max.commute)"
        | _ => "  by fail"
      else match rules? with
      | some rules =>
        let rules := if prop.contains "(gcd " then
            rules.map (fun r => if r == "rule refl | simp" then "rule refl | simp add: gcd_non_0_nat" else r)
          else rules
        let proofPrefix := if translatedWithUnitCase then "  apply (rule conjI)\n" else ""
        let proofSuffix := if translatedWithUnitCase then "  apply (simp)\n" else ""
        proofPrefix ++ String.join (rules.map fun r => "  apply (" ++ r ++ ")\n") ++ proofSuffix ++ "  done"
      | none =>
        if let some script := relProof then script
        else if prop.contains "(\\<lambda>" && prop.contains "bridge_data" && prop.contains "if " then
          "  by (auto simp: fun_eq_iff split: if_splits; presburger)"
        else if prop.contains "(map the (filter " && prop.contains "(concat (map " &&
            prop.contains "else [the (" then
          "  by (intro allI impI; rule bridge_filter_map_concat; auto split: option.splits)"
        else if prop.contains "(foldl (\\<lambda>" && prop.contains "(concat (map (\\<lambda>" &&
            prop.contains "lists " && prop.contains " @ " then
          "  by (intro allI impI; rule bridge_foldl_append_guard; auto simp: lists_eq_set)"
        else if prop.contains "(concat (map " && !prop.contains " @ " &&
            (prop.splitOn "(concat (map ").length >= 3 then
          "  by (intro allI impI; rule bridge_concat_map_congr_mem; auto)"
        else if prop.contains "bridge_rtc" then
          if prop.contains "\\<exists>" then "  by (intro allI impI; rule bridge_rtc_diamond[rotated], assumption, assumption, blast)"
          else "  by (intro allI impI; (assumption | rule bridge_rtc.base, assumption | rule bridge_rtc_trans, assumption, assumption | rule bridge_rtc_incl[rotated], assumption, blast))"
        else if (info.type.find? fun e => e.isAppOfArity `Lean.Grind.NoNatZeroDivisors 2).isSome &&
            prop.contains "bridge_intmodule_zsmul (- (3::int))" &&
            prop.contains "bridge_intmodule_nsmul (2::nat)" then
          "  by (((intro allI impI; (rule bridge_intmodule_nsmul_two_three_neg_cancel, assumption, assumption, assumption, assumption; fail)) | (auto simp: ac_simps algebra_simps add_eq_0_iff2 power2_eq_square intro: residue_mono; (linarith | presburger)?)))"
        else if (info.type.find? fun e => e.isAppOfArity `Lean.Grind.NoNatZeroDivisors 2).isSome &&
            prop.contains "bridge_intmodule_nsmul (3::nat)" &&
            prop.contains "bridge_intmodule_nsmul (2::nat)" then
          "  by (((intro allI impI; (rule bridge_intmodule_nsmul_two_three_cancel, assumption, assumption, assumption; fail)) | (auto simp: ac_simps algebra_simps add_eq_0_iff2 power2_eq_square intro: residue_mono; (linarith | presburger)?)))"
        else if hasIntModuleNsmulEqAssumption info.type &&
            (info.type.find? fun e => e.isAppOf ``Lean.Grind.NoNatZeroDivisors).isSome then
          "  by (((rule impI | rule allI)+; (rule bridge_intmodule_nsmul_cancel, assumption, assumption, simp); fail) | (auto simp: ac_simps algebra_simps add_eq_0_iff2 power2_eq_square intro: residue_mono; (linarith | presburger)?))"
        else if hasIntModuleNsmulSumAssumption info.type &&
            (info.type.find? fun e => e.isAppOf ``Lean.Grind.NoNatZeroDivisors).isSome then
          "  by (((rule impI | rule allI)+; (rule bridge_intmodule_nsmul_sum_cancel, assumption, assumption, simp); fail) | (auto simp: ac_simps algebra_simps add_eq_0_iff2 power2_eq_square intro: residue_mono; (linarith | presburger)?))"
        else if (info.type.find? fun e => e.isAppOfArity `Lean.Grind.NoNatZeroDivisors 2).isSome &&
            prop.contains " + " && prop.contains "= (0::'a::ab_group_add)" then
          "  by (((intro allI impI; (rule bridge_intmodule_double_zero_cancel, assumption, assumption; fail)) | (auto simp: ac_simps algebra_simps add_eq_0_iff2 power2_eq_square intro: residue_mono; (linarith | presburger)?)))"
        else if let some script := treeIdentity? ds prop then script
        else if let some script := treeInduction? ds prop then script
        else if prop.contains "(bridge_tree_op" then "  by auto"
        else if prop.contains "::'key set" then
          "  by blast"
        else if prop.contains "::rat" && prop.contains "inverse " && prop.contains " ^ " then
          "  by (auto simp: field_simps algebra_simps power2_eq_square; simp add: field_simps power_Suc[symmetric])"
        else if prop.contains "::comm_ring_1" && prop.contains "\\<longrightarrow>" &&
            (!prop.contains "of_nat " || hasRingIdealClass info.type) &&
            !prop.contains "of_int " && !prop.contains " dvd " then
          "  by (rule conjI; (intro allI impI; (bridge_simp | bridge_ideal)))"
        else if prop.contains "::comm_ring_1" && !prop.contains "\\<longrightarrow>" &&
            !prop.contains "of_nat " && !prop.contains "of_int " then
          "  by (rule conjI; (intro allI; (bridge_poly | simp)))"
        else if info.type.isForall && (prop.contains " AND " || prop.contains " OR ") &&
            prop.contains " div (2 ^ " &&
            !hasBitParityRewrite prop then
          "  by (intro allI impI; simp add: bridge_bit_and_div_power2 bridge_bit_or_div_power2)"
        else if info.type.isForall && prop.contains "::nat" &&
            (prop.contains " OR " || prop.contains " XOR ") &&
            !hasBitParityRewrite prop then
          "  by ((intro allI impI; simp only: int_int_eq; ((rule conjI; (rule bit_eqI; simp add: bit_simps)) | (rule bit_eqI; simp add: bit_simps)); fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))"
        else if info.type.isForall && hasNatAndNumeralMask info.type &&
            !hasBitParityRewrite prop then
          "  by ((intro allI impI; bridge_nat_mask; (simp add: ac_simps | presburger); fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))"
        else if prop.contains " ^ " && prop.contains " * " && info.type.isForall && intPolynomialEq info.type then
          "  by (intro allI; bridge_poly)"
        else if prop.contains "::comm_semiring_1" ||
            (prop.contains "::comm_ring_1) * " && (prop.contains "((of_nat (" || prop.contains "((of_int (")) then
          "  by (auto simp: algebra_simps)"
        else if prop.contains "::comm_ring_1" || prop.contains "::ring_1" then
          if prop.contains " dvd " && prop.contains "(of_int x2::" && prop.contains "(int x3)" then
            "  by (auto; subgoal_tac \"x2 = int x3\"; (simp | presburger))"
          else "  by (auto; (algebra | presburger))"
        else if prop.contains "::linordered_field" then
          "  by (intro allI impI; simp only: ac_simps; simp add: field_simps algebra_simps power2_eq_square; simp only: add_divide_distrib[symmetric]; simp add: algebra_simps)"
        else if prop.contains "::field" && prop.contains " ^ " then
          "  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp add: power_Suc[symmetric]))"
        else if prop.contains "::field" then
          "  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))"
        else if prop.contains "bridge_lex" then
          "  by (intro allI impI; hypsubst; (erule bridge_lexD)+; auto simp: bridge_nat_cmp_def lists_eq_set split: if_splits; blast)"
        else if prop.contains "(rec_nat " && prop.contains " - Suc j" then
          "  proof -\n    have d: \"i < (n::nat) \\<Longrightarrow> n-i = Suc (n-Suc i)\" for i n by presburger\n    show ?thesis by (intro allI impI; (subst d, assumption)?; simp)\n  qed"
        else if counts then
          "  by ((simp add: nat_mult_distrib nat_power_eq bridge_mod_shift bridge_small bridge_pow_mod bridge_tz_mod del: power_numeral)?; (rule bridge_tz_cert; simp)?)"
        else if prop.contains "(bridge_assoc " || prop.contains "(bridge_comm " ||
            prop.contains "(bridge_idem " || prop.contains "(bridge_unit " then
          r#"  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))"#
        -- Compare upper bounds pointwise to avoid case splits on nested maxima.
        else if (prop.splitOn ") = (max ").length >= 3 && prop.contains "\\<longrightarrow>" &&
            !prop.contains "(lists " && !prop.contains "Rightarrow" then
          r#"  apply (intro allI impI)
  subgoal
    apply (rule bridge_upper)
    subgoal for z
      by ((drule bridge_bound_eq[where z=z])+; simp only: max.bounded_iff; auto)
    done
  done"#
        else if prop.contains "ordLE" || prop.contains "ordLT" then
          "  by (intro allI impI; metis)"
        else if prop.contains "(bridge_powmod " then
          "  by simp"
        else if prop.contains "(bridge_digit_char " then
          "  by (auto simp: bridge_digit_char_def split: if_splits; presburger)"
        else if prop.contains "(take " && (prop.splitOn "(drop ").length >= 3 then
          "  by ((simp add: take_drop; fail) | auto)"
        else if prop.contains " < (2::nat)" && prop.contains " mod (2::nat)" then
          "  by ((auto simp: bridge_lt_two; fail) | auto)"
        else if prop.contains "(foldl " && prop.contains "(sort " && prop.contains "(bridge_indices " then
          "  by (simp only: bridge_indices_def; code_simp)"
        else if prop.contains "(foldl " && prop.contains "(snd (snd " && prop.contains "(rev " then
          "  by code_simp"
        else if prop.contains "(concat (map " && prop.contains "(replicate " then
          "  by (simp add: eval_nat_numeral)"
        else if prop.contains "(ceiling " then
          "  by (simp add: ceiling_def)"
        else if prop.contains "(bridge_indices " then
          "  by (simp add: upt_conv_Cons)"
        else if portable || native?.isSome then
          "  by ((simp; fail) | auto)"
        else if (prop.splitOn "(length (filter ").length >= 3 && prop.contains "\\<longleftrightarrow>" then
          "  by ((intro allI impI; rule arg_cong[where f=length]; rule filter_cong; auto; fail) | auto)"
        else if (prop.splitOn "(length (filter ").length >= 3 && prop.contains "set " then
          "  by ((intro allI impI; (rule bridge_filter_le | rule bridge_filter_lt); auto; fail) | auto)"
        else if (prop.contains "(last (" && prop.contains " @ " && !prop.contains " ! ") ||
            prop.contains "set ([]::" then
          "  by auto"
        else if prop.contains "(last (concat " || prop.contains "(hd (concat " then
          "  by (auto simp: bridge_concat_last bridge_concat_head hd_map last_map hd_rev last_rev)"
        else if prop.contains "(lists " && ["(hd ", "(last ", "(tl ", " ! ", " := "].any (fun op => prop.contains op) then
          "  by (auto intro: nth_equalityI simp: hd_map last_map map_tl hd_rev last_rev hd_conv_nth last_conv_nth nth_tl nth_butlast nth_append list_update_append split: if_splits; (linarith | presburger)?)"
        else if prop.contains "(lists A" && prop.contains "else undefined" &&
            (prop.contains "(map " || prop.contains "(foldr ") then
          "  by ((intro allI impI; (rule ext)?; simp only: bridge_map_id bridge_filter_some bridge_fold_cons cong: if_cong; fail) | auto intro!: ext split: option.splits if_splits)"
        else if prop.contains "else f z = undefined" && prop.contains "(lists " then
          -- Simplify set, append and map operations before searching over
          -- the quantified carrier assumptions of polymorphic list functions.
          "  by (auto)"
        else if prop.contains "else f z = undefined" && prop.contains "None" then
          "  by ((auto split: if_splits; fail) | (simp only: mem_Collect_eq if_bool_eq_conj; blast))"
        else if prop.contains "else f z = undefined" then
          if prop.contains "::complete_lattice" && prop.contains "\\<le> (inf " &&
              prop.contains "then (top::" && prop.contains "else (bot::" then
            -- A pointwise premise bounds by a meet; `le_inf_iff` exposes
            -- both projections, including the first projection used by the
            -- conclusion, without searching for a lattice witness.
            "  by (simp only: mem_Collect_eq if_bool_eq_conj le_inf_iff; blast)"
          else if prop.contains "::complete_lattice" && prop.contains "Sup (range " &&
              prop.contains "then (top::" && prop.contains "else (bot::" then
            "  by (((intro allI impI; simp only: bridge_Sup_bool bridge_Sup_bool_split bridge_Sup_singleton " ++
              "bridge_Sup_singleton_rev bridge_Sup_singleton_right bridge_Sup_singleton_rev_right; " ++
              "(rule order.antisym; ((rule Sup_least; auto) | (rule Sup_upper; auto)); fail)) | " ++
              "(auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)))"
          else if prop.contains "::complete_lattice" && prop.contains "Sup (range " &&
              prop.contains "Inf (range " then
            -- Use explicit generic complete-lattice bounds for the two image sets.
            "  by ((rule allI | rule impI)+; erule bridge_complete_lattice_range_bound)"
          else if prop.contains "::int" || prop.contains "::nat" || prop.contains "Rightarrow> int" || prop.contains "Rightarrow> nat" then
            -- Try cheap closed proofs before splitting irrelevant disjunctions.
            -- The fail combinator backtracks if simplification leaves any goal.
            let fallback := if ((prop.splitOn "\\<longrightarrow>").getLast!.splitOn "\\<or>").length > 5 then
                "presburger"
              else "linarith | (simp add: algebra_simps; linarith?)"
            -- Derive equality of numeric arguments before applying an
            -- arbitrary function whose result need not carry an order.
            let goal := (prop.splitOn "\\<longrightarrow>").getLast!
            let fallback := if goal.contains ") = (x" then
                "(rule arg_cong; linarith; fail) | " ++ fallback
              else fallback
            let oldBody := "((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | " ++ fallback ++ "))"
            match focusedArith? prop with
            | some focusedTac => focusedTac
            | none =>
              if prop.contains "else f z = undefined" && prop.contains "(nat \\<Rightarrow>" &&
                  prop.contains "\\<exists>x" && prop.contains "\\<forall>x" &&
                  prop.contains "\\<longrightarrow>" then
                -- Simplify guarded memberships, then try the pointwise witness
                -- argument before the existing arithmetic proof.
                "  by ((simp only: mem_Collect_eq if_bool_eq_conj; fastforce) | (" ++ oldBody ++ "))"
              else "  by " ++ oldBody
          else if prop.contains "\\<times>" then
            -- Product-carrier pointwise operations need witness search after
            -- the existing carrier simplification; keep the old blast path.
            "  by ((simp only: mem_Collect_eq if_bool_eq_conj; fastforce) | (simp only: mem_Collect_eq if_bool_eq_conj; blast))"
          else "  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)"
        else if prop.contains "::complete_lattice" && prop.contains "image (inf a) S" &&
            prop.contains "Sup {" then
          "  by ((rule allI | rule impI)+; auto intro: bridge_himp_top simp: ac_simps)"
        else if prop.contains "::complete_lattice" && prop.contains "Sup (range " &&
            prop.contains "then (top::" && prop.contains "else (bot::" then
          "  by (((intro allI impI; simp only: bridge_Sup_bool bridge_Sup_bool_split bridge_Sup_singleton " ++
            "bridge_Sup_singleton_rev bridge_Sup_singleton_right bridge_Sup_singleton_rev_right; " ++
            "(rule order.antisym; ((rule Sup_least; auto) | (rule Sup_upper; auto)); fail)) | " ++
            "(auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)))"
        else if prop.contains "::nat" && prop.contains "\\<exists>x" &&
            prop.contains "\\<forall>x" && prop.contains "\\<longrightarrow>" &&
            prop.contains " + (1::nat)" && prop.contains "\\<or> False" then
          -- The bounded successor witness and bottom disjunct are the
          -- pointwise join/bottom shape; retain the general arithmetic proof.
          "  by (fastforce | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))"
        else
          let extra := if prop.contains "(int " then " | (subst of_nat_le_iff[symmetric, where 'a=int], simp)" else ""
          let intModuleSimp := if hasNestedIntModuleBinder info.type then " add_eq_0_iff2" else ""
          let standard := "auto simp: ac_simps algebra_simps" ++ intModuleSimp ++ " power2_eq_square intro: residue_mono; (linarith | presburger" ++ extra ++ ")?"
          let divisorCount := if prop.contains "::int" && containsDvd info.type then (intLinearAtomCounts info.type).2 else 0
          if hasBitVecAllOnesToIntConclusion info.type then
            "  by (((rule allI)+; simp only: Let_def bridge_signed_nat_all_ones; fail) | (" ++ standard ++ "))"
          else if hasBitVecGetLsbDOfNatConclusion info.type then
            "  by (((rule allI)+; simp only: bridge_bit_at bridge_bit_mod_pow; fail) | (" ++ standard ++ "))"
          else if prop.contains "nat (abs (let u" && prop.contains " mod (2 ^" then
            "  by (((rule allI | rule impI)+; simp add: Let_def bridge_signed_nat_inline bridge_signed_abs_pow; fail) | (" ++ standard ++ "))"
          else if prop.contains " AND " && hasBitParityRewrite prop then
            "  by (((rule allI | rule impI)+; simp only: bridge_bit_and_at; blast; fail) | (" ++ standard ++ "))"
          else if prop.contains " OR " && hasBitParityRewrite prop then
            "  by (((rule allI | rule impI)+; simp only: bridge_bit_or_at; blast; fail) | (" ++ standard ++ "))"
          else if bitModOneOccurrences prop >= 2 then
            "  by (((rule allI | rule impI)+; (rule bridge_bit_reverse_index, assumption)) | (" ++ standard ++ "))"
          else if hasBitModOne prop && (prop.contains "2 ^" || prop.contains "(2::nat) ^") &&
              (hasNonNumeralNatDiv info.type || hasBitVecLastBitTest info.type) then
            if prop.contains "2 *" then
              "  by (((rule allI | rule impI)+; simp only: bridge_bit_at bridge_msb_bit; fail) | (" ++ standard ++ "))"
            else
              "  by (((rule allI | rule impI)+; simp only: bridge_bit_last_iff; fail) | (" ++ standard ++ "))"
          else if hasNatModAddEquivalence info.type || hasBitVecModAddEquivalence info.type prop then
            "  by (((rule allI | rule impI)+)?; simp add: bridge_nat_mod_add_cancel bridge_nat_mod_add_cancel_right bridge_nat_mod_add_cancel_mixed bridge_nat_mod_add_zero; auto)"
          else if prop.contains "(min " && prop.contains "(max " && prop.contains " mod " &&
              prop.contains "::nat" && !prop.contains "Some " && !prop.contains "None" &&
              !hasUnsupportedPresburgerOp info.type then
            "  by ((auto simp: min_def max_def; presburger; fail) | (" ++ standard ++ "))"
          else if prop.contains "::int" && !prop.contains "::nat" &&
              containsDvd info.type && divisorCount >= 2 &&
              isCooperLinearContradiction info.type &&
              !hasUnsupportedPresburgerOp info.type then
            "  by ((intro allI impI; presburger; fail) | (" ++ standard ++ "))"
          else if let some (a,b,c,d) := intGcdContradiction? info.type then
            let divisor := Int.ofNat d
            let specialize := s!"bridge_int_gcd_linear_contradiction[where d=\"{divisor}::int\" and a=\"{a}::int\" and b=\"{b}::int\" and c=\"{c}::int\"]"
            "  by (((rule allI | rule impI)+; rule " ++ specialize ++ "; (assumption | simp); fail) | (" ++ standard ++ "))"
          else if containsDvd info.type && hasOnlyNumeralDivisors info.type &&
              prop.contains "::int" && !prop.contains "::nat" &&
              !prop.contains "::ring_1" && !prop.contains "::comm_ring_1" &&
              !prop.contains "::semiring_1" && !prop.contains "::comm_semiring_1" &&
              !prop.contains "::field" && !hasUnsupportedPresburgerOp info.type then
            "  by ((auto simp: ac_simps algebra_simps; presburger; fail) | (" ++ standard ++ "))"
          else if prop.contains "::rat" && prop.contains " / (" && prop.contains " * " &&
              !prop.contains "inverse " && hasOnlyPositiveRatDivisors info.type then
            "  by ((" ++ standard ++ "; fail) | (intro allI; simp add: field_simps; algebra))"
          else if (prop.contains " * ((" || prop.contains ") * x") && (prop.splitOn " mod x").length >= 3 then
            "  by ((simp only: mod_mult_left_eq mod_mult_right_eq mult.assoc; simp; fail) | (" ++ standard ++ "))"
          else if prop.contains " of None " && prop.contains "\\<longrightarrow>" then
            "  by ((auto split: option.splits if_splits; fail) | (" ++ standard ++ "))"
          else if (prop.splitOn " * ((2::int) ^ ").length >= 5 then
            "  by (((rule allI | rule impI)+; drule low_digits; (assumption | simp | blast); fail) | (" ++ standard ++ "))"
          else if let some (d,vars) := commonModulus? prop then
            let split := String.join (List.replicate vars s!"rule bridge_cases_{d}; ")
            "  by ((" ++ split ++ "(simp only: bridge_mul)?; (simp only: bridge_add)?; (simp only: mod_mult_self4 bridge_div_add[OF numeral_neq_zero])?; simp; (linarith | presburger); fail) | (" ++ standard ++ "))"
          else if prop.startsWith "(\\<forall>x0::int. " && prop.contains " mod (" &&
              prop.contains " div (" && !prop.contains "\\<Rightarrow>" &&
              (prop.splitOn "::int. ").length >= 4 then
            "  by (intro allI impI; (simp add: algebra_simps)?; bridge_bounds)"
          else if prop.contains "mod (2 ^" && (prop.splitOn "(let x").length > 2 then
            "  by ((intro allI impI; simp only: Let_def bridge_double; simp add: mult.assoc[symmetric] mult.commute; (rule mod_less; linarith)?; fail) | (" ++ standard ++ "))"
          else if prop.contains "(rec_nat (\\<lambda>" && prop.contains "prior" &&
              prop.contains " then x" && prop.contains " else (x" then
            "  by ((intro allI impI; simp_all?; (case_tac x0; simp_all)?; fail) | (" ++ standard ++ "))"
          else if prop.contains "mod (2 ^" || prop.contains "div (2 ^" then
            -- Normalize nested shifts before attempting arithmetic search.
            "  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (" ++ standard ++ "))"
          else "  by (" ++ standard ++ ")"
    let proof := if proof.startsWith "  by " then
        match natGcdRedProof? prop (proof.drop 5).toString with
        | some gcdTac => gcdTac
        | none => proof
      else proof
    let proof := if rules?.isNone && proof.startsWith "  by " &&
        prop.contains "(map (case_prod " && prop.contains "(zip " then
        "  by ((intro allI impI; rule bridge_zip_left; auto; fail) | (" ++ (proof.drop 5).toString ++ "))"
      else if rules?.isNone && proof.startsWith "  by " && prop.contains "(foldl " &&
          prop.contains " set " && prop.contains "else undefined" then
        "  by ((intro allI impI; rule foldl_cong; simp; fail) | (" ++ (proof.drop 5).toString ++ "))"
      else proof
    let proof := if rules?.isNone && proof.startsWith "  by " &&
        prop.contains "(foldr " && prop.contains "(sum_list (map " then
        "  by ((intro allI impI; rule bridge_foldr_sum; simp add: add.commute; fail) | (" ++
          (proof.drop 5).toString ++ "))"
      else proof
    let proof := if rules?.isNone && proof.startsWith "  by " && prop.contains "(lists " &&
        prop.contains "(map " && (prop.contains "(foldl " || prop.contains "(foldr ") then
        "  by ((intro allI impI; simp add: bridge_folds; fail) | (" ++ (proof.drop 5).toString ++ "))"
      else proof
    -- Expand paired factors before right-associating the remaining appends.
    let proof := if rules?.isNone && proof.startsWith "  by " && prop.contains "(lists " &&
        prop.contains " @ " && (prop.splitOn " @ ").length >= 5 && (prop.splitOn " = ").length >= 3 then
        "  by ((intro allI impI; hypsubst?; (simp only: append_Nil2)?; ((drule bridge_append_pair)+)?; simp; fail) | (" ++
          (proof.drop 5).toString ++ "))"
      else proof
    -- Move carrier hypotheses back into the induction predicate so that
    -- simplification can use membership of both the head and the tail.
    let proof := Id.run do
      unless rules?.isNone && proof.startsWith "  by " && prop.contains "(lists " &&
          (prop.contains "(length (concat " || ((prop.splitOn "(filter ").length >= 3 && !prop.contains "(length (filter ") ||
           (prop.contains "(butlast " && (prop.contains " @ " || prop.contains "(map ")) ||
           (prop.contains "(rev " && (prop.contains "(filter " || prop.contains "(map "))) do
        return proof
      for binder in (prop.splitOn "(\\<forall>x").drop 1 do
        let decl := (binder.splitOn ". ").head!
        if decl.endsWith " list)" && !decl.contains "Rightarrow" then
          let v := "x" ++ (decl.splitOn "::").head!
          if prop.contains (decl ++ ". " ++ v ++ " \\<in> (lists ") then
            return "  by ((intro allI impI; (erule rev_mp)+; induct_tac " ++ v ++
              "; simp_all add: rev_map rev_filter map_butlast split: if_splits; fail) | (" ++
              (proof.drop 5).toString ++ "))"
      return proof
    let proof := if !hasStringPosGet && rules? == some ["rule refl | simp"] then
        match natZeroReflexivityRule? info.type with
        | some rule => s!"  by (rule {rule})"
        | none => proof
      else proof
    -- Source-guided steps substitute Lean let-bound values, but the emitted
    -- HOL statement keeps its exact let shape. Unfold the HOL wrapper before
    -- applying those steps so rules such as disjI1 match the unchanged goal.
    let proof := if rules?.isSome && prop.contains "(let " then
        "  unfolding Let_def\n" ++ proof
      else proof
    -- A category dictionary is represented by an explicit HOL law premise.
    -- Its binder is absent from the source proof term, so discharge that one
    -- additional implication before replaying source-guided introductions.
    let categoryLawPremises :=
      (prop.splitOn "bridge_category_hom").length - 1
    let proof := if categoryLawPremises > 0 then
        if proof.startsWith "  by " then
          "  by ((rule impI)+; " ++ (proof.drop 5).toString ++ ")"
        else if proof.startsWith "  apply " then
          "  apply (rule impI)+\n" ++ proof
        else if proof.startsWith "proof -" then
          proof.replace "proof -" "proof -\n  apply (rule impI)+"
        else if proof.startsWith "  proof -" then
          proof.replace "  proof -" "  proof -\n    apply (rule impI)+"
        else proof
      else proof
    let lemmaName := if statementOnly then s!"statement_repro{count}" else s!"l{count}"
    if statementOnly then
      IO.println s!"STATEMENT-CANDIDATE {sourceLine} {n} {lemmaName}"
    else
      IO.println s!"l{count} {n} {axs} {rules?.isSome || deriv.isSome}"
    if prop.contains "bridge_string_pos_get" && !stringPosGetDefined then
      out := out ++ "fun bridge_utf8_size :: \"nat \\<Rightarrow> nat\" where\n  \"bridge_utf8_size c = (if c < 128 then 1 else if c < 2048 then 2 else if c < 65536 then 3 else 4)\"\nfun bridge_string_pos_get :: \"nat list \\<Rightarrow> nat \\<Rightarrow> nat option\" where\n  \"bridge_string_pos_get [] p = None\"\n| \"bridge_string_pos_get (c # cs) p = (if p = 0 then Some c else if p < bridge_utf8_size c then None else bridge_string_pos_get cs (p - bridge_utf8_size c))\"\n"
      stringPosGetDefined := true
    out := out ++ s!"lemma {lemmaName}: \"{prop}\"\n{proof}\n"
    for h : j in [:bounds.size] do
      let (params,bound) := bounds[j]
      let typed := params
      let goal := typed.foldr (fun p body => s!"(\\<forall>{p}. {body})") bound
      let fixed := String.intercalate " and " <| typed.map fun p =>
        (p.replace " :: " " :: \"") ++ "\""
      out := out ++ s!"lemma range_{count}_{j}: \"{goal}\"\nproof (intro allI)\n  fix {fixed}\n  show \"{bound}\" by (induction idx) (auto split: if_splits)\nqed\n"
    -- Keep the dependency check in the same block as its source theorem
    -- so partitioning a survey cannot separate it from the proofs.
    let names := [lemmaName] ++ (List.range bounds.size).map fun j => s!"range_{count}_{j}"
    out := out ++ "ML \\<open>if null (Thm_Deps.all_oracles @{thms " ++
      String.intercalate " " names ++ "}) then () else error \"oracle dependency: " ++
      lemmaName ++ "\"\\<close>\n"
    count := count + 1
  if strictProofTerms then return out ++ "end\n"
  if count == 0 then throwError "no named theorems"
  if out.contains "bridge_bounds)" then
    out := out.replace "lemma l0:" (mixedDivision ++ "lemma l0:")
  if out.contains "rule bridge_cases_" then
    let mut header := residueAlgebra
    for d in [2:9] do
      if out.contains s!"rule bridge_cases_{d};" then header := header ++ residueCases d
    out := out.replace "lemma l0:" (header ++ "lemma l0:")
  if out.contains "Let_def bridge_double" then
    let doubling := r#"lemma bridge_double: "(a mod m + a mod m) mod m = (2*a) mod m" for a m :: nat
  by (metis mult_2 mod_add_eq)
"#
    out := out.replace "lemma l0:" (doubling ++ "lemma l0:")
  if out.contains "bridge_bit_and_div_power2" || out.contains "bridge_bit_or_div_power2" then
    let bitwiseShift := r#"lemma bridge_bit_div_power2:
  "bit (n div (2::nat)^k) i = bit n (i+k)" for n k i :: nat
  by (simp add: bit_iff_odd div_exp_eq add.commute)
lemma bridge_bit_and_div_power2:
  "(m AND n) div (2::nat)^k = (m div (2::nat)^k) AND (n div (2::nat)^k)" for m n k :: nat
  by (rule bit_eqI; simp add: bit_and_iff bridge_bit_div_power2)
lemma bridge_bit_or_div_power2:
  "(m OR n) div (2::nat)^k = (m div (2::nat)^k) OR (n div (2::nat)^k)" for m n k :: nat
  by (rule bit_eqI; simp add: bit_or_iff bridge_bit_div_power2)
"#
    out := out.replace "lemma l0:" (bitwiseShift ++ "lemma l0:")
  if out.contains "bridge_nat_mask" then
    let natMask := r#"lemma bridge_bit_exp_minus_one:
  "bit ((2::nat)^m - Suc 0) i \<longleftrightarrow> i < m" for m i :: nat
  by (subst One_nat_def[symmetric]; subst mask_eq_exp_minus_1[symmetric]; simp add: bit_mask_iff)
lemma bridge_nat_and_mask_slice:
  "(x AND ((2::nat)^m - Suc 0) * 2^n) = (x div 2^n mod 2^m) * 2^n" for x m n :: nat
proof (rule bit_eqI)
  fix i
  assume possible: "possible_bit TYPE(nat) i"
  show "bit ((x AND ((2::nat)^m - Suc 0) * 2^n)) i \<longleftrightarrow>
      bit (((x div 2^n mod 2^m) * 2^n)) i"
  proof (cases "n \<le> i")
    case True
    have index_eq: "n + (i - n) = i" using True by arith
    show ?thesis using possible True index_eq
      by (simp add: bit_simps bridge_bit_exp_minus_one conj_commute
        flip: push_bit_eq_mult take_bit_eq_mod drop_bit_eq_div mask_eq_exp_minus_1)
  next
    case False
    show ?thesis using possible False
      by (simp add: bit_simps bridge_bit_exp_minus_one
        flip: push_bit_eq_mult take_bit_eq_mod drop_bit_eq_div mask_eq_exp_minus_1)
  qed
qed
method_setup bridge_nat_mask = \<open>
  Scan.succeed (fn ctxt =>
    SIMPLE_METHOD' (fn i => fn st =>
      if i > Thm.nprems_of st then all_tac st else let
        fun factor value =
          if value <= 0 then NONE
          else
            let
              fun strip_twos (v,k) =
                if v mod 2 = 0 then strip_twos (v div 2,k + 1) else (v,k)
              val (ones,low) = strip_twos (value,0)
              val width = ones + 1
              val high = Integer.log2 width
            in if Integer.pow high 2 = width then SOME (high,low) else NONE end
        fun numeral t = SOME (snd (HOLogic.dest_number t)) handle TERM _ => NONE
        fun and_mask t =
          (case Term.strip_comb t of
            (Const (name,_), [a,b]) =>
              if name = @{const_name Bit_Operations.and} then
                (case (numeral a,numeral b) of
                  (SOME c,NONE) => if fastype_of a = HOLogic.natT then factor c else NONE
                | (NONE,SOME c) => if fastype_of b = HOLogic.natT then factor c else NONE
                | _ => NONE)
              else NONE
          | _ => NONE)
        fun facts t =
          let
            val own = (case and_mask t of
                NONE => []
              | SOME (m,n) =>
                  [Simplifier.simplify ctxt (Drule.infer_instantiate' ctxt
                    [NONE,
                     SOME (Thm.cterm_of ctxt (HOLogic.mk_number HOLogic.natT m)),
                     SOME (Thm.cterm_of ctxt (HOLogic.mk_number HOLogic.natT n))]
                    @{thm bridge_nat_and_mask_slice})])
            val nested = (case t of
                f $ a => facts f @ facts a
              | Abs (_,_,body) => facts body
              | _ => [])
          in own @ nested end
        val goal = Thm.term_of (Thm.cprem_of st i)
        val rules = facts goal
      in if null rules then no_tac st else Method.insert_tac ctxt rules i st end))
\<close>
"#
    out := out.replace "lemma l0:" (natMask ++ "lemma l0:")
  if ["bridge_order","BridgeEQ","BridgeLT","BridgeGT","bridge_lex","bridge_nat_cmp",
      "bridge_mon_"].any (out.contains ·) then
    let ordering := r#"datatype bridge_order = BridgeLT | BridgeEQ | BridgeGT
definition bridge_nat_cmp :: "nat \<Rightarrow> nat \<Rightarrow> bridge_order" where
  "bridge_nat_cmp x y = (if x < y then BridgeLT else if x = y then BridgeEQ else BridgeGT)"
fun bridge_lex where
  "bridge_lex c [] [] = BridgeEQ"
| "bridge_lex c [] (_ # _) = BridgeLT"
| "bridge_lex c (_ # _) [] = BridgeGT"
| "bridge_lex c (x # xs) (y # ys) = (if c x y = BridgeEQ then bridge_lex c xs ys else c x y)"
lemma bridge_lexD:
  "bridge_lex c xs ys = BridgeEQ \<Longrightarrow>
    (\<And>x y. x \<in> set xs \<Longrightarrow> y \<in> set ys \<Longrightarrow> c x y = BridgeEQ \<Longrightarrow> x = y) \<Longrightarrow> xs = ys"
  by (induction xs arbitrary: ys) (case_tac ys; auto split: if_splits)+
"#
    out := out.replace "lemma l0:" (ordering ++ "lemma l0:")
  if out.contains "bridge_mon_" then
    let monOrder := r#"type_synonym bridge_power = "nat \<times> nat"
definition bridge_order_then :: "bridge_order \<Rightarrow> bridge_order \<Rightarrow> bridge_order" where
  "bridge_order_then x y = (case x of BridgeEQ \<Rightarrow> y | _ \<Rightarrow> x)"
fun bridge_mon_revlex_wf :: "bridge_power list \<Rightarrow> bridge_power list \<Rightarrow> bridge_order" where
  "bridge_mon_revlex_wf [] [] = BridgeEQ"
| "bridge_mon_revlex_wf [] (_ # _) = BridgeGT"
| "bridge_mon_revlex_wf (_ # _) [] = BridgeLT"
| "bridge_mon_revlex_wf ((x,k) # xs) ((y,l) # ys) =
    (if x = y then bridge_order_then (bridge_mon_revlex_wf xs ys) (bridge_nat_cmp l k)
     else if x < y then bridge_order_then (bridge_mon_revlex_wf xs ((y,l) # ys)) BridgeLT
     else bridge_order_then (bridge_mon_revlex_wf ((x,k) # xs) ys) BridgeGT)"
fun bridge_mon_revlex_fuel :: "nat \<Rightarrow> bridge_power list \<Rightarrow> bridge_power list \<Rightarrow> bridge_order" where
  "bridge_mon_revlex_fuel 0 xs ys = bridge_mon_revlex_wf xs ys"
| "bridge_mon_revlex_fuel (Suc fuel) [] [] = BridgeEQ"
| "bridge_mon_revlex_fuel (Suc fuel) [] (_ # _) = BridgeGT"
| "bridge_mon_revlex_fuel (Suc fuel) (_ # _) [] = BridgeLT"
| "bridge_mon_revlex_fuel (Suc fuel) ((x,k) # xs) ((y,l) # ys) =
    (if x = y then bridge_order_then (bridge_mon_revlex_fuel fuel xs ys) (bridge_nat_cmp l k)
     else if x < y then bridge_order_then (bridge_mon_revlex_fuel fuel xs ((y,l) # ys)) BridgeLT
     else bridge_order_then (bridge_mon_revlex_fuel fuel ((x,k) # xs) ys) BridgeGT)"
definition bridge_mon_revlex :: "bridge_power list \<Rightarrow> bridge_power list \<Rightarrow> bridge_order" where
  "bridge_mon_revlex xs ys = bridge_mon_revlex_fuel (length xs + length ys + 1) xs ys"
declare bridge_order_then_def[simp] bridge_nat_cmp_def[simp] bridge_mon_revlex_def[simp]
fun bridge_mon_lcm :: "bridge_power list \<Rightarrow> bridge_power list \<Rightarrow> bridge_power list" where
  "bridge_mon_lcm [] ys = ys"
| "bridge_mon_lcm (p # xs) [] = p # xs"
| "bridge_mon_lcm ((x,k) # xs) ((y,l) # ys) =
    (if x = y then (x, max k l) # bridge_mon_lcm xs ys
     else if x < y then (x,k) # bridge_mon_lcm xs ((y,l) # ys)
     else (y,l) # bridge_mon_lcm ((x,k) # xs) ys)"
fun bridge_mon_divides :: "bridge_power list \<Rightarrow> bridge_power list \<Rightarrow> bool" where
  "bridge_mon_divides [] ys = True"
| "bridge_mon_divides (_ # _) [] = False"
| "bridge_mon_divides ((x,k) # xs) ((y,l) # ys) =
    (if x = y then k \<le> l \<and> bridge_mon_divides xs ys
     else if x < y then False else bridge_mon_divides ((x,k) # xs) ys)"
fun bridge_mon_div :: "bridge_power list \<Rightarrow> bridge_power list \<Rightarrow> bridge_power list" where
  "bridge_mon_div xs [] = xs"
| "bridge_mon_div [] (_ # _) = []"
| "bridge_mon_div ((x,k) # xs) ((y,l) # ys) =
    (if x = y then (if k - l = 0 then bridge_mon_div xs ys
                    else (x, k - l) # bridge_mon_div xs ys)
     else if x < y then (x,k) # bridge_mon_div xs ((y,l) # ys) else [])"
"#
    out := out.replace "lemma l0:" (monOrder ++ "lemma l0:")
  if out.contains "bridge_signed_abs_pow" || out.contains "bridge_signed_abs_nat_mod" ||
      out.contains "bridge_signed_nat_all_ones" || out.contains "bridge_bit_at" ||
      out.contains "bridge_pow_bit_top" || out.contains "bridge_msb_bit" ||
      out.contains "bridge_bit_last_iff" || out.contains "bridge_bit_reverse_index" ||
      out.contains "bridge_bit_and_at" || out.contains "bridge_bit_or_at" then
    out := out.replace "lemma l0:" (signedBitNormalizers ++ "lemma l0:")
  if out.contains "bridge_nat_mod_add_cancel" then
    out := out.replace "lemma l0:" (natModAddLaws ++ "lemma l0:")
  if out.contains "bridge_poly" then
    -- Normalize both sides with HOL equality conversions. Unlike a
    -- domain-based solver this also works in rings with zero divisors.
    let poly := r#"method_setup bridge_poly = \<open>
  Scan.succeed (fn ctxt =>
    let
      val norm = Semiring_Normalizer.semiring_normalize_conv ctxt
      val sides = Conv.combination_conv (Conv.arg_conv norm) norm
      val goal = Conv.params_conv ~1 (fn _ => Conv.concl_conv ~1 (Conv.arg_conv sides)) ctxt
    in SIMPLE_METHOD' (CONVERSION goal THEN' resolve_tac ctxt [@{thm refl}]) end)
\<close>
"#
    out := out.replace "lemma l0:" (poly ++ "lemma l0:")
  if out.contains "bridge_ideal" then
    -- Search over integer multipliers, then verify the certificate with
    -- equality conversions at the original ring type. This stays valid in
    -- rings with zero divisors and assumes no cancellation law.
    let ideal := r#"method_setup bridge_ideal = \<open>
  Scan.succeed (fn ctxt =>
    let
      fun prove {context = c, prems, concl, ...} =
        let
          val (lhs,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.term_of concl))
          val T = fastype_of lhs
        in
          if T = HOLogic.unitT then no_tac
          else let
          fun bin n = Const (n,T --> T --> T)
          fun diff (x,y) = bin @{const_name minus} $ x $ y
          fun premise th =
            let val pair = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of th))
            in if fastype_of (fst pair) = T then SOME (diff pair) else NONE end
            handle TERM _ => NONE
          val ps = map_filter premise prems
          val target = diff (lhs,rhs)
          fun subst A B U = if U = A then B else
            (case U of Type (n,ts) => Type (n,map (subst A B) ts) | _ => U)
          fun change A B = Term.map_types (subst A B)
          val lift = Thm.cterm_of c o change T HOLogic.intT
          val tm = lift target
          val SOME (entry as (thy,{dest_const,mk_const,conv,...})) = Semiring_Normalizer.match c tm
          val search = Groebner.ring_and_ideal_conv thy dest_const (mk_const (Thm.ctyp_of_cterm tm))
            (conv c) (Semiring_Normalizer.semiring_normalize_wrapper c entry)
          val norm = Semiring_Normalizer.semiring_normalize_conv c
          val sides = Conv.combination_conv (Conv.arg_conv norm) norm
          fun candidate k =
            let
              val scaled = bin @{const_name times} $ HOLogic.mk_number T k $ target
              val scaled_tm = lift scaled
              val coeffs = map (change HOLogic.intT T o Thm.term_of)
                (#simple_ideal search (map lift ps) scaled_tm Thm.term_ord)
              val sum = fold (fn (q,p) => fn z => bin @{const_name plus} $
                (bin @{const_name times} $ q $ p) $ z) (coeffs ~~ ps) (HOLogic.mk_number T 0)
              val eq = HOLogic.mk_Trueprop (HOLogic.mk_eq (scaled,sum))
              val cert = Goal.prove c [] [] eq (fn {context,...} =>
                CONVERSION (Conv.arg_conv sides) 1 THEN resolve_tac context [@{thm refl}] 1)
            in (k,scaled,cert) end
          fun find_candidate k =
            if k > 2 then error "no integer ideal certificate"
            else candidate k handle TERM _ => find_candidate (k + 1)
                              | ERROR _ => find_candidate (k + 1)
          val (scale,scaled,cert) = find_candidate 1
          val scaledZero = HOLogic.mk_Trueprop (HOLogic.mk_eq (scaled,HOLogic.mk_number T 0))
          val scaledFact = Goal.prove c [] [] scaledZero
            (fn {context,...} => Method.insert_tac context (cert :: prems) 1 THEN asm_full_simp_tac context 1)
          fun nnd_prem th =
            let
              val p = HOLogic.dest_Trueprop (Thm.prop_of th)
            in case p of
                 Const (@{const_name All}, _) $ Abs (_, nt, body) =>
                   nt = HOLogic.natT andalso
                   (case body of Const (@{const_name All}, _) $ Abs (_, xt, _) => xt = T | _ => false)
               | _ => false
            end
            handle TERM _ => false
          val goalEq = HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs,rhs))
          val cancel = if scale = 1 then
            Goal.prove c [] [] goalEq
              (fn {context,...} => Method.insert_tac context [scaledFact] 1 THEN asm_full_simp_tac context 1)
          else
            let
              val SOME nnd = get_first (fn th => if nnd_prem th then SOME th else NONE) prems
              fun specialize th t =
                Drule.infer_instantiate' c [NONE, SOME (Thm.cterm_of c t)] @{thm spec} OF [th]
              val natScale = HOLogic.mk_number HOLogic.natT scale
              val nndAtK = Simplifier.full_simplify c (specialize nnd natScale)
              val nndAt = specialize nndAtK target
            in Goal.prove c [] [] goalEq (fn {context,...} =>
              Method.insert_tac context [nndAt,scaledFact] 1 THEN asm_full_simp_tac context 1) end
          in Method.insert_tac c (cancel :: prems) 1 THEN
            asm_full_simp_tac c 1
          end
        end
    in SIMPLE_METHOD' (Subgoal.FOCUS prove ctxt) end)
\<close>
method_setup bridge_simp = \<open>
  Scan.succeed (fn ctxt =>
    SIMPLE_METHOD' (SOLVED' (asm_full_simp_tac ctxt)))
\<close>
"#
    out := out.replace "lemma l0:" (ideal ++ "lemma l0:")
  if out.contains "(rec_list " && out.contains "(lists A" then
    let equations := r#"lemma bridge_rev_acc [simp]:
  "xs \<in> lists A \<Longrightarrow> ys \<in> lists A \<Longrightarrow>
    rec_list (\<lambda>zs. if zs \<in> lists A then zs else undefined)
      (\<lambda>x _ r zs. if zs \<in> lists A then r (x # zs) else undefined) xs ys = rev xs @ ys"
  by (induction xs arbitrary: ys) auto
lemma bridge_append_acc [simp]:
  "ys \<in> lists A \<Longrightarrow>
    rec_list (\<lambda>zs. if zs \<in> lists A then zs else undefined)
      (\<lambda>x _ r zs. if zs \<in> lists A then x # r zs else undefined) xs ys = xs @ ys"
  by (induction xs) auto
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "bridge_bound_eq" then
    let upper := r#"lemma bridge_upper:
  "(\<And>z. (x \<le> z) = (y \<le> z)) \<Longrightarrow> x = (y::'a::order)"
  by (metis order.antisym order.refl)
lemma bridge_bound_eq:
  "max a b = max c d \<Longrightarrow> (max a b \<le> z) = (max c d \<le> z)"
  by simp
"#
    out := out.replace "lemma l0:" (upper ++ "lemma l0:")
  if out.contains "bridge_append_pair" then
    let factors := r#"lemma bridge_append_pair:
  "a @ b = c @ c \<Longrightarrow> c @ c = a @ b \<and> (\<forall>z. c @ c @ z = a @ b @ z)"
  by (metis append_assoc)
"#
    out := out.replace "lemma l0:" (factors ++ "lemma l0:")
  if out.contains "bridge_concat_last" then
    let endpoints := r#"lemma bridge_concat_last:
  "xs \<noteq> [] \<Longrightarrow> last xs \<noteq> [] \<Longrightarrow> last (concat xs) = last (last xs)"
  by (cases xs rule: rev_cases) (auto simp: last_append)
lemma bridge_concat_head:
  "xs \<noteq> [] \<Longrightarrow> hd xs \<noteq> [] \<Longrightarrow> hd (concat xs) = hd (hd xs)"
  by (cases xs) (auto simp: hd_append)
"#
    out := out.replace "lemma l0:" (endpoints ++ "lemma l0:")
  if out.contains "nth_butlast nth_append" then
    let indexLaw := r#"lemma bridge_last_index [simp]: "length xs - Suc 0 < length xs \<longleftrightarrow> xs \<noteq> []"
  by (cases xs) auto
"#
    out := out.replace "lemma l0:" (indexLaw ++ "lemma l0:")
  if ["(bridge_assoc ", "(bridge_comm ", "(bridge_idem ", "(bridge_unit "].any (fun op => out.contains op) then
    let laws := r#"definition bridge_assoc where
  "bridge_assoc A f = (\<forall>x\<in>A. \<forall>y\<in>A. \<forall>z\<in>A. f (f x y) z = f x (f y z))"
definition bridge_comm where
  "bridge_comm A f = (\<forall>x\<in>A. \<forall>y\<in>A. f x y = f y x)"
definition bridge_idem where
  "bridge_idem A f = (\<forall>x\<in>A. f x x = x)"
definition bridge_unit where
  "bridge_unit A f e = (\<forall>x\<in>A. f e x = x \<and> f x e = x)"
lemma bridge_swap:
  "bridge_assoc A f \<Longrightarrow> bridge_comm A f \<Longrightarrow>
   \<forall>x\<in>A. \<forall>y\<in>A. \<forall>z\<in>A. f x (f y z) = f y (f x z)"
  unfolding bridge_assoc_def bridge_comm_def by metis
lemma bridge_contract:
  "bridge_assoc A f \<Longrightarrow> bridge_idem A f \<Longrightarrow>
   \<forall>x\<in>A. \<forall>y\<in>A. f x (f x y) = f x y"
  unfolding bridge_assoc_def bridge_idem_def by metis
lemmas bridge_laws = bridge_assoc_def bridge_comm_def bridge_idem_def bridge_unit_def
lemma bridge_closed:
  "f \<in> {g. \<forall>x. if x \<in> A then g x \<in> {h. \<forall>y. if y \<in> A then h y \<in> A else h y = undefined} else g x = undefined} \<Longrightarrow> \<forall>x\<in>A. \<forall>y\<in>A. f x y \<in> A" by (auto split: if_splits)
lemma bridge_extend:
  assumes "bridge_assoc A f" "f a (f b c) = d" "a \<in> A" "b \<in> A" "c \<in> A" "\<forall>x\<in>A. \<forall>y\<in>A. f x y \<in> A"
  shows "\<forall>z\<in>A. f a (f b (f c z)) = f d z"
  using assms unfolding bridge_assoc_def by metis
lemma bridge_expand:
  assumes "bridge_assoc A f" "d = f a b" "a \<in> A" "b \<in> A"
  shows "\<forall>z\<in>A. f a (f b z) = f d z"
  using assms unfolding bridge_assoc_def by metis
lemma bridge_overlap:
  assumes "bridge_assoc A f" "f a (f b c) = d" "f b (f c e) = g"
    "a \<in> A" "b \<in> A" "c \<in> A" "e \<in> A" "\<forall>x\<in>A. \<forall>y\<in>A. f x y \<in> A"
  shows "f d e = f a g"
  using bridge_extend[OF assms(1,2,4,5,6,8)] assms(3,7) by auto
lemma bridge_shift:
  assumes "f a b = f c d" "bridge_assoc A f" "a \<in> A" "b \<in> A" "c \<in> A" "d \<in> A"
  shows "f a b = f c d \<and> (\<forall>z\<in>A. f a (f b z) = f c (f d z))"
  using assms unfolding bridge_assoc_def by metis
lemma bridge_squares: "f a a = f b b \<Longrightarrow> f b b = f a a" by simp
"#
    out := out.replace "lemma l0:" (laws ++ "lemma l0:")
  if out.contains "(bridge_powmod " then
    let equations := r#"definition bridge_powmod :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "bridge_powmod b e m = b ^ e mod m"
lemma bridge_powmod_zero [simp]: "bridge_powmod b 0 m = 1 mod m"
  by (simp add: bridge_powmod_def)
lemma bridge_powmod_one [simp]: "bridge_powmod b (Suc 0) m = b mod m"
  by (simp add: bridge_powmod_def)
lemma bridge_powmod_even [simp]:
  "bridge_powmod b (numeral (Num.Bit0 k)) m = (bridge_powmod b (numeral k) m)^2 mod m"
  by (simp only: bridge_powmod_def power_mod; simp only: power2_eq_square; simp only: power_numeral_even Let_def)
lemma bridge_powmod_odd [simp]:
  "bridge_powmod b (numeral (Num.Bit1 k)) m = b * ((bridge_powmod b (numeral k) m)^2 mod m) mod m"
  by (simp only: bridge_powmod_def power_mod mod_mult_right_eq; simp only: power2_eq_square; simp only: power_numeral_odd Let_def mult.assoc)
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "simp: bridge_lt_two" then
    let two := r#"lemma bridge_lt_two: "x < (2::nat) \<longleftrightarrow> x = 0 \<or> x = 1"
  by presburger
"#
    out := out.replace "lemma l0:" (two ++ "lemma l0:")
  if out.contains "(bridge_contains " then
    let containsDef := r#"primrec bridge_contains :: "nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "bridge_contains p [] = (p = [])"
| "bridge_contains p (x # xs) = (take (length p) (x # xs) = p \<or> bridge_contains p xs)"
"#
    out := out.replace "lemma l0:" (containsDef ++ "lemma l0:")
  if out.contains "(ceiling " then
    let rounding := r#"lemma bridge_floor_neg_one [simp]: "floor (-1::rat) = -1"
  using floor_of_int[where 'a=rat and z="-1"] by simp
lemma bridge_floor_pos [simp]: "floor ((numeral m::rat) / numeral n) = numeral m div numeral n"
  using floor_divide_of_int_eq[where 'a=rat and k="numeral m" and l="numeral n"] by simp
lemma bridge_floor_neg [simp]: "floor (- ((numeral m::rat) / numeral n)) = (- numeral m) div numeral n"
  using floor_divide_of_int_eq[where 'a=rat and k="- numeral m" and l="numeral n"] by simp
lemma bridge_floor_unit [simp]: "floor ((1::rat) / numeral n) = 1 div numeral n"
  using floor_divide_of_int_eq[where 'a=rat and k=1 and l="numeral n"] by simp
lemma bridge_floor_nunit [simp]: "floor (- ((1::rat) / numeral n)) = (-1) div numeral n"
  using floor_divide_of_int_eq[where 'a=rat and k="-1" and l="numeral n"] by simp
"#
    out := out.replace "lemma l0:" (rounding ++ "lemma l0:")
  if out.contains "BridgeTy" then
    let types := "datatype bridge_type = BridgeTyNat | BridgeTyInt | BridgeTyUnit | BridgeTyBool | BridgeTyEmpty | BridgeTyString | BridgeTyChar\n"
    out := out.replace "lemma l0:" (types ++ "lemma l0:")
  if out.contains "(bridge_indices " then
    let indices := r#"definition bridge_indices :: "nat \<Rightarrow> nat list" where
  "bridge_indices n = [0..<n]"
lemma bridge_indices_length [simp]: "length (bridge_indices n) = n"
  by (simp add: bridge_indices_def)
lemma bridge_indices_small [simp]: "n \<le> 64 \<Longrightarrow> bridge_indices n = [0..<n]"
  by (simp add: bridge_indices_def)
"#
    out := out.replace "lemma l0:" (indices ++ "lemma l0:")
  if out.contains "(bridge_digit_char " then
    -- Code points for '0'..'9', 'a'..'f', and '*' outside the hex range.
    let digit := r#"definition bridge_digit_char :: "nat \<Rightarrow> nat" where
  "bridge_digit_char n = (if n < 10 then n + 48 else if n < 16 then n + 87 else 42)"
"#
    out := out.replace "lemma l0:" (digit ++ "lemma l0:")
  if out.contains "rule bridge_zip_left" then
    let equations := r#"lemma bridge_zip_left:
  "zs = take (length ys) xs \<Longrightarrow>
   (\<And>x y. x \<in> set xs \<Longrightarrow> y \<in> set ys \<Longrightarrow> f x y = g x) \<Longrightarrow>
   map (case_prod f) (zip xs ys) = map g zs"
  apply (induction xs arbitrary: ys zs)
   apply simp
  subgoal for a xs ys zs by (cases ys) auto
  done
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "rule bridge_foldr_sum" then
    let equations := r#"lemma bridge_foldr_sum:
  "(\<And>x a. f x a = g x + a) \<Longrightarrow> foldr f xs (0::nat) = sum_list (map g xs)"
  by (induction xs) simp_all
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "bridge_int_gcd_linear_contradiction" then
    let helper := r#"lemma bridge_int_gcd_linear_contradiction:
  fixes d a b c x y :: int
  assumes eq: "a * x + b * y = c"
    and da: "d dvd a" and db: "d dvd b" and nc: "\<not> d dvd c"
  shows False
proof -
  obtain p where ap: "a = d * p" using da by (auto simp: dvd_def)
  obtain q where bq: "b = d * q" using db by (auto simp: dvd_def)
  have factor: "a * x + b * y = d * (p * x + q * y)"
    using ap bq by (simp add: algebra_simps)
  have factor_eq: "c = d * (p * x + q * y)" using eq factor by metis
  have "d dvd c" unfolding dvd_def
    by (rule exI[of _ "p * x + q * y"]; simp add: factor_eq)
  with nc show False by contradiction
qed
"#
    out := out.replace "lemma l0:" (helper ++ "lemma l0:")
  if out.contains "bridge_intmodule_nsmul" || out.contains "bridge_intmodule_zsmul" then
    let equations := r#"fun bridge_intmodule_nsmul :: "nat \<Rightarrow> 'a::monoid_add \<Rightarrow> 'a" where
  "bridge_intmodule_nsmul 0 x = 0"
| "bridge_intmodule_nsmul (Suc n) x = bridge_intmodule_nsmul n x + x"
definition bridge_intmodule_zsmul :: "int \<Rightarrow> 'a::ab_group_add \<Rightarrow> 'a" where
  "bridge_intmodule_zsmul z x = (if z < 0 then - bridge_intmodule_nsmul (nat (-z)) x else bridge_intmodule_nsmul (nat z) x)"
lemma bridge_intmodule_zsmul_one [simp]: "bridge_intmodule_zsmul (1::int) x = x"
  by (simp add: bridge_intmodule_zsmul_def numeral_eq_Suc)
lemma bridge_intmodule_nsmul_one [simp]: "bridge_intmodule_nsmul (1::nat) x = x"
  by (simp add: bridge_intmodule_nsmul.simps numeral_eq_Suc)
lemma bridge_intmodule_nsmul_two [simp]: "bridge_intmodule_nsmul (2::nat) x = x + x"
  by (simp add: bridge_intmodule_nsmul.simps numeral_eq_Suc)
lemma bridge_intmodule_nsmul_three [simp]: "bridge_intmodule_nsmul (3::nat) x = x + x + x"
  by (simp add: bridge_intmodule_nsmul.simps numeral_eq_Suc)
lemma bridge_intmodule_nsmul_four [simp]: "bridge_intmodule_nsmul (4::nat) x = x + x + x + x"
  by (simp add: bridge_intmodule_nsmul.simps numeral_eq_Suc)
lemma bridge_intmodule_nsmul_five [simp]: "bridge_intmodule_nsmul (5::nat) x = x + x + x + x + x"
  by (simp add: bridge_intmodule_nsmul.simps numeral_eq_Suc)
lemma bridge_intmodule_nsmul_seven [simp]: "bridge_intmodule_nsmul (7::nat) x = x + x + x + x + x + x + x"
  by (simp add: bridge_intmodule_nsmul.simps numeral_eq_Suc)
lemma bridge_intmodule_nsmul_nine [simp]: "bridge_intmodule_nsmul (9::nat) x = x + x + x + x + x + x + x + x + x"
  by (simp add: bridge_intmodule_nsmul.simps numeral_eq_Suc)
lemma bridge_intmodule_zsmul_five [simp]: "bridge_intmodule_zsmul (5::int) x = x + x + x + x + x"
  by (simp add: bridge_intmodule_zsmul_def numeral_eq_Suc)
lemma bridge_intmodule_zsmul_neg_two [simp]: "bridge_intmodule_zsmul (-2::int) x = -(x + x)"
  by (simp add: bridge_intmodule_zsmul_def numeral_eq_Suc)
lemma bridge_intmodule_zsmul_neg_three [simp]: "bridge_intmodule_zsmul (-3::int) x = -(x + x + x)"
  by (simp add: bridge_intmodule_zsmul_def numeral_eq_Suc)
lemma bridge_intmodule_nsmul_add [simp]:
  "bridge_intmodule_nsmul n (x + y) = bridge_intmodule_nsmul n x + bridge_intmodule_nsmul n y"
  for n and x y :: "'a::ab_group_add"
  by (induction n) (simp_all add: algebra_simps)
lemma bridge_intmodule_nsmul_neg [simp]:
  "bridge_intmodule_nsmul n (-x) = - bridge_intmodule_nsmul n x"
  for n and x :: "'a::ab_group_add"
  by (induction n) (simp_all add: algebra_simps)
lemma bridge_intmodule_nsmul_zero [simp]:
  "bridge_intmodule_nsmul n (0::'a::monoid_add) = 0"
  by (induction n) (simp_all add: bridge_intmodule_nsmul.simps)
lemma bridge_intmodule_nsmul_cancel:
  fixes x y :: "'a::monoid_add"
  assumes inj: "(\<forall>k::nat. (\<forall>x y::'a::monoid_add. k \<noteq> 0 \<longrightarrow> bridge_intmodule_nsmul k x = bridge_intmodule_nsmul k y \<longrightarrow> x = y))"
    and equal: "bridge_intmodule_nsmul n x = bridge_intmodule_nsmul n y"
    and nonzero: "n \<noteq> 0"
  shows "x = y"
  using inj equal nonzero by blast
lemma bridge_intmodule_nsmul_sum_cancel:
  fixes x y :: "'a::ab_group_add"
  assumes inj: "(\<forall>k::nat. (\<forall>x y::'a::ab_group_add. k \<noteq> 0 \<longrightarrow> bridge_intmodule_nsmul k x = bridge_intmodule_nsmul k y \<longrightarrow> x = y))"
    and sum: "bridge_intmodule_nsmul n x + bridge_intmodule_nsmul n y = 0"
    and nonzero: "n \<noteq> 0"
  shows "x = - y"
proof -
  have equal: "bridge_intmodule_nsmul n (x + y) = bridge_intmodule_nsmul n 0"
    using sum by (simp add: bridge_intmodule_nsmul_add)
  have "x + y = 0" by (rule bridge_intmodule_nsmul_cancel[OF inj equal nonzero])
  then show ?thesis by (simp add: add_eq_0_iff2)
qed
lemma bridge_intmodule_double_zero_cancel:
  fixes x :: "'a::ab_group_add"
  assumes inj: "(\<forall>k::nat. (\<forall>x y::'a::ab_group_add. k \<noteq> 0 \<longrightarrow> bridge_intmodule_nsmul k x = bridge_intmodule_nsmul k y \<longrightarrow> x = y))"
    and sum: "x + x = 0"
  shows "x = 0"
proof -
  have equal: "bridge_intmodule_nsmul (2::nat) x = bridge_intmodule_nsmul (2::nat) 0"
    using sum by simp
  show ?thesis by (rule bridge_intmodule_nsmul_cancel[OF inj equal]; simp)
qed
lemma bridge_intmodule_nsmul_two_three_cancel:
  fixes x y z :: "'a::ab_group_add"
  assumes inj: "(\<forall>k::nat. (\<forall>x y::'a::ab_group_add. k \<noteq> 0 \<longrightarrow> bridge_intmodule_nsmul k x = bridge_intmodule_nsmul k y \<longrightarrow> x = y))"
    and sum: "bridge_intmodule_nsmul (2::nat) x + bridge_intmodule_nsmul (3::nat) y = 0"
    and link: "y = bridge_intmodule_nsmul (2::nat) z"
  shows "x + y + z = 0"
proof -
  have doubled: "bridge_intmodule_nsmul (2::nat) (x + bridge_intmodule_nsmul (3::nat) z) = 0"
    using sum link by (simp add: bridge_intmodule_nsmul_add ac_simps)
  have cancel: "x + bridge_intmodule_nsmul (3::nat) z = 0"
  proof -
    have equal: "bridge_intmodule_nsmul (2::nat) (x + bridge_intmodule_nsmul (3::nat) z) = bridge_intmodule_nsmul (2::nat) 0"
      using doubled by simp
    show ?thesis by (rule bridge_intmodule_nsmul_cancel[OF inj equal]; simp)
  qed
  show ?thesis using link cancel by (simp add: bridge_intmodule_nsmul_three ac_simps)
qed
lemma bridge_intmodule_nsmul_two_three_neg_cancel:
  fixes x y z :: "'a::ab_group_add"
  assumes inj: "(\<forall>k::nat. (\<forall>x y::'a::ab_group_add. k \<noteq> 0 \<longrightarrow> bridge_intmodule_nsmul k x = bridge_intmodule_nsmul k y \<longrightarrow> x = y))"
    and not_zero: "x + y + z \<noteq> 0"
    and scalar: "bridge_intmodule_zsmul (- (3::int)) y = bridge_intmodule_nsmul (2::nat) x"
    and link: "y = bridge_intmodule_nsmul (2::nat) z"
  shows False
proof -
  have scalar_rev: "- bridge_intmodule_nsmul (3::nat) y = bridge_intmodule_nsmul (2::nat) x"
    using scalar by (simp add: bridge_intmodule_zsmul_neg_three)
  have scalar': "bridge_intmodule_nsmul (2::nat) x = - bridge_intmodule_nsmul (3::nat) y"
    by (rule sym[OF scalar_rev])
  have sum: "bridge_intmodule_nsmul (2::nat) x + bridge_intmodule_nsmul (3::nat) y = 0"
    using scalar' by (simp add: add_eq_0_iff2)
  have result: "x + y + z = 0"
    by (rule bridge_intmodule_nsmul_two_three_cancel[OF inj sum link])
  with not_zero show False by contradiction
qed
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "simp add: bridge_folds" then
    let equations := r#"lemma bridge_foldr_guard:
  assumes "xs \<in> lists A" "z \<in> B" "\<And>x y. x \<in> A \<Longrightarrow> y \<in> B \<Longrightarrow> f x y \<in> B"
  shows "foldr (\<lambda>x. if x \<in> A then (\<lambda>y. if y \<in> B then f x y else undefined) else undefined) xs z = foldr f xs z"
proof -
  have closed: "ts \<in> lists A \<Longrightarrow> foldr f ts z \<in> B" for ts
    by (induction ts) (auto intro: assms)
  show ?thesis using assms(1) by (induction xs) (auto simp: closed)
qed
lemma bridge_foldl_guard:
  assumes "xs \<in> lists A" "z \<in> B" "\<And>x y. x \<in> A \<Longrightarrow> y \<in> B \<Longrightarrow> f y x \<in> B"
  shows "foldl (\<lambda>y. if y \<in> B then (\<lambda>x. if x \<in> A then f y x else undefined) else undefined) z xs = foldl f z xs"
  using assms(1,2) by (induction xs arbitrary: z) (auto intro: assms(3))
lemma bridge_foldr_map: "foldr (\<lambda>x y. f x # y) xs z = map f xs @ z"
  by (induction xs) auto
lemma bridge_foldr_filter: "foldr (\<lambda>x y. if p x then f x # y else y) xs z = map f (filter p xs) @ z"
  by (induction xs) auto
lemma bridge_foldl_map: "foldl (\<lambda>y x. f x # y) z xs = rev (map f xs) @ z"
  by (induction xs arbitrary: z) auto
lemma bridge_foldr_concat: "foldr (\<lambda>x y. f x @ y) xs z = concat (map f xs) @ z"
  by (induction xs) auto
lemma bridge_foldl_concat: "foldl (\<lambda>y x. y @ f x) z xs = z @ concat (map f xs)"
  by (induction xs arbitrary: z) auto
lemma bridge_foldr_rev: "foldr (\<lambda>x y. y @ f x) xs z = z @ concat (rev (map f xs))"
  by (induction xs) auto
lemma bridge_foldl_rev: "foldl (\<lambda>y x. f x @ y) z xs = concat (rev (map f xs)) @ z"
  by (induction xs arbitrary: z) auto
lemmas bridge_folds = bridge_foldr_guard bridge_foldl_guard bridge_foldr_map bridge_foldr_filter
  bridge_foldl_map bridge_foldr_concat bridge_foldl_concat bridge_foldr_rev bridge_foldl_rev
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "bridge_filter_map_concat" then
    let equations := r#"lemma bridge_filter_map_concat:
  assumes "\<forall>x\<in>set xs. x \<in> A"
  shows "map the (filter (\<lambda>v. v \<noteq> None) (map f xs)) =
    concat (map (\<lambda>x. if x \<in> A then if f x = None then [] else [the (f x)] else undefined) xs)"
  using assms by (induction xs) (auto split: option.splits)
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "bridge_concat_map_congr_mem" then
    let equations := r#"lemma bridge_concat_map_congr_mem:
  assumes "\<forall>x\<in>set xs. x \<in> A"
    and "\<forall>x. x \<in> A \<longrightarrow> x \<in> set xs \<longrightarrow> f x = g x"
  shows "concat (map f xs) = concat (map g xs)"
  using assms by (induction xs) auto
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "bridge_foldl_append_guard" then
    let equations := r#"lemma bridge_lists_append: "xs \<in> lists A \<Longrightarrow> ys \<in> lists A \<Longrightarrow> xs @ ys \<in> lists A"
  by (auto simp: lists_eq_set)
lemma bridge_foldl_append_guard:
  assumes "xs \<in> lists A"
    and "z \<in> lists B"
    and "f \<in> {g. \<forall>x. if x \<in> A then g x \<in> lists B else g x = undefined}"
  shows "foldl (\<lambda>acc. if acc \<in> lists B then (\<lambda>x. if x \<in> A then acc @ f x else undefined) else undefined) z xs =
    z @ concat (map (\<lambda>x. if x \<in> A then f x else undefined) xs)"
proof -
  have guarded:
    "foldl (\<lambda>acc. if acc \<in> lists B then (\<lambda>x. if x \<in> A then acc @ f x else undefined) else undefined) z xs =
      foldl (\<lambda>acc x. acc @ f x) z xs"
  proof (rule bridge_foldl_guard[OF assms(1) assms(2)])
    fix x acc
    assume xA: "x \<in> A" and accB: "acc \<in> lists B"
    have fxB: "f x \<in> lists B" using assms(3) xA by auto
    from bridge_lists_append[OF accB fxB] show "acc @ f x \<in> lists B" .
  qed
  have appended: "foldl (\<lambda>acc x. acc @ f x) z xs = z @ concat (map f xs)"
    by (induction xs arbitrary: z) auto
  have mapped: "map f xs = map (\<lambda>x. if x \<in> A then f x else undefined) xs"
    using assms(1) by (auto simp: lists_eq_set)
  show ?thesis using guarded appended mapped by simp
qed
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "simp only: bridge_map_id" then
    let equations := r#"lemma bridge_map_id [simp]:
  "xs \<in> lists A \<Longrightarrow> map (\<lambda>x. if x \<in> A then x else undefined) xs = xs"
  by (induction xs) auto
lemma bridge_filter_some [simp]:
  "xs \<in> lists A \<Longrightarrow> map the (filter (\<lambda>v. v \<noteq> None)
    (map (\<lambda>x. if x \<in> A then Some x else undefined) xs)) = xs"
  by (induction xs) auto
lemma bridge_fold_cons [simp]:
  "xs \<in> lists A \<Longrightarrow> ys \<in> lists A \<Longrightarrow>
    foldr (\<lambda>x. if x \<in> A then (\<lambda>zs. if zs \<in> lists A then x # zs else undefined) else undefined) xs ys = xs @ ys"
  by (induction xs) auto
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "(bridge_replace " then
    let equations := r#"fun bridge_replace :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "bridge_replace eq a b [] = []"
| "bridge_replace eq a b (x # xs) = (if eq a x then b # xs else x # bridge_replace eq a b xs)"
lemma bridge_replace_length [simp]: "length (bridge_replace eq a b xs) = length xs"
  by (induction xs) auto
lemma bridge_replace_absent [simp]: "a \<notin> set xs \<Longrightarrow> bridge_replace (=) a b xs = xs"
  by (induction xs) auto
lemma bridge_replace_append [simp]: "bridge_replace (=) a b (xs @ ys) =
    (if a \<in> set xs then bridge_replace (=) a b xs @ ys else xs @ bridge_replace (=) a b ys)"
  by (induction xs) auto
"#
    out := out.replace "lemma l0:" (equations ++ "lemma l0:")
  if out.contains "(bridge_rtc " then
    out := out.replace "lemma l0:" (closureLemmas ++ "lemma l0:")
  if out.contains "(tl " then
    let tails := r#"lemma bridge_tl_update [simp]: "tl (xs[Suc i := a]) = (tl xs)[i := a]"
  by (cases xs) simp_all
lemma bridge_tl_append [simp]: "xs \<noteq> [] \<Longrightarrow> tl (xs @ ys) = tl xs @ ys"
  by (cases xs) simp_all
lemma bridge_tl_replicate [simp]: "tl (replicate n a) = replicate (n - 1) a"
  by (cases n) simp_all
"#
    out := out.replace "lemma l0:" (tails ++ "lemma l0:")
  let hasAppendConsGoal := (out.splitOn "lemma l").any fun chunk =>
    let statement := (chunk.splitOn "\n").headD ""
    statement.contains " @ " && statement.contains " # " &&
      statement.contains " = " && statement.contains "longleftrightarrow"
  if hasAppendConsGoal then
    let appendCons := r#"lemma bridge_append_cons [simp]:
  "xs @ ys = a # zs \<longleftrightarrow> (xs = [] \<and> ys = a # zs) \<or> (\<exists>ws. xs = a # ws \<and> zs = ws @ ys)"
  by (cases xs) auto
"#
    out := out.replace "lemma l0:" (appendCons ++ "lemma l0:")
  let hasAppendReplicateGoal := (out.splitOn "lemma l").any fun chunk =>
    let statement := (chunk.splitOn "\n").headD ""
    statement.contains " @ " && statement.contains "replicate " &&
      statement.contains " = " && statement.contains "longleftrightarrow"
  if hasAppendReplicateGoal then
    let appendReplicate := r#"lemma bridge_append_replicate [simp]:
  "xs @ ys = replicate n a \<longleftrightarrow>
    xs = replicate (length xs) a \<and> ys = replicate (length ys) a \<and> length xs + length ys = n"
proof (induction xs arbitrary: n)
  case Nil
  then show ?case by (auto simp: length_replicate)
next
  case (Cons x xs)
  then show ?case by (cases n) (simp_all add: Cons.IH)
qed
"#
    out := out.replace "lemma l0:" (appendReplicate ++ "lemma l0:")
  if out.contains "rule bridge_filter_le" then
    out := out.replace "lemma l0:" (filterLemmas ++ "lemma l0:")
  if out.contains "bridge_log " || out.contains "bridge_tz " then
    out := out.replace "lemma l0:" (zeroCountLemmas ++ "lemma l0:")
  if out.contains "drule low_digits" then out := out.replace "lemma l0:" (lowDigits ++ "lemma l0:")
  if out.contains "bridge_complete_lattice_range_bound" then
    out := out.replace "lemma l0:" (completeLatticeRangeBoundLemma ++ "lemma l0:")
  if out.contains "bridge_himp_top" then
    out := out.replace "lemma l0:" (completeLatticeHeytingBoundLemma ++ "lemma l0:")
  if out.contains "bridge_Sup_bool" then
    out := out.replace "lemma l0:" (completeLatticeSupImageLemmas ++ "lemma l0:")
  if out.contains "rat" then out := out.replace "imports Main begin" "imports Main \"HOL.Rat\" begin"
  if out.contains "bridge_eq_true" || out.contains "bridge_eq_false" then
    let reflected := r#"lemma bridge_eq_true: "P \<Longrightarrow> P = True" for P
  by blast
lemma bridge_eq_false: "\<not> P \<Longrightarrow> P = False" for P
  by blast
"#
    out := out.replace "lemma l0:" (reflected ++ "lemma l0:")
  out := ds.pruneUnusedDatatypeDeclarations out
  return out ++ "end\n"
end Bridge

private structure RecoveredExample where
  line : Nat
  type : Expr
  value : Expr
  levelParams : List Name
  supportSourceNames : Array Name
  support : Array (Name × Declaration)

private structure RecoverySourceSpan where
  startLine : Nat
  startColumn : Nat
  endLine : Nat
  endColumn : Nat

private structure RecoveryDeclaration where
  line : Nat
  info : Elab.Term.DeclValueInfo
  env : Environment
  valueSpan : RecoverySourceSpan

private structure RecoveryBody where
  value : Expr
  span : RecoverySourceSpan

private structure RecoveryCommandSnapshot where
  decls : Array RecoveryDeclaration
  bodies : Array RecoveryBody

private structure RecoveryDependencyState where
  active : Std.HashSet Name := {}
  done : Std.HashSet Name := {}
  declarations : Array (Name × Declaration) := #[]

private def recoverySpan? (fileMap : FileMap) (stx : Syntax) : Option RecoverySourceSpan := do
  match stx.getPos?, stx.getTailPos? with
  | some startPos, some stopPos =>
    let start := fileMap.toPosition startPos
    let stop := fileMap.toPosition stopPos
    some { startLine := start.line, startColumn := start.column, endLine := stop.line, endColumn := stop.column }
  | _, _ => none

private def sourcePositionLE (left right : Nat × Nat) : Bool :=
  left.1 < right.1 || (left.1 == right.1 && left.2 <= right.2)

private def recoverySpanContains (outer inner : RecoverySourceSpan) : Bool :=
  sourcePositionLE (outer.startLine, outer.startColumn) (inner.startLine, inner.startColumn) &&
  sourcePositionLE (inner.endLine, inner.endColumn) (outer.endLine, outer.endColumn)

private def anonymousExampleName (name : Name) : Bool :=
  match name with
  | .str _ "_example" => true
  | _ => false

private partial def dependsOnSorryFrom (env : Environment) (seen : Std.HashSet Name) : List Name → Bool
  | [] => false
  | name :: rest =>
    if name == ``sorryAx then true
    else if seen.contains name then dependsOnSorryFrom env seen rest
    else
      let seen := seen.insert name
      match env.find? name with
      | none => dependsOnSorryFrom env seen rest
      | some info =>
        if info.type.hasSorry then true
        else
          let deps := info.type.getUsedConstants.toList ++
            (info.value? true).toList.flatMap fun value =>
              if value.hasSorry then [``sorryAx] else value.getUsedConstants.toList
          dependsOnSorryFrom env seen (deps ++ rest)

private def dependsOnSorry (env : Environment) (exprs : Array Expr) : Bool :=
  exprs.any Expr.hasSorry || dependsOnSorryFrom env {} (exprs.toList.flatMap fun expr => expr.getUsedConstants.toList)

private def recoveryDeclaration? (info : ConstantInfo) : Option Declaration :=
  match info with
  | .defnInfo value => some (.defnDecl value)
  | .thmInfo value => some (.thmDecl value)
  | .opaqueInfo value => some (.opaqueDecl value)
  | _ => none

private partial def collectRecoveryDependency (source target : Environment) (name : Name)
    (state : RecoveryDependencyState) : Option RecoveryDependencyState := do
  if target.contains name || state.done.contains name then
    pure state
  else if state.active.contains name || !name.isInternal then
    none
  else
    let info ← source.find? name
    let declaration ← recoveryDeclaration? info
    let deps := info.type.getUsedConstants.toList ++
      (info.value? true).toList.flatMap fun value => value.getUsedConstants.toList
    let mut state := { state with active := state.active.insert name }
    for dep in deps do
      state ← collectRecoveryDependency source target dep state
    pure { state with
      active := state.active.erase name
      done := state.done.insert name
      declarations := state.declarations.push (name, declaration)
    }

private def recoveryDependencies? (source target : Environment) (exprs : Array Expr) : Option (Array (Name × Declaration)) := do
  let mut state : RecoveryDependencyState := {}
  for name in exprs.toList.flatMap fun expr => expr.getUsedConstants.toList do
    state ← collectRecoveryDependency source target name state
  pure state.declarations

private def renameRecoveryExpr (renames : Std.HashMap Name Name) (expr : Expr) : Expr :=
  expr.replace fun node => do
    let .const name levels := node | none
    let newName ← renames.get? name
    some (mkConst newName levels)

private partial def freshRecoverySupportName (env : Environment) (line index attempt : Nat) : Name :=
  let linePrefix := Name.str `SurveyRecoverySupport (toString line)
  let candidate := Name.str linePrefix (toString index ++ "_" ++ toString attempt)
  if env.contains candidate then freshRecoverySupportName env line index (attempt + 1) else candidate

private def renameRecoveryDeclaration (renames : Std.HashMap Name Name) (declaration : Declaration) : Option Declaration :=
  match declaration with
  | .defnDecl value => do
    let name ← renames.get? value.name
    pure <| .defnDecl { value with name := name, type := renameRecoveryExpr renames value.type, value := renameRecoveryExpr renames value.value }
  | .thmDecl value => do
    let name ← renames.get? value.name
    pure <| .thmDecl { value with name := name, type := renameRecoveryExpr renames value.type, value := renameRecoveryExpr renames value.value }
  | _ => none

private def checkedExampleValue? (env : Environment) (name : Name) : Option (Expr × Expr × List Name) := do
  let some (.defnInfo exampleDef) := env.find? name | none
  guard (!exampleDef.value.hasSorry && !exampleDef.value.hasMVar && !exampleDef.value.hasFVar)
  guard (!dependsOnSorry env #[exampleDef.value, exampleDef.type])
  let sort ← (Kernel.check env {} exampleDef.type).toOption
  guard ((Kernel.isDefEq env {} sort (mkSort .zero)).toOption == some true)
  let inferred ← (Kernel.check env {} exampleDef.value).toOption
  guard ((Kernel.isDefEq env {} inferred exampleDef.type).toOption == some true)
  pure (exampleDef.type, exampleDef.value, exampleDef.levelParams)

private def recoverExamples (snap : Language.Lean.InitialSnapshot) (targetEnv : Environment)
    (wanted : Array Nat) : IO (Array RecoveredExample) := do
  let commandSnapshots? := Language.Lean.foldCmdSnaps? snap (#[] : Array RecoveryCommandSnapshot) fun snapshots command =>
    match command.elabSnap.infoTreeSnap.get.infoTree? with
    | none => snapshots
    | some tree =>
      let (decls, bodies) := tree.foldInfo (init := ((#[] : Array RecoveryDeclaration), (#[] : Array RecoveryBody))) fun context info rows =>
        match info with
        | .ofCustomInfo custom =>
          if let some decl := custom.value.get? Elab.Term.DeclValueInfo then
            if decl.isProof && anonymousExampleName decl.declName then
              match recoverySpan? context.fileMap decl.headerRef, recoverySpan? context.fileMap info.stx with
              | some header, some valueSpan =>
                ((rows.1.push ({ line := header.startLine, info := decl, env := context.env, valueSpan } : RecoveryDeclaration)), rows.2)
              | _, _ => rows
            else rows
          else if let some body := custom.value.get? Elab.Term.BodyInfo then
            match body.value?, recoverySpan? context.fileMap info.stx with
            | some value, some bodySpan =>
              let value := (instantiateMVarsCore context.mctx value).1
              (rows.1, rows.2.push ({ value, span := bodySpan } : RecoveryBody))
            | _, _ => rows
          else rows
        | _ => rows
      snapshots.push { decls, bodies }
  let mut recovered := #[]
  for command in commandSnapshots?.getD #[] do
    if command.decls.size != 1 || command.bodies.size != 1 then continue
    let some decl := command.decls[0]? | continue
    let line := decl.line
    if !wanted.contains line then continue
    let some body := command.bodies[0]? | continue
    if !recoverySpanContains decl.valueSpan body.span then
      IO.println s!"EXAMPLE-REJECT {line} body-span-mismatch"
      continue
    if body.value.hasSorry || body.value.hasMVar then
      IO.println s!"EXAMPLE-REJECT {line} body-not-closed-or-sorry"
      continue
    match checkedExampleValue? decl.env decl.info.declName with
    | some (type, value, levelParams) =>
      match recoveryDependencies? decl.env targetEnv #[type, value] with
      | some support =>
        let mut renames : Std.HashMap Name Name := {}
        for index in [:support.size] do
          let some (oldName, _) := support[index]? | continue
          renames := renames.insert oldName (freshRecoverySupportName targetEnv line index 0)
        let mut renamedSupport := #[]
        let mut renameOk := true
        for (oldName, declaration) in support do
          match renames.get? oldName with
          | none => renameOk := false
          | some newName =>
            match renameRecoveryDeclaration renames declaration with
            | some renamed => renamedSupport := renamedSupport.push (newName, renamed)
            | none => renameOk := false
        if renameOk then
          recovered := recovered.push { line, type := renameRecoveryExpr renames type, value := renameRecoveryExpr renames value, levelParams, supportSourceNames := support.map Prod.fst, support := renamedSupport }
        else IO.println s!"EXAMPLE-REJECT {line} unsupported-proof-dependency"
      | none => IO.println s!"EXAMPLE-REJECT {line} unavailable-proof-dependency"
    | none => IO.println s!"EXAMPLE-REJECT {line} declaration-kernel-check-failed-or-not-proposition"
  pure recovered

private def runFrontendForRecovery (input : String) (opts : Options) (fileName : String)
    (wanted : Array Nat) (officialElab : Bool := false) : IO (Option Environment × Bool × Array RecoveredExample) := do
  let opts := if officialElab then
      (opts.setBool `Elab.inServer true).setBool `compiler.postponeCompile false
    else opts
  let inputCtx := Parser.mkInputContext input fileName
  let opts := Lean.internal.cmdlineSnapshots.setIfNotSet opts true
  let opts := Elab.async.setIfNotSet opts true
  let ctx := { inputCtx with }
  let setup stx := do
    return .ok {
      imports := stx.imports
      isModule := stx.isModule
      mainModuleName := `ReplayInput
      opts
      trustLevel := 0
      plugins := #[]
    }
  let snap ← Language.Lean.process setup none ctx
  let snaps := Language.toSnapshotTree snap
  let hasErrors ← snaps.runAndReport opts false {}
  let some cmdState := Language.Lean.waitForFinalCmdState? snap
    | return (none, true, #[])
  let examples ← recoverExamples snap cmdState.env wanted
  return (some cmdState.env, hasErrors, examples)

unsafe def main (args : List String) : IO Unit := do
  let officialElab := args.head? == some "--survey-official" ||
    args.head? == some "--survey-recovery-official"
  let recovery := args.head? == some "--survey-recovery" ||
    args.head? == some "--survey-recovery-official"
  let statementReplay := args.head? == some "--statement-replay"
  let strictProofTerms := args.head? == some "--survey-strict-proof-terms"
  let survey := args.head? == some "--survey" || args.head? == some "--survey-official" || recovery || statementReplay || strictProofTerms
  let (file,dest,wanted) ← match args with
    | ["--statement-replay",file,dest,manifest] => do
      let lines := (← IO.FS.readFile manifest).splitOn ","
      let some ns := lines.mapM String.toNat? | throw (IO.userError "invalid line manifest")
      pure (file,dest,some ns.toArray)
    | ["--survey-strict-proof-terms",file,dest,manifest] => do
      let lines := (← IO.FS.readFile manifest).splitOn ","
      let some ns := lines.mapM String.toNat? | throw (IO.userError "invalid line manifest")
      pure (file,dest,some ns.toArray)
    | ["--survey",file,dest,manifest] => do
      let lines := (← IO.FS.readFile manifest).splitOn ","
      let some ns := lines.mapM String.toNat? | throw (IO.userError "invalid line manifest")
      pure (file,dest,some ns.toArray)
    | ["--survey-recovery",file,dest,manifest,_statusFile] => do
      let lines := (← IO.FS.readFile manifest).splitOn ","
      let some ns := lines.mapM String.toNat? | throw (IO.userError "invalid line manifest")
      pure (file,dest,some ns.toArray)
    | ["--survey-official",file,dest,manifest] => do
      let lines := (← IO.FS.readFile manifest).splitOn ","
      let some ns := lines.mapM String.toNat? | throw (IO.userError "invalid line manifest")
      pure (file,dest,some ns.toArray)
    | ["--survey-recovery-official",file,dest,manifest,_statusFile] => do
      let lines := (← IO.FS.readFile manifest).splitOn ","
      let some ns := lines.mapM String.toNat? | throw (IO.userError "invalid line manifest")
      pure (file,dest,some ns.toArray)
    | ["--survey",file,dest] | [file,dest] => pure (file,dest,none)
    | _ => throw (IO.userError "expected [--survey|--statement-replay|--survey-strict-proof-terms] INPUT.lean OUTPUT.thy survey-lines")
  let statusFile ← if recovery then
    match args with
    | ["--survey-recovery",_,_,_,statusFile] |
        ["--survey-recovery-official",_,_,_,statusFile] => pure statusFile
    | _ => throw (IO.userError "missing recovery status path")
  else pure ""
  enableInitializersExecution
  initSearchPath (← findSysroot)
  -- The survey gives anonymous examples synthetic definition names. Avoid
  -- adding a defProp warning inside the fixture's #guard_msgs block.
  let opts : Options := if wanted.isSome && !recovery then ({} : Options).setBool `linter.defProp false else {}
  let opts := if officialElab then
      (opts.setBool `Elab.inServer true).setBool `compiler.postponeCompile false
    else opts
  let source ← IO.FS.readFile file
  let (env?, recoveredExamples) ← if recovery then do
    let (env?, hasErrors, examples) ← runFrontendForRecovery source opts file (wanted.getD #[]) officialElab
    let status := Json.mkObj [
      ("frontendHasErrors", toJson hasErrors),
      ("environmentAvailable", toJson env?.isSome),
      ("sourceBytes", toJson source.utf8ByteSize),
      ("recoveredExamples", toJson (examples.map (·.line))),
      ("recoverySupport", toJson (examples.map fun recovered => Json.mkObj [
        ("line", toJson recovered.line),
        ("sourceNames", toJson (recovered.supportSourceNames.map Name.toString)),
        ("renamedNames", toJson (recovered.support.map fun row => row.1.toString))
      ]))
    ]
    IO.FS.writeFile statusFile (status.compress ++ "\n")
    pure (env?, examples)
  else do
    let some env ← Elab.runFrontend source opts file `ReplayInput
      | throw (IO.userError "Lean rejected input")
    pure (some env, (#[] : Array RecoveredExample))
  if recovery && env?.isNone then return
  let some env := env? | throw (IO.userError "Lean rejected input header")
  let mut addExamples : Array RecoveredExample := #[]
  for recovered in recoveredExamples do
    let name := Name.str `SurveyRecoveredExample (toString recovered.line)
    if (env.find? name).isSome then
      IO.println s!"EXAMPLE-REJECT {recovered.line} synthetic-name-collision"
    else addExamples := addExamples.push recovered
  let core : CoreM String := do
    let mut recoveredMappings : Array (Name × Nat) := #[]
    for recovered in addExamples do
      for (supportName, declaration) in recovered.support do
        let env ← getEnv
        unless env.contains supportName do addDecl declaration
      let name := Name.str `SurveyRecoveredExample (toString recovered.line)
      let theoremVal : TheoremVal := {
        name, levelParams := recovered.levelParams, type := recovered.type, value := recovered.value
      }
      addDecl (.thmDecl theoremVal)
      recoveredMappings := recoveredMappings.push (name, recovered.line)
    let env ← getEnv
    let recoverySupport := addExamples.foldl (fun names recovered => names ++ recovered.support.map Prod.fst) #[]
    Bridge.render env survey wanted recoveredMappings recoverySupport statementReplay strictProofTerms
  let (result,_) ← core.toIO {fileName := file, fileMap := default} {env}
  IO.FS.writeFile dest result
