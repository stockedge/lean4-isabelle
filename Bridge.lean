import Lean.Elab.Frontend
import Lean.Util.CollectAxioms
open Lean

namespace Bridge
def ty (e : Expr) : Except String String := do
  if e == mkSort .zero then return "bool"
  if e.isConstOf ``Nat then return "nat"
  throw s!"unsupported type {e}"

partial def emit (e : Expr) (ctx : List (Option String) := []) : Except String String := do
  match e with
  | .mdata _ a => emit a ctx
  | .bvar i =>
    let some (some x) := ctx[i]? | throw "dependent proof or loose variable"
    return x
  | .forallE _ a b _ =>
    if a.isAppOfArity ``Fin 1 then
      let x := s!"x{ctx.length}"
      return s!"(\\<forall>{x}::nat. {x} < {← emit a.appArg! ctx} \\<longrightarrow> {← emit b (some x :: ctx)})"
    if let .ok t := ty a then
      let x := s!"x{ctx.length}"
      return s!"(\\<forall>{x}::{t}. {← emit b (some x :: ctx)})"
    return s!"({← emit a ctx} \\<longrightarrow> {← emit b (none :: ctx)})"
  | .letE _ _ v b _ => emit (b.instantiate1 v) ctx
  | .lit (.natVal n) => return s!"({n}::nat)"
  | _ =>
    let fn := e.getAppFn.constName?.getD .anonymous
    let as := e.getAppArgs.toList
    if e.isConstOf ``True then return "True"
    if e.isConstOf ``False then return "False"
    if e.isConstOf ``Nat.zero then return "(0::nat)"
    if let [a] := as then
      if fn == ``Not then return s!"(\\<not> {← emit a ctx})"
      if fn == ``Nat.succ then return s!"(Suc {← emit a ctx})"
    if let [t,n,inst] := as then
      if fn == ``OfNat.ofNat && t.isConstOf ``Nat && inst.getAppFn.isConstOf ``instOfNatNat then
        return ← emit n ctx
    if let [t,u,v,inst,a,b] := as then
      if [t,u,v].all (·.isConstOf ``Nat) then
        for (k,wrap,base,op) in [(``HAdd.hAdd,``instHAdd,``instAddNat,"+"),
            (``HMul.hMul,``instHMul,``instMulNat,"*"), (``HSub.hSub,``instHSub,``instSubNat,"-")] do
          if fn == k && inst.isAppOfArity wrap 2 && inst.appArg!.isConstOf base then
            return s!"({← emit a ctx} {op} {← emit b ctx})"
    if let [t,inst,a,b] := as then
      if t.isConstOf ``Nat then
        for (k,base,op) in [(``LT.lt,``instLTNat,"<"),(``LE.le,``instLENat,"\\<le>")] do
          if fn == k && inst.isConstOf base then
            return s!"({← emit a ctx} {op} {← emit b ctx})"
        if fn == ``Max.max && inst.isConstOf ``Nat.instMax then
          return s!"(max {← emit a ctx} {← emit b ctx})"
    if e.isAppOfArity ``Fin.val 2 then return ← emit e.appArg! ctx
    if let [a,b] := as then
      for (k,op) in [(``And,"\\<and>"),(``Or,"\\<or>"),(``Iff,"\\<longleftrightarrow>"),
          (``Nat.add,"+"),(``Nat.mul,"*"),(``Nat.sub,"-"),(``Nat.lt,"<"),(``Nat.le,"\\<le>")] do
        if fn == k then return s!"({← emit a ctx} {op} {← emit b ctx})"
    if let [t,a,b] := as then
      if fn == ``Eq || fn == ``Ne then
        let _ ← ty t
        let op := if fn == ``Eq then "=" else "\\<noteq>"
        return s!"({← emit a ctx} {op} {← emit b ctx})"
    throw s!"unsupported expression {e}"

partial def steps (e : Expr) : Option (List String) := do
  match e with
  | .mdata _ body => steps body
  | .lam _ t body _ =>
    let rule := if (ty t).isOk then "allI" else "impI"
    return ("rule " ++ rule) :: (← steps body)
  | .letE _ _ v body _ => steps (body.instantiate1 v)
  | .bvar _ => return ["assumption"]
  | _ =>
    if e.isAppOfArity ``And.intro 4 then
      return "rule conjI" :: ((← steps e.appFn!.appArg!) ++ (← steps e.appArg!))
    if e.isAppOfArity ``Eq.refl 2 then return ["rule refl"]
    if e.isAppOfArity ``True.intro 0 then return ["rule TrueI"]
    if e.isAppOfArity ``id 1 then return ["rule impI", "assumption"]
    if e.isAppOfArity ``And.left 3 then return ["erule conjunct1"]
    if e.isAppOfArity ``And.right 3 then return ["erule conjunct2"]
    if e.isAppOfArity ``id 2 then return ← steps e.appArg!
    none

def render (env : Environment) : CoreM String := do
  let mut out := "theory Replay imports Main begin\n"
  let mut count := 0
  let names := env.constants.map₂.toList.map Prod.fst
  for n in names.mergeSort Name.lt do
    let some (.thmInfo info) := env.find? n | continue
    let axs ← collectAxioms n
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n}: forbidden axiom {ax}"
    let .ok prop := emit info.type | throwError "{n}: {repr (emit info.type)}"
    let proof := match steps info.value with
      | some rules => String.join (rules.map fun r => "  apply (" ++ r ++ ")\n") ++ "  done"
      | none => "  by (auto simp: ac_simps; presburger?)"
    IO.println s!"l{count} {n} {axs} {(steps info.value).isSome}"
    out := out ++ s!"lemma l{count}: \"{prop}\"\n{proof}\n"
    count := count + 1
  if count == 0 then throwError "no named theorems"
  return out ++ "end\n"
end Bridge

unsafe def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "expected INPUT.lean OUTPUT.thy")
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let some env ← Elab.runFrontend (← IO.FS.readFile file) {} file `ReplayInput
    | throw (IO.userError "Lean rejected input")
  let (result,_) ← (Bridge.render env).toIO {fileName := file, fileMap := default} {env}
  IO.FS.writeFile dest result
