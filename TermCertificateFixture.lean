import Lean

open Lean Elab Command

namespace MinimalTermCertificate

inductive Formula where
  | atom (index : Nat)
  | imp (left right : Formula)
  deriving Inhabited, BEq, Repr

inductive Proof where
  | hyp (slot : Nat)
  | lam (body : Proof)
  deriving Inhabited, Repr

inductive Bound where
  | atom (index : Nat)
  | hyp (sourceIndex : Nat) (formula : Formula)
  | ignored
  deriving Inhabited, Repr

def checkedBound (context : Array (Bound × Option String)) (index : Nat) : Except String (Bound × Option String) := do
  if index >= context.size then throw s!"de Bruijn index {index} is outside context of size {context.size}"
  let position := context.size - 1 - index
  let some bound := context[position]? | throw s!"missing de Bruijn slot {index}"
  return bound

def jsonFormula : Formula → Json
  | .atom index => Json.mkObj [("atom", toJson index)]
  | .imp left right => Json.mkObj [("imp", toJson #[jsonFormula left, jsonFormula right])]

def jsonProof : Proof → Json
  | .hyp slot => Json.mkObj [("hyp", toJson slot)]
  | .lam body => Json.mkObj [("lam", jsonProof body)]

-- The richer atom table preserves local proposition identifiers separately
-- from de Bruijn positions, so every reference is tied to its binder name.
partial def formulaOfWith (context : Array (Bound × Option String)) (expr : Expr) : Except String Formula := do
  match expr.consumeMData with
  | .bvar index =>
      let (bound, _) ← checkedBound context index
      match bound with
      | .atom atomIndex => return .atom atomIndex
      | .hyp _ _ => throw "proof assumption used as a proposition atom"
      | .ignored => throw "anonymous binder used as a proposition atom"
  | .forallE _ domain body _ =>
      let left ← formulaOfWith context domain
      let right ← formulaOfWith (context.push (.ignored, none)) body
      return .imp left right
  | .const name _ => throw s!"global proposition constant is outside this fragment: {name}"
  | _ => throw s!"unsupported proposition syntax: {expr}"

partial def extractProofRef (context : Array (Bound × Option String)) (expr : Expr) : Except String Proof := do
  match expr.consumeMData with
  | .bvar index =>
      let (bound, _) ← checkedBound context index
      match bound with
      | .hyp sourceIndex _ =>
          let position := context.size - 1 - index
          let newer := context.extract (position + 1) context.size
          let slot := newer.foldl (fun count entry => match entry.1 with
            | .hyp _ _ => count + 1
            | _ => count) 0
          return .hyp slot
      | .atom _ => throw "a proposition parameter was used as a proof"
      | .ignored => throw "an anonymous binder was used as a proof"
  | _ => throw s!"unsupported source proof term; expected an exact local assumption reference, got {expr}"

def formulaJsonName : Formula → Json
  | .atom index => toJson index
  | .imp left right => toJson #[formulaJsonName left, formulaJsonName right]

def extractCertificate (info : ConstantInfo) : Except String Json := do
  let .thmInfo theoremVal := info | throw "target is not a theorem declaration"
  let mut type := theoremVal.type
  let mut proof := theoremVal.value
  let mut context : Array (Bound × Option String) := #[]
  let mut atoms : Array Json := #[]
  let mut assumptions : Array Json := #[]
  let mut assumptionFormulas : Array Formula := #[]
  let mut proofPrefix : Nat := 0
  while true do
    match type.consumeMData, proof.consumeMData with
    | .forallE sourceName domain codomain _, .lam proofName proofDomain proofBody _ =>
        if sourceName != proofName then
          throw s!"source/type binder mismatch: {sourceName} versus proof binder {proofName}"
        if domain.consumeMData != proofDomain.consumeMData then
          throw s!"proof lambda domain does not match statement binder {sourceName}: {proofDomain} != {domain}"
        if domain.consumeMData == .sort .zero then
          let atomIndex := atoms.size
          atoms := atoms.push (Json.mkObj [("index", toJson atomIndex), ("sourceName", toJson sourceName.toString)])
          context := context.push (.atom atomIndex, some sourceName.toString)
        else
          let formula ← formulaOfWith context domain
          let sourceIndex := assumptionFormulas.size
          assumptions := assumptions.push (Json.mkObj [("sourceIndex", toJson sourceIndex),
            ("sourceName", toJson sourceName.toString), ("formula", jsonFormula formula)])
          assumptionFormulas := assumptionFormulas.push formula
          context := context.push (.hyp sourceIndex formula, some sourceName.toString)
          proofPrefix := proofPrefix + 1
        type := codomain
        proof := proofBody
    | .forallE _ _ _ _, _ => throw "theorem proof does not preserve the source binder structure"
    | _, .lam _ _ _ _ => throw "proof has an extra lambda absent from the source statement"
    | _, _ => break
  let conclusion ← formulaOfWith context type
  let body ← extractProofRef context proof
  let mut certificate := body
  for _ in [:proofPrefix] do certificate := .lam certificate
  return Json.mkObj [
    ("schema", toJson "lean-implication-assumption-v1"),
    ("sourceName", toJson info.name.toString),
    ("typeExpr", toJson (reprStr theoremVal.type)),
    ("valueExpr", toJson (reprStr theoremVal.value)),
    ("atoms", toJson atoms),
    ("assumptions", toJson assumptions),
    ("conclusion", jsonFormula conclusion),
    ("proof", jsonProof certificate)
  ]

syntax (name := emitTermCertificate) "#emit_term_certificate " ident : command

elab_rules : command
  | `(#emit_term_certificate $target:ident) => do
      let info ← getConstInfo target.getId
      let some declarationRanges ← findDeclarationRanges? target.getId
        | throwError "no source range recorded for {target.getId}"
      let fileName ← getFileName
      let certificate ← match extractCertificate info with
        | .ok certificate => pure certificate
        | .error message => throwError "term certificate extraction rejected {target.getId}: {message}"
      let certificate := Json.mkObj [
        ("sourcePath", toJson fileName),
        ("sourceLine", toJson declarationRanges.range.pos.line),
        ("certificate", certificate)
      ]
      liftIO <| IO.FS.writeFile s!"term-certificate-{target.getId}.json" (certificate.compress ++ "\n")

end MinimalTermCertificate

open MinimalTermCertificate

elab "#assert_certificate_rejects_invalid_context" : command => do
  if (checkedBound #[] 0).isOk then throwError "malformed de Bruijn index was accepted"
  if (formulaOfWith #[] (.const ``True [])).isOk then
    throwError "global proposition constant was accepted outside the source-identifier fragment"

#assert_certificate_rejects_invalid_context

theorem source_identity (P Q : Prop) (hP : P) : P := hP
#emit_term_certificate source_identity

theorem source_second (P Q : Prop) (hP : P) (hQ : Q) : Q := hQ
#emit_term_certificate source_second
