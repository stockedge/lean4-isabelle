import Lean

open Lean

private def syntaxSpanJson (fileMap : FileMap) (stx : Syntax) : Json :=
  let start := fileMap.toPosition (stx.getPos?.getD 0)
  let stop := fileMap.toPosition (stx.getTailPos?.getD (stx.getPos?.getD 0))
  Json.mkObj [
    ("startLine", toJson start.line), ("startColumn", toJson start.column),
    ("endLine", toJson stop.line), ("endColumn", toJson stop.column)
  ]

private def commandInfoTrees (snap : Language.Lean.InitialSnapshot) : Array Elab.InfoTree :=
  (Language.Lean.foldCmdSnaps? snap (#[] : Array Elab.InfoTree) fun trees command =>
    match command.elabSnap.infoTreeSnap.get.infoTree? with
    | some tree => trees.push tree
    | none => trees).getD #[]

private partial def isExampleCommandSyntax (stx : Syntax) : Bool :=
  stx.getKind == ``Lean.Parser.Command.«example» || stx.getArgs.any isExampleCommandSyntax

unsafe def main (_ : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let input := String.intercalate "\n" [
    "namespace ExampleInfoProbe",
    "example : True := by trivial",
    "example (n : Nat) : n = n := rfl",
    "example : False := by exact True.intro",
    "example : True := by sorry",
    "example : True := by trivial",
    "end ExampleInfoProbe",
    ""
  ]
  let inputCtx := Parser.mkInputContext input "ExampleInfoProbeInput.lean"
  let ctx := { inputCtx with }
  let opts := Lean.internal.cmdlineSnapshots.setIfNotSet ({} : Options) true
  let opts := Elab.async.setIfNotSet opts true
  let setup stx := do
    return .ok {
      imports := stx.imports
      isModule := stx.isModule
      mainModuleName := `ExampleInfoProbeInput
      opts
      trustLevel := 0
      plugins := #[]
    }
  let snap ← Language.Lean.process setup none ctx
  let frontendHasErrors ← (Language.toSnapshotTree snap).runAndReport opts false {}
  let trees := commandInfoTrees snap
  let commandTheorems? := Language.Lean.foldCmdSnaps? snap (#[] : Array Json) fun rows command =>
    if !isExampleCommandSyntax command.stx then rows else
    match command.elabSnap.infoTreeSnap.get.infoTree? with
    | none => rows
    | some tree => tree.foldInfo (init := rows) fun context info rows =>
        match info with
        | .ofCustomInfo custom =>
          if let some decl := custom.value.get? Elab.Term.DeclValueInfo then
            if decl.isProof then
              let line := info.stx.getPos?.map fun pos => (context.fileMap.toPosition pos).line
              match line, context.env.find? decl.declName with
              | some line, some (.defnInfo exampleDef) =>
                rows.push <| Json.mkObj [
                  ("line", toJson line), ("name", toJson decl.declName.toString),
                  ("kind", toJson "definition"),
                  ("type", toJson (reprStr exampleDef.type)), ("hasSorry", toJson exampleDef.value.hasSorry),
                  ("hasMVar", toJson exampleDef.value.hasMVar), ("hasFVar", toJson exampleDef.value.hasFVar)
                ]
              | _, _ => rows
            else rows
          else rows
        | _ => rows
  let commandTheorems := commandTheorems?.getD #[]
  let mut proofDecls := #[]
  let mut bodyValues := #[]
  let mut expectedTypes := #[]
  let mut termInfos := #[]
  for tree in trees do
    proofDecls ← tree.foldInfoM (init := proofDecls) fun context info rows => do
      let pos := info.stx.getPos?.map context.fileMap.toPosition
      let line := pos.map (·.line)
      match info with
      | .ofCustomInfo custom =>
        if let some decl := custom.value.get? Elab.Term.DeclValueInfo then
          if decl.isProof then
            pure <| rows.push <| Json.mkObj [
              ("line", toJson line), ("name", toJson decl.declName.toString), ("isProof", toJson true),
              ("headerSpan", syntaxSpanJson context.fileMap decl.headerRef),
            ("bodySpan", syntaxSpanJson context.fileMap info.stx)
            ]
          else pure rows
        else pure rows
      | _ => pure rows
    bodyValues ← tree.foldInfoM (init := bodyValues) fun context info rows => do
      let pos := info.stx.getPos?.map context.fileMap.toPosition
      let line := pos.map (·.line)
      match info with
      | .ofCustomInfo custom =>
        if let some body := custom.value.get? Elab.Term.BodyInfo then
          pure <| rows.push <| Json.mkObj [
            ("line", toJson line), ("hasValue", toJson body.value?.isSome),
            ("hasSorry", toJson (body.value?.any Expr.hasSorry)),
            ("hasMVar", toJson (body.value?.any Expr.hasMVar)),
            ("span", syntaxSpanJson context.fileMap info.stx)
          ]
        else pure rows
      | _ => pure rows
    let (newExpectedTypes, newTermInfos) ← tree.foldInfoM (init := (expectedTypes, termInfos)) fun context info rows => do
      let pos := info.stx.getPos?.map context.fileMap.toPosition
      let line := pos.map (·.line)
      match info with
      | .ofTermInfo term =>
        let termInfos := rows.2.push <| Json.mkObj [
          ("line", toJson line),
          ("expr", toJson (reprStr term.expr)),
          ("instantiatedExpr", toJson (reprStr (instantiateMVarsCore context.mctx term.expr).1)),
          ("instantiatedHasMVar", toJson ((instantiateMVarsCore context.mctx term.expr).1.hasMVar)),
          ("expectedType", toJson (term.expectedType?.map reprStr)),
          ("fvarCount", toJson term.lctx.getFVarIds.size),
          ("fvars", toJson (term.lctx.getFVarIds.toList.map (·.name.toString))),
          ("span", syntaxSpanJson context.fileMap info.stx)
        ]
        if term.expectedType?.isSome then
          pure (rows.1.push <| Json.mkObj [
            ("line", toJson line), ("hasExpectedType", toJson true),
            ("fvarCount", toJson term.lctx.getFVarIds.size),
            ("span", syntaxSpanJson context.fileMap info.stx)
          ], termInfos)
        else pure (rows.1, termInfos)
      | _ => pure rows
    expectedTypes := newExpectedTypes
    termInfos := newTermInfos
  let output := Json.mkObj [
    ("frontendHasErrors", toJson frontendHasErrors),
    ("proofDeclarations", toJson proofDecls),
    ("bodyValues", toJson bodyValues),
    ("termExpectedTypes", toJson expectedTypes),
    ("termInfos", toJson termInfos),
    ("commandTheorems", toJson commandTheorems)
  ]
  IO.println s!"EXAMPLE_INFO_PROBE\t{output.compress}"
