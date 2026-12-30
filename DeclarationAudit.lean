import Lean

open Lean

private def declKind (stx : Syntax) : Option String :=
  let kind := stx.getKind.toString
  if kind.endsWith ".Command.theorem" || kind.endsWith ".Command.lemma" then
    some "theorem"
  else if kind.endsWith ".Command.example" then
    some "example"
  else
    none

private partial def collectCandidates (stx : Syntax) (fileMap : FileMap) : Array Json := Id.run do
  -- Some command wrappers, notably `#guard_msgs in`, contain an actual
  -- declaration without themselves being declaration commands. Walk those
  -- syntax trees and retain every declaration node with its own source span.
  -- Do not walk syntax quotations: their command-shaped children describe
  -- syntax values, not declarations in the source module.
  if stx.isQuot then return #[]
  if let some declarationKind := declKind stx then
    let some rawPos := stx.getPos? | return #[]
    let pos := fileMap.toPosition rawPos
    let endPos := fileMap.toPosition (stx.getTailPos?.getD rawPos)
    return #[Json.mkObj [
      ("kind", toJson declarationKind),
      ("line", toJson pos.line),
      ("column", toJson pos.column),
      ("endLine", toJson endPos.line),
      ("endColumn", toJson endPos.column)
    ]]
  let mut found : Array Json := #[]
  for child in stx.getArgs do
    found := found ++ collectCandidates child fileMap
  return found

private def syntaxCandidates (cmd : Syntax) (fileMap : FileMap) : Array Json :=
  collectCandidates cmd fileMap

private def parseFile (env : Environment) (file : String) : IO Json := do
  let source ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext source file
  let (_, initialState, initialMessages) ← Parser.parseHeader inputCtx
  let parserContext : Parser.ParserModuleContext := { env, options := {} }
  let mut state := initialState
  let mut messages := initialMessages
  let mut candidates : Array Json := #[]
  let mut steps := 0
  repeat
    let (cmd, nextState, nextMessages) := Parser.parseCommand inputCtx parserContext state messages
    messages := nextMessages
    if Parser.isTerminalCommand cmd then break
    candidates := candidates ++ syntaxCandidates cmd inputCtx.fileMap
    steps := steps + 1
    if steps > source.length + 1 then
      throw <| IO.userError s!"parser did not advance while reading {file}"
    state := nextState
  let allMessages := messages.unreported.toArray
  let mut diagnostics : Array Json := #[]
  for msg in allMessages[:min 25 allMessages.size] do
    diagnostics := diagnostics.push <| Json.mkObj [
      ("line", toJson msg.pos.line),
      ("column", toJson msg.pos.column),
      ("message", toJson (← msg.toString))
    ]
  return Json.mkObj [
    ("file", toJson file),
    ("status", toJson (if allMessages.isEmpty then "parsed" else "parse-error")),
    ("candidates", toJson candidates),
    ("parseErrorCount", toJson allMessages.size),
    ("parseErrors", toJson diagnostics)
  ]

unsafe def main (files : List String) : IO Unit := do
  if files.isEmpty then
    throw <| IO.userError "usage: lean --run DeclarationAudit.lean <fixture.lean> ..."
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true)
  for file in files do
    try
      let row ← parseFile env file
      IO.println s!"DECL_AUDIT\t{row.compress}"
    catch e =>
      let row := Json.mkObj [
        ("file", toJson file),
        ("status", toJson "parse-error"),
        ("candidates", toJson (#[] : Array Json)),
        ("parseErrorCount", toJson 1),
        ("parseErrors", toJson #[e.toString])
      ]
      IO.println s!"DECL_AUDIT\t{row.compress}"
