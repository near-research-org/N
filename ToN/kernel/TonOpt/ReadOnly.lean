module

public import Lean
public import TonOpt.Syntax

public section

namespace TonOpt

open Lean Lean.Parser

private structure IndexEntry where
  name : Name
  start : String.Pos.Raw
  keyword : String.Pos.Raw
  stop : String.Pos.Raw

private def entryJson (original parsed : FileMap) (entry : IndexEntry) : Json :=
  let offset (p : String.Pos.Raw) := (originalPos original parsed p).byteIdx
  Json.mkObj [
    ("name", toJson entry.name.toString),
    ("start", toJson (offset entry.start)),
    ("keyword_start", toJson (offset entry.keyword)),
    ("end", toJson (offset entry.stop))]

private def diagnostics (messages : MessageLog) : IO String := do
  return String.intercalate "\n" (← messages.toList.mapM (·.toString))

/-- Only elaborate syntax and scope declarations needed to parse subsequent commands. -/
private def updatesGrammar (cmd : Syntax) : Bool :=
  [``Command.«syntax», ``Command.syntaxCat, ``Command.syntaxAbbrev, ``Command.«macro»,
   ``Command.«notation», ``Command.mixfix, ``Command.«namespace», ``Command.«section»,
   ``Command.«end», ``Command.«open»].contains cmd.getKind

private def parseCommands (ctx : InputContext) (initial : ModuleParserState)
    (env : Environment) (followScopes : Bool) : IO (Array IndexEntry) := do
  let mut state : Elab.Frontend.State := {
    commandState := Elab.Command.mkState env {} {}
    parserState := initial
    cmdPos := initial.pos }
  let mut entries := #[]
  repeat
    let scope := state.commandState.scopes.head!
    let pm : ParserModuleContext := {
      env := state.commandState.env
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls }
    let (cmd, next, messages) := parseCommand ctx pm state.parserState {}
    if messages.hasErrors then throw <| IO.userError (← diagnostics messages)
    if isTerminalCommand cmd then break
    for d in declSites cmd do
      entries := entries.push ⟨d.name, d.commandStart, d.keywordStart, d.commandStop⟩
    if followScopes && updatesGrammar cmd then
      let (_, advanced) ← ((Elab.Frontend.elabCommandAtFrontend cmd).run ⟨ctx⟩).run
        { state with cmdPos := state.parserState.pos }
      if advanced.commandState.messages.hasErrors then
        throw <| IO.userError (← diagnostics advanced.commandState.messages)
      state := advanced
    state := { state with parserState := next }
  return entries

-- Without the imported grammar we can parse the declaration envelope, preserving
-- foreign notation and tactics as tokens. These ranges are only for inspection.
private def envelope : Parser := node `TonOpt.envelope <|
  Command.declModifiers false >> (symbolNoAntiquot "theorem" <|> symbolNoAntiquot "lemma") >>
  Command.declId

private def nextToken (ctx : InputContext) (pm : ParserModuleContext)
    (tokens : TokenTable) (pos : String.Pos.Raw) : IO (Syntax × String.Pos.Raw) := do
  let run (f : ParserFn) := f.run ctx pm tokens { mkParserState ctx.inputString with pos }
  let projected := pos != 0 && (ctx.get (ctx.prev pos)) == '.' && (ctx.get pos).isDigit
  let tok := run (if projected then fieldIdxFn else tokenFn [])
  let mut s := tok
  if let some err := tok.errorMsg then
    -- A missing token at its start is a foreign notation symbol. Lean still owns
    -- strings, escaped identifiers, comments and other malformed-token errors.
    if tok.pos != pos || err.expected != ["token"] then
      throw <| IO.userError s!"{ctx.fileName} {ctx.fileMap.toPosition tok.pos}: {err}"
    s := run (chFn (ctx.get pos) (trailingWs := true))
  else
    match tok.stxStack.back.getAtomVal with
    | "/--" => s := run Command.plainDocComment.fn
    | "/-!" => s := run Command.moduleDoc.fn
    | _ => pure ()
  if let some err := s.errorMsg then
    throw <| IO.userError s!"{ctx.fileName} {ctx.fileMap.toPosition s.pos}: {err}"
  if s.pos ≤ pos then throw <| IO.userError "token parser made no progress"
  return (s.stxStack.back, s.pos)

private def balancedDepth (depth : Nat) (token : Syntax) : Nat :=
  -- Lean's lexer sometimes emits composite atoms such as `@[` and quotation
  -- openers. Identifiers, literals and docstrings are individual syntax nodes.
  if !token.isAtom then depth else
    token.getAtomVal.toList.foldl (fun d c =>
      if "([{⟨⦃".toList.contains c then d + 1
      else if ")]}⟩⦄".toList.contains c then d - 1 else d) depth

private def parseEnvelopes (ctx : InputContext) (initial : ModuleParserState) :
    IO (Array IndexEntry) := do
  let env ← mkEmptyEnvironment
  let pm := { env, options := {} : ParserModuleContext }
  let tokens := (getTokenTable env).insert "lemma" "lemma"
  let mut entries := #[]
  let mut active : Option IndexEntry := none
  let mut pos := initial.pos
  let mut depth := 0
  let mut previousLine := 0
  let mut declarationColumn := 0
  while !ctx.atEnd pos do
    let (token, next) ← nextToken ctx pm tokens pos
    let start := token.getPos?.getD pos
    let stop := token.getTailPos?.getD pos
    let place := ctx.fileMap.toPosition start
    let atLineStart := previousLine < place.line
    previousLine := (ctx.fileMap.toPosition stop).line
    if depth == 0 && atLineStart then
      let head := envelope.fn.run ctx pm tokens { mkParserState ctx.inputString with pos }
      if !head.hasError then
        if let some e := active then entries := entries.push e
        let stx := head.stxStack.back
        active := some ⟨stx[2][0].getId, start, stx[1].getPos?.getD start,
          stx.getTailPos?.getD stop⟩
        declarationColumn := place.column
        previousLine := (ctx.fileMap.toPosition (stx.getTailPos?.getD stop)).line
        pos := head.pos
        continue
      -- Equations, local definitions and termination clauses may all align with
      -- the declaration itself. Quoted commands are kept inside their delimiters.
      let suffixes := ["|", "where", "termination_by", "decreasing_by"]
      if place.column ≤ declarationColumn && !suffixes.contains token.getAtomVal then
        if let some e := active then entries := entries.push e
        active := none
    if let some e := active then active := some { e with stop }
    depth := balancedDepth depth token
    pos := next
  if depth != 0 then throw <| IO.userError "unclosed delimiter in source-only declaration index"
  return active.elim entries entries.push

private def reportIndex (source mode : String) (ctx : InputContext)
    (entries : Array IndexEntry) : Json :=
  let original := FileMap.ofString source
  Json.mkObj [("file", toJson ctx.fileName), ("parser", toJson mode),
    ("declarations", toJson (entries.map (entryJson original ctx.fileMap)))]

def indexInstalled (source fileName : String) (env : Environment) : IO Json := do
  let ctx := mkInputContext source fileName
  let (_, initial, messages) ← parseHeader ctx
  if messages.hasErrors then throw <| IO.userError (← diagnostics messages)
  return reportIndex source "imported-command-grammar" ctx
    (← parseCommands ctx initial (env.setMainModule `TonOptIndex) true)

/-- Read-only fallback for foreign source trees without compatible imports. First
try the full core command grammar, augmented with the ordinary lemma spelling.
When a foreign extension is required, a token envelope indexes line-leading
declarations. Their signatures and bodies are opaque and cannot authorize edits. -/
def indexSource (fileName source : String) (coreEnv? : Option Environment := none) : IO Json := do
  let ctx := mkInputContext source fileName
  let (_, initial, messages) ← parseHeader ctx
  if messages.hasErrors then throw <| IO.userError (← diagnostics messages)
  let env ← match coreEnv? with
    | some env => pure env
    | none => mkEmptyEnvironment
  let lemmaParser := node `TonOpt.sourceLemma (Command.declModifiers false >>
    symbolNoAntiquot "lemma" >> Command.declId >> Command.declSig >> Command.declVal)
  let env := parserExtension.addEntry env (.token "lemma")
  let env := parserExtension.addEntry env (.parser `command `TonOpt.sourceLemma true lemmaParser 1000)
  try
    return reportIndex source "core-command-grammar" ctx (← parseCommands ctx initial env false)
  catch e =>
    return (reportIndex source "source-envelopes" ctx (← parseEnvelopes ctx initial)).setObjVal!
      "core_parser_diagnostic" (toJson e.toString)

end TonOpt
