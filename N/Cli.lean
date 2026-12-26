import Formatter
import Linter
import Lsp
import Runtime
import Lean.Data.Json

private def help := "Usage: n <command> [options] <file|->\n\
  n lsp                              Serve editor highlighting over stdin/stdout\n\
  --parse   <file>                   Print the syntax tree as JSON\n\
  --format  [--check|--write] <file> Format, check layout or update a .n or .in file\n\
  --lint    <file>                   Check names and report unknown symbols\n\
  --verify  <file>                   Check declarations, encounters and recurrence\n\
  --compile <file>                   Write a compiled scene or cycle to stdout\n\
  --run     <file> [--ticks count]   Play source or compiled code\n\
  --run     --json <file>            Emit a scene or cycle with source rows\n\
Use - to read stdin. Supply dependencies before the command in this order:\n\
  [--base <masked file>] [--import <primitives>] [--labels <primitive mask>]"

private def usage : IO UInt32 := do
  IO.eprintln help
  return 2

private def readSource (path : String) : IO String := do
  if path == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path

private def row (r : N.Row) : Lean.Json :=
  Lean.Json.mkObj [("line", Lean.toJson r.line), ("name", .str r.name), ("symbol", .str r.symbol)]

private def pointJson (p : N.Point) := Lean.toJson [p.1, p.2.1, p.2.2]

private def interactionJson (claim : Option N.Interaction) : Lean.Json :=
  Lean.toJson (claim.map fun c =>
    let result := Lean.Json.mkObj [
      ("line", Lean.toJson c.line), ("name", .str c.name), ("symbol", .str c.symbol),
      ("meetingLine", Lean.toJson c.meetingLine), ("members", Lean.toJson c.members),
      ("position", pointJson c.position)]
    match c.cycle with
    | some assertion => result.setObjVal! "cycle" (Lean.toJson assertion.period)
    | none => result)

private def block (b : N.Block) := Lean.Json.mkObj [
    ("header", row b.header), ("rows", .arr (b.rows.toArray.map row))]

private def syntaxTree (doc : N.Document) : Lean.Json :=
  match doc with
  | .interactions src claims _ => Lean.Json.mkObj [
      ("import", row src), ("interactions", Lean.toJson (claims.map (interactionJson ∘ some)))]
  | .cycle p => Lean.Json.mkObj [("define", block p.definition), ("dynamize", block p.dynamics)]
  | .scene ds claim _ =>
    Lean.Json.mkObj [("definitions", .arr (ds.toArray.map block)), ("interaction", interactionJson claim)]

private def formatFile (path mode : String) : IO UInt32 := do
  if mode == "--write" && !(path.endsWith ".n" || path.endsWith ".in") then return ← usage
  let source ← readSource path
  let result ← IO.ofExcept (N.format source)
  if mode == "--check" then
    if source != result then IO.eprintln s!"{path} needs formatting"; return 1
  else if mode == "--write" then
    if source != result then IO.FS.writeFile path result
  else IO.print result
  return 0

private def diagnostic (p : N.Program) : N.Issue → String
  | .alias => "Choose a distinct alias for the definition"
  | .fields => "Expected one or more fields with distinct names"
  | .subject => s!"Expected dynamize {p.definition.header.name} as {p.definition.header.symbol}"
  | .empty => "Expected at least one phase"
  | .phases => "Each phase name and symbol must always occur together"

private def checked (p : N.Program) : IO N.Verified := do
  match N.verify p with
  | .ok v => return v
  | .error issue => throw (IO.userError (diagnostic p issue))

private structure Inputs where
  base : Option String
  primitives : Option String
  labels : Option String

-- File arguments resolve siblings. Stdin has no implicit search path.
private def dependency (path file flag : String) (given : Option String) : IO N.Document := do
  let target ← match given with
    | some name => pure (System.FilePath.mk name)
    | none => do
      if path == "-" then throw (IO.userError s!"Reading stdin requires {flag} {file}")
      pure (((System.FilePath.mk path).parent.getD ".") / file)
  unless target.fileName == some file do throw (IO.userError s!"Expected {flag} {file}")
  IO.ofExcept (N.parseDocument (← IO.FS.readFile target))

-- Base.Notation.n and Base.Notation.in share a declaration grammar with Base.
private def notation? (path : String) : Option (String × String) := do
  let file ← (System.FilePath.mk path).fileName
  let [name, label, ext] := file.splitOn "." | none
  guard (N.identifier name && N.identifier label && (ext == "n" || ext == "in"))
  return (name ++ "." ++ ext, label)

private structure Scene where
  particles : List N.Particle
  trace : N.Trace
  labels : N.Labels

private inductive Checked
  | cycle (source : N.Program) (code : N.Code)
  | scene (scene : Scene) (mask : Option (List N.Row))
  | examples (scenes : List Scene) (axes : List N.Particle) (labels : N.Labels)
      (mask : Option (List N.Row)) (warnings : List String)

-- Each dynamize block borrows its own incoming particles. No example can
-- influence another, even when they use the same point and aliases.
private def examples (path : String) (inputs : Inputs) (src : N.Row) (claims : List N.Interaction)
    (notationClaims : Option (List N.Interaction)) : IO Checked := do
  let .scene ds none _ ← dependency path (src.name ++ ".n") "--import" inputs.primitives
    | throw (IO.userError "Expected an import of particle definitions")
  let axes ← IO.ofExcept (N.compileScene ds)
  -- A shared Zero result still needs a distinct unordered pair per example.
  let (zeros, others) := claims.partition (·.name == "Zero")
  let pairs := zeros.map (·.members.mergeSort)
  unless zeros.all (fun c => c.symbol == "0" || c.symbol == "?") &&
      pairs.eraseDups == pairs && others.all (·.symbol != "0") do
    throw (IO.userError "Expected Zero as 0 once per opposite pair")
  let names := others.map (·.name)
  let symbols := (others.map (·.symbol)).filter (· != "?")
  unless names.eraseDups == names && symbols.eraseDups == symbols do
    throw (IO.userError "Expected distinct interaction names and symbols")
  let labels ← match notationClaims with
    | none => pure (axes.map fun p => (p.header.symbol, p.header.symbol))
    | some _ => do
      let some (_, label) := notation? path <|> inputs.labels.bind notation?
        | throw (IO.userError "Reading notation from stdin requires --labels")
      let file := src.name ++ "." ++ label ++ ".n"
      let .scene pm none _ ← dependency path file "--labels" inputs.labels
        | throw (IO.userError s!"Expected particle definitions in {file}")
      pure (← IO.ofExcept (N.applyMask axes pm)).2
  let checkedClaims ← claims.mapM fun claim => do
    let ps ← IO.ofExcept (N.instantiate axes claim)
    return (ps, ← IO.ofExcept (N.traceScene ps claim))
  let displayed ← match notationClaims with
    | none => pure claims
    | some ds => IO.ofExcept (N.maskInteractions claims ds labels)
  let scenes := checkedClaims.zipWith (fun (ps, trace) display =>
    let particles := ps.map fun p => { p with header := { p.header with line := display.meetingLine } }
    let members := labels.filter fun entry => display.members.contains entry.1
    Scene.mk particles { trace with claim := some display } members) displayed
  let mask := notationClaims.map (·.map N.Interaction.toRow)
  let warnings := N.unknownAliases (mask.getD (claims.map N.Interaction.toRow))
  return .examples scenes axes labels mask warnings

-- Both the CLI and n lsp run exactly the same checked primitive declarations.
private def checkedScene (ds : List N.Block) (claim : Option N.Interaction)
    (entries : Option (List N.Block) := none) : IO Checked := do
  let ps ← IO.ofExcept (N.compileScene ds)
  let trace ← IO.ofExcept (N.traceScene ps claim)
  if let some blocks := entries then
    let (view, labels) ← IO.ofExcept (N.applyMask ps blocks)
    return .scene ⟨view, trace, labels⟩ (some (blocks.map N.Block.header))
  let labels := if ds.any (·.header.symbol == "?") then
    ps.zipWith (fun p d => (p.header.symbol, d.header.symbol)) ds else []
  return .scene ⟨ps, trace, labels⟩ none

private def checkedSource (source path : String) (inputs : Inputs) : IO Checked := do
  let doc ← IO.ofExcept (N.parseDocument source)
  let base := (notation? path).map Prod.fst <|> inputs.base.bind (fun file => (System.FilePath.mk file).fileName)
  if let some file := base then
    match ← dependency path file "--base" inputs.base, doc with
    | .interactions src claims _, .interactions target entries _ =>
      unless target.name == src.name do throw (IO.userError s!"Expected import {src.name}")
      return ← examples path inputs src claims (some entries)
    | .scene ds none _, .scene entries none _ => return ← checkedScene ds none (some entries)
    | _, _ => throw (IO.userError s!"Expected the same kind of declarations as in {file}")
  if inputs.primitives.isSome && !(doc matches .interactions ..) then
    throw (IO.userError "Expected an import")
  match doc with
  | .cycle p => return .cycle p (N.compile (← checked p))
  | .scene ds claim _ => checkedScene ds claim
  | .interactions src claims _ => examples path inputs src claims none

private def sceneJson (scene : Scene) (isExample := false) : Lean.Json :=
  let trace := scene.trace
  let particles := scene.particles.toArray.map fun p =>
    let item := ((row p.header).setObjVal! "position" (pointJson p.position)).setObjVal! "direction" (pointJson p.direction)
    let label := scene.labels.lookup p.header.symbol
    let item := if let some word := p.axisSymbol then item.setObjVal! "axisSymbol" (.str word) else item
    if isExample || label == some "?" then item.setObjVal! "display" (.str (label.getD p.header.symbol)) else item
  let site := fun (hit : N.Encounter) => [("tick", Lean.toJson hit.tick), ("position", pointJson hit.position)]
  let siteJson := fun (s : N.Site) => Lean.Json.mkObj [
    ("offset", pointJson s.offset), ("members", Lean.toJson s.members),
    ("directions", Lean.toJson (s.directions.map pointJson))]
  let events := trace.events.map fun hit => Lean.Json.mkObj (site hit ++ [
    ("members", Lean.toJson hit.members), ("mix", pointJson hit.total),
    ("phases", Lean.toJson (hit.phases.map (·.map siteJson)))])
  let closure := trace.closure.map fun c => Lean.Json.mkObj [
    ("start", Lean.toJson c.start), ("period", Lean.toJson c.period), ("translation", pointJson c.translation)]
  Lean.Json.mkObj [("particles", .arr particles), ("events", Lean.toJson events),
    ("collision", Lean.toJson (trace.events.head?.map (Lean.Json.mkObj ∘ site))),
    ("closure", Lean.toJson closure), ("interaction", interactionJson trace.claim)]

private def withMask (result : Lean.Json) (mask : Option (List N.Row)) : Lean.Json :=
  match mask with
  | none => result
  | some rows =>
    result.setObjVal! "mask" (Lean.Json.mkObj [
      ("rows", Lean.toJson (rows.map row)), ("warnings", Lean.toJson (N.unknownAliases rows))])

private def playbackJson (checkedProgram : Checked) : IO Lean.Json := do
  match checkedProgram with
  | .scene scene mask => return withMask (sceneJson scene) mask
  | .examples scenes axes labels mask warnings =>
    let axes := axes.map fun p => Lean.Json.mkObj [
      ("name", .str p.header.name), ("symbol", .str p.header.symbol), ("direction", pointJson p.direction),
      ("display", .str ((labels.lookup p.header.symbol).getD p.header.symbol))]
    let result := Lean.Json.mkObj [("axes", Lean.toJson axes),
      ("examples", Lean.toJson (scenes.map (sceneJson · true))), ("warnings", Lean.toJson warnings)]
    return withMask result mask
  | .cycle p code =>
    -- Each instruction has its own source row, even when two ticks emit the same symbol.
    let cycle := p.dynamics.rows.zipIdx.map fun (r, tick) => row { r with symbol := code.atTick tick }
    return Lean.Json.mkObj [
      ("definition", row p.definition.header), ("fields", .arr (p.definition.rows.toArray.map row)),
      ("dynamics", row p.dynamics.header), ("cycle", .arr cycle.toArray)]

-- LSP documents are supplied in memory. A URI is never a file path.
private def openPlayback (text : String) (base : Option String) : IO Lean.Json := do
  let doc ← IO.ofExcept (N.parseDocument text)
  if let some source := base then
    let .scene ds none _ ← IO.ofExcept (N.parseDocument source)
      | throw (IO.userError "Expected primitive definitions in the base document")
    let .scene entries none _ := doc | throw (IO.userError "Expected primitive declarations")
    return ← playbackJson (← checkedScene ds none (some entries))
  match doc with
  | .scene ds claim _ => playbackJson (← checkedScene ds claim)
  | .cycle p => playbackJson (.cycle p (N.compile (← checked p)))
  | .interactions .. => throw (IO.userError "Use the CLI to resolve imports")

private def Scene.encode (scene : Scene) := N.encodeScene scene.particles scene.trace.claim scene.labels

private def decodeScene (source : String) (isExample := false) : IO Scene := do
  let (ps, claim, labels) ← IO.ofExcept (N.decodeScene source)
  if isExample then
    let some c := claim | throw (IO.userError "Expected a named meeting")
    -- The encoded result symbol is a display label. Check the meeting by
    -- name and canonical members before applying the label, just as in source.
    let trace ← IO.ofExcept (N.traceScene ps (some { c with symbol := "?" }))
    return ⟨ps, { trace with claim }, labels⟩
  return ⟨ps, ← IO.ofExcept (N.traceScene ps claim), labels⟩

private def Scene.play (scene : Scene) (ticks : Option Nat) : IO Unit :=
  N.runScene scene.particles scene.trace ticks IO.println scene.labels

private def playExamples (scenes : List Scene) (ticks : Option Nat) : IO Unit := do
  for scene in scenes do
    let some c := scene.trace.claim | throw (IO.userError "Expected a named meeting")
    IO.println c.name
    scene.play ticks

private def examplesHeader := "NVM interactions 1\n"

private def play (path : String) (ticks : Option Nat) (inputs : Inputs) : IO UInt32 := do
  let source ← readSource path
  let runCycle := fun (code : N.Code) => code.run (ticks.getD code.period) IO.println
  if inputs.base.isNone && inputs.primitives.isNone && source.trimAsciiStart.startsWith "NVM " then
    let text := source.trimAscii.toString.replace "\r\n" "\n"
    if text.startsWith examplesHeader then
      let streams := (text.dropPrefix examplesHeader).toString.splitOn "\n\n"
      playExamples (← streams.mapM (decodeScene · true)) ticks
    else if text.startsWith "NVM scene " then
      (← decodeScene text).play ticks
    else
      runCycle (← IO.ofExcept (N.Code.decode source))
  else
    match ← checkedSource source path inputs with
    | .cycle _ code => runCycle code
    | .scene scene _ => scene.play ticks
    | .examples scenes .. => playExamples scenes ticks
  return 0

private def report (scene : Scene) : IO Unit := do
  IO.println s!"Scene — {scene.particles.length} particles"
  if let some c := scene.trace.closure then
    let (x, y, z) := c.translation
    IO.println s!"Closed from tick {c.start} with period {c.period} and translation ({x}, {y}, {z})"
  if let some e := scene.trace.events.find? (·.phases.isEmpty) then
    IO.println s!"Unresolved interaction at tick {e.tick}"

private def optionPath (flag : String) : List String → Option String × List String
  | head :: path :: rest => if head == flag then (some path, rest) else (none, head :: path :: rest)
  | args => (none, args)

private def dispatch (args : List String) : IO UInt32 := do
  if args == ["lsp"] then return ← N.Lsp.serve openPlayback
  let (base, args) := optionPath "--base" args
  let (primitives, args) := optionPath "--import" args
  let (labels, args) := optionPath "--labels" args
  let inputs : Inputs := ⟨base, primitives, labels⟩
  -- Normalize the original commands before dispatching the six public flags.
  let args := match args with
    | "fmt" :: rest => "--format" :: rest
    | [path] => if path.startsWith "-" && path != "-" then args else ["--verify", path]
    | [path, "--ticks", count] => if path.startsWith "--" then args else ["--run", path, "--ticks", count]
    | _ => args
  if args.length > 1 && args.getLast?.any (·.startsWith "--") then return ← usage
  match args with
  | ["--help"] | ["-h"] => IO.println help
  | ["--parse", path] =>
    let p ← IO.ofExcept (N.parseDocument (← readSource path))
    IO.println (syntaxTree p).pretty
  | ["--format", path] => return ← formatFile path ""
  | ["--format", mode, path] =>
    unless mode == "--check" || mode == "--write" do return ← usage
    return ← formatFile path mode
  | ["--lint", path] =>
    let p ← IO.ofExcept (N.parseDocument (← readSource path))
    let warnings := N.lintDocument p
    for message in warnings do IO.eprintln message
    unless warnings == N.unknownWarnings p do return 1
  | ["--compile", path] =>
    match ← checkedSource (← readSource path) path inputs with
    | .cycle _ code => IO.print code.encode
    | .scene scene _ => IO.print scene.encode
    | .examples scenes .. => IO.print (examplesHeader ++ String.intercalate "\n" (scenes.map Scene.encode))
  | ["--run", "--json", path] =>
    IO.println (← playbackJson (← checkedSource (← readSource path) path inputs)).compress
  | ["--run", path] => return ← play path none inputs
  | ["--run", path, "--ticks", count] =>
    let some n := count.toNat? | return ← usage
    return ← play path (some n) inputs
  | ["--verify", path] =>
    match ← checkedSource (← readSource path) path inputs with
    | .cycle p code =>
      let d := p.definition
      IO.println s!"{d.header.name} ({d.header.symbol}) — {d.rows.length} fields, period {code.period}"
    | .scene scene _ => report scene
    | .examples scenes .. =>
      for scene in scenes do
        if let some c := scene.trace.claim then IO.println c.name
        report scene
  | _ => return ← usage
  return 0

/-- Route one command. Only the CLI reads files and writes diagnostics. -/
def main (args : List String) : IO UInt32 := do
  try dispatch args catch e =>
    IO.eprintln e
    return 1
