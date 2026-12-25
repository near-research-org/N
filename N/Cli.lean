import N

private def usage : IO UInt32 := do
  IO.eprintln "Usage: n <file.n|-> [--ticks count]\n       n fmt [--check|--write] <file.n|->"
  return 2

private def readSource (path : String) : IO String := do
  if path == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path

private def formatFile (path mode : String) : IO UInt32 := do
  if mode == "--write" && !path.endsWith ".n" then return ← usage
  let source ← readSource path
  let result ← IO.ofExcept (N.format source)
  if mode == "--check" then
    if source != result then IO.eprintln s!"{path} needs formatting"; return 1
  else if mode == "--write" then
    if source != result then IO.FS.writeFile path result
  else IO.print result
  return 0

private def run (args : List String) : IO UInt32 := do
  match args with
  | ["fmt", path] => return ← formatFile path ""
  | ["fmt", "--check", path] => return ← formatFile path "--check"
  | ["fmt", "--write", path] => return ← formatFile path "--write"
  | "fmt" :: _ | [] => return ← usage
  | path :: options =>
    let some ticks := (match options with
      | [] => some 0
      | ["--ticks", count] => count.toNat?
      | _ => none) | return ← usage
    let program ← IO.ofExcept (N.parse (← readSource path))
    let d := program.definition
    if options.isEmpty then
      IO.println s!"{d.name} ({d.symbol}) — {d.fields.length} fields, period {program.dynamics.period}"
    for i in [:ticks] do IO.println (program.dynamics.atTick i).2
    return 0

/-- Read a standalone N program, format it or print its phase sequence. -/
def main (args : List String) : IO UInt32 := do
  try run args catch e =>
    IO.eprintln e
    return 1
