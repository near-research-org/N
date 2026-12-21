import Lean.Replay
import Lean
import Sugar

/-! Compile N river modules from their persistent declarations and kernel witnesses.
Importing does not run module initializers. Replay into an empty kernel rules out
dependencies on axioms (including sorryAx) or the Lean runtime. -/

open Lean

namespace Native

private structure Program where
  env : Environment
  axes : Array (Name × Array (Name × String)) := #[]
  products : Array (Name × Array Sugar.FieldInfo) := #[]
  names : Array (Name × Sugar.NamedState) := #[]
  orbits : Array Sugar.Orbit := #[]
  reversibles : Array Sugar.Reversible := #[]

private def load (root : Name) : IO Program := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {} (trustLevel := 0) (loadExts := false)
  let mut program : Program := { env }
  let mut defs : Std.HashMap Name ConstantInfo := {}
  for m in env.header.modules, data in env.header.moduleData, i in [:env.header.modules.size] do
    let axes := Sugar.axes.getModuleEntries env i
    let products := Sugar.products.getModuleEntries env i
    let orbits := Sugar.orbits.getModuleEntries env i
    let reversibles := Sugar.reversibles.getModuleEntries env i
    if axes.isEmpty && products.isEmpty && orbits.isEmpty && reversibles.isEmpty &&
        (Sugar.encodedTables.getModuleEntries env i).isEmpty then
      if m.module == root then throw <| IO.userError s!"{root} contains no verified rivers"
      if m.module != `Verifier then continue
    for c in data.constants do
      unless (c.isDefinition || c.isTheorem) && !c.isUnsafe && !c.isPartial do
        throw <| IO.userError s!"unsupported declaration {c.name} in {m.module}"
      defs := defs.insert c.name c
    program := { program with
      axes := program.axes ++ axes
      products := program.products ++ products
      names := program.names ++ Sugar.stateAliases.getModuleEntries env i
      orbits := if m.module == root then orbits else program.orbits
      reversibles := if m.module == root then reversibles else program.reversibles }
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay defs
  return { program with env := .ofKernelEnv checked }

private def display (n : Name) := n.toString (escape := false)

-- Escape even underscores so a literal suffix cannot collide with an encoded glyph.
private def ident (n : Name) : String :=
  (display n).foldl (fun s c =>
    if c.isAlphanum then s.push c
    else if c == '̄' then s ++ "_bar_"
    else s ++ s!"_u{c.toNat}_") ""

private def literal (s : String) : String :=
  let body := s.foldl (fun acc c =>
    if c == '"' || c == '\\' || c == '?' then (acc.push '\\').push c
    else if c.toNat < 32 then
      acc ++ s!"\\0{c.toNat / 8}{c.toNat % 8}"
    else acc.push c) ""
  "\"" ++ body ++ "\""

private def ctype (n : Name) := "N_" ++ ident n
private def variant (owner key : Name) := ctype owner ++ "_" ++ ident (.mkSimple key.getString!)
private def member (f : Sugar.FieldInfo) := "f_" ++ ident (.mkSimple f.label)
private def lines (ss : List String) := String.intercalate "\n" ss ++ "\n"
private def conjunction (ss : Array String) := String.intercalate " &&\n           " ss.toList

private def lookup {α β : Type} [BEq α] (entries : Array (α × β)) (key : α) : Option β :=
  (entries.find? (·.1 == key)).map Prod.snd

private def Program.layout (p : Program) (n : Name) : IO (Array Sugar.FieldInfo) := do
  let some fields := lookup p.products n | throw <| IO.userError s!"unknown product {n}"
  return fields

private def Program.index (p : Program) (owner : Name) (v : Expr) : IO Nat := do
  let some vs := lookup p.axes owner | throw <| IO.userError s!"unknown axis {owner}"
  let some i := vs.findIdx? (fun (n, _) => Kernel.isDefEqGuarded p.env {} v (mkConst n))
    | throw <| IO.userError s!"unknown {owner} selector {v}"
  return i

private def Program.selector (p : Program) (owner : Name) (v : Expr) : IO String := do
  let i ← p.index owner v
  let some vs := lookup p.axes owner | throw <| IO.userError s!"unknown axis {owner}"
  return variant owner vs[i]!.1

private def emitAxis (owner : Name) (vs : Array (Name × String)) : String := Id.run do
  let t := ctype owner
  let mut code := "typedef enum {\n"
  for (key, _) in vs, i in [:vs.size] do
    let value := if vs.size == 3 then #["+1", "0", "-1"][i]! else toString i
    code := code ++ s!"    {variant owner key} = {value},\n"
  code := code ++ "} " ++ t ++ ";\n\n"
  for part in ["name", "glyph"] do
    code := code ++ s!"const char *{t}_{part}({t} value) " ++ "{\n    switch (value) {\n"
    for (key, glyph) in vs do
      let label := if part == "name" then key.getString! else glyph
      code := code ++ s!"    case {variant owner key}: return {literal label};\n"
    code := code ++ "    }\n    return NULL;\n}\n\n"
  return code

private def oscillator (p : Program) (fs : Array Sugar.FieldInfo) :=
  fs.size == 2 && fs.all fun f => (lookup p.axes f.owner).any (·.size >= 3)

private def movingIndex (fs : Array Sugar.FieldInfo) : Nat :=
  if fs[0]!.pin.isSome && fs[1]!.pin.isNone then 1 else 0

private def emitProduct (p : Program) (owner : Name) (fs : Array Sugar.FieldInfo) : IO String := do
  let t := ctype owner
  let mut code := "typedef struct {\n"
  let mut tests := #[]
  let mut equal := #[]
  for f in fs do
    let x := member f
    let ft := ctype f.owner
    code := code ++ s!"    {ft} {x};\n"
    if (lookup p.products f.owner).isSome then
      tests := tests.push s!"{ft}_valid(s.{x}, counter)"
      equal := equal.push s!"{ft}_equal(a.{x}, b.{x})"
    else
      unless (lookup p.axes f.owner).isSome do
        throw <| IO.userError s!"unknown field type {f.owner} in {owner}"
      if let some pin := f.pin then
        let fixed ← p.selector f.owner (mkConst pin)
        if (lookup p.axes f.owner).any (·.size == 3) then
          let opposite ← p.selector f.owner (mkApp (mkConst ``N.Counter) (mkConst pin))
          tests := tests.push s!"s.{x} == (counter ? {opposite} : {fixed})"
        else
          tests := tests.push s!"s.{x} == {fixed}"
      else
        tests := tests.push s!"{ft}_glyph(s.{x}) != NULL"
      equal := equal.push s!"a.{x} == b.{x}"
  if oscillator p fs then
    code := code ++ "    uint8_t phase;  /* the two neutral crossings have distinct successors */\n"
    tests := tests.push "s.phase < 4"
    equal := equal.push "a.phase == b.phase"
  code := code ++ "} " ++ t ++ ";\n\n"
  code := code ++ lines [
    s!"bool {t}_valid({t} s, bool counter) " ++ "{", "    (void)counter;", s!"    return {conjunction tests};", "}", "",
    s!"bool {t}_equal({t} a, {t} b) " ++ "{", s!"    return {conjunction equal};", "}", ""]
  return code

-- Compile the phase permutation independently of the witness row table.
private def emitStep (p : Program) (owner : Name) (fs : Array Sugar.FieldInfo) : IO String := do
  let t := ctype owner
  let mut code := s!"{t} {t}_step({t} s) " ++ "{\n"
  if oscillator p fs then
    let i := movingIndex fs
    let f := fs[i]!
    let some vs := lookup p.axes f.owner | throw <| IO.userError "missing phase axis"
    let project := if vs.size == 4 then #[0, 1, 2, 3] else #[0, 1, 2, 1]
    let values := String.intercalate ", " (project.toList.map fun j => variant f.owner vs[j]!.1)
    let direction := if i == 1 then "1" else "s." ++ member fs[1]!
    code := code ++ lines [
      s!"    static const {ctype f.owner} visible[4] = " ++ "{ " ++ values ++ " };",
      s!"    s.phase = (uint8_t)((s.phase + 4 + {direction}) % 4);",
      s!"    s.{member f} = visible[s.phase];"]
  else
    for f in fs do
      code := code ++ s!"    s.{member f} = {ctype f.owner}_step(s.{member f});\n"
  return code ++ "    return s;\n}\n\n"

private structure Part where
  path : String
  fields : Array Sugar.FieldInfo
  deriving Inhabited

private def components (p : Program) (o : Sugar.Orbit) : IO (Array Part) := do
  let fs ← p.layout o.owner
  if !o.coupled then return #[⟨"s", fs⟩]
  fs.mapM fun f => return ⟨"s." ++ member f, ← p.layout f.owner⟩

private def phaseIndex (env : Environment) (e : Expr) : IO Nat := do
  let mut phase := mkConst ``N.origin
  for i in [:4] do
    if Kernel.isDefEqGuarded env {} e phase then return i
    phase := mkApp (mkConst ``N.quarterTurn) phase
  throw <| IO.userError s!"invalid phase {e}"

private def initializer (p : Program) (fs : Array Sugar.FieldInfo) (xs : Array Expr)
    (phase : Expr) : IO String := do
  let mut values := #[]
  for f in fs, x in xs do
    values := values.push (← p.selector f.owner x)
  values := values.push (toString (← phaseIndex p.env phase))
  return "{ " ++ String.intercalate ", " values.toList ++ " }"

-- Each expected phase is reduced by Lean, including named neutral starts.
-- The C runner receives only the resulting constants and the independent tick.
private def emitRows (p : Program) (o : Sugar.Orbit) (parts : Array Part) : IO String := do
  let mut expected := ""
  let mut labels := ""
  let mut phases := #[]
  -- Replay the proved return tick in C, including the initial label and phase.
  let rows := if o.halts.isEmpty then o.rows.push o.rows[0]! else o.rows
  for row in rows, i in [:rows.size] do
    let args := if o.coupled then row.consumeMData.getAppArgs else #[row]
    let mut values := #[]
    let mut names := #[]
    let mut next := #[]
    for part in parts, arg in args, j in [:parts.size] do
      let fs := part.fields
      let key := if o.coupled then arg.consumeMData.constName?
        else lookup o.labels (if i == o.rows.size then 0 else i)
      let entry := key.bind (lookup p.names)
      let fields := (entry.map (·.fields)).getD arg.consumeMData.getAppArgs
      unless fields.size == 2 && oscillator p fs do throw <| IO.userError "invalid oscillator"
      let axis := movingIndex fs
      let direction := if axis == 1 then mkConst ``N.positive else fields[1]!
      let mut phase := fields[axis]!
      if i != 0 then phase := phases[j]!
      else if let some e := entry then phase := e.phase
      else if o.counter && axis == 1 then phase := Sugar.counterTurnaroundPhase phase
      else if (lookup p.axes fs[axis]!.owner).any (·.size == 3) then
        phase := mkApp (mkConst ``N.initialPhase) phase
      next := next.push (mkApp2 (mkConst ``N.tick) direction phase)
      if let some name := key then
        let some e := entry | throw <| IO.userError s!"unknown state {name}"
        unless Kernel.isDefEqGuarded p.env {} phase e.phase do
          throw <| IO.userError s!"phase mismatch for {name}"
        unless Kernel.isDefEqGuarded p.env {} (mkConst name) arg do
          throw <| IO.userError s!"state {name} does not match its trace"
      -- Inline named fields so imported aliases need no imported runner.
      values := values.push (← initializer p fs fields phase)
      names := names.push (literal ((key.map display).getD ""))
    phases := next
    let value := String.intercalate ", " values.toList
    let init := if o.coupled then "{ " ++ value ++ " }" else value
    expected := expected ++ "        " ++ init ++ ",\n"
    labels := labels ++ "        { " ++ String.intercalate ", " names.toList ++ " },\n"
  return s!"    const {ctype o.owner} expected[] = " ++ "{\n" ++ expected ++ "    };\n" ++
    s!"    const char *labels[][{parts.size}] = " ++ "{\n" ++ labels ++ "    };\n"

private def access (part : Part) (i : Nat) := part.path ++ "." ++ member part.fields[i]!

private def printRow (parts : Array Part) : String := Id.run do
  let mut code := ""
  for part in parts, j in [:parts.size] do
    let glyph := fun i => s!"{ctype part.fields[i]!.owner}_glyph({access part i})"
    if j != 0 then code := code ++ "        fputs(\" + \", stdout);\n"
    code := code ++ s!"        printf(\"%s(%s %s)\", labels[i][{j}], {glyph 0}, {glyph 1});\n"
  return code

private def terminal (p : Program) (o : Sugar.Orbit) (parts : Array Part) : IO String := do
  let t := ctype o.owner
  if o.halts.isEmpty then
    return lines [s!"    if (!{t}_equal(s, expected[0])) return false;",
      "    puts(\" → closed\");"]
  let mut code := ""
  if o.halts.any (·.isAppOf ``N.combine) then
    let #[a, b] := parts | throw <| IO.userError "invalid combined halt"
    let result := fun i => s!"combine({access a i}, {access b i})"
    if let some obs := o.observation then
      let axis := a.fields[0]!.owner
      if (lookup p.axes axis).any (·.size == 3) then
        let value ← p.selector axis obs.consumeMData.getAppArgs[0]!
        code := code ++ s!"    if ({result 0} != {value}) return false;\n"
        code := code ++ s!"    printf(\" → (%s ∅)\\n\", {ctype axis}_glyph({result 0}));\n"
    let direction := fun part => if movingIndex part.fields == 1 then "1" else access part 1
    let test := s!"    if (combine({direction a}, {direction b}) != 0) return false;\n"
    return test ++ (if code.isEmpty then "    puts(\" → ∅\");\n" else code)
  for part in parts do
    code := code ++ s!"    if ({access part 1} != 0) return false;\n"
  return code ++ lines [s!"    if (!{t}_equal({t}_step(s), s)) return false;", "    puts(\" → ∅\");"]

private def runner (o : Sugar.Orbit) (i : Nat) := s!"run_{ident o.owner}_{i}"

private def emitRunner (p : Program) (o : Sugar.Orbit) (i : Nat) : IO String := do
  let some (.defnInfo info) := p.env.find? o.witness | throw <| IO.userError "missing witness"
  unless Sugar.traceBody info.value == some (o.rows, o.halts) && !o.rows.isEmpty do
    throw <| IO.userError s!"invalid trace metadata for {o.witness}"
  let parts ← components p o
  let t := ctype o.owner
  let label := literal (display o.owner ++ ": ")
  return s!"static bool {runner o i}(void) " ++ "{\n" ++ (← emitRows p o parts) ++ lines [
    "    /* Keep the actual ticks and checks observable under optimization. */",
    s!"    volatile {t} s = expected[0];",
    s!"    fputs({label}, stdout);",
    "    for (size_t i = 0; i < sizeof expected / sizeof expected[0]; ++i) {",
    "        if (i != 0) {",
    s!"            s = {t}_step(s);",
    "            fputs(\" → \", stdout);",
    "        }",
    s!"        if (!{t}_valid(s, {o.counter}) || !{t}_equal(s, expected[i])) return false;"] ++
    printRow parts ++ "    }\n" ++ (← terminal p o parts) ++ "    return true;\n}\n\n"

-- Rebuild a canonical ternary octet for comparison with the replayed term.
private def octet (bits : Array Int) : Expr := Id.run do
  let mut layer := bits.map fun q =>
    if q == 0 then mkConst ``N.neutral else if q == 1 then mkConst ``N.positive
    else mkApp (mkConst ``N.Counter) (mkConst ``N.positive)
  for ctor in [`QPair.mk, `QNibble.mk, `QByte.mk] do
    layer := (Array.range (layer.size / 2)).map fun i => mkApp2 (mkConst ctor) layer[2*i]! layer[2*i+1]!
  return layer[0]!

private def collapsed (i : Nat) : Array Int :=
  (Array.range 8).map fun j => if i.testBit (7-j) then 1 else -1

-- Decode the replayed constructors, high half first at each level. Never
-- substitute a character's source spelling or its row number for its bits.
private def asciiTable (p : Program) : IO String := do
  let mut code := "const uint8_t N_ASCII[128] = {"
  for i in [:128] do
    let key := Name.str `ASCII (Sugar.asciiKey i)
    let some (.defnInfo info) := p.env.find? key | throw <| IO.userError s!"missing {key}"
    let mut layer := #[info.value]
    for ctor in [`QByte.mk, `QNibble.mk, `QPair.mk] do
      let mut next := #[]
      for e in layer do
        let e := e.consumeMData
        unless e.isAppOfArity ctor 2 do throw <| IO.userError s!"expected {ctor} in {key}"
        next := next ++ e.getAppArgs
      layer := next
    let mut value := 0
    for bit in layer do
      value := 2 * value
      if Kernel.isDefEqGuarded p.env {} bit (mkConst ``N.positive) then value := value + 1
      else unless Kernel.isDefEqGuarded p.env {} bit (mkApp (mkConst ``N.Counter) (mkConst ``N.positive)) do
        throw <| IO.userError s!"uncollapsed qubit in {key}"
    unless value == i do throw <| IO.userError s!"incorrect encoding for {key}"
    if i % 16 == 0 then code := code ++ "\n   "
    code := code ++ s!" {value},"
  return code ++ "\n};\n\n"

private def sequenceBytes (seq : Expr) : IO (Array Expr) := do
  let .lam _ _ sink _ := seq.consumeMData | throw <| IO.userError "missing transaction sink"
  let .lam _ _ body _ := sink.consumeMData | throw <| IO.userError "missing transaction stop"
  let mut next := body.consumeMData
  let mut bytes := #[]
  while next != mkBVar 0 do
    let .app call tail := next | throw <| IO.userError "invalid transaction tail"
    let .app f byte := call.consumeMData | throw <| IO.userError "invalid transaction call"
    unless f.consumeMData == mkBVar 1 do throw <| IO.userError "invalid transaction sink"
    bytes := bytes.push byte.consumeMData
    next := tail.consumeMData
  return bytes

-- The volatile selector passes through the neutral crossing before reversal.
-- Recover the output from the dual, checking all three rows before writing.
private def emitReversible (p : Program) (r : Sugar.Reversible) : IO String := do
  let some (.defnInfo info) := p.env.find? r.witness | throw <| IO.userError s!"missing {r.witness}"
  let some (rows, #[]) := Sugar.traceBody info.value | throw <| IO.userError "invalid transaction"
  let #[start, pos, middle, zero, finish, neg] := rows | throw <| IO.userError "expected three rows"
  let fields ← p.layout r.owner
  let layout ← IO.ofExcept (Sugar.reversibleLayout p.env (lookup p.axes) r.owner fields)
  unless layout.polarity == r.polarity && layout.evolution == r.evolution do
    throw <| IO.userError s!"inconsistent field owners for {r.witness}"
  let mut channels := #[]
  for state in #[start, middle, finish], axis in #[layout.forward, layout.idle, layout.reverse] do
    let expected := mkApp2 (mkConst layout.ctor) (mkConst layout.neutral) (mkConst axis)
    unless Kernel.isDefEqGuarded p.env {} state expected do
      throw <| IO.userError s!"invalid transaction state for {r.witness}"
    channels := channels.push (← p.selector r.evolution (mkConst axis))
  let input ← sequenceBytes pos
  let idle ← sequenceBytes zero
  let output ← sequenceBytes neg
  unless !input.isEmpty && idle.size == input.size && output.size == input.size do
    throw <| IO.userError "inconsistent transaction lengths"
  let mut code := "    {\n        const int axis[] = { " ++ String.intercalate ", " channels.toList ++ " };\n"
  code := code ++ "        const struct { uint8_t ascii; int8_t bits[3][8]; } rows[] = {\n"
  for byte in input, neutral in idle, dual in output do
    let some name := byte.constName? | throw <| IO.userError "expected ASCII byte"
    let some i := (Array.range 128).find? (fun i => name == Name.str `ASCII (Sugar.asciiKey i))
      | throw <| IO.userError s!"unknown ASCII byte {name}"
    let bits := collapsed i
    let mut groups := #[]
    for term in #[byte, neutral, dual], qs in #[bits, Array.replicate 8 0, bits.map Neg.neg] do
      unless Kernel.isDefEqGuarded p.env {} term (octet qs) do
        throw <| IO.userError s!"incorrect transaction transformation for {name}"
      groups := groups.push ("{ " ++ String.intercalate ", " (qs.toList.map toString) ++ " }")
    code := code ++ "            { " ++ s!"N_ASCII[{i}]" ++ ", { " ++
      String.intercalate ", " groups.toList ++ " } },\n"
  return code ++ lines [
    "        };",
    "        uint8_t restored[sizeof rows / sizeof rows[0]];",
    "        if (axis[0] != 1 || axis[1] != 0 || axis[2] != -1) return 1;",
    "        for (size_t i = 0; i < sizeof restored; ++i) {",
    "            uint8_t value = 0;",
    "            for (unsigned j = 0; j < 8; ++j) {",
    "                int input = (rows[i].ascii & (128u >> j)) ? 1 : -1;",
    "                volatile int q = input;",
    "                if (q != rows[i].bits[0][j]) return 1;",
    "                q -= input;",
    "                if (q != rows[i].bits[1][j]) return 1;",
    "                q -= input;",
    "                if (q != rows[i].bits[2][j]) return 1;",
    "                value = (uint8_t)((value << 1) | (-q == 1));",
    "            }",
    "            if (value != rows[i].ascii) return 1;",
    "            restored[i] = value;",
    "        }",
    "        if (fwrite(restored, 1, sizeof restored, stdout) != sizeof restored) return 1;",
    "        if (fflush(stdout) == EOF) return 1;",
    "    }"]

private def emit (p : Program) : IO String := do
  let mut code := lines ["/* Generated by nCompile from kernel-checked N declarations. */",
    "#include <stdint.h>", "#include <stdio.h>", "#include <stdbool.h>", ""]
  if p.env.contains `ASCII.NUL then code := code ++ (← asciiTable p)
  for (owner, vs) in p.axes do
    code := code ++ emitAxis owner vs
  for (owner, fs) in p.products do
    code := code ++ (← emitProduct p owner fs)
  if p.orbits.any (fun o => o.halts.any (·.isAppOf ``N.combine)) then
    code := code ++ lines ["static int combine(int x, int y) {",
      "    int sum = x + y;", "    return (sum > 0) - (sum < 0);", "}", ""]
  let mut moving : NameSet := {}
  for o in p.orbits do
    moving := moving.insert o.owner
    if o.coupled then
      for f in ← p.layout o.owner do moving := moving.insert f.owner
  for (owner, fs) in p.products do
    if moving.contains owner then code := code ++ (← emitStep p owner fs)
  let mut body := "int main(void) {\n"
  for o in p.orbits, i in [:p.orbits.size] do
    code := code ++ (← emitRunner p o i)
    let failure := literal (display o.witness ++ " failed its runtime checks")
    body := body ++ lines [s!"    if (!{runner o i}()) " ++ "{",
      s!"        fputs({failure}, stderr);", "        fputc('\\n', stderr);", "        return 1;", "    }"]
  for r in p.reversibles do body := body ++ (← emitReversible p r)
  return code ++ body ++ "    return 0;\n}\n"

end Native

/-- Emit standalone C11 for a previously compiled module. -/
def main (args : List String) : IO Unit := do
  let [name, "--out", path] := args
    | throw <| IO.userError "usage: nCompile MODULE --out FILE.c"
  let p ← Native.load name.toName
  IO.FS.writeFile path (← Native.emit p)
