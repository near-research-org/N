import Lean.Replay
import Lean
import Sugarizer

/-! Compile N river modules from their persistent declarations and kernel witnesses.
Importing does not run module initializers. Replay the verified declarations
and their finite-tensor dependencies into an empty kernel, rejecting axioms
(including sorryAx), unsafe code and partial definitions. -/

open Lean

namespace Native

private structure Program where
  env : Environment
  axes : Array (Name × Array (Name × String)) := #[]
  ranks : Array (Name × Nat × Nat) := #[]
  products : Array (Name × Array Sugarizer.FieldInfo) := #[]
  names : Array (Name × Sugarizer.NamedState) := #[]
  coupled : Array (Name × Sugarizer.CoupledState) := #[]
  orbits : Array Sugarizer.Orbit := #[]
  companions : Array Sugarizer.Orbit := #[]

-- The finite interface can reference inductive indices, records and equality
-- proofs from Lean's core. Follow only the declarations used by the verified
-- modules. Include all constructors of each mutual family for kernel replay.
private def replayChecked (env : Environment) (roots : Array Name) : IO Environment := do
  let mut todo := roots
  let mut defs : Std.HashMap Name ConstantInfo := {}
  while let some key := todo.back? do
    todo := todo.pop
    if defs.contains key then continue
    let some c := env.toKernelEnv.find? key
      | throw <| IO.userError s!"missing dependency {key}"
    if c.isUnsafe || c.isPartial || c.isAxiom then
      throw <| IO.userError s!"unsupported dependency {key}"
    defs := defs.insert key c
    for n in c.getUsedConstantsAsSet do todo := todo.push n
    if let .inductInfo ind := c then
      todo := todo ++ ind.all.toArray
  (← mkEmptyEnvironment).replay defs

private def load (root : Name) : IO Program := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {} (trustLevel := 0) (loadExts := false)
  let mut program : Program := { env }
  let mut roots := #[``N.CyclicTensor.q, ``N.CyclicTensor.p]
  for m in env.header.modules, data in env.header.moduleData, i in [:env.header.modules.size] do
    let axes := Sugarizer.axes.getModuleEntries env i
    let products := Sugarizer.products.getModuleEntries env i
    let orbits := Sugarizer.orbits.getModuleEntries env i
    let companions := Sugarizer.explicitOrbits.getModuleEntries env i
    if axes.isEmpty && products.isEmpty && orbits.isEmpty && companions.isEmpty then
      if m.module == root then throw <| IO.userError s!"{root} contains no verified rivers"
      if m.module != `Verifier then continue
    for c in data.constants do
      if m.module == `Verifier && (``N.CyclicTensor).isPrefixOf c.name then
        unless !c.isUnsafe && !c.isPartial do
          throw <| IO.userError s!"unsupported declaration {c.name} in {m.module}"
        roots := roots.push c.name
        continue
      unless (c.isDefinition || c.isTheorem) && !c.isUnsafe && !c.isPartial do
        throw <| IO.userError s!"unsupported declaration {c.name} in {m.module}"
      roots := roots.push c.name
    program := { program with
      axes := program.axes ++ axes
      ranks := program.ranks ++ Sugarizer.tensorRanks.getModuleEntries env i
      products := program.products ++ products
      names := program.names ++ Sugarizer.stateAliases.getModuleEntries env i
      coupled := program.coupled ++ Sugarizer.coupledStates.getModuleEntries env i
      orbits := if m.module == root then orbits else program.orbits
      companions := if m.module == root then companions else program.companions }
  return { program with env := ← replayChecked env roots }

-- Replay adds local declarations directly to the kernel environment. They
-- don't appear in the elaborator's imported or asynchronous constant maps.
private def Program.find? (p : Program) (key : Name) : Option ConstantInfo :=
  p.env.toKernelEnv.find? key

-- The environment extension is an index, not evidence. Compare both
-- components with the actual kernel-replayed descriptor before emission.
private def Program.checkRank (program : Program) (owner : Name) (q p : Nat) : IO Unit := do
  let key := owner ++ `exportCyclicTensor
  let some (.defnInfo tensor) := program.find? key
    | throw <| IO.userError s!"missing tensor descriptor for {owner}"
  let carrier := mkConst owner
  unless Kernel.isDefEqGuarded program.env {} tensor.type (mkApp (mkConst ``N.CyclicTensor) carrier) do
    throw <| IO.userError s!"invalid tensor descriptor for {owner}"
  for (projection, expected) in #[(``N.CyclicTensor.q, q), (``N.CyclicTensor.p, p)] do
    let value := mkApp2 (mkConst projection) carrier (mkConst key)
    unless Kernel.isDefEqGuarded program.env {} value (mkRawNatLit expected) do
      throw <| IO.userError s!"tensor rank mismatch for {owner}: expected ({q}, {p})"

-- A namespace disambiguates C identifiers, but only the leaf is a source label.
private def display (n : Name) := n.getString!

-- Escape even underscores so a literal suffix cannot collide with an encoded glyph.
private def ident (n : Name) : String :=
  (n.toString (escape := false)).foldl (fun s c =>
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
private def member (f : Sugarizer.FieldInfo) := "f_" ++ ident (.mkSimple f.label)
private def lines (ss : List String) := String.intercalate "\n" ss ++ "\n"
private def conjunction (ss : Array String) := String.intercalate " &&\n           " ss.toList

private def lookup {α β : Type} [BEq α] (entries : Array (α × β)) (key : α) : Option β :=
  (entries.find? (·.1 == key)).map Prod.snd

private def Program.layout (p : Program) (n : Name) : IO (Array Sugarizer.FieldInfo) := do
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

private def oscillator (p : Program) (fs : Array Sugarizer.FieldInfo) :=
  fs.size == 2 && fs.all fun f => (lookup p.axes f.owner).any fun vs =>
    vs.size == 1 || vs.size == 3 || vs.size == 4

private def canRotate (p : Program) (fs : Array Sugarizer.FieldInfo) :=
  fs.size == 2 && fs.all fun f => f.pin.isNone && (lookup p.axes f.owner).any (·.size == 3)

private def movingIndex (fs : Array Sugarizer.FieldInfo) : Nat :=
  if fs[0]!.pin.isSome && fs[1]!.pin.isNone then 1 else 0

private def emitProduct (p : Program) (owner : Name) (fs : Array Sugarizer.FieldInfo)
    (stepped : Bool) : IO String := do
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
  if stepped && oscillator p fs then
    code := code ++ "    uint8_t phase;  /* the two neutral crossings have distinct successors */\n"
    tests := tests.push "s.phase < 4"
    equal := equal.push "a.phase == b.phase"
  if stepped && canRotate p fs then
    code := code ++ "    uint8_t offset;  /* 1 or 3 quarter turns, 0 for a fixed direction */\n"
    tests := tests.push "(s.offset == 0 || s.offset == 1 || s.offset == 3)"
    equal := equal.push "a.offset == b.offset"
  code := code ++ "} " ++ t ++ ";\n\n"
  code := code ++ lines [
    s!"bool {t}_valid({t} s, bool counter) " ++ "{", "    (void)counter;", s!"    return {conjunction tests};", "}", "",
    s!"bool {t}_equal({t} a, {t} b) " ++ "{", s!"    return {conjunction equal};", "}", ""]
  return code

-- Reduce the verifier's visible selector at each phase. In particular the
-- return stroke is independent of which rows an author chose to name.
private def projectionTable (p : Program) (owner : Name) : IO String := do
  let some vs := lookup p.axes owner | throw <| IO.userError s!"missing phase axis {owner}"
  let values ← (Array.range 4).mapM fun i => do
    let phase := Sugarizer.phaseAt i
    let visible := if vs.size == 4 then phase else mkApp (mkConst ``N.polarity) phase
    p.selector owner visible
  return String.intercalate ", " values.toList

-- Compile the phase permutation independently of the witness row table.
private def emitStep (p : Program) (owner : Name) (fs : Array Sugarizer.FieldInfo) : IO String := do
  let t := ctype owner
  let mut code := s!"{t} {t}_step({t} s) " ++ "{\n"
  if oscillator p fs then
    let i := movingIndex fs
    let f := fs[i]!
    -- A singleton axis exposes only the fixed neutral selector.
    if (lookup p.axes f.owner).any (·.size == 1) then return code ++ "    return s;\n}\n\n"
    let values ← projectionTable p f.owner
    let mut direction := if i == 1 then "1" else "s." ++ member fs[1]!
    code := code ++ s!"    static const {ctype f.owner} visible[4] = " ++ "{ " ++ values ++ " };\n"
    if canRotate p fs then
      direction := s!"(s.offset ? 1 : {direction})"
    code := code ++ lines [
      s!"    s.phase = (uint8_t)((s.phase + 4 + {direction}) % 4);",
      s!"    s.{member f} = visible[s.phase];"]
    if canRotate p fs then
      let other := fs[1]!
      let values ← projectionTable p other.owner
      code := code ++ lines [
        s!"    static const {ctype other.owner} second[4] = " ++ "{ " ++ values ++ " };",
        s!"    if (s.offset) s.{member other} = second[(s.phase + s.offset) % 4];"]
  else
    for f in fs do
      code := code ++ s!"    s.{member f} = {ctype f.owner}_step(s.{member f});\n"
  return code ++ "    return s;\n}\n\n"

private structure Part where
  path : String
  owner : Name
  fields : Array Sugarizer.FieldInfo
  rows : Array (String × Expr)
  deriving Inhabited

-- Descend all rows together so each leaf keeps its own phase, labels and
-- C field designator. The C product itself retains the original nesting.
private def components (p : Program) (owner : Name) (path : String)
    (rows : Array (String × Expr)) (depth : Nat) : IO (Array Part) := do
  -- Every nested product depends on an earlier declaration.
  let depth + 1 := depth | throw <| IO.userError s!"cyclic product layout at {owner}"
  let fs ← p.layout owner
  if oscillator p fs then return #[⟨path, owner, fs, rows⟩]
  let expanded ← rows.mapM fun (label, row) => do
    let (parent, value) ← match row.consumeMData.constName? with
      | none => pure (label, row)
      | some key => do
        let some state := lookup p.coupled key | throw <| IO.userError s!"unknown coupled state {key}"
        unless Kernel.isDefEqGuarded p.env {} row state.value do
          throw <| IO.userError s!"coupled state {key} does not match its trace"
        pure (label ++ display key ++ "/", state.value)
    let args := value.consumeMData.getAppArgs
    unless args.size == fs.size do throw <| IO.userError s!"invalid row for {owner}"
    return (parent, args)
  let mut parts := #[]
  for f in fs, j in [:fs.size] do
    let children := expanded.map fun (label, args) => (label, args[j]!)
    parts := parts ++ (← components p f.owner (path ++ "." ++ member f) children depth)
  return parts

private def phaseIndex (env : Environment) (e : Expr) : IO Nat := do
  for i in [:4] do
    if Kernel.isDefEqGuarded env {} e (Sugarizer.phaseAt i) then return i
  throw <| IO.userError s!"invalid phase {e}"

private def initializer (p : Program) (fs : Array Sugarizer.FieldInfo) (xs : Array Expr)
    (phase : Expr) (offset : Nat) : IO String := do
  let mut values := #[]
  for f in fs, x in xs do
    values := values.push (← p.selector f.owner x)
  values := values.push (toString (← phaseIndex p.env phase))
  if canRotate p fs then values := values.push (toString offset)
  return "{ " ++ String.intercalate ", " values.toList ++ " }"

-- Inspect the actual rows, including named components of a coupled product.
-- An opening neutral channel alone cannot distinguish a halt from a rotation.
private def opening (p : Program) (o : Sugarizer.Orbit) (part : Part) :
    IO (Option Expr × Nat) := do
  let axis := movingIndex part.fields
  unless o.rows.size == 4 && o.halts.isEmpty &&
      (lookup p.axes part.fields[axis]!.owner).any (·.size == 3) do return (none, 0)
  let mut pairs := #[]
  for (_, arg) in part.rows do
    let entry := arg.consumeMData.constName?.bind (lookup p.names)
    let #[x, y] := (entry.map (·.fields)).getD arg.consumeMData.getAppArgs
      | throw <| IO.userError "invalid oscillator"
    pairs := pairs.push (x, y)
  let equal := fun x y => pure (f := IO) (Kernel.isDefEqGuarded p.env {} x y)
  if canRotate p part.fields then
    if let some (x, y) ← Sugarizer.findQuadrature pairs equal then
      return (some (Sugarizer.phaseAt x), (y + 4 - x) % 4)
  let direction := if axis == 1 then mkConst ``N.positive else pairs[0]!.2
  if ← equal direction (mkConst ``N.neutral) then return (none, 0)
  unless axis == 1 || (← pairs.allM (fun pair => equal pair.2 direction)) do
    throw <| IO.userError s!"inconsistent direction for {part.owner}"
  let values := if axis == 1 then pairs.map Prod.snd else pairs.map Prod.fst
  let some phase ← Sugarizer.findTickStart values direction equal
    | throw <| IO.userError s!"invalid tick sequence for {part.owner}"
  return (some phase, 0)

-- Each expected phase is reduced by Lean, including named neutral starts.
-- The C runner receives only the resulting constants and the independent tick.
private def emitRows (p : Program) (o : Sugarizer.Orbit) (parts : Array Part) : IO String := do
  let mut expected := ""
  let mut labels := ""
  let mut phases := #[]
  let starts ← parts.mapM (opening p o)
  -- Replay the proved return tick in C, including the initial label and phase.
  let rows := if o.halts.isEmpty then o.rows.push o.rows[0]! else o.rows
  for row in rows, i in [:rows.size] do
    let index := i % o.rows.size
    let mut values := #[]
    let label := lookup o.labels index
    let mut names := #[]
    if o.coupled && !o.labels.isEmpty then
      if let some name := label then
        unless Kernel.isDefEqGuarded p.env {} (mkConst name) row do
          throw <| IO.userError s!"state {name} does not match its trace"
      names := names.push (literal ((label.map display).getD ""))
    let mut next := #[]
    for part in parts, j in [:parts.size] do
      let (parent, arg) := part.rows[index]!
      let fs := part.fields
      let key := if o.coupled then arg.consumeMData.constName? else label
      let entry := key.bind (lookup p.names)
      let fields := (entry.map (·.fields)).getD arg.consumeMData.getAppArgs
      unless fields.size == 2 && oscillator p fs do throw <| IO.userError "invalid oscillator"
      let axis := movingIndex fs
      let direction := if axis == 1 then mkConst ``N.positive else fields[1]!
      let (start, offset) := starts[j]!
      let mut phase := fields[axis]!
      if i != 0 then phase := phases[j]!
      else if let some first := start then phase := first
      else if let some e := entry then phase := e.phase
      else if o.counter && axis == 1 then phase := Sugarizer.counterTurnaroundPhase phase
      else if (lookup p.axes fs[axis]!.owner).any (·.size != 4) then
        phase := mkApp (mkConst ``N.initialPhase) phase
      next := next.push (if offset != 0 then mkApp (mkConst ``N.quarterTurn) phase
        else mkApp2 (mkConst ``N.tick) direction phase)
      if let some name := key then
        let some e := entry | throw <| IO.userError s!"unknown state {name}"
        unless Kernel.isDefEqGuarded p.env {} phase e.phase do
          throw <| IO.userError s!"phase mismatch for {name}"
        let value := mkAppN (mkConst (part.owner ++ `mk)) fields
        unless Kernel.isDefEqGuarded p.env {} (mkConst name) arg &&
            Kernel.isDefEqGuarded p.env {} arg value do
          throw <| IO.userError s!"state {name} does not match its trace"
      -- Inline named fields so imported aliases need no imported runner.
      let target := if part.path.isEmpty then "" else part.path ++ " = "
      values := values.push (target ++ (← initializer p fs fields phase offset))
      names := names.push (literal (parent ++ (key.map display).getD ""))
    phases := next
    let value := String.intercalate ", " values.toList
    let init := if o.coupled then "{ " ++ value ++ " }" else value
    expected := expected ++ "        " ++ init ++ ",\n"
    labels := labels ++ "        { " ++ String.intercalate ", " names.toList ++ " },\n"
  let width := if o.coupled && !o.labels.isEmpty then parts.size + 1 else parts.size
  return s!"    const {ctype o.owner} expected[] = " ++ "{\n" ++ expected ++ "    };\n" ++
    s!"    const char *labels[][{width}] = " ++ "{\n" ++ labels ++ "    };\n"

private def access (part : Part) (i : Nat) := "s" ++ part.path ++ "." ++ member part.fields[i]!

private def printRow (parts : Array Part) (namedPair : Bool) : String := Id.run do
  let mut code := ""
  if namedPair then code := "        if (*labels[i][0]) printf(\"%s: \", labels[i][0]);\n"
  for part in parts, j in [:parts.size] do
    let glyph := fun i => s!"{ctype part.fields[i]!.owner}_glyph({access part i})"
    if j != 0 then code := code ++ "        fputs(\" + \", stdout);\n"
    let column := if namedPair then j + 1 else j
    code := code ++ s!"        printf(\"%s(%s %s)\", labels[i][{column}], {glyph 0}, {glyph 1});\n"
  return code

private def terminal (p : Program) (o : Sugarizer.Orbit) (parts : Array Part) : IO String := do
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

private def runner (o : Sugarizer.Orbit) (i : Nat) := s!"run_{ident o.owner}_{i}"

private def checkWitness (p : Program) (o : Sugarizer.Orbit) : IO Unit := do
  let some (.defnInfo info) := p.find? o.witness | throw <| IO.userError s!"missing {o.witness}"
  unless Sugarizer.traceBody info.value == some (o.rows, o.halts) && !o.rows.isEmpty do
    throw <| IO.userError s!"invalid trace metadata for {o.witness}"

-- Both spellings are reserved for synthesized states.
private def generated (key : Name) : Bool :=
  key.getString!.endsWith "′" || key.getString!.endsWith "̄"

-- Align the entire directed traversal before borrowing labels or component
-- names. Each row must reduce to the corresponding checked state.
private def align (p : Program) (o source : Sugarizer.Orbit) : Option Sugarizer.Orbit := do
  guard (o.owner == source.owner && o.rows.size == source.rows.size && source.halts.isEmpty)
  let n := o.rows.size
  for shift in [:n] do
    if (Array.range n).all fun i =>
        Kernel.isDefEqGuarded p.env {} o.rows[(i + shift) % n]! source.rows[i]! then
      let labels := source.labels.filterMap fun (i, key) =>
        if generated key then none else some ((i + shift) % n, key)
      let rows := (Array.range n).map fun i => source.rows[(i + n - shift) % n]!
      return { source with rows, labels }
  none

private def preferredRows (p : Program) (o : Sugarizer.Orbit) : IO Sugarizer.Orbit := do
  if !o.halts.isEmpty then return o
  for companion in p.companions do
    if let some reverse := align p o companion then
      checkWitness p companion
      for forward in p.orbits do
        if forward.counter then continue
        if let some direct := align p o forward then
          checkWitness p forward
          let rows := direct.rows.zipWith (fun x y =>
            if x.consumeMData.getAppArgs.any (fun arg => arg.consumeMData.constName?.any generated)
            then y else x) reverse.rows
          return { o with rows, labels := direct.labels ++ reverse.labels }
  return o

private def emitRunner (p : Program) (o : Sugarizer.Orbit) (i : Nat) : IO String := do
  checkWitness p o
  let source ← preferredRows p o
  let parts ← components p o.owner "" (source.rows.map fun row => ("", row)) p.products.size
  let o := { o with labels := source.labels }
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
    printRow parts (o.coupled && !o.labels.isEmpty) ++ "    }\n" ++
    (← terminal p o parts) ++ "    return true;\n}\n\n"

private def emit (p : Program) : IO String := do
  let mut code := lines ["/* Generated by nCompile from kernel-checked N declarations. */",
    "#include <stdint.h>", "#include <stdio.h>", "#include <stdbool.h>", ""]
  -- Bind the verified ranks to nominal carrier names. Unicode written
  -- indices are a source notation, never the compiler's source of truth.
  for (owner, q, r) in p.ranks do
    p.checkRank owner q r
    code := code ++ "enum { " ++ s!"{ctype owner}_rank_q = {q}, {ctype owner}_rank_p = {r}" ++ " };\n"
  if !p.ranks.isEmpty then code := code ++ "\n"
  for (owner, vs) in p.axes do
    code := code ++ emitAxis owner vs
  -- Only oscillator leaves reachable from this module require phase storage.
  let mut moving : NameSet := {}
  for o in p.orbits do moving := moving.insert o.owner
  for (owner, fs) in p.products.reverse do
    if moving.contains owner && !oscillator p fs then
      for f in fs do
        unless (lookup p.products f.owner).isSome do
          throw <| IO.userError s!"cannot step {owner}: {f.label} is not a component product"
        moving := moving.insert f.owner
  for (owner, fs) in p.products do
    code := code ++ (← emitProduct p owner fs (moving.contains owner))
  if p.orbits.any (fun o => o.halts.any (·.isAppOf ``N.combine)) then
    code := code ++ lines ["static int combine(int x, int y) {",
      "    int sum = x + y;", "    return (sum > 0) - (sum < 0);", "}", ""]
  for (owner, fs) in p.products do
    if moving.contains owner then code := code ++ (← emitStep p owner fs)
  let mut body := "int main(void) {\n"
  for o in p.orbits, i in [:p.orbits.size] do
    code := code ++ (← emitRunner p o i)
    let failure := literal (display o.witness ++ " failed its runtime checks")
    body := body ++ lines [s!"    if (!{runner o i}()) " ++ "{",
      s!"        fputs({failure}, stderr);", "        fputc('\\n', stderr);", "        return 1;", "    }"]
  return code ++ body ++ "    return 0;\n}\n"

private def emitMetalAxis (owner : Name) (vs : Array (Name × String)) : String := Id.run do
  let t := ctype owner
  let mut code := s!"enum {t} : int32_t " ++ "{\n"
  for (key, _) in vs, i in [:vs.size] do
    let value := if vs.size == 3 then #["+1", "0", "-1"][i]! else toString i
    code := code ++ s!"    {variant owner key} = {value},\n"
  code := code ++ "};\n\n"
  code := code ++ s!"inline bool {t}_valid({t} value) " ++ "{\n    switch (value) {\n"
  for (key, _) in vs do
    code := code ++ s!"    case {variant owner key}: return true;\n"
  code := code ++ "    default: return false;\n    }\n}\n\n"
  return code

private def emitMetalProduct (p : Program) (owner : Name) (fs : Array Sugarizer.FieldInfo)
    (stepped : Bool) : IO String := do
  let t := ctype owner
  let mut code := s!"struct {t} " ++ "{\n"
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
        tests := tests.push s!"{ft}_valid(s.{x})"
      equal := equal.push s!"a.{x} == b.{x}"
  if stepped && oscillator p fs then
    code := code ++ "    uint8_t phase;\n"
    tests := tests.push "s.phase < 4"
    equal := equal.push "a.phase == b.phase"
  if stepped && canRotate p fs then
    code := code ++ "    uint8_t offset;\n"
    tests := tests.push "(s.offset == 0 || s.offset == 1 || s.offset == 3)"
    equal := equal.push "a.offset == b.offset"
  code := code ++ "};\n\n"
  code := code ++ lines [
    s!"inline bool {t}_valid({t} s, bool counter) " ++ "{", "    (void)counter;",
    s!"    return {conjunction tests};", "}", "",
    s!"inline bool {t}_equal({t} a, {t} b) " ++ "{",
    s!"    return {conjunction equal};", "}", ""]
  return code

private def emitMetalStep (p : Program) (owner : Name) (fs : Array Sugarizer.FieldInfo) : IO String := do
  let t := ctype owner
  let mut code := s!"inline {t} {t}_step({t} s) " ++ "{\n"
  if oscillator p fs then
    let i := movingIndex fs
    let f := fs[i]!
    if (lookup p.axes f.owner).any (·.size == 1) then return code ++ "    return s;\n}\n\n"
    let values ← projectionTable p f.owner
    let mut direction := if i == 1 then "1" else s!"(int)s.{member fs[1]!}"
    code := code ++ s!"    const {ctype f.owner} visible[4] = " ++ "{ " ++ values ++ " };\n"
    if canRotate p fs then
      direction := s!"(s.offset ? 1 : {direction})"
    code := code ++ lines [
      s!"    s.phase = (uint8_t)((s.phase + 4 + {direction}) % 4);",
      s!"    s.{member f} = visible[s.phase];"]
    if canRotate p fs then
      let other := fs[1]!
      let values ← projectionTable p other.owner
      code := code ++ lines [
        s!"    const {ctype other.owner} second[4] = " ++ "{ " ++ values ++ " };",
        s!"    if (s.offset) s.{member other} = second[(s.phase + s.offset) % 4];"]
  else
    for f in fs do
      code := code ++ s!"    s.{member f} = {ctype f.owner}_step(s.{member f});\n"
  return code ++ "    return s;\n}\n\n"

private def nestInit (p : Program) (owner : Name) (leaves : Array String) (idx : Nat)
    (depth : Nat) : IO (String × Nat) := do
  let depth + 1 := depth | throw <| IO.userError s!"cyclic product layout at {owner}"
  let fs ← p.layout owner
  if oscillator p fs then
    let some v := leaves[idx]? | throw <| IO.userError s!"missing leaf initializer for {owner}"
    return (v, idx + 1)
  let mut cur := idx
  let mut items := #[]
  for f in fs do
    let (item, next) ← nestInit p f.owner leaves cur depth
    items := items.push item
    cur := next
  return ("{ " ++ String.intercalate ", " items.toList ++ " }", cur)

private def emitMetalRows (p : Program) (o : Sugarizer.Orbit) (parts : Array Part) :
    IO (String × Nat) := do
  let mut expected := ""
  let mut phases := #[]
  let starts ← parts.mapM (opening p o)
  let rows := if o.halts.isEmpty then o.rows.push o.rows[0]! else o.rows
  for row in rows, i in [:rows.size] do
    let index := i % o.rows.size
    let label := lookup o.labels index
    if o.coupled && !o.labels.isEmpty then
      if let some name := label then
        unless Kernel.isDefEqGuarded p.env {} (mkConst name) row do
          throw <| IO.userError s!"state {name} does not match its trace"
    let mut leafInits := #[]
    let mut next := #[]
    for part in parts, j in [:parts.size] do
      let (_, arg) := part.rows[index]!
      let fs := part.fields
      let key := if o.coupled then arg.consumeMData.constName? else label
      let entry := key.bind (lookup p.names)
      let fields := (entry.map (·.fields)).getD arg.consumeMData.getAppArgs
      unless fields.size == 2 && oscillator p fs do throw <| IO.userError "invalid oscillator"
      let axis := movingIndex fs
      let direction := if axis == 1 then mkConst ``N.positive else fields[1]!
      let (start, offset) := starts[j]!
      let mut phase := fields[axis]!
      if i != 0 then phase := phases[j]!
      else if let some first := start then phase := first
      else if let some e := entry then phase := e.phase
      else if o.counter && axis == 1 then phase := Sugarizer.counterTurnaroundPhase phase
      else if (lookup p.axes fs[axis]!.owner).any (·.size != 4) then
        phase := mkApp (mkConst ``N.initialPhase) phase
      next := next.push (if offset != 0 then mkApp (mkConst ``N.quarterTurn) phase
        else mkApp2 (mkConst ``N.tick) direction phase)
      if let some name := key then
        let some e := entry | throw <| IO.userError s!"unknown state {name}"
        unless Kernel.isDefEqGuarded p.env {} phase e.phase do
          throw <| IO.userError s!"phase mismatch for {name}"
        let value := mkAppN (mkConst (part.owner ++ `mk)) fields
        unless Kernel.isDefEqGuarded p.env {} (mkConst name) arg &&
            Kernel.isDefEqGuarded p.env {} arg value do
          throw <| IO.userError s!"state {name} does not match its trace"
      leafInits := leafInits.push (← initializer p fs fields phase offset)
    phases := next
    let (init, consumed) ← nestInit p o.owner leafInits 0 p.products.size
    unless consumed == leafInits.size do
      throw <| IO.userError s!"initializer arity mismatch for {o.owner}"
    expected := expected ++ "    " ++ init ++ ",\n"
  return (s!"constant {ctype o.owner} {runner o 0}_rows[] = " ++ "{\n" ++ expected ++ "};\n\n", rows.size)

private def metalTerminal (p : Program) (o : Sugarizer.Orbit) (parts : Array Part)
    (expectedName : String) : IO String := do
  let t := ctype o.owner
  if o.halts.isEmpty then
    return s!"    if (!{t}_equal(s, {expectedName}[0])) return false;\n"
  let mut code := ""
  if o.halts.any (·.isAppOf ``N.combine) then
    let #[a, b] := parts | throw <| IO.userError "invalid combined halt"
    let result := fun i => s!"combine((int){access a i}, (int){access b i})"
    if let some obs := o.observation then
      let axis := a.fields[0]!.owner
      if (lookup p.axes axis).any (·.size == 3) then
        let value ← p.selector axis obs.consumeMData.getAppArgs[0]!
        code := code ++ s!"    if ({result 0} != (int){value}) return false;\n"
    let direction := fun part => if movingIndex part.fields == 1 then "1" else s!"(int){access part 1}"
    return s!"    if (combine({direction a}, {direction b}) != 0) return false;\n" ++ code
  for part in parts do
    code := code ++ s!"    if ((int){access part 1} != 0) return false;\n"
  return code ++ s!"    if (!{t}_equal({t}_step(s), s)) return false;\n"

private def emitMetalOrbitData (p : Program) (o : Sugarizer.Orbit) (i : Nat) :
    IO (String × Bool × String) := do
  checkWitness p o
  let source ← preferredRows p o
  let parts ← components p o.owner "" (source.rows.map fun row => ("", row)) p.products.size
  let o := { o with labels := source.labels }
  let t := ctype o.owner
  let fn := runner o i
  let arrName := fn ++ "_expected"
  let (rawRows, rowCount) ← emitMetalRows p o parts
  let rowsDecl := rawRows.replace (runner o 0 ++ "_rows") arrName
  if o.halts.isEmpty then
    let call := s!"{t}_verify_cycle({arrName}, {rowCount}u, {o.counter}, cycles)"
    return (rowsDecl, true, call)
  let termCheck ← metalTerminal p o parts arrName
  let haltFn := lines [
    s!"inline bool {fn}(void) " ++ "{",
    s!"    {t} s = {arrName}[0];",
    s!"    for (uint32_t i = 0; i < {rowCount}u; ++i) " ++ "{",
    s!"        if (i != 0) s = {t}_step(s);",
    s!"        if (!{t}_valid(s, {o.counter}) || !{t}_equal(s, {arrName}[i])) return false;",
    "    }",
    termCheck ++ "    return true;",
    "}", ""]
  return (rowsDecl ++ haltFn, false, s!"{fn}()")

private def emitMetal (p : Program) : IO String := do
  let mut code := lines [
    "/* Generated by nCompile (--target metal) from kernel-checked N declarations. */",
    "#include <metal_stdlib>",
    "using namespace metal;", ""]
  for (owner, q, r) in p.ranks do
    p.checkRank owner q r
    code := code ++ s!"constant uint32_t {ctype owner}_rank_q = {q}u;\n"
    code := code ++ s!"constant uint32_t {ctype owner}_rank_p = {r}u;\n"
  if !p.ranks.isEmpty then code := code ++ "\n"
  for (owner, vs) in p.axes do
    code := code ++ emitMetalAxis owner vs
  let mut moving : NameSet := {}
  for o in p.orbits do moving := moving.insert o.owner
  for (owner, fs) in p.products.reverse do
    if moving.contains owner && !oscillator p fs then
      for f in fs do
        unless (lookup p.products f.owner).isSome do
          throw <| IO.userError s!"cannot step {owner}: {f.label} is not a component product"
        moving := moving.insert f.owner
  for (owner, fs) in p.products do
    code := code ++ (← emitMetalProduct p owner fs (moving.contains owner))
  if p.orbits.any (fun o => o.halts.any (·.isAppOf ``N.combine)) then
    code := code ++ lines [
      "inline int combine(int x, int y) {",
      "    int sum = x + y;",
      "    return (sum > 0) - (sum < 0);",
      "}", ""]
  for (owner, fs) in p.products do
    if moving.contains owner then code := code ++ (← emitMetalStep p owner fs)
  for (owner, _) in p.products do
    if moving.contains owner then
      let t := ctype owner
      code := code ++ lines [
        s!"kernel void {t}_step_batch(device {t} *states [[buffer(0)]],",
        "    constant uint32_t &steps [[buffer(1)]],",
        "    uint gid [[thread_position_in_grid]]) {",
        s!"    {t} s = states[gid];",
        "    for (uint32_t i = 0; i < steps; ++i) {",
        s!"        s = {t}_step(s);",
        "    }",
        "    states[gid] = s;",
        "}", ""]
  let mut cycleOwners : NameSet := {}
  for o in p.orbits do
    if o.halts.isEmpty && !cycleOwners.contains o.owner then
      cycleOwners := cycleOwners.insert o.owner
      let t := ctype o.owner
      code := code ++ lines [
        s!"static bool {t}_verify_cycle(constant {t} *expected, uint32_t count, bool counter, uint32_t cycles) " ++ "{",
        s!"    {t} s = expected[0];",
        "    for (uint32_t c = 0; c < cycles; ++c) {",
        "        for (uint32_t i = 0; i < count; ++i) {",
        s!"            if (i != 0) s = {t}_step(s);",
        s!"            if (!{t}_valid(s, counter) || !{t}_equal(s, expected[i])) return false;",
        "        }",
        "    }",
        s!"    return {t}_equal(s, expected[0]);",
        "}", ""]
  let mut cases := ""
  for o in p.orbits, i in [:p.orbits.size] do
    let (decl, _, call) ← emitMetalOrbitData p o i
    code := code ++ decl
    cases := cases ++ s!"    case {i}u: ok = {call} ? 1u : 0u; break;\n"
  let orbitCount := p.orbits.size
  let dispatch :=
    if orbitCount == 0 then "    (void)cycles; (void)gid;\n"
    else
      s!"    switch (gid % {orbitCount}u) " ++ "{\n" ++ cases ++ "    default: ok = 0u; break;\n    }\n"
  code := code ++ lines [
    "kernel void n_verify(device uint32_t *results [[buffer(0)]],",
    "    constant uint32_t &cycles [[buffer(1)]],",
    "    uint gid [[thread_position_in_grid]]) {",
    "    uint32_t ok = 1u;",
    dispatch ++ "    results[gid] = ok;",
    "}"]
  return code

/-! ## Direct WebAssembly Binary (`.wasm`, MVP 1.0) Backend -/

private def selectorInt (p : Program) (owner : Name) (v : Expr) : IO Int := do
  let i ← p.index owner v
  let some vs := lookup p.axes owner | throw <| IO.userError s!"unknown axis {owner}"
  return if vs.size == 3 then #[1, 0, -1][i]! else Int.ofNat i

private def projectionInts (p : Program) (owner : Name) : IO (Array Int) := do
  let some vs := lookup p.axes owner | throw <| IO.userError s!"missing phase axis {owner}"
  (Array.range 4).mapM fun i => do
    let phase := Sugarizer.phaseAt i
    let visible := if vs.size == 4 then phase else mkApp (mkConst ``N.polarity) phase
    selectorInt p owner visible

private partial def uleb128 (v : Nat) : Array UInt8 := Id.run do
  let mut n := v
  let mut out : Array UInt8 := #[]
  repeat
    let b : UInt8 := UInt8.ofNat (n % 128)
    n := n / 128
    if n == 0 then
      out := out.push b
      break
    out := out.push (b ||| 0x80)
  return out

private partial def sleb128 (v : Int) : Array UInt8 := Id.run do
  let mut n := v
  let mut out : Array UInt8 := #[]
  repeat
    let b : UInt8 := UInt8.ofNat (Int.emod n 128).toNat
    n := Int.ediv n 128
    let signBit := (b &&& 0x40) != 0
    if (n == 0 && !signBit) || (n == -1 && signBit) then
      out := out.push b
      break
    out := out.push (b ||| 0x80)
  return out

private def wasmStr (s : String) : Array UInt8 :=
  let bs := s.toUTF8.data
  uleb128 bs.size ++ bs

private def wasmVec (items : Array (Array UInt8)) : Array UInt8 := Id.run do
  let mut out := uleb128 items.size
  for it in items do out := out ++ it
  return out

private def wasmSection (id : UInt8) (payload : Array UInt8) : Array UInt8 :=
  #[id] ++ uleb128 payload.size ++ payload

private def pushI32LE (buf : Array UInt8) (v : Int) : Array UInt8 :=
  let u : UInt32 := UInt32.ofNat (Int.emod v 4294967296).toNat
  buf |>.push u.toUInt8
      |>.push (u >>> 8).toUInt8
      |>.push (u >>> 16).toUInt8
      |>.push (u >>> 24).toUInt8

private def wasmConst (v : Int) : Array UInt8 := #[0x41] ++ sleb128 v
private def wasmLocalGet (i : Nat) : Array UInt8 := #[0x20] ++ uleb128 i
private def wasmLocalSet (i : Nat) : Array UInt8 := #[0x21] ++ uleb128 i
private def wasmLocalTee (i : Nat) : Array UInt8 := #[0x22] ++ uleb128 i
private def wasmLoad (off : Nat) : Array UInt8 := #[0x28, 0x02] ++ uleb128 off
private def wasmStore (off : Nat) : Array UInt8 := #[0x36, 0x02] ++ uleb128 off
private def wasmCall (idx : Nat) : Array UInt8 := #[0x10] ++ uleb128 idx

private def wasmBody (localI32Count : Nat) (instrs : Array UInt8) : Array UInt8 :=
  let locals := if localI32Count == 0 then #[0x00] else #[0x01] ++ uleb128 localI32Count ++ #[0x7F]
  let body := locals ++ instrs ++ #[0x0B]
  uleb128 body.size ++ body

private def wasmFuncLeafStep : Array UInt8 :=
  -- params: 0=statePtr, 1=specPtr
  -- locals: 2=movingIdx, 3=canRot, 4=rot, 5=dir, 6=phase
  let code : Array UInt8 :=
    -- movingIdx = load(specPtr + 0); if movingIdx == 2 return
    wasmLocalGet 1 ++ wasmLoad 0 ++ wasmLocalTee 2 ++ wasmConst 2 ++ #[0x46, 0x04, 0x40, 0x0F, 0x0B] ++
    -- canRot = load(specPtr + 4); rot = load(statePtr + 12)
    wasmLocalGet 1 ++ wasmLoad 4 ++ wasmLocalSet 3 ++
    wasmLocalGet 0 ++ wasmLoad 12 ++ wasmLocalSet 4 ++
    -- dir = (canRot != 0 && rot != 0) ? 1 : (movingIdx == 1 ? 1 : load(statePtr + 4))
    wasmLocalGet 3 ++ wasmLocalGet 4 ++ #[0x6C] ++ #[0x04, 0x7F] ++
      wasmConst 1 ++
    #[0x05] ++
      wasmLocalGet 2 ++ wasmConst 1 ++ #[0x46, 0x04, 0x7F] ++
        wasmConst 1 ++
      #[0x05] ++
        wasmLocalGet 0 ++ wasmLoad 4 ++
      #[0x0B] ++
    #[0x0B] ++ wasmLocalSet 5 ++
    -- phase = (load(statePtr + 8) + 4 + dir) & 3; store(statePtr + 8, phase)
    wasmLocalGet 0 ++
      wasmLocalGet 0 ++ wasmLoad 8 ++ wasmConst 4 ++ #[0x6A] ++
      wasmLocalGet 5 ++ #[0x6A] ++ wasmConst 3 ++ #[0x71] ++ wasmLocalTee 6 ++
    wasmStore 8 ++
    -- vis = load(specPtr + 8 + phase * 4)
    -- if movingIdx == 0: store(statePtr + 0, vis) else store(statePtr + 4, vis)
    wasmLocalGet 2 ++ #[0x45, 0x04, 0x40] ++
      wasmLocalGet 0 ++
        wasmLocalGet 1 ++ wasmLocalGet 6 ++ wasmConst 4 ++ #[0x6C, 0x6A] ++ wasmLoad 8 ++
      wasmStore 0 ++
    #[0x05] ++
      wasmLocalGet 0 ++
        wasmLocalGet 1 ++ wasmLocalGet 6 ++ wasmConst 4 ++ #[0x6C, 0x6A] ++ wasmLoad 8 ++
      wasmStore 4 ++
    #[0x0B] ++
    -- if canRot != 0 && rot != 0: store(statePtr + 4, load(specPtr + 24 + ((phase + rot) & 3) * 4))
    wasmLocalGet 3 ++ wasmLocalGet 4 ++ #[0x6C, 0x04, 0x40] ++
      wasmLocalGet 0 ++
        wasmLocalGet 1 ++
        wasmLocalGet 6 ++ wasmLocalGet 4 ++ #[0x6A] ++ wasmConst 3 ++ #[0x71] ++
        wasmConst 4 ++ #[0x6C, 0x6A] ++ wasmLoad 24 ++
      wasmStore 4 ++
    #[0x0B]
  wasmBody 5 code

private def wasmFuncMemCopy : Array UInt8 :=
  -- params: 0=dst, 1=src, 2=count (i32 words); local 3=i
  let code : Array UInt8 :=
    #[0x02, 0x40, 0x03, 0x40] ++
      wasmLocalGet 3 ++ wasmLocalGet 2 ++ #[0x4E, 0x0D, 0x01] ++
      wasmLocalGet 0 ++ wasmLocalGet 3 ++ wasmConst 4 ++ #[0x6C, 0x6A] ++
      wasmLocalGet 1 ++ wasmLocalGet 3 ++ wasmConst 4 ++ #[0x6C, 0x6A] ++ wasmLoad 0 ++
      wasmStore 0 ++
      wasmLocalGet 3 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 3 ++
      #[0x0C, 0x00, 0x0B, 0x0B]
  wasmBody 1 code

private def wasmFuncMemEq : Array UInt8 :=
  -- params: 0=a, 1=b, 2=count (i32 words); local 3=i; returns i32
  let code : Array UInt8 :=
    #[0x02, 0x40, 0x03, 0x40] ++
      wasmLocalGet 3 ++ wasmLocalGet 2 ++ #[0x4E, 0x0D, 0x01] ++
      wasmLocalGet 0 ++ wasmLocalGet 3 ++ wasmConst 4 ++ #[0x6C, 0x6A] ++ wasmLoad 0 ++
      wasmLocalGet 1 ++ wasmLocalGet 3 ++ wasmConst 4 ++ #[0x6C, 0x6A] ++ wasmLoad 0 ++
      #[0x47, 0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
      wasmLocalGet 3 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 3 ++
      #[0x0C, 0x00, 0x0B, 0x0B] ++
    wasmConst 1
  wasmBody 1 code

private def wasmFuncStepAll : Array UInt8 :=
  -- params: 0=statePtr, 1=specPtr, 2=numLeaves; local 3=j
  let code : Array UInt8 :=
    #[0x02, 0x40, 0x03, 0x40] ++
      wasmLocalGet 3 ++ wasmLocalGet 2 ++ #[0x4E, 0x0D, 0x01] ++
      wasmLocalGet 0 ++ wasmLocalGet 3 ++ wasmConst 16 ++ #[0x6C, 0x6A] ++
      wasmLocalGet 1 ++ wasmLocalGet 3 ++ wasmConst 40 ++ #[0x6C, 0x6A] ++
      wasmCall 0 ++
      wasmLocalGet 3 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 3 ++
      #[0x0C, 0x00, 0x0B, 0x0B]
  wasmBody 1 code

private def wasmFuncVerify (orbitTableBase orbitCount : Nat) : Array UInt8 :=
  -- param: 0=cycles
  -- locals: 1=o, 2=hdr, 3=numLeaves, 4=rowCount, 5=isHalt, 6=specPtr, 7=rowsPtr,
  --         8=c, 9=r, 10=words, 11=combExp, 12=sum, 13=tmp
  let code : Array UInt8 :=
    #[0x02, 0x40, 0x03, 0x40] ++
      wasmLocalGet 1 ++ wasmConst orbitCount ++ #[0x4E, 0x0D, 0x01] ++
      -- hdr = orbitTableBase + o * 24
      wasmConst orbitTableBase ++ wasmLocalGet 1 ++ wasmConst 24 ++ #[0x6C, 0x6A] ++ wasmLocalTee 2 ++
      wasmLoad 0 ++ wasmLocalSet 3 ++ -- numLeaves
      wasmLocalGet 2 ++ wasmLoad 4 ++ wasmLocalSet 4 ++ -- rowCount
      wasmLocalGet 2 ++ wasmLoad 8 ++ wasmLocalSet 5 ++ -- isHalt
      wasmLocalGet 2 ++ wasmLoad 12 ++ wasmLocalSet 6 ++ -- specPtr
      wasmLocalGet 2 ++ wasmLoad 16 ++ wasmLocalSet 7 ++ -- rowsPtr
      wasmLocalGet 2 ++ wasmLoad 20 ++ wasmLocalSet 11 ++ -- combExp
      wasmLocalGet 3 ++ wasmConst 4 ++ #[0x6C] ++ wasmLocalSet 10 ++ -- words = numLeaves * 4
      -- Copy row 0 into scratch [0..]
      wasmConst 0 ++ wasmLocalGet 7 ++ wasmLocalGet 10 ++ wasmCall 1 ++
      -- Branch on isHalt == 0 (moving cycle)
      wasmLocalGet 5 ++ #[0x45, 0x04, 0x40] ++
        wasmConst 0 ++ wasmLocalSet 8 ++
        #[0x02, 0x40, 0x03, 0x40] ++
          wasmLocalGet 8 ++ wasmLocalGet 0 ++ #[0x4E, 0x0D, 0x01] ++
          wasmConst 0 ++ wasmLocalSet 9 ++
          #[0x02, 0x40, 0x03, 0x40] ++
            wasmLocalGet 9 ++ wasmLocalGet 4 ++ #[0x4E, 0x0D, 0x01] ++
            wasmLocalGet 9 ++ #[0x04, 0x40] ++
              wasmConst 0 ++ wasmLocalGet 6 ++ wasmLocalGet 3 ++ wasmCall 3 ++
            #[0x0B] ++
            -- mem_eq(0, rowsPtr + r * words * 4, words)
            wasmConst 0 ++
            wasmLocalGet 7 ++ wasmLocalGet 9 ++ wasmLocalGet 10 ++ #[0x6C] ++ wasmConst 4 ++ #[0x6C, 0x6A] ++
            wasmLocalGet 10 ++ wasmCall 2 ++
            #[0x45, 0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
            wasmLocalGet 9 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 9 ++
            #[0x0C, 0x00, 0x0B, 0x0B] ++
          wasmLocalGet 8 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 8 ++
          #[0x0C, 0x00, 0x0B, 0x0B] ++
        -- Final closure check against row 0
        wasmConst 0 ++ wasmLocalGet 7 ++ wasmLocalGet 10 ++ wasmCall 2 ++
        #[0x45, 0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
      #[0x05] ++
        -- Static halt (isHalt == 1) vs combine halt (isHalt == 2)
        wasmLocalGet 5 ++ wasmConst 1 ++ #[0x46, 0x04, 0x40] ++
          -- Check every leaf has val1 == 0
          wasmConst 0 ++ wasmLocalSet 9 ++
          #[0x02, 0x40, 0x03, 0x40] ++
            wasmLocalGet 9 ++ wasmLocalGet 3 ++ #[0x4E, 0x0D, 0x01] ++
            wasmLocalGet 9 ++ wasmConst 16 ++ #[0x6C] ++ wasmLoad 4 ++
            #[0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
            wasmLocalGet 9 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 9 ++
            #[0x0C, 0x00, 0x0B, 0x0B] ++
          -- Step once and verify unchanged
          wasmConst 0 ++ wasmLocalGet 6 ++ wasmLocalGet 3 ++ wasmCall 3 ++
          wasmConst 0 ++ wasmLocalGet 7 ++ wasmLocalGet 10 ++ wasmCall 2 ++
          #[0x45, 0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
        #[0x05] ++
          -- Combine halt on 2 leaves: check direction sum == 0
          -- dir_a = load(specPtr) == 1 ? 1 : load(4); dir_b = load(specPtr + 40) == 1 ? 1 : load(20)
          wasmLocalGet 6 ++ wasmLoad 0 ++ wasmConst 1 ++ #[0x46, 0x04, 0x7F] ++
            wasmConst 1 ++ #[0x05] ++ wasmConst 4 ++ wasmLoad 0 ++ #[0x0B] ++
          wasmLocalGet 6 ++ wasmLoad 40 ++ wasmConst 1 ++ #[0x46, 0x04, 0x7F] ++
            wasmConst 1 ++ #[0x05] ++ wasmConst 20 ++ wasmLoad 0 ++ #[0x0B] ++
          #[0x6A] ++ wasmLocalSet 12 ++
          -- clamp(sum): (sum > 0) - (sum < 0) != 0 => fail
          wasmLocalGet 12 ++ wasmConst 0 ++ #[0x4A] ++
          wasmLocalGet 12 ++ wasmConst 0 ++ #[0x48, 0x6B] ++
          #[0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
          -- if combExp != 99: check clamp(load(0) + load(16)) == combExp
          wasmLocalGet 11 ++ wasmConst 99 ++ #[0x47, 0x04, 0x40] ++
            wasmConst 0 ++ wasmLoad 0 ++ wasmConst 16 ++ wasmLoad 0 ++ #[0x6A] ++ wasmLocalSet 13 ++
            wasmLocalGet 13 ++ wasmConst 0 ++ #[0x4A] ++
            wasmLocalGet 13 ++ wasmConst 0 ++ #[0x48, 0x6B] ++
            wasmLocalGet 11 ++ #[0x47, 0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
          #[0x0B] ++
        #[0x0B] ++
      #[0x0B] ++
      wasmLocalGet 1 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 1 ++
      #[0x0C, 0x00, 0x0B, 0x0B] ++
    wasmConst 1
  wasmBody 13 code

private def wasmFuncStepOrbit (orbitTableBase orbitCount : Nat) : Array UInt8 :=
  -- params: 0=orbitIdx, 1=steps; locals: 2=hdr, 3=numLeaves, 4=specPtr, 5=rowsPtr, 6=i
  let code : Array UInt8 :=
    -- if orbitIdx < 0 || orbitIdx >= orbitCount return -1
    wasmLocalGet 0 ++ wasmConst 0 ++ #[0x48, 0x04, 0x40] ++ wasmConst (-1) ++ #[0x0F, 0x0B] ++
    wasmLocalGet 0 ++ wasmConst orbitCount ++ #[0x4E, 0x04, 0x40] ++ wasmConst (-1) ++ #[0x0F, 0x0B] ++
    wasmConst orbitTableBase ++ wasmLocalGet 0 ++ wasmConst 24 ++ #[0x6C, 0x6A] ++ wasmLocalTee 2 ++
    wasmLoad 0 ++ wasmLocalSet 3 ++
    wasmLocalGet 2 ++ wasmLoad 12 ++ wasmLocalSet 4 ++
    wasmLocalGet 2 ++ wasmLoad 16 ++ wasmLocalSet 5 ++
    wasmConst 0 ++ wasmLocalGet 5 ++ wasmLocalGet 3 ++ wasmConst 4 ++ #[0x6C] ++ wasmCall 1 ++
    #[0x02, 0x40, 0x03, 0x40] ++
      wasmLocalGet 6 ++ wasmLocalGet 1 ++ #[0x4E, 0x0D, 0x01] ++
      wasmConst 0 ++ wasmLocalGet 4 ++ wasmLocalGet 3 ++ wasmCall 3 ++
      wasmLocalGet 6 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 6 ++
      #[0x0C, 0x00, 0x0B, 0x0B] ++
    wasmLocalGet 3
  wasmBody 5 code

private def emitWasm (p : Program) : IO ByteArray := do
  for (owner, q, r) in p.ranks do
    p.checkRank owner q r
  let dataBase : Nat := 4096
  let orbitCount := p.orbits.size
  let orbitTableBytes := orbitCount * 24
  let mut payload : Array UInt8 := #[]
  let mut headers : Array (Array Int) := #[]
  for o in p.orbits do
    checkWitness p o
    let source ← preferredRows p o
    let parts ← components p o.owner "" (source.rows.map fun row => ("", row)) p.products.size
    let o := { o with labels := source.labels }
    let starts ← parts.mapM (opening p o)
    let specPtr := dataBase + orbitTableBytes + payload.size
    -- Emit leaf specs (10 i32s = 40 bytes per leaf)
    for part in parts do
      let fs := part.fields
      let mIdx := movingIndex fs
      let f := fs[mIdx]!
      let isSingleton := (lookup p.axes f.owner).any (·.size == 1)
      let cRot := canRotate p fs
      let vis ← if isSingleton then pure #[0, 0, 0, 0] else projectionInts p f.owner
      let sec ← if cRot then projectionInts p fs[1]!.owner else pure #[0, 0, 0, 0]
      payload := pushI32LE payload (if isSingleton then 2 else Int.ofNat mIdx)
      payload := pushI32LE payload (if cRot then 1 else 0)
      for v in vis do payload := pushI32LE payload v
      for v in sec do payload := pushI32LE payload v
    -- Emit expected rows (4 i32s = 16 bytes per leaf per row)
    let rowsPtr := dataBase + orbitTableBytes + payload.size
    let rows := if o.halts.isEmpty then o.rows.push o.rows[0]! else o.rows
    let mut phases : Array Expr := #[]
    for row in rows, i in [:rows.size] do
      let index := i % o.rows.size
      let label := lookup o.labels index
      if o.coupled && !o.labels.isEmpty then
        if let some name := label then
          unless Kernel.isDefEqGuarded p.env {} (mkConst name) row do
            throw <| IO.userError s!"state {name} does not match its trace"
      let mut next := #[]
      for part in parts, j in [:parts.size] do
        let (_, arg) := part.rows[index]!
        let fs := part.fields
        let key := if o.coupled then arg.consumeMData.constName? else label
        let entry := key.bind (lookup p.names)
        let fields := (entry.map (·.fields)).getD arg.consumeMData.getAppArgs
        unless fields.size == 2 && oscillator p fs do throw <| IO.userError "invalid oscillator"
        let axis := movingIndex fs
        let direction := if axis == 1 then mkConst ``N.positive else fields[1]!
        let (start, offset) := starts[j]!
        let mut phase := fields[axis]!
        if i != 0 then phase := phases[j]!
        else if let some first := start then phase := first
        else if let some e := entry then phase := e.phase
        else if o.counter && axis == 1 then phase := Sugarizer.counterTurnaroundPhase phase
        else if (lookup p.axes fs[axis]!.owner).any (·.size != 4) then
          phase := mkApp (mkConst ``N.initialPhase) phase
        next := next.push (if offset != 0 then mkApp (mkConst ``N.quarterTurn) phase
          else mkApp2 (mkConst ``N.tick) direction phase)
        if let some name := key then
          let some e := entry | throw <| IO.userError s!"unknown state {name}"
          unless Kernel.isDefEqGuarded p.env {} phase e.phase do
            throw <| IO.userError s!"phase mismatch for {name}"
          let value := mkAppN (mkConst (part.owner ++ `mk)) fields
          unless Kernel.isDefEqGuarded p.env {} (mkConst name) arg &&
              Kernel.isDefEqGuarded p.env {} arg value do
            throw <| IO.userError s!"state {name} does not match its trace"
        let v0 ← selectorInt p fs[0]!.owner fields[0]!
        let v1 ← selectorInt p fs[1]!.owner fields[1]!
        let ph ← phaseIndex p.env phase
        payload := pushI32LE payload v0
        payload := pushI32LE payload v1
        payload := pushI32LE payload (Int.ofNat ph)
        payload := pushI32LE payload (Int.ofNat offset)
      phases := next
    let isHalt : Int :=
      if o.halts.isEmpty then 0
      else if o.halts.any (·.isAppOf ``N.combine) then 2
      else 1
    let mut combExp : Int := 99
    if isHalt == 2 then
      if let some obs := o.observation then
        let axis := parts[0]!.fields[0]!.owner
        if (lookup p.axes axis).any (·.size == 3) then
          combExp ← selectorInt p axis obs.consumeMData.getAppArgs[0]!
    headers := headers.push #[Int.ofNat parts.size, Int.ofNat rows.size, isHalt,
      Int.ofNat specPtr, Int.ofNat rowsPtr, combExp]
  let mut dataBytes : Array UInt8 := #[]
  for h in headers do
    for v in h do dataBytes := pushI32LE dataBytes v
  dataBytes := dataBytes ++ payload
  -- Types:
  -- 0: (i32, i32) -> ()
  -- 1: (i32, i32, i32) -> ()
  -- 2: (i32, i32, i32) -> (i32)
  -- 3: (i32) -> (i32)
  -- 4: (i32, i32) -> (i32)
  -- 5: () -> (i32)
  let typeSec := wasmSection 1 <| wasmVec #[
    #[0x60, 0x02, 0x7F, 0x7F, 0x00],
    #[0x60, 0x03, 0x7F, 0x7F, 0x7F, 0x00],
    #[0x60, 0x03, 0x7F, 0x7F, 0x7F, 0x01, 0x7F],
    #[0x60, 0x01, 0x7F, 0x01, 0x7F],
    #[0x60, 0x02, 0x7F, 0x7F, 0x01, 0x7F],
    #[0x60, 0x00, 0x01, 0x7F]
  ]
  let mut funcTypes : Array (Array UInt8) := #[#[0], #[1], #[2], #[1], #[3], #[4], #[5]]
  let mut bodies : Array (Array UInt8) := #[
    wasmFuncLeafStep,
    wasmFuncMemCopy,
    wasmFuncMemEq,
    wasmFuncStepAll,
    wasmFuncVerify dataBase orbitCount,
    wasmFuncStepOrbit dataBase orbitCount,
    wasmBody 0 (wasmConst orbitCount)
  ]
  let mut exports : Array (Array UInt8) := #[
    wasmStr "memory" ++ #[0x02, 0x00],
    wasmStr "n_verify" ++ #[0x00] ++ uleb128 4,
    wasmStr "n_step_orbit" ++ #[0x00] ++ uleb128 5,
    wasmStr "n_orbit_count" ++ #[0x00] ++ uleb128 6
  ]
  let mut nextFunc := 7
  for (owner, q, r) in p.ranks do
    funcTypes := funcTypes.push #[5] |>.push #[5]
    bodies := bodies.push (wasmBody 0 (wasmConst q)) |>.push (wasmBody 0 (wasmConst r))
    exports := exports.push (wasmStr s!"{ctype owner}_rank_q" ++ #[0x00] ++ uleb128 nextFunc)
    exports := exports.push (wasmStr s!"{ctype owner}_rank_p" ++ #[0x00] ++ uleb128 (nextFunc + 1))
    nextFunc := nextFunc + 2
  let funcSec := wasmSection 3 (wasmVec funcTypes)
  let totalBytes := dataBase + dataBytes.size
  let pages := max 1 ((totalBytes + 65535) / 65536)
  let memSec := wasmSection 5 (wasmVec #[#[0x00] ++ uleb128 pages])
  let exportSec := wasmSection 7 (wasmVec exports)
  let codeSec := wasmSection 10 (wasmVec bodies)
  let dataSeg := #[0x00] ++ wasmConst dataBase ++ #[0x0B] ++ uleb128 dataBytes.size ++ dataBytes
  let dataSec := wasmSection 11 (wasmVec #[dataSeg])
  let magic : Array UInt8 := #[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  return ByteArray.mk (magic ++ typeSec ++ funcSec ++ memSec ++ exportSec ++ codeSec ++ dataSec)

/-! ## OpenQASM 3.0 Quantum Circuit (`.qasm`, AWS Braket / IBM Quantum) Backend -/

private def qasmPrep (q : Nat) (isStatic : Bool) (ph : Nat) : String :=
  if isStatic then s!"h q[{q}];\n"
  else match ph % 4 with
  | 0 => ""
  | 1 => s!"rx(pi/2) q[{q}];\n"
  | 2 => s!"rx(pi) q[{q}];\n"
  | _ => s!"rx(-pi/2) q[{q}];\n"

private def qasmUnprep (q : Nat) (isStatic : Bool) (ph : Nat) : String :=
  if isStatic then s!"h q[{q}];\n"
  else match ph % 4 with
  | 0 => ""
  | 1 => s!"rx(-pi/2) q[{q}];\n"
  | 2 => s!"rx(-pi) q[{q}];\n"
  | _ => s!"rx(pi/2) q[{q}];\n"

private def emitQasm (p : Program) : IO String := do
  for (owner, q, r) in p.ranks do
    p.checkRank owner q r
  let mut qIdx : Nat := 0
  let mut comments := ""
  let mut prep := ""
  let mut ticks := #["", "", "", ""]
  let mut unprep := ""
  for o in p.orbits, oi in [:p.orbits.size] do
    checkWitness p o
    let source ← preferredRows p o
    let parts ← components p o.owner "" (source.rows.map fun row => ("", row)) p.products.size
    let o := { o with labels := source.labels }
    let starts ← parts.mapM (opening p o)
    let isStatic := !o.halts.isEmpty && !o.halts.any (·.isAppOf ``N.combine)
    for part in parts, j in [:parts.size] do
      let (_, arg) := part.rows[0]!
      let fs := part.fields
      let label := lookup o.labels 0
      let key := if o.coupled then arg.consumeMData.constName? else label
      let entry := key.bind (lookup p.names)
      let fields := (entry.map (·.fields)).getD arg.consumeMData.getAppArgs
      unless fields.size == 2 && oscillator p fs do throw <| IO.userError "invalid oscillator"
      let axis := movingIndex fs
      let (start, offset) := starts[j]!
      let mut phase := fields[axis]!
      if let some first := start then phase := first
      else if let some e := entry then phase := e.phase
      else if o.counter && axis == 1 then phase := Sugarizer.counterTurnaroundPhase phase
      else if (lookup p.axes fs[axis]!.owner).any (·.size != 4) then
        phase := mkApp (mkConst ``N.initialPhase) phase
      let ph ← phaseIndex p.env phase
      let dirVal ← if offset != 0 || axis == 1 then pure (1 : Int) else selectorInt p fs[1]!.owner fields[1]!
      let gate := if dirVal < 0 then "rx(-pi/2)" else "rx(pi/2)"
      let modeTag := if isStatic then "static |+>" else if dirVal < 0 then s!"bwd phase={ph}" else s!"fwd phase={ph}"
      comments := comments ++ s!"// q[{qIdx}]: {display o.owner} orbit {oi} leaf {j} ({modeTag})\n"
      prep := prep ++ qasmPrep qIdx isStatic ph
      for t in [:4] do
        ticks := ticks.set! t (ticks[t]! ++ s!"{gate} q[{qIdx}];\n")
      unprep := unprep ++ qasmUnprep qIdx isStatic ph
      qIdx := qIdx + 1
  if qIdx == 0 then
    return "// Generated by nCompile (--target qasm) from kernel-checked N declarations.\nOPENQASM 3.0;\n"
  let mut out := "// Generated by nCompile (--target qasm) from kernel-checked N declarations.\n"
  out := out ++ "OPENQASM 3.0;\n"
  out := out ++ comments
  out := out ++ s!"qubit[{qIdx}] q;\n"
  out := out ++ s!"bit[{qIdx}] c;\n\n"
  if !prep.isEmpty then
    out := out ++ "// Prepare verified initial N phases\n" ++ prep ++ "\n"
  for t in [:4] do
    out := out ++ s!"// Tick {t + 1} (quarter-turn U^4 = I)\n" ++ ticks[t]! ++ "\n"
  if !unprep.isEmpty then
    out := out ++ "// Uncompute initial phases (ideal closure => all-zero measurement)\n" ++ unprep ++ "\n"
  out := out ++ "c = measure q;\n"
  return out

/-! ## WebGPU Compute Shader (`.wgsl`, WGSL 1.0) Backend -/

private def wgslIntList (xs : Array Int) : String :=
  String.intercalate ", " (xs.toList.map fun v => s!"{v}")

private def wgslRenderDecls : String := lines [
  "const N_MAX_NODES: u32 = 128u;",
  "",
  "struct RenderParams {",
  "  resolution: vec2<f32>,",
  "  yaw: f32,",
  "  pitch: f32,",
  "  zoom: f32,",
  "  tick: u32,",
  "  gauge: u32,",
  "  time_mode: u32,",
  "  bg_r: f32,",
  "  bg_g: f32,",
  "  bg_b: f32,",
  "  _pad: f32,",
  "};",
  "",
  "struct NNode {",
  "  pos_r: vec4<f32>,",
  "  col_m: vec4<f32>,",
  "};",
  "",
  "struct NScene {",
  "  node_count: u32,",
  "  smooth_k: f32,",
  "  _pad0: u32,",
  "  _pad1: u32,",
  "  nodes: array<NNode, 128>,",
  "};",
  "",
  "struct NVSOut {",
  "  @builtin(position) pos: vec4<f32>,",
  "  @location(0) uv: vec2<f32>,",
  "};"]

private def wgslRenderEntryPoints : String := lines [
  "fn n_smin_blend(d1: f32, c1: vec3<f32>, d2: f32, c2: vec3<f32>, k: f32) -> vec4<f32> {",
  "  if (k <= 0.0001) {",
  "    if (d1 < d2) { return vec4<f32>(c1, d1); }",
  "    return vec4<f32>(c2, d2);",
  "  }",
  "  let h = clamp(0.5 + 0.5 * (d2 - d1) / k, 0.0, 1.0);",
  "  let d = mix(d2, d1, h) - k * h * (1.0 - h);",
  "  let c = mix(c2, c1, h);",
  "  return vec4<f32>(c, d);",
  "}",
  "",
  "fn n_map_field(p: vec3<f32>) -> vec4<f32> {",
  "  let count = min(scene_in.node_count, N_MAX_NODES);",
  "  var best_d: f32 = 1e6;",
  "  var best_c: vec3<f32> = vec3<f32>(0.75, 0.75, 0.78);",
  "  let k = scene_in.smooth_k;",
  "  for (var i: u32 = 0u; i < count; i = i + 1u) {",
  "    let nd = scene_in.nodes[i];",
  "    let d = length(p - nd.pos_r.xyz) - nd.pos_r.w;",
  "    if (i == 0u) {",
  "      best_d = d;",
  "      best_c = nd.col_m.xyz;",
  "    } else {",
  "      let blended = n_smin_blend(best_d, best_c, d, nd.col_m.xyz, k);",
  "      best_c = blended.xyz;",
  "      best_d = blended.w;",
  "    }",
  "  }",
  "  return vec4<f32>(best_c, best_d);",
  "}",
  "",
  "fn n_calc_normal(p: vec3<f32>) -> vec3<f32> {",
  "  let e = vec2<f32>(0.0012, -0.0012);",
  "  return normalize(",
  "    e.xyy * n_map_field(p + e.xyy).w +",
  "    e.yyx * n_map_field(p + e.yyx).w +",
  "    e.yxy * n_map_field(p + e.yxy).w +",
  "    e.xxx * n_map_field(p + e.xxx).w",
  "  );",
  "}",
  "",
  "@vertex",
  "fn n_vs(@builtin(vertex_index) vid: u32) -> NVSOut {",
  "  var pts = array<vec2<f32>, 3>(",
  "    vec2<f32>(-1.0, -1.0),",
  "    vec2<f32>( 3.0, -1.0),",
  "    vec2<f32>(-1.0,  3.0)",
  "  );",
  "  var vs_out: NVSOut;",
  "  let pt = pts[vid];",
  "  vs_out.pos = vec4<f32>(pt, 0.0, 1.0);",
  "  vs_out.uv = pt;",
  "  return vs_out;",
  "}",
  "",
  "@fragment",
  "fn n_fs(vs_in: NVSOut) -> @location(0) vec4<f32> {",
  "  let aspect = rparams.resolution.x / max(rparams.resolution.y, 1.0);",
  "  let p = vec2<f32>(vs_in.uv.x * aspect, vs_in.uv.y);",
  "  let cy = cos(rparams.yaw);",
  "  let sy = sin(rparams.yaw);",
  "  let cp = cos(rparams.pitch);",
  "  let sp = sin(rparams.pitch);",
  "  let ro = vec3<f32>(sy * cp, sp, cy * cp) * rparams.zoom;",
  "  let ww = normalize(-ro);",
  "  let raw_uu = cross(ww, vec3<f32>(0.0, 1.0, 0.0));",
  "  let uu = raw_uu / max(length(raw_uu), 1e-5);",
  "  let vv = cross(uu, ww);",
  "  let rd = normalize(p.x * uu + p.y * vv + 1.85 * ww);",
  "  let bg = vec3<f32>(rparams.bg_r, rparams.bg_g, rparams.bg_b);",
  "  if (scene_in.node_count == 0u) {",
  "    return vec4<f32>(bg, 1.0);",
  "  }",
  "  var t: f32 = 0.0;",
  "  var hit: bool = false;",
  "  var hit_col = vec3<f32>(0.8);",
  "  for (var i: u32 = 0u; i < 68u; i = i + 1u) {",
  "    let h = n_map_field(ro + rd * t);",
  "    if (h.w < 0.001) {",
  "      hit = true;",
  "      hit_col = h.xyz;",
  "      break;",
  "    }",
  "    t = t + h.w;",
  "    if (t > 16.0) { break; }",
  "  }",
  "  if (!hit) {",
  "    return vec4<f32>(bg, 1.0);",
  "  }",
  "  let pos = ro + rd * t;",
  "  let n = n_calc_normal(pos);",
  "  let key_dir = normalize(vec3<f32>(0.75, 0.95, 0.85));",
  "  let fill_dir = normalize(vec3<f32>(-0.8, -0.35, -0.45));",
  "  let diff = max(dot(n, key_dir), 0.0);",
  "  let fill = max(dot(n, fill_dir), 0.0) * 0.25;",
  "  let spec = pow(max(dot(n, normalize(key_dir - rd)), 0.0), 42.0);",
  "  let fres = pow(1.0 - max(dot(n, -rd), 0.0), 3.0);",
  "  var col = hit_col * (0.22 + 0.78 * diff + fill) + vec3<f32>(0.32 * spec) + mix(hit_col, vec3<f32>(1.0), 0.5) * fres * 0.18;",
  "  col = max(col, vec3<f32>(0.0));",
  "  col = pow(col / (col + vec3<f32>(1.0)), vec3<f32>(1.0 / 2.2));",
  "  return vec4<f32>(col, 1.0);",
  "}"]

private def emitWgsl (p : Program) : IO String := do
  let mut rankConsts := ""
  for (owner, q, r) in p.ranks do
    p.checkRank owner q r
    rankConsts := rankConsts ++ s!"const {ctype owner}_rank_q: u32 = {q}u;\n"
    rankConsts := rankConsts ++ s!"const {ctype owner}_rank_p: u32 = {r}u;\n"
  let mut metas : Array String := #[]
  let mut specs : Array Int := #[]
  let mut rowsData : Array Int := #[]
  let mut maxLeaves : Nat := 1
  let mut totalLeaves : Nat := 0
  for o in p.orbits do
    checkWitness p o
    let source ← preferredRows p o
    let parts ← components p o.owner "" (source.rows.map fun row => ("", row)) p.products.size
    let o := { o with labels := source.labels }
    let starts ← parts.mapM (opening p o)
    if parts.size > maxLeaves then maxLeaves := parts.size
    totalLeaves := totalLeaves + parts.size
    let specOff := specs.size
    for part in parts do
      let fs := part.fields
      let mIdx := movingIndex fs
      let f := fs[mIdx]!
      let isSingleton := (lookup p.axes f.owner).any (·.size == 1)
      let cRot := canRotate p fs
      let vis ← if isSingleton then pure #[0, 0, 0, 0] else projectionInts p f.owner
      let sec ← if cRot then projectionInts p fs[1]!.owner else pure #[0, 0, 0, 0]
      specs := specs.push (if isSingleton then 2 else Int.ofNat mIdx)
      specs := specs.push (if cRot then 1 else 0)
      for v in vis do specs := specs.push v
      for v in sec do specs := specs.push v
    let rowsOff := rowsData.size
    let rows := if o.halts.isEmpty then o.rows.push o.rows[0]! else o.rows
    let mut phases : Array Expr := #[]
    for row in rows, i in [:rows.size] do
      let index := i % o.rows.size
      let label := lookup o.labels index
      if o.coupled && !o.labels.isEmpty then
        if let some name := label then
          unless Kernel.isDefEqGuarded p.env {} (mkConst name) row do
            throw <| IO.userError s!"state {name} does not match its trace"
      let mut next := #[]
      for part in parts, j in [:parts.size] do
        let (_, arg) := part.rows[index]!
        let fs := part.fields
        let key := if o.coupled then arg.consumeMData.constName? else label
        let entry := key.bind (lookup p.names)
        let fields := (entry.map (·.fields)).getD arg.consumeMData.getAppArgs
        unless fields.size == 2 && oscillator p fs do throw <| IO.userError "invalid oscillator"
        let axis := movingIndex fs
        let direction := if axis == 1 then mkConst ``N.positive else fields[1]!
        let (start, offset) := starts[j]!
        let mut phase := fields[axis]!
        if i != 0 then phase := phases[j]!
        else if let some first := start then phase := first
        else if let some e := entry then phase := e.phase
        else if o.counter && axis == 1 then phase := Sugarizer.counterTurnaroundPhase phase
        else if (lookup p.axes fs[axis]!.owner).any (·.size != 4) then
          phase := mkApp (mkConst ``N.initialPhase) phase
        next := next.push (if offset != 0 then mkApp (mkConst ``N.quarterTurn) phase
          else mkApp2 (mkConst ``N.tick) direction phase)
        if let some name := key then
          let some e := entry | throw <| IO.userError s!"unknown state {name}"
          unless Kernel.isDefEqGuarded p.env {} phase e.phase do
            throw <| IO.userError s!"phase mismatch for {name}"
          let value := mkAppN (mkConst (part.owner ++ `mk)) fields
          unless Kernel.isDefEqGuarded p.env {} (mkConst name) arg &&
              Kernel.isDefEqGuarded p.env {} arg value do
            throw <| IO.userError s!"state {name} does not match its trace"
        let v0 ← selectorInt p fs[0]!.owner fields[0]!
        let v1 ← selectorInt p fs[1]!.owner fields[1]!
        let ph ← phaseIndex p.env phase
        rowsData := rowsData.push v0 |>.push v1 |>.push (Int.ofNat ph) |>.push (Int.ofNat offset)
      phases := next
    let isHalt : Nat :=
      if o.halts.isEmpty then 0
      else if o.halts.any (·.isAppOf ``N.combine) then 2
      else 1
    let mut combExp : Int := 99
    if isHalt == 2 then
      if let some obs := o.observation then
        let axis := parts[0]!.fields[0]!.owner
        if (lookup p.axes axis).any (·.size == 3) then
          combExp ← selectorInt p axis obs.consumeMData.getAppArgs[0]!
    metas := metas.push
      s!"  OrbitMeta({parts.size}u, {rows.size}u, {isHalt}u, {specOff}u, {rowsOff}u, {combExp})"
  let orbitCount := metas.size
  let maxInts := maxLeaves * 4
  let hasCombine := p.orbits.any (fun o => o.halts.any (·.isAppOf ``N.combine))
  let combineBlock :=
    if !hasCombine then ""
    else lines [
      "  if (om.is_halt == 2u) {",
      "    var dir_a: i32 = 1;",
      "    if (N_SPECS[om.spec_off] == 0) { dir_a = cur[1]; }",
      "    var dir_b: i32 = 1;",
      "    if (N_SPECS[om.spec_off + 10u] == 0) { dir_b = cur[5]; }",
      "    if (n_combine(dir_a, dir_b) != 0) { return false; }",
      "    if (om.comb_exp != 99) {",
      "      if (n_combine(cur[0], cur[4]) != om.comb_exp) { return false; }",
      "    }",
      "    return true;",
      "  }"]
  if orbitCount == 0 then
    return lines [
      "// Generated by nCompile (--target wgsl) from kernel-checked N declarations.",
      rankConsts ++ "const N_ORBIT_COUNT: u32 = 0u;",
      "const N_MAX_LEAVES: u32 = 1u;",
      "const N_MAX_INTS: u32 = 4u;",
      "const N_TOTAL_LEAVES: u32 = 0u;",
      wgslRenderDecls ++ "struct Params { cycles: u32, count: u32 };",
      "@group(0) @binding(0) var<storage, read_write> results: array<u32>;",
      "@group(0) @binding(1) var<uniform> params: Params;",
      "@group(0) @binding(2) var<storage, read_write> states: array<i32>;",
      "@group(0) @binding(3) var<uniform> rparams: RenderParams;",
      "@group(0) @binding(4) var<storage, read_write> scene_out: NScene;",
      "@group(0) @binding(5) var<storage, read> scene_in: NScene;",
      "",
      "@compute @workgroup_size(64)",
      "fn n_verify(@builtin(global_invocation_id) gid: vec3<u32>) {",
      "  if (gid.x >= params.count) { return; }",
      "  results[gid.x] = 1u;",
      "}",
      "",
      "@compute @workgroup_size(64)",
      "fn n_step_batch(@builtin(global_invocation_id) gid: vec3<u32>) {",
      "  if (gid.x >= params.count) { return; }",
      "  states[gid.x] = 0;",
      "}",
      "",
      "@compute @workgroup_size(64)",
      "fn n_project_frame(@builtin(global_invocation_id) gid: vec3<u32>) {",
      "  if (gid.x != 0u) { return; }",
      "  let _tick = rparams.tick;",
      "  scene_out.node_count = 0u;",
      "  scene_out.smooth_k = 0.0;",
      "}",
      ""] ++ wgslRenderEntryPoints
  return lines [
    "// Generated by nCompile (--target wgsl) from kernel-checked N declarations.",
    rankConsts ++ s!"const N_ORBIT_COUNT: u32 = {orbitCount}u;",
    s!"const N_MAX_LEAVES: u32 = {maxLeaves}u;",
    s!"const N_MAX_INTS: u32 = {maxInts}u;",
    s!"const N_TOTAL_LEAVES: u32 = {totalLeaves}u;",
    wgslRenderDecls ++ "struct Params { cycles: u32, count: u32 };",
    "struct OrbitMeta {",
    "  leaf_count: u32,",
    "  row_count: u32,",
    "  is_halt: u32,",
    "  spec_off: u32,",
    "  rows_off: u32,",
    "  comb_exp: i32,",
    "};",
    "",
    "@group(0) @binding(0) var<storage, read_write> results: array<u32>;",
    "@group(0) @binding(1) var<uniform> params: Params;",
    "@group(0) @binding(2) var<storage, read_write> states: array<i32>;",
    "@group(0) @binding(3) var<uniform> rparams: RenderParams;",
    "@group(0) @binding(4) var<storage, read_write> scene_out: NScene;",
    "@group(0) @binding(5) var<storage, read> scene_in: NScene;",
    "",
    s!"var<private> N_ORBITS: array<OrbitMeta, {orbitCount}> = array<OrbitMeta, {orbitCount}>(",
    String.intercalate ",\n" metas.toList,
    ");",
    s!"var<private> N_SPECS: array<i32, {specs.size}> = array<i32, {specs.size}>({wgslIntList specs});",
    s!"var<private> N_ROWS: array<i32, {rowsData.size}> = array<i32, {rowsData.size}>({wgslIntList rowsData});",
    "",
    "fn n_combine(x: i32, y: i32) -> i32 {",
    "  let s = x + y;",
    "  if (s > 0) { return 1; }",
    "  if (s < 0) { return -1; }",
    "  return 0;",
    "}",
    "",
    s!"fn n_step_leaf(cur: ptr<function, array<i32, {maxInts}>>, leaf_off: u32, spec_off: u32) " ++ "{",
    "  let m_idx = N_SPECS[spec_off];",
    "  if (m_idx == 2) { return; }",
    "  let c_rot = N_SPECS[spec_off + 1u];",
    "  var dir: i32 = 1;",
    "  if (m_idx == 0) {",
    "    if (c_rot != 0 && (*cur)[leaf_off + 3u] != 0) {",
    "      dir = 1;",
    "    } else {",
    "      dir = (*cur)[leaf_off + 1u];",
    "    }",
    "  }",
    "  let next_phase = ((*cur)[leaf_off + 2u] + 4 + dir) % 4;",
    "  (*cur)[leaf_off + 2u] = next_phase;",
    "  (*cur)[leaf_off + u32(m_idx)] = N_SPECS[spec_off + 2u + u32(next_phase)];",
    "  if (c_rot != 0 && (*cur)[leaf_off + 3u] != 0) {",
    "    let sec_idx = (next_phase + (*cur)[leaf_off + 3u]) % 4;",
    "    (*cur)[leaf_off + 1u] = N_SPECS[spec_off + 6u + u32(sec_idx)];",
    "  }",
    "}",
    "",
    s!"fn n_step_all(cur: ptr<function, array<i32, {maxInts}>>, spec_off: u32, leaf_count: u32) " ++ "{",
    "  for (var j: u32 = 0u; j < leaf_count; j = j + 1u) {",
    "    n_step_leaf(cur, j * 4u, spec_off + j * 10u);",
    "  }",
    "}",
    "",
    s!"fn n_row_eq(cur: ptr<function, array<i32, {maxInts}>>, row_off: u32, n_ints: u32) -> bool " ++ "{",
    "  for (var k: u32 = 0u; k < n_ints; k = k + 1u) {",
    "    if ((*cur)[k] != N_ROWS[row_off + k]) { return false; }",
    "  }",
    "  return true;",
    "}",
    "",
    "fn n_verify_orbit(oi: u32, cycles: u32) -> bool {",
    "  let om = N_ORBITS[oi];",
    "  let n_ints = om.leaf_count * 4u;",
    s!"  var cur: array<i32, {maxInts}>;",
    "  for (var k: u32 = 0u; k < n_ints; k = k + 1u) {",
    "    cur[k] = N_ROWS[om.rows_off + k];",
    "  }",
    "  if (om.is_halt == 0u) {",
    "    for (var c: u32 = 0u; c < cycles; c = c + 1u) {",
    "      for (var r: u32 = 0u; r < om.row_count; r = r + 1u) {",
    "        if (r != 0u) { n_step_all(&cur, om.spec_off, om.leaf_count); }",
    "        if (!n_row_eq(&cur, om.rows_off + r * n_ints, n_ints)) { return false; }",
    "      }",
    "    }",
    "    return n_row_eq(&cur, om.rows_off, n_ints);",
    "  }",
    "  for (var r: u32 = 0u; r < om.row_count; r = r + 1u) {",
    "    if (r != 0u) { n_step_all(&cur, om.spec_off, om.leaf_count); }",
    "    if (!n_row_eq(&cur, om.rows_off + r * n_ints, n_ints)) { return false; }",
    "  }",
    combineBlock ++ "  for (var j: u32 = 0u; j < om.leaf_count; j = j + 1u) {",
    "    if (cur[j * 4u + 1u] != 0) { return false; }",
    "  }",
    s!"  var after_step: array<i32, {maxInts}> = cur;",
    "  n_step_all(&after_step, om.spec_off, om.leaf_count);",
    "  for (var k: u32 = 0u; k < n_ints; k = k + 1u) {",
    "    if (after_step[k] != cur[k]) { return false; }",
    "  }",
    "  return true;",
    "}",
    "",
    "@compute @workgroup_size(64)",
    "fn n_verify(@builtin(global_invocation_id) gid: vec3<u32>) {",
    "  if (gid.x >= params.count) { return; }",
    "  let ok = n_verify_orbit(gid.x % N_ORBIT_COUNT, params.cycles);",
    "  if (ok) { results[gid.x] = 1u; } else { results[gid.x] = 0u; }",
    "}",
    "",
    "@compute @workgroup_size(64)",
    "fn n_step_batch(@builtin(global_invocation_id) gid: vec3<u32>) {",
    "  if (gid.x >= params.count) { return; }",
    "  let om = N_ORBITS[gid.x % N_ORBIT_COUNT];",
    "  let n_ints = om.leaf_count * 4u;",
    s!"  var cur: array<i32, {maxInts}>;",
    "  for (var k: u32 = 0u; k < n_ints; k = k + 1u) {",
    "    cur[k] = N_ROWS[om.rows_off + k];",
    "  }",
    "  for (var s: u32 = 0u; s < params.cycles; s = s + 1u) {",
    "    n_step_all(&cur, om.spec_off, om.leaf_count);",
    "  }",
    "  let dst = gid.x * N_MAX_INTS;",
    "  for (var k: u32 = 0u; k < n_ints; k = k + 1u) {",
    "    states[dst + k] = cur[k];",
    "  }",
    "}",
    "",
    "fn n_palette(time_mode: u32, idx: u32) -> vec3<f32> {",
    "  let c = idx % 3u;",
    "  if (time_mode == 2u) {",
    "    switch (c) {",
    "      case 0u: { return vec3<f32>(0.12, 0.80, 0.88); }",
    "      case 1u: { return vec3<f32>(0.88, 0.24, 0.74); }",
    "      default: { return vec3<f32>(0.94, 0.78, 0.16); }",
    "    }",
    "  }",
    "  switch (c) {",
    "    case 0u: { return vec3<f32>(0.92, 0.24, 0.24); }",
    "    case 1u: { return vec3<f32>(0.16, 0.78, 0.36); }",
    "    default: { return vec3<f32>(0.20, 0.48, 0.96); }",
    "  }",
    "}",
    "",
    "fn n_in_frustum(pos: vec3<f32>, r: f32, ro: vec3<f32>, ww: vec3<f32>, uu: vec3<f32>, vv: vec3<f32>, aspect: f32) -> bool {",
    "  let d = pos - ro;",
    "  let depth = dot(d, ww);",
    "  if (depth < -r || depth > 16.0 + r) { return false; }",
    "  let px = abs(dot(d, uu));",
    "  let py = abs(dot(d, vv));",
    "  let max_y = (depth + r) / 1.85 + r * 1.4;",
    "  let max_x = max_y * max(aspect, 1.0);",
    "  return px <= max_x && py <= max_y;",
    "}",
    "",
    "fn n_orbit_is_static(oi: u32) -> bool {",
    "  let om = N_ORBITS[oi];",
    "  let n_ints = om.leaf_count * 4u;",
    s!"  var cur: array<i32, {maxInts}>;",
    "  for (var k: u32 = 0u; k < n_ints; k = k + 1u) {",
    "    cur[k] = N_ROWS[om.rows_off + k];",
    "  }",
    s!"  var nxt: array<i32, {maxInts}> = cur;",
    "  n_step_all(&nxt, om.spec_off, om.leaf_count);",
    "  for (var k: u32 = 0u; k < n_ints; k = k + 1u) {",
    "    if (cur[k] != nxt[k]) { return false; }",
    "  }",
    "  return true;",
    "}",
    "",
    "@compute @workgroup_size(64)",
    "fn n_project_frame(@builtin(global_invocation_id) gid: vec3<u32>) {",
    "  if (gid.x != 0u) { return; }",
    "  let tick = rparams.tick % 4u;",
    "  let aspect = rparams.resolution.x / max(rparams.resolution.y, 1.0);",
    "  let cy = cos(rparams.yaw);",
    "  let sy = sin(rparams.yaw);",
    "  let cp = cos(rparams.pitch);",
    "  let sp = sin(rparams.pitch);",
    "  let ro = vec3<f32>(sy * cp, sp, cy * cp) * rparams.zoom;",
    "  let ww = normalize(-ro);",
    "  let raw_uu = cross(ww, vec3<f32>(0.0, 1.0, 0.0));",
    "  let uu = raw_uu / max(length(raw_uu), 1e-5);",
    "  let vv = cross(uu, ww);",
    "  var mov_count: u32 = 0u;",
    "  var stat_count: u32 = 0u;",
    "  for (var oi: u32 = 0u; oi < N_ORBIT_COUNT; oi = oi + 1u) {",
    "    if (n_orbit_is_static(oi)) { stat_count = stat_count + 1u; }",
    "    else { mov_count = mov_count + 1u; }",
    "  }",
    "  var scale: f32 = 0.44;",
    "  if (N_TOTAL_LEAVES <= 4u) { scale = 1.0; }",
    "  else if (N_TOTAL_LEAVES <= 16u) { scale = 0.72; }",
    "  else if (N_TOTAL_LEAVES <= 36u) { scale = 0.56; }",
    "  let coarse_mode = rparams.zoom > 5.8 && N_TOTAL_LEAVES > 4u;",
    "  let fine_subdivide = rparams.zoom < 2.9 && N_TOTAL_LEAVES <= 12u;",
    "  let frozen = rparams.time_mode == 1u;",
    "  let tau: f32 = 6.28318530718;",
    "  var idx: u32 = 0u;",
    "  var mov_idx: u32 = 0u;",
    "  var stat_idx: u32 = 0u;",
    "  for (var oi: u32 = 0u; oi < N_ORBIT_COUNT && idx < N_MAX_NODES; oi = oi + 1u) {",
    "    let om = N_ORBITS[oi];",
    "    let n_ints = om.leaf_count * 4u;",
    s!"    var cur: array<i32, {maxInts}>;",
    "    for (var k: u32 = 0u; k < n_ints; k = k + 1u) {",
    "      cur[k] = N_ROWS[om.rows_off + k];",
    "    }",
    "    let is_stat = n_orbit_is_static(oi);",
    "    for (var s: u32 = 0u; s < tick; s = s + 1u) {",
    "      n_step_all(&cur, om.spec_off, om.leaf_count);",
    "    }",
    "    var cx: f32 = 0.0;",
    "    var cy0: f32 = 0.0;",
    "    var cz: f32 = 0.0;",
    "    if (is_stat) {",
    "      if (stat_count > 1u) {",
    "        let ang = (f32(stat_idx) / f32(stat_count)) * tau;",
    "        let r = 0.45 * scale;",
    "        cx = cos(ang) * r;",
    "        cz = sin(ang) * r;",
    "      }",
    "      stat_idx = stat_idx + 1u;",
    "    } else {",
    "      if (mov_count > 2u) {",
    "        let ang = (f32(mov_idx) / f32(mov_count)) * tau;",
    "        var ring_r: f32 = 1.55 * scale;",
    "        if (mov_count <= 6u) { ring_r = 1.15 * scale; }",
    "        cx = cos(ang) * ring_r;",
    "        cz = sin(ang) * ring_r;",
    "        cy0 = sin(ang * 2.0) * 0.25 * scale;",
    "      } else if (mov_count == 2u) {",
    "        if (mov_idx == 0u) { cz = 0.28 * scale; } else { cz = -0.28 * scale; }",
    "      }",
    "      mov_idx = mov_idx + 1u;",
    "    }",
    "    var orbit_radius: f32 = 0.46 * scale;",
    "    if (om.leaf_count == 1u) {",
    "      if (mov_count <= 2u) { orbit_radius = 1.05 * scale; }",
    "      else { orbit_radius = 0.48 * scale; }",
    "    }",
    "    var node_radius: f32 = 0.17;",
    "    if (is_stat) {",
    "      if (N_TOTAL_LEAVES <= 4u) { node_radius = 0.42; }",
    "      else { node_radius = 0.24; }",
    "    } else {",
    "      if (N_TOTAL_LEAVES <= 4u) { node_radius = 0.34; }",
    "      else if (N_TOTAL_LEAVES <= 16u) { node_radius = 0.24; }",
    "      else { node_radius = 0.17; }",
    "    }",
    "    if (om.leaf_count > 1u) { node_radius = node_radius * 0.85; }",
    "    if (coarse_mode && om.leaf_count > 1u) {",
    "      var sum_v0: f32 = 0.0;",
    "      var sum_v1: f32 = 0.0;",
    "      for (var j: u32 = 0u; j < om.leaf_count; j = j + 1u) {",
    "        sum_v0 = sum_v0 + f32(cur[j * 4u]);",
    "        sum_v1 = sum_v1 + f32(cur[j * 4u + 1u]);",
    "      }",
    "      var x = cx;",
    "      var y = cy0;",
    "      let z = cz;",
    "      if (!is_stat) {",
    "        x = cx + (sum_v0 / f32(om.leaf_count)) * orbit_radius;",
    "        y = cy0 + (sum_v1 / f32(om.leaf_count)) * orbit_radius;",
    "      }",
    "      let macro_r = node_radius * pow(f32(om.leaf_count), 0.33333334);",
    "      if (n_in_frustum(vec3<f32>(x, y, z), macro_r, ro, ww, uu, vv, aspect)) {",
    "        var col = vec3<f32>(0.68, 0.70, 0.74);",
    "        if (!frozen && !is_stat) {",
    "          var pol: u32 = 1u;",
    "          if (sum_v0 < 0.0) { pol = 2u; }",
    "          else if (sum_v0 > 0.0) { pol = 0u; }",
    "          col = n_palette(rparams.time_mode, rparams.gauge + pol);",
    "        }",
    "        scene_out.nodes[idx] = NNode(vec4<f32>(x, y, z, macro_r), vec4<f32>(col, f32(oi)));",
    "        idx = idx + 1u;",
    "      }",
    "      continue;",
    "    }",
    "    for (var j: u32 = 0u; j < om.leaf_count && idx < N_MAX_NODES; j = j + 1u) {",
    "      let off = j * 4u;",
    "      let v0 = cur[off];",
    "      let v1 = cur[off + 1u];",
    "      let ph = cur[off + 2u];",
    "      var x = cx;",
    "      var y = cy0;",
    "      var z = cz;",
    "      if (!is_stat) {",
    "        var ang: f32 = 0.0;",
    "        if (v0 == 0 && v1 == 0) {",
    "          ang = f32(ph) * 1.57079632679;",
    "        } else {",
    "          ang = atan2(f32(v1), f32(v0));",
    "        }",
    "        var leaf_spread: f32 = 0.0;",
    "        if (om.leaf_count > 1u) {",
    "          leaf_spread = (f32(j) - f32(om.leaf_count - 1u) * 0.5) * 0.34 * scale;",
    "        }",
    "        x = cx + cos(ang) * orbit_radius;",
    "        y = cy0 + sin(ang) * orbit_radius;",
    "        z = cz + leaf_spread;",
    "      } else if (om.leaf_count > 1u) {",
    "        let leaf_ang = (f32(j) / f32(om.leaf_count)) * tau;",
    "        let lr = 0.24 * scale;",
    "        x = cx + cos(leaf_ang) * lr;",
    "        y = cy0 + sin(leaf_ang) * lr;",
    "      }",
    "      var col = vec3<f32>(0.56, 0.58, 0.62);",
    "      if (!frozen && !is_stat) {",
    "        var pol: u32 = 1u;",
    "        if (v0 < 0) { pol = 2u; }",
    "        else if (v0 > 0) { pol = 0u; }",
    "        col = n_palette(rparams.time_mode, rparams.gauge + j + pol);",
    "      } else if (!frozen && is_stat) {",
    "        col = vec3<f32>(0.72, 0.73, 0.76);",
    "      }",
    "      if (fine_subdivide && !is_stat && idx + 3u <= N_MAX_NODES) {",
    "        let sub_r = node_radius * 0.52;",
    "        let step_d = node_radius * 0.62;",
    "        for (var k: u32 = 0u; k < 3u && idx < N_MAX_NODES; k = k + 1u) {",
    "          let sx = x + (f32(k) - 1.0) * step_d;",
    "          if (!n_in_frustum(vec3<f32>(sx, y, z), sub_r, ro, ww, uu, vv, aspect)) { continue; }",
    "          var sc = vec3<f32>(0.56, 0.58, 0.62);",
    "          if (!frozen) { sc = n_palette(rparams.time_mode, rparams.gauge + k); }",
    "          scene_out.nodes[idx] = NNode(vec4<f32>(sx, y, z, sub_r), vec4<f32>(sc, f32(oi)));",
    "          idx = idx + 1u;",
    "        }",
    "        continue;",
    "      }",
    "      if (!n_in_frustum(vec3<f32>(x, y, z), node_radius, ro, ww, uu, vv, aspect)) { continue; }",
    "      scene_out.nodes[idx] = NNode(vec4<f32>(x, y, z, node_radius), vec4<f32>(col, f32(oi)));",
    "      idx = idx + 1u;",
    "    }",
    "  }",
    "  var smooth_k: f32 = 0.06;",
    "  if (coarse_mode) { smooth_k = 0.04; }",
    "  else if (N_TOTAL_LEAVES <= 4u) { smooth_k = 0.16; }",
    "  else if (N_TOTAL_LEAVES <= 16u) { smooth_k = 0.10; }",
    "  scene_out.node_count = idx;",
    "  scene_out.smooth_k = smooth_k;",
    "}",
    ""] ++ wgslRenderEntryPoints

end Native

/-- Emit standalone C11, Apple Metal, WebAssembly (`.wasm`), WebGPU (`.wgsl`), or OpenQASM 3.0. -/
def main (args : List String) : IO Unit := do
  let (name, target, path) ← match args with
    | [name, "--out", path] => pure (name, "c", path)
    | [name, "--target", target, "--out", path] => pure (name, target, path)
    | [name, "--out", path, "--target", target] => pure (name, target, path)
    | _ => throw <| IO.userError "usage: nCompile MODULE [--target c|metal|wasm|wgsl|qasm] --out FILE"
  let p ← Native.load name.toName
  match target with
  | "c" => IO.FS.writeFile path (← Native.emit p)
  | "metal" => IO.FS.writeFile path (← Native.emitMetal p)
  | "wasm" => IO.FS.writeBinFile path (← Native.emitWasm p)
  | "wgsl" | "webgpu" => IO.FS.writeFile path (← Native.emitWgsl p)
  | "qasm" => IO.FS.writeFile path (← Native.emitQasm p)
  | _ => throw <| IO.userError s!"unsupported target `{target}`; expected `c`, `metal`, `wasm`, `wgsl`, or `qasm`"
