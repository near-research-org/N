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

end Native

/-- Emit standalone C11 or Apple Metal compute shader for a previously compiled module. -/
def main (args : List String) : IO Unit := do
  let (name, target, path) ← match args with
    | [name, "--out", path] => pure (name, "c", path)
    | [name, "--target", target, "--out", path] => pure (name, target, path)
    | [name, "--out", path, "--target", target] => pure (name, target, path)
    | _ => throw <| IO.userError "usage: nCompile MODULE [--target c|metal] --out FILE"
  let p ← Native.load name.toName
  let output ← match target with
    | "c" => Native.emit p
    | "metal" => Native.emitMetal p
    | _ => throw <| IO.userError s!"unsupported target `{target}`; expected `c` or `metal`"
  IO.FS.writeFile path output
