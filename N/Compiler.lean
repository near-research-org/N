import Lean.Replay
import Lean
import Sugarizer

/-! Compile N modules from their kernel-checked declarations into C11, Apple Metal,
WebAssembly (MVP 1.0), or WebGPU (WGSL 1.0).
Importing does not run module initializers. Replay every verified declaration and
its finite-tensor dependencies into an empty kernel, rejecting axioms (including
sorryAx), unsafe code, and partial definitions. -/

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

private def load (rootMods : Array Name) : IO Program := do
  if rootMods.isEmpty then throw <| IO.userError "expected at least one module name"
  initSearchPath (← findSysroot)
  let imports := rootMods.map fun m => { module := m : Import }
  let env ← importModules imports {} (trustLevel := 0) (loadExts := false)
  let mut program : Program := { env }
  let mut roots := #[``N.CyclicTensor.q, ``N.CyclicTensor.p]
  let rootSet : NameSet := rootMods.foldl (·.insert ·) {}
  for m in env.header.modules, data in env.header.moduleData, i in [:env.header.modules.size] do
    let axes := Sugarizer.axes.getModuleEntries env i
    let products := Sugarizer.products.getModuleEntries env i
    let orbits := Sugarizer.orbits.getModuleEntries env i
    let companions := Sugarizer.explicitOrbits.getModuleEntries env i
    if axes.isEmpty && products.isEmpty && orbits.isEmpty && companions.isEmpty then
      if rootSet.contains m.module then throw <| IO.userError s!"{m.module} contains no verified declarations"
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
      orbits := if rootSet.contains m.module then program.orbits ++ orbits else program.orbits
      companions := if rootSet.contains m.module then program.companions ++ companions else program.companions }
  return { program with env := ← replayChecked env roots }

private def Program.find? (p : Program) (key : Name) : Option ConstantInfo :=
  p.env.toKernelEnv.find? key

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

private def display (n : Name) := n.getString!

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

private def isAxis (p : Program) (owner : Name) : Bool :=
  (lookup p.axes owner).isSome

private def isProduct (p : Program) (owner : Name) : Bool :=
  (lookup p.products owner).isSome

private def isPrimitiveLeaf (p : Program) (fs : Array Sugarizer.FieldInfo) : Bool :=
  !fs.isEmpty && fs.all fun f => isAxis p f.owner

private def isEvoAxis (p : Program) (owner : Name) : Bool :=
  (lookup p.axes owner).any fun vs => vs.any (·.2 == "∅")

private def hasTrailingEvo (p : Program) (fs : Array Sugarizer.FieldInfo) : Bool :=
  fs.size >= 2 && isEvoAxis p fs.back!.owner

private def oscillator (p : Program) (fs : Array Sugarizer.FieldInfo) :=
  fs.size == 2 && fs.all fun f => (lookup p.axes f.owner).any fun vs =>
    vs.size == 1 || vs.size == 3 || vs.size == 4

private def canRotate (p : Program) (fs : Array Sugarizer.FieldInfo) :=
  fs.size == 2 && fs.all fun f => f.pin.isNone && (lookup p.axes f.owner).any (·.size == 3)

private def movingIndex (fs : Array Sugarizer.FieldInfo) : Nat :=
  if fs.size >= 2 && fs[0]!.pin.isSome && fs[1]!.pin.isNone then 1 else 0

private def combineFold (fn : String) (terms : Array String) : String :=
  if terms.isEmpty then "0"
  else terms.extract 1 |>.foldl (fun acc t => s!"{fn}({acc}, {t})") terms[0]!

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
    if isProduct p f.owner then
      tests := tests.push s!"{ft}_valid(s.{x}, counter)"
      equal := equal.push s!"{ft}_equal(a.{x}, b.{x})"
    else
      unless isAxis p f.owner do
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
      if stepped && !isPrimitiveLeaf p fs then
        code := code ++ s!"    uint8_t {x}_phase;\n"
        code := code ++ s!"    uint8_t {x}_moving;\n"
        tests := tests.push s!"s.{x}_phase < 4"
        equal := equal.push s!"a.{x}_phase == b.{x}_phase"
        equal := equal.push s!"a.{x}_moving == b.{x}_moving"
  if stepped && oscillator p fs then
    code := code ++ "    uint8_t phase;\n"
    tests := tests.push "s.phase < 4"
    equal := equal.push "a.phase == b.phase"
    if canRotate p fs then
      code := code ++ "    uint8_t offset;\n"
      tests := tests.push "(s.offset == 0 || s.offset == 1 || s.offset == 3)"
      equal := equal.push "a.offset == b.offset"
  else if stepped && isPrimitiveLeaf p fs then
    code := code ++ s!"    uint8_t phase[{fs.size}];\n"
    code := code ++ s!"    uint8_t mode[{fs.size}];\n"
    for i in [:fs.size] do
      tests := tests.push s!"s.phase[{i}] < 4"
      equal := equal.push s!"a.phase[{i}] == b.phase[{i}]"
      equal := equal.push s!"a.mode[{i}] == b.mode[{i}]"
  code := code ++ "} " ++ t ++ ";\n\n"
  code := code ++ lines [
    s!"bool {t}_valid({t} s, bool counter) " ++ "{", "    (void)counter;", s!"    return {conjunction tests};", "}", "",
    s!"bool {t}_equal({t} a, {t} b) " ++ "{", s!"    return {conjunction equal};", "}", ""]
  return code

private def projectionTable (p : Program) (owner : Name) : IO String := do
  let some vs := lookup p.axes owner | throw <| IO.userError s!"missing phase axis {owner}"
  let values ← (Array.range 4).mapM fun i => do
    let phase := Sugarizer.phaseAt i
    let visible := if vs.size == 4 then phase else mkApp (mkConst ``N.polarity) phase
    p.selector owner visible
  return String.intercalate ", " values.toList

private def emitStep (p : Program) (owner : Name) (fs : Array Sugarizer.FieldInfo) : IO String := do
  let t := ctype owner
  let mut code := s!"{t} {t}_step({t} s) " ++ "{\n"
  if oscillator p fs then
    let i := movingIndex fs
    let f := fs[i]!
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
  else if isPrimitiveLeaf p fs then
    let evoDir := if hasTrailingEvo p fs then s!"(int)s.{member fs.back!}" else "1"
    for f in fs, idx in [:fs.size] do
      if (lookup p.axes f.owner).any (·.size == 1) then continue
      let values ← projectionTable p f.owner
      code := code ++ s!"    static const {ctype f.owner} vis_{idx}[4] = " ++ "{ " ++ values ++ " };\n"
      code := code ++ s!"    if (s.mode[{idx}] != 0) " ++ "{\n"
      code := code ++ s!"        int dir_{idx} = (s.mode[{idx}] == 1) ? 1 : {evoDir};\n"
      code := code ++ s!"        s.phase[{idx}] = (uint8_t)((s.phase[{idx}] + 4 + dir_{idx}) % 4);\n"
      code := code ++ s!"        s.{member f} = vis_{idx}[s.phase[{idx}]];\n"
      code := code ++ "    }\n"
  else
    for f in fs, idx in [:fs.size] do
      let x := member f
      if isProduct p f.owner then
        code := code ++ s!"    s.{x} = {ctype f.owner}_step(s.{x});\n"
      else if !(lookup p.axes f.owner).any (·.size == 1) then
        let values ← projectionTable p f.owner
        code := code ++ s!"    static const {ctype f.owner} vis_{idx}[4] = " ++ "{ " ++ values ++ " };\n"
        code := code ++ s!"    if (s.{x}_moving) " ++ "{\n"
        code := code ++ s!"        s.{x}_phase = (uint8_t)((s.{x}_phase + 1) % 4);\n"
        code := code ++ s!"        s.{x} = vis_{idx}[s.{x}_phase];\n"
        code := code ++ "    }\n"
  return code ++ "    return s;\n}\n\n"

private structure Part where
  path : String
  owner : Name
  fields : Array Sugarizer.FieldInfo
  isBareAxis : Bool := false
  rows : Array (String × Expr)
  deriving Inhabited

private def components (p : Program) (owner : Name) (path : String)
    (rows : Array (String × Expr)) (depth : Nat) : IO (Array Part) := do
  let depth + 1 := depth | throw <| IO.userError s!"cyclic product layout at {owner}"
  if isAxis p owner then
    return #[⟨path, owner, #[⟨owner.getString!, owner, none⟩], true, rows⟩]
  let fs ← p.layout owner
  if isPrimitiveLeaf p fs then return #[⟨path, owner, fs, false, rows⟩]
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

private structure LeafOpening where
  -- For 2-field oscillators: single start phase + optional quadrature offset.
  start : Option Expr := none
  offset : Nat := 0
  -- For 1-field bare axes and n-field primitive leaves: per-axis start phase & mode (0=const, 1=rot, 2=evo).
  axisStarts : Array Expr := #[]
  axisModes : Array Nat := #[]
  deriving Inhabited

private def partFieldValues (p : Program) (part : Part) (arg : Expr) (key : Option Name) :
    IO (Array Expr × Option Sugarizer.NamedState) := do
  if part.isBareAxis then
    return (#[arg], none)
  let entry := key.bind (lookup p.names)
  let fields := (entry.map (·.fields)).getD arg.consumeMData.getAppArgs
  unless fields.size == part.fields.size do
    throw <| IO.userError s!"arity mismatch for {part.owner}: got {fields.size}, expected {part.fields.size}"
  return (fields, entry)

private def opening (p : Program) (o : Sugarizer.Orbit) (part : Part) : IO LeafOpening := do
  let equal := fun x y => pure (f := IO) (Kernel.isDefEqGuarded p.env {} x y)
  let fs := part.fields
  if part.isBareAxis then
    let vals := part.rows.map (·.2)
    if o.halts.isEmpty && o.rows.size == 4 &&
        (lookup p.axes part.owner).any (·.size == 3) then
      if let some starts ← Sugarizer.findAxisPhases (vals.map (#[·])) equal then
        return { axisStarts := #[Sugarizer.phaseAt starts[0]!], axisModes := #[1] }
    return { axisStarts := #[mkConst ``N.origin], axisModes := #[0] }
  if oscillator p fs then
    let axis := movingIndex fs
    unless o.rows.size == 4 && o.halts.isEmpty &&
        (lookup p.axes fs[axis]!.owner).any (·.size == 3) do return {}
    let mut pairs := #[]
    for (_, arg) in part.rows do
      let entry := arg.consumeMData.constName?.bind (lookup p.names)
      let #[x, y] := (entry.map (·.fields)).getD arg.consumeMData.getAppArgs
        | throw <| IO.userError "invalid oscillator"
      pairs := pairs.push (x, y)
    if canRotate p fs then
      if let some (x, y) ← Sugarizer.findQuadrature pairs equal then
        return { start := some (Sugarizer.phaseAt x), offset := (y + 4 - x) % 4 }
    let direction := if axis == 1 then mkConst ``N.positive else pairs[0]!.2
    if ← equal direction (mkConst ``N.neutral) then return {}
    unless axis == 1 || (← pairs.allM (fun pair => equal pair.2 direction)) do
      throw <| IO.userError s!"inconsistent direction for {part.owner}"
    let values := if axis == 1 then pairs.map Prod.snd else pairs.map Prod.fst
    let some phase ← Sugarizer.findTickStart values direction equal
      | throw <| IO.userError s!"invalid tick sequence for {part.owner}"
    return { start := some phase, offset := 0 }
  -- General n-axis primitive leaf (`fs.size >= 3` or `fs.size == 1`).
  let mut valRows := #[]
  for (_, arg) in part.rows do
    let entry := arg.consumeMData.constName?.bind (lookup p.names)
    let fields := (entry.map (·.fields)).getD arg.consumeMData.getAppArgs
    valRows := valRows.push fields
  if o.rows.size == 4 && o.halts.isEmpty then
    if let some starts ← Sugarizer.findAxisPhases valRows equal then
      return { axisStarts := starts.map Sugarizer.phaseAt, axisModes := Array.replicate fs.size 1 }
    if hasTrailingEvo p fs then
      let dir := valRows[0]!.back!
      if !(← equal dir (mkConst ``N.neutral)) && (← valRows.allM (fun r => equal r.back! dir)) then
        let mut starts := #[]
        let mut modes := #[]
        for col in [:fs.size - 1] do
          let vals := valRows.map (·[col]!)
          let some ph ← Sugarizer.findTickStart vals dir equal
            | throw <| IO.userError s!"invalid tick sequence for {part.owner} axis {col}"
          starts := starts.push ph
          modes := modes.push 2
        starts := starts.push (mkConst ``N.origin)
        modes := modes.push 0
        return { axisStarts := starts, axisModes := modes }
  return { axisStarts := Array.replicate fs.size (mkConst ``N.origin),
           axisModes := Array.replicate fs.size 0 }

private def initializer (p : Program) (fs : Array Sugarizer.FieldInfo) (xs : Array Expr)
    (phase : Expr) (offset : Nat) : IO String := do
  let mut values := #[]
  for f in fs, x in xs do
    values := values.push (← p.selector f.owner x)
  values := values.push (toString (← phaseIndex p.env phase))
  if canRotate p fs then values := values.push (toString offset)
  return "{ " ++ String.intercalate ", " values.toList ++ " }"

private def generalInitializer (p : Program) (fs : Array Sugarizer.FieldInfo) (xs : Array Expr)
    (phases : Array Expr) (modes : Array Nat) : IO String := do
  let mut values := #[]
  for f in fs, x in xs do
    values := values.push (← p.selector f.owner x)
  let phStrs ← phases.mapM fun ph => return toString (← phaseIndex p.env ph)
  let modeStrs := modes.map toString
  values := values.push ("{ " ++ String.intercalate ", " phStrs.toList ++ " }")
  values := values.push ("{ " ++ String.intercalate ", " modeStrs.toList ++ " }")
  return "{ " ++ String.intercalate ", " values.toList ++ " }"

private def emitRows (p : Program) (o : Sugarizer.Orbit) (parts : Array Part) : IO String := do
  let mut expected := ""
  let mut labels := ""
  let mut phases : Array (Array Expr) := #[]
  let starts ← parts.mapM (opening p o)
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
    let mut next : Array (Array Expr) := #[]
    for part in parts, j in [:parts.size] do
      let (parent, arg) := part.rows[index]!
      let fs := part.fields
      let key := if o.coupled then arg.consumeMData.constName? else label
      let (fields, entry) ← partFieldValues p part arg key
      let openInfo := starts[j]!
      if part.isBareAxis then
        let ph := if i != 0 then phases[j]![0]! else openInfo.axisStarts[0]!
        let moving := openInfo.axisModes[0]! != 0
        let nextPh := if moving then mkApp (mkConst ``N.quarterTurn) ph else ph
        next := next.push #[nextPh]
        let sel ← p.selector part.owner fields[0]!
        let phIdx ← phaseIndex p.env ph
        values := values.push s!"{part.path} = {sel}"
        values := values.push s!"{part.path}_phase = {phIdx}"
        values := values.push s!"{part.path}_moving = {if moving then 1 else 0}"
        names := names.push (literal parent)
      else if oscillator p fs then
        let axis := movingIndex fs
        let direction := if axis == 1 then mkConst ``N.positive else fields[1]!
        let mut phase := fields[axis]!
        if i != 0 then phase := phases[j]![0]!
        else if let some first := openInfo.start then phase := first
        else if let some e := entry then phase := e.phase
        else if o.counter && axis == 1 then phase := Sugarizer.counterTurnaroundPhase phase
        else if (lookup p.axes fs[axis]!.owner).any (·.size != 4) then
          phase := mkApp (mkConst ``N.initialPhase) phase
        next := next.push #[if openInfo.offset != 0 then mkApp (mkConst ``N.quarterTurn) phase
          else mkApp2 (mkConst ``N.tick) direction phase]
        if let some name := key then
          let some e := entry | throw <| IO.userError s!"unknown state {name}"
          unless Kernel.isDefEqGuarded p.env {} phase e.phase do
            throw <| IO.userError s!"phase mismatch for {name}"
          let value := mkAppN (mkConst (part.owner ++ `mk)) fields
          unless Kernel.isDefEqGuarded p.env {} (mkConst name) arg &&
              Kernel.isDefEqGuarded p.env {} arg value do
            throw <| IO.userError s!"state {name} does not match its trace"
        let target := if part.path.isEmpty then "" else part.path ++ " = "
        values := values.push (target ++ (← initializer p fs fields phase openInfo.offset))
        names := names.push (literal (parent ++ (key.map display).getD ""))
      else
        let curPhases := if i != 0 then phases[j]! else openInfo.axisStarts
        let evoDir := if hasTrailingEvo p fs then fields.back! else mkConst ``N.positive
        let mut nextPhases := #[]
        for ph in curPhases, mode in openInfo.axisModes do
          let nph := if mode == 1 then mkApp (mkConst ``N.quarterTurn) ph
                     else if mode == 2 then mkApp2 (mkConst ``N.tick) evoDir ph
                     else ph
          nextPhases := nextPhases.push nph
        next := next.push nextPhases
        let target := if part.path.isEmpty then "" else part.path ++ " = "
        values := values.push (target ++ (← generalInitializer p fs fields curPhases openInfo.axisModes))
        names := names.push (literal (parent ++ (key.map display).getD ""))
    phases := next
    let value := String.intercalate ", " values.toList
    let init := if o.coupled then "{ " ++ value ++ " }" else value
    expected := expected ++ "        " ++ init ++ ",\n"
    labels := labels ++ "        { " ++ String.intercalate ", " names.toList ++ " },\n"
  let width := if o.coupled && !o.labels.isEmpty then parts.size + 1 else parts.size
  return s!"    const {ctype o.owner} expected[] = " ++ "{\n" ++ expected ++ "    };\n" ++
    s!"    const char *labels[][{width}] = " ++ "{\n" ++ labels ++ "    };\n"

private def access (part : Part) (i : Nat) :=
  if part.isBareAxis then "s" ++ part.path
  else "s" ++ part.path ++ "." ++ member part.fields[i]!

private def printRow (parts : Array Part) (namedPair : Bool) : String := Id.run do
  let mut code := ""
  if namedPair then code := "        if (*labels[i][0]) printf(\"%s: \", labels[i][0]);\n"
  for part in parts, j in [:parts.size] do
    if j != 0 then code := code ++ "        fputs(\" + \", stdout);\n"
    let column := if namedPair then j + 1 else j
    let fmt := String.intercalate " " (List.replicate part.fields.size "%s")
    let args := String.intercalate ", " <| (List.range part.fields.size).map fun idx =>
      s!"{ctype part.fields[idx]!.owner}_glyph({access part idx})"
    code := code ++ s!"        printf(\"%s({fmt})\", labels[i][{column}], {args});\n"
  return code

private def terminal (p : Program) (o : Sugarizer.Orbit) (parts : Array Part) : IO String := do
  let t := ctype o.owner
  if o.halts.isEmpty then
    return lines [s!"    if (!{t}_equal(s, expected[0])) return false;",
      "    puts(\" → closed\");"]
  let mut code := ""
  if o.halts.any (·.isAppOf ``N.combine) then
    unless parts.size >= 2 do throw <| IO.userError "invalid combined halt"
    let combinedField := fun idx => combineFold "combine" (parts.map fun part => access part idx)
    if let some obs := o.observation then
      let axis := parts[0]!.fields[0]!.owner
      if (lookup p.axes axis).any (·.size == 3) then
        let value ← p.selector axis obs.consumeMData.getAppArgs[0]!
        code := code ++ s!"    if ({combinedField 0} != {value}) return false;\n"
        code := code ++ s!"    printf(\" → (%s ∅)\\n\", {ctype axis}_glyph({combinedField 0}));\n"
    let dirs := parts.map fun part =>
      if part.isBareAxis then access part 0
      else if movingIndex part.fields == 1 then "1"
      else access part (part.fields.size - 1)
    let test := s!"    if ({combineFold "combine" dirs} != 0) return false;\n"
    return test ++ (if code.isEmpty then "    puts(\" → ∅\");\n" else code)
  for part in parts do
    let lastIdx := part.fields.size - 1
    code := code ++ s!"    if ({access part lastIdx} != 0) return false;\n"
  return code ++ lines [s!"    if (!{t}_equal({t}_step(s), s)) return false;", "    puts(\" → ∅\");"]

private def runner (o : Sugarizer.Orbit) (i : Nat) := s!"run_{ident o.owner}_{i}"

private def checkWitness (p : Program) (o : Sugarizer.Orbit) : IO Unit := do
  let some (.defnInfo info) := p.find? o.witness | throw <| IO.userError s!"missing {o.witness}"
  unless Sugarizer.traceBody info.value == some (o.rows, o.halts) && !o.rows.isEmpty do
    throw <| IO.userError s!"invalid trace metadata for {o.witness}"

private def generated (key : Name) : Bool :=
  key.getString!.endsWith "′" || key.getString!.endsWith "̄"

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
  let parts ← components p o.owner "" (source.rows.map fun row => ("", row)) (p.products.size + 2)
  let o := { o with labels := source.labels }
  let t := ctype o.owner
  let label := literal (display o.owner ++ ": ")
  return s!"static bool {runner o i}({t} *init_out) " ++ "{\n" ++ (← emitRows p o parts) ++ lines [
    "    if (init_out) *init_out = expected[0];",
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

private def collectMoving (p : Program) : NameSet := Id.run do
  let mut moving : NameSet := {}
  for o in p.orbits do moving := moving.insert o.owner
  for (owner, fs) in p.products.reverse do
    if moving.contains owner && !isPrimitiveLeaf p fs then
      for f in fs do
        if isProduct p f.owner then
          moving := moving.insert f.owner
  return moving

private def emitCombine (p : Program) (owner : Name) (fs : Array Sugarizer.FieldInfo)
    (stepped : Bool) : IO String := do
  let t := ctype owner
  let mut code := s!"{t} {t}_combine({t} a, {t} b) " ++ "{\n"
  code := code ++ s!"    {t} r = a;\n"
  for f in fs do
    let x := member f
    let ft := ctype f.owner
    if isProduct p f.owner then
      code := code ++ s!"    r.{x} = {ft}_combine(a.{x}, b.{x});\n"
    else
      let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
      if f.pin.isSome then
        code := code ++ s!"    r.{x} = a.{x};\n"
      else if sz == 3 then
        code := code ++ s!"    r.{x} = ({ft})combine((int)a.{x}, (int)b.{x});\n"
      else if sz > 1 then
        code := code ++ s!"    r.{x} = ({ft})(((int)a.{x} + (int)b.{x}) % {sz});\n"
      if stepped && !isPrimitiveLeaf p fs then
        code := code ++ s!"    r.{x}_phase = (int)r.{x} > 0 ? 0 : ((int)r.{x} < 0 ? 2 : 1);\n"
        code := code ++ s!"    r.{x}_moving = (a.{x}_moving || b.{x}_moving) ? 1 : 0;\n"
  if stepped && oscillator p fs then
    let i := movingIndex fs
    let f := fs[i]!
    let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
    if sz == 3 then
      code := code ++ s!"    r.phase = (int)r.{member f} > 0 ? 0 : ((int)r.{member f} < 0 ? 2 : 1);\n"
    else if sz == 4 then
      code := code ++ s!"    r.phase = (uint8_t)r.{member f};\n"
    else
      code := code ++ "    r.phase = 0;\n"
    if canRotate p fs then
      code := code ++ s!"    r.offset = ((int)r.{member fs[0]!} == 0 && (int)r.{member fs[1]!} == 0) ? 0 : (a.offset ? a.offset : b.offset);\n"
  else if stepped && isPrimitiveLeaf p fs then
    for f in fs, idx in [:fs.size] do
      let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
      if sz == 3 then
        code := code ++ s!"    r.phase[{idx}] = (int)r.{member f} > 0 ? 0 : ((int)r.{member f} < 0 ? 2 : 1);\n"
      else if sz == 4 then
        code := code ++ s!"    r.phase[{idx}] = (uint8_t)r.{member f};\n"
      else
        code := code ++ s!"    r.phase[{idx}] = 0;\n"
      code := code ++ s!"    r.mode[{idx}] = a.mode[{idx}] ? a.mode[{idx}] : b.mode[{idx}];\n"
  return code ++ "    return r;\n}\n\n"

private def emitCodec (p : Program) (owner : Name) (fs : Array Sugarizer.FieldInfo)
    (stepped : Bool) : IO String := do
  let t := ctype owner
  let mut dec := s!"void {t}_from_bytes({t} *s, const uint8_t *buf, size_t len, size_t *pos) " ++ "{\n"
  let mut enc := s!"void {t}_to_bytes(const {t} *s, uint8_t *buf, size_t len, size_t *pos) " ++ "{\n"
  for f in fs do
    let x := member f
    let ft := ctype f.owner
    if isProduct p f.owner then
      dec := dec ++ s!"    {ft}_from_bytes(&s->{x}, buf, len, pos);\n"
      enc := enc ++ s!"    {ft}_to_bytes(&s->{x}, buf, len, pos);\n"
    else
      let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
      if f.pin.isNone && sz > 1 then
        dec := dec ++ "    if (*pos < len) {\n"
        if sz == 3 then
          dec := dec ++ "        int8_t v = (int8_t)buf[(*pos)++];\n"
          dec := dec ++ s!"        s->{x} = ({ft})((v > 0) - (v < 0));\n"
        else
          dec := dec ++ s!"        s->{x} = ({ft})(buf[(*pos)++] % {sz});\n"
        dec := dec ++ "    }\n"
        enc := enc ++ "    if (*pos < len) {\n"
        if sz == 3 then
          enc := enc ++ s!"        buf[(*pos)++] = (uint8_t)(int8_t)((int)s->{x} * 127);\n"
        else
          enc := enc ++ s!"        buf[(*pos)++] = (uint8_t)s->{x};\n"
        enc := enc ++ "    }\n"
      if stepped && !isPrimitiveLeaf p fs then
        dec := dec ++ s!"    s->{x}_phase = (int)s->{x} > 0 ? 0 : ((int)s->{x} < 0 ? 2 : 1);\n"
  if stepped && oscillator p fs then
    let i := movingIndex fs
    let f := fs[i]!
    let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
    if sz == 3 then
      dec := dec ++ s!"    s->phase = (int)s->{member f} > 0 ? 0 : ((int)s->{member f} < 0 ? 2 : 1);\n"
    else if sz == 4 then
      dec := dec ++ s!"    s->phase = (uint8_t)s->{member f};\n"
  else if stepped && isPrimitiveLeaf p fs then
    for f in fs, idx in [:fs.size] do
      let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
      if sz == 3 then
        dec := dec ++ s!"    s->phase[{idx}] = (int)s->{member f} > 0 ? 0 : ((int)s->{member f} < 0 ? 2 : 1);\n"
      else if sz == 4 then
        dec := dec ++ s!"    s->phase[{idx}] = (uint8_t)s->{member f};\n"
  dec := dec ++ "    (void)s; (void)buf; (void)len; (void)pos;\n}\n\n"
  enc := enc ++ "    (void)s; (void)buf; (void)len; (void)pos;\n}\n\n"
  return dec ++ enc

private def emit (p : Program) : IO String := do
  let mut code := lines ["/* Generated by nCompile from kernel-checked N declarations. */",
    "#include <stdint.h>", "#include <stdio.h>", "#include <stdbool.h>",
    "#include <string.h>", ""]
  for (owner, q, r) in p.ranks do
    p.checkRank owner q r
    code := code ++ "enum { " ++ s!"{ctype owner}_rank_q = {q}, {ctype owner}_rank_p = {r}" ++ " };\n"
  if !p.ranks.isEmpty then code := code ++ "\n"
  for (owner, vs) in p.axes do
    code := code ++ emitAxis owner vs
  let moving := collectMoving p
  for (owner, fs) in p.products do
    code := code ++ (← emitProduct p owner fs (moving.contains owner))
  code := code ++ lines ["static inline int combine(int x, int y) {",
    "    int sum = x + y;", "    return (sum > 0) - (sum < 0);", "}", ""]
  for (owner, fs) in p.products do
    if moving.contains owner then code := code ++ (← emitStep p owner fs)
    code := code ++ (← emitCombine p owner fs (moving.contains owner))
    code := code ++ (← emitCodec p owner fs (moving.contains owner))
  let primaryIdx? :=
    (p.orbits.findIdx? fun o => o.halts.isEmpty) <|> (if p.orbits.isEmpty then none else some 0)
  let primaryOrbit? := primaryIdx?.bind fun idx => p.orbits[idx]?
  let mut verifyBody := ""
  if let some po := primaryOrbit? then
    let rt := ctype po.owner
    verifyBody := verifyBody ++ s!"    {rt} initial_state;\n"
    verifyBody := verifyBody ++ "    memset(&initial_state, 0, sizeof initial_state);\n"
  for o in p.orbits, i in [:p.orbits.size] do
    code := code ++ (← emitRunner p o i)
    let failure := literal (display o.witness ++ " failed its runtime checks")
    let arg := if primaryIdx? == some i then "&initial_state" else "NULL"
    verifyBody := verifyBody ++ lines [s!"    if (!{runner o i}({arg})) " ++ "{",
      s!"        fputs({failure}, stderr);", "        fputc('\\n', stderr);", "        return 1;", "    }"]
  let streamBlock ← do
    if let some po := primaryOrbit? then
      let rt := ctype po.owner
      let runStream := lines [
        "    if (argc == 4 && strcmp(argv[1], \"--run\") == 0) {",
        "        FILE *fin = strcmp(argv[2], \"-\") == 0 ? stdin : fopen(argv[2], \"rb\");",
        "        FILE *fout = strcmp(argv[3], \"-\") == 0 ? stdout : fopen(argv[3], \"wb\");",
        "        if (!fin || !fout) { perror(\"open\"); return 1; }",
        s!"        {rt} state = initial_state;",
        "        uint8_t in_buf[4096], out_buf[4096];",
        "        size_t nread;",
        "        while ((nread = fread(in_buf, 1, sizeof in_buf, fin)) > 0) {",
        "            size_t ipos = 0, opos = 0;",
        "            while (ipos < nread) {",
        s!"                {rt} obs = initial_state;",
        "                size_t before = ipos;",
        s!"                {rt}_from_bytes(&obs, in_buf, nread, &ipos);",
        "                if (ipos == before) break;",
        s!"                state = {rt}_step(state);",
        s!"                state = {rt}_combine(state, obs);",
        s!"                if (!{rt}_valid(state, false)) return 2;",
        s!"                {rt}_to_bytes(&state, out_buf, sizeof out_buf, &opos);",
        "                if (opos + sizeof state > sizeof out_buf) {",
        "                    fwrite(out_buf, 1, opos, fout);",
        "                    opos = 0;",
        "                }",
        "            }",
        "            if (opos > 0) fwrite(out_buf, 1, opos, fout);",
        "        }",
        "        if (fin != stdin) fclose(fin);",
        "        if (fout != stdout) fclose(fout);",
        "        return 0;",
        "    }"]
      pure runStream
    else
      pure "    (void)argc; (void)argv;\n"
  return code ++ "int main(int argc, char **argv) {\n" ++ verifyBody ++ streamBlock ++ "    return 0;\n}\n"

/-! ## Apple Metal Backend -/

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
    if isProduct p f.owner then
      tests := tests.push s!"{ft}_valid(s.{x}, counter)"
      equal := equal.push s!"{ft}_equal(a.{x}, b.{x})"
    else
      unless isAxis p f.owner do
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
      if stepped && !isPrimitiveLeaf p fs then
        code := code ++ s!"    uint8_t {x}_phase;\n"
        code := code ++ s!"    uint8_t {x}_moving;\n"
        tests := tests.push s!"s.{x}_phase < 4"
        equal := equal.push s!"a.{x}_phase == b.{x}_phase"
        equal := equal.push s!"a.{x}_moving == b.{x}_moving"
  if stepped && oscillator p fs then
    code := code ++ "    uint8_t phase;\n"
    tests := tests.push "s.phase < 4"
    equal := equal.push "a.phase == b.phase"
    if canRotate p fs then
      code := code ++ "    uint8_t offset;\n"
      tests := tests.push "(s.offset == 0 || s.offset == 1 || s.offset == 3)"
      equal := equal.push "a.offset == b.offset"
  else if stepped && isPrimitiveLeaf p fs then
    code := code ++ s!"    uint8_t phase[{fs.size}];\n"
    code := code ++ s!"    uint8_t mode[{fs.size}];\n"
    for i in [:fs.size] do
      tests := tests.push s!"s.phase[{i}] < 4"
      equal := equal.push s!"a.phase[{i}] == b.phase[{i}]"
      equal := equal.push s!"a.mode[{i}] == b.mode[{i}]"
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
  else if isPrimitiveLeaf p fs then
    let evoDir := if hasTrailingEvo p fs then s!"(int)s.{member fs.back!}" else "1"
    for f in fs, idx in [:fs.size] do
      if (lookup p.axes f.owner).any (·.size == 1) then continue
      let values ← projectionTable p f.owner
      code := code ++ s!"    const {ctype f.owner} vis_{idx}[4] = " ++ "{ " ++ values ++ " };\n"
      code := code ++ s!"    if (s.mode[{idx}] != 0) " ++ "{\n"
      code := code ++ s!"        int dir_{idx} = (s.mode[{idx}] == 1) ? 1 : {evoDir};\n"
      code := code ++ s!"        s.phase[{idx}] = (uint8_t)((s.phase[{idx}] + 4 + dir_{idx}) % 4);\n"
      code := code ++ s!"        s.{member f} = vis_{idx}[s.phase[{idx}]];\n"
      code := code ++ "    }\n"
  else
    for f in fs, idx in [:fs.size] do
      let x := member f
      if isProduct p f.owner then
        code := code ++ s!"    s.{x} = {ctype f.owner}_step(s.{x});\n"
      else if !(lookup p.axes f.owner).any (·.size == 1) then
        let values ← projectionTable p f.owner
        code := code ++ s!"    const {ctype f.owner} vis_{idx}[4] = " ++ "{ " ++ values ++ " };\n"
        code := code ++ s!"    if (s.{x}_moving) " ++ "{\n"
        code := code ++ s!"        s.{x}_phase = (uint8_t)((s.{x}_phase + 1) % 4);\n"
        code := code ++ s!"        s.{x} = vis_{idx}[s.{x}_phase];\n"
        code := code ++ "    }\n"
  return code ++ "    return s;\n}\n\n"

private def nestInit (p : Program) (owner : Name) (leaves : Array String) (idx : Nat)
    (depth : Nat) : IO (String × Nat) := do
  let depth + 1 := depth | throw <| IO.userError s!"cyclic product layout at {owner}"
  if isAxis p owner then
    let some v := leaves[idx]? | throw <| IO.userError s!"missing axis initializer for {owner}"
    return (v, idx + 1)
  let fs ← p.layout owner
  if isPrimitiveLeaf p fs then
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
  let mut phases : Array (Array Expr) := #[]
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
    let mut next : Array (Array Expr) := #[]
    for part in parts, j in [:parts.size] do
      let (_, arg) := part.rows[index]!
      let fs := part.fields
      let key := if o.coupled then arg.consumeMData.constName? else label
      let (fields, entry) ← partFieldValues p part arg key
      let openInfo := starts[j]!
      if part.isBareAxis then
        let ph := if i != 0 then phases[j]![0]! else openInfo.axisStarts[0]!
        let moving := openInfo.axisModes[0]! != 0
        let nextPh := if moving then mkApp (mkConst ``N.quarterTurn) ph else ph
        next := next.push #[nextPh]
        let sel ← p.selector part.owner fields[0]!
        let phIdx ← phaseIndex p.env ph
        leafInits := leafInits.push s!"{sel}, {phIdx}, {if moving then 1 else 0}"
      else if oscillator p fs then
        let axis := movingIndex fs
        let direction := if axis == 1 then mkConst ``N.positive else fields[1]!
        let mut phase := fields[axis]!
        if i != 0 then phase := phases[j]![0]!
        else if let some first := openInfo.start then phase := first
        else if let some e := entry then phase := e.phase
        else if o.counter && axis == 1 then phase := Sugarizer.counterTurnaroundPhase phase
        else if (lookup p.axes fs[axis]!.owner).any (·.size != 4) then
          phase := mkApp (mkConst ``N.initialPhase) phase
        next := next.push #[if openInfo.offset != 0 then mkApp (mkConst ``N.quarterTurn) phase
          else mkApp2 (mkConst ``N.tick) direction phase]
        if let some name := key then
          let some e := entry | throw <| IO.userError s!"unknown state {name}"
          unless Kernel.isDefEqGuarded p.env {} phase e.phase do
            throw <| IO.userError s!"phase mismatch for {name}"
          let value := mkAppN (mkConst (part.owner ++ `mk)) fields
          unless Kernel.isDefEqGuarded p.env {} (mkConst name) arg &&
              Kernel.isDefEqGuarded p.env {} arg value do
            throw <| IO.userError s!"state {name} does not match its trace"
        leafInits := leafInits.push (← initializer p fs fields phase openInfo.offset)
      else
        let curPhases := if i != 0 then phases[j]! else openInfo.axisStarts
        let evoDir := if hasTrailingEvo p fs then fields.back! else mkConst ``N.positive
        let mut nextPhases := #[]
        for ph in curPhases, mode in openInfo.axisModes do
          let nph := if mode == 1 then mkApp (mkConst ``N.quarterTurn) ph
                     else if mode == 2 then mkApp2 (mkConst ``N.tick) evoDir ph
                     else ph
          nextPhases := nextPhases.push nph
        next := next.push nextPhases
        leafInits := leafInits.push (← generalInitializer p fs fields curPhases openInfo.axisModes)
    phases := next
    let (init, consumed) ← nestInit p o.owner leafInits 0 (p.products.size + 2)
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
    unless parts.size >= 2 do throw <| IO.userError "invalid combined halt"
    let combinedField := fun idx => combineFold "combine" (parts.map fun part => s!"(int){access part idx}")
    if let some obs := o.observation then
      let axis := parts[0]!.fields[0]!.owner
      if (lookup p.axes axis).any (·.size == 3) then
        let value ← p.selector axis obs.consumeMData.getAppArgs[0]!
        code := code ++ s!"    if ({combinedField 0} != (int){value}) return false;\n"
    let dirs := parts.map fun part =>
      if part.isBareAxis then s!"(int){access part 0}"
      else if movingIndex part.fields == 1 then "1"
      else s!"(int){access part (part.fields.size - 1)}"
    return s!"    if ({combineFold "combine" dirs} != 0) return false;\n" ++ code
  for part in parts do
    let lastIdx := part.fields.size - 1
    code := code ++ s!"    if ((int){access part lastIdx} != 0) return false;\n"
  return code ++ s!"    if (!{t}_equal({t}_step(s), s)) return false;\n"

private def emitMetalOrbitData (p : Program) (o : Sugarizer.Orbit) (i : Nat) :
    IO (String × Bool × String) := do
  checkWitness p o
  let source ← preferredRows p o
  let parts ← components p o.owner "" (source.rows.map fun row => ("", row)) (p.products.size + 2)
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

private def emitMetalCombine (p : Program) (owner : Name) (fs : Array Sugarizer.FieldInfo)
    (stepped : Bool) : IO String := do
  let t := ctype owner
  let mut code := s!"inline {t} {t}_combine({t} a, {t} b) " ++ "{\n"
  code := code ++ s!"    {t} r = a;\n"
  for f in fs do
    let x := member f
    let ft := ctype f.owner
    if isProduct p f.owner then
      code := code ++ s!"    r.{x} = {ft}_combine(a.{x}, b.{x});\n"
    else
      let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
      if f.pin.isSome then
        code := code ++ s!"    r.{x} = a.{x};\n"
      else if sz == 3 then
        code := code ++ s!"    r.{x} = ({ft})combine((int)a.{x}, (int)b.{x});\n"
      else if sz > 1 then
        code := code ++ s!"    r.{x} = ({ft})(((int)a.{x} + (int)b.{x}) % {sz});\n"
      if stepped && !isPrimitiveLeaf p fs then
        code := code ++ s!"    r.{x}_phase = (int)r.{x} > 0 ? 0 : ((int)r.{x} < 0 ? 2 : 1);\n"
        code := code ++ s!"    r.{x}_moving = (a.{x}_moving || b.{x}_moving) ? 1 : 0;\n"
  if stepped && oscillator p fs then
    let i := movingIndex fs
    let f := fs[i]!
    let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
    if sz == 3 then
      code := code ++ s!"    r.phase = (int)r.{member f} > 0 ? 0 : ((int)r.{member f} < 0 ? 2 : 1);\n"
    else if sz == 4 then
      code := code ++ s!"    r.phase = (uint8_t)r.{member f};\n"
    else
      code := code ++ "    r.phase = 0;\n"
    if canRotate p fs then
      code := code ++ s!"    r.offset = ((int)r.{member fs[0]!} == 0 && (int)r.{member fs[1]!} == 0) ? 0 : (a.offset ? a.offset : b.offset);\n"
  else if stepped && isPrimitiveLeaf p fs then
    for f in fs, idx in [:fs.size] do
      let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
      if sz == 3 then
        code := code ++ s!"    r.phase[{idx}] = (int)r.{member f} > 0 ? 0 : ((int)r.{member f} < 0 ? 2 : 1);\n"
      else if sz == 4 then
        code := code ++ s!"    r.phase[{idx}] = (uint8_t)r.{member f};\n"
      else
        code := code ++ s!"    r.phase[{idx}] = 0;\n"
      code := code ++ s!"    r.mode[{idx}] = a.mode[{idx}] ? a.mode[{idx}] : b.mode[{idx}];\n"
  return code ++ "    return r;\n}\n\n"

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
  let moving := collectMoving p
  for (owner, fs) in p.products do
    code := code ++ (← emitMetalProduct p owner fs (moving.contains owner))
  code := code ++ lines [
    "inline int combine(int x, int y) {",
    "    int sum = x + y;",
    "    return (sum > 0) - (sum < 0);",
    "}", ""]
  for (owner, fs) in p.products do
    if moving.contains owner then code := code ++ (← emitMetalStep p owner fs)
    code := code ++ (← emitMetalCombine p owner fs (moving.contains owner))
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
        "}", "",
        s!"kernel void {t}_step_combine_batch(device {t} *states [[buffer(0)]],",
        s!"    const device {t} *inputs [[buffer(1)]],",
        "    constant uint32_t &steps [[buffer(2)]],",
        "    uint gid [[thread_position_in_grid]]) {",
        s!"    {t} s = states[gid];",
        s!"    {t} in_s = inputs[gid];",
        "    for (uint32_t i = 0; i < steps; ++i) {",
        s!"        s = {t}_combine({t}_step(s), in_s);",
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

/-! ## Shared Flat Orbit Table Lowering (WASM & WGSL) -/

private structure FlatOrbit where
  leafCount : Nat
  rowCount : Nat
  isHalt : Nat
  combExp : Int
  specs : Array Int -- 10 ints per leaf
  rows : Array Int  -- 4 ints per leaf per row

private def flattenOrbit (p : Program) (o : Sugarizer.Orbit) : IO FlatOrbit := do
  checkWitness p o
  let source ← preferredRows p o
  let parts ← components p o.owner "" (source.rows.map fun row => ("", row)) (p.products.size + 2)
  let o := { o with labels := source.labels }
  let starts ← parts.mapM (opening p o)
  let mut specs : Array Int := #[]
  let mut slotCount : Nat := 0
  for part in parts, j in [:parts.size] do
    let fs := part.fields
    let openInfo := starts[j]!
    if part.isBareAxis then
      let moving := openInfo.axisModes[0]! != 0
      let vis ← if !moving then pure #[0, 0, 0, 0] else projectionInts p part.owner
      specs := specs.push (if moving then 0 else 2) |>.push 0
      for v in vis do specs := specs.push v
      for _ in [:4] do specs := specs.push 0
      slotCount := slotCount + 1
    else if oscillator p fs then
      let mIdx := movingIndex fs
      let f := fs[mIdx]!
      let isSingleton := (lookup p.axes f.owner).any (·.size == 1)
      let cRot := canRotate p fs
      let vis ← if isSingleton then pure #[0, 0, 0, 0] else projectionInts p f.owner
      let sec ← if cRot then projectionInts p fs[1]!.owner else pure #[0, 0, 0, 0]
      specs := specs.push (if isSingleton then 2 else Int.ofNat mIdx) |>.push (if cRot then 1 else 0)
      for v in vis do specs := specs.push v
      for v in sec do specs := specs.push v
      slotCount := slotCount + 1
    else
      for f in fs, col in [:fs.size] do
        let mode := openInfo.axisModes[col]!
        let vis ← if mode == 0 then pure #[0, 0, 0, 0] else projectionInts p f.owner
        specs := specs.push (if mode == 0 then 2 else 0) |>.push 0
        for v in vis do specs := specs.push v
        for _ in [:4] do specs := specs.push 0
        slotCount := slotCount + 1
  let rows := if o.halts.isEmpty then o.rows.push o.rows[0]! else o.rows
  let mut rowsData : Array Int := #[]
  let mut phases : Array (Array Expr) := #[]
  for row in rows, i in [:rows.size] do
    let index := i % o.rows.size
    let label := lookup o.labels index
    if o.coupled && !o.labels.isEmpty then
      if let some name := label then
        unless Kernel.isDefEqGuarded p.env {} (mkConst name) row do
          throw <| IO.userError s!"state {name} does not match its trace"
    let mut next : Array (Array Expr) := #[]
    for part in parts, j in [:parts.size] do
      let (_, arg) := part.rows[index]!
      let fs := part.fields
      let key := if o.coupled then arg.consumeMData.constName? else label
      let (fields, entry) ← partFieldValues p part arg key
      let openInfo := starts[j]!
      if part.isBareAxis then
        let ph := if i != 0 then phases[j]![0]! else openInfo.axisStarts[0]!
        let moving := openInfo.axisModes[0]! != 0
        next := next.push #[if moving then mkApp (mkConst ``N.quarterTurn) ph else ph]
        let v0 ← selectorInt p part.owner fields[0]!
        let phIdx ← phaseIndex p.env ph
        rowsData := rowsData.push v0 |>.push (if moving then 1 else 0) |>.push (Int.ofNat phIdx) |>.push 0
      else if oscillator p fs then
        let axis := movingIndex fs
        let direction := if axis == 1 then mkConst ``N.positive else fields[1]!
        let mut phase := fields[axis]!
        if i != 0 then phase := phases[j]![0]!
        else if let some first := openInfo.start then phase := first
        else if let some e := entry then phase := e.phase
        else if o.counter && axis == 1 then phase := Sugarizer.counterTurnaroundPhase phase
        else if (lookup p.axes fs[axis]!.owner).any (·.size != 4) then
          phase := mkApp (mkConst ``N.initialPhase) phase
        next := next.push #[if openInfo.offset != 0 then mkApp (mkConst ``N.quarterTurn) phase
          else mkApp2 (mkConst ``N.tick) direction phase]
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
        let phIdx ← phaseIndex p.env phase
        rowsData := rowsData.push v0 |>.push v1 |>.push (Int.ofNat phIdx) |>.push (Int.ofNat openInfo.offset)
      else
        let curPhases := if i != 0 then phases[j]! else openInfo.axisStarts
        let evoDir := if hasTrailingEvo p fs then fields.back! else mkConst ``N.positive
        let evoVal ← if hasTrailingEvo p fs then selectorInt p fs.back!.owner fields.back! else pure 1
        let mut nextPhases := #[]
        for f in fs, fieldVal in fields, ph in curPhases, mode in openInfo.axisModes do
          let nph := if mode == 1 then mkApp (mkConst ``N.quarterTurn) ph
                     else if mode == 2 then mkApp2 (mkConst ``N.tick) evoDir ph
                     else ph
          nextPhases := nextPhases.push nph
          let v0 ← selectorInt p f.owner fieldVal
          let dirVal : Int := if mode == 1 then 1 else if mode == 2 then evoVal else 0
          let phIdx ← phaseIndex p.env ph
          rowsData := rowsData.push v0 |>.push dirVal |>.push (Int.ofNat phIdx) |>.push 0
        next := next.push nextPhases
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
  return { leafCount := slotCount, rowCount := rows.size, isHalt, combExp, specs, rows := rowsData }

/-! ## Direct WebAssembly Binary (`.wasm`, MVP 1.0) Backend -/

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
  let code : Array UInt8 :=
    wasmLocalGet 1 ++ wasmLoad 0 ++ wasmLocalTee 2 ++ wasmConst 2 ++ #[0x46, 0x04, 0x40, 0x0F, 0x0B] ++
    wasmLocalGet 1 ++ wasmLoad 4 ++ wasmLocalSet 3 ++
    wasmLocalGet 0 ++ wasmLoad 12 ++ wasmLocalSet 4 ++
    wasmLocalGet 3 ++ wasmLocalGet 4 ++ #[0x6C] ++ #[0x04, 0x7F] ++
      wasmConst 1 ++
    #[0x05] ++
      wasmLocalGet 2 ++ wasmConst 1 ++ #[0x46, 0x04, 0x7F] ++
        wasmConst 1 ++
      #[0x05] ++
        wasmLocalGet 0 ++ wasmLoad 4 ++
      #[0x0B] ++
    #[0x0B] ++ wasmLocalSet 5 ++
    wasmLocalGet 0 ++
      wasmLocalGet 0 ++ wasmLoad 8 ++ wasmConst 4 ++ #[0x6A] ++
      wasmLocalGet 5 ++ #[0x6A] ++ wasmConst 3 ++ #[0x71] ++ wasmLocalTee 6 ++
    wasmStore 8 ++
    wasmLocalGet 2 ++ #[0x45, 0x04, 0x40] ++
      wasmLocalGet 0 ++
        wasmLocalGet 1 ++ wasmLocalGet 6 ++ wasmConst 4 ++ #[0x6C, 0x6A] ++ wasmLoad 8 ++
      wasmStore 0 ++
    #[0x05] ++
      wasmLocalGet 0 ++
        wasmLocalGet 1 ++ wasmLocalGet 6 ++ wasmConst 4 ++ #[0x6C, 0x6A] ++ wasmLoad 8 ++
      wasmStore 4 ++
    #[0x0B] ++
    wasmLocalGet 3 ++ wasmLocalGet 4 ++ #[0x6C, 0x04, 0x40] ++
      wasmLocalGet 0 ++
        wasmLocalGet 1 ++
        wasmLocalGet 6 ++ wasmLocalGet 4 ++ #[0x6A] ++ wasmConst 3 ++ #[0x71] ++
        wasmConst 4 ++ #[0x6C, 0x6A] ++ wasmLoad 24 ++
      wasmStore 4 ++
    #[0x0B]
  wasmBody 5 code

private def wasmFuncMemCopy : Array UInt8 :=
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
  --         8=c, 9=r, 10=words, 11=combExp, 12=accDir, 13=accPol
  let code : Array UInt8 :=
    #[0x02, 0x40, 0x03, 0x40] ++
      wasmLocalGet 1 ++ wasmConst orbitCount ++ #[0x4E, 0x0D, 0x01] ++
      wasmConst orbitTableBase ++ wasmLocalGet 1 ++ wasmConst 24 ++ #[0x6C, 0x6A] ++ wasmLocalTee 2 ++
      wasmLoad 0 ++ wasmLocalSet 3 ++
      wasmLocalGet 2 ++ wasmLoad 4 ++ wasmLocalSet 4 ++
      wasmLocalGet 2 ++ wasmLoad 8 ++ wasmLocalSet 5 ++
      wasmLocalGet 2 ++ wasmLoad 12 ++ wasmLocalSet 6 ++
      wasmLocalGet 2 ++ wasmLoad 16 ++ wasmLocalSet 7 ++
      wasmLocalGet 2 ++ wasmLoad 20 ++ wasmLocalSet 11 ++
      wasmLocalGet 3 ++ wasmConst 4 ++ #[0x6C] ++ wasmLocalSet 10 ++
      wasmConst 0 ++ wasmLocalGet 7 ++ wasmLocalGet 10 ++ wasmCall 1 ++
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
            wasmConst 0 ++
            wasmLocalGet 7 ++ wasmLocalGet 9 ++ wasmLocalGet 10 ++ #[0x6C] ++ wasmConst 4 ++ #[0x6C, 0x6A] ++
            wasmLocalGet 10 ++ wasmCall 2 ++
            #[0x45, 0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
            wasmLocalGet 9 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 9 ++
            #[0x0C, 0x00, 0x0B, 0x0B] ++
          wasmLocalGet 8 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 8 ++
          #[0x0C, 0x00, 0x0B, 0x0B] ++
        wasmConst 0 ++ wasmLocalGet 7 ++ wasmLocalGet 10 ++ wasmCall 2 ++
        #[0x45, 0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
      #[0x05] ++
        wasmLocalGet 5 ++ wasmConst 1 ++ #[0x46, 0x04, 0x40] ++
          wasmConst 0 ++ wasmLocalSet 9 ++
          #[0x02, 0x40, 0x03, 0x40] ++
            wasmLocalGet 9 ++ wasmLocalGet 3 ++ #[0x4E, 0x0D, 0x01] ++
            wasmLocalGet 9 ++ wasmConst 16 ++ #[0x6C] ++ wasmLoad 4 ++
            #[0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
            wasmLocalGet 9 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 9 ++
            #[0x0C, 0x00, 0x0B, 0x0B] ++
          wasmConst 0 ++ wasmLocalGet 6 ++ wasmLocalGet 3 ++ wasmCall 3 ++
          wasmConst 0 ++ wasmLocalGet 7 ++ wasmLocalGet 10 ++ wasmCall 2 ++
          #[0x45, 0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
        #[0x05] ++
          -- General n-ary combine halt across all `numLeaves` leaves
          -- accDir = dir(0), accPol = load(0)
          wasmLocalGet 6 ++ wasmLoad 0 ++ wasmConst 1 ++ #[0x46, 0x04, 0x7F] ++
            wasmConst 1 ++ #[0x05] ++ wasmConst 4 ++ wasmLoad 0 ++ #[0x0B] ++
          wasmLocalSet 12 ++
          wasmConst 0 ++ wasmLoad 0 ++ wasmLocalSet 13 ++
          wasmConst 1 ++ wasmLocalSet 9 ++
          #[0x02, 0x40, 0x03, 0x40] ++
            wasmLocalGet 9 ++ wasmLocalGet 3 ++ #[0x4E, 0x0D, 0x01] ++
            -- accDir = clamp(accDir + dir(r))
            wasmLocalGet 12 ++
            wasmLocalGet 6 ++ wasmLocalGet 9 ++ wasmConst 40 ++ #[0x6C, 0x6A] ++ wasmLoad 0 ++
            wasmConst 1 ++ #[0x46, 0x04, 0x7F] ++
              wasmConst 1 ++
            #[0x05] ++
              wasmLocalGet 9 ++ wasmConst 16 ++ #[0x6C] ++ wasmLoad 4 ++
            #[0x0B] ++
            #[0x6A] ++ wasmLocalTee 12 ++
            wasmConst 0 ++ #[0x4A] ++ wasmLocalGet 12 ++ wasmConst 0 ++ #[0x48, 0x6B] ++
            wasmLocalSet 12 ++
            -- accPol = clamp(accPol + load(r * 16))
            wasmLocalGet 13 ++ wasmLocalGet 9 ++ wasmConst 16 ++ #[0x6C] ++ wasmLoad 0 ++
            #[0x6A] ++ wasmLocalTee 13 ++
            wasmConst 0 ++ #[0x4A] ++ wasmLocalGet 13 ++ wasmConst 0 ++ #[0x48, 0x6B] ++
            wasmLocalSet 13 ++
            wasmLocalGet 9 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 9 ++
            #[0x0C, 0x00, 0x0B, 0x0B] ++
          wasmLocalGet 12 ++ #[0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
          wasmLocalGet 11 ++ wasmConst 99 ++ #[0x47, 0x04, 0x40] ++
            wasmLocalGet 13 ++ wasmLocalGet 11 ++ #[0x47, 0x04, 0x40] ++ wasmConst 0 ++ #[0x0F, 0x0B] ++
          #[0x0B] ++
        #[0x0B] ++
      #[0x0B] ++
      wasmLocalGet 1 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 1 ++
      #[0x0C, 0x00, 0x0B, 0x0B] ++
    wasmConst 1
  wasmBody 13 code

private def wasmFuncStepOrbit (orbitTableBase orbitCount : Nat) : Array UInt8 :=
  let code : Array UInt8 :=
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

private def wasmFuncCombineLeaves : Array UInt8 :=
  -- params: 0=dstPtr, 1=srcPtr, 2=numLeaves; locals: 3=j, 4=off, 5=v0, 6=v1
  let code : Array UInt8 :=
    #[0x02, 0x40, 0x03, 0x40] ++
      wasmLocalGet 3 ++ wasmLocalGet 2 ++ #[0x4E, 0x0D, 0x01] ++
      wasmLocalGet 3 ++ wasmConst 16 ++ #[0x6C] ++ wasmLocalSet 4 ++
      -- v0 = clamp(load(dst + off + 0) + load(src + off + 0))
      wasmLocalGet 0 ++ wasmLocalGet 4 ++ #[0x6A] ++ wasmLoad 0 ++
      wasmLocalGet 1 ++ wasmLocalGet 4 ++ #[0x6A] ++ wasmLoad 0 ++
      #[0x6A] ++ wasmLocalTee 5 ++
      wasmConst 0 ++ #[0x4A] ++ wasmLocalGet 5 ++ wasmConst 0 ++ #[0x48, 0x6B] ++
      wasmLocalSet 5 ++
      -- v1 = clamp(load(dst + off + 4) + load(src + off + 4))
      wasmLocalGet 0 ++ wasmLocalGet 4 ++ #[0x6A] ++ wasmLoad 4 ++
      wasmLocalGet 1 ++ wasmLocalGet 4 ++ #[0x6A] ++ wasmLoad 4 ++
      #[0x6A] ++ wasmLocalTee 6 ++
      wasmConst 0 ++ #[0x4A] ++ wasmLocalGet 6 ++ wasmConst 0 ++ #[0x48, 0x6B] ++
      wasmLocalSet 6 ++
      -- store v0, v1, phase = v0 > 0 ? 0 : (v0 < 0 ? 2 : 1)
      wasmLocalGet 0 ++ wasmLocalGet 4 ++ #[0x6A] ++ wasmLocalGet 5 ++ wasmStore 0 ++
      wasmLocalGet 0 ++ wasmLocalGet 4 ++ #[0x6A] ++ wasmLocalGet 6 ++ wasmStore 4 ++
      wasmLocalGet 0 ++ wasmLocalGet 4 ++ #[0x6A] ++
        wasmLocalGet 5 ++ wasmConst 0 ++ #[0x4A, 0x04, 0x7F] ++
          wasmConst 0 ++
        #[0x05] ++
          wasmLocalGet 5 ++ wasmConst 0 ++ #[0x48, 0x04, 0x7F] ++
            wasmConst 2 ++
          #[0x05] ++
            wasmConst 1 ++
          #[0x0B] ++
        #[0x0B] ++
      wasmStore 8 ++
      wasmLocalGet 3 ++ wasmConst 1 ++ #[0x6A] ++ wasmLocalSet 3 ++
      #[0x0C, 0x00, 0x0B, 0x0B]
  wasmBody 4 code

private def emitWasm (p : Program) : IO ByteArray := do
  for (owner, q, r) in p.ranks do
    p.checkRank owner q r
  let dataBase : Nat := 4096
  let orbitCount := p.orbits.size
  let orbitTableBytes := orbitCount * 24
  let mut payload : Array UInt8 := #[]
  let mut headers : Array (Array Int) := #[]
  for o in p.orbits do
    let flat ← flattenOrbit p o
    let specPtr := dataBase + orbitTableBytes + payload.size
    for v in flat.specs do payload := pushI32LE payload v
    let rowsPtr := dataBase + orbitTableBytes + payload.size
    for v in flat.rows do payload := pushI32LE payload v
    headers := headers.push #[Int.ofNat flat.leafCount, Int.ofNat flat.rowCount, Int.ofNat flat.isHalt,
      Int.ofNat specPtr, Int.ofNat rowsPtr, flat.combExp]
  let mut dataBytes : Array UInt8 := #[]
  for h in headers do
    for v in h do dataBytes := pushI32LE dataBytes v
  dataBytes := dataBytes ++ payload
  let typeSec := wasmSection 1 <| wasmVec #[
    #[0x60, 0x02, 0x7F, 0x7F, 0x00],
    #[0x60, 0x03, 0x7F, 0x7F, 0x7F, 0x00],
    #[0x60, 0x03, 0x7F, 0x7F, 0x7F, 0x01, 0x7F],
    #[0x60, 0x01, 0x7F, 0x01, 0x7F],
    #[0x60, 0x02, 0x7F, 0x7F, 0x01, 0x7F],
    #[0x60, 0x00, 0x01, 0x7F]
  ]
  let mut funcTypes : Array (Array UInt8) := #[#[0], #[1], #[2], #[1], #[3], #[4], #[5], #[1]]
  let mut bodies : Array (Array UInt8) := #[
    wasmFuncLeafStep,
    wasmFuncMemCopy,
    wasmFuncMemEq,
    wasmFuncStepAll,
    wasmFuncVerify dataBase orbitCount,
    wasmFuncStepOrbit dataBase orbitCount,
    wasmBody 0 (wasmConst orbitCount),
    wasmFuncCombineLeaves
  ]
  let mut exports : Array (Array UInt8) := #[
    wasmStr "memory" ++ #[0x02, 0x00],
    wasmStr "n_verify" ++ #[0x00] ++ uleb128 4,
    wasmStr "n_step_orbit" ++ #[0x00] ++ uleb128 5,
    wasmStr "n_orbit_count" ++ #[0x00] ++ uleb128 6,
    wasmStr "n_combine_leaves" ++ #[0x00] ++ uleb128 7
  ]
  let mut nextFunc := 8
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

/-! ## Pure WebGPU Compute Shader (`.wgsl`, WGSL 1.0) Backend -/

private def wgslIntList (xs : Array Int) : String :=
  String.intercalate ", " (xs.toList.map fun v => s!"{v}")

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
    let flat ← flattenOrbit p o
    if flat.leafCount > maxLeaves then maxLeaves := flat.leafCount
    totalLeaves := totalLeaves + flat.leafCount
    let specOff := specs.size
    specs := specs ++ flat.specs
    let rowsOff := rowsData.size
    rowsData := rowsData ++ flat.rows
    metas := metas.push
      s!"  OrbitMeta({flat.leafCount}u, {flat.rowCount}u, {flat.isHalt}u, {specOff}u, {rowsOff}u, {flat.combExp})"
  let orbitCount := metas.size
  let maxInts := maxLeaves * 4
  let hasCombine := p.orbits.any (fun o => o.halts.any (·.isAppOf ``N.combine))
  let combineBlock :=
    if !hasCombine then ""
    else lines [
      "  if (om.is_halt == 2u) {",
      "    var dir_acc: i32 = 1;",
      "    if (N_SPECS[om.spec_off] == 0) { dir_acc = cur[1]; }",
      "    var pol_acc: i32 = cur[0];",
      "    for (var j: u32 = 1u; j < om.leaf_count; j = j + 1u) {",
      "      var dir_j: i32 = 1;",
      "      if (N_SPECS[om.spec_off + j * 10u] == 0) { dir_j = cur[j * 4u + 1u]; }",
      "      dir_acc = n_combine(dir_acc, dir_j);",
      "      pol_acc = n_combine(pol_acc, cur[j * 4u]);",
      "    }",
      "    if (dir_acc != 0) { return false; }",
      "    if (om.comb_exp != 99 && pol_acc != om.comb_exp) { return false; }",
      "    return true;",
      "  }"]
  if orbitCount == 0 then
    return lines [
      "// Generated by nCompile (--target wgsl) from kernel-checked N declarations.",
      rankConsts ++ "const N_ORBIT_COUNT: u32 = 0u;",
      "const N_MAX_LEAVES: u32 = 1u;",
      "const N_MAX_INTS: u32 = 4u;",
      "const N_TOTAL_LEAVES: u32 = 0u;",
      "struct Params { cycles: u32, count: u32 };",
      "@group(0) @binding(0) var<storage, read_write> results: array<u32>;",
      "@group(0) @binding(1) var<uniform> params: Params;",
      "@group(0) @binding(2) var<storage, read_write> states: array<i32>;",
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
      "}"]
  return lines [
    "// Generated by nCompile (--target wgsl) from kernel-checked N declarations.",
    rankConsts ++ s!"const N_ORBIT_COUNT: u32 = {orbitCount}u;",
    s!"const N_MAX_LEAVES: u32 = {maxLeaves}u;",
    s!"const N_MAX_INTS: u32 = {maxInts}u;",
    s!"const N_TOTAL_LEAVES: u32 = {totalLeaves}u;",
    "struct Params { cycles: u32, count: u32 };",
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
    "@group(0) @binding(6) var<storage, read> inputs: array<i32>;",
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
    "@compute @workgroup_size(64)",
    "fn n_step_combine_batch(@builtin(global_invocation_id) gid: vec3<u32>) {",
    "  if (gid.x >= params.count) { return; }",
    "  let om = N_ORBITS[gid.x % N_ORBIT_COUNT];",
    "  let n_ints = om.leaf_count * 4u;",
    "  let dst = gid.x * N_MAX_INTS;",
    s!"  var cur: array<i32, {maxInts}>;",
    "  for (var k: u32 = 0u; k < n_ints; k = k + 1u) {",
    "    cur[k] = states[dst + k];",
    "  }",
    "  for (var s: u32 = 0u; s < params.cycles; s = s + 1u) {",
    "    n_step_all(&cur, om.spec_off, om.leaf_count);",
    "    for (var j: u32 = 0u; j < om.leaf_count; j = j + 1u) {",
    "      let off = j * 4u;",
    "      let v0 = n_combine(cur[off], inputs[dst + off]);",
    "      let v1 = n_combine(cur[off + 1u], inputs[dst + off + 1u]);",
    "      cur[off] = v0;",
    "      cur[off + 1u] = v1;",
    "      if (v0 > 0) { cur[off + 2u] = 0; } else if (v0 < 0) { cur[off + 2u] = 2; } else { cur[off + 2u] = 1; }",
    "    }",
    "  }",
    "  for (var k: u32 = 0u; k < n_ints; k = k + 1u) {",
    "    states[dst + k] = cur[k];",
    "  }",
    "}"]

end Native

private def parseCliArgs (args : List String) : IO (Array Name × String × String) := do
  let mut mods : Array Name := #[]
  let mut target := "c"
  let mut outPath : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--target" :: t :: tl =>
      target := t
      rest := tl
    | "--out" :: p :: tl =>
      outPath := some p
      rest := tl
    | flag :: _ =>
      if flag.startsWith "-" then
        throw <| IO.userError s!"unknown flag `{flag}`; usage: nCompile MODULE [MODULE ...] [--target c|metal|wasm|wgsl] --out FILE"
      mods := mods.push flag.toName
      rest := rest.tail!
    | [] => break
  let some path := outPath
    | throw <| IO.userError "usage: nCompile MODULE [MODULE ...] [--target c|metal|wasm|wgsl] --out FILE"
  if mods.isEmpty then
    throw <| IO.userError "usage: nCompile MODULE [MODULE ...] [--target c|metal|wasm|wgsl] --out FILE"
  return (mods, target, path)

/-- Emit standalone C11, Apple Metal, WebAssembly (`.wasm`), or WebGPU (`.wgsl`)
for one or more verified N modules. -/
def main (args : List String) : IO Unit := do
  let (mods, target, path) ← parseCliArgs args
  let p ← Native.load mods
  match target with
  | "c" => IO.FS.writeFile path (← Native.emit p)
  | "metal" => IO.FS.writeFile path (← Native.emitMetal p)
  | "wasm" => IO.FS.writeBinFile path (← Native.emitWasm p)
  | "wgsl" | "webgpu" => IO.FS.writeFile path (← Native.emitWgsl p)
  | _ => throw <| IO.userError s!"unsupported target `{target}`; expected `c`, `metal`, `wasm`, or `wgsl`"
