module
public import Compiler

/-! Execute an indexed cycle. Each operand is a symbol or an unknown
placeholder, followed by one final loop back to tick zero. -/

namespace N.Code

/-- Load a compiled cycle. Reject unknown instructions before producing any ticks. -/
public def decode (text : String) : Except String Code := do
  let lines := (text.trimAscii.toString.replace "\r\n" "\n").splitOn "\n"
  let magic :: body := lines | throw "Missing NVM header"
  unless magic == header do throw "Unsupported NVM version"
  unless body.getLast? == some "loop" do throw "Expected a final loop"
  let symbols ← body.dropLast.mapM fun line => do
    let ["emit", symbol] := line.splitOn " " | throw s!"Invalid instruction: {line}"
    unless symbol == "?" || identifier symbol do throw s!"Invalid symbol: {symbol}"
    return symbol
  let first :: rest := symbols | throw "Expected at least one emit instruction"
  return ofSymbols first rest

/-- Number of ticks before the instruction pointer wraps. -/
public abbrev period (code : Code) : Nat := code.symbols.size

/-- Fetch one symbol in constant time, including after wraparound. -/
@[expose] public def atTick (code : Code) (tick : Nat) : String :=
  code.symbols[tick % code.period]'(Nat.mod_lt _ code.nonempty)

/-- Run the loop for a bounded number of ticks, streaming its outputs. -/
public def run (code : Code) (ticks : Nat) (emit : String → IO Unit) : IO Unit := do
  for tick in [:ticks] do emit (code.atTick tick)

end N.Code

namespace N

/-- Load a finite set of initial conditions, validating before execution. -/
public def decodeScene (input : String) : Except String (List Particle × Option Interaction × Labels) := do
  let "NVM scene 1" :: body := input.trimAscii.toString.splitOn "\n"
    | throw "Expected NVM scene 1"
  let mut claim : Option Interaction := none
  let mut particles : List Particle := []
  let mut labels : Labels := []
  for (line, index) in body.zipIdx do
    let words := line.trimAscii.toString.splitOn " "
    if let some c := claim then
      let "cycle" :: args := words | throw "Expected only a cycle assertion after dynamize"
      claim := some (← c.withCycle (index+2) args)
      continue
    if let "label" :: key :: symbol :: rest := words then
      unless particles.any (·.header.symbol == key) do throw s!"Unknown particle: {key}"
      if labels.any (·.1 == key) then throw s!"Duplicate label for {key}"
      unless maskSymbol symbol && (symbol == "?" || !labels.any (·.2 == symbol)) do
        throw s!"Invalid or duplicate display symbol: {symbol}"
      unless rest.isEmpty do
        let [word] := rest | throw "Expected one direction word after the particle symbol"
        unless directionWord symbol word do throw "Invalid particle symbol or direction word"
        particles := particles.map fun p =>
          if p.header.symbol == key then { p with axisSymbol := some word } else p
      labels := (key, symbol) :: labels
      continue
    if let "dynamize" :: name :: symbol :: point :: members := words then
      unless identifier name && compositeSymbol symbol && members.all particleSymbol do
        throw "Invalid meeting"
      let some position := position? point | throw s!"Invalid position: {point}"
      claim := some { toRow := ⟨index+2, name, symbol, [], ""⟩, meetingLine := index+2, members, position }
      continue
    let ["particle", symbol, start, velocity] := words
      | throw s!"Invalid instruction: {line}"
    unless labels.isEmpty do throw "Expected all particles before labels"
    unless particleSymbol symbol && !particles.any (·.header.symbol == symbol) do
      throw s!"Invalid or duplicate particle symbol: {symbol}"
    let some p := position? start | throw s!"Invalid position: {start}"
    let some (x, y, z) := position? velocity | throw s!"Invalid direction: {velocity}"
    unless x.natAbs + y.natAbs + z.natAbs == 1 do throw "Expected a signed unit step"
    let header : Row := ⟨index+2, "", symbol, [], ""⟩
    particles := { header, position := p, direction := (x, y, z) } :: particles
  if particles.isEmpty then throw "Expected at least one particle"
  unless labels.isEmpty || labels.length == particles.length do throw "Expected one label per particle"
  return (particles.reverse, claim, labels.reverse)

def translate (point step : Point) (n : Nat) : Point :=
  mix point (n * step.1, n * step.2.1, n * step.2.2)

/-- Free motion before any interaction. -/
public def Particle.atTick (p : Particle) (tick : Nat) : Point :=
  translate p.position p.direction tick

/-- A contact and its finite pattern of offsets. No phases means unresolved. -/
public structure Encounter where
  /-- Absolute tick. -/
  tick : Nat
  /-- First common lattice point. -/
  position : Point
  /-- Participating identities in declaration order. -/
  members : List String
  /-- Displacement per full cycle. -/
  total : Point
  /-- The contact, then each distinct split phase. -/
  phases : List (List Site)

-- Only opposite pairs resolve to one site with no split phase.
def Encounter.isZero (e : Encounter) : Bool :=
  e.members.length == 2 && e.phases.length == 1

/-- The entire logical state repeats after this common translation. -/
public structure Closure where
  /-- First tick of the repeating pattern. -/
  start : Nat
  /-- Length of one period. -/
  period : Nat
  /-- Displacement during the period. -/
  translation : Point

/-- The finite trace records changes to motion, not repeated meetings. -/
public structure Trace where
  /-- Newly encountered groups in chronological order. -/
  events : List Encounter
  /-- Whole-scene recurrence, when checked. -/
  closure : Option Closure
  /-- Name assigned to an exact meeting by the source. -/
  claim : Option Interaction

-- Free flight is a one-phase path. Bound paths keep all simultaneous alternatives
-- in a single group so a particle never collides with its own possibilities.
def free (p : Particle) : Encounter :=
  let site : Site := ⟨(0, 0, 0), [p.header.symbol], [p.direction]⟩
  ⟨0, p.position, site.members, p.direction, [[site]]⟩

def sitesAt (e : Encounter) (t : Nat) : List Site :=
  let elapsed := t - e.tick
  let k := e.phases.length
  let origin := translate e.position e.total (elapsed / k)
  let phase := e.phases[elapsed % k]?.getD [⟨(0,0,0), e.members, [e.total]⟩]
  phase.map fun s => { s with offset := mix origin s.offset }

def stride (e : Encounter) (period : Nat) : Point :=
  translate (0,0,0) e.total (period / e.phases.length)

-- For each pair of phases, both positions advance linearly every common period.
-- Solve one nonconstant coordinate, then check the entire lattice point.
def intercept (p q v w : Point) : Option Nat := do
  if p == q then return 0
  let (gap, speed) ← [(q.1-p.1, v.1-w.1), (q.2.1-p.2.1, v.2.1-w.2.1),
    (q.2.2-p.2.2, v.2.2-w.2.2)].find? (·.2 != 0)
  let n := (gap / speed).toNat
  guard (translate p v n == translate q w n)
  return n

def nextContact (paths : List Encounter) (start : Nat) : Option Nat := Id.run do
  let mut first : Option Nat := none
  let mut rest := paths
  for a in paths do
    rest := rest.tail
    for b in rest do
      let period := a.phases.length.lcm b.phases.length
      let v := stride a period
      let w := stride b period
      for t in [start:start+period] do
        if first.any (· <= t) then break
        for p in sitesAt a t do
          for q in sitesAt b t do
            if let some n := intercept p.offset q.offset v w then
              let hit := t + period * n
              if first.all (hit < ·) then first := some hit
  return first

-- Resolve all contacts from the same snapshot. A further outside arrival
-- on an already bound group still needs a rule.
def encounters (paths : List Encounter) (order : List String) (tick : Nat) : List Encounter := Id.run do
  let sites := paths.flatMap fun e => (sitesAt e tick).map fun site =>
    -- A later contact still needs the source identities for its diagnostic.
    let contact := if e.isZero then { site with members := e.members } else site
    (contact, decide (e.members.length > 1))
  let mut hits : List Encounter := []
  for (point, _) in sites do
    if hits.any (·.position == point.offset) then continue
    let group := sites.filter (·.1.offset == point.offset)
    if group.length < 2 then continue
    let names := group.flatMap (·.1.members)
    let steps := group.flatMap (·.1.directions)
    let pattern := if group.any Prod.snd then [] else phases (names.zip steps)
    let members := if pattern.isEmpty then order.filter names.contains else names
    hits := ⟨tick, point.offset, members, displacement steps, pattern⟩ :: hits
  return hits.reverse

def advancePaths (paths hits : List Encounter) : List Encounter :=
  let members := hits.flatMap (·.members)
  paths.filter (fun e => !e.members.any members.contains) ++ hits

def closure? (paths : List Encounter) (start : Nat) : Option Closure := do
  let first :: _ := paths | none
  -- A whole number of periods restores every identity and its possible steps.
  -- A common translation restores their positions relative to one another.
  let period := paths.foldl (fun n e => n.lcm e.phases.length) 1
  let delta := stride first period
  guard (paths.all fun e => stride e period == delta)
  return ⟨start, period, delta⟩

def sameGroup (a b : List String) : Bool :=
  a.length == b.length && a.all b.contains

def checkClaim (c : Interaction) (particles : List Particle) (hits : List Encounter) : Except String Unit := do
  let aliases := particles.map (·.header.symbol)
  let used := aliases ++ particles.map (·.header.name)
  if c.name == c.symbol || used.contains c.name || used.contains c.symbol then
    throw s!"Line {c.line} — choose a distinct name and alias for the interaction"
  unless c.members.length >= 2 && c.members.eraseDups == c.members && c.members.all aliases.contains do
    throw s!"Line {c.meetingLine} — expected distinct declared aliases"
  let first := hits.find? fun e => e.members.any c.members.contains
  unless first.any (fun e => sameGroup c.members e.members && e.position == c.position) do
    throw s!"Line {c.meetingLine} — these particles do not first meet at this point"
  if (c.name == "Zero" || c.symbol == "0") && !first.any Encounter.isZero then
    throw s!"Line {c.meetingLine} — Zero requires two opposite directions"

/-- Evaluate every new encounter without stepping through empty space. -/
public def traceScene (particles : List Particle) (claim : Option Interaction := none) :
    Except String Trace := do
  let mut paths := particles.map free
  let order := particles.map (·.header.symbol)
  let mut events := []
  let mut start := 0
  let mut closure := none
  -- Each resolved round reduces the number of independent paths.
  for _ in [:particles.length] do
    let some tick := nextContact paths start | do
      if !events.isEmpty then closure := closure? paths (start - 1)
      break
    let hits := encounters paths order tick
    events := events ++ hits
    if hits.any (·.phases.isEmpty) then break
    paths := advancePaths paths hits
    start := tick + 1
  if let some c := claim then
    checkClaim c particles events
    if let some assertion := c.cycle then
      let some actual := closure
        | throw s!"Line {assertion.line} — no closed cycle for {c.name}"
      unless actual.period == assertion.period do
        throw s!"Line {assertion.line} — {c.name} has period {actual.period}, expected {assertion.period}"
  return ⟨events, closure, claim⟩

def pointText (p : Point) : String := s!"({p.1}, {p.2.1}, {p.2.2})"

def showFrame (particles : List Particle) (trace : Trace) (tick : Nat) (labels : Labels) : String := Id.run do
  let mut paths := particles.map free
  for event in trace.events do
    if event.tick <= tick && !event.phases.isEmpty then paths := advancePaths paths [event]
  let terminal := trace.events.filter fun e => e.tick == tick && e.phases.isEmpty
  let mut parts := []
  for path in paths ++ terminal do
    for site in sitesAt path tick do
      if !path.phases.isEmpty && terminal.any (·.position == site.offset) then continue
      let members := site.members.map fun key => (labels.lookup key).getD key
      let point := pointText site.offset
      if path.isZero then
        let claim := trace.claim.filter fun c => sameGroup c.members path.members
        let symbol := (claim.map (·.symbol)).getD "0"
        parts := s!"{symbol} at {point}" :: parts
      else if path.phases.isEmpty || (path.members.length > 1 && (tick - path.tick) % path.phases.length == 0) then
        let names := String.intercalate " + " members
        let name := match trace.claim with
          | some c => if sameGroup c.members path.members then s!"{c.symbol} ({names})" else names
          | none => names
        let kind := if path.phases.isEmpty then "unresolved collision" else "collision"
        parts := s!"{name} at {point} [{kind}, mix {pointText path.total}]" :: parts
      else
        parts := s!"{String.intercalate " or " members} at {point}" :: parts
  return s!"{tick}: {String.intercalate ", " parts.reverse}"

/-- Stream requested ticks, or sample one period from each new encounter. -/
public def runScene (particles : List Particle) (trace : Trace) (ticks : Option Nat)
    (emit : String → IO Unit) (labels : Labels := []) : IO Unit := do
  let labels := labels.map fun (key, symbol) =>
    let word := (particles.find? (·.header.symbol == key)).bind (·.axisSymbol)
    (key, (word.map fun w => s!"{symbol} ({w})").getD symbol)
  let stop := (trace.events.find? (·.phases.isEmpty)).map (·.tick)
  let frame := fun t => emit (showFrame particles trace t labels)
  if let some n := ticks then
    for t in [:n] do
      if stop.any (t > ·) then break
      frame t
  else
    frame 0
    let mut last := 0
    for e in trace.events do
      for t in [e.tick:e.tick+e.phases.length+1] do
        if t > last && stop.all (t <= ·) then
          frame t
          last := t

end N
