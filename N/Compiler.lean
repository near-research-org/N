module
public import Parser
public import Verifier

/-! Instantiate the verifier on parsed text, then lower a checked cycle to one
emit instruction per phase. Particle scenes instead specify signed unit steps and integer positions. -/

namespace N

-- The tag separates a phase's unknown symbol from any literal spelling.
def known (text : String) := (text, false)

def same : Verifier.Compare (String × Bool) :=
  fun a b _ yes no => if a == b then yes else no

def rows (entries : List Row) : Verifier.Rows (String × Bool) :=
  fun step initial => entries.foldr (fun entry =>
    let symbol := if entry.symbol == "?" then (entry.name, true) else known entry.symbol
    step (known entry.name) symbol) initial

/-- Only successful verification constructs a checked, nonempty phase sequence. -/
public structure Verified where
  private mk ::
  /-- Initial fields and subject. -/
  definition : Block
  /-- Phase at tick zero. -/
  first : Row
  /-- Remaining phases, including repetitions. -/
  rest : List Row

/-- Reasons a syntactically complete declaration can fail verification. -/
public inductive Issue where
  | alias | fields | subject | empty | phases

/-- Supply concrete names and outcomes to the import-free verifier. -/
public def verify (p : Program) : Except Issue Verified :=
  let d := p.definition.header
  let t := p.dynamics.header
  match p.dynamics.rows with
  | [] => .error .empty
  | first :: rest =>
    Verifier.verify same (known d.name) (known d.symbol) (rows p.definition.rows)
      (known t.name) (known t.symbol) (rows p.dynamics.rows)
      (.ok ⟨p.definition, first, rest⟩)
      (.error .alias) (.error .fields) (.error .subject) (.error .phases)

/-- The machine emits a symbol per tick, then loops after its last instruction. -/
public structure Code where
  /-- One slot per tick, preserving repeated symbols. -/
  symbols : Array String
  /-- A loop always contains at least one instruction. -/
  nonempty : 0 < symbols.size

/-- Construct a cycle with a guaranteed first instruction. -/
public def Code.ofSymbols (first : String) (rest : List String) : Code :=
  ⟨(first :: rest).toArray, Nat.succ_pos rest.length⟩

/-- Build an indexed cycle without retaining source names or comments. -/
public def compile (p : Verified) : Code :=
  Code.ofSymbols p.first.symbol (p.rest.map Row.symbol)

/-- Magic and version of the standalone text instruction stream. -/
public def Code.header := "NVM 1"

/-- Serialize a cycle for playback without the original source. -/
public def Code.encode (code : Code) : String :=
  let body := code.symbols.toList.map ("emit " ++ ·)
  String.intercalate "\n" (header :: body ++ ["loop", ""])

/-- Integer lattice triples, ordered X, Y, Z. -/
public abbrev Point := Int × Int × Int

/-- The six colors, represented by their one-edge lattice steps. -/
public def axes : List Point :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

/-- Combined direction of two colors occupying the same point. -/
public def mix (a b : Point) : Point :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- One occupied offset, combining all paths that reach it on this tick. -/
public structure Site where
  /-- Position relative to the last meeting. -/
  offset : Point
  /-- Possible identities, in declaration order. -/
  members : List String
  /-- Possible last steps. -/
  directions : List Point
  deriving Repr

/-- Sum the steps taken since the last meeting. -/
public def displacement (steps : List Point) : Point :=
  steps.foldr mix (0, 0, 0)

/-- Keep just the set of steps taken so far. At most 64 subsets are needed. -/
public def subsets (steps : List Point) : List (List Point) :=
  steps.foldr (fun d paths => paths ++ paths.map (d :: ·)) [[]]

/-- Any member can be the last step. For every subset, adding it to the
    previous offset travels one edge and yields the same endpoint. -/
public theorem phase_closure :
    ((subsets axes).all fun used => used.all fun d =>
      d.1.natAbs + d.2.1.natAbs + d.2.2.natAbs == 1 &&
      mix (displacement (used.erase d)) d == displacement used) = true := by
  decide

def distinctAxes (steps : List Point) : Bool :=
  steps.length <= axes.length && steps.eraseDups.length == steps.length && steps.all axes.contains

/-- For a bound pair, apply s v conjugate(s) / 2 to each direction v, with s = a+b.
    In vector form this is (s·v)s - (s·s/2)v. Distinct signed axes give s·s = 2 or 0. -/
public def pairStep (a b : Point) : Point × Point :=
  let s := mix a b
  let dot := fun (v : Point) => s.1 * v.1 + s.2.1 * v.2.1 + s.2.2 * v.2.2
  let halfNormSq := dot s / 2
  let turn := fun (v : Point) =>
    let projected := dot v
    (projected * s.1 - halfNormSq * v.1,
     projected * s.2.1 - halfNormSq * v.2.1,
     projected * s.2.2 - halfNormSq * v.2.2)
  (turn a, turn b)

-- Compile a repeating pair only when the same step rule returns both
-- particles to a shared site with their original directions.
def pairPhases (left right : String × Point) : List (List Site) :=
  let (x, a) := left
  let (y, b) := right
  let (u, v) := pairStep a b
  if u == (0, 0, 0) && v == (0, 0, 0) then
    [[⟨(0, 0, 0), ["0"], [(0, 0, 0)]⟩]]
  else
    let (r, t) := pairStep u v
    let delta := mix a b
    if (r, t) != (a, b) || mix u r != delta || mix v t != delta then []
    else
      [[⟨(0, 0, 0), [x, y], [r, t]⟩],
       [⟨u, [x], [u]⟩, ⟨v, [y], [v]⟩]]

/-- Bound pairs iterate pairStep. Larger groups take every other step in any
    order, then their own. The pattern repeats translated by the whole sum. -/
public def phases (incoming : List (String × Point)) : List (List Site) :=
  let steps := incoming.map Prod.snd
  if !distinctAxes steps then []
  else if steps.length == 2 then
    incoming.head?.elim [] fun left => incoming.tail.head?.elim [] (pairPhases left)
  else
    let paths := subsets steps
    (List.range steps.length).map fun tick =>
      if tick == 0 then [⟨(0, 0, 0), incoming.map Prod.fst, steps⟩]
      else
        let layer := paths.filter (·.length == tick)
        (layer.map displacement).eraseDups.map fun offset =>
          let here := layer.filter (displacement · == offset)
          -- A path can belong to any identity whose own step is still unused.
          let members := incoming.filterMap fun (name, d) =>
            if here.any (fun used => !used.contains d) then some name else none
          let last := steps.filter fun d => here.any (·.contains d)
          ⟨offset, members, last⟩

/-- Opposites stay at the meeting. Perpendicular pairs exchange steps and rejoin. -/
public def pairCloses (a b : Point) : Bool :=
  let paths := phases [("A", a), ("B", b)]
  let sites := paths.map fun phase => phase.map fun s => (s.offset, s.members, s.directions)
  let delta := displacement [a, b]
  let (u, v) := pairStep a b
  let (r, t) := pairStep u v
  if delta == (0, 0, 0) then
    (u, v) == (delta, delta) && (r, t) == (u, v) &&
      sites == [[((0, 0, 0), ["0"], [(0, 0, 0)])]]
  else
    let merged := [((0, 0, 0), ["A", "B"], [a, b])]
    let split := [(b, ["A"], [b]), (a, ["B"], [a])]
    (u, v) == (b, a) && (r, t) == (a, b) && mix u r == delta && mix v t == delta &&
      sites == [merged, split]

/-- Check both orders of every distinct pair, including the three cancellations. -/
public theorem pair_cycle : (axes.all fun a => axes.all fun b => a == b || pairCloses a b) = true := by
  decide

/-- One particle from a scene declaration. -/
public structure Particle where
  /-- The source declaration. -/
  header : Row
  /-- Tick-zero position. -/
  position : Point
  /-- Unit step per tick. -/
  direction : Point
  /-- A direction word shared by several particles in a notation. -/
  axisSymbol : Option String := none

/-- Check particle fields and compile all declarations together. -/
public def compileScene (definitions : List Block) : Except String (List Particle) := do
  if definitions.isEmpty then throw "Expected at least one particle"
  -- A question mark is a display value, never a shared identity. Choose private
  -- keys disjoint from every declared name and alias, including user underscores.
  let headers := definitions.map (·.header)
  let reserved := headers.flatMap fun h => [h.name, h.symbol]
  let definitions := definitions.map fun b =>
    if b.header.symbol != "?" then b else
    let key := (List.range (reserved.length + 1)).foldl
      (fun key _ => if reserved.contains key then key ++ "_" else key) ("_unknown" ++ toString b.header.line)
    { b with header := { b.header with symbol := key } }
  -- An unnamed declaration has only its symbol for identity.
  let headers := definitions.map fun b =>
    let h := b.header
    if h.name.isEmpty then { h with name := h.symbol } else h
  unless Verifier.validFields same (rows headers) Bool true false &&
      Verifier.validPhases same (rows headers) Bool true false do
    throw "Particle names and symbols must be distinct"
  definitions.mapM fun b => do
    let h := b.header
    unless particleSymbol h.symbol do throw s!"Line {h.line} — expected a particle alias"
    if h.name == h.symbol then throw s!"Line {h.line} — choose a distinct alias"
    unless b.rows.length == 2 && Verifier.validFields same (rows b.rows) Bool true false do
      throw s!"Line {h.line} — expected one Direction and one Position"
    let some heading := b.rows.find? (·.name == "Direction")
      | throw (expectedDirection h.line)
    let some direction := direction? heading.symbol
      | throw (expectedDirection heading.line)
    let some position := (b.field "Position").bind position?
      | throw s!"Line {h.line} — expected Position at Origin or three integers"
    return { header := h, position, direction }

/-- Start each imported primitive one edge before its meeting, in written order.
    The original scene retains its own starting positions. -/
public def instantiate (primitives : List Particle) (claim : Interaction) : Except String (List Particle) := do
  let members := claim.members
  unless members.length >= 2 && members.length <= axes.length && members.eraseDups == members do
    throw s!"Line {claim.meetingLine} — expected two to six distinct primitive aliases"
  let (x, y, z) := claim.position
  let particles ← members.mapM fun alias => do
    let some p := primitives.find? (·.header.symbol == alias)
      | throw s!"Line {claim.meetingLine} — unknown primitive {alias}"
    let (dx, dy, dz) := p.direction
    return { p with header := { p.header with line := claim.meetingLine }, position := (x - dx, y - dy, z - dz) }
  unless distinctAxes (particles.map Particle.direction) do
    throw s!"Line {claim.meetingLine} — expected distinct primitive directions"
  return particles

-- Require a one-to-one match independent of declaration order.
def alignDeclarations {α β : Type} (base : List α) (entries : List β)
    (header : β → Row) (matchesBase : α → β → Bool)
    (sharedZero := false) : Except String (List β) := do
  unless entries.length == base.length do throw "Expected one declaration per base entry"
  let mut seen : List Row := []
  for entry in entries do
    let r := header entry
    let others := if sharedZero && r.name == "Zero" then seen.filter (·.name != "Zero") else seen
    if !r.name.isEmpty && others.any (·.name == r.name) then
      throw s!"Line {r.line} — duplicate declaration for {r.name}"
    if r.symbol != "?" && others.any (·.symbol == r.symbol) then
      throw s!"Line {r.line} — duplicate display symbol {r.symbol}"
    let [_] := base.filter (matchesBase · entry)
      | throw s!"Line {r.line} — expected a unique base declaration for {if r.name.isEmpty then r.symbol else r.name}"
    seen := r :: seen
  base.mapM fun item => do
    let [entry] := entries.filter (matchesBase item)
      | throw "Expected one declaration per base entry"
    return entry

/-- Canonical aliases paired with the particle symbols used by imports. -/
public abbrev Labels := List (String × String)

/-- Bit strings identify particles. The word in Direction can repeat across axes. -/
public def directionWord (symbol word : String) : Bool :=
  (bitString symbol || symbol == "?") && identifier word && (direction? word).isNone

/-- Resolve each declaration to a unique base particle. -/
public def applyMask (particles : List Particle) (definitions : List Block) :
    Except String (List Particle × Labels) := do
  -- New names and bare symbols identify a particle by its unique starting site.
  let names := particles.map (·.header.name)
  let entries ← alignDeclarations particles definitions Block.header fun p b =>
    if !b.header.name.isEmpty && names.contains b.header.name then b.header.name == p.header.name
    else (b.field "Position").bind position? == some p.position
  let pairs ← (particles.zip entries).mapM fun (p, b) => do
    let h := b.header
    let some d := b.field "Direction" | throw (expectedDirection h.line)
    let subject := if h.name.isEmpty then h.symbol else h.name
    unless b.isPrimitive && b.rows.length == 2 && (b.field "Position").bind position? == some p.position do
      throw s!"Line {h.line} — expected the same position for {subject} as in the base file"
    let axisSymbol := if directionWord h.symbol d then some d else none
    unless d == h.symbol || axisSymbol.isSome || direction? d == some p.direction do
      throw s!"Line {h.line} — expected the same direction for {subject} as in the base file"
    return ({ p with header := { h with symbol := p.header.symbol }, axisSymbol }, (p.header.symbol, h.symbol))
  return pairs.unzip

/-- Check meetings in the selected notation and retain the canonical member identities. -/
public def maskInteractions (claims displayed : List Interaction) (labels : Labels) :
    Except String (List Interaction) := do
  -- Different pairs can share the same result. Match those by their inputs.
  let inputs := fun (c : Interaction) => c.members.map fun key => (labels.lookup key).getD key
  let entries ← alignDeclarations claims displayed Interaction.toRow (sharedZero := true)
    (fun c d => c.name == d.name && (c.name != "Zero" || inputs c == d.members))
  (claims.zip entries).mapM fun (c, d) => do
    unless d.members == inputs c && d.position == c.position do
      throw s!"Line {d.meetingLine} — expected the same meeting for {d.name} as in the base file"
    unless d.cycle.map CycleClaim.period == c.cycle.map CycleClaim.period do
      throw s!"Line {d.line} — expected the same cycle for {d.name} as in the base file"
    return { d with members := c.members }

/-- Keep the mask separate from particle identities and the optional meeting. -/
public def encodeScene (particles : List Particle) (claim : Option Interaction := none)
    (labels : Labels := []) : String :=
  let triple := fun (p : Point) => s!"{p.1},{p.2.1},{p.2.2}"
  let body := particles.map fun p =>
    s!"particle {p.header.symbol} {triple p.position} {triple p.direction}"
  let display := labels.map fun (key, symbol) =>
    let word := (particles.find? (·.header.symbol == key)).bind (·.axisSymbol)
    s!"label {key} {symbol}" ++ (word.map (" " ++ ·)).getD ""
  let meeting := claim.toList.flatMap fun c =>
    s!"dynamize {c.name} {c.symbol} {triple c.position} {String.intercalate " " c.members}" ::
      c.cycle.toList.map fun assertion => s!"cycle {assertion.period}"
  String.intercalate "\n" ("NVM scene 1" :: body ++ display ++ meeting ++ [""])

end N
