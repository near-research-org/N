module

/-! Syntax only. Keep declarations, rows and comments in source order. -/

namespace N

/-- A declaration or a row under it. -/
public structure Row where
  /-- One-based source line. -/
  line : Nat
  /-- Imported name or identifier before `as` or `at`. Empty for a bare symbol. -/
  name : String
  /-- Alias, field value or coordinate triple. -/
  symbol : String
  /-- Full-line comments preceding this row. -/
  before : List String
  /-- End-of-line comment, including its delimiter. -/
  comment : String
  deriving Repr

/-- A header and the rows written beneath it, possibly empty. -/
public structure Block where
  /-- The subject as written in this block. -/
  header : Row
  /-- Fields or phases, in order. -/
  rows : List Row
  /-- A leading `dynamize` declares a primitive, unlike a phase table. -/
  isPrimitive : Bool := false
  deriving Repr

/-- The first field starts with `with`. Only primitives join later fields with `and`. -/
public def Block.fieldKeyword (b : Block) (first : Bool) : String :=
  if b.isPrimitive && !first then "and" else "with"

/-- Look up the first occurrence of a field. -/
public def Block.field (b : Block) (name : String) : Option String :=
  (b.rows.find? (·.name == name)).map (·.symbol)

/-- An unchecked pair of blocks. -/
public structure Program where
  /-- The `define` block. -/
  definition : Block
  /-- The `dynamize` block. -/
  dynamics : Block
  /-- Comments after the final row. -/
  trailing : List String
  deriving Repr

/-- A declared period is checked against the computed recurrence. -/
public structure CycleClaim where
  line : Nat
  period : Nat
  before : List String
  comment : String
  deriving Repr

/-- A named particle formed by a meeting. The inherited row is its dynamize header. -/
public structure Interaction extends Row where
  /-- One-based source line of the meeting under the header. -/
  meetingLine : Nat
  /-- Particle aliases in written order. -/
  members : List String
  /-- Expected meeting point. -/
  position : Int × Int × Int
  /-- Keep the original spelling of the origin when formatting. -/
  origin : Bool := false
  /-- Comments between the header and the meeting. -/
  meetingBefore : List String := []
  /-- End-of-line comment on the meeting. -/
  meetingComment : String := ""
  /-- A separate `at` row, including any comments attached to the coordinates. -/
  location : Option Row := none
  /-- Optional period assertion after the meeting. -/
  cycle : Option CycleClaim := none
  deriving Repr

/-- Source and compiled scenes share the same positive period syntax. -/
public def Interaction.withCycle (claim : Interaction) (line : Nat) (args : List String)
    (before : List String := []) (comment := "") : Except String Interaction := do
  if claim.cycle.isSome then throw s!"Line {line} — duplicate cycle assertion"
  let error := s!"Line {line} — expected cycle followed by a positive integer"
  let [value] := args | throw error
  let some period := value.toNat? | throw error
  if period == 0 then throw error
  return { claim with cycle := some ⟨line, period, before, comment⟩ }

/-- A collection of interactions draws its particles from a single import. -/
public inductive Document where
  | cycle (program : Program)
  | scene (definitions : List Block) (interaction : Option Interaction) (trailing : List String)
  | interactions (source : Row) (claims : List Interaction) (trailing : List String)

/-- A Lean-style identifier may end in one combining overline (U+0305). -/
public def identifier (text : String) : Bool :=
  match text.toList with
  | [] => false
  | c :: cs =>
    let rest := if cs.getLast? == some '̅' then cs.dropLast else cs
    Lean.isIdFirst c && rest.all Lean.isIdRest

/-- One lattice edge. The coordinate order is north, up, east. -/
public def direction? (text : String) : Option (Int × Int × Int) :=
  match text.toUpper with
  | "N" | "NORTH" | "X" | "+X" => some (1, 0, 0)
  | "S" | "SOUTH" | "X̅" | "-X" => some (-1, 0, 0)
  | "U" | "UP"    | "Y" | "+Y" => some (0, 1, 0)
  | "D" | "DOWN"  | "Y̅" | "-Y" => some (0, -1, 0)
  | "E" | "EAST"  | "Z" | "+Z" => some (0, 0, 1)
  | "W" | "WEST"  | "Z̅" | "-Z" => some (0, 0, -1)
  | _ => none

/-- The same direction diagnostic is used during parsing and verification. -/
public def expectedDirection (line : Nat) : String :=
  s!"Line {line} — expected Direction as N, S, U, D, E or W"

/-- The minus in a signed symbol such as -i belongs to the symbol, not its long name. -/
public def particleSymbol (text : String) : Bool :=
  identifier text || (text.startsWith "-" && identifier (text.drop 1).toString)

/-- A bit string in a notation keeps its leading zeros. -/
public def bitString (text : String) : Bool :=
  !text.isEmpty && text.toList.all (fun c => c == '0' || c == '1')

/-- A mask may also display a bit string. -/
public def maskSymbol (text : String) : Bool :=
  text == "?" || particleSymbol text || bitString text

/-- A composite alias can also be a compact signed pair such as i+k or -i-k. -/
public def compositeSymbol (text : String) : Bool :=
  maskSymbol text ||
    match (text.dropPrefix "-").toString.splitToList (fun c => c == '+' || c == '-') with
    | [a, b] => identifier a && identifier b
    | _ => false

/-- A position is the origin or three signed integers separated by commas. -/
public def position? (text : String) : Option (Int × Int × Int) := do
  if text == "Origin" then return (0, 0, 0)
  let [x, y, z] ← (text.splitOn ",").mapM fun value => do
    let value := value.trimAscii.toString
    if let some n := (value.dropPrefix "+").toString.toNat? then return (n : Int)
    value.toInt?
    | none
  return (x, y, z)

structure Line where
  indent : Nat
  keyword : String
  row : Row
  sceneField : Bool

-- The with row names the participants. Older scenes put the position on that same row.
def readMembers (line : Nat) (words : List String) : Except String (List String × Option String) := do
  let expected := s!"Line {line} — expected with <alias> and <alias>"
  let "with" :: words := words | throw expected
  let (aliases, point) := words.span (· != "at")
  let text := String.intercalate " " aliases
  let members := if point.isEmpty then text.splitOn " and "
    else (text.splitOn "+").map (·.trimAscii.toString)
  unless members.length >= 2 && members.all (fun m => m != "?" && maskSymbol m) do
    throw expected
  return (members, if point.isEmpty then none else some (String.intercalate " " point.tail))

-- A declaration is complete only after both its participants and its position.
inductive Pending where
  | participants (header : Row)
  | position (header : Row) (meeting : Row) (members : List String)

def readInteraction (header meeting : Row) (members : List String) (location : Option Row) :
    Except String Interaction := do
  let point := location.getD meeting
  let some position := position? point.symbol
    | throw s!"Line {point.line} — expected Origin or three integers separated by commas"
  return {
    toRow := header, meetingLine := meeting.line, members, position, location
    origin := point.symbol == "Origin", meetingBefore := meeting.before, meetingComment := meeting.comment
  }

def readLines (source : String) (repairIndent : Bool) :
    Except String (List Line × List Interaction × List String) := do
  let mut lines : List Line := []
  let mut comments := []
  let mut pending : Option Pending := none
  let mut claims : List Interaction := []
  let mut headerIndent := 0
  let mut primitives := false
  for (raw, i) in (source.splitOn "\n").zipIdx do
    let text := raw.trimAsciiEnd.toString
    let code := (text.splitOn "--").headD ""
    let comment := (text.drop code.length).toString
    let words := (code.splitToList Char.isWhitespace).filter (!·.isEmpty)
    if words.isEmpty then
      if !comment.isEmpty then comments := text :: comments
      continue
    let indent := (code.takeWhile Char.isWhitespace).positions.length
    -- A leading dynamize declares particles. After an import or a define
    -- the same keyword still introduces a meeting or a phase table.
    if lines.isEmpty then primitives := words.head? == some "dynamize"
    if let some clause := pending then
      pending := none
      match clause with
      | .participants header =>
        if !repairIndent && indent <= headerIndent then
          throw s!"Line {i+1} — indent with under dynamize"
        let (members, point) ← readMembers (i+1) words
        let meeting : Row := ⟨i+1, "with", point.getD "", comments.reverse, comment⟩
        if point.isSome then
          claims := (← readInteraction header meeting members none) :: claims
        else
          pending := some (.position header meeting members)
      | .position header meeting members =>
        let "at" :: coords := words | throw s!"Line {i+1} — expected at <position> after with"
        if !repairIndent && indent <= headerIndent then
          throw s!"Line {i+1} — indent at under dynamize"
        let point : Row := ⟨i+1, "at", String.intercalate " " coords, comments.reverse, comment⟩
        claims := (← readInteraction header meeting members (some point)) :: claims
      comments := []
      continue
    if let "cycle" :: args := words then
      let claim :: rest := claims | throw s!"Line {i+1} — expected a meeting before cycle"
      if !repairIndent && indent <= headerIndent then
        throw s!"Line {i+1} — indent cycle under dynamize"
      claims := (← claim.withCycle (i+1) args comments.reverse comment) :: rest
      comments := []
      continue
    -- Only an import can introduce several independent meetings.
    let imported := lines.head?.any (·.keyword == "import")
    if imported then
      unless words.head? == some "dynamize" do throw s!"Line {i+1} — expected dynamize after import"
    else if !claims.isEmpty then
      throw s!"Line {i+1} — expected end of scene after dynamize"
    let meeting := !primitives && words.head? == some "dynamize" &&
      (imported || lines.any (·.sceneField) || lines.countP (·.keyword == "define") > 1)
    let (keyword, name, symbol, sceneField) ← match words with
      | "import" :: target => do
        unless lines.isEmpty do throw s!"Line {i+1} — import must come first"
        let [name] := target | throw s!"Line {i+1} — expected import <name>"
        unless identifier name do throw s!"Line {i+1} — expected an import name"
        pure ("import", name, "", false)
      | ["dynamize", symbol] => do
        unless primitives && maskSymbol symbol do
          throw s!"Line {i+1} — expected a primitive symbol or <name> as <symbol>"
        pure ("dynamize", "", symbol, false)
      | "with" :: "Position" :: "at" :: values
      | "and" :: "Position" :: "at" :: values => do
        let value := String.intercalate " " values
        let some (x, y, z) := position? value
          | throw s!"Line {i+1} — expected Position at Origin or three integers separated by commas"
        pure (words.headD "", "Position", if value == "Origin" then value else s!"{x}, {y}, {z}", true)
      | ["with", "Direction", "as", value]
      | ["and", "Direction", "as", value] => do
        unless (value != "?" && maskSymbol value) || (direction? value).isSome do
          throw (expectedDirection (i+1))
        pure (words.headD "", "Direction", value, !identifier value)
      | [keyword, name, "as", "?"] => do
        -- Only aliases may be left open. Field values drive the model.
        let phase := keyword == "with" && name != "Position" && lines.any (·.keyword == "dynamize")
        unless identifier name && (keyword == "define" || keyword == "dynamize" || phase) do
          throw s!"Line {i+1} — expected ? only in place of a symbol"
        pure (keyword, name, "?", false)
      | [keyword, name, "as", symbol] => do
        let valid := if imported then compositeSymbol symbol
          else if primitives && keyword == "dynamize" then maskSymbol symbol
          else if meeting && name == "Zero" && symbol == "0" then true
          else if keyword == "define" then particleSymbol symbol else identifier symbol
        unless identifier name && valid do
          throw s!"Line {i+1} — expected two identifiers"
        pure (keyword, name, symbol, false)
      | _ => throw s!"Line {i+1} — unexpected input, expected <keyword> <name> as <alias>"
    let row : Row := ⟨i+1, name, symbol, comments.reverse, comment⟩
    let next := Line.mk indent keyword row sceneField
    -- A phase table takes named rows. Scenes and imports expect a meeting.
    if meeting then
      pending := some (.participants row)
      headerIndent := indent
    else
      lines := next :: lines
    comments := []
  match pending with
  | some (.participants header) => throw s!"Line {header.line} — expected a meeting under dynamize"
  | some (.position _ meeting _) => throw s!"Line {meeting.line} — expected at <position> after with"
  | none => pure ()
  return (lines.reverse, claims.reverse, comments.reverse)

/-- Read every declaration, retaining the legacy single define/dynamize grammar. -/
public def parseDocument (source : String) (repairIndent := false) : Except String Document := do
  let (lines, claims, trailing) ← readLines source repairIndent
  if let header :: _ := lines then
    if header.keyword == "import" then
      if claims.isEmpty then throw s!"Line {header.row.line} — expected dynamize after import"
      return .interactions header.row claims trailing
  let primitives := lines.head?.any (·.keyword == "dynamize")
  let cycle := !primitives && lines.any (·.keyword == "dynamize")
  let mut blocks : List (String × Block) := []
  let mut indent := 0
  for line in lines do
    let row := line.row
    if line.keyword == "with" || line.keyword == "and" then
      let (kind, b) :: rest := blocks | throw s!"Line {row.line} — expected define"
      let field := b.fieldKeyword b.rows.isEmpty
      unless line.keyword == field do throw s!"Line {row.line} — expected {field} under {kind}"
      if !repairIndent && line.indent <= indent then
        throw s!"Line {row.line} — indent {field} under {kind}"
      if cycle && line.sceneField then throw s!"Line {row.line} — unexpected particle field in cycle"
      if !cycle && row.name == "Position" && !line.sceneField then
        throw s!"Line {row.line} — expected Position at"
      blocks := (kind, { b with rows := row :: b.rows }) :: rest
    else
      let expected := if primitives || (cycle && !blocks.isEmpty) then "dynamize" else "define"
      if cycle && blocks.length >= 2 then throw s!"Line {row.line} — unexpected input"
      unless line.keyword == expected do throw s!"Line {row.line} — expected {expected}"
      indent := line.indent
      blocks := (line.keyword, ⟨row, [], primitives⟩) :: blocks
  let definitions := blocks.reverse.map fun (_, b) => { b with rows := b.rows.reverse }
  if definitions.isEmpty then throw "Expected define"
  if cycle then
    if !claims.isEmpty then throw "A phase table cannot also declare a particle meeting"
    let [d, t] := definitions | throw "Expected dynamize"
    return .cycle ⟨d, t, trailing⟩
  return .scene definitions claims.head? trailing

/-- Read a cycle for clients of the phase-table API. -/
public def parse (source : String) (repairIndent := false) : Except String Program := do
  let .cycle p ← parseDocument source repairIndent | throw "Expected dynamize"
  return p

end N
