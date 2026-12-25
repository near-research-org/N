module
public import Verifier

/-! Read one N definition and its phase table as data. The parser supplies
concrete names and rows to the representation-independent verifier. -/

namespace N

/-- A `with … as …` row in the source. -/
public abbrev Row := String × String

-- Supply text equality and a fold over the rows. The verifier owns the rules.
def same : Verifier.Compare String :=
  fun a b _ yes no => if a == b then yes else no

def rows (entries : List Row) : Verifier.Rows String :=
  fun step initial => entries.foldr (fun entry => step entry.1 entry.2) initial

/-- Check the initial fields of a definition. -/
public def validFields (fields : List Row) : Bool :=
  Verifier.validFields same (rows fields) Bool true false

/-- Check phase names and aliases without changing their order. -/
public def validPhases (phases : List Row) : Bool :=
  Verifier.validPhases same (rows phases) Bool true false

/-- Initial data supplied by `define`. -/
public structure Definition where
  /-- Full name. -/
  name : String
  /-- Short alias. -/
  symbol : String
  /-- Initial field values. -/
  fields : List Row
  deriving Repr

/-- Look up a field by name. -/
public def Definition.field (d : Definition) (name : String) : Option String :=
  d.fields.lookup name

/-- Check the subject of the `dynamize` block. -/
public def Definition.matches (d : Definition) (name symbol : String) : Bool :=
  Verifier.matches same d.name d.symbol name symbol Bool true false

/-- Nonempty phase sequence. Repeated rows occupy separate ticks. -/
public structure Dynamics where
  /-- Phase at tick zero. -/
  first : Row
  /-- Subsequent phases. -/
  rest : List Row
  deriving Repr

/-- Ticks in one cycle. -/
public abbrev Dynamics.period (d : Dynamics) : Nat := d.rest.length + 1

/-- Select a row by tick, wrapping at the end. -/
@[expose] public def Dynamics.atTick (d : Dynamics) (tick : Nat) : Row :=
  (d.first :: d.rest).get ⟨tick % d.period, Nat.mod_lt _ (Nat.succ_pos d.rest.length)⟩

/-- A definition together with its checked cycle. -/
public structure Program where
  /-- The named initial values. -/
  definition : Definition
  /-- The ordered phase table. -/
  dynamics : Dynamics
  deriving Repr

structure Line where
  number : Nat
  indent : Nat
  words : List String

/-- Split a source line into code and its trailing comment, including the delimiter. -/
public def splitComment (line : String) : String × String :=
  let code := (line.splitOn "--").headD ""
  (code, (line.drop code.length).toString)

/-- Read the tokens before a comment. -/
public def tokens (code : String) : List String :=
  (code.splitToList Char.isWhitespace).filter (!·.isEmpty)

def readLine (entry : String × Nat) : Option Line := do
  let text := (splitComment entry.1).1
  let words := tokens text
  if words.isEmpty then none
  else some ⟨entry.2 + 1, (text.takeWhile Char.isWhitespace).positions.length, words⟩

def identifier (text : String) : Bool :=
  match text.toList with
  | [] => false
  | c :: cs => Lean.isIdFirst c && cs.all Lean.isIdRest

def readRow (keyword : String) (line : Line) : Except String Row :=
  match line.words with
  | [word, name, "as", symbol] =>
    if word == keyword && identifier name && identifier symbol then .ok (name, symbol)
    else .error s!"Line {line.number} — expected {keyword} <name> as <alias>"
  | _ => .error s!"Line {line.number} — expected {keyword} <name> as <alias>"

def block (keyword : String) (lines : List Line) :
    Except String (Row × List Row × List Line) := do
  let header :: tail := lines | throw s!"Expected {keyword}"
  let subject ← readRow keyword header
  let (body, rest) := tail.span (·.indent > header.indent)
  return (subject, ← body.mapM (readRow "with"), rest)

/-- Parse a complete .n program. Never evaluate source as Lean code. -/
public def parse (source : String) : Except String Program := do
  let lines := (source.splitOn "\n").zipIdx.filterMap readLine
  let ((name, symbol), fields, remaining) ← block "define" lines
  if name == symbol then throw "Choose a distinct alias for the definition"
  unless validFields fields do throw "Expected one or more fields with distinct names"
  let d : Definition := ⟨name, symbol, fields⟩
  let ((subject, alias), phases, extra) ← block "dynamize" remaining
  unless d.matches subject alias do throw s!"Expected dynamize {name} as {symbol}"
  if let line :: _ := extra then throw s!"Line {line.number} — unexpected input"
  let first :: rest := phases | throw "Expected at least one phase"
  unless validPhases phases do throw "Each phase name and symbol must always occur together"
  return ⟨d, first, rest⟩

end N
