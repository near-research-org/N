module
public import Parser

/-! Align each block independently, preserving comments and repeated phases. -/

namespace N

def commentTail (text : String) := if text.isEmpty then "" else "  " ++ text

def spaces (n : Nat) := String.ofList (List.replicate n ' ')

def formatBlock (keyword : String) (b : Block) (scene := false) : List String :=
  -- Right-align the keywords so the names and fields start in the same column.
  let entries := (keyword, b.header) :: b.rows.zipIdx.map fun (row, i) =>
    let field := b.fieldKeyword (i == 0)
    (spaces (keyword.length - field.length) ++ field, row)
  let left := fun (entry : String × Row) => entry.1 ++ " " ++ entry.2.name
  let columns := fun entry => (left entry).toList.countP (· != '̅')
  let width := entries.foldl (fun n entry => max n (columns entry)) 0 + (if scene then 1 else 4)
  entries.flatMap fun entry =>
    let row := entry.2
    let link := if scene && row.name == "Position" && entry.1 != keyword then "at " else "as "
    let start := if row.name.isEmpty then keyword ++ " " else left entry ++ spaces (width - columns entry) ++ link
    row.before ++ [start ++ row.symbol ++ commentTail row.comment]

def formatInteraction (claim : Interaction) : List String :=
  let (x, y, z) := claim.position
  let point := if claim.origin then "Origin" else s!"{x}, {y}, {z}"
  let header := s!"dynamize {claim.name} as {claim.symbol}"
  let meeting := match claim.location with
    | some location =>
      [s!"    with {String.intercalate " and " claim.members}" ++ commentTail claim.meetingComment] ++
        location.before ++ [s!"      at {point}" ++ commentTail location.comment]
    | none => [s!"  with {String.intercalate " + " claim.members} at {point}" ++ commentTail claim.meetingComment]
  let cycle := claim.cycle.toList.flatMap fun c =>
    c.before ++ [s!"  cycle {c.period}" ++ commentTail c.comment]
  claim.before ++ [header ++ commentTail claim.comment] ++
    claim.meetingBefore ++ meeting ++ cycle

/-- Format syntactically complete source, including work that is awaiting verification. -/
public def format (source : String) : Except String String := do
  let (blocks, trailing) := match ← parseDocument source (repairIndent := true) with
    | .cycle p => ([formatBlock "define" p.definition, formatBlock "dynamize" p.dynamics], p.trailing)
    | .interactions header claims trailing =>
      let line := header.before ++ ["import " ++ header.name ++ commentTail header.comment]
      (line :: claims.map formatInteraction, trailing)
    | .scene definitions interaction trailing =>
      let particles := definitions.map fun b => formatBlock (if b.isPrimitive then "dynamize" else "define") b true
      (particles ++ interaction.toList.map formatInteraction, trailing)
  return String.intercalate "\n" (List.intercalate [""] blocks ++ trailing ++ [""])

end N
