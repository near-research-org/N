module
public import Parser

/-! Format the two blocks independently, keeping comments and repeated phases. -/

namespace N

structure Layout where
  left : String
  right : String
  comment : String

def layout (indent : String) (line : String) : Except String Layout := do
  let (code, comment) := splitComment line
  match tokens code with
  | [] => return ⟨"", "", comment⟩
  | [keyword, name, "as", value] =>
    let pad := if keyword == "with" then indent else ""
    return ⟨pad ++ keyword ++ " " ++ name, value, comment⟩
  | _ => throw s!"Expected a row of the form '<keyword> <name> as <alias>' in {code}"

def formatBlock (indent : String) (lines : List String) : Except String String := do
  let rows ← lines.mapM (layout indent)
  let width := rows.foldl (fun n row => max n row.left.length) 0 + 4
  let render := fun (row : Layout) =>
    if row.left.isEmpty then row.comment
    else
      let spaces := String.ofList (List.replicate (width - row.left.length) ' ')
      let tail := if row.comment.isEmpty then "" else "  " ++ row.comment
      row.left ++ spaces ++ "as " ++ row.right ++ tail
  return String.intercalate "\n" (rows.map render)

/-- Normalize whitespace and check the result before returning it to the caller. -/
public def format (source : String) : Except String String := do
  let lines := (source.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let (fields, phases) := lines.span fun line =>
    (tokens (splitComment line).1).head? != some "dynamize"
  let result := (← formatBlock "  " fields) ++ "\n\n" ++ (← formatBlock "    " phases) ++ "\n"
  let _ ← parse result
  return result

end N
