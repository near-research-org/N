module
public import Parser

/-! Naming conventions are advisory. Aliases such as ζ and τ are unrestricted. -/

namespace N

def upperName (row : Row) : Option String := do
  guard (← row.name.toList.head?).isLower
  return s!"Line {row.line} — start {row.name} with an uppercase letter"

def fieldName (row : Row) : Option String := do
  guard (← row.name.toList.head?).isUpper
  return s!"Line {row.line} — start field {row.name} with a lowercase letter"

/-- Report naming conventions in source order. -/
public def lint (program : Program) : List String :=
  (upperName program.definition.header).toList ++
  program.definition.rows.filterMap fieldName ++
  (program.dynamics.header :: program.dynamics.rows).filterMap upperName

/-- Report each open alias at the line where it was written. -/
public def unknownAliases (aliases : List Row) : List String :=
  aliases.filterMap fun row => do
    guard (row.symbol == "?")
    let subject := if row.name.isEmpty then "" else " for " ++ row.name
    return s!"Line {row.line} — warning: missing symbol{subject}"

/-- Report unknown symbols throughout a document. -/
public def unknownWarnings (doc : Document) : List String :=
  unknownAliases <| match doc with
    | .cycle p => p.definition.header :: p.dynamics.header :: p.dynamics.rows
    | .scene definitions interaction _ =>
      definitions.map Block.header ++ interaction.toList.map Interaction.toRow
    | .interactions _ claims _ => claims.map Interaction.toRow

/-- Include advisory symbol warnings alongside existing naming checks. -/
public def lintDocument (doc : Document) : List String :=
  let style := match doc with
    | .cycle program => lint program
    | .scene definitions interaction _ =>
      (definitions.map Block.header ++ interaction.toList.map Interaction.toRow).filterMap upperName
    | .interactions _ claims _ => claims.filterMap (upperName ·.toRow)
  style ++ unknownWarnings doc

end N
