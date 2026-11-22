namespace NStructure
open Lean

private def owner (env : Environment) (name : Name) : Option Name := do
  if isStructure env name then return name
  let ctor ← match env.find? name with
    | some (.ctorInfo _) => some name
    | _ => (env.getProjectionFnInfo? name).map (·.ctorName)
  let .ctorInfo constructor ← env.find? ctor | none
  guard (isStructure env constructor.induct)
  return constructor.induct

open Lean Elab Command in
elab "#n_import" name:str : command => do
  if let some origin := owner (← getEnv) name.getString.toName then
    liftTermElabM do
      let schema ← describe origin
      IO.println ("NEXTRACT\t" ++ origin.toString ++ "\tstructure\t" ++ schema.compress)
  else
    elabCommand (← `(#n_extract $name))

end NStructure
