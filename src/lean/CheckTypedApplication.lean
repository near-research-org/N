namespace NTypedReplay
open Lean Meta

-- N supplies the theorem, orientation, and possible local arguments.
-- Unification checks the instantiation against the complete dependent types.
private partial def arguments (xs locals : Array Expr) (index : Nat)
    (choices : List (List Nat)) : MetaM Bool := do
  match choices with
  | [] =>
    if index != xs.size then return false
    for x in xs do
      if (← instantiateMVars x).hasMVar then return false
    return true
  | allowed :: rest =>
    let some x := xs[index]? | return false
    if (← instantiateMVars x).hasMVar then
      for i in allowed do
        let some localArg := locals[i]? | continue
        let saved ← saveState
        if (← isDefEq (← inferType x) (← inferType localArg)) && (← isDefEq x localArg) then
          if ← arguments xs locals (index+1) rest then return true
        saved.restore
    -- Later dependent arguments may determine this parameter.
    arguments xs locals (index+1) rest

private def application (goal : Expr) (name : Name) (reverse : Bool)
    (choices : List (List Nat)) : MetaM (Option Expr) :=
  forallTelescope goal fun locals target => do
    let c ← mkConstWithFreshMVarLevels name
    let (xs, _, result) ← forallMetaTelescopeReducing (← inferType c)
    let iff := target.isAppOfArity ``Iff 2
    let both := target.isAppOfArity ``And 2
    let either := target.isAppOfArity ``Or 2
    let expected ← if !reverse then pure target else if iff || both || either then
      pure (mkApp2 target.getAppFn target.getAppArgs[1]! target.getAppArgs[0]!)
    else if let some (_, lhs, rhs) := target.eq? then mkEq rhs lhs else return none
    unless ← isDefEq result expected do return none
    unless ← arguments xs locals 0 (if xs.isEmpty && choices == [[]] then [] else choices) do return none
    let p ← instantiateMVars (mkAppN c xs)
    if p.hasMVar then return none
    let p ← if !reverse then pure p else if iff then mkAppM ``Iff.symm #[p]
             else if both then mkAppM ``And.symm #[p] else if either then mkAppM ``Or.symm #[p] else mkEqSymm p
    return some (← mkLambdaFVars locals p)

private def decodePlan (text : String) : Option (Name × Bool × List (List Nat)) := do
  let [codes, direction, arguments] := text.splitOn "~" | none
  let chars ← (codes.splitOn ",").mapM fun s => Char.ofNat <$> s.toNat?
  guard (direction == "0" || direction == "1")
  let choices ← (arguments.splitOn ";").mapM fun arg =>
    if arg.isEmpty then some [] else (arg.splitOn ",").mapM String.toNat?
  return ((String.ofList chars).toName, direction == "1", choices)

def certify (scopeName : Name) (required : Bool)
    (encoded : String) : MetaM Unit := do
  let info ← getConstInfo (scopeName ++ `Scope1.statement)
  let some statement := info.value? | throwError "missing typed N statement"
  let result := statement.getForallBody.consumeMData
  let proved := scopeName ++ (if result.isAppOfArity ``Iff 2 then `Scope1.proves_iff
    else if result.isAppOfArity ``And 2 then `Scope1.proves_and
    else if result.isAppOfArity ``Exists 2 then `Scope1.proves_exists
    else if result.isAppOfArity ``Or 2 then `Scope1.proves_or else `Scope1.proves_equality)
  if (← getEnv).contains proved then return
  for plan in encoded.splitOn "|" do
    let some (name, reverse, choices) := decodePlan plan | continue
    let saved ← saveState
    try
      if let some proof ← application statement name reverse choices then
        addDecl (.thmDecl { name := proved, levelParams := info.levelParams,
                            type := statement, value := proof })
        logInfo m!"N applied {name}"
        return
    catch _ => pure ()
    saved.restore
  if required then throwError "N found no checked application for this typed conjecture"

end NTypedReplay
