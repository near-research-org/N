/- Inspect elaborated Lean types and emit typed expressions for Bend. -/
open Lean Meta Elab Command

namespace NLeanExtract

structure Bindings where
  reals : Array Expr := #[]
  premises : Array Expr := #[]
  arguments : Array String := #[]

def realType : Expr := mkConst ``Real

def realLetter (index : Nat) : String := String.singleton (Char.ofNat (97 + index))

def atom (e : Expr) (vars : Array Expr) : MetaM (Option String) := do
  if let some i := vars.idxOf? e then
    return some (realLetter i)
  if e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[1]! == mkNatLit 1 &&
    (← isDefEq e (← mkAppOptM ``OfNat.ofNat #[some realType, some (mkNatLit 1), none])) then
    return some "1"
  return none

def standardBinary (e : Expr) (op : Name) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity op 6 do return none
  let args := e.getAppArgs
  unless args[0]! == realType && args[1]! == realType && args[2]! == realType do return none
  let left := args[4]!
  let right := args[5]!
  if ← isDefEq e (← mkAppM op #[left, right]) then
    return some (left, right)
  return none

def signedAtom (e : Expr) (vars : Array Expr) : MetaM (Option String) := do
  if e.isAppOfArity ``Neg.neg 3 then
    let x := e.getAppArgs[2]!
    if e.getAppArgs[0]! == realType && (← isDefEq e (← mkAppM ``Neg.neg #[x])) then
      return (← atom x vars).map ("-" ++ ·)
    return none
  return (← atom e vars).map ("+" ++ ·)

partial def amount (e : Expr) (vars : Array Expr) : MetaM (Option (List String)) := do
  if let some (a, b) ← standardBinary e ``HAdd.hAdd then
    let some lhs ← amount a vars | return none
    let some rhs ← amount b vars | return none
    return some (lhs ++ rhs)
  if let some (a, b) ← standardBinary e ``HSub.hSub then
    let some lhs ← amount a vars | return none
    let some rhs ← atom b vars | return none
    return some (lhs ++ ["-" ++ rhs])
  return (← signedAtom e vars).map List.singleton

partial def exponential (e : Expr) (vars : Array Expr) : MetaM (Option (List String)) := do
  if let some (a, b) ← standardBinary e ``HMul.hMul then
    let some lhs ← exponential a vars | return none
    let some rhs ← exponential b vars | return none
    return some (lhs ++ rhs)
  unless e.isAppOfArity ``Real.exp 1 do return none
  return (← signedAtom e.getAppArgs[0]! vars).map List.singleton

def comparison (encode : Expr → Array Expr → MetaM (Option (List String)))
    (e : Expr) (vars : Array Expr) : MetaM (Option String) := do
  unless e.isAppOfArity ``Eq 3 && e.getAppArgs[0]! == realType do return none
  let some left ← encode e.getAppArgs[1]! vars | return none
  let some right ← encode e.getAppArgs[2]! vars | return none
  return some (String.intercalate " " left ++ "=" ++ String.intercalate " " right)

def record (name : String) (mode : String) (bindings : Bindings) (goal : Expr)
    (encode : Expr → Array Expr → MetaM (Option (List String))) : MetaM (Option String) := do
  let mut lines := #[]
  for premise in bindings.premises.push goal do
    let some line ← comparison encode premise bindings.reals | return none
    lines := lines.push line
  let text := String.intercalate ";" lines.toList
  -- N cannot declare an unused variable with a separately specified domain.
  unless (List.range bindings.reals.size).all (fun i => text.contains (Char.ofNat (97 + i))) do
    return none
  return some (String.intercalate "\t" [name, mode, String.intercalate "" bindings.arguments.toList, text])

partial def translate (name : String) (type : Expr) (bindings : Bindings)
    (specialize : Bool) : MetaM (Option String) := do
  match type with
  | .forallE binder domain body info =>
    if domain == realType && bindings.reals.size < 26 then
      withLocalDecl binder info domain fun x =>
        translate name (body.instantiate1 x)
          { bindings with
            reals := bindings.reals.push x
            arguments := bindings.arguments.push (realLetter bindings.reals.size) } specialize
    else if specialize && domain == mkSort 1 then
      translate name (body.instantiate1 realType) { bindings with arguments := bindings.arguments.push "R" } specialize
    else if specialize && info.isInstImplicit then
      let .some inst ← trySynthInstance domain | return none
      translate name (body.instantiate1 inst) { bindings with arguments := bindings.arguments.push "I" } specialize
    else if domain.isAppOfArity ``Eq 3 then
      withLocalDecl binder info domain fun h =>
        translate name (body.instantiate1 h)
          { bindings with
            premises := bindings.premises.push domain
            arguments := bindings.arguments.push "H" } specialize
    else
      return none
  | _ =>
    if let some row ← record name "real" bindings type exponential then
      return some row
    record name "amount" bindings type amount

def publicName (name : Name) : Bool :=
  !name.isInternal && (name.toString.splitOn ".").all fun part =>
    match part.toList with
    | first :: rest => first.isAlpha && first.isAscii &&
      rest.all (fun c => (c.isAlphanum && c.isAscii) || c == '_' || c == '\'')
    | [] => false

def supportedShape (type : Expr) : Bool :=
  let result := type.getForallBody
  result.isAppOfArity ``Eq 3 && [result.getAppArgs[1]!, result.getAppArgs[2]!].all fun side =>
    side.isBVar || side.isFVar ||
      [``HAdd.hAdd, ``HSub.hSub, ``Neg.neg, ``OfNat.ofNat, ``HMul.hMul, ``Real.exp].any side.isAppOf

def exportDecl (info : ConstantInfo) (specialize : Bool) : MetaM (Option String) := do
  unless publicName info.name && supportedShape info.type do return none
  if !specialize && !info.levelParams.isEmpty then return none
  let type := info.instantiateTypeLevelParams (info.levelParams.map (fun _ => .zero))
  withOptions (fun opts => maxHeartbeats.set opts 50000) do
    withCurrHeartbeats (translate info.name.toString type {} specialize)

elab "#n_extract" name:str : command => liftTermElabM do
  let n := name.getString.toName
  let some info := (← getEnv).find? n | throwError "Lean declaration {n} was not found"
  let some row ← exportDecl info false | throwError "{n} has a statement outside the N importer's supported fragment"
  IO.println ("NEXTRACT\t" ++ row)

elab "#n_extract_mathlib" : command => liftTermElabM do
  let env ← getEnv
  let mut rows := #[]
  let mut total := 0
  for (_, info) in env.constants do
    if let .thmInfo _ := info then
      total := total + 1
      try
        if let some row ← exportDecl info true then rows := rows.push row
      catch _ =>
        pure ()
  for row in rows.qsort (· < ·) do IO.println ("NEXTRACT\t" ++ row)
  IO.println s!"NEXTRACT_COUNT\t{total}"

end NLeanExtract
