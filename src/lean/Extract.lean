/- Inspect elaborated Lean types and emit typed expressions for Bend. -/
open Lean Meta Elab Command

namespace NLeanExtract

structure Bindings where
  reals : Array Expr := #[]
  premises : Array Expr := #[]
  arguments : Array String := #[]
  positive : Array String := #[]

def realType : Expr := mkConst ``Real

-- R, I, H, and P are argument tags in the interchange format.
def letters : Array Char := "abcdefghijklmnopqrstuvwxyzABCDEFGJKLMNOQSTUVWXYZ".toList.toArray

def realLetter (index : Nat) : String := String.singleton letters[index]!

def named (e : Expr) (vars : Array Expr) : Option String :=
  (vars.idxOf? e).map realLetter

def numeral (e : Expr) (n : Nat) : MetaM Bool := do
  unless e.isAppOfArity ``OfNat.ofNat 3 do return false
  unless e.getAppArgs[1]! == mkRawNatLit n do return false
  isDefEq e (← mkAppOptM ``OfNat.ofNat #[some realType, some (mkRawNatLit n), none])

def atom (e : Expr) (vars : Array Expr) : MetaM (Option String) := do
  if let some name := named e vars then return some name
  if ← numeral e 1 then return some "1"
  return none

def powerAtom (e : Expr) (vars : Array Expr) : MetaM (Option String) := do
  if e.isAppOfArity ``Real.exp 1 then
    if ← numeral e.getAppArgs[0]! 1 then return some "@"
  atom e vars

def standardBinary (e : Expr) (op : Name) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity op 6 do return none
  let args := e.getAppArgs
  unless args[0]! == realType && args[1]! == realType && args[2]! == realType do return none
  let left := args[4]!
  let right := args[5]!
  if ← isDefEq e (← mkAppM op #[left, right]) then
    return some (left, right)
  return none

def standardNegate (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``Neg.neg 3 do return none
  unless e.getAppArgs[0]! == realType do return none
  let x := e.getAppArgs[2]!
  if ← isDefEq e (← mkAppM ``Neg.neg #[x]) then return some x
  return none

structure Spin where
  base : Option String
  forward : Bool
  atom : String

def Spin.render (spin : Spin) : String :=
  spin.base.getD "" ++ (if spin.forward then "+" else "-") ++ spin.atom

def productSpins (left right : List Spin) : List Spin :=
  left.flatMap fun a => right.map fun b => ⟨none, a.forward == b.forward, a.atom ++ "*" ++ b.atom⟩

partial def signedSum (encode : Expr → Array Expr → MetaM (Option String))
    (e : Expr) (vars : Array Expr) (forward : Bool := true) : MetaM (Option (List Spin)) := do
  if let some (a, b) ← standardBinary e ``HMul.hMul then
    let some lhs ← signedSum encode a vars forward | return none
    let some rhs ← signedSum encode b vars | return none
    return some (productSpins lhs rhs)
  if let some (a, b) ← standardBinary e ``HAdd.hAdd then
    let some lhs ← signedSum encode a vars forward | return none
    let some rhs ← signedSum encode b vars forward | return none
    return some (lhs ++ rhs)
  if let some (a, b) ← standardBinary e ``HSub.hSub then
    let some lhs ← signedSum encode a vars forward | return none
    let some rhs ← signedSum encode b vars (!forward) | return none
    return some (lhs ++ rhs)
  if let some x ← standardNegate e then
    return ← signedSum encode x vars (!forward)
  return (← encode e vars).map (fun a => [⟨none, forward, a⟩])

def powerSpin (base : Option String) (exp : Expr) (vars : Array Expr) : MetaM (Option (List Spin)) := do
  return (← signedSum powerAtom exp vars).map (·.map fun spin => {spin with base})

def realPower (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.isAppOfArity ``Real.rpow 2 then return some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  standardBinary e ``HPow.hPow

partial def exponential (e : Expr) (vars : Array Expr) : MetaM (Option (List Spin)) := do
  if let some (a, b) ← standardBinary e ``HMul.hMul then
    let some lhs ← exponential a vars | return none
    let some rhs ← exponential b vars | return none
    return some (lhs ++ rhs)
  if e.isAppOfArity ``Real.exp 1 then return ← powerSpin none e.getAppArgs[0]! vars
  let some (base, exp) ← realPower e | return none
  let some name := named base vars | return none
  powerSpin (some name) exp vars

def orderHead (e : Expr) : Option (Name × String) :=
  if e.isAppOfArity ``LT.lt 4 then some (``LT.lt, "<")
  else if e.isAppOfArity ``LE.le 4 then some (``LE.le, "~")
  else none

def comparison (encode : Expr → Array Expr → MetaM (Option (List Spin)))
    (e : Expr) (vars : Array Expr) : MetaM (Option (String × List Spin × List Spin)) := do
  let args := e.getAppArgs
  if e.isAppOfArity ``Eq 3 then
    unless args[0]! == realType do return none
    let some left ← encode args[1]! vars | return none
    let some right ← encode args[2]! vars | return none
    return some ("=", left, right)
  let some (op, relation) := orderHead e | return none
  unless args[0]! == realType do return none
  unless ← isDefEq e (← mkAppM op #[args[2]!, args[3]!]) do return none
  let some left ← encode args[2]! vars | return none
  let some right ← encode args[3]! vars | return none
  return some (relation, left, right)

def record (name : String) (mode : String) (bindings : Bindings) (goal : Expr)
    (encode : Expr → Array Expr → MetaM (Option (List Spin))) (specialize : Bool) : MetaM (Option String) := do
  let mut lines := #[]
  let mut bases := #[]
  for premise in bindings.premises.push goal do
    let some (relation, left, right) ← comparison encode premise bindings.reals | return none
    for spin in left ++ right do
      if let some base := spin.base then
        unless bases.contains base do bases := bases.push base
    lines := lines.push (String.intercalate " " (left.map Spin.render) ++ relation ++
      String.intercalate " " (right.map Spin.render))
  -- All N turn sizes are positive. The exact importer preserves that domain
  -- in both directions. A catalog entry may specialize a universally bound
  -- real input to a positive turn size for use as a lemma.
  let names := (List.range bindings.reals.size).map realLetter
  unless specialize || (names.length == bindings.positive.size &&
      names.all bindings.positive.contains) do return none
  -- Retain the explicit positivity evidence used to normalize real powers.
  unless bases.all bindings.positive.contains do return none
  let text := String.intercalate ";" lines.toList
  unless names.all (fun name => text.contains name.toList.head!) do return none
  return some (String.intercalate "\t" [name, mode, String.intercalate "" bindings.arguments.toList, text])

def positiveBase (domain : Expr) (vars : Array Expr) : MetaM (Option String) := do
  unless domain.isAppOfArity ``LT.lt 4 do return none
  unless domain.getAppArgs[0]! == realType do return none
  let zero := domain.getAppArgs[2]!
  let base := domain.getAppArgs[3]!
  let some name := named base vars | return none
  if (← numeral zero 0) && (← isDefEq domain (← mkAppM ``LT.lt #[zero, base])) then return some name
  return none

partial def translate (name : String) (type : Expr) (bindings : Bindings)
    (specialize : Bool) : MetaM (Option String) := do
  match type with
  | .forallE binder domain body info =>
    if domain == realType && bindings.reals.size < letters.size then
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
    else if let some base ← positiveBase domain bindings.reals then
      withLocalDecl binder info domain fun h =>
        translate name (body.instantiate1 h)
          { bindings with
            positive := bindings.positive.push base
            arguments := bindings.arguments.push ("P" ++ base) } specialize
    else if (orderHead domain).isSome then
      withLocalDecl binder info domain fun h =>
        translate name (body.instantiate1 h)
          { bindings with
            premises := bindings.premises.push domain
            arguments := bindings.arguments.push "H" } specialize
    else
      return none
  | _ =>
    if let some row ← record name "real" bindings type exponential specialize then
      return some row
    record name "amount" bindings type (fun e vars => signedSum atom e vars) specialize

def publicName (name : Name) : Bool :=
  !name.isInternal && (name.toString.splitOn ".").all fun part =>
    match part.toList with
    | first :: rest => first.isAlpha && first.isAscii &&
      rest.all (fun c => (c.isAlphanum && c.isAscii) || c == '_' || c == '\'')
    | [] => false

def supportedShape (type : Expr) : Bool :=
  let result := type.getForallBody
  if result.isAppOfArity ``Eq 3 || (orderHead result).isSome then
    let offset := if result.isAppOfArity ``Eq 3 then 1 else 2
    [result.getAppArgs[offset]!, result.getAppArgs[offset + 1]!].all fun side =>
      side.isBVar || side.isFVar ||
        [``HAdd.hAdd, ``HSub.hSub, ``Neg.neg, ``OfNat.ofNat, ``HMul.hMul, ``HPow.hPow, ``Real.rpow, ``Real.exp].any side.isAppOf
  else false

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
  let mut exact := 0
  for (name, info) in env.constants do
    if let .thmInfo _ := info then
      unless env.isImportedConst name do continue
      total := total + 1
      try
        if let some row ← exportDecl info true then
          rows := rows.push row
          if (← exportDecl info false).isSome then exact := exact + 1
      catch _ =>
        pure ()
  for row in rows.qsort (· < ·) do IO.println ("NEXTRACT\t" ++ row)
  IO.println s!"NEXTRACT_COUNT\t{total}"
  IO.println s!"NEXTRACT_EXACT\t{exact}"

end NLeanExtract
