/- Inspect elaborated Lean types and emit typed expressions for Bend. -/
open Lean Meta Elab Command

namespace NLeanExtract

structure Bindings where
  reals : Array Expr := #[]
  premises : Array Expr := #[]
  arguments : Array String := #[]
  positive : Array String := #[]

def realType : Expr := mkConst ``Real

-- Largest immediate Nat in the Bend runtime used by the size decoder.
def maxSizeLiteral : Nat := 2^48 - 1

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
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let .lit (.natVal n) := e.getAppArgs[1]! | return none
    if n > 0 && n ≤ maxSizeLiteral && (← numeral e n) then return some (toString n)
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
  left.flatMap fun a => right.map fun b => ⟨none, a.forward == b.forward, a.atom ++ "." ++ b.atom ++ ".*"⟩

def magnitude (spins : List Spin) : Option (String × Bool) :=
  match spins with
  | [] => none
  | first :: rest =>
    if rest.all (fun s => s.forward == first.forward) then
      some (rest.foldl (fun acc s => acc ++ "." ++ s.atom ++ ".+") first.atom, first.forward)
    else none

def naturalPower (e : Expr) : MetaM (Option (Expr × Nat)) := do
  unless e.isAppOfArity ``HPow.hPow 6 do return none
  let args := e.getAppArgs
  unless args[0]! == realType && args[1]! == mkConst ``Nat && args[2]! == realType do return none
  let base := args[4]!
  let power := args[5]!
  let some n ← getNatValue? power | return none
  unless n ≤ maxSizeLiteral do return none
  if ← isDefEq e (← mkAppM ``HPow.hPow #[base, power]) then return some (base, n)
  return none

def standardInv (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``Inv.inv 3 do return none
  let args := e.getAppArgs
  unless args[0]! == realType do return none
  let x := args[2]!
  if ← isDefEq e (← mkAppM ``Inv.inv #[x]) then return some x
  return none

partial def signedSum (encode : Expr → Array Expr → MetaM (Option String))
    (e : Expr) (vars : Array Expr) (allowZero : Bool) (forward : Bool := true) : MetaM (Option (List Spin)) := do
  if allowZero && (← numeral e 0) then return some []
  if let some (base, n) ← naturalPower e then
    if n == 1 then return ← signedSum encode base vars allowZero forward
    let some terms ← signedSum encode base vars allowZero | return none
    let some (size, sign) := magnitude terms | return none
    -- Exponentiation of positive magnitudes needs no sign split.
    unless sign do return none
    return some [⟨none, forward, size ++ ".^" ++ toString n⟩]
  if let some (a, b) ← standardBinary e ``HDiv.hDiv then
    let some numerator ← signedSum encode a vars allowZero forward | return none
    let some denominator ← signedSum encode b vars allowZero | return none
    let some (size, sign) := magnitude denominator | return none
    return some (productSpins numerator [⟨none, sign, size ++ ".!"⟩])
  if let some arg ← standardInv e then
    let some terms ← signedSum encode arg vars allowZero | return none
    let some (size, sign) := magnitude terms | return none
    return some [⟨none, forward == sign, size ++ ".!"⟩]
  if let some (a, b) ← standardBinary e ``HMul.hMul then
    let some lhs ← signedSum encode a vars allowZero forward | return none
    let some rhs ← signedSum encode b vars allowZero | return none
    return some (productSpins lhs rhs)
  if let some (a, b) ← standardBinary e ``HAdd.hAdd then
    let some lhs ← signedSum encode a vars allowZero forward | return none
    let some rhs ← signedSum encode b vars allowZero forward | return none
    return some (lhs ++ rhs)
  if let some (a, b) ← standardBinary e ``HSub.hSub then
    let some lhs ← signedSum encode a vars allowZero forward | return none
    let some rhs ← signedSum encode b vars allowZero (!forward) | return none
    return some (lhs ++ rhs)
  if let some x ← standardNegate e then
    return ← signedSum encode x vars allowZero (!forward)
  return (← encode e vars).map (fun a => [⟨none, forward, a⟩])

def powerSpin (base : Option String) (exp : Expr) (vars : Array Expr) : MetaM (Option (List Spin)) := do
  return (← signedSum powerAtom exp vars false).map (·.map fun spin => {spin with base})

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

def orderHead (e : Expr) : Option (Name × String × Bool) :=
  if e.isAppOfArity ``LT.lt 4 then some (``LT.lt, "<", false)
  else if e.isAppOfArity ``LE.le 4 then some (``LE.le, "~", false)
  else if e.isAppOfArity ``GT.gt 4 then some (``GT.gt, "<", true)
  else if e.isAppOfArity ``GE.ge 4 then some (``GE.ge, "~", true)
  else none

def absArg (e : Expr) : Option Expr :=
  if e.isAppOfArity ``abs 3 && e.getAppArgs[0]! == realType then
    some e.getAppArgs[2]!
  else none

def connective (e : Expr) : Option String :=
  if e.isAppOfArity ``Iff 2 then some "|"
  else if e.isAppOfArity ``And 2 then some "&"
  else none

def negatedAtom (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Not 1 then some e.getAppArgs[0]!
  else if e.isAppOfArity ``Ne 3 then some (mkApp3 (mkConst ``Eq e.getAppFn.constLevels!)
      e.getAppArgs[0]! e.getAppArgs[1]! e.getAppArgs[2]!)
  else none

def connective (e : Expr) : Option String :=
  if e.isAppOfArity ``Iff 2 then some "|"
  else if e.isAppOfArity ``And 2 then some "&"
  else none

def negatedAtom (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Not 1 then some e.getAppArgs[0]!
  else if e.isAppOfArity ``Ne 3 then some (mkApp3 (mkConst ``Eq e.getAppFn.constLevels!)
      e.getAppArgs[0]! e.getAppArgs[1]! e.getAppArgs[2]!)
  else none

def comparison (encode : Expr → Array Expr → MetaM (Option (List Spin)))
    (e : Expr) (vars : Array Expr) : MetaM (Option (String × List Spin × List Spin)) := do
  let negated := negatedAtom e
  let e := negated.getD e
  let args := e.getAppArgs
  if e.isAppOfArity ``Eq 3 then
    unless args[0]! == realType do return none
    let some left ← encode args[1]! vars | return none
    let some right ← encode args[2]! vars | return none
    return some (if negated.isSome then "#" else "=", left, right)
  let some (op, relation, flipped) := orderHead e | return none
  unless args[0]! == realType do return none
  unless ← isDefEq e (← mkAppM op #[args[2]!, args[3]!]) do return none
  let lhsExpr := if flipped then args[3]! else args[2]!
  let rhsExpr := if flipped then args[2]! else args[3]!
  let some left ← encode lhsExpr vars | return none
  let some right ← encode rhsExpr vars | return none
  let mark := if negated.isSome then (if relation == "<" then "?" else "%") else relation
  return some (mark, left, right)

private def renderSpins (spins : List Spin) : String :=
  if spins.isEmpty then "+1 -1" else String.intercalate " " (spins.map Spin.render)

def expandAbsComparison (e : Expr) : Option (Expr × Expr) := do
  let some (_, relation, flipped) := orderHead e | none
  guard (e.getAppArgs[0]! == realType)
  let lhs := if flipped then e.getAppArgs[3]! else e.getAppArgs[2]!
  let rhs := if flipped then e.getAppArgs[2]! else e.getAppArgs[3]!
  let some inner := absArg lhs | none
  let opName := if relation == "<" then ``LT.lt else ``LE.le
  let inst := e.getAppArgs[1]!
  let upper := mkApp4 (mkConst opName e.getAppFn.constLevels!) realType inst inner rhs
  let negRhs := mkApp3 (mkConst ``Neg.neg [Level.zero]) realType (mkConst ``Real.instNeg) rhs
  let lower := mkApp4 (mkConst opName e.getAppFn.constLevels!) realType inst negRhs inner
  return (upper, lower)

partial def formula (encode : Expr → Array Expr → MetaM (Option (List Spin)))
    (e : Expr) (vars : Array Expr) : MetaM (Option (String × List String)) := do
  if e.isAppOfArity ``Or 2 then
    let some (left, lb) ← formula encode e.getAppArgs[0]! vars | return none
    let some (right, rb) ← formula encode e.getAppArgs[1]! vars | return none
    return some (left ++ "," ++ right ++ ",or", lb ++ rb)
  let some (relation, left, right) ← comparison encode e vars | return none
  return some (renderSpins left ++ relation ++ renderSpins right, (left ++ right).filterMap (·.base))

def record (name : String) (mode : String) (bindings : Bindings) (goal : Expr)
    (encode : Expr → Array Expr → MetaM (Option (List Spin))) (specialize : Bool) : MetaM (Option String) := do
  let mut lines := #[]
  let mut bases := #[]
  let (paired, conclusions) := match connective goal with
    | some sep => (some sep, goal.getAppArgs)
    | none =>
      match expandAbsComparison goal with
      | some (upper, lower) => (some "&", #[upper, lower])
      | none => (none, #[goal])
  for premise in bindings.premises ++ conclusions do
    let some (text, names) ← formula encode premise bindings.reals | return none
    for base in names do
      unless bases.contains base do bases := bases.push base
    lines := lines.push text
  -- Lossy Lean-to-N translation: preserve the mathematical relation in pure .n
  -- without requiring artificial positivity witnesses on non-base amount variables.
  let names := (List.range bindings.reals.size).map realLetter
  -- Retain the explicit positivity evidence used to normalize real powers.
  unless bases.all bindings.positive.contains do return none
  let text := match paired with
    | none => String.intercalate ";" lines.toList
    | some separator => String.intercalate ";" lines.pop.toList ++ separator ++ lines.back!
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
    else if (orderHead domain).isSome || (negatedAtom domain).isSome || domain.isAppOfArity ``Or 2 then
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
    record name "amount" bindings type (fun e vars => signedSum atom e vars true) specialize

def publicName (name : Name) : Bool :=
  !name.isInternal && (name.toString.splitOn ".").all fun part =>
    match part.toList with
    | first :: rest => first.isAlpha && first.isAscii &&
      rest.all (fun c => (c.isAlphanum && c.isAscii) || ('₀' ≤ c && c ≤ '₉') || c == '_' || c == '\'')
    | [] => false

partial def supportedAtom (result : Expr) : Bool :=
  if result.isAppOfArity ``Or 2 then result.getAppArgs.all supportedAtom else
  let result := (negatedAtom result).getD result
  if result.isAppOfArity ``Eq 3 || (orderHead result).isSome then
    let offset := if result.isAppOfArity ``Eq 3 then 1 else 2
    [result.getAppArgs[offset]!, result.getAppArgs[offset + 1]!].all fun side =>
      side.isBVar || side.isFVar ||
        [``HAdd.hAdd, ``HSub.hSub, ``Neg.neg, ``OfNat.ofNat, ``HMul.hMul, ``HDiv.hDiv, ``Inv.inv, ``HPow.hPow, ``Real.rpow, ``Real.exp, ``abs].any side.isAppOf
  else false

def supportedShape (type : Expr) : Bool :=
  let result := type.getForallBody
  if (connective result).isSome then result.getAppArgs.all supportedAtom
  else supportedAtom result

def exportDecl (info : ConstantInfo) (specialize : Bool) : MetaM (Option String) := do
  unless publicName info.name && supportedShape info.type do return none
  if !specialize && !info.levelParams.isEmpty then return none
  let type := info.instantiateTypeLevelParams (info.levelParams.map (fun _ => .zero))
  withOptions (fun opts => maxHeartbeats.set opts 50000) do
    withCurrHeartbeats (translate info.name.toString type {} specialize)

-- A signed amount observation denotes an actual real-valued function. The
-- output may be zero or negative without introducing a zero-sized N turn.
private def additiveDefinition (info : ConstantInfo) : MetaM (Option String) := do
  let .defnInfo d := info | return none
  unless d.safety == .safe && d.levelParams.isEmpty && d.type.isForall do return none
  forallTelescope d.type fun xs result => do
    unless result == realType && xs.size ≤ letters.size do return none
    for x in xs do unless (← inferType x) == realType do return none
    let value ← zetaReduce (mkAppN d.value xs).headBeta
    let some terms ← signedSum atom value xs true | return none
    let mut total := 0
    let names := (letters.extract 0 xs.size).qsort (· < ·)
    let mut tokens := #[]
    let mut used := #[]
    for t in terms do
      if let some n := t.atom.toNat? then
        total := total + n
        if total > 65536 then return none
        tokens := tokens.push t.render
      else
        let some index := (Array.range xs.size).find? (fun j => realLetter j == t.atom) | return none
        let s := String.singleton names[index]!
        used := used.push s
        tokens := tokens.push ((if t.forward then "+" else "-") ++ s)
    for c in names do
      let n := String.singleton c
      unless used.contains n do tokens := (tokens.push ("+" ++ n)).push ("-" ++ n)
    if tokens.isEmpty then tokens := #["+1", "-1"]
    return some (String.intercalate "\t" [info.name.toString, "observation", String.intercalate " " tokens.toList])

private def recTokens (terms : List Spin) : Option String := do
  let mut tokens := #[]
  let mut count := 0
  for t in terms do
    let sign := if t.forward then "+" else "-"
    if t.atom == "a" then tokens := tokens.push (sign ++ "r")
    else if t.atom == "index" then
      tokens := (tokens.push (sign ++ "a")).push (if t.forward then "-1" else "+1")
    else
      let n ← t.atom.toNat?
      count := count+n
      guard (count ≤ 65536)
      tokens := tokens.push (sign ++ t.atom)
  if tokens.isEmpty then return "+1 -1"
  return String.intercalate " " tokens.toList

private def realRecurrence (info : ConstantInfo) : MetaM (Option String) := do
  let .defnInfo d := info | return none
  unless d.safety == .safe && d.type.isForall && d.type.getForallBody == realType do return none
  forallTelescope d.type fun xs _ => do
    unless xs.size == 1 && (← inferType xs[0]!) == mkConst ``Nat do return none
    let value ← zetaReduce (mkAppN d.value xs).headBeta
    unless value.isAppOfArity ``Nat.rec 4 do return none
    let args := value.getAppArgs
    unless args[3]! == xs[0]! do return none
    unless ← isDefEq args[0]! (mkLambda `index .default (mkConst ``Nat) realType) do return none
    let some initial ← signedSum atom args[1]! #[] true | return none
    let some seed := recTokens initial | return none
    withLocalDeclD `index (mkConst ``Nat) fun index =>
      withLocalDeclD `previous realType fun previous => do
        let cast ← mkAppOptM ``Nat.cast #[some realType, none, some index]
        let encode := fun e vars => do
          if ← isDefEq e cast then return some "index"
          atom e vars
        let body ← zetaReduce (mkAppN args[2]! #[index, previous]).headBeta
        let some step ← signedSum encode body #[previous] true | return none
        let some text := recTokens step | return none
        return some (String.intercalate "\t" [info.name.toString, "recurrence", seed, text])

elab "#n_extract" name:str : command => liftTermElabM do
  let n := name.getString.toName
  if let .str _ "eq_def" := n then executeReservedNameAction n
  let some info := (← getEnv).find? n | throwError "Lean declaration {n} was not found"
  if let some row ← realRecurrence info then
    IO.println ("NEXTRACT\t" ++ row)
    return
  if let some value ← additiveDefinition info then
    IO.println ("NEXTRACT\t" ++ value)
    return
  if let some native ← NNativeExtract.exportDecl info then
    IO.println ("NEXTRACT\t" ++ native)
    return
  let arithmetic ← try exportDecl info true catch _ => pure none
  let some row := arithmetic | throwError "{n} cannot be genuinely represented in canonical N without forbidden sidecars"
  IO.println ("NEXTRACT\t" ++ row)

elab "#n_extract_mathlib" output:(str)? : command => liftTermElabM do
  let sink ← output.mapM fun path => IO.FS.Handle.mk path.getString .write
  let env ← getEnv
  let mathlibModules := env.header.moduleNames.map (Name.isPrefixOf `Mathlib)
  let mut rows := #[]
  let mut total := 0
  let mut exact := 0
  let mut mathlibTotal := 0
  let mut mathlibReusable := 0
  let mut mathlibExact := 0
  let mut typed := 0
  let mut mathlibTyped := 0
  let mut mathlibAddressable := 0
  let mut mathlibTypedPublic := 0
  for (name, info) in env.constants do
    if let .thmInfo _ := info then
      unless env.isImportedConst name do continue
      total := total + 1
      let inMathlib := (env.getModuleIdxFor? name).any (fun i => mathlibModules[i.toNat]!)
      if inMathlib then mathlibTotal := mathlibTotal + 1
      let addressable := NTypedExtract.addressable name
      let visible := addressable && !name.isInternal
      if inMathlib && visible then mathlibAddressable := mathlibAddressable + 1
      let represented ← if addressable then NTypedExtract.representedType info.type else pure none
      if let some type := represented then
        if let some file := sink then
          let scope := NTypedExtract.packedRow info type
          file.putStrLn ((if inMathlib then "M" else "D") ++ "\t" ++ scope)
        typed := typed + 1
        if inMathlib then
          mathlibTyped := mathlibTyped + 1
          if visible then mathlibTypedPublic := mathlibTypedPublic + 1
      try
        if let some row ← exportDecl info true then
          rows := rows.push row
          if inMathlib then mathlibReusable := mathlibReusable + 1
          if let some original ← exportDecl info false then
            if let some file := sink then
              file.putStrLn ((if inMathlib then "E" else "e") ++ "\t" ++ original)
            exact := exact + 1
            if inMathlib then mathlibExact := mathlibExact + 1
      catch _ =>
        pure ()
  for row in rows.qsort (· < ·) do IO.println ("NEXTRACT\t" ++ row)
  IO.println s!"NEXTRACT_COUNT\t{total}"
  IO.println s!"NEXTRACT_EXACT\t{exact}"
  IO.println s!"NEXTRACT_MATHLIB\t{mathlibReusable}\t{mathlibExact}\t{mathlibTotal}"
  IO.println s!"NEXTRACT_TYPED\t0\t0\t0\t0"

end NLeanExtract
