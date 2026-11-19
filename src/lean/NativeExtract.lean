/- Extract definitions and elementary equality derivations into native N scopes. -/
namespace NNativeExtract
open Lean Meta Qq

private def amountName (name : Name) : String := Id.run do
  let s := name.toString
  let encodedPrefix := "leanDecl_"
  if let first :: tail := s.toList then
    if !tail.isEmpty && first.isAscii && first.isAlpha &&
        tail.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !s.startsWith encodedPrefix then
      return s
  return encodedPrefix ++ String.intercalate "_" (s.toList.map fun c => toString c.toNat)

private def closedAmount (info : ConstantInfo) : MetaM (Option String) := do
  let .defnInfo d := info | return none
  unless d.type == mkConst ``Real && d.levelParams.isEmpty && d.safety == .safe do return none
  let some result := (← Mathlib.Meta.NormNum.derive (α := q(Real)) d.value).toRat' q(inferInstance : DivisionRing ℝ) | return none
  let q := result.1
  unless q.num > 0 do return none
  -- The native named subdivision spells out both counts in the source file.
  -- Bound the expanded output before allocating it.
  if q.num.toNat + q.den > 65536 then
    throwError "native subdivision exceeds the explicit-turn output limit"
  return some (String.intercalate "\t" [info.name.toString, "subdivision", amountName info.name,
    toString q.num.toNat, toString q.den])

private abbrev Edge := String × String

private def edge (type carrier : Expr) (names : Std.HashMap FVarId String) : Option Edge := do
  let (domain, l, r) ← type.consumeMData.eq?
  guard (domain == carrier)
  let .fvar x := l.consumeMData | none
  let .fvar y := r.consumeMData | none
  return (← names[x]?, ← names[y]?)

private def spell (e : Edge) := e.1 ++ "=" ++ e.2

-- Record the scope of each actual symmetry/transitivity application. Its
-- input edges are proved in their own scopes; they never become extra givens
-- in the final statement.
private partial def derivation (p carrier : Expr) (names : Std.HashMap FVarId String)
    : MetaM (Option (Array String)) := do
  let p := p.consumeMData
  if p.isFVar || p.isAppOfArity ``Eq.refl 2 then return some #[]
  if p.isLet then return ← derivation (← zetaReduce p) carrier names
  unless p.isAppOfArity ``Eq.symm 4 || p.isAppOfArity ``Eq.trans 6 do return none
  let inputs := if p.isAppOfArity ``Eq.symm 4 then #[p.getAppArgs.back!]
    else p.getAppArgs.extract 4 6
  let mut scopes := #[]
  let mut givens := #[]
  for h in inputs do
    let some previous ← derivation h carrier names | return none
    let some given := edge (← inferType h) carrier names | return none
    scopes := scopes ++ previous
    givens := givens.push (spell given)
  let some goal := edge (← inferType p) carrier names | return none
  return some (scopes.push (String.intercalate ";" (givens.push (spell goal)).toList))

private def genericEquality (info : ConstantInfo) : MetaM (Option String) := do
  let isGoal := info.type == mkSort .zero
  let type := if isGoal then info.value?.getD info.type else info.type
  forallTelescope type fun xs goal => do
    let some carrier := xs[0]? | return none
    unless (← inferType carrier).isSort do return none
    let mut names : Std.HashMap FVarId String := {}
    let mut givens := #[]
    let mut count := 0
    for x in xs.extract 1 xs.size do
      let domain ← inferType x
      if domain == carrier then
        -- Single-letter givens have local scope under N's import rules.
        let alphabet := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ".toList.toArray
        let some letter := alphabet[count]? | return none
        names := names.insert x.fvarId! (String.singleton letter)
        count := count+1
      else
        let some premise := edge domain carrier names | return none
        givens := givens.push (spell premise)
    let some result := edge goal carrier names | return none
    let finalScope := String.intercalate ";" (givens.push (spell result)).toList
    -- Every bound object must survive; dropping an unused object can change
    -- a proposition over an empty carrier.
    if names.toList.any (fun (_, name) => !finalScope.contains name) then return none
    let mut scopes := #[]
    if !isGoal then
      let some body := info.value? true | return none
      let proof := (mkAppN body xs).headBeta
      let some trace ← derivation proof carrier names | return none
      for s in trace do
        if s != finalScope && !scopes.contains s then scopes := scopes.push s
    return some (String.intercalate "\t" [info.name.toString, "equality", String.intercalate "|" (scopes.push finalScope).toList])

-- N represents the natural index n by the positive count n+1.
private partial def countBody (e : Expr) (xs : Array Expr) (names : Array Char)
    : MetaM (Option (List String)) := do
  let e := e.consumeMData
  if let some i := xs.idxOf? e then return some ["+" ++ String.singleton names[i]!]
  if e.isAppOfArity ``Nat.succ 1 then
    return (← countBody e.getAppArgs[0]! xs names).map (· ++ ["+1"])
  if e.isAppOfArity ``Nat.zero 0 then return some ["+1"]
  if let some n ← getNatValue? e then
    if n ≥ 65536 then return none
    return some ["+" ++ toString (n+1)]
  let args := e.getAppArgs
  if e.isAppOfArity ``Nat.add 2 || e.isAppOfArity ``HAdd.hAdd 6 then
    let a := args[args.size-2]!
    let b := args.back!
    unless ← isDefEq e (mkApp2 (mkConst ``Nat.add) a b) do return none
    let some l ← countBody a xs names | return none
    let some r ← countBody b xs names | return none
    return some (l ++ r ++ ["-1"])
  return none

-- Identify the two factors from the elaborated successor equation. The
-- induction index, its successor and the previous value have distinct roles.
private def productFactors (body index previous : Expr) : MetaM (Option (String × String)) := do
  let args := body.getAppArgs
  unless body.isAppOfArity ``Nat.mul 2 || body.isAppOfArity ``HMul.hMul 6 do return none
  let l := args[args.size-2]!
  let r := args.back!
  unless ← isDefEq body (mkApp2 (mkConst ``Nat.mul) l r) do return none
  let role := fun e => do
    if ← isDefEq e previous then return some "r"
    if ← isDefEq e index then return some "a"
    if ← isDefEq e (mkApp (mkConst ``Nat.succ) index) then return some "b"
    return none
  let some left ← role l | return none
  let some right ← role r | return none
  return some (left, right)

private def productRecord (decl : Name) (initial : List String) (factors : String × String) :=
  String.intercalate "\t" [decl.toString, "countProduct", String.intercalate " " initial, factors.1, factors.2]

-- Equation-style definitions have kernel-checked equations even when their
-- compiled implementation uses course-of-values recursion.
private def equationProduct (info : ConstantInfo) : MetaM (Option String) := do
  let some equations ← getEqnsFor? info.name | return none
  let mut factors := none
  let mut initial := none
  let f := mkConst info.name
  for equation in equations do
    let type := (← getConstInfo equation).type
    let (seed, step) ← forallTelescope type fun xs result => do
      let some (_, left, right) := result.eq? | return (none, none)
      if xs.isEmpty && (← isDefEq left (mkApp f (mkNatLit 0))) then
        return (← countBody right #[] #[], none)
      if let #[index] := xs then
        if (← inferType index) == mkConst ``Nat &&
            (← isDefEq left (mkApp f (mkApp (mkConst ``Nat.succ) index))) then
          return (none, ← productFactors right index (mkApp f index))
      return (none, none)
    initial := seed <|> initial
    factors := step <|> factors
  return productRecord info.name <$> initial <*> factors

-- One observation gives the initial state. The following comparisons are
-- the reusable successor construction and the next-state construction.
private def natRecurrence (decl : Name) (value : Expr) (xs : Array Expr) : MetaM (Option String) := do
  unless xs.size == 1 && value.isAppOfArity ``Nat.rec 4 do return none
  let args := value.getAppArgs
  unless args[3]! == xs[0]! do return none
  unless ← isDefEq args[0]! (mkLambda `index .default (mkConst ``Nat) (mkConst ``Nat)) do return none
  let some initial ← countBody args[1]! #[] #[] | return none
  withLocalDeclD `index (mkConst ``Nat) fun index =>
    withLocalDeclD `previous (mkConst ``Nat) fun previous => do
      let body ← zetaReduce (mkAppN args[2]! #[index, previous]).headBeta
      if let some factors ← productFactors body index previous then
        return some (productRecord decl initial factors)
      let some step ← countBody body #[index, previous] #['a', 'r'] | return none
      return some (String.intercalate "\t" [decl.toString, "recurrence",
        String.intercalate " " initial, String.intercalate " " step])

private def naturalDefinition (info : ConstantInfo) : MetaM (Option String) := do
  let value ← match info with
    | .defnInfo d => pure (if d.safety == .safe then some d.value else none)
    | .ctorInfo c => pure (some (mkConst c.name))
    | _ => pure none
  let some body := value | return none
  unless info.levelParams.isEmpty && info.type.getForallBody == mkConst ``Nat do return none
  forallTelescope info.type fun xs _ => do
    let alphabet := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ".toList.toArray
    unless xs.size ≤ alphabet.size do return none
    for x in xs do unless (← inferType x) == mkConst ``Nat do return none
    let names := (alphabet.extract 0 xs.size).qsort (· < ·)
    let value := if info.name == ``Nat.add then mkAppN (mkConst ``Nat.add) xs else (mkAppN body xs).headBeta
    let value ← zetaReduce value
    if let some record ← natRecurrence info.name value xs then return some record
    let some counts ← countBody value xs names | do
      if xs.size == 1 then return ← equationProduct info
      return none
    let mut tokens := counts
    for c in names do
      unless counts.contains ("+" ++ String.singleton c) do
        tokens := tokens ++ ["+" ++ String.singleton c, "-" ++ String.singleton c]
    return some (String.intercalate "\t" [info.name.toString, "observation", String.intercalate " " tokens])

def exportDecl (info : ConstantInfo) : MetaM (Option String) := do
  let recursor : Bool := match info with
    | .recInfo r => r.name == ``Nat.rec
    | .defnInfo d => d.value.consumeMData.isConstOf ``Nat.rec && d.safety == .safe
    | _ => false
  if recursor then return some (info.name.toString ++ "\tcountRecursor")
  if let some row ← naturalDefinition info then return some row
  if info.type == mkConst ``Real then
    try return ← closedAmount info catch _ => return none
  genericEquality info

end NNativeExtract
