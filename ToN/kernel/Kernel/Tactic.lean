import Lean.Elab.Tactic
import Lean.Elab.Command
import Kernel.Dynamics
import Kernel.Prover

/-!
# ToNTactic (Layer 2) — Native `ToN` Math Compiler, Conditional Annihilation,
  Paper-Style `law`/`claim` Macros & `#ton_residue` Discovery Command

Built strictly on pure Lean 4.34.1 core + `Kernel.Dynamics` + `ToNProver`.
Zero Mathlib, zero Python, zero `sorry`, zero custom axioms (every proved theorem
depends ONLY on `[propext, Classical.choice, Quot.sound]`).

## Capabilities (Layer 2)
1. **Natural Math Operators on `QuatQ`:** `+`, `-`, `*`, `-q`, `c * q` (`Rat × QuatQ`),
   `0`, `1`, `‖q‖²`, `⟨p, q⟩`, `a ×₃ b`, `x²`, `x ^ n` (plus backwards-compatible `⊞`, `⊟`, `⋈`, `−q`).
2. **Unconditional & Conditional `ToN` Annihilation (`ton_prove`, `ton_prove using [h₁, h₂]`):**
   - Fast path: direct `Split + Cancel` polynomial annihilation.
   - Conditional path: tracked graded-lex multivariate reduction + bounded Buchberger
     S-polynomials over local equality / `PureIm` / `Ray.Valid` / `QuatQ` hypotheses
     AND automatic rational-division handling (`A/B = A'/B'` unification + `B*(A/B) - A = 0`
     when `B ≠ 0` follows from context).
   - Zero extra trust base: certifies every conditional proof via `ToNProver.ton_prove_eq_mod_list`.
   - Exact remainder diagnostics: when false, halts and prints the exact simplified physical
     remainder modulo the given constraints!
3. **Paper-Style Macro DSL:**
   - `law name (args...) : stmt` / `law name (args...) given (...) (...) : stmt`
   - `claim` (exact alias for `law`)
4. **Live Discovery Command:**
   - `#ton_residue (args...) [given (...)] : lhs = rhs` (or `expr`)
     prints the exact simplified physical remainder without failing compilation.
-/

set_option autoImplicit false

open Lean Elab Tactic Command Meta
open Kernel.Algebra Kernel.Dynamics ToNProver

namespace ToNDSL

/-! ## 1. Helper Soundness Lemmas (100% Pure Lean 4 Core) -/

theorem rat_eq_of_mul_nat_pos (d : Nat) (hd : 0 < d) (a b : Rat)
    (h : (d : Rat) * a = (d : Rat) * b) : a = b := by
  have hd0 : (d : Rat) ≠ 0 := by
    have hp : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd
    grind
  grind

theorem rat_eq_of_scaled_annihilate (env : Nat → Rat) (d1 d2 : Nat)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (a b : Rat) (e1 e2 : SExpr)
    (ha : (d1 : Rat) * a = evalS env e1)
    (hb : (d2 : Rat) * b = evalS env e2)
    (h : compileS (.sub (.mul (.const (d2 : Int)) e1) (.mul (.const (d1 : Int)) e2)) = []) :
    a = b := by
  have heq := ton_prove_eq env (.mul (.const (d2 : Int)) e1) (.mul (.const (d1 : Int)) e2) h
  simp only [evalS] at heq
  have hd12 : 0 < d1 * d2 := Nat.mul_pos hd1 hd2
  apply rat_eq_of_mul_nat_pos (d1 * d2) hd12
  have hc1 : ((d1 : Int) : Rat) = (d1 : Rat) := rfl
  have hc2 : ((d2 : Int) : Rat) = (d2 : Rat) := rfl
  rw [hc1, hc2] at heq
  rw [← ha, ← hb] at heq
  rw [Rat.natCast_mul]
  grind

theorem rat_eq_of_scaled_mod_annihilate (env : Nat → Rat) (d1 d2 S : Nat)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hS : 0 < S)
    (a b : Rat) (e1 e2 : SExpr) (cs : List (SExpr × SExpr))
    (ha : (d1 : Rat) * a = evalS env e1)
    (hb : (d2 : Rat) * b = evalS env e2)
    (hZero : AllEvalZero env cs)
    (hAnn : compileS (.add (.mul (.const (S : Int))
              (.sub (.mul (.const (d2 : Int)) e1) (.mul (.const (d1 : Int)) e2)))
              (sumIdeal cs)) = []) :
    a = b := by
  have heq := ton_prove_eq_mod_list env S hS
    (.mul (.const (d2 : Int)) e1) (.mul (.const (d1 : Int)) e2) cs hZero hAnn
  simp only [evalS] at heq
  have hd12 : 0 < d1 * d2 := Nat.mul_pos hd1 hd2
  apply rat_eq_of_mul_nat_pos (d1 * d2) hd12
  have hc1 : ((d1 : Int) : Rat) = (d1 : Rat) := rfl
  have hc2 : ((d2 : Int) : Rat) = (d2 : Rat) := rfl
  rw [hc1, hc2] at heq
  rw [← ha, ← hb] at heq
  rw [Rat.natCast_mul]
  grind

theorem int_eq_of_rat_eq (a b : Int) (h : (a : Rat) = (b : Rat)) : a = b :=
  Rat.intCast_inj.mp h

theorem rat_div_mul_sub_zero (a b : Rat) (hb : b ≠ 0) : b * (a / b) - a = 0 := by
  grind

theorem rat_div_congr_sub_zero (a1 b1 a2 b2 : Rat) (ha : a1 = a2) (hb : b1 = b2) :
    a1 / b1 - a2 / b2 = 0 := by
  rw [ha, hb]; grind

/-! ## 2. Clean Native `ToN` Math Operators & Scoped `QuatQ` Algebra -/

scoped instance instAddQuatQ : Add QuatQ := ⟨Kernel.Algebra.qAdd⟩
scoped instance instSubQuatQ : Sub QuatQ := ⟨Kernel.Algebra.qSub⟩
scoped instance instNegQuatQ : Neg QuatQ := ⟨Kernel.Algebra.qNeg⟩
scoped instance instMulQuatQ : Mul QuatQ := ⟨Kernel.Algebra.qMul⟩
scoped instance instHMulRatQuatQ : HMul Rat QuatQ QuatQ := ⟨Kernel.Algebra.qScale⟩
scoped instance instZeroQuatQ : Zero QuatQ := ⟨Kernel.Algebra.qZero⟩
scoped instance instOfNatQuatQ0 : OfNat QuatQ 0 := ⟨Kernel.Algebra.qZero⟩
scoped instance instOfNatQuatQ1 : OfNat QuatQ 1 := ⟨Kernel.Algebra.qOne⟩

infixl:65 " ⊞ " => Kernel.Algebra.qAdd
infixl:65 " ⊟ " => Kernel.Algebra.qSub
infixl:70 " ⋈ " => Kernel.Algebra.qMul
infixl:70 " ×₃ " => Kernel.Algebra.qCross
prefix:75 "−q " => Kernel.Algebra.qNeg
notation:max "‖" q "‖²" => Kernel.Algebra.qNorm2 q
notation:max "⟨" p ", " q "⟩" => Kernel.Algebra.qDot p q
notation:80 x "²" => (x * x)

/-! ## 3. Graded-Lex Multivariate Reduction & Tracked Buchberger Engine (`MetaM`) -/

private def gradedCmp (m₁ m₂ : Monom) : Ordering :=
  match compare m₁.length m₂.length with
  | .eq => monomCmp m₁.reverse m₂.reverse
  | o   => o

private def leadingTerm? : ToNProver.Bag → Option (Int × Monom)
  | [] => none
  | (c, m) :: rest =>
    match leadingTerm? rest with
    | none => some (c, m)
    | some (c', m') =>
      if gradedCmp m m' == .gt then some (c, m) else some (c', m')

/-- Divide sorted monomial `m` by sorted monomial `lm`, returning `m \ lm` if divisible. -/
private def monomDiv? : Monom → Monom → Option Monom
  | m, [] => some m
  | [], _ :: _ => none
  | x :: xs, y :: ys =>
    if x == y then monomDiv? xs ys
    else if x < y then (x :: ·) <$> monomDiv? xs (y :: ys)
    else none

private def monomLcm : Monom → Monom → Monom
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x == y then x :: monomLcm xs ys
    else if x < y then x :: monomLcm xs (y :: ys)
    else y :: monomLcm (x :: xs) ys

private def monomsDisjoint : Monom → Monom → Bool
  | [], _ => true
  | _, [] => true
  | x :: xs, y :: ys =>
    if x == y then false
    else if x < y then monomsDisjoint xs (y :: ys)
    else monomsDisjoint (x :: xs) ys

private def bagScaleInt (k : Int) (b : ToNProver.Bag) : ToNProver.Bag :=
  if k == 0 then []
  else if k == 1 then b
  else b.map fun (c, m) => (k * c, m)

private def bagDivInt (g : Nat) (b : ToNProver.Bag) : ToNProver.Bag :=
  if g ≤ 1 then b
  else b.map fun (c, m) => (c / (g : Int), m)

private def bagGcd (init : Nat) (b : ToNProver.Bag) : Nat :=
  b.foldl (fun acc (c, _) => Nat.gcd acc c.natAbs) init

private def bagMaxDeg (b : ToNProver.Bag) : Nat :=
  b.foldl (fun acc (_, m) => max acc m.length) 0

private def monomToSExpr : Monom → SExpr
  | [] => .const 1
  | [k] => .var k
  | k :: ks => .mul (.var k) (monomToSExpr ks)

private def bagToSExpr : ToNProver.Bag → SExpr
  | [] => .const 0
  | [(c, [])] => .const c
  | [(1, m)] => monomToSExpr m
  | [(-1, m)] => .neg (monomToSExpr m)
  | [(c, m)] => .mul (.const c) (monomToSExpr m)
  | (c, m) :: rest =>
    let term :=
      if m.isEmpty then .const c
      else if c == 1 then monomToSExpr m
      else if c == -1 then .neg (monomToSExpr m)
      else .mul (.const c) (monomToSExpr m)
    .add term (bagToSExpr rest)

private instance : Inhabited SExpr := ⟨.const 0⟩

/-- A constraint polynomial with exact tracked integer cofactors over the original constraints:
    invariant `poly == ∑_j cofacs[j] * G_j`. -/
private structure TrackedPoly where
  poly   : ToNProver.Bag
  cofacs : Array ToNProver.Bag
  deriving Inhabited

private def normalizeTracked (tp : TrackedPoly) : TrackedPoly :=
  let g0 := bagGcd 0 tp.poly
  let g := tp.cofacs.foldl bagGcd g0
  if g > 1 then
    { poly := bagDivInt g tp.poly, cofacs := tp.cofacs.map (bagDivInt g) }
  else tp

private def findDivisor (basis : Array TrackedPoly) (poly : ToNProver.Bag) :
    Option (Int × Monom × TrackedPoly × Monom) := Id.run do
  -- Scan terms in descending graded-lex order so leading terms reduce first!
  let sorted := poly.toArray.qsort fun (_, m1) (_, m2) => gradedCmp m1 m2 == .gt
  for (c, m) in sorted do
    for tp in basis do
      if let some (_, lm) := leadingTerm? tp.poly then
        if let some qm := monomDiv? m lm then
          return some (c, m, tp, qm)
  return none

/-- Pseudo-reduce `(scale, poly, cofacs)` against `basis` while preserving the exact invariant:
    `scale * R_0 + ∑_j cofacs[j] * G_j == poly`. -/
private def pseudoReduceTarget (basis : Array TrackedPoly)
    (initScale : Nat) (initPoly : ToNProver.Bag) (initCofacs : Array ToNProver.Bag)
    (maxSteps : Nat := 160) : Nat × ToNProver.Bag × Array ToNProver.Bag := Id.run do
  let mut sc := initScale
  let mut poly := initPoly
  let mut cofs := initCofacs
  for _ in [:maxSteps] do
    if poly.isEmpty then break
    let some (c, _, tp, qm) := findDivisor basis poly | break
    let some (lc, _) := leadingTerm? tp.poly | break
    let g := Nat.gcd c.natAbs lc.natAbs
    let alpha : Nat := lc.natAbs / g
    let beta : Int := if lc > 0 then -(c / (g : Int)) else (c / (g : Int))
    sc := alpha * sc
    poly := bagAdd (bagScaleInt (alpha : Int) poly) (bagScaleTerm beta qm tp.poly)
    let mut newCofs : Array ToNProver.Bag := Array.mkEmpty cofs.size
    for j in [:cofs.size] do
      let cj := bagAdd (bagScaleInt (alpha : Int) cofs[j]!) (bagScaleTerm beta qm tp.cofacs[j]!)
      newCofs := newCofs.push cj
    cofs := newCofs
    -- Keep integer coefficients compact
    let gcdAll := cofs.foldl bagGcd (bagGcd sc poly)
    if gcdAll > 1 then
      sc := sc / gcdAll
      poly := bagDivInt gcdAll poly
      cofs := cofs.map (bagDivInt gcdAll)
  return (sc, poly, cofs)

private def pseudoReducePoly (basis : Array TrackedPoly) (tp : TrackedPoly)
    (maxSteps : Nat := 80) : TrackedPoly :=
  let (_, p', c') := pseudoReduceTarget basis 1 tp.poly tp.cofacs maxSteps
  normalizeTracked { poly := p', cofacs := c' }

/-- Reduce target `targetBag` modulo original constraint bags `origBags`.
    First tries direct reduction; if nonzero, runs bounded tracked Buchberger S-polynomials. -/
private def reduceModIdeal (targetBag : ToNProver.Bag) (origBags : Array ToNProver.Bag) :
    Nat × ToNProver.Bag × Array ToNProver.Bag := Id.run do
  let m := origBags.size
  if m == 0 || targetBag.isEmpty then
    return (1, targetBag, Array.replicate m [])
  let mut basis : Array TrackedPoly := #[]
  for j in [:m] do
    let bj := origBags[j]!
    if !bj.isEmpty then
      let mut cofs := Array.replicate m ([] : ToNProver.Bag)
      cofs := cofs.set! j [(1, [])]
      basis := basis.push (normalizeTracked { poly := bj, cofacs := cofs })
  let zeroCofs := Array.replicate m ([] : ToNProver.Bag)
  let (sc0, rem0, cofs0) := pseudoReduceTarget basis 1 targetBag zeroCofs 200
  if rem0.isEmpty then
    return (sc0, rem0, cofs0)
  -- Bounded Buchberger completion (up to 24 basis elements, degree capped)
  let degCap := max (bagMaxDeg targetBag) (origBags.foldl (fun a b => max a (bagMaxDeg b)) 0) + 2
  let mut best := (sc0, rem0, cofs0)
  let mut i : Nat := 0
  while i < basis.size && basis.size < 24 do
    let pi := basis[i]!
    if let some (lci, lmi) := leadingTerm? pi.poly then
      let mut j : Nat := 0
      while j < i && basis.size < 24 do
        let pj := basis[j]!
        if let some (lcj, lmj) := leadingTerm? pj.poly then
          if !monomsDisjoint lmi lmj then
            let lcmM := monomLcm lmi lmj
            if lcmM.length ≤ degCap then
              if let (some qi, some qj) := (monomDiv? lcmM lmi, monomDiv? lcmM lmj) then
                let g := Nat.gcd lci.natAbs lcj.natAbs
                let ai : Int := lcj / (g : Int)
                let aj : Int := -(lci / (g : Int))
                let spoly := bagAdd (bagScaleTerm ai qi pi.poly) (bagScaleTerm aj qj pj.poly)
                let mut scofs : Array ToNProver.Bag := Array.mkEmpty m
                for k in [:m] do
                  scofs := scofs.push (bagAdd (bagScaleTerm ai qi pi.cofacs[k]!)
                                              (bagScaleTerm aj qj pj.cofacs[k]!))
                let red := pseudoReducePoly basis { poly := spoly, cofacs := scofs } 80
                if !red.poly.isEmpty && bagMaxDeg red.poly ≤ degCap then
                  basis := basis.push red
                  let (sc1, rem1, cofs1) := pseudoReduceTarget basis 1 targetBag zeroCofs 200
                  if rem1.isEmpty then
                    return (sc1, rem1, cofs1)
                  if rem1.length < best.2.1.length then
                    best := (sc1, rem1, cofs1)
        j := j + 1
    i := i + 1
  return best

/-! ## 4. Auto-Reification Engine (`MetaM`) with `^ n` & Smart Division Handling -/

private structure DivAtomInfo where
  atomIdx : Nat
  numExpr : Expr
  denExpr : Expr
  numBag  : ToNProver.Bag
  denBag  : ToNProver.Bag
  deriving Inhabited

private structure ReifyState where
  atoms    : Array Expr := #[]
  divAtoms : Array DivAtomInfo := #[]

private abbrev ReifyM := StateT ReifyState TacticM

private def internAtom (e : Expr) : ReifyM Nat := do
  let st ← get
  for i in [:st.atoms.size] do
    if ← isDefEq st.atoms[i]! e then
      return i
  let idx := st.atoms.size
  set { st with atoms := st.atoms.push e }
  return idx

private partial def mkSExprLit : SExpr → Expr
  | .const c =>
    let ic :=
      if c ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkNatLit c.toNat)
      else mkApp (mkConst ``Int.negSucc) (mkNatLit (Int.natAbs (-c - 1)))
    mkApp (mkConst ``SExpr.const) ic
  | .var k   => mkApp (mkConst ``SExpr.var) (mkNatLit k)
  | .neg a   => mkApp (mkConst ``SExpr.neg) (mkSExprLit a)
  | .add a b => mkApp2 (mkConst ``SExpr.add) (mkSExprLit a) (mkSExprLit b)
  | .sub a b => mkApp2 (mkConst ``SExpr.sub) (mkSExprLit a) (mkSExprLit b)
  | .mul a b => mkApp2 (mkConst ``SExpr.mul) (mkSExprLit a) (mkSExprLit b)

private partial def extractNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnfR e
  if let some n := e.nat? then return some n
  if let some n := e.rawNatLit? then return some n
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := (e.getArg! 1).rawNatLit? then return some n
  return none

private partial def extractRatIntLit? (e : Expr) : MetaM (Option Int) := do
  let e ← whnfR e
  if let some n := e.nat? then
    return some (n : Int)
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := (e.getArg! 1).rawNatLit? then
      return some (n : Int)
  if e.isAppOfArity ``Neg.neg 3 then
    if let some k ← extractRatIntLit? (e.getArg! 2) then
      return some (-k)
  if e.isAppOfArity ``Int.cast 3 then
    let inner ← whnfR (e.getArg! 2)
    if let some n := inner.rawNatLit? then return some (n : Int)
    if inner.isAppOfArity ``OfNat.ofNat 3 then
      if let some n := (inner.getArg! 1).rawNatLit? then return some (n : Int)
    if inner.isAppOfArity ``Neg.neg 3 then
      let inner2 ← whnfR (inner.getArg! 2)
      if inner2.isAppOfArity ``OfNat.ofNat 3 then
        if let some n := (inner2.getArg! 1).rawNatLit? then return some (-(n : Int))
  if e.isAppOfArity ``Nat.cast 3 then
    let inner ← whnfR (e.getArg! 2)
    if let some n := inner.rawNatLit? then return some (n : Int)
    if inner.isAppOfArity ``OfNat.ofNat 3 then
      if let some n := (inner.getArg! 1).rawNatLit? then return some (n : Int)
  return none

/-- Clean indexed environment lookup for `ToN` reflection (reduces via `simp only [ToNDSL.envAt]`). -/
def envAt : List Rat → Nat → Rat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => envAt xs n

private def proveEvalSZeroFromTactic (envExpr : Expr) (gSExpr : SExpr)
    (extraProof? : Option Expr := none) : TacticM Expr := do
  let gLit := mkSExprLit gSExpr
  let ty ← mkEq (mkApp2 (mkConst ``evalS) envExpr gLit)
    (mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Rat) (mkNatLit 0)
      (← synthInstance (mkApp2 (mkConst ``OfNat [Level.zero]) (mkConst ``Rat) (mkNatLit 0))))
  let mv ← mkFreshExprSyntheticOpaqueMVar ty
  let oldGoals ← getGoals
  setGoals [mv.mvarId!]
  match extraProof? with
  | some hp =>
    let (_, mv') ← mv.mvarId!.note `_ton_extra hp
    setGoals [mv']
    evalTactic (← `(tactic| (try simp only [ToNProver.evalS, ToNDSL.envAt, Int.ofNat_eq_natCast, Int.negSucc_eq]; try push_cast; grind)))
  | none =>
    evalTactic (← `(tactic| (try simp only [ToNProver.evalS, ToNDSL.envAt, Int.ofNat_eq_natCast, Int.negSucc_eq]; try push_cast; grind)))
  let rem ← getGoals
  setGoals oldGoals
  if !rem.isEmpty then
    throwError "ton_prove: failed to certify constraint evaluation {ty}"
  return mv

private def tryProveNeZero? (bExpr : Expr) : TacticM (Option Expr) := do
  let zeroRat := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Rat) (mkNatLit 0)
    (← synthInstance (mkApp2 (mkConst ``OfNat [Level.zero]) (mkConst ``Rat) (mkNatLit 0)))
  let neTy ← mkAppM ``Ne #[bExpr, zeroRat]
  let mv ← mkFreshExprSyntheticOpaqueMVar neTy
  let oldGoals ← getGoals
  let saved ← saveState
  try
    setGoals [mv.mvarId!]
    evalTactic (← `(tactic| grind))
    let rem ← getGoals
    setGoals oldGoals
    if rem.isEmpty then
      return some (← instantiateMVars mv)
    else
      restoreState saved
      return none
  catch _ =>
    restoreState saved
    return none

private def mkReducedConst (num : Int) (den : Nat) : SExpr × Nat :=
  if num == 0 then (.const 0, 1)
  else
    let g := Nat.gcd num.natAbs den
    (.const (num / (g : Int)), den / g)

private partial def evalConstRat? (e : Expr) : MetaM (Option (Int × Nat)) := do
  let e := e.consumeMData
  if let some k ← extractRatIntLit? e then
    return some (k, 1)
  if e.isAppOfArity ``HAdd.hAdd 6 then
    if let (some (n1, d1), some (n2, d2)) := (← evalConstRat? (e.getArg! 4), ← evalConstRat? (e.getArg! 5)) then
      let num := n1 * (d2 : Int) + n2 * (d1 : Int)
      let den := d1 * d2
      let g := Nat.gcd num.natAbs den
      return some (num / (g : Int), den / g)
  if e.isAppOfArity ``HSub.hSub 6 then
    if let (some (n1, d1), some (n2, d2)) := (← evalConstRat? (e.getArg! 4), ← evalConstRat? (e.getArg! 5)) then
      let num := n1 * (d2 : Int) - n2 * (d1 : Int)
      let den := d1 * d2
      let g := Nat.gcd num.natAbs den
      return some (num / (g : Int), den / g)
  if e.isAppOfArity ``HMul.hMul 6 then
    if let (some (n1, d1), some (n2, d2)) := (← evalConstRat? (e.getArg! 4), ← evalConstRat? (e.getArg! 5)) then
      let num := n1 * n2
      let den := d1 * d2
      let g := Nat.gcd num.natAbs den
      return some (num / (g : Int), den / g)
  if e.isAppOfArity ``Neg.neg 3 then
    if let some (n1, d1) ← evalConstRat? (e.getArg! 2) then
      return some (-n1, d1)
  if e.isAppOfArity ``HDiv.hDiv 6 then
    if let (some (n1, d1), some (n2, d2)) := (← evalConstRat? (e.getArg! 4), ← evalConstRat? (e.getArg! 5)) then
      if n2 > 0 then
        let num := n1 * (d2 : Int)
        let den := d1 * n2.toNat
        let g := Nat.gcd num.natAbs den
        return some (num / (g : Int), den / g)
      else if n2 < 0 then
        let num := -(n1 * (d2 : Int))
        let den := d1 * (-n2).toNat
        let g := Nat.gcd num.natAbs den
        return some (num / (g : Int), den / g)
  return none

private partial def reifyRat (e : Expr) (collectDivCs : Bool := true) : ReifyM (SExpr × Nat) := do
  let e := e.consumeMData
  if let some k ← extractRatIntLit? e then
    return (.const k, 1)
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let (s1, d1) ← reifyRat (e.getArg! 4) collectDivCs
    let (s2, d2) ← reifyRat (e.getArg! 5) collectDivCs
    match s1, s2 with
    | .const c1, .const c2 => return mkReducedConst (c1 * (d2 : Int) + c2 * (d1 : Int)) (d1 * d2)
    | .const 0, _ => return (s2, d2)
    | _, .const 0 => return (s1, d1)
    | _, _ =>
      if d1 == d2 then return (.add s1 s2, d1)
      else
        let g := Nat.gcd d1 d2
        let m1 := d2 / g
        let m2 := d1 / g
        let s1' := if m1 == 1 then s1 else .mul (.const (m1 : Int)) s1
        let s2' := if m2 == 1 then s2 else .mul (.const (m2 : Int)) s2
        return (.add s1' s2', (d1 / g) * d2)
  if e.isAppOfArity ``HSub.hSub 6 then
    let (s1, d1) ← reifyRat (e.getArg! 4) collectDivCs
    let (s2, d2) ← reifyRat (e.getArg! 5) collectDivCs
    match s1, s2 with
    | .const c1, .const c2 => return mkReducedConst (c1 * (d2 : Int) - c2 * (d1 : Int)) (d1 * d2)
    | _, .const 0 => return (s1, d1)
    | .const 0, _ => return (.neg s2, d2)
    | _, _ =>
      if d1 == d2 then return (.sub s1 s2, d1)
      else
        let g := Nat.gcd d1 d2
        let m1 := d2 / g
        let m2 := d1 / g
        let s1' := if m1 == 1 then s1 else .mul (.const (m1 : Int)) s1
        let s2' := if m2 == 1 then s2 else .mul (.const (m2 : Int)) s2
        return (.sub s1' s2', (d1 / g) * d2)
  if e.isAppOfArity ``HMul.hMul 6 then
    let (s1, d1) ← reifyRat (e.getArg! 4) collectDivCs
    let (s2, d2) ← reifyRat (e.getArg! 5) collectDivCs
    match s1, s2 with
    | .const 0, _ => return (.const 0, 1)
    | _, .const 0 => return (.const 0, 1)
    | .const c1, .const c2 => return mkReducedConst (c1 * c2) (d1 * d2)
    | _, _ => return (.mul s1 s2, d1 * d2)
  if e.isAppOfArity ``Neg.neg 3 then
    let (s1, d1) ← reifyRat (e.getArg! 2) collectDivCs
    match s1 with
    | .const c => return mkReducedConst (-c) d1
    | _ => return (.neg s1, d1)
  if e.isAppOfArity ``HPow.hPow 6 then
    if let some n ← extractNatLit? (e.getArg! 5) then
      if n == 0 then return (.const 1, 1)
      let (s1, d1) ← reifyRat (e.getArg! 4) collectDivCs
      let mut acc := s1
      let mut dAcc := d1
      for _ in [1:n] do
        match acc, s1 with
        | .const c1, .const c2 =>
          let (a', d') := mkReducedConst (c1 * c2) (dAcc * d1)
          acc := a'; dAcc := d'
        | _, _ =>
          acc := .mul acc s1
          dAcc := dAcc * d1
      return (acc, dAcc)
  if e.isAppOfArity ``HDiv.hDiv 6 then
    let numE := e.getArg! 4
    let denE := e.getArg! 5
    if let some (k, kd) ← evalConstRat? denE then
      if k ≠ 0 then
        let (s1, d1) ← reifyRat numE collectDivCs
        match s1 with
        | .const c1 =>
          if k > 0 then return mkReducedConst (c1 * (kd : Int)) (d1 * k.toNat)
          else return mkReducedConst (-(c1 * (kd : Int))) (d1 * (-k).toNat)
        | _ =>
          let sScaled := if kd == 1 then s1 else .mul (.const (kd : Int)) s1
          if k > 0 then return (sScaled, d1 * k.toNat)
          else return (.neg sScaled, d1 * (-k).toNat)
    -- Non-constant denominator `numE / denE`: intern as atom AND record algebraic structure!
    let prevSize := (← get).atoms.size
    let idx ← internAtom e
    if collectDivCs && idx == prevSize then
      let (sNum, _) ← reifyRat numE false
      let (sDen, _) ← reifyRat denE false
      let numBag := compileS sNum
      let denBag := compileS sDen
      let st2 ← get
      set { st2 with divAtoms := st2.divAtoms.push {
        atomIdx := idx, numExpr := numE, denExpr := denE, numBag := numBag, denBag := denBag
      }}
    return (.var idx, 1)
  let idx ← internAtom e
  return (.var idx, 1)

private def mkEnvExpr (atoms : Array Expr) : MetaM Expr := do
  let ratTy := mkConst ``Rat
  let mut listExpr := mkApp (mkConst ``List.nil [Level.zero]) ratTy
  for rev in [:atoms.size] do
    let idx := atoms.size - 1 - rev
    listExpr := mkApp3 (mkConst ``List.cons [Level.zero]) ratTy atoms[idx]! listExpr
  return mkApp (mkConst ``ToNDSL.envAt) listExpr

private def formatRemainder (atoms : Array Expr) (bag : ToNProver.Bag) (scale : Nat := 1) :
    MetaM MessageData := do
  let mut parts : List MessageData := []
  for (c, m) in bag do
    let mut mParts : List MessageData := []
    for k in m do
      if h : k < atoms.size then
        mParts := mParts ++ [m!"{atoms[k]}"]
      else
        mParts := mParts ++ [m!"v{k}"]
    let monStr : MessageData :=
      if mParts.isEmpty then m!"1"
      else MessageData.joinSep mParts m!" * "
    let signStr := if c > 0 then s!"+{c}" else s!"{c}"
    parts := parts ++ [m!"({signStr}) * ({monStr})"]
  let body := MessageData.joinSep parts m!"  +  "
  if scale > 1 then
    return m!"(1 / {scale}) * [ {body} ]"
  else
    return body

private def mkNilBagExpr : Expr :=
  mkApp (mkConst ``List.nil [Level.zero])
    (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Int)
      (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)))

private structure CollectedConstraint where
  gSExpr  : SExpr
  gBag    : ToNProver.Bag
  hypProof? : Option Expr  -- optional local proof term to add to context when proving `evalS env g = 0`
  deriving Inhabited

/-- Harvest scalar `g = 0` constraints from a hypothesis expression `h` of type `ty`. -/
private partial def harvestHyp (h : Expr) (ty : Expr) (acc : Array CollectedConstraint) :
    ReifyM (Array CollectedConstraint) := do
  let ty ← instantiateMVars ty
  if ty.isAppOfArity ``And 2 then
    let acc ← harvestHyp (mkApp3 (mkConst ``And.left) (ty.getArg! 0) (ty.getArg! 1) h) (ty.getArg! 0) acc
    let acc ← harvestHyp (mkApp3 (mkConst ``And.right) (ty.getArg! 0) (ty.getArg! 1) h) (ty.getArg! 1) acc
    return acc
  if let some (eqTy, lhs, rhs) := ty.eq? then
    let eqTyW ← whnf eqTy
    if eqTyW.isConstOf ``Rat then
      let (s1, d1) ← reifyRat lhs
      let (s2, d2) ← reifyRat rhs
      let gSExpr : SExpr :=
        if d1 == d2 then .sub s1 s2
        else .sub (.mul (.const (d2 : Int)) s1) (.mul (.const (d1 : Int)) s2)
      let gBag := compileS gSExpr
      if !gBag.isEmpty then
        return acc.push { gSExpr := gSExpr, gBag := gBag, hypProof? := some h }
    else if eqTyW.isConstOf ``Int then
      let lhsR ← mkAppOptM ``Int.cast #[mkConst ``Rat, none, lhs]
      let rhsR ← mkAppOptM ``Int.cast #[mkConst ``Rat, none, rhs]
      let (s1, d1) ← reifyRat lhsR
      let (s2, d2) ← reifyRat rhsR
      let gSExpr : SExpr :=
        if d1 == d2 then .sub s1 s2
        else .sub (.mul (.const (d2 : Int)) s1) (.mul (.const (d1 : Int)) s2)
      let gBag := compileS gSExpr
      if !gBag.isEmpty then
        let hRat ← mkAppM ``congrArg #[← mkLambdaFVars #[] (mkConst ``Int.cast), h]
        let _ := hRat
        return acc.push { gSExpr := gSExpr, gBag := gBag, hypProof? := some h }
    else if eqTyW.isConstOf ``Kernel.Algebra.QuatQ then
      let mut out := acc
      for projName in #[``QuatQ.w, ``QuatQ.x, ``QuatQ.y, ``QuatQ.z] do
        let hProj ← mkAppM ``congrArg #[mkConst projName, h]
        let tyProj ← inferType hProj
        out ← harvestHyp hProj tyProj out
      return out
  return acc

/-- Collect all constraints: explicit or local context hypotheses + auto-derived rational division rules. -/
private def collectAllConstraints (explicitHyps? : Option (Array Expr)) :
    StateT ReifyState TacticM (Array CollectedConstraint) := do
  let mut cs : Array CollectedConstraint := #[]
  match explicitHyps? with
  | some hs =>
    for h in hs do
      let ty ← inferType h
      cs ← harvestHyp h ty cs
  | none =>
    let lctx ← getLCtx
    for decl in lctx do
      if !decl.isImplementationDetail && !decl.isLet then
        cs ← harvestHyp decl.toExpr decl.type cs
  -- Now harvest automatic division constraints from any `A / B` atoms seen during reification!
  let st ← get
  let divAtoms := st.divAtoms
  -- 1) Pairwise unification of algebraically equal fractions `A1/B1 = A2/B2` (needs NO `B ≠ 0`!)
  for i in [:divAtoms.size] do
    let di := divAtoms[i]!
    for j in [:i] do
      let dj := divAtoms[j]!
      if (compileS (.sub (bagToSExpr di.numBag) (bagToSExpr dj.numBag))).isEmpty &&
         (compileS (.sub (bagToSExpr di.denBag) (bagToSExpr dj.denBag))).isEmpty then
        let gSExpr : SExpr := .sub (.var di.atomIdx) (.var dj.atomIdx)
        let gBag := compileS gSExpr
        if !gBag.isEmpty then
          cs := cs.push { gSExpr := gSExpr, gBag := gBag, hypProof? := none }
  -- 2) Clearing non-constant denominator `B * (A / B) - A = 0` whenever `B ≠ 0` follows from context!
  for di in divAtoms do
    if let some hNeZero ← tryProveNeZero? di.denExpr then
      let (sNum, dNum) ← reifyRat di.numExpr false
      let (sDen, dDen) ← reifyRat di.denExpr false
      -- (dNum) * (sDen * v_div) - (dDen) * sNum = 0
      let gSExpr : SExpr :=
        if dNum == dDen then .sub (.mul sDen (.var di.atomIdx)) sNum
        else .sub (.mul (.const (dNum : Int)) (.mul sDen (.var di.atomIdx)))
                  (.mul (.const (dDen : Int)) sNum)
      let gBag := compileS gSExpr
      if !gBag.isEmpty then
        let hDivEq := mkApp3 (mkConst ``rat_div_mul_sub_zero) di.numExpr di.denExpr hNeZero
        cs := cs.push { gSExpr := gSExpr, gBag := gBag, hypProof? := some hDivEq }
  return cs

private def mkConstraintListAndProof (envExpr : Expr)
    (used : Array (SExpr × CollectedConstraint)) : TacticM (Expr × Expr) := do
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``SExpr) (mkConst ``SExpr)
  let mut listExpr := mkApp (mkConst ``List.nil [Level.zero]) pairTy
  let mut proofExpr := mkConst ``True.intro
  for rev in [:used.size] do
    let idx := used.size - 1 - rev
    let (kSExpr, cc) := used[idx]!
    let kLit := mkSExprLit kSExpr
    let gLit := mkSExprLit cc.gSExpr
    let pairExpr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      (mkConst ``SExpr) (mkConst ``SExpr) kLit gLit
    let hg ← proveEvalSZeroFromTactic envExpr cc.gSExpr cc.hypProof?
    listExpr := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy pairExpr listExpr
    proofExpr ← mkAppM ``And.intro #[hg, proofExpr]
  return (listExpr, proofExpr)

private def solveRatEqGoal (g : MVarId) (explicitHyps? : Option (Array Expr))
    (compLabel : String := "") : TacticM Unit := do
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (_, lhs, rhs) := ty.eq?
      | throwError "ton_prove: expected an equality goal, got {ty}"
    let ((s1, d1), st1) ← (reifyRat lhs).run {}
    let ((s2, d2), st2) ← (reifyRat rhs).run st1
    let diffExpr : SExpr :=
      if d1 == d2 then .sub s1 s2
      else .sub (.mul (.const (d2 : Int)) s1) (.mul (.const (d1 : Int)) s2)
    let rem0 := compileS diffExpr
    -- FAST PATH: unconditional annihilation succeeded immediately!
    if rem0.isEmpty then
      let envExpr ← mkEnvExpr st2.atoms
      let se1 := mkSExprLit s1
      let se2 := mkSExprLit s2
      let directDefEq ←
        if d1 == 1 && d2 == 1 then
          pure ((← isDefEq (mkApp2 (mkConst ``evalS) envExpr se1) lhs) &&
                (← isDefEq (mkApp2 (mkConst ``evalS) envExpr se2) rhs))
        else
          pure false
      if directDefEq then
        let hAnn ← mkDecideProof (← mkEq (mkApp (mkConst ``compileS) (mkSExprLit (.sub s1 s2))) mkNilBagExpr)
        let proof ← mkAppM ``ton_prove_eq #[envExpr, se1, se2, hAnn]
        g.assign proof
        return
      else
        let d1Expr := mkNatLit d1
        let d2Expr := mkNatLit d2
        let hd1 ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, d1Expr])
        let hd2 ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, d2Expr])
        let diffLit := mkSExprLit (.sub (.mul (.const (d2 : Int)) s1) (.mul (.const (d1 : Int)) s2))
        let hAnn ← mkDecideProof (← mkEq (mkApp (mkConst ``compileS) diffLit) mkNilBagExpr)
        let d1Rat ← mkAppOptM ``Nat.cast #[mkConst ``Rat, none, d1Expr]
        let d2Rat ← mkAppOptM ``Nat.cast #[mkConst ``Rat, none, d2Expr]
        let haTy ← mkEq (← mkAppM ``HMul.hMul #[d1Rat, lhs]) (mkApp2 (mkConst ``evalS) envExpr se1)
        let hbTy ← mkEq (← mkAppM ``HMul.hMul #[d2Rat, rhs]) (mkApp2 (mkConst ``evalS) envExpr se2)
        let haMVar ← mkFreshExprSyntheticOpaqueMVar haTy
        let hbMVar ← mkFreshExprSyntheticOpaqueMVar hbTy
        let oldGoals ← getGoals
        setGoals [haMVar.mvarId!, hbMVar.mvarId!]
        evalTactic (← `(tactic| all_goals (try simp only [ToNProver.evalS, ToNDSL.envAt, Int.ofNat_eq_natCast, Int.negSucc_eq]; try push_cast; try grind)))
        let leftover ← getGoals
        setGoals oldGoals
        if !leftover.isEmpty then
          throwError "ton_prove: could not verify denominator scaling on {lhs} = {rhs}"
        let proof ← mkAppM ``rat_eq_of_scaled_annihilate
          #[envExpr, d1Expr, d2Expr, hd1, hd2, lhs, rhs, se1, se2, haMVar, hbMVar, hAnn]
        g.assign proof
        return

    -- CONDITIONAL PATH: harvest constraints & run tracked graded-lex Gröbner reduction!
    let (cs, st3) ← (collectAllConstraints explicitHyps?).run st2
    let scaledDiffExpr : SExpr :=
      if d1 == 1 && d2 == 1 then .sub s1 s2
      else .sub (.mul (.const (d2 : Int)) s1) (.mul (.const (d1 : Int)) s2)
    let targetBag := compileS scaledDiffExpr
    let origBags := cs.map (·.gBag)
    let (scaleS, remFinal, cofacs) := reduceModIdeal targetBag origBags
    if !remFinal.isEmpty then
      let effScale := if d1 == 1 && d2 == 1 then scaleS else scaleS * d1 * d2
      let remMsg ← formatRemainder st3.atoms remFinal effScale
      let compPrefix := if compLabel.isEmpty then "" else s!"[{compLabel}-component] "
      if cs.isEmpty then
        throwError "{compPrefix}ToN annihilation halted with NONZERO physical remainder:\n  {remMsg}"
      else
        throwError "{compPrefix}ToN annihilation halted with NONZERO physical remainder (modulo {cs.size} constraints):\n  {remMsg}"

    -- Collect ONLY the constraints with nonzero cofactors!
    let mut used : Array (SExpr × CollectedConstraint) := #[]
    let mut usedPairs : List (SExpr × SExpr) := []
    for j in [:cs.size] do
      let cj := cofacs[j]!
      if !cj.isEmpty then
        let kSExpr := bagToSExpr cj
        used := used.push (kSExpr, cs[j]!)
        usedPairs := usedPairs ++ [(kSExpr, cs[j]!.gSExpr)]

    let envExpr ← mkEnvExpr st3.atoms
    let se1 := mkSExprLit s1
    let se2 := mkSExprLit s2
    let (csExpr, hZero) ← mkConstraintListAndProof envExpr used
    let sExprNat := mkNatLit scaleS
    let hS ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, sExprNat])

    let directDefEq ←
      if d1 == 1 && d2 == 1 then
        pure ((← isDefEq (mkApp2 (mkConst ``evalS) envExpr se1) lhs) &&
              (← isDefEq (mkApp2 (mkConst ``evalS) envExpr se2) rhs))
      else
        pure false
    if directDefEq then
      let annTarget := SExpr.add (.mul (.const (scaleS : Int)) (.sub s1 s2)) (sumIdeal usedPairs)
      let hAnn ← mkDecideProof (← mkEq (mkApp (mkConst ``compileS) (mkSExprLit annTarget)) mkNilBagExpr)
      let proof ← mkAppM ``ton_prove_eq_mod_list
        #[envExpr, sExprNat, hS, se1, se2, csExpr, hZero, hAnn]
      g.assign proof
    else
      let d1Expr := mkNatLit d1
      let d2Expr := mkNatLit d2
      let hd1 ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, d1Expr])
      let hd2 ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, d2Expr])
      let annTarget := SExpr.add (.mul (.const (scaleS : Int))
        (.sub (.mul (.const (d2 : Int)) s1) (.mul (.const (d1 : Int)) s2))) (sumIdeal usedPairs)
      let hAnn ← mkDecideProof (← mkEq (mkApp (mkConst ``compileS) (mkSExprLit annTarget)) mkNilBagExpr)
      let d1Rat ← mkAppOptM ``Nat.cast #[mkConst ``Rat, none, d1Expr]
      let d2Rat ← mkAppOptM ``Nat.cast #[mkConst ``Rat, none, d2Expr]
      let haTy ← mkEq (← mkAppM ``HMul.hMul #[d1Rat, lhs]) (mkApp2 (mkConst ``evalS) envExpr se1)
      let hbTy ← mkEq (← mkAppM ``HMul.hMul #[d2Rat, rhs]) (mkApp2 (mkConst ``evalS) envExpr se2)
      let haMVar ← mkFreshExprSyntheticOpaqueMVar haTy
      let hbMVar ← mkFreshExprSyntheticOpaqueMVar hbTy
      let oldGoals ← getGoals
      setGoals [haMVar.mvarId!, hbMVar.mvarId!]
      evalTactic (← `(tactic| all_goals (try simp only [ToNProver.evalS, ToNDSL.envAt, Int.ofNat_eq_natCast, Int.negSucc_eq]; try push_cast; try grind)))
      let leftover ← getGoals
      setGoals oldGoals
      if !leftover.isEmpty then
        throwError "ton_prove: could not verify denominator scaling on {lhs} = {rhs}"
      let proof ← mkAppM ``rat_eq_of_scaled_mod_annihilate
        #[envExpr, d1Expr, d2Expr, sExprNat, hd1, hd2, hS, lhs, rhs, se1, se2, csExpr, haMVar, hbMVar, hZero, hAnn]
      g.assign proof

/-! ## 5. The `ton_prove` & `ton_prove using [...]` Tactic -/

/-- Normalize `QuatQ` typeclass ops (`+`, `-`, `*`, `-q`, `c * q`, `0`, `1`) into `qAdd`/`qSub`/etc. -/
theorem quatQ_add_eq (a b : QuatQ) : a + b = qAdd a b := rfl
theorem quatQ_sub_eq (a b : QuatQ) : a - b = qSub a b := rfl
theorem quatQ_neg_eq (a : QuatQ) : -a = qNeg a := rfl
theorem quatQ_mul_eq (a b : QuatQ) : a * b = qMul a b := rfl
theorem quatQ_smul_eq (c : Rat) (a : QuatQ) : c * a = qScale c a := rfl
theorem quatQ_zero_eq : (0 : QuatQ) = qZero := rfl
theorem quatQ_one_eq : (1 : QuatQ) = qOne := rfl

private def normalizeQuatAndUnfold : TacticM Unit := do
  evalTactic (← `(tactic|
    try simp only [
      ToNDSL.quatQ_add_eq, ToNDSL.quatQ_sub_eq, ToNDSL.quatQ_neg_eq,
      ToNDSL.quatQ_mul_eq, ToNDSL.quatQ_smul_eq, ToNDSL.quatQ_zero_eq, ToNDSL.quatQ_one_eq,
      Kernel.Algebra.qAdd, Kernel.Algebra.qSub, Kernel.Algebra.qNeg,
      Kernel.Algebra.qScale, Kernel.Algebra.qMul, Kernel.Algebra.qConj,
      Kernel.Algebra.qIm, Kernel.Algebra.qRel, Kernel.Algebra.qDot,
      Kernel.Algebra.qNorm2, Kernel.Algebra.qCross, Kernel.Algebra.PureIm,
      Kernel.Algebra.qZero, Kernel.Algebra.qOne, Kernel.Algebra.qNegOne,
      Kernel.Algebra.qI, Kernel.Algebra.qJ, Kernel.Algebra.qK,
      Kernel.Dynamics.hurwitzT, Kernel.Dynamics.sForce,
      Kernel.Dynamics.Ray.mom, Kernel.Dynamics.Ray.Valid
    ] at *))
  evalTactic (← `(tactic| try dsimp only at *))

private partial def solveGoalRec (explicitHyps? : Option (Array Expr)) : TacticM Unit := do
  evalTactic (← `(tactic| try dsimp only))
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  if ty.isAppOfArity ``And 2 then
    evalTactic (← `(tactic| constructor))
    let sgs ← getGoals
    for sg in sgs do
      setGoals [sg]
      solveGoalRec explicitHyps?
    setGoals []
    return
  g.withContext do
    let some (eqTy, _, _) := ty.eq?
      | throwError "ton_prove: goal is not an equality (or conjunction of equalities): {ty}"
    let eqTyW ← whnf eqTy
    if eqTyW.isConstOf ``Kernel.Algebra.QuatQ then
      evalTactic (← `(tactic| ext))
      let sgs ← getGoals
      let labels := #["w", "x", "y", "z"]
      for i in [:sgs.length] do
        setGoals [sgs[i]!]
        evalTactic (← `(tactic| try dsimp only))
        let lbl := if i < labels.size then labels[i]! else s!"c{i}"
        solveRatEqGoal (← getMainGoal) explicitHyps? lbl
      setGoals []
    else if eqTyW.isConstOf ``Int then
      evalTactic (← `(tactic| apply ToNDSL.int_eq_of_rat_eq; push_cast))
      solveRatEqGoal (← getMainGoal) explicitHyps?
    else if eqTyW.isConstOf ``Rat then
      solveRatEqGoal g explicitHyps?
    else
      throwError "ton_prove: unsupported equality type {eqTyW} (supports Rat, Int, QuatQ, PureIm, And)"

syntax (name := tonProveTac) "ton_prove" (" using " "[" term,* "]")? : tactic

@[tactic tonProveTac]
def evalTonProve : Tactic := fun stx => do
  normalizeQuatAndUnfold
  let explicitHyps? : Option (Array Expr) ←
    if stx[1].isNone then
      pure none
    else
      let terms := stx[1][2].getSepArgs
      let mut arr : Array Expr := #[]
      for t in terms do
        let e ← elabTerm t none
        arr := arr.push e
      pure (some arr)
  solveGoalRec explicitHyps?

/-! ## 6. Paper-Style `law` / `claim` Macros & `#ton_residue` Discovery Command -/

declare_syntax_cat tonGiven
syntax "(" ident " : " term ")" : tonGiven
syntax "(" term ")" : tonGiven

private def tonGivenToBinder : TSyntax `tonGiven → MacroM (TSyntax `Lean.Parser.Term.bracketedBinder)
  | `(tonGiven| ($h:ident : $t:term)) => `(bracketedBinder| ($h : $t))
  | `(tonGiven| ($t:term))            => `(bracketedBinder| (_ : $t))
  | _                                 => Macro.throwUnsupported

/-- **`law`** — Executable math-paper theorem macro!
    Write clean math with optional `given (...)` assumptions; compiles automatically via `ton_prove`
    and prints the exact surviving physical remainder if false! -/
syntax (name := tonLawCmd0)
  (docComment)? "law " ident (ppSpace bracketedBinder)* " : " term : command
syntax (name := tonLawCmd1)
  (docComment)? "law " ident (ppSpace bracketedBinder)* " given" (ppSpace tonGiven)+ " : " term : command

/-- **`claim`** — Exact math-paper alias for `law`. -/
syntax (name := tonClaimCmd0)
  (docComment)? "claim " ident (ppSpace bracketedBinder)* " : " term : command
syntax (name := tonClaimCmd1)
  (docComment)? "claim " ident (ppSpace bracketedBinder)* " given" (ppSpace tonGiven)+ " : " term : command

macro_rules
  | `($[$doc:docComment]? law $name:ident $binders:bracketedBinder* : $ty:term) =>
    `($[$doc:docComment]? theorem $name $binders* : $ty := by ton_prove)
  | `($[$doc:docComment]? law $name:ident $binders:bracketedBinder* given $gs:tonGiven* : $ty:term) => do
    let gBinders ← gs.mapM tonGivenToBinder
    `($[$doc:docComment]? theorem $name $binders* $gBinders* : $ty := by ton_prove)
  | `($[$doc:docComment]? claim $name:ident $binders:bracketedBinder* : $ty:term) =>
    `($[$doc:docComment]? law $name $binders* : $ty)
  | `($[$doc:docComment]? claim $name:ident $binders:bracketedBinder* given $gs:tonGiven* : $ty:term) =>
    `($[$doc:docComment]? law $name $binders* given $gs* : $ty)

/-- Internal diagnostic tactic used by `#ton_residue` — prints exact physical remainder without failing! -/
syntax (name := tonResidueTac) "ton_residue_inspect" : tactic

@[tactic tonResidueTac]
def evalTonResidueInspect : Tactic := fun _ => do
  normalizeQuatAndUnfold
  evalTactic (← `(tactic| try dsimp only))
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let inspectScalar (sg : MVarId) (lbl : String) : TacticM MessageData := do
    sg.withContext do
      let sty ← instantiateMVars (← sg.getType)
      let some (_, lhs, rhs) := sty.eq?
        | return m!"(non-equality {sty})"
      let ((s1, d1), st1) ← (reifyRat lhs).run {}
      let ((s2, d2), st2) ← (reifyRat rhs).run st1
      let scaledDiff : SExpr :=
        if d1 == 1 && d2 == 1 then .sub s1 s2
        else .sub (.mul (.const (d2 : Int)) s1) (.mul (.const (d1 : Int)) s2)
      let rem0 := compileS scaledDiff
      if rem0.isEmpty then
        return m!"{lbl}0  (exact unconditional annihilation)"
      let (cs, st3) ← (collectAllConstraints none).run st2
      let origBags := cs.map (·.gBag)
      let (scaleS, remFinal, _) := reduceModIdeal rem0 origBags
      if remFinal.isEmpty then
        return m!"{lbl}0  (exact annihilation modulo {cs.size} constraints)"
      else
        let effScale := if d1 == 1 && d2 == 1 then scaleS else scaleS * d1 * d2
        let remMsg ← formatRemainder st3.atoms remFinal effScale
        return m!"{lbl}{remMsg}"
  g.withContext do
    let some (eqTy, _, _) := ty.eq?
      | throwError "#ton_residue: expected an equality `lhs = rhs`, got {ty}"
    let eqTyW ← whnf eqTy
    if eqTyW.isConstOf ``Kernel.Algebra.QuatQ then
      evalTactic (← `(tactic| ext))
      let sgs ← getGoals
      let labels := #["  w: ", "  x: ", "  y: ", "  z: "]
      let mut msgs : List MessageData := []
      for i in [:sgs.length] do
        setGoals [sgs[i]!]
        evalTactic (← `(tactic| try dsimp only))
        let m ← inspectScalar (← getMainGoal) (if i < labels.size then labels[i]! else "  c: ")
        msgs := msgs ++ [m]
      logInfo m!"#ton_residue (QuatQ):\n{MessageData.joinSep msgs m!"\n"}"
    else if eqTyW.isConstOf ``Int then
      evalTactic (← `(tactic| apply ToNDSL.int_eq_of_rat_eq; push_cast))
      let m ← inspectScalar (← getMainGoal) ""
      logInfo m!"#ton_residue (Int): {m}"
    else if eqTyW.isConstOf ``Rat then
      let m ← inspectScalar g ""
      logInfo m!"#ton_residue (Rat): {m}"
    else
      throwError "#ton_residue: unsupported type {eqTyW}"
  setGoals []

/-- **`#ton_residue`** — Live notebook-style algebraic discovery command!
    Computes & displays the exact canonical physical remainder of `lhs - rhs` modulo any `given`
    constraints, WITHOUT adding any declaration or failing compilation! -/
syntax (name := tonResidueCmd0)
  "#ton_residue" (ppSpace bracketedBinder)* " : " term : command
syntax (name := tonResidueCmd1)
  "#ton_residue" (ppSpace bracketedBinder)* " given" (ppSpace tonGiven)+ " : " term : command

private def runTonResidueProp (propStx : TSyntax `term) : CommandElabM Unit := do
  liftTermElabM do
    let propExpr ← Term.elabType propStx
    Term.synthesizeSyntheticMVarsNoPostponing
    let propExpr ← instantiateMVars propExpr
    let mv ← mkFreshExprMVar propExpr
    let _ ← Tactic.run mv.mvarId! do
      evalTactic (← `(tactic| intros))
      evalTactic (← `(tactic| ton_residue_inspect))

@[command_elab tonResidueCmd0]
def elabTonResidueCmd0 : CommandElab := fun stx => do
  match stx with
  | `(#ton_residue $binders:bracketedBinder* : $ty:term) =>
    let propStx ← liftMacroM `(∀ $binders*, $ty)
    runTonResidueProp propStx
  | _ => throwUnsupportedSyntax

@[command_elab tonResidueCmd1]
def elabTonResidueCmd1 : CommandElab := fun stx => do
  match stx with
  | `(#ton_residue $binders:bracketedBinder* given $gs:tonGiven* : $ty:term) =>
    let gBinders ← liftMacroM (gs.mapM tonGivenToBinder)
    let propStx ← liftMacroM `(∀ $binders* $gBinders*, $ty)
    runTonResidueProp propStx
  | _ => throwUnsupportedSyntax

end ToNDSL
