import Lean.Elab.Tactic
import Lean.Elab.Command
import Kernel.Rules
import Kernel.Algebra
import Kernel.Prover

/-!
# ToN polynomial and order tactics

`ton_prove` and `ton_nonneg` reflect ordered-field and integer arithmetic. Tracked
ideal reduction certifies equalities. Sum-of-squares certificates also use
weak and strict order hypotheses. The kernel checks the resulting polynomial
identities by reduction. The same compiler powers `law`, `claim`, and the
`#ton_residue` diagnostic command.
-/

set_option autoImplicit false

open Lean Elab Tactic Command Meta
open Kernel.Algebra ToNProver

/-- Expand this definition when reflecting a ToN goal or hypothesis. -/
register_label_attr ton_unfold

/-- A pair-settlement rule takes two recorded bounds and an equality of
quantities, and returns the corresponding scalar budget inequality. -/
register_label_attr ton_settle

namespace ToNDSL

/-! ## 1. Helper Soundness Lemmas (100% Pure Lean 4 Core) -/

section ScalarBridge

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
universe u
variable {F : Type u} [_root_.Kernel.Scalar F]

private theorem scalar_natCast_pos {d : Nat} (hd : 0 < d) : (0 : F) < (d : F) := by
  have h := OrderedRing.natCast_lt_natCast_of_lt (R := F) 0 d hd
  simpa only [Semiring.natCast_zero] using h

theorem rat_eq_of_mul_nat_pos (d : Nat) (hd : 0 < d) (a b : F)
    (h : (d : F) * a = (d : F) * b) : a = b := by
  have hp := scalar_natCast_pos (F := F) hd
  have inv := Field.mul_inv_cancel (show (d : F) ≠ 0 by grind only)
  grind only

theorem rat_eq_of_scaled_annihilate (env : Nat → F) (d1 d2 : Nat)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (a b : F) (e1 e2 : SExpr)
    (ha : (d1 : F) * a = evalS env e1)
    (hb : (d2 : F) * b = evalS env e2)
    (h : compileS (.sub (.mul (.const (d2 : Int)) e1) (.mul (.const (d1 : Int)) e2)) = []) :
    a = b := by
  have eq := ton_prove_eq env (.mul (.const (d2 : Int)) e1) (.mul (.const (d1 : Int)) e2) h
  simp only [evalS, Ring.intCast_natCast, ← ha, ← hb] at eq
  apply rat_eq_of_mul_nat_pos (d1 * d2) (Nat.mul_pos hd1 hd2)
  grind only [Semiring.natCast_mul]

theorem rat_eq_of_scaled_mod_annihilate (env : Nat → F) (d1 d2 S : Nat)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hS : 0 < S)
    (a b : F) (e1 e2 : SExpr) (cs : List (SExpr × SExpr))
    (ha : (d1 : F) * a = evalS env e1)
    (hb : (d2 : F) * b = evalS env e2)
    (hZero : AllEvalZero env cs)
    (hAnn : compileS (.add (.mul (.const (S : Int))
              (.sub (.mul (.const (d2 : Int)) e1) (.mul (.const (d1 : Int)) e2)))
              (sumIdeal cs)) = []) :
    a = b := by
  have eq := ton_prove_eq_mod_list env S hS
    (.mul (.const (d2 : Int)) e1) (.mul (.const (d1 : Int)) e2) cs hZero hAnn
  simp only [evalS, Ring.intCast_natCast, ← ha, ← hb] at eq
  apply rat_eq_of_mul_nat_pos (d1 * d2) (Nat.mul_pos hd1 hd2)
  grind only [Semiring.natCast_mul]

theorem rat_div_mul_sub_zero (a b : F) (hb : b ≠ 0) : b * (a / b) - a = 0 := by
  have h := Field.mul_inv_cancel hb
  grind only [Field.div_eq_mul_inv]

theorem rat_div_congr_sub_zero (a1 b1 a2 b2 : F) (ha : a1 = a2) (hb : b1 = b2) :
    a1 / b1 - a2 / b2 = 0 := by
  rw [ha, hb]
  grind only

/-- Expose an inverse to denominator cancellation as a quotient with numerator one. -/
@[ton_fold] theorem field_inv_as_div {K : Type u} [Field K] (x : K) : x⁻¹ = 1 / x := by
  rw [Field.div_eq_mul_inv, Semiring.one_mul]

@[ton_law] theorem scalar_div_pos {x y : F} (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos hx (Field.IsOrdered.inv_pos_iff.mpr hy)

private theorem scaledGap_nonneg (a b v : F) (d : Nat) (hd : 0 < d)
    (hv : v = (d : F) * (b - a)) : 0 ≤ v ↔ a ≤ b := by
  have h := Field.IsOrdered.mul_le_mul_iff_of_pos_left
    (a := 0) (b := b - a) (scalar_natCast_pos (F := F) hd)
  grind only

private theorem scaledGap_pos (a b v : F) (d : Nat) (hd : 0 < d)
    (hv : v = (d : F) * (b - a)) : 0 < v ↔ a < b := by
  have h := Field.IsOrdered.mul_lt_mul_iff_of_pos_left
    (a := 0) (b := b - a) (scalar_natCast_pos (F := F) hd)
  grind only

private theorem evalZeroLe (env : Nat → F) (e : SExpr)
    (h : evalS env (.const 0) ≤ evalS env e) : 0 ≤ evalS env e := by
  simpa only [evalS, Ring.intCast_zero] using h

private theorem evalZeroLt (env : Nat → F) (e : SExpr)
    (h : evalS env (.const 0) < evalS env e) : 0 < evalS env e := by
  simpa only [evalS, Ring.intCast_zero] using h

end ScalarBridge

theorem int_eq_of_rat_eq (a b : Int) (h : (a : Rat) = (b : Rat)) : a = b :=
  Rat.intCast_inj.mp h

theorem nat_eq_of_rat_eq (a b : Nat) (h : (a : Rat) = (b : Rat)) : a = b :=
  Rat.natCast_inj.mp h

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
/-- Interpret a two-component anonymous constructor as a dot product in a rational
    term. Keeping Lean's original syntax also preserves constructor patterns. -/
@[term_elab Lean.Parser.Term.anonymousCtor]
def elabQuatDot : Term.TermElab := fun stx expected? => do
  let `(⟨$p, $q⟩) := stx | throwUnsupportedSyntax
  Term.tryPostponeIfNoneOrMVar expected?
  if let some ty := expected? then
    let ty ← whnf ty
    unless ty.isMVar || ty.isConstOf ``Rat do throwUnsupportedSyntax
  Term.elabTerm (← `(Kernel.Algebra.qDot $p $q)) expected?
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
  numScale : Nat
  denScale : Nat
  deriving Inhabited

/-- Natural and integer endpoints embed into Rat. A scalar endpoint retains its carrier. -/
private structure OrderRelation where
  lower : Expr
  upper : Expr
  strict : Bool
  castEquiv? : Option Expr := none
  deriving Inhabited

private def isScalar (type : Expr) : MetaM Bool := do
  let cls ← mkAppM ``_root_.Kernel.Scalar #[type]
  return (← synthInstance? cls).isSome

private def orderRelation? (ty : Expr) : MetaM (Option OrderRelation) := do
  let ty := ty.consumeMData
  let strict := ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GT.gt 4
  let reversed := ty.isAppOfArity ``GE.ge 4 || ty.isAppOfArity ``GT.gt 4
  unless strict || reversed || ty.isAppOfArity ``LE.le 4 do return none
  let (lower, upper) := if reversed then (ty.getArg! 3, ty.getArg! 2)
                        else (ty.getArg! 2, ty.getArg! 3)
  let dom := ty.getArg! 0
  if ← isScalar dom then return some { lower, upper, strict }
  let dom ← whnf dom
  let (cast, equiv) ←
    if dom.isConstOf ``Int then
      pure (``Int.cast, if strict then ``Rat.intCast_lt_intCast else ``Rat.intCast_le_intCast)
    else if dom.isConstOf ``Nat then
      pure (``Nat.cast, if strict then ``Rat.natCast_lt_natCast else ``Rat.natCast_le_natCast)
    else return none
  let equiv ← mkAppOptM equiv #[some lower, some upper]
  let lower ← mkAppOptM cast #[mkConst ``Rat, none, lower]
  let upper ← mkAppOptM cast #[mkConst ``Rat, none, upper]
  return some { lower, upper, strict, castEquiv? := some equiv }

private structure OrderHyp where
  rel : OrderRelation
  gap : SExpr
  denom : Nat
  proof : Expr
  deriving Inhabited

private structure ReifyState where
  carrier : Expr := mkConst ``Rat
  collectOrders : Bool := false
  orderHyps : Array OrderHyp := #[]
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
  let e := e.consumeMData
  if e.isAppOfArity ``Int.cast 3 then
    let inner := e.getArg! 2
    if let some i ← getIntValue? inner then return some i
    let inner ← whnfR inner
    if inner.isAppOfArity ``Int.ofNat 1 then
      if let some n ← getNatValue? inner.appArg! then return some (n : Int)
    if inner.isAppOfArity ``Int.negSucc 1 then
      if let some n ← getNatValue? inner.appArg! then return some (Int.negSucc n)
  if e.isAppOfArity ``Nat.cast 3 then
    if let some n ← getNatValue? (e.getArg! 2) then return some (n : Int)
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
def envAt {F : Type _} [OfNat F 0] : List F → Nat → F
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => envAt xs n

private def proveEvalSZeroFromTactic (envExpr : Expr) (gSExpr : SExpr)
    (extraProof? : Option Expr := none) : TacticM Expr := do
  let gLit := mkSExprLit gSExpr
  let value ← mkAppM ``evalS #[envExpr, gLit]
  let ty ← mkEq value (← mkNumeral (← inferType value) 0)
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
  let zero ← mkNumeral (← inferType bExpr) 0
  let neTy ← mkAppM ``Ne #[bExpr, zero]
  let mv ← mkFreshExprSyntheticOpaqueMVar neTy
  let oldGoals ← getGoals
  let saved ← saveState
  try
    setGoals [mv.mvarId!]
    evalTactic (← `(tactic|
      first | assumption | exact Rat.ne_of_gt (by assumption)
            | exact Rat.ne_of_lt (by assumption)
            | grind only [→ Lean.Grind.Field.of_mul_eq_zero, → Lean.Grind.Field.of_pow_eq_zero]
            | grind))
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

private partial def reifyScalar (e : Expr) (collectDivCs : Bool := true) : ReifyM (SExpr × Nat) := do
  let e := e.consumeMData
  -- Reduce the structure constructor only. Fully reducing the resulting scalar
  -- could erase its ring syntax, e.g. by unfolding a quotient implementation.
  if let some projection := e.getAppFn.constName? then
    if projection matches .str _ "re" | .str _ "im" then
      if let some info ← getProjectionFnInfo? projection then
        if let some major := e.getAppArgs[info.numParams]? then
          if let some coordinate ← project? major info.i then
            return ← reifyScalar coordinate collectDivCs
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n ← getNatValue? (e.getArg! 1) then return (.const n, 1)
  if let some k ← extractRatIntLit? e then
    return (.const k, 1)
  if (e.isAppOfArity ``Int.cast 3 || e.isAppOfArity ``Nat.cast 3) &&
      (← get).carrier.isConstOf ``Rat then
    let mut thms : SimpTheorems := {}
    for n in #[``Rat.intCast_add, ``Rat.intCast_sub, ``Rat.intCast_mul, ``Rat.intCast_neg,
               ``Rat.intCast_pow, ``Rat.natCast_add, ``Rat.natCast_mul, ``Rat.natCast_pow] do
      thms ← thms.addConst n
    let ctx ← Simp.mkContext (simpTheorems := #[thms])
    let (result, _) ← simp e ctx
    if result.expr != e then return ← reifyScalar result.expr collectDivCs
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let (s1, d1) ← reifyScalar (e.getArg! 4) collectDivCs
    let (s2, d2) ← reifyScalar (e.getArg! 5) collectDivCs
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
    let (s1, d1) ← reifyScalar (e.getArg! 4) collectDivCs
    let (s2, d2) ← reifyScalar (e.getArg! 5) collectDivCs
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
    let (s1, d1) ← reifyScalar (e.getArg! 4) collectDivCs
    let (s2, d2) ← reifyScalar (e.getArg! 5) collectDivCs
    match s1, s2 with
    | .const 0, _ => return (.const 0, 1)
    | _, .const 0 => return (.const 0, 1)
    | .const c1, .const c2 => return mkReducedConst (c1 * c2) (d1 * d2)
    | _, _ => return (.mul s1 s2, d1 * d2)
  if e.isAppOfArity ``Neg.neg 3 then
    let (s1, d1) ← reifyScalar (e.getArg! 2) collectDivCs
    match s1 with
    | .const c => return mkReducedConst (-c) d1
    | _ => return (.neg s1, d1)
  if e.isAppOfArity ``HPow.hPow 6 then
    if let some n ← extractNatLit? (e.getArg! 5) then
      if n == 0 then return (.const 1, 1)
      let (s1, d1) ← reifyScalar (e.getArg! 4) collectDivCs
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
        let (s1, d1) ← reifyScalar numE collectDivCs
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
      let (sNum, numScale) ← reifyScalar numE collectDivCs
      let (sDen, denScale) ← reifyScalar denE collectDivCs
      let numBag := compileS sNum
      let denBag := compileS sDen
      let st2 ← get
      set { st2 with divAtoms := st2.divAtoms.push {
        atomIdx := idx, numExpr := numE, denExpr := denE, numBag, denBag, numScale, denScale
      }}
    return (.var idx, 1)
  let idx ← internAtom e
  return (.var idx, 1)

private def mkEnvExpr (st : ReifyState) : MetaM Expr := do
  mkAppM ``ToNDSL.envAt #[← mkListLit st.carrier st.atoms.toList]

/-- Reflection uses the canonical natural-number embedding of the scalar field. -/
private def scalarNatCast (carrier n : Expr) : MetaM Expr := do
  let inst ← mkAppOptM ``Lean.Grind.Semiring.natCast #[carrier, none]
  mkAppOptM ``Nat.cast #[carrier, inst, n]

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

private partial def relationHead (ty : Expr) : Expr :=
  match ty.consumeMData.headBeta with
  | .letE _ _ v body _ => relationHead (body.instantiate1 v)
  | e => e

/-- Harvest scalar `g = 0` constraints from a hypothesis expression `h` of type `ty`. -/
private partial def harvestHyp (h : Expr) (ty : Expr) (acc : Array CollectedConstraint) :
    ReifyM (Array CollectedConstraint) := do
  let ty := relationHead (← instantiateMVars ty)
  if ty.isAppOfArity ``And 2 then
    let acc ← harvestHyp (mkApp3 (mkConst ``And.left) (ty.getArg! 0) (ty.getArg! 1) h) (ty.getArg! 0) acc
    let acc ← harvestHyp (mkApp3 (mkConst ``And.right) (ty.getArg! 0) (ty.getArg! 1) h) (ty.getArg! 1) acc
    return acc
  if (← get).collectOrders then
    if let some rel ← orderRelation? ty then
      unless ← isDefEq (← inferType rel.lower) (← get).carrier do return acc
      let (gap, denom) ← reifyScalar (← mkAppM ``HSub.hSub #[rel.upper, rel.lower])
      let proof ← match rel.castEquiv? with
        | some equiv => mkAppM ``Iff.mpr #[equiv, h]
        | none => pure h
      modify fun st => { st with orderHyps := st.orderHyps.push { rel, gap, denom, proof } }
      return acc
  if let some (eqTy, lhs, rhs) := ty.eq? then
    let eqTyW ← whnf eqTy
    if ← isDefEq eqTy (← get).carrier then
      let (s1, d1) ← reifyScalar lhs
      let (s2, d2) ← reifyScalar rhs
      let gSExpr : SExpr :=
        if d1 == d2 then .sub s1 s2
        else .sub (.mul (.const (d2 : Int)) s1) (.mul (.const (d1 : Int)) s2)
      let gBag := compileS gSExpr
      if !gBag.isEmpty then
        return acc.push { gSExpr := gSExpr, gBag := gBag, hypProof? := some h }
    else if (eqTyW.isConstOf ``Int || eqTyW.isConstOf ``Nat) && (← get).carrier.isConstOf ``Rat then
      let (cast, inj) := if eqTyW.isConstOf ``Int then (``Int.cast, ``Rat.intCast_inj)
                         else (``Nat.cast, ``Rat.natCast_inj)
      let lhsR ← mkAppOptM cast #[mkConst ``Rat, none, lhs]
      let rhsR ← mkAppOptM cast #[mkConst ``Rat, none, rhs]
      let (s1, d1) ← reifyScalar lhsR
      let (s2, d2) ← reifyScalar rhsR
      let gSExpr : SExpr :=
        if d1 == d2 then .sub s1 s2
        else .sub (.mul (.const (d2 : Int)) s1) (.mul (.const (d1 : Int)) s2)
      let gBag := compileS gSExpr
      if !gBag.isEmpty then
        let hRat ← mkAppM ``Iff.mpr #[← mkAppOptM inj #[lhs, rhs], h]
        return acc.push { gSExpr := gSExpr, gBag := gBag, hypProof? := some hRat }
    else if eqTyW.isConstOf ``Kernel.Algebra.QuatQ then
      let mut out := acc
      for projName in #[``QuatQ.w, ``QuatQ.x, ``QuatQ.y, ``QuatQ.z] do
        let hProj ← mkAppM ``congrArg #[mkConst projName, h]
        let (tyProj, _) ← dsimp (← inferType hProj) (← Simp.mkContext)
        out ← harvestHyp hProj tyProj out
      return out
    else if let some name := eqTyW.getAppFn.constName? then
      unless isStructure (← getEnv) name do return acc
      let fields := getStructureFields (← getEnv) name
      if fields == #[`re, `im] then
        let mut out := acc
        for field in fields do
          let proj ← withLocalDeclD `z eqTy fun z => do
            mkLambdaFVars #[z] (← mkProjection z field)
          let hp ← mkAppM ``congrArg #[proj, h]
          out ← harvestHyp hp (← inferType hp) out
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
      if !decl.isImplementationDetail then
        cs ← harvestHyp decl.toExpr decl.type cs
  -- Now harvest automatic division constraints from any `A / B` atoms seen during reification!
  let st ← get
  let divAtoms := st.divAtoms
  -- 1) Pairwise unification of algebraically equal fractions `A1/B1 = A2/B2` (needs NO `B ≠ 0`!)
  for i in [:divAtoms.size] do
    let di := divAtoms[i]!
    for j in [:i] do
      let dj := divAtoms[j]!
      if bagScaleInt dj.numScale di.numBag == bagScaleInt di.numScale dj.numBag &&
         bagScaleInt dj.denScale di.denBag == bagScaleInt di.denScale dj.denBag then
        let gSExpr : SExpr := .sub (.var di.atomIdx) (.var dj.atomIdx)
        let gBag := compileS gSExpr
        if !gBag.isEmpty then
          cs := cs.push { gSExpr := gSExpr, gBag := gBag, hypProof? := none }
  -- 2) Clearing non-constant denominator `B * (A / B) - A = 0` whenever `B ≠ 0` follows from context!
  for di in divAtoms do
    if let some hNeZero ← tryProveNeZero? di.denExpr then
      let (sNum, dNum) ← reifyScalar di.numExpr false
      let (sDen, dDen) ← reifyScalar di.denExpr false
      -- (dNum) * (sDen * v_div) - (dDen) * sNum = 0
      let gSExpr : SExpr :=
        if dNum == dDen then .sub (.mul sDen (.var di.atomIdx)) sNum
        else .sub (.mul (.const (dNum : Int)) (.mul sDen (.var di.atomIdx)))
                  (.mul (.const (dDen : Int)) sNum)
      let gBag := compileS gSExpr
      if !gBag.isEmpty then
        let hDivEq ← mkAppM ``rat_div_mul_sub_zero #[di.numExpr, di.denExpr, hNeZero]
        cs := cs.push { gSExpr := gSExpr, gBag := gBag, hypProof? := some hDivEq }
  if st.collectOrders then
    for atom in (← get).atoms do
      if atom.isAppOfArity ``Nat.cast 3 then
        let h ← mkAppOptM ``Lean.Grind.OrderedRing.natCast_nonneg
          #[st.carrier, none, none, none, none, none, none, atom.getArg! 2]
        cs ← harvestHyp h (← inferType h) cs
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

private def solveScalarEqGoal (g : MVarId) (explicitHyps? : Option (Array Expr))
    (compLabel : String := "") : TacticM Unit := do
  g.withContext do
    let ty := relationHead (← instantiateMVars (← g.getType))
    let some (_, lhs, rhs) := ty.eq?
      | throwError "ton_prove: expected an equality goal, got {ty}"
    let ((s1, d1), st1) ← (reifyScalar lhs).run { carrier := ← inferType lhs }
    let ((s2, d2), st2) ← (reifyScalar rhs).run st1
    -- A chord slope requires cancellation in the localized polynomial ring:
    -- B * (A/B) = A alone does not exclude the spurious component B = 0.
    -- Core's field Gröbner solver introduces an inverse witness and produces
    -- a kernel-checked certificate. Supply proved nonvanishing facts also for
    -- signed and composite denominators. Keep explicit premise selection intact.
    if !st2.divAtoms.isEmpty && explicitHyps?.isNone then
      let saved ← saveState
      try
        let mut localized := g
        for fraction in st2.divAtoms do
          if let some nz ← tryProveNeZero? fraction.denExpr then
            let (_, g') ← localized.note `_ton_denominator nz
            localized := g'
        setGoals [localized]
        evalTactic (← `(tactic| grobner))
        if (← getGoals).isEmpty then return
        restoreState saved
      catch _ =>
        restoreState saved
    let diffExpr : SExpr :=
      if d1 == d2 then .sub s1 s2
      else .sub (.mul (.const (d2 : Int)) s1) (.mul (.const (d1 : Int)) s2)
    let rem0 := compileS diffExpr
    -- FAST PATH: unconditional annihilation succeeded immediately!
    if rem0.isEmpty then
      let envExpr ← mkEnvExpr st2
      let se1 := mkSExprLit s1
      let se2 := mkSExprLit s2
      let directDefEq ←
        if d1 == 1 && d2 == 1 then
          pure ((← isDefEq (← mkAppM ``evalS #[envExpr, se1]) lhs) &&
                (← isDefEq (← mkAppM ``evalS #[envExpr, se2]) rhs))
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
        let d1Rat ← scalarNatCast (← inferType lhs) d1Expr
        let d2Rat ← scalarNatCast (← inferType lhs) d2Expr
        let haTy ← mkEq (← mkAppM ``HMul.hMul #[d1Rat, lhs]) (← mkAppM ``evalS #[envExpr, se1])
        let hbTy ← mkEq (← mkAppM ``HMul.hMul #[d2Rat, rhs]) (← mkAppM ``evalS #[envExpr, se2])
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

    let envExpr ← mkEnvExpr st3
    let se1 := mkSExprLit s1
    let se2 := mkSExprLit s2
    let (csExpr, hZero) ← mkConstraintListAndProof envExpr used
    let sExprNat := mkNatLit scaleS
    let hS ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, sExprNat])

    let directDefEq ←
      if d1 == 1 && d2 == 1 then
        pure ((← isDefEq (← mkAppM ``evalS #[envExpr, se1]) lhs) &&
              (← isDefEq (← mkAppM ``evalS #[envExpr, se2]) rhs))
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
      let d1Rat ← scalarNatCast (← inferType lhs) d1Expr
      let d2Rat ← scalarNatCast (← inferType lhs) d2Expr
      let haTy ← mkEq (← mkAppM ``HMul.hMul #[d1Rat, lhs]) (← mkAppM ``evalS #[envExpr, se1])
      let hbTy ← mkEq (← mkAppM ``HMul.hMul #[d2Rat, rhs]) (← mkAppM ``evalS #[envExpr, se2])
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

/-! ## Exact sum-of-squares certificate search

The search uses rational matrices. Denominators are cleared only after a
decomposition is found, producing the integer syntax checked by the kernel.
-/

private abbrev SOSMatrix := Array (Array Rat)

private structure SOSRow where
  weight : Rat
  vector : Array Rat
  deriving Inhabited

private structure SOSCertificate where
  scale : Nat
  terms : List (Nat × SExpr × List Nat)
  cofacs : Array ToNProver.Bag
  bias : Nat
  strictIdxs : List Nat

private def sosVariables (p : ToNProver.Bag) : List Nat :=
  (p.flatMap (·.2)).eraseDups.mergeSort

private def sosHalfMonomial : Monom → Option Monom
  | [] => some []
  | x :: y :: rest => if x == y then (x :: ·) <$> sosHalfMonomial rest else none
  | [_] => none

/-- Quadratics use the complete affine linear basis, with the constant last.
For higher degrees use the monomial roots of even powers on the diagonal.
This sparse Gram basis recovers squares of bilinear minors, in particular
the Lagrange identities, without enumerating unrelated monomials. -/
private def sosBasis (p : ToNProver.Bag) : Array Monom :=
  if bagMaxDeg p ≤ 2 then ((sosVariables p).map ([·]) ++ [[]]).toArray
  else (p.filterMap fun (_, m) => sosHalfMonomial m).toArray

private def sosGram (p : ToNProver.Bag) (basis : Array Monom) : Option SOSMatrix := do
  let n := basis.size
  let mut gram := Array.replicate n (Array.replicate n (0 : Rat))
  for (c, m) in p do
    -- Prefer the diagonal representation of a square. Cross terms use a
    -- matching pair in the support, and contribute half to each triangle.
    if let some root := sosHalfMonomial m then
      if let some i := basis.idxOf? root then
        gram := gram.modify i fun row => row.set! i (c : Rat)
        continue
    let mut placed := false
    for i in [:n] do
      for j in [i+1:n] do
        if mergeMonom basis[i]! basis[j]! == m then
          let a : Rat := (c : Rat) / 2
          gram := gram.modify i fun row => row.set! j a
          gram := gram.modify j fun row => row.set! i a
          placed := true
          break
      if placed then break
    if !placed then return ← none
  return gram

/-- On failure retain a vector of negative curvature. Back substitution
annuls all earlier completed squares. On success retain the null vector
with final coordinate one when that coordinate is free. -/
private inductive SOSDecomposition where
  | positive (rows : Array SOSRow) (nullVector : Array Rat)
  | indefinite (pivot : Rat) (direction : Array Rat)
  deriving Inhabited

private def sosBackSubstitute (rows : Array SOSRow) (start : Array Rat) : Array Rat := Id.run do
  let mut v := start
  for r in rows.reverse do
    if let some k := r.vector.findIdx? (· != 0) then
      let mut rhs : Rat := 0
      for j in [k+1:v.size] do
        rhs := rhs + r.vector[j]! * v[j]!
      v := v.set! k (-rhs)
  return v

private def sosLDL (gram : SOSMatrix) : SOSDecomposition := Id.run do
  let mut a := gram
  let n := a.size
  let zero := Array.replicate n (0 : Rat)
  let mut rows := #[]
  for k in [:n] do
    let d := a[k]![k]!
    if d < 0 then
      return .indefinite d (sosBackSubstitute rows (zero.set! k 1))
    if d == 0 then
      -- Pivot on the other diagonal of this 2×2 block when possible.
      -- If both diagonals vanish, the signed sum of their basis vectors
      -- gives an exact negative diagonal after a rational change of basis.
      for j in [k+1:n] do
        let off := a[k]![j]!
        if off != 0 then
          let other := a[j]![j]!
          let (pivot, dir) := if other < 0 then (other, zero.set! j 1)
            else if other > 0 then
              (-(off * off) / other, (zero.set! k 1).set! j (-off / other))
            else
              let sign : Rat := if off > 0 then -1 else 1
              (2 * off * sign, (zero.set! k 1).set! j sign)
          return .indefinite pivot (sosBackSubstitute rows dir)
      continue
    let mut row := zero.set! k 1
    for j in [k+1:n] do
      row := row.set! j (a[k]![j]! / d)
    rows := rows.push ⟨d, row⟩
    for i in [k+1:n] do
      a := a.modify i fun old => old.mapIdx fun j v =>
        if k < j then v - d * row[i]! * row[j]! else v
  return .positive rows (sosBackSubstitute rows (zero.set! (n-1) 1))

private def sosWeightedSquares (p : ToNProver.Bag) : Option (List (Rat × ToNProver.Bag)) := do
  -- A negative coefficient of an even monomial cannot be a Gram diagonal.
  -- For example, -2*x²*y² couples x² and y² instead of weighting (x*y)².
  let basis := if bagMaxDeg p ≤ 2 then sosBasis p else
    (p.filterMap fun (c, m) => if c > 0 then sosHalfMonomial m else none).toArray
  let gram ← sosGram p basis
  let .positive rows _ := sosLDL gram | none
  return rows.toList.map fun row => Id.run do
    let d := row.vector.foldl (fun s q => Nat.lcm s q.den) 1
    let mut sq : ToNProver.Bag := []
    for i in [:basis.size] do
      let x := row.vector[i]!
      sq := cancelInsert (x.num * (d / x.den : Nat)) basis[i]! sq
    return (row.weight / ((d : Rat) * d), sq)

/-- Lift a quadratic to a diagonally dominant Gram matrix modulo
equalities of the form sum of coordinate squares = constant. Compute
the missing diagonal weight from the exact off-diagonal entries. -/
private def sosLiftNorms (p : ToNProver.Bag) (eqs : Array ToNProver.Bag) :
    Nat × ToNProver.Bag × Array Int := Id.run do
  let vars := sosVariables p
  let mut shifts := Array.replicate eqs.size (0 : Rat)
  let mut added : List (Nat × Rat) := []
  for i in [:eqs.size] do
    let g := eqs[i]!
    let diagonals := g.filter (fun t => !t.2.isEmpty)
    if diagonals.isEmpty || !diagonals.all (fun (_, m) => m.length == 2 && m[0]! == m[1]!) then
      continue
    if !g.any (fun (c, m) => m.isEmpty && c * diagonals.head!.1 < 0) then continue
    let mut need : Rat := 0
    let sign : Int := if diagonals.head!.1 > 0 then 1 else -1
    if !diagonals.all (fun (c, _) => sign * c > 0) then continue
    for (c, m) in diagonals do
      let v := m[0]!
      if !vars.contains v then continue
      let diag := (p.find? (fun t => t.2 == m)).map (·.1) |>.getD 0
      let covered := added.foldl (fun s (k, q) => if k == v then s + q else s) 0
      let edgeSum := p.foldl (fun (s : Rat) (b, edge) =>
        if edge.length ≤ 2 && edge.contains v && edge != m then s + (b.natAbs : Rat) / 2 else s) 0
      need := max need ((edgeSum - (diag : Rat) - covered) / (sign * c : Int))
    shifts := shifts.set! i ((sign : Rat) * need)
    for (c, m) in diagonals do
      added := (m[0]!, shifts[i]! * (c : Rat)) :: added
  let d := shifts.foldl (fun k q => Nat.lcm k q.den) 1
  let coefficients := shifts.map (fun q => q.num * ((d / q.den : Nat) : Int))
  let mut out := bagScaleInt (d : Int) p
  for i in [:eqs.size] do
    out := bagAdd out (bagScaleInt coefficients[i]! eqs[i]!)
  return (d, out, coefficients)

/-- Exact pseudo-division by a hypothesis product. If it succeeds,
`scale * p = product * quotient` in the ordinary polynomial ring. -/
private def sosDivide (p product : ToNProver.Bag) : Option (Nat × ToNProver.Bag) :=
  if product == [(1, [])] then some (1, p)
  else if product.isEmpty || bagMaxDeg product > bagMaxDeg p then none
  else
    let divisor : TrackedPoly := ⟨product, #[[(1, [])]]⟩
    let (k, rem, cofs) := pseudoReduceTarget #[divisor] 1 p #[[]] (p.length * (bagMaxDeg p + 1) + 16)
    if rem.isEmpty then some (k, bagNeg cofs[0]!) else none

private def sosFromProduct (reduced : Nat × ToNProver.Bag × Array ToNProver.Bag)
    (eqs : Array ToNProver.Bag) (idxs : List Nat) (product : ToNProver.Bag)
    (strictProduct strictGoal : Bool) : Option SOSCertificate := do
  let (baseScale, remainder, baseCofs) := reduced
  let (divScale, quotient) ← sosDivide remainder product
  let (liftScale, liftCofs, sqs) ←
    if let some sqs := sosWeightedSquares quotient then
      some (1, Array.replicate eqs.size (0 : Int), sqs)
    else if !eqs.isEmpty && bagMaxDeg quotient ≤ 2 then do
      let (d, lifted, cofs) := sosLiftNorms quotient eqs
      let sqs ← sosWeightedSquares lifted
      some (d, cofs, sqs)
    else none
  let d := sqs.foldl (fun k t => Nat.lcm k t.1.den) 1
  let mut bias : Nat := 0
  let mut terms := []
  for (weight, square) in sqs do
    let c := weight.num.toNat * (d / weight.den)
    if strictGoal && strictProduct && square.length == 1 && square.head!.2.isEmpty then
      bias := bias + c * square.head!.1.natAbs ^ 2
    else
      terms := (c, bagToSExpr square, idxs) :: terms
  if strictGoal && bias == 0 then return ← none
  let cofacs := baseCofs.mapIdx fun i cf =>
    bagAdd (bagScaleInt (d * liftScale * divScale : Nat) cf)
      (bagScaleInt ((d : Int) * liftCofs[i]!) product)
  return { scale := d * liftScale * divScale * baseScale, terms, cofacs, bias, strictIdxs := idxs }

/-- Group terms by their powers of individual nonnegative parameters. For
example, a weighted Gram determinant is a sum of squares of minors, each
multiplied by its own pair of weights. The existing certificate checker
checks each group and the identity for their sum together. -/
private def sosByWeights (reduced : Nat × ToNProver.Bag × Array ToNProver.Bag)
    (nonnegs : Array ToNProver.Bag) (strictHyps : Array Bool)
    (strictGoal : Bool) : Option SOSCertificate := do
  guard (!nonnegs.isEmpty)
  let (baseScale, target, baseCofs) := reduced
  let mut groups : Array (List Nat × ToNProver.Bag) := #[]
  for (coeff, monomial) in target do
    let mut root := monomial
    let mut weights : List Nat := []
    for i in [:nonnegs.size] do
      if let [(1, [v])] := nonnegs[i]! then
        weights := List.replicate (root.count v) i ++ weights
        root := root.filter (· != v)
    match groups.findIdx? (fun p => p.1 == weights) with
    | some k => groups := groups.modify k fun (_, bag) => (weights, cancelInsert coeff root bag)
    | none => groups := groups.push (weights, [(coeff, root)])
  guard (groups.size > 1)
  let mut squares : Array (Rat × ToNProver.Bag × List Nat) := #[]
  for (weights, poly) in groups do
    for (factor, square) in ← sosWeightedSquares poly do
      squares := squares.push (factor, square, weights)
  let d := squares.foldl (fun n t => Nat.lcm n t.1.den) 1
  let mut terms := []
  let mut bias := 0
  let mut strictIdxs := []
  for (weight, square, indices) in squares do
    let c := weight.num.toNat * (d / weight.den)
    if strictGoal && bias == 0 && indices.all (fun i => strictHyps[i]!) then
      if let [(v, [])] := square then
        bias := c * v.natAbs ^ 2
        strictIdxs := indices
        continue
    terms := (c, bagToSExpr square, indices) :: terms
  guard (!strictGoal || bias > 0)
  return { scale := d * baseScale, terms, cofacs := baseCofs.map (bagScaleInt d),
           bias, strictIdxs }

/-- Enumerate hypothesis products on demand. Each nonconstant factor raises
the degree, which bounds the depth independently of the number of hypotheses. -/
private def sosTryProducts (reduced : Nat × ToNProver.Bag × Array ToNProver.Bag)
    (eqs nonnegs : Array ToNProver.Bag) (strictHyps : Array Bool)
    (strictGoal : Bool) : Option SOSCertificate := do
  let maxDeg := bagMaxDeg reduced.2.1
  if let some c := sosFromProduct reduced eqs [] [(1, [])] true strictGoal then return c
  if let some c := sosByWeights reduced nonnegs strictHyps strictGoal then return c
  let rec search (idxs : List Nat) (product : ToNProver.Bag) (strict : Bool) :
      List Nat → Option SOSCertificate
    | [] => none
    | i :: rest => Id.run do
      let g := nonnegs[i]!
      let deg := bagMaxDeg g
      let nextStrict := strict && strictHyps[i]!
      if deg > 0 && bagMaxDeg product + deg ≤ maxDeg && (!strictGoal || nextStrict) then
        let next := bagMul product g
        if let some cert := sosFromProduct reduced eqs (i :: idxs) next nextStrict strictGoal then
          return some cert
        if let some cert := search (i :: idxs) next nextStrict rest then return some cert
      return search idxs product strict rest
  search [] [(1, [])] true (List.range nonnegs.size)

private def sosSearch (target : ToNProver.Bag) (eqs nonnegs : Array ToNProver.Bag)
    (strictHyps : Array Bool) (strictGoal : Bool) : Option SOSCertificate := Id.run do
  let emptyCofs := Array.replicate eqs.size ([] : ToNProver.Bag)
  if let some c := sosTryProducts (1, target, emptyCofs) eqs nonnegs strictHyps strictGoal then
    return some c
  if !eqs.isEmpty then
    let reduced := reduceModIdeal target eqs
    if let some c := sosTryProducts reduced eqs nonnegs strictHyps strictGoal then return some c
  -- An additive hypothesis may leave an independent quadratic SOS.
  for i in [:nonnegs.size] do
    let g := nonnegs[i]!
    if g.isEmpty then continue
    let ratios := g.filterMap fun (a, m) => do
      let (b, _) ← target.find? (fun t => t.2 == m)
      let r := (b : Rat) / (a : Rat)
      if r > 0 then some r else none
    for r in ratios.eraseDups do
      let rest := bagAdd (bagScaleInt r.den target) (bagScaleInt (-r.num) g)
      let reduced := reduceModIdeal rest eqs
      let needStrict := strictGoal && !strictHyps[i]!
      if let some c := sosTryProducts reduced eqs nonnegs strictHyps needStrict then
        let contribution := c.scale * r.num.toNat
        if strictGoal && !needStrict then
          return some { c with scale := c.scale * r.den, bias := contribution, strictIdxs := [i] }
        return some { c with
          scale := c.scale * r.den
          terms := (contribution, .const 1, [i]) :: c.terms }
  return none

/-- A column is a product of known nonnegative gaps. Its normal form is
`scale * product` modulo the equality hypotheses. -/
private structure ConeColumn where
  indices : List Nat
  normal : ToNProver.Bag
  scale : Nat
  square : SExpr
  deriving Inhabited

/-- Remove columns that would give a monomial a sign incompatible with
the target. Removing one column can force others to vanish. -/
private def conePrune (target : ToNProver.Bag) (columns : Array ConeColumn) : Array ConeColumn := Id.run do
  let mut active := columns
  for _ in [:columns.size] do
    let mut signs : Std.HashMap Monom (Bool × Bool) := {}
    for (a, m) in target do
      signs := signs.insert m (a < 0, a > 0)
    for col in active do
      for (a, m) in col.normal do
        let (pos, neg) := signs.getD m (false, false)
        signs := signs.insert m (pos || a > 0, neg || a < 0)
    let kept := active.filter fun col => col.normal.all fun (_, m) => signs.get? m == some (true, true)
    if kept.size == active.size then break
    active := kept
  return active

/-- Exact phase-I simplex in equality form. Artificial variables provide the
initial feasible basis. Bland's pivot order resolves degenerate ties. -/
private def coneCoefficients (target : ToNProver.Bag) (cols : Array ConeColumn) : Option (Array Rat) := Id.run do
  let monoms := ((target ++ cols.toList.flatMap (·.normal)).map (·.2)).eraseDups.toArray
  if monoms.size > 180 || cols.size > 600 then return none
  let coeff (m : Monom) (p : ToNProver.Bag) : Rat := ((p.find? (·.2 == m)).map (·.1) |>.getD 0 : Int)
  let n := cols.size
  let m := monoms.size
  let mut table := monoms.mapIdx fun i mon =>
    let rhs := coeff mon target
    let sign : Rat := if rhs < 0 then -1 else 1
    (cols.map fun col => sign * coeff mon col.normal) ++
      ((Array.replicate m (0 : Rat)).set! i 1) ++ #[sign * rhs]
  let mut basis := (Array.range m).map (n + ·)
  let rhsIdx := n + m
  -- Maximize minus the sum of the artificial variables.
  let mut objective := Array.ofFn (n := rhsIdx + 1) fun j =>
    table.foldl (fun a row => a + row[j.val]!) (0 : Rat) -
      (if n ≤ j.val && j.val < rhsIdx then 1 else 0)
  for _ in [:(5 * rhsIdx + 50)] do
    if objective[rhsIdx]! == 0 then
      let mut answer := Array.replicate n (0 : Rat)
      for i in [:m] do
        if basis[i]! < n then answer := answer.set! basis[i]! table[i]![rhsIdx]!
      return some answer
    let some enter := (Array.range rhsIdx).find? (fun j => objective[j]! > 0) | return none
    let mut leave : Option Nat := none
    for i in [:m] do
      if table[i]![enter]! ≤ 0 then continue
      if let some k := leave then
        let a := table[i]![rhsIdx]! * table[k]![enter]!
        let b := table[k]![rhsIdx]! * table[i]![enter]!
        if a > b || (a == b && basis[i]! ≥ basis[k]!) then continue
      leave := some i
    let some i := leave | return none
    let pivot := table[i]!.map (· / table[i]![enter]!)
    let eliminate (row : Array Rat) :=
      if row[enter]! == 0 then row else row.mapIdx fun j a => a - row[enter]! * pivot[j]!
    table := table.mapIdx fun k row => if k == i then pivot else eliminate row
    objective := eliminate objective
    basis := basis.set! i enter
  return none

/-- Search the cone spanned by products of hypotheses, including repeated
factors. Reconstruct the complete integral identity against the original
polynomials before handing it to the kernel's SOS checker. -/
private def sosCone (target : ToNProver.Bag) (eqs nonnegs : Array ToNProver.Bag)
    (stricts : Array Bool) (strictGoal : Bool) (includeSquares := false) : Option SOSCertificate := do
  guard (!nonnegs.isEmpty && nonnegs.size ≤ 32)
  let basis := eqs.map fun p => ({ poly := p, cofacs := #[] } : TrackedPoly)
  let normal (p : ToNProver.Bag) :=
    let (s, q, _) := pseudoReduceTarget basis 1 p #[]
    (s, q)
  let (s, goal) := normal target
  let degree := max (bagMaxDeg goal) (nonnegs.foldl (fun a g => max a (bagMaxDeg g)) 0)
  let one : ToNProver.Bag := [(1, [])]
  let mut columns : Array ConeColumn := #[⟨[], one, 1, .const 1⟩]
  for i in [:nonnegs.size] do
    let (d, p) := normal nonnegs[i]!
    if !p.isEmpty then columns := columns.push ⟨[i], p, d, .const 1⟩
  if includeSquares then
    -- Even monomials in the data give square generators at zero cost in assumptions.
    let support := target ++ eqs.toList.flatten ++ nonnegs.toList.flatten
    for root in (support.filterMap (fun (_, m) => sosHalfMonomial m)).eraseDups do
      if root.isEmpty then continue
      let (d, p) := normal [(1, mergeMonom root root)]
      if !p.isEmpty then columns := columns.push ⟨[], p, d, monomToSExpr root⟩
  let mut frontier := columns.extract 1 columns.size
  -- Large gaps are the seeds; remaining factors are at most linear.
  for depth in [:4] do
    let active := conePrune goal columns
    if let some weights := coneCoefficients goal active then
      let denominator := weights.foldl (fun acc q => Nat.lcm acc q.den) 1
      let mut terms := []
      let mut bias := 0
      let mut strictIdxs := []
      let mut residue := bagScaleInt (s * denominator) target
      for i in [:active.size] do
        let q := weights[i]!
        if q ≤ 0 then continue
        let col := active[i]!
        let w := q.num.toNat * (denominator / q.den) * col.scale
        let product := col.indices.foldl (fun p j => bagMul p nonnegs[j]!) one
        let sq := compileS col.square
        residue := bagAdd residue (bagScaleInt (-(w : Int)) (bagMul product (bagMul sq sq)))
        if strictGoal && bias == 0 && (compileS col.square == one) && col.indices.all (fun j => stricts[j]!) then
          bias := w
          strictIdxs := col.indices
        else terms := (w, col.square, col.indices) :: terms
      if !strictGoal || bias > 0 then
        let (k, r, cofacs) := reduceModIdeal residue eqs
        if r.isEmpty then
          return {
            scale := k * s * denominator, cofacs, bias := k * bias, strictIdxs
            terms := terms.map fun (w, sq, ids) => (k*w, sq, ids) }
    if depth == 3 || columns.size > 1600 then break
    let mut next := #[]
    for col in frontier do
      for j in [:nonnegs.size] do
        let g := nonnegs[j]!
        if bagMaxDeg g != 1 then continue
        if col.indices.length ≥ 2 && j < col.indices.head! then continue
        if col.indices.length == 1 && bagMaxDeg nonnegs[col.indices.head!]! == 1 &&
            j < col.indices.head! then continue
        let (d, p) := normal (bagMul col.normal g)
        if p.isEmpty || bagMaxDeg p > degree + 2 then continue
        next := next.push (⟨j :: col.indices, p, d * col.scale, col.square⟩ : ConeColumn)
    columns := columns ++ next
    frontier := next
  none

/-- A positive generator and the target can use different representatives
of the same equality class. Search using normal forms, then check the
resulting polynomial identity against the original generators. -/
private def discoverSOS (target : ToNProver.Bag) (eqs nonnegs : Array ToNProver.Bag)
    (strictHyps : Array Bool) (strictGoal : Bool) : Option SOSCertificate := do
  if let some c := sosSearch target eqs nonnegs strictHyps strictGoal then return c
  if eqs.isEmpty || nonnegs.isEmpty then return ← none
  let reduced := nonnegs.map fun p => reduceModIdeal p eqs
  let normalForms := reduced.map (·.2.1)
  if normalForms == nonnegs then return ← none
  let c ← sosSearch target eqs normalForms strictHyps strictGoal
  let scaleOf := fun (idxs : List Nat) => idxs.foldl (fun n i => n * reduced[i]!.1) 1
  let productOf := fun (idxs : List Nat) => idxs.foldl (fun b i => bagMul b nonnegs[i]!) [(1, [])]
  let terms := c.terms.map fun (w, sq, idxs) => (w * scaleOf idxs, sq, idxs)
  let bias := c.bias * scaleOf c.strictIdxs
  let mut diff := bagScaleInt c.scale target
  for (w, sq, idxs) in terms do
    let b := compileS sq
    diff := bagAdd diff (bagScaleInt (-(w : Int)) (bagMul (bagMul b b) (productOf idxs)))
  diff := bagAdd diff (bagScaleInt (-(bias : Int)) (productOf c.strictIdxs))
  let (k, residue, cofacs) := reduceModIdeal diff eqs
  if !residue.isEmpty then return ← none
  return {
    scale := k * c.scale
    terms := terms.map (fun (w, sq, idxs) => (k * w, sq, idxs))
    cofacs
    bias := k * bias
    strictIdxs := c.strictIdxs }

/-- Return a counterexample only after evaluating the original target and
every original premise at the proposed point using exact rational arithmetic. -/
private def sosCounterexample (target : ToNProver.Bag) (eqs nonnegs : Array ToNProver.Bag)
    (strictHyps : Array Bool) (strictGoal integral : Bool) :
    Option (Option Rat × Array Rat × Rat) := do
  let basis := sosBasis target
  let gram ← sosGram target basis
  let (pivot, v) := match sosLDL gram with
    | .indefinite d u => (some d, u)
    | .positive _ u => (none, u)
  let allVars := sosVariables (target ++ eqs.toList.flatten ++ nonnegs.toList.flatten)
  let n := allVars.foldl (fun k i => max k (i+1)) 0
  let zero := Array.replicate n (0 : Rat)
  let verify := fun (x : Array Rat) => Id.run do
    if integral && !x.all (·.den == 1) then return none
    let ev := evalBag (fun i => x[i]?.getD 0)
    let value := ev target
    if (if strictGoal then value ≤ 0 else value < 0) && eqs.all (fun p => ev p == 0) &&
        (nonnegs.toList.zip strictHyps.toList).all (fun (p, s) => if s then ev p > 0 else ev p ≥ 0) then
      return some (pivot, x, value)
    return none
  if let some witness := verify zero then return witness
  if bagMaxDeg target > 2 then
    -- A negative Gram direction is in monomial coordinates. Its coordinates
    -- cannot be assigned independently. Search for a realizable scalar point
    -- and check its original monomial values and all hypotheses.
    let samples : List Rat := if integral then [1, -1, 0, 2, -2] else [1, -1, 0, 2, -2, 1/2, -1/2]
    let rec tryPoints (x : Array Rat) : List Nat → Option (Option Rat × Array Rat × Rat)
      | [] => verify x
      | i :: is => samples.findSome? fun q => tryPoints (x.set! i q) is
    if allVars.length ≤ 4 then return ← tryPoints zero allVars
    let ones := Array.replicate n (1 : Rat)
    if let some witness := verify ones then return witness
    -- In higher dimensions try the variables supporting individual active
    -- Gram coordinates. Bound each scalar grid to four dimensions.
    for i in [:basis.size] do
      let vars := basis[i]!.eraseDups
      if v[i]! != 0 && vars.length ≤ 4 then
        for base in #[zero, ones] do
          if let some witness := tryPoints base vars then return witness
    return ← none
  let affine := v.back!
  let mut directions := zero
  for i in [:basis.size] do
    if let [j] := basis[i]! then directions := directions.set! j v[i]!
  let mut candidates := #[]
  if affine != 0 then
    candidates := candidates.push (directions.map (· / affine))
  else
    let linear := target.foldl (fun (s : Rat) (c, m) =>
      match m with | [j] => s + c * directions[j]! | _ => s) 0
    let constant := target.foldl (fun (s : Rat) (c, m) => if m.isEmpty then s + c else s) 0
    let d : Rat := -(pivot.getD (-1))
    let k := max 1 ((max constant (-constant) + max linear (-linear) + 1) / d + 1)
    candidates := candidates.push directions |>.push (directions.map (· * k))
  for point in candidates do
    let den := point.foldl (fun a q => Nat.lcm a q.den) 1
    let variants := if integral then
        #[point, point.map (· * den), point.map (fun q => (q.floor : Rat)), point.map (fun q => (q.ceil : Rat))]
      else #[point]
    for x in variants do
      if let some witness := verify x then return witness
  -- An unconstrained LDL point can violate a scalar premise. Affine
  -- signs are constant between successive roots, so also test boundaries
  -- and interval interiors, including unbounded intervals.
  if !eqs.isEmpty || !nonnegs.isEmpty then
    let mut roots := Array.replicate n ([] : List Rat)
    for p in #[target] ++ eqs ++ nonnegs do
      if let [(a, [i])] := p.filter (fun t => !t.2.isEmpty) then
        let b := (p.find? (fun t => t.2.isEmpty)).map (·.1) |>.getD 0
        roots := roots.modify i (fun rs => (-(b : Rat) / (a : Rat)) :: rs)
    for i in allVars do
      let sorted := (roots[i]!.eraseDups.mergeSort (· ≤ ·))
      if let first :: rest := sorted then
        let interiors := sorted.zipWith (fun a b => (a + b) / 2) rest
        for q in sorted ++ interiors ++ [first - 1, sorted.getLast! + 1] do
          let qs := if integral then [q, (q.floor : Rat), (q.ceil : Rat)] else [q]
          for z in qs do
            if let some witness := verify (zero.set! i z) then return witness
  none

/-! ## Reconstructing order proofs from reflected certificates -/

private def natPosProof (n : Nat) : MetaM Expr := do
  mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit n])

/-- The bridge checks only the equality between a reified value and its source
    expression. The order proof itself is supplied by the SOS kernel. -/
private def gapEquiv (rel : OrderRelation) (env : Expr) (gap : SExpr) (d : Nat) : TacticM Expr := do
  let value ← mkAppM ``evalS #[env, mkSExprLit gap]
  let dRat ← scalarNatCast (← inferType rel.lower) (mkNatLit d)
  let gapRat ← mkAppM ``HSub.hSub #[rel.upper, rel.lower]
  let scaled ← mkAppM ``HMul.hMul #[dRat, gapRat]
  let equality ← mkFreshExprSyntheticOpaqueMVar (← mkEq value scaled)
  let oldGoals ← getGoals
  try
    setGoals [equality.mvarId!]
    evalTactic (← `(tactic|
      simp only [ToNProver.evalS, ToNDSL.envAt, Rat.one_mul, Rat.intCast_add,
        Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_pow,
        Int.ofNat_eq_natCast, Int.negSucc_eq] <;> grind only))
  finally
    setGoals oldGoals
  return ← mkAppM (if rel.strict then ``scaledGap_pos else ``scaledGap_nonneg)
    #[rel.lower, rel.upper, value, mkNatLit d, ← natPosProof d, equality]

private def mkAndChain (ps : List Expr) : MetaM Expr :=
  ps.foldrM (fun p tail => mkAppM ``And.intro #[p, tail]) (mkConst ``True.intro)

/-- Validate the source claim at concrete scalar inputs. An atom may stand for a
    computed expression such as `x / x`; assigning that atom independently would
    only refute the reflected polynomial. Check every premise and the actual gap
    by kernel reduction before presenting the assignment as a counterexample. -/
private def verifyOrderWitness (rel : OrderRelation) (st : ReifyState) (point : Array Rat)
    (gapValue : Rat) : MetaM (Option (List MessageData)) := do
  let scalarAtoms := st.atoms.map fun atom =>
    if atom.isAppOfArity ``Int.cast 3 then atom.getArg! 2 else atom
  let mut vars := #[]
  let mut values := #[]
  let mut premises := #[]
  let mut labels := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let var := decl.toExpr
    if ← isProp decl.type then
      premises := premises.push (decl.type.replaceFVars vars values)
    if let some v := decl.value? then
      values := values.push (v.replaceFVars vars values)
      vars := vars.push var
    else
      let type ← whnf decl.type
      if type.isConstOf ``Rat || type.isConstOf ``Int then
        let q := (scalarAtoms.idxOf? var).bind (fun i => point[i]?) |>.getD 0
        if type.isConstOf ``Int && q.den != 1 then return none
        vars := vars.push var
        values := values.push (if type.isConstOf ``Rat then toExpr q else toExpr q.num)
        labels := labels.push m!"{decl.userName.eraseMacroScopes} = {q}"
  let lower := rel.lower.replaceFVars vars values
  let upper := rel.upper.replaceFVars vars values
  let failure ← mkAppM (if rel.strict then ``LE.le else ``LT.lt) #[upper, lower]
  let measured ← mkEq (← mkAppM ``HSub.hSub #[upper, lower]) (toExpr gapValue)
  for p in premises ++ #[failure, measured] do
    if p.hasFVar then return none
    try
      let proof ← instantiateMVars (← mkDecideProof p)
      unless (Lean.Kernel.check (← getEnv) {} proof).isOk do return none
    catch _ => return none
  return some labels.toList

private def failedOrderMessage (rel : OrderRelation) (gap : SExpr) (denom : Nat)
    (st : ReifyState) (eqs nonnegs : Array ToNProver.Bag) (stricts : Array Bool) : MetaM MessageData := do
  let target := compileS gap
  if st.carrier.isConstOf ``Rat then
    if let some (pivot, point, scaledValue) := sosCounterexample target eqs nonnegs stricts
        rel.strict rel.castEquiv?.isSome then
      let gapValue := scaledValue / (denom : Rat)
      if let some entries ← verifyOrderWitness rel st point gapValue then
        let pivotMsg := match pivot with
          | some d => m!"negative LDLᵀ pivot {d}\n"
          | none => m!""
        let inputs := if entries.isEmpty then m!"" else m!"{MessageData.joinSep entries m!", "}; "
        return m!"{pivotMsg}verified counterexample: {inputs}upper − lower = {gapValue}"
  return m!"no SOS certificate found; reflected gap: {← formatRemainder st.atoms target denom}"

private theorem cancelPositiveGap {F : Type _} [_root_.Kernel.Scalar F] {c g : F}
    (hc : 0 < c) (h : 0 ≤ c * g) : 0 ≤ g :=
  (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_left hc).mp
    (by simpa only [Lean.Grind.Semiring.mul_zero] using h)

private theorem cancelStrictGap {F : Type _} [_root_.Kernel.Scalar F] {c g : F}
    (hc : 0 < c) (h : 0 < c * g) : 0 < g :=
  (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_left hc).mp
    (by simpa only [Lean.Grind.Semiring.mul_zero] using h)

/-- If a direct certificate fails, a positive common factor may expose a
division relation or allow an inequality to cancel. Test positive generators
and products matching the actual denominators encountered in the goal. -/
private def scaledConeCertificate (gap : SExpr) (st : ReifyState)
    (eqs nonnegs : Array ToNProver.Bag) (stricts : Array Bool) (strictGoal : Bool) :
    Option (SExpr × List Nat × SOSCertificate) := do
  let positives := (Array.range nonnegs.size).filter fun i => stricts[i]! && !nonnegs[i]!.isEmpty
  let dens := st.divAtoms.map (·.denBag)
  let normalized (b : ToNProver.Bag) := bagDivInt (bagGcd 0 b) b
  let mut candidates := positives.map fun i => ([i], st.orderHyps[i]!.gap)
  for den in dens do
    let mut rest := normalized den
    let mut factors := []
    let mut product : Option SExpr := none
    for _ in [:bagMaxDeg den] do
      if rest == [(1, [])] then break
      let some (j, q) := positives.findSome? (fun i => do
        let g := normalized nonnegs[i]!
        guard (bagMaxDeg g > 0)
        let (_, q) ← sosDivide rest g
        pure (i, normalized q)) | break
      factors := j :: factors
      product := some (product.elim (st.orderHyps[j]!.gap) (.mul (st.orderHyps[j]!.gap) ·))
      rest := q
    if rest == [(1, [])] && factors.length > 1 then
      if let some p := product then candidates := candidates.push (factors, p)
  for (indices, factor) in candidates do
    let scaled := .mul factor gap
    if let some c := sosCone (compileS scaled) eqs nonnegs stricts strictGoal then
      return (scaled, indices, c)
  none

private def positiveGapProduct (hs : Array Expr) : List Nat → MetaM Expr
  | [] => throwError "empty common factor"
  | [i] => pure hs[i]!
  | i :: rest => do mkAppM ``Lean.Grind.OrderedRing.mul_pos #[hs[i]!, ← positiveGapProduct hs rest]

/-- Refute an inconsistent system by expressing the negative of a strictly
positive product as an SOS modulo its equality ideal. The resulting certificate
has target zero and a positive bias. -/
private def contradictionSOS (eqs nonnegs : Array ToNProver.Bag) (stricts : Array Bool) :
    Option SOSCertificate := do
  let candidates := (Array.range stricts.size).filter (fun i => stricts[i]!)
  for i in candidates.reverse do
    for factors in [[i], [i, i]] do
      let product := factors.foldl (fun b j => bagMul b nonnegs[j]!) [(1, [])]
      let opposite := bagNeg product
      if let some c := discoverSOS opposite eqs nonnegs stricts false <|>
          sosCone opposite eqs nonnegs stricts false (includeSquares := true) then
        return {c with bias := c.scale, strictIdxs := factors}
  none

private theorem leByRefutingReverse {F : Type _} [_root_.Kernel.Scalar F] {a b : F}
    (refute : b < a → (0 : F) < 0) : a ≤ b :=
  Classical.byContradiction fun h => Std.lt_irrefl (refute (Std.not_le.mp h))

private theorem ltByRefutingReverse {F : Type _} [_root_.Kernel.Scalar F] {a b : F}
    (refute : b ≤ a → (0 : F) < 0) : a < b :=
  Classical.byContradiction fun h => Std.lt_irrefl (refute (Std.not_lt.mp h))

private def checkOrder (g : MVarId) (rel : OrderRelation) (explicitHyps? : Option (Array Expr))
    (diagnostic := false) (refutation := false) : TacticM Unit := g.withContext do
  let source ← mkAppM ``HSub.hSub #[rel.upper, rel.lower]
  let ((gap, denom), st₀) ← (reifyScalar source).run { carrier := ← inferType source, collectOrders := true }
  let (cs, st) ← (collectAllConstraints explicitHyps?).run st₀
  let eqs := cs.map (·.gBag)
  let nonnegs := st.orderHyps.map (compileS ·.gap)
  let stricts := st.orderHyps.map (·.rel.strict)
  let direct := if refutation then contradictionSOS eqs nonnegs stricts else
    discoverSOS (compileS gap) eqs nonnegs stricts rel.strict <|>
      sosCone (compileS gap) eqs nonnegs stricts rel.strict
  let some (certifiedGap, factors, cert) := (direct.map (fun c => (gap, [], c))) <|>
      scaledConeCertificate gap st eqs nonnegs stricts rel.strict
    | let msg ← failedOrderMessage rel gap denom st eqs nonnegs stricts
      if diagnostic then logInfo m!"#ton_residue: {msg}"; return
      throwError "ton_prove: {msg}"
  let env ← mkEnvExpr st
  let mut used := #[]
  for i in [:cs.size] do
    if !cert.cofacs[i]!.isEmpty then used := used.push (bagToSExpr cert.cofacs[i]!, cs[i]!)
  let (eqList, eqProof) ← mkConstraintListAndProof env used
  let nonnegList ← mkListLit (mkConst ``SExpr) (st.orderHyps.toList.map (mkSExprLit ·.gap))
  let mut hNN := #[]
  let mut hOrder := #[]
  for hyp in st.orderHyps do
    let h ← mkAppM ``Iff.mpr #[← gapEquiv hyp.rel env hyp.gap hyp.denom, hyp.proof]
    hOrder := hOrder.push h
    hNN := hNN.push (← if hyp.rel.strict then mkAppM ``Std.le_of_lt #[h] else pure h)
  let nnProof ← mkAndChain hNN.toList
  let terms ← cert.terms.mapM fun (c, sq, idxs) =>
    mkAppM ``PosTerm.mk #[mkNatLit c, mkSExprLit sq, toExpr idxs]
  let termList ← mkListLit (mkConst ``PosTerm) terms
  let exprs := #[mkSExprLit certifiedGap, mkSExprLit (.const 0), eqList, nonnegList, termList]
  let scale := mkNatLit cert.scale
  let hScale ← natPosProof cert.scale
  let residualArgs := #[scale] ++ exprs
  let masterArgs := #[env, scale, hScale] ++ exprs
  let (master, args, residual) ← if rel.strict then do
    let bias := mkNatLit cert.bias
    let indices := cert.strictIdxs
    let prodList ← mkListLit (mkConst ``SExpr) (indices.map fun i => mkSExprLit st.orderHyps[i]!.gap)
    let posProof ← mkAndChain (indices.map fun i => hOrder[i]!)
    pure (``ton_prove_lt, masterArgs ++ #[bias, ← natPosProof cert.bias, prodList, eqProof, nnProof, posProof],
      mkAppN (mkConst ``ltResidual) (residualArgs ++ #[bias, prodList]))
  else
    pure (``ton_prove_le, masterArgs ++ #[eqProof, nnProof], mkAppN (mkConst ``leResidual) residualArgs)
  let hAnn ← mkDecideProof (← mkEq (mkApp (mkConst ``compileS) residual) mkNilBagExpr)
  let reflected ← mkAppM master (args.push hAnn)
  let reflected ← mkAppM (if rel.strict then ``evalZeroLt else ``evalZeroLe)
    #[env, mkSExprLit certifiedGap, reflected]
  let reflected ← if factors.isEmpty then pure reflected else
    mkAppM (if rel.strict then ``cancelStrictGap else ``cancelPositiveGap)
      #[← positiveGapProduct hOrder factors, reflected]
  let proof ← mkAppM ``Iff.mp #[← gapEquiv rel env gap denom, reflected]
  let proof ← match rel.castEquiv? with
    | some equiv => mkAppM ``Iff.mp #[equiv, proof]
    | none => pure proof
  g.assign proof
  if diagnostic then
    if let .error _ := Lean.Kernel.check (← getEnv) {} (← instantiateMVars hAnn) then
      throwError "#ton_residue: the kernel rejected the SOS identity"
    logInfo m!"#ton_residue: verified SOS certificate ({cert.terms.length} squares, scale {cert.scale})"

/-! ## 5. The `ton_prove` & `ton_prove using [...]` Tactic -/

/-- Normalize `QuatQ` typeclass ops (`+`, `-`, `*`, `-q`, `c * q`, `0`, `1`) into `qAdd`/`qSub`/etc. -/
theorem quatQ_add_eq (a b : QuatQ) : a + b = qAdd a b := rfl
theorem quatQ_sub_eq (a b : QuatQ) : a - b = qSub a b := rfl
theorem quatQ_neg_eq (a : QuatQ) : -a = qNeg a := rfl
theorem quatQ_mul_eq (a b : QuatQ) : a * b = qMul a b := rfl
theorem quatQ_smul_eq (c : Rat) (a : QuatQ) : c * a = qScale c a := rfl
theorem quatQ_zero_eq : (0 : QuatQ) = qZero := rfl
theorem quatQ_one_eq : (1 : QuatQ) = qOne := rfl

/-- A proposition-valued ledger exposes its proved fields to the same rule engine
    as a list of individual hypotheses. Typeclass instances stay implicit. -/
private def exposeRecordPremises : TacticM Unit := withMainContext do
  let env ← getEnv
  let mut g ← getMainGoal
  let mut work := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && !decl.binderInfo.isInstImplicit then
      work := work.push decl.toExpr
  for h in work do
    let ty ← inferType h
    let name := ty.getAppFn.constName?.getD .anonymous
    if name == ``And || !isStructure env name then continue
    for f in getStructureFields env name do
      let field ← mkProjection h f
      if ← isProp (← inferType field) then
        let (_, next) ← g.note f field
        g := next
  setGoals [g]

/-- Instantiate proved order laws at applications already present in the problem.
    Matching the function heads keeps unrelated spectral and analytic laws dormant. -/
private partial def applicationTerms (e : Expr) (acc : Array Expr) : Array Expr := Id.run do
  let e := e.consumeMData
  if !e.isApp || e.hasLooseBVars || acc.contains e then return acc
  let mut terms := acc.push e
  for arg in e.getAppArgs do terms := applicationTerms arg terms
  return terms

/-- Arithmetic heads do not identify a particular external law. Index their
non-arithmetic children instead, so an energy identity such as N(x)² = Q(x)
can be instantiated when the problem mentions N(x). -/
private partial def principalApplications (e : Expr) : Array Expr := Id.run do
  let e := e.consumeMData
  let some name := e.getAppFn.constName? | return #[]
  if !e.isApp then return #[]
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow].contains name &&
      e.getAppNumArgs == 6 then
    return principalApplications (e.getArg! 4) ++ principalApplications (e.getArg! 5)
  if e.isAppOfArity ``Neg.neg 3 then return principalApplications (e.getArg! 2)
  if [``OfNat.ofNat, ``Nat.cast, ``Int.cast].contains name then return #[]
  return #[e]

private def ruleAnchors (ty : Expr) : Array Expr :=
  if let some (_, lhs, _) := ty.eq? then principalApplications lhs
  else if [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].contains (ty.getAppFn.constName?.getD .anonymous) &&
          ty.getAppNumArgs == 4 then #[ty.getArg! 2, ty.getArg! 3]
  else #[ty]

private def arithmeticHead (n : Name) : Bool :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``Neg.neg,
   ``OfNat.ofNat, ``Nat.cast, ``Int.cast, ``And, ``Eq, ``LE.le, ``LT.lt].contains n

private def instantiateRule? (name : Name) (position : Nat) (source : Expr) : TacticM (Option Expr) := do
  let oldGoals ← getGoals
  let saved ← saveState
  try
    let rule ← mkConstWithFreshMVarLevels name
    let (args, infos, conclusion) ← forallMetaTelescope (← inferType rule)
    let some anchor := (ruleAnchors conclusion)[position]? | return none
    unless ← withReducible (isDefEq anchor source) do
      restoreState saved
      return none
    for i in [:args.size] do
      let arg := args[i]!
      if ← arg.mvarId!.isAssigned then continue
      let argTy ← instantiateMVars (← inferType arg)
      if infos[i]!.isInstImplicit then
        arg.mvarId!.assign (← synthInstance argTy)
      else if ← isProp argTy then
        if argTy.hasExprMVar then throwError "unbound rule premise"
        setGoals [arg.mvarId!]
        evalTactic (← `(tactic| first | assumption | grind (ematch := 0) (splits := 0) only))
      else throwError "unbound rule parameter"
    let proof ← instantiateMVars (mkAppN rule args)
    if proof.hasExprMVar then throwError "incomplete rule application"
    setGoals oldGoals
    return some proof
  catch _ =>
    restoreState saved
    return none

private def augmentByLaws : TacticM Unit := do
  -- Each pass can use the preceding pass's conclusions as premises.
  for _ in [:3] do
    let grew ← withMainContext do
      let mut g ← getMainGoal
      let mut terms := applicationTerms (← g.getType) #[]
      let mut known := #[]
      for decl in ← getLCtx do
        if !decl.isImplementationDetail && (← isProp decl.type) then
          terms := applicationTerms decl.type terms
          known := known.push decl.type
      let mut grew := false
      for name in ← labelled `ton_law do
        let info ← getConstInfo name
        let (_, _, body) ← forallMetaTelescope info.type
        let anchors := ruleAnchors body
        for i in [:anchors.size] do
          let some head := anchors[i]!.getAppFn.constName? | continue
          if arithmeticHead head then continue
          for e in terms do
            if e.getAppFn.constName? != some head then continue
            if let some proof ← instantiateRule? name i e then
              let ty ← inferType proof
              if known.contains ty then continue
              let (_, next) ← g.note `_ton_law proof
              g := next
              known := known.push ty
              grew := true
      setGoals [g]
      return grew
    unless grew do return

/-- Recognize order reflection by a unary map whose application occurs on both
    sides of a premise, in the same argument order as the conclusion. -/
private def orderMap? (rule : Name) (rel : Name) : MetaM (Option Name) := do
  forallTelescope (← getConstInfo rule).type fun args conclusion => do
    unless conclusion.isAppOfArity rel 4 do return none
    let x := conclusion.getArg! 2
    let y := conclusion.getArg! 3
    unless x.isFVar && y.isFVar do return none
    for arg in args do
      let ty ← inferType arg
      if ty.isAppOfArity rel 4 then
        let lhs := ty.getArg! 2
        let rhs := ty.getArg! 3
        if lhs.isApp && rhs.isApp && lhs.appFn! == rhs.appFn! &&
            lhs.appArg! == x && rhs.appArg! == y then
          return lhs.getAppFn.constName?
    return none

/-- Follow the syntax of the positive scalar expression. Retain certificates for
    each factor so the conditional inner log folds consume them locally. -/
private partial def provePositive (goal : MVarId) (signs : Array (Name × Name))
    (seen : Array Expr) : TacticM (Array Expr) := goal.withContext do
  let ty ← instantiateMVars (← goal.getType)
  if seen.contains ty then throwError "cyclic positivity rule"
  try
    goal.assumption
    return #[← instantiateMVars (mkMVar goal)]
  catch _ => pure ()
  unless ty.isAppOfArity ``LT.lt 4 do throwError "expected a strict positivity premise"
  let head := (ty.getArg! 3).getAppFn.constName?
  for (op, rule) in signs do
    if head != some op then continue
    let saved ← saveState
    try
      let subgoals ← goal.apply (← mkConstWithFreshMVarLevels rule)
      let mut certs := #[]
      for subgoal in subgoals do
        certs := certs ++ (← provePositive subgoal signs (seen.push ty))
      return certs.push (← instantiateMVars (mkMVar goal))
    catch _ => restoreState saved
  if head == some ``OfNat.ofNat then
    setGoals [goal]
    evalTactic (← `(tactic| grind only))
    return #[← instantiateMVars (mkMVar goal)]
  throwError "could not prove positivity of {ty.getArg! 3}"

private def positivityRules : MetaM (Array (Name × Name)) := do
  let mut signs := #[ (``HMul.hMul, ``Lean.Grind.OrderedRing.mul_pos) ]
  for name in ← labelled `ton_law do
    let sign ← forallTelescope (← getConstInfo name).type fun _ c => do
      if c.isAppOfArity ``LT.lt 4 && (c.getArg! 2).isAppOfArity ``OfNat.ofNat 3 then
        if (← getNatValue? ((c.getArg! 2).getArg! 1)) == some 0 then
          return (c.getArg! 3).getAppFn.constName?
      return none
    if let some op := sign then signs := signs.push (op, name)
  return signs

elab "ton_fold_positive" : tactic => withMainContext do
  discard <| provePositive (← getMainGoal) (← positivityRules) #[]
  setGoals []

/-- Keep a definitional law's actual proof reflexive. This lets Lean retain the
    same definitional-rewrite metadata as for a hand-written `rfl` proof. -/
private def closeReflexive? : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target := relationHead (← instantiateMVars (← goal.getType))
  if let some (_, lhs, rhs) := target.eq? then
    if ← isDefEq lhs rhs then
      goal.assign (← mkEqRefl lhs)
      replaceMainGoal []
      return true
  if let some (lhs, rhs) := target.iff? then
    if ← isDefEq lhs rhs then
      goal.assign (← mkAppOptM ``Iff.rfl #[lhs])
      replaceMainGoal []
      return true
  return false

/-- Closed finite arithmetic certificates can use their computable decision
    procedure. Give this optional reduction at most 1,000 Lean heartbeats
    within the enclosing tactic budget and preserve the goal on failure. -/
private def closeClosedDecidable? : TacticM Bool := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasFVar || target.hasMVar then return false
  let used := (← IO.getNumHeartbeats) - (← readThe Core.Context).initHeartbeats
  let cap := used + 1000 * 1000
  let saved ← saveState
  tryCatchRuntimeEx (do
    withTheReader Core.Context (fun c =>
      { c with maxHeartbeats := if c.maxHeartbeats == 0 then cap else min cap c.maxHeartbeats }) do
      evalTactic (← `(tactic| decide))
    return true) fun ex => do
      if ex.isInterrupt then throw ex
      restoreState saved
      return false

/-- Prove a cancellation premise from the nonzero leaves of a field expression.
This traverses products, quotients, inverses and natural powers without expanding
powers. Ledger registers the field lemmas after the tactic module is loaded. -/
private partial def fieldUnit (q : Expr) : TacticM Expr := do
  let q := q.consumeMData
  let K ← inferType q
  let ty ← mkAppM ``Ne #[q, ← mkNumeral K 0]
  let goal ← mkFreshExprSyntheticOpaqueMVar ty
  try
    goal.mvarId!.assumption
    return ← instantiateMVars goal
  catch _ => pure ()
  if q.isAppOfArity ``HMul.hMul 6 || q.isAppOfArity ``HDiv.hDiv 6 then
    let x := q.getArg! 4
    let y := q.getArg! 5
    let rule := if q.isAppOfArity ``HMul.hMul 6 then `Kernel.Ledger.mul_ne_zero_iff
                else `Kernel.Ledger.div_ne_zero_iff
    let eqv ← mkAppOptM rule #[K, none, x, y]
    return ← mkAppM ``Iff.mpr #[eqv, ← mkAppM ``And.intro #[← fieldUnit x, ← fieldUnit y]]
  if q.isAppOfArity ``Inv.inv 3 then
    let x := q.getArg! 2
    let eqv ← mkAppOptM `Kernel.Ledger.inv_ne_zero_iff #[K, none, x]
    return ← mkAppM ``Iff.mpr #[eqv, ← fieldUnit x]
  if q.isAppOfArity ``HPow.hPow 6 then
    if (← inferType (q.getArg! 5)).isConstOf ``Nat then
      return ← mkAppM `Kernel.Ledger.pow_ne_zero #[← fieldUnit (q.getArg! 4), q.getArg! 5]
  if q.isAppOfArity ``OfNat.ofNat 3 then
    if (← getNatValue? (q.getArg! 1)) == some 1 then
      return ← mkAppM ``Ne.symm #[← mkAppOptM ``Lean.Grind.Field.zero_ne_one #[K, none]]
  for rule in #[``Lean.Grind.Preorder.ne_of_gt, ``Lean.Grind.Preorder.ne_of_lt] do
    let saved ← saveState
    try
      for premise in ← goal.mvarId!.apply (← mkConstWithFreshMVarLevels rule) do
        premise.assumption
      return ← instantiateMVars goal
    catch _ => restoreState saved
  throwError "missing nonzero premise for {q}"

elab "ton_fold_nonzero" : tactic => withMainContext do
  let g ← getMainGoal
  let some (K, x, y) ← matchNe? (← g.getType) | throwError "expected a nonzero premise"
  unless ← isDefEq y (← mkNumeral K 0) do throwError "expected a nonzero premise"
  g.assign (← fieldUnit x)
  replaceMainGoal []


/-- The simplifier indexes oriented rules by head symbol and visits children before
    the parent. When a homomorphism distributes over a constructor, recursively
    normalize the new child applications before returning to reflection. -/
private def foldTerms : TacticM Unit := do
  if ← closeReflexive? then return
  let names ← labelled `ton_fold
  if names.isEmpty then return
  let rules : TSyntaxArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
      `Lean.Parser.Tactic.simpLemma] ← names.mapM fun n => do
    return ⟨(← `(Parser.Tactic.simpLemma| ↑ $(mkIdent n):ident)).raw⟩
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false })
    (disch := first | assumption | ton_fold_nonzero | ton_fold_positive) only [$rules,*] at *))

private def mentionsConst (e : Expr) (name : Name) : Bool :=
  (e.find? fun s => s.isConstOf name).isSome

/-- Prove positivity before transporting the comparison. An explicit scale
    selects its order reflection law directly. Other transports are discovered
    only when a hypothesis mentions the same order map. -/
private def tryOrderTransport (finish : TacticM Unit) (logScale := false) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let goal ← g.getType
  let rel ←
    if goal.isAppOfArity ``LE.le 4 || goal.isAppOfArity ``GE.ge 4 then pure ``LE.le
    else if goal.isAppOfArity ``LT.lt 4 || goal.isAppOfArity ``GT.gt 4 then pure ``LT.lt
    else throwError "expected an order relation"
  let rules ← if logScale then pure #[if rel == ``LE.le then `Kernel.Ledger.LogScale.le_of_log_le
                               else `Kernel.Ledger.LogScale.lt_of_log_lt] else labelled `ton_law
  for rule in rules do
    let some f ← orderMap? rule rel | continue
    let containsMap := fun e => mentionsConst e f
    if containsMap goal then continue
    unless logScale || (← getLCtx).any (fun d => !d.isImplementationDetail && containsMap d.type) do continue
    let save ← saveState
    try
      let signs ← positivityRules
      let subgoals ← g.apply (← mkConstWithFreshMVarLevels rule)
      let mut facts := #[]
      let mut comparisons := #[]
      for sg in subgoals do
        if containsMap (← sg.getType) then comparisons := comparisons.push sg
        else facts := facts ++ (← provePositive sg signs #[])
      for sg in comparisons do
        let mut current := sg
        for proof in facts do
          let (_, next) ← current.note `_ton_positive proof
          current := next
        setGoals [current]
        foldTerms
        if !(← getGoals).isEmpty then finish
        unless (← getGoals).isEmpty do throwError "unproved transported comparison"
      setGoals []
      return
    catch _ => restoreState save
  throwError "no applicable order transport law"

/-- Split a field equality into orders when its sign information distinguishes
the two roots of a polynomial. Refute the reversed comparison by cancellation. -/
private partial def refuteReverseOrder : TacticM Unit := withMainContext do
  let original ← getMainGoal
  let target := relationHead (← instantiateMVars (← original.getType))
  if target.isAppOfArity ``And 2 then
    for goal in ← original.apply (← mkConstWithFreshMVarLevels ``And.intro) do
      setGoals [goal]
      refuteReverseOrder
    setGoals []
    return
  let goals ← if target.isAppOfArity ``Eq 3 then
    original.apply (← mkConstWithFreshMVarLevels ``Std.le_antisymm)
  else pure [original]
  for goal in goals do
    goal.withContext do
      let some rel ← orderRelation? (← instantiateMVars (← goal.getType)) | throwError "expected scalar order"
      let [reverse] ← goal.apply (← mkConstWithFreshMVarLevels
          (if rel.strict then ``ltByRefutingReverse else ``leByRefutingReverse))
        | throwError "expected a single reverse comparison"
      let (_, contradiction) ← reverse.intro1
      setGoals [contradiction]
      let some zeroOrder ← orderRelation? (← instantiateMVars (← contradiction.getType))
        | throwError "expected strict zero comparison"
      checkOrder contradiction zeroOrder none (refutation := true)
  setGoals []

private def normalizeQuatAndUnfold : TacticM Unit := do
  -- Preserve a registered structural law such as norm(conj z) before unfolding
  -- the constructor implementation would erase its matching operation.
  foldTerms
  if (← getGoals).isEmpty then return
  let builtins := #[``ToNDSL.quatQ_add_eq, ``ToNDSL.quatQ_sub_eq, ``ToNDSL.quatQ_neg_eq,
      ``ToNDSL.quatQ_mul_eq, ``ToNDSL.quatQ_smul_eq, ``ToNDSL.quatQ_zero_eq,
      ``ToNDSL.quatQ_one_eq, ``Kernel.Algebra.qAdd, ``Kernel.Algebra.qSub,
      ``Kernel.Algebra.qNeg, ``Kernel.Algebra.qScale, ``Kernel.Algebra.qMul,
      ``Kernel.Algebra.qConj, ``Kernel.Algebra.qIm, ``Kernel.Algebra.qRel,
      ``Kernel.Algebra.qDot, ``Kernel.Algebra.qNorm2, ``Kernel.Algebra.qCross,
      ``Kernel.Algebra.PureIm, ``Kernel.Algebra.qZero, ``Kernel.Algebra.qOne,
      ``Kernel.Algebra.qNegOne, ``Kernel.Algebra.qI, ``Kernel.Algebra.qJ,
      ``Kernel.Algebra.qK]
  let defs : TSyntaxArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
      `Lean.Parser.Tactic.simpLemma] ← (builtins ++ (← labelled `ton_unfold)).mapM fun n => do
    return ⟨(← `(Parser.Tactic.simpLemma| $(mkIdent n):ident)).raw⟩
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [$defs,*] at *))
  evalTactic (← `(tactic| try dsimp only at *))
  unless (← getGoals).isEmpty do foldTerms

/-- Constructor eta and congruence split a Cartesian complex into components even
    when its declaration has no extensionality attribute. -/
private def splitStructure (g : MVarId) (type left right : Expr) : TacticM Unit := do
  let name := type.getAppFn.constName?.getD .anonymous
  let fields := getStructureFields (← getEnv) name
  if fields != #[`re, `im] then evalTactic (← `(tactic| ext1)); return
  let ctor := getStructureCtor (← getEnv) name
  let expand := fun side => do
    let values ← fields.mapM fun f => do mkProjection side f
    mkAppOptM ctor.name ((type.getAppArgs ++ values).map some)
  let expanded ← mkEq (← expand left) (← expand right)
  setGoals [← g.change expanded]
  evalTactic (← `(tactic| congr 1))

private partial def solveGoalRec (explicitHyps? : Option (Array Expr)) : TacticM Unit := do
  evalTactic (← `(tactic| try dsimp only))
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let ty ← g.withContext do pure (relationHead (← instantiateMVars (← g.getType)))
  if ← closeReflexive? then return
  if ty.isAppOfArity ``And 2 then
    evalTactic (← `(tactic| constructor))
    let sgs ← getGoals
    for sg in sgs do
      setGoals [sg]
      solveGoalRec explicitHyps?
    setGoals []
    return
  g.withContext do
    if let some rel ← orderRelation? ty then
      checkOrder g rel explicitHyps?
      return
    let some (eqTy, left, right) := ty.eq?
      | throwError "ton_prove: expected an equality or order relation, got {ty}"
    let eqTyW ← whnf eqTy
    if eqTyW.isConstOf ``Kernel.Algebra.QuatQ then
      evalTactic (← `(tactic| ext))
      let sgs ← getGoals
      let labels := #["w", "x", "y", "z"]
      for i in [:sgs.length] do
        setGoals [sgs[i]!]
        evalTactic (← `(tactic| try dsimp only))
        let lbl := if i < labels.size then labels[i]! else s!"c{i}"
        solveScalarEqGoal (← getMainGoal) explicitHyps? lbl
      setGoals []
    else if eqTyW.isConstOf ``Int then
      evalTactic (← `(tactic| apply ToNDSL.int_eq_of_rat_eq; push_cast))
      solveScalarEqGoal (← getMainGoal) explicitHyps?
    else if eqTyW.isConstOf ``Nat then
      evalTactic (← `(tactic| apply ToNDSL.nat_eq_of_rat_eq; push_cast))
      solveScalarEqGoal (← getMainGoal) explicitHyps?
    else if ← isScalar eqTy then
      solveScalarEqGoal g explicitHyps?
    else if isStructure (← getEnv) (eqTyW.getAppFn.constName?.getD .anonymous) then
      splitStructure g eqTyW left right
      for sg in ← getGoals do
        setGoals [sg]
        foldTerms
        unless (← getGoals).isEmpty do solveGoalRec explicitHyps?
      setGoals []
    else
      throwError "ton_prove: unsupported equality type {eqTyW}"

/-- The two-dimensional Gram determinant of any two finite coordinate rows is
    a sum of squared minors. Its sign bounds their inner product and therefore
    the length of the row sum. All three identities are checked after reflection. -/
private theorem triangleOfGram {F : Type _} [_root_.Kernel.Scalar F]
    (r s t dot area : F) (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : 0 ≤ area)
    (hgram : (r*s)*(r*s) = dot*dot + area)
    (hsum : t*t = r*r + s*s + 2*dot) : t ≤ r+s := by
  have bound {x y : F} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
    by_cases rev : y < x
    · have := Lean.Grind.OrderedRing.mul_pos (show 0 < x-y by grind only) (show 0 < x+y by grind only)
      grind only
    · grind only
  have hd := bound (Lean.Grind.OrderedRing.mul_nonneg hr hs) (show dot*dot ≤ (r*s)*(r*s) by grind only)
  apply bound (by grind only)
  grind only

private def squareBase? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``HMul.hMul 6 then
    if ← isDefEq (e.getArg! 4) (e.getArg! 5) then return e.getArg! 4
  if e.isAppOfArity ``HPow.hPow 6 then
    if (← getNatValue? (e.getArg! 5)) == some 2 then return e.getArg! 4
  return none

private partial def coordinateRow? (expr : Expr) : MetaM (Option (Array Expr)) := do
  if expr.isAppOfArity ``HAdd.hAdd 6 then
    let some a ← coordinateRow? (expr.getArg! 4) | return none
    let some b ← coordinateRow? (expr.getArg! 5) | return none
    return some (a ++ b)
  return (← squareBase? expr).map (fun a => #[a])

private def rowFor (length : Expr) : MetaM (Array Expr × Expr) := do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    for (square, sum) in #[(lhs,rhs), (rhs,lhs)] do
      let some r ← squareBase? square | continue
      unless ← isDefEq r length do continue
      if let some row ← coordinateRow? sum then return (row, decl.toExpr)
  throwError "no coordinate squares for {length}"

private def closeGramPremise (ty : Expr) (eqs : Array Expr) : TacticM Expr := do
  let wanted ← mkFreshExprSyntheticOpaqueMVar ty
  setGoals [wanted.mvarId!]
  if ty.eq?.isSome then
    solveScalarEqGoal wanted.mvarId! (some eqs)
  else
    evalTactic (← `(tactic| try assumption))
    unless (← getUnsolvedGoals).isEmpty do solveGoalRec (some #[])
  let proof ← instantiateMVars wanted
  if proof.hasExprMVar then throwError "unclosed Gram certificate"
  return proof

private def proveCoordinateTriangle : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``LE.le 4 do throwError "expected a weak comparison"
  let t := ty.getArg! 2
  let sum := ty.getArg! 3
  unless sum.isAppOfArity ``HAdd.hAdd 6 do throwError "expected a sum of two lengths"
  let r := sum.getArg! 4
  let s := sum.getArg! 5
  let (a, ra) ← rowFor r
  let (b, sb) ← rowFor s
  let (c, tc) ← rowFor t
  unless !a.isEmpty && a.size == b.size && b.size == c.size do throwError "incompatible coordinate rows"
  let mul := fun x y => mkAppM ``HMul.hMul #[x,y]
  let add := fun x y => mkAppM ``HAdd.hAdd #[x,y]
  let mut dot ← mkNumeral (ty.getArg! 0) 0
  let mut area := dot
  for i in [:a.size] do
    checkSystem "coordinate Gram certificate"
    unless ← isDefEq c[i]! (← add a[i]! b[i]!) do throwError "row is not the sum of its inputs"
    dot ← add dot (← mul a[i]! b[i]!)
    for j in [:i] do
      let cross ← mkAppM ``HSub.hSub #[← mul a[i]! b[j]!, ← mul a[j]! b[i]!]
      area ← add area (← mul cross cross)
  let fn ← mkAppM ``triangleOfGram #[r, s, t, dot, area]
  let (premises, _, _) ← forallMetaTelescope (← inferType fn)
  for p in premises do
    let proof ← closeGramPremise (← instantiateMVars (← inferType p)) #[ra, sb, tc]
    p.mvarId!.assign proof
  g.assign (← instantiateMVars (mkAppN fn premises))
  setGoals []

/-- Keep both representatives of a fold in one congruence-closure graph. The
    ordinary oriented pass handles normalization. This fallback allows folds to
    match in either direction modulo already proved equalities. Each new term
    can trigger at most two further generations, with no case-search branches. -/
private def saturateFolds : TacticM Unit := do
  let mut equations : TSyntaxArray ``Parser.Tactic.grindParam := #[]
  for n in ← labelled `ton_fold do
    let info ← getConstInfo n
    unless info.isTheorem do continue
    let (_, _, body) ← forallMetaTelescope info.type
    if body.eq?.isSome then
      equations := equations.push (← `(Parser.Tactic.grindParam| _=_ $(mkIdent n):ident))
  if equations.isEmpty then throwError "no fold equations"
  evalTactic (← `(tactic| grind (ematch := 3) (gen := 2) (genLocal := 2)
    (instances := 128) (splits := 0) +lax only [$equations,*]))

/-- Match the selected conclusion, then close every induced premise at the
    scalar floor. One further registered rule may bridge a premise. A rule
    requiring an undetermined witness or revisiting the same goal is skipped. -/
private def backwardSnap (depth : Nat) (seen : Array Expr) : TacticM Unit := do
  match depth with
  | 0 => throwError "backward rule depth exhausted"
  | remaining + 1 => withMainContext do
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    if seen.contains target then throwError "cyclic rule premise"
    let head := target.getAppFn
    for name in ← labelled `ton_law do
      let info ← getConstInfo name
      let (_, _, body) ← forallMetaTelescope info.type
      if body.getAppFn.constName? != head.constName? then continue
      let saved ← saveState
      try
        let subgoals ← withReducible <| g.apply (← mkConstWithFreshMVarLevels name)
        for sg in subgoals do
          sg.withContext do
            let ty ← instantiateMVars (← sg.getType)
            unless !ty.hasExprMVar && (← isProp ty) do throwError "unbound rule parameter"
            setGoals [sg]
            foldTerms
            if !(← getUnsolvedGoals).isEmpty then
              evalTactic (← `(tactic| first | assumption | (solve | omega) | skip))
            if !(← getUnsolvedGoals).isEmpty then
              let start ← saveState
              try
                solveGoalRec none
              catch _ =>
                restoreState start
                backwardSnap remaining (seen.push target)
            unless (← getUnsolvedGoals).isEmpty do throwError "uncertified rule premise"
        setGoals []
        return
      catch _ => restoreState saved
    throwError "no matching law with certified premises"

/-- A local premise can determine parameters absent from a rule's conclusion.
Backtrack across the supplied facts so several premises agree on one witness. -/
private partial def matchLawPremises (premises : List Expr) (facts : Array Expr) : MetaM Bool := do
  match premises with
  | [] => return true
  | premise :: rest =>
    if ← premise.mvarId!.isAssigned then return ← matchLawPremises rest facts
    let wanted ← instantiateMVars (← inferType premise)
    for fact in facts do
      let state ← saveState
      if ← withReducible (isDefEq wanted (← inferType fact)) then
        premise.mvarId!.assign fact
        if ← matchLawPremises rest facts then return true
      restoreState state
    return false

/-- Apply a registered law to its original statement, before a fold or quaternion
expansion erases its shape. Conjunctions can combine independently registered laws. -/
private partial def matchOriginalLaw (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let facts ← (← getLocalHyps).filterM (fun h => do isProp (← inferType h))
  for fact in facts do
    if ← withReducible (isDefEq target (← inferType fact)) then
      goal.assign fact
      return
  for name in ← labelled `ton_law do
    let head := (← getConstInfo name).type.getForallBody.getAppFn.constName?
    unless head == target.getAppFn.constName? do continue
    let state ← saveState
    try
      let rule ← mkConstWithFreshMVarLevels name
      let (args, infos, result) ← forallMetaTelescope (← inferType rule)
      unless ← withReducible (isDefEq target result) do throwError "different conclusion"
      let premises ← args.filterM fun arg => do isProp (← inferType arg)
      unless ← matchLawPremises premises.toList facts do throwError "unmatched premises"
      for i in [:args.size] do
        let arg := args[i]!
        if ← arg.mvarId!.isAssigned then continue
        unless infos[i]!.isInstImplicit do throwError "undetermined parameter"
        arg.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType arg)))
      let proof ← instantiateMVars (mkAppN rule args)
      if proof.hasExprMVar then throwError "undetermined premises"
      goal.assign proof
      return
    catch _ => restoreState state
  if target.isAppOfArity ``And 2 then
    let subgoals ← goal.apply (← mkConstWithFreshMVarLevels ``And.intro)
    subgoals.forM matchOriginalLaw
    return
  throwError "no registered law matches the original statement"

/-- Reify each nonzero input once. Atom certificates come from the transaction
itself, so a user need not repeat nonvanishing premises for every denominator. -/
private structure LedgerAtoms where
  values : Array Expr := #[]
  nonzero : Array Expr := #[]

private abbrev LedgerM := StateT LedgerAtoms TacticM

private def quoteLaurent : Laurent → Expr
  | .one => mkConst ``Laurent.one
  | .var i => mkApp (mkConst ``Laurent.var) (mkNatLit i)
  | .mul a b => mkApp2 (mkConst ``Laurent.mul) (quoteLaurent a) (quoteLaurent b)
  | .div a b => mkApp2 (mkConst ``Laurent.div) (quoteLaurent a) (quoteLaurent b)
  | .inv a => mkApp (mkConst ``Laurent.inv) (quoteLaurent a)
  | .pow a n => mkApp2 (mkConst ``Laurent.pow) (quoteLaurent a) (mkNatLit n)

private partial def ledgerQuantity (q nz : Expr) : LedgerM Laurent := do
  let q := q.consumeMData
  if q.isAppOfArity ``OfNat.ofNat 3 then
    if (← getNatValue? (q.getArg! 1)) == some 1 then return .one
  let mul := q.isAppOfArity ``HMul.hMul 6
  if mul || q.isAppOfArity ``HDiv.hDiv 6 then
    let x := q.getArg! 4
    let y := q.getArg! 5
    let rule := if mul then `Kernel.Ledger.mul_ne_zero_iff else `Kernel.Ledger.div_ne_zero_iff
    let iff ← mkAppOptM rule #[← inferType x, none, x, y]
    let pair ← mkAppM ``Iff.mp #[iff, nz]
    let l ← ledgerQuantity x (← mkAppM ``And.left #[pair])
    let r ← ledgerQuantity y (← mkAppM ``And.right #[pair])
    return if mul then .mul l r else .div l r
  if q.isAppOfArity ``Inv.inv 3 then
    let x := q.getArg! 2
    let iff ← mkAppOptM `Kernel.Ledger.inv_ne_zero_iff #[← inferType x, none, x]
    return .inv (← ledgerQuantity x (← mkAppM ``Iff.mp #[iff, nz]))
  if q.isAppOfArity ``HPow.hPow 6 then
    if (← inferType (q.getArg! 5)).isConstOf ``Nat then
      if let some n ← extractNatLit? (q.getArg! 5) then
        if n > 0 then
          let x := q.getArg! 4
          let iff ← mkAppOptM `Kernel.Ledger.pow_ne_zero_iff #[← inferType x, none, x, mkNatLit n,
            ← natPosProof n]
          return .pow (← ledgerQuantity x (← mkAppM ``Iff.mp #[iff, nz])) n
  let st ← get
  for i in [:st.values.size] do
    if ← withReducible (isDefEq st.values[i]! q) then return .var i
  set ({ values := st.values.push q, nonzero := st.nonzero.push nz } : LedgerAtoms)
  return .var st.values.size

private def ledgerUnits (K : Expr) (atoms : LedgerAtoms) : MetaM Expr := do
  let predicate ← withLocalDeclD `x K fun x => do
    mkLambdaFVars #[x] (← mkAppM ``Ne #[x, ← mkNumeral K 0])
  let unitType ← mkAppM ``Subtype #[predicate]
  let mut units := #[]
  for i in [:atoms.values.size] do
    units := units.push (← mkAppOptM ``Subtype.mk #[K, predicate, atoms.values[i]!, atoms.nonzero[i]!])
  mkListLit unitType units.toList

/- Prove multiplicative equality directly over a field, even when it has no order.
   A missing unit or unmatched exponent leaves the goal to the other solvers. -/
private def closeLaurentEquality : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some (K, x, y) := (← g.getType).eq? | throwError "expected field equality"
  let (left, atoms) ← (ledgerQuantity x (← fieldUnit x)).run {}
  let (right, atoms) ← (ledgerQuantity y (← fieldUnit y)).run atoms
  unless (List.range atoms.values.size).all (fun i => left.exponent i == right.exponent i) do
    throwError "unbalanced Laurent exponents"
  g.assign (← mkAppM ``laurentEqual #[← ledgerUnits K atoms, quoteLaurent left, quoteLaurent right,
    ← mkEqRefl (toExpr true)])
  replaceMainGoal []

/-- A posted inequality can participate on the same footing as a bundled bound
once its quantity has a nonzero witness. -/
private def asLedgerBound? (h ty : Expr) : TacticM (Option Expr) := do
  if ty.isAppOf `Kernel.Ledger.LedgerBound then
    -- For n = 0 the base need not be a unit. Distribute a symbolic power of a
    -- quotient first, so its powered numerator and denominator can serve as units.
    let mut rules : SimpTheorems := {}
    rules ← rules.addConst ``Lean.Grind.Semiring.pow_zero
    if (← getEnv).contains `Kernel.Ledger.div_pow then rules ← rules.addConst `Kernel.Ledger.div_pow
    let (result, _) ← simp ty (← Simp.mkContext (simpTheorems := #[rules]))
    if let some eq := result.proof? then return some (← mkAppM ``Eq.mp #[eq, h])
    return some h
  let some lower := (if ty.isAppOfArity ``LE.le 4 then some (ty.getArg! 2)
    else if ty.isAppOfArity ``GE.ge 4 then some (ty.getArg! 3) else none) | return none
  unless lower.isAppOf `Kernel.Ledger.Account.post do return none
  let qty := lower.appArg!
  try
    return some (← mkAppM `Kernel.Ledger.LedgerBound.mk #[← fieldUnit qty, h])
  catch _ => return none

/-- Keep the posting's source name alongside the normalized proof. In particular,
simplifying a powered quotient must not erase the name of the transaction. -/
private structure LedgerPosting where
  label : Name
  bound : Expr
  deriving Inhabited

private structure LedgerCycle where
  paid : Expr
  legs : Array (LedgerPosting × Nat)

/-- Solve simultaneous affine posting and budget inequalities. Homogenizing
with t ≥ 1 turns each strict row into a margin of 1 without fixing its size
in the original units. Signed unknowns are differences of simplex columns. -/
private def ledgerAffinePoint (rows : Array (Bag × Bool)) (n : Nat) : Option (Array Rat) := do
  let coefficient (m : Monom) (p : Bag) := (p.find? (·.2 == m)).map (·.1) |>.getD 0
  let column (v : Array Int) : ConeColumn :=
    ⟨[], (v.mapIdx fun i k => (k, [i])).toList.filter (·.1 != 0), 1, .const 1⟩
  let mut columns := #[]
  for i in [:n] do
    let v := rows.map fun (p, _) => coefficient [i] p
    columns := columns.push (column v) |>.push (column (v.map (- ·)))
  columns := columns.push <| column ((rows.map fun (p, _) => coefficient [] p).push 1)
  for j in [:rows.size+1] do
    columns := columns.push ⟨[], [(-1, [j])], 1, .const 1⟩
  let rhs := (rows.mapIdx fun j (_, strict) => ((if strict then 1 else 0 : Int), [j])).toList
  let solution ← coneCoefficients ((1, [rows.size]) :: rhs.filter (·.1 != 0)) columns
  let t := solution[2*n]!
  guard (t ≥ 1)
  return (Array.range n).map fun i => (solution[2*i]! - solution[2*i+1]!) / t

private def ledgerFixCoordinate (p : Bag) (i : Nat) (v : Int) : Bag :=
  p.foldl (fun acc (k, m) => bagAdd acc [(k * v ^ m.count i, m.filter (· != i))]) []

/-- A decidable inequality alone does not check a bundled bound: reconstruct
its nonzero and coverage fields at the concrete input as well. -/
private partial def ledgerModelProof (p : Expr) : MetaM Expr := do
  let p := p.consumeMData
  if p.isAppOf `Kernel.Ledger.LedgerBound then
    let qty := p.getArg! (p.getAppNumArgs - 2)
    let ne ← mkAppM ``Ne #[qty, ← mkNumeral (← inferType qty) 0]
    let post ← mkAppM `Kernel.Ledger.Account.post #[p.getArg! (p.getAppNumArgs-3), qty]
    let covers ← mkAppM ``LE.le #[post, p.appArg!]
    return ← mkAppM `Kernel.Ledger.LedgerBound.mk #[← mkDecideProof ne, ← mkDecideProof covers]
  if p.isAppOfArity ``And 2 then
    return ← mkAppM ``And.intro #[← ledgerModelProof (p.getArg! 0), ← ledgerModelProof (p.getArg! 1)]
  if p.isForall then
    let memberProof? ← withLocalDeclD `x p.bindingDomain! fun x => do
      let rest := p.bindingBody!.instantiate1 x
      unless rest.isForall do return none
      let mem := rest.bindingDomain!
      unless mem.isAppOf ``Membership.mem || mem.isAppOf ``List.Mem do return none
      let some xs ← mem.getAppArgs.findM? (fun a => do return (← inferType a).isAppOf ``List)
        | return none
      let pred ← withLocalDeclD `member mem fun member => do
        let prop := rest.bindingBody!.instantiate1 member
        if prop.containsFVar member.fvarId! then throwError "dependent membership hypothesis"
        mkLambdaFVars #[x] prop
      let xs ← whnf xs
      if xs.isAppOf ``List.nil then return some (← mkAppM ``List.forall_mem_nil #[pred])
      if xs.isAppOfArity ``List.cons 3 then
        let e ← mkAppOptM ``List.forall_mem_cons #[p.bindingDomain!, pred, xs.getArg! 1, xs.getArg! 2]
        let headAndTail := (← inferType e).appArg!
        return some (← mkAppM ``Iff.mpr #[e, ← ledgerModelProof headAndTail])
      return none
    if let some h := memberProof? then return h
  mkDecideProof p

private def ledgerRealize (rel : OrderRelation) (atoms units accounts : Array Expr)
    (point : Array Rat) (gap : Rat) : MetaM (Option MessageData) := do
  -- Distinct accounts use distinct primes. A product of prime powers realizes
  -- every column of the rational posting matrix at the same field element.
  let count := max 1 accounts.size
  let primes := (Array.range (2*count*count + 3)).filter fun p =>
    p ≥ 2 && (Array.range (p-2)).all (fun i => p % (i+2) != 0)
  if primes.size < count then return none
  let mut quantities := Array.replicate units.size (1 : Rat)
  let mut models := #[]
  let mut scales := #[]
  for j in [:count] do
    let p := primes[j]!
    let start := atoms.size + j*units.size
    let posts := point.extract start (start+units.size)
    let den := posts.foldl (fun n q => Nat.lcm n q.den) 1
    let numerators := posts.map fun q => (q * (den : Rat)).num
    let divisor := max 1 (numerators.foldl (fun n z => Nat.gcd n z.natAbs) 0)
    let scale := (divisor : Rat) / den
    for (z, i) in numerators.zipIdx do
      let exp := z / (divisor : Int)
      -- Limit the size of the numerals certified by kernel reduction.
      if exp.natAbs > 256 then return none
      quantities := quantities.modify i (· * (p : Rat) ^ exp)
    let make ← mkAppM `Kernel.Ledger.valuationWitnessAccount #[mkNatLit p, toExpr scale]
    let premise := (← whnf (← inferType make)).bindingDomain!
    models := models.push (mkApp make (← mkDecideProof premise))
    scales := scales.push scale
  let mut vars := #[]
  let mut vals := #[]
  let mut labels := #[]
  -- Ground scalar and index binders first. An indexed quantity can precede
  -- the index it is applied to in the binder list.
  for d in ← getLCtx do
    if d.isImplementationDetail || (← isProp d.type) then continue
    let v := d.toExpr
    let type := d.type.replaceFVars vars vals
    let value? ← if let some val := d.value? then pure (some (val.replaceFVars vars vals)) else do
      if type.isConstOf ``Rat then
        let q := (units.idxOf? v).bind (quantities[·]?) |>.getD
          ((atoms.idxOf? v).bind (point[·]?) |>.getD 0)
        labels := labels.push m!"{d.userName.eraseMacroScopes} = {q}"
        pure (some (toExpr q))
      else if type.isConstOf ``Nat || type.isConstOf ``Int then
        let idx := atoms.findIdx? fun a =>
          (a.isAppOfArity ``Nat.cast 3 || a.isAppOfArity ``Int.cast 3) && a.getArg! 2 == v
        let q := idx.bind (point[·]?) |>.getD 0
        if q.den != 1 || (type.isConstOf ``Nat && q < 0) then return none
        labels := labels.push m!"{d.userName.eraseMacroScopes} = {q}"
        pure (some (if type.isConstOf ``Nat then mkNatLit q.num.toNat else toExpr q.num))
      else if type.isAppOfArity ``List 1 then
        labels := labels.push m!"{d.userName.eraseMacroScopes} = []"
        pure (some (← mkListLit type.appArg! []))
      else if type.isSort && type.sortLevel! == .succ .zero then
        labels := labels.push m!"{d.userName.eraseMacroScopes} = Rat"
        pure (some (mkConst ``Rat))
      else if d.binderInfo.isInstImplicit then synthInstance? type
      else if ← isDefEq type (← inferType models[0]!) then
        let i := (← accounts.findIdxM? fun a => isDefEq a v).getD 0
        labels := labels.push m!"{d.userName.eraseMacroScopes}.post = {scales[i]!} · v_{primes[i]!}"
        pure (some models[i]!)
      else if type.isForall && !type.bindingBody!.hasLooseBVars &&
          (← isDefEq type.bindingBody! (← inferType models[0]!)) then
        let i := (accounts.findIdx? fun a =>
          a.isAppOf `Kernel.Ledger.Account.overPlaces && a.appArg! == v).getD 0
        let family ← withLocalDeclD `place type.bindingDomain! fun place =>
          mkLambdaFVars #[place] models[i]!
        labels := labels.push m!"{d.userName.eraseMacroScopes} = fun _ ↦ account with posting {scales[i]!} · v_{primes[i]!}"
        pure (some family)
      else pure none
    if let some value := value? then
      vars := vars.push v
      vals := vals.push value
  -- Realize indexed quantities and budgets with a genuine finite function table.
  for d in ← getLCtx do
    let v := d.toExpr
    if vars.contains v || d.isImplementationDetail then continue
    let ty := d.type.replaceFVars vars vals
    unless ty.isForall && ty.bindingBody!.isConstOf ``Rat do continue
    let mut table : Array (Expr × Rat) := #[]
    let inputs := units.zip quantities ++ atoms.zip point
    for (u, q) in inputs do
      unless u.isApp && u.appFn! == v do continue
      let k := u.appArg!.replaceFVars vars vals
      if k.hasFVar then return none
      if let some (_, prior) ← table.findM? (fun (key, _) => isDefEq key k) then
        if prior != q then return none
      else table := table.push (k, q)
    let defaultVal : Rat := if units.any (fun u => u.getAppFn == v) then 1 else 0
    let f ← withLocalDeclD `i ty.bindingDomain! fun i => do
      let mut body := toExpr defaultVal
      for (k, q) in table do
        body ← mkAppM ``ite #[← mkEq i k, toExpr q, body]
      mkLambdaFVars #[i] body
    vars := vars.push v
    vals := vals.push f
    let entries := table.toList.map fun (k, q) => m!"{k} ↦ {q}"
    let value := if entries.isEmpty then m!"fun _ ↦ {defaultVal}"
      else m!"[{MessageData.joinSep entries m!", "}; otherwise {defaultVal}]"
    labels := labels.push m!"{d.userName.eraseMacroScopes} = {value}"
  let lower := rel.lower.replaceFVars vars vals
  let upper := rel.upper.replaceFVars vars vals
  let mut claims := #[← mkAppM (if rel.strict then ``LE.le else ``LT.lt) #[upper, lower],
    ← mkEq (← mkAppM ``HSub.hSub #[upper, lower]) (toExpr gap)]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      claims := claims.push (d.type.replaceFVars vars vals)
  for p in claims do
    if p.hasFVar then return none
    try
      let proof ← instantiateMVars (← ledgerModelProof p)
      unless (← isDefEq (← inferType proof) p) &&
          (Lean.Kernel.check (← getEnv) {} proof).isOk do return none
    catch _ => return none
  return some m!"verified counterexample: {MessageData.joinSep labels.toList m!", "}; upper − lower = {gap}"

/-- Search at concrete rational ledger models. For nonlinear budgets, fix
one input of each remaining nonlinear term, then solve the resulting affine
system jointly for the budget variables and all unit postings. The kernel
checks the original inputs, bounds, auxiliary hypotheses and gap. -/
private def ledgerWitness? (g : MVarId) (rel : OrderRelation) (bounds : Array Expr) :
    TacticM (Option MessageData) := g.withContext do
  unless (← getEnv).contains `Kernel.Ledger.valuationWitnessAccount do return none
  let source ← mkAppM ``HSub.hSub #[rel.upper, rel.lower]
  let ((target, d), st) ← (reifyScalar source).run { carrier := ← inferType source, collectOrders := true }
  let mut st := st
  let mut units : LedgerAtoms := {}
  let mut entries := #[]
  let mut accounts := #[]
  for bound in bounds do
    let ty ← inferType bound
    let qty := ty.getArg! (ty.getAppNumArgs - 2)
    let (entry, next) ← (ledgerQuantity qty (← mkProjection bound `nonzero)).run units
    units := next
    let ((budget, den), next) ← (reifyScalar ty.appArg!).run st
    st := next
    let account := ty.getArg! (ty.getAppNumArgs - 3)
    let j := (← accounts.findIdxM? (isDefEq · account)).getD accounts.size
    if j == accounts.size then accounts := accounts.push account
    entries := entries.push (qty, entry, compileS budget, den, j)
  let (eqs, finalState) ← (collectAllConstraints none).run st
  st := finalState
  let mut rows := #[(bagNeg (compileS target), !rel.strict)]
  for e in eqs do rows := rows.push (e.gBag, false) |>.push (bagNeg e.gBag, false)
  for h in st.orderHyps do rows := rows.push (compileS h.gap, h.rel.strict)
  -- On a literal route the sum is determined by the same budget table used
  -- for each posting, including repeated indices.
  for (a, i) in st.atoms.zipIdx do
    unless a.isAppOfArity `Kernel.Operators.listSum 5 do continue
    let some xs ← getListLit? a.appArg! | continue
    let mut sum ← mkNumeral st.carrier 0
    for x in xs do sum ← mkAppM ``HAdd.hAdd #[sum, (mkApp (a.getArg! 3) x).headBeta]
    let ((value, den), next) ← (reifyScalar sum).run st
    st := next
    let identity := bagAdd (compileS value) [(-(den : Int), [i])]
    rows := rows.push (identity, false) |>.push (bagNeg identity, false)
  for (_, entry, budget, den, j) in entries do
    let mut p := budget
    for i in [:units.values.size] do
      let coeff := -(den : Int) * entry.exponent i
      if coeff != 0 then p := bagAdd p [(coeff, [st.atoms.size+j*units.values.size+i])]
    rows := rows.push (p, false)
  -- Realize a variable place list by []; its sum then vanishes. A posting
  -- at the unit vanishes for every account.
  for i in [:st.atoms.size] do
    let a := st.atoms[i]!
    let sumAtNil := a.isAppOf `Kernel.Operators.listSum && a.appArg!.isFVar
    let atOne ← if a.isAppOf `Kernel.Ledger.Account.post then
      isDefEq a.appArg! (← mkNumeral (← inferType a.appArg!) 1) else pure false
    if sumAtNil || atOne then
      rows := rows.push ([(1, [i])], false) |>.push ([(-1, [i])], false)
    if a.isAppOf `Kernel.Ledger.Account.post && !atOne then
      let account := a.getArg! (a.getAppNumArgs - 2)
      let qty := a.appArg!
      for (q, entry, _, _, j) in entries do
        if (← isDefEq accounts[j]! account) && (← isDefEq q qty) then
          let mut p : Bag := [(1, [i])]
          for k in [:units.values.size] do
            let c := -entry.exponent k
            if c != 0 then p := bagAdd p [(c, [st.atoms.size+j*units.values.size+k])]
          rows := rows.push (p, false) |>.push (bagNeg p, false)
          break
  -- A supplied product balance makes the sum of the actual postings zero
  -- at every prime used by the model.
  for d in ← getLCtx do
    let some (K, lhs, rhs) := d.type.eq? | continue
    let (prod, one) := if lhs.isAppOf ``List.prod then (lhs, rhs) else (rhs, lhs)
    unless prod.isAppOf ``List.prod && prod.appArg!.isAppOfArity ``List.map 4 do continue
    unless ← isDefEq one (← mkNumeral K 1) do continue
    let mapped := prod.appArg!
    let some xs ← getListLit? mapped.appArg! | continue
    let mut legs := #[]
    for x in xs do
      let q := (mkApp (mapped.getArg! 2) x).headBeta
      if let some (_, leg, _, _, _) ← entries.findM? (fun (e, _, _, _, _) => isDefEq e q) then
        legs := legs.push leg
    unless legs.size == xs.size do continue
    for j in [:accounts.size] do
      let mut p : Bag := []
      for k in [:units.values.size] do
        let c := legs.foldl (fun acc leg => acc + leg.exponent k) 0
        if c != 0 then p := bagAdd p [(c, [st.atoms.size+j*units.values.size+k])]
      rows := rows.push (p, false) |>.push (bagNeg p, false)
  let n := st.atoms.size + accounts.size*units.values.size
  let rec search (fuel : Nat) (rows : Array (Bag × Bool)) (fixed : List (Nat × Int)) :
      TacticM (Option MessageData) := do
    if let some i := rows.findSome? fun (p, _) => p.findSome? fun (_, m) =>
        if m.length > 1 then m.head? else none then
      match fuel with
      | 0 => return none
      | fuel+1 =>
        for v in ([1, -1, 0, 2, -2] : List Int) do
          let next := rows.map fun (p, strict) => (ledgerFixCoordinate p i v, strict)
          if let some msg ← search fuel next ((i, v) :: fixed) then return some msg
        return none
    let some point := ledgerAffinePoint rows n | return none
    let point := fixed.foldl (fun p (i, v) => p.set! i (v : Rat)) point
    let value : Rat := evalBag (fun i => point[i]!) (compileS target) / d
    ledgerRealize rel st.atoms units.values accounts point value
  try
    search 3 rows []
  catch ex =>
    if ex.isInterrupt then throw ex
    return none

/-- One primitive ray gives one certified zero-sum cycle and its exact budget.
The prover and the diagnostic command use the same rays and kernel proofs. -/
private def accountCertificates (postings : Array LedgerPosting) : TacticM (Array LedgerCycle) := do
  let mut atoms : LedgerAtoms := {}
  let mut entries := #[]
  for posting in postings do
    let h := posting.bound
    let args := (← inferType h).getAppArgs
    let q := args[args.size - 2]!
    let (entry, st) ← (ledgerQuantity q (← mkProjection h `nonzero)).run atoms
    atoms := st
    entries := entries.push entry
  let matrix := entries.map fun e => (Array.range atoms.values.size).map e.exponent
  let weights := ledgerCycles matrix
  if weights.isEmpty then return #[]
  let env ← ledgerUnits ((← inferType postings[0]!.bound).getArg! 0) atoms
  let mut cycles := #[]
  for ws in weights do
    let mut product? : Option (Expr × Laurent) := none
    let mut legs := #[]
    for ((posting, entry), w) in (postings.zip entries).zip ws do
      if w == 0 then continue
      legs := legs.push (posting, w)
      let bound := posting.bound
      let (b, e) ← if w == 1 then pure (bound, entry) else do
        pure (← mkAppM `Kernel.Ledger.LedgerBound.pow #[bound, mkNatLit w], Laurent.pow entry w)
      product? ← match product? with
        | none => pure (some (b,e))
        | some (p,s) => do
          pure (some (← mkAppM `Kernel.Ledger.LedgerBound.mul #[p,b], Laurent.mul s e))
    if let some (bound, e) := product? then
      let balance ← mkAppM ``laurentBalance #[env, quoteLaurent e, ← mkEqRefl (toExpr true)]
      let paid ← mkAppM `Kernel.Ledger.LedgerBound.closed #[bound, balance]
      cycles := cycles.push ⟨paid, legs⟩
  return cycles

/-- Enumerate a concrete list with structural membership proofs. A symbolic
tail stays opaque; no decidable equality on the index type is required. -/
private partial def ledgerListMembers (xs : Expr) : MetaM (Array (Expr × Expr)) := do
  let xs := xs.consumeMData.headBeta
  unless xs.isAppOfArity ``List.cons 3 do return #[]
  let x := xs.getArg! 1
  let tail := xs.getArg! 2
  let first ← mkAppOptM ``List.mem_cons_self #[none, x, tail]
  let mut members := #[(x, first)]
  for (a, mem) in ← ledgerListMembers tail do
    members := members.push (a, ← mkAppM ``List.mem_cons_of_mem #[x, mem])
  return members

private def ledgerPostings (d : LocalDecl) : TacticM (Array LedgerPosting) := do
  let label := d.userName.eraseMacroScopes
  if let some h ← asLedgerBound? d.toExpr d.type then return #[⟨label, h⟩]
  unless d.type.isForall && d.type.getForallBody.isAppOf `Kernel.Ledger.LedgerBound do return #[]
  forallTelescope d.type fun xs _ => do
    let #[i, mem] := xs | return #[]
    let m ← inferType mem
    unless m.isAppOfArity ``Membership.mem 5 && m.getArg! 4 == i do return #[]
    let mut entries := #[]
    for (x, proof) in ← ledgerListMembers (m.getArg! 3) do
      let h := mkApp2 d.toExpr x proof
      if let some bound ← asLedgerBound? h (← inferType h) then
        entries := entries.push ⟨label.appendIndexAfter (entries.size + 1), bound⟩
    return entries

private def ledgerGroups (pooled : Array LedgerPosting := #[]) : TacticM (Array (Expr × Array LedgerPosting)) := do
  let mut all := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do all := all ++ (← ledgerPostings d)
  all := all ++ pooled
  let mut groups : Array (Expr × Array LedgerPosting) := #[]
  let counts := all.foldl (init := ({} : Std.HashMap Name Nat)) fun counts p =>
    counts.insert p.label (counts.getD p.label 0 + 1)
  for (posting, index) in all.zipIdx do
    let args := (← inferType posting.bound).getAppArgs
    let account := args[args.size - 3]!
    let ambiguous := counts.getD posting.label 0 > 1
    let posting := if ambiguous then { posting with label := Name.mkSimple s!"posting #{index+1}" } else posting
    let mut group := groups.size
    for i in [:groups.size] do
      if ← withReducible (isDefEq groups[i]!.1 account) then
        group := i
        break
    if group == groups.size then groups := groups.push (account, #[posting])
    else groups := groups.modify group fun (a, bs) => (a, bs.push posting)
  return groups

/-- When a list is abstract, its supplied product equation certifies one traversal
of each occurrence. No numerical minimality claim can be made for an unknown list. -/
private def ledgerBatch? (d : LocalDecl) : TacticM (Option (Name × Expr × Expr)) := do
  unless d.type.isForall && d.type.getForallBody.isAppOf `Kernel.Ledger.LedgerBound do return none
  forallTelescope d.type fun xs body => do
    let #[i, mem] := xs | return none
    let m ← inferType mem
    unless m.isAppOfArity ``Membership.mem 5 do return none
    let places := m.getArg! 3
    unless ← isDefEq (m.getArg! 4) i do return none
    let args := body.getAppArgs
    let a := args[args.size - 3]!
    if a.containsFVar i.fvarId! || a.containsFVar mem.fvarId! then return none
    let y ← mkLambdaFVars #[i] args[args.size - 2]!
    let c ← mkLambdaFVars #[i] args.back!
    try
      let nfl ← mkAppM `Kernel.Ledger.NoFreeLunch #[places, y, c, d.toExpr]
      let (guards, _, _) ← forallMetaTelescope (← inferType nfl)
      let #[balance] := guards | return none
      let ty ← inferType balance
      for fact in ← getLocalHyps do
        let mut eq := fact
        unless ← withReducible (isDefEq (← inferType eq) ty) do
          unless (← inferType eq).isAppOf ``Eq do continue
          eq ← mkAppM ``Eq.symm #[fact]
          unless ← withReducible (isDefEq (← inferType eq) ty) do continue
        return some (d.userName.eraseMacroScopes, places, mkApp nfl eq)
    catch _ => pure ()
    return none

private def settleLedgerCycles : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  for (_, postings) in ← ledgerGroups do
    for cycle in ← accountCertificates postings do
      let (_, next) ← g.note `_ton_ledger cycle.paid
      g := next
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if let some (_, _, paid) ← ledgerBatch? d then
        let (_, next) ← g.note `_ton_batch paid
        g := next
  setGoals [g]

/-- Apply separately registered pair-settlement laws, including rules for external records. -/
private def settleLedgerPairs : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  let facts := (← getLCtx).getFVarIds
  for name in ← labelled `ton_settle do
    let (_, _, rule) ← forallMetaTelescope (← getConstInfo name).type
    unless rule.isAppOfArity ``LE.le 4 do continue
    let ruleType := (← getConstInfo name).type
    let heads ← forallTelescope ruleType fun args _ => do
      let mut result := #[]
      for a in args do
        if (← isProp (← inferType a)) then
          result := result.push (← inferType a).getAppFn.constName?
      return result
    unless heads.size == 3 && heads[2]! == some ``Eq do continue
    for i in [:facts.size] do
      let a := mkFVar facts[i]!
      unless (← inferType a).getAppFn.constName? == heads[0]! do continue
      for j in [i:facts.size] do
        let b := mkFVar facts[j]!
        unless (← inferType b).getAppFn.constName? == heads[1]! do continue
        let saved ← saveState
        try
          let pair ← mkAppM name #[a,b]
          let (guards, _, _) ← forallMetaTelescope (← inferType pair)
          let #[guard] := guards | throwError "expected one balance equation"
          setGoals [guard.mvarId!]
          evalTactic (← `(tactic| first | assumption | rfl | skip))
          unless (← getUnsolvedGoals).isEmpty do
            foldTerms
            unless (← getUnsolvedGoals).isEmpty do solveGoalRec none
          let proof ← instantiateMVars (mkApp pair guard)
          if proof.hasExprMVar then throwError "unproved balance"
          let (_, next) ← g.note `_ton_settled proof
          g := next
          setGoals [g]
        catch _ => restoreState saved
  setGoals [g]

/-- Extract the lists actually billed by the target. An unrestricted family
of local bounds can be pooled at each of these lists. -/
private def billedPlaces (target : Expr) : MetaM (Array Expr) := do
  let lists ← IO.mkRef #[]
  target.forEach fun e => do
    let places? := if e.isAppOfArity `Kernel.Operators.listSum 5 then some e.appArg!
      else if e.isAppOfArity `Kernel.Ledger.Account.overPlaces 7 then some (e.getArg! 5)
      else none
    if let some places := places? then
      unless places.hasLooseBVars || (← lists.get).contains places do lists.modify (·.push places)
  return ← lists.get

/-- Turn a place-indexed certificate into an ordinary bound on the pooled
account, retaining the same multiplicative quantity for cycle settlement. -/
private def poolFamily (fact : Expr) (places : Expr) : TacticM Expr := do
  forallTelescope (← inferType fact) fun args result => do
    unless args.size == 1 || args.size == 2 do throwError "expected local bounds indexed by place"
    let i := args[0]!
    let mem ← mkAppM ``Membership.mem #[places, i]
    if args.size == 2 then
      unless ← withReducible (isDefEq mem (← inferType args[1]!)) do throwError "different place list"
    let mut bound := mkAppN fact args
    if result.isAppOfArity ``LE.le 4 && (result.getArg! 2).isAppOf `Kernel.Ledger.UltrametricNorm.norm then
      let norm := result.getArg! 2
      bound ← mkAppM `Kernel.Ledger.UltrametricNorm.ledgerBound_of_norm_le
        #[norm.appFn!.appArg!, ← fieldUnit norm.appArg!, bound]
    else if !result.isAppOf `Kernel.Ledger.LedgerBound then
      let some b ← asLedgerBound? bound result | throwError "expected a posting or a local bound"
      bound := b
    let bs := (← inferType bound).getAppArgsN 3
    let q := bs[1]!
    if i.occurs q then throwError "the pooled quantity must be independent of the place"
    let v ← mkLambdaFVars #[i] bs[0]!
    let c ← mkLambdaFVars #[i] bs[2]!
    let localBounds ← if args.size == 2 then mkLambdaFVars args bound else
      withLocalDeclD `hi mem fun hi => mkLambdaFVars #[i, hi] bound
    try
      return ← mkAppM `Kernel.Ledger.LedgerBound.overPlaces #[places, v, c, ← fieldUnit q, localBounds]
    catch _ =>
      if args.size == 1 then
        try return ← mkAppM `Kernel.Ledger.LedgerBound.overPlaces_all #[places, v, c, ← mkLambdaFVars #[i] bound]
        catch _ => pure ()
      let nonempty ← mkAppM ``Ne #[places, ← mkListLit (← inferType i) []]
      return ← withLocalDeclD `hne nonempty fun hne => do
        mkLambdaFVars #[hne] (← mkAppM `Kernel.Ledger.LedgerBound.overPlaces_nonempty
          #[places, v, c, hne, localBounds])

/-- A cycle can close even if the selected list is empty. Use its zero
budgets in that branch before taking a unit witness from a nonempty pool. -/
private def dischargePoolNonempty (g : MVarId) (places proof : Expr) : TacticM (MVarId × Expr) := g.withContext do
  let type ← inferType proof
  let .forallE _ premise _ _ := type | return (g, proof)
  let hne ← mkFreshExprSyntheticOpaqueMVar premise
  try
    hne.mvarId!.assumption
    return (g, mkApp proof (← instantiateMVars hne))
  catch _ => pure ()
  if places.isAppOfArity ``List.cons 3 then
    return (g, mkApp proof (← mkAppM ``List.cons_ne_nil #[places.getArg! 1, places.getArg! 2]))
  unless (← orderRelation? (← g.getType)).isSome do throwError "empty pool requires a separate unit witness"
  let some (_, list, nil) ← matchNe? premise | throwError "expected a nonempty list premise"
  let (empty, nonempty) ← g.byCases (← mkEq list nil) `_ton_places_empty
  let originalGoals ← getGoals
  setGoals [empty.mvarId]
  let sum := mkIdent `Kernel.Operators.listSum
  let h := mkIdent `_ton_places_empty
  evalTactic (← `(tactic| simp only [$h:ident, $sum:ident] <;> grind only))
  unless (← getUnsolvedGoals).isEmpty do throwError "empty pool leaves an open budget"
  setGoals originalGoals
  return (nonempty.mvarId, mkApp proof (mkFVar nonempty.fvarId))

/-- Assemble a concrete list directly from its entries, including repeated
places. The first covered entry supplies the unit witness for the empty tail. -/
private partial def poolListedPlaces (v q budgets places : Expr) (nz? : Option Expr) : TacticM Expr := do
  let places ← whnf places
  if places.isAppOf ``List.nil then
    let nz ← match nz? with | some h => pure h | none => fieldUnit q
    return ← mkAppM `Kernel.Ledger.LedgerBound.overPlaces_nil #[v, nz]
  unless places.isAppOfArity ``List.cons 3 do throwError "not a concrete place list"
  let i := places.getArg! 1
  let bound ← mkAppM `Kernel.Ledger.LedgerBound #[mkApp v i, q, mkApp budgets i]
  let head ← mkFreshExprSyntheticOpaqueMVar bound
  matchOriginalLaw head.mvarId!
  let proof ← instantiateMVars head
  let tail ← poolListedPlaces v q budgets places.appArg! (some (← mkProjection proof `nonzero))
  return ← mkAppM `Kernel.Ledger.LedgerBound.overPlaces_cons #[proof, tail]

private def poolLocalLedgerBounds : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  let target ← g.getType
  unless (target.find? fun e => e.isConstOf `Kernel.Operators.listSum ||
    e.isConstOf `Kernel.Ledger.Account.overPlaces).isSome do return
  let lists ← billedPlaces target
  for h in ← getLocalHyps do
    let ty ← inferType h
    unless ty.isForall && ((ty.getForallBody.isAppOf `Kernel.Ledger.LedgerBound) ||
      (ty.getForallBody.find? fun e => e.isConstOf `Kernel.Ledger.UltrametricNorm.norm ||
        e.isConstOf `Kernel.Ledger.Account.post).isSome) do continue
    for places in lists do
      let saved ← saveState
      try
        let conditional ← poolFamily h places
        let (next, h') ← dischargePoolNonempty g places conditional
        if ← next.withContext (do isDefEq target (← inferType h')) then
          next.assign h'
          replaceMainGoal []
          return
        let (_, pooled) ← next.withContext <| next.note `_ton_pooled h'
        g := pooled
      catch _ => restoreState saved
  if target.isAppOf `Kernel.Ledger.LedgerBound then
    let bs := target.getAppArgsN 3
    let A := bs[0]!
    let c := bs[2]!
    if A.isAppOf `Kernel.Ledger.Account.overPlaces && c.isAppOf `Kernel.Operators.listSum then
      try
        let proof ← poolListedPlaces A.appArg! bs[1]! c.appFn!.appArg! A.appFn!.appArg! none
        if ← isDefEq target (← inferType proof) then
          g.assign proof
          replaceMainGoal []
          return
      catch _ => pure ()
  replaceMainGoal [g]

private def finishWithLaws : TacticM Unit := do
  try closeLaurentEquality; return catch _ => pure ()
  settleLedgerCycles
  settleLedgerPairs
  augmentByLaws
  foldTerms
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic| first | assumption | (solve | grind only) | skip))
  if (← getGoals).isEmpty then return
  let save ← saveState
  try
    solveGoalRec none
  catch _ =>
    restoreState save
  if (← getUnsolvedGoals).isEmpty then return
  try
    proveCoordinateTriangle
    return
  catch _ => restoreState save
  try
    refuteReverseOrder
    return
  catch _ => restoreState save
  try
    saturateFolds
    return
  catch _ => restoreState save
  backwardSnap 2 #[]

syntax (name := tonProveTac) "ton_prove" (" using " "[" term,* "]")? : tactic

/-- Transport a positive monomial comparison to its additive logarithmic scale
    and certify the resulting combination of the available scalar constraints. -/
elab "ton_scale" : tactic => do
  -- The base disappears at exponent zero, so its sign is irrelevant.
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [Lean.Grind.Semiring.pow_zero, Lean.Grind.Field.zpow_zero] at *))
  if (← getGoals).isEmpty then return
  tryOrderTransport (do
    evalTactic (← `(tactic| try assumption))
    unless (← getUnsolvedGoals).isEmpty do solveGoalRec none
    setGoals []) (logScale := true)

@[tactic tonProveTac]
def evalTonProve : Tactic := fun stx => do
  if ← closeReflexive? then return
  if stx[1].isNone && (← withMainContext do
      return (← getLCtx).any (fun d => !d.isImplementationDetail && mentionsConst d.type `Kernel.Ledger.LogScale.log)) then
    let original ← saveState
    try evalTactic (← `(tactic| ton_scale)); return catch _ => restoreState original
  if stx[1].isNone then
    if ← closeClosedDecidable? then return
  if stx[1].isNone then
    poolLocalLedgerBounds
    if (← getGoals).isEmpty then return
    try settleLedgerCycles catch _ => pure ()
    exposeRecordPremises
  let unfolded ← saveState
  normalizeQuatAndUnfold
  if (← getGoals).isEmpty then return
  let explicitHyps? : Option (Array Expr) ← withMainContext do
    if stx[1].isNone then
      pure none
    else
      let terms := stx[1][2].getSepArgs
      let mut arr : Array Expr := #[]
      for t in terms do
        let e ← elabTerm t none
        arr := arr.push e
      pure (some arr)
  if explicitHyps?.isSome then solveGoalRec explicitHyps?; return
  let saved ← saveState
  try
    solveGoalRec none
  catch original =>
    restoreState saved
    try
      try
        tryOrderTransport (do
          evalTactic (← `(tactic| try assumption))
          unless (← getGoals).isEmpty do solveGoalRec none
          setGoals [])
        return
      catch _ => restoreState saved
      finishWithLaws
    catch _ =>
      restoreState unfolded
      try
        matchOriginalLaw (← getMainGoal)
        setGoals []
      catch _ => throw original

macro "ton_nonneg" : tactic => `(tactic| ton_prove)
/-- Close an accounting goal using recorded bounds, cancellation and scalar reflection. -/
macro "ton_ledger" : tactic => `(tactic| ton_prove)
macro "ton_nonneg" " using " "[" hs:term,* "]" : tactic => `(tactic| ton_prove using [$hs,*])

/-! ## 6. Paper-Style `law` / `claim` Macros & `#ton_residue` Discovery Command -/

/-- Apply the same definitional-equality inference that Lean uses for a declaration
    written with `:= rfl`. In particular, `@[simp] law` on a structure projection
    remains usable by `dsimp` at the original transparency level. -/
initialize registerBuiltinAttribute {
  name := `ton_infer_defeq
  descr := "infer definitional equality for a law proved by reflexivity"
  add := fun declName _ _ => do
    MetaM.run' (inferDefEqAttr declName)
    let env ← getEnv
    if backwardDefeqAttr.hasTag env declName && !defeqAttr.hasTag env declName then
      let rec bareRefl (proof : Expr) : Bool :=
        match proof with
        | .lam _ _ body _ | .mdata _ body => bareRefl body
        | e => e.isAppOfArity ``Eq.refl 2 || e.isAppOfArity ``rfl 2
      if let some value := (← getConstInfo declName).value? (allowOpaque := true) then
        if bareRefl value then Attribute.add declName `defeq Syntax.missing .global
}

declare_syntax_cat tonGiven
syntax (name := tonNamedGiven) "(" ident " : " term ")" : tonGiven
syntax "(" term ")" : tonGiven

private def tonGivenToBinder : TSyntax `tonGiven → MacroM (TSyntax `Lean.Parser.Term.bracketedBinder)
  | `(tonGiven| ($h:ident : $t:term)) => `(bracketedBinder| ($h : $t))
  | `(tonGiven| ($t:term))            => `(bracketedBinder| (_ : $t))
  | _                                 => Macro.throwUnsupported

/-- **`law`** — Executable math-paper theorem macro!
    Write clean math with optional `given (...)` assumptions; compiles automatically via `ton_prove`
    and prints the exact surviving physical remainder if false! -/
syntax (name := tonLawCmd0)
  declModifiers "law " ident (ppSpace bracketedBinder)* " : " term : command
syntax (name := tonLawCmd1)
  declModifiers "law " ident (ppSpace bracketedBinder)* " given" (ppSpace tonGiven)+ " : " term : command

/-- **`claim`** — Exact math-paper alias for `law`. -/
syntax (name := tonClaimCmd0)
  declModifiers "claim " ident (ppSpace bracketedBinder)* " : " term : command
syntax (name := tonClaimCmd1)
  declModifiers "claim " ident (ppSpace bracketedBinder)* " given" (ppSpace tonGiven)+ " : " term : command

macro_rules
  | `($mods:declModifiers law $name:ident $binders:bracketedBinder* : $ty:term) => do
    let previous : TSyntaxArray ``Parser.Term.attrInstance ←
      if mods.raw[1].isNone then pure #[]
      else match (⟨mods.raw[1][0]⟩ : TSyntax ``Parser.Term.attributes) with
        | `(Parser.Term.attributes| @[$attrs:attrInstance,*]) => pure attrs.getElems
        | _ => Macro.throwUnsupported
    let inferTag ← `(Parser.Term.attrInstance| ton_infer_defeq)
    let lawTag ← `(Parser.Term.attrInstance| ton_law)
    let tags := (#[inferTag] ++ previous).push lawTag
    let attributes ← `(Parser.Term.attributes| @[$tags,*])
    let tagged := (⟨mods.raw.setArg 1 (mkNullNode #[attributes.raw])⟩ : TSyntax ``Parser.Command.declModifiers)
    `($tagged:declModifiers theorem $name $binders* : $ty := by ton_prove)
  | `($mods:declModifiers law $name:ident $binders:bracketedBinder* given $gs:tonGiven* : $ty:term) => do
    let gBinders ← gs.mapM tonGivenToBinder
    `($mods:declModifiers law $name $binders* $gBinders* : $ty)
  | `($mods:declModifiers claim $name:ident $binders:bracketedBinder* : $ty:term) =>
    `($mods:declModifiers law $name $binders* : $ty)
  | `($mods:declModifiers claim $name:ident $binders:bracketedBinder* given $gs:tonGiven* : $ty:term) =>
    `($mods:declModifiers law $name $binders* given $gs* : $ty)

private structure LedgerComparison where
  scale : Rat
  residue : ToNProver.Bag
  denom : Nat

/-- Positive rescaling is allowed for a weak order. Choose the scale canceling
the most terms. Every improvement on the initial scale must cancel a monomial,
so its scale must be the ratio of two coefficients in the common support. -/
private def compareLedgerBudgets (goal net : ToNProver.Bag) (dg dn : Nat) : LedgerComparison := Id.run do
  let mut ratios : List Rat := [1]
  for (cg, m) in goal do
    if let some (cn, _) := net.find? (fun t => t.2 == m) then
      let r := (cg * dn : Rat) / (cn * dg : Rat)
      if r > 0 && !ratios.contains r then ratios := ratios ++ [r]
  let difference := fun (r : Rat) =>
    let denom := dg * dn * r.den
    let bag := bagAdd (bagScaleInt (dn * r.den : Nat) goal) (bagScaleInt (-(r.num * dg)) net)
    let gcd := bagGcd denom bag
    LedgerComparison.mk r (bagDivInt gcd bag) (denom / gcd)
  let mut best := difference 1
  for r in ratios do
    let comparison := difference r
    if comparison.residue.length < best.residue.length then best := comparison
  return best

private def ledgerPolynomial (atoms : Array Expr) (bag : ToNProver.Bag) (denom : Nat) :
    MetaM MessageData := do
  if bag.isEmpty then return m!"0"
  let mut terms := #[]
  for (c, monom) in bag do
    let factors := monom.map fun i => m!"{atoms[i]!}"
    let absolute := ((c.natAbs : Rat) / (denom : Rat))
    let coeff := if monom.isEmpty || absolute != 1 then [m!"{absolute}"] else []
    let term := MessageData.joinSep (coeff ++ factors) m!" * "
    terms := terms.push (if terms.isEmpty then (if c < 0 then m!"-{term}" else term)
      else if c < 0 then m!" − {term}" else m!" + {term}")
  return MessageData.joinSep terms.toList m!""

private structure LedgerBudget where
  polynomial : ToNProver.Bag
  denom : Nat
  legs : Nat
  total : Nat
  heading : MessageData
  deriving Inhabited

/-- Subtract independent primitive circuits while each subtraction eliminates
another term in the remaining inequality. The reported scales and signed
polynomial retain an exact identity even when more than one circuit is needed. -/
private def explainLedgerBudgets (goal : ToNProver.Bag) (denom : Nat) (atoms : Array Expr)
    (budgets : Array LedgerBudget) : MetaM MessageData := do
  if budgets.isEmpty then return m!"no zero-sum cycle in the supplied postings"
  let mut bag := goal
  let mut dg := denom
  let mut selected := #[]
  let mut used := #[]
  let mut scales := #[]
  for _ in [:budgets.size] do
    let mut best : Option (List Nat × Nat × LedgerComparison) := none
    for i in [:budgets.size] do
      if used.contains i then continue
      let b := budgets[i]!
      let diff := compareLedgerBudgets bag b.polynomial dg b.denom
      let score := [diff.residue.length, b.legs, b.total]
      if best.all (fun candidate => decide (score < candidate.1)) then best := some (score, i, diff)
    let some (_, i, diff) := best | break
    if !selected.isEmpty && diff.residue.length >= bag.length then break
    let b := budgets[i]!
    used := used.push i
    scales := scales.push diff.scale
    selected := selected.push m!"{b.heading}\n  net cycle budget ≥ 0: {← ledgerPolynomial atoms b.polynomial b.denom}"
    bag := diff.residue
    dg := diff.denom
  let polynomial ← ledgerPolynomial atoms bag dg
  let residual := if selected.size == 1 then
      m!"target gap − {scales[0]!} × net cycle budget: {polynomial}"
    else
      m!"target gap − weighted cycle budgets (scales {scales.toList}): {polynomial}"
  return m!"{MessageData.joinSep selected.toList m!"\n  "}\n  {residual}"

private def ledgerOrder? (ty : Expr) : TacticM (Option OrderRelation) := do
  if ty.isAppOf `Kernel.Ledger.LedgerBound then
    let args := ty.getAppArgs
    let a := args[args.size - 3]!
    let q := args[args.size - 2]!
    let post ← mkAppM `Kernel.Ledger.Account.post #[a, q]
    let mut thms : SimpTheorems := {}
    thms ← thms.addConst `Kernel.Ledger.Account.post_one
    let (result, _) ← simp post (← Simp.mkContext (simpTheorems := #[thms]))
    return some { lower := result.expr, upper := args.back!, strict := false }
  orderRelation? ty

/-- Pool without adding assumptions to the diagnostic context. A conditional
bound can be used only with an original nonempty-list certificate. -/
private def diagnosticPools (target : Expr) : TacticM (Array LedgerPosting) := do
  let places ← billedPlaces target
  if places.isEmpty then return #[]
  let mut pooled := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !d.type.isForall then continue
    for xs in places do
      let saved ← saveState
      try
        let mut bound ← poolFamily d.toExpr xs
        if let .forallE _ premise _ _ := ← inferType bound then
          let guard ← mkFreshExprMVar premise
          if xs.isAppOfArity ``List.cons 3 then
            guard.mvarId!.assign (← mkAppM ``List.cons_ne_nil #[xs.getArg! 1, xs.getArg! 2])
          else guard.mvarId!.assumption
          bound := mkApp bound (← instantiateMVars guard)
        let some proved ← asLedgerBound? bound (← inferType bound) | throwError "expected pooled posting"
        pooled := pooled.push ⟨d.userName.eraseMacroScopes, proved⟩
      catch _ => restoreState saved
  return pooled

/-- Diagnose in the original context, before record expansion duplicates the
postings. Try the actual ledger prover first: a tax constrained to zero, for
example, does not give a counterexample to the tax-free inequality. -/
private def inspectLedgerResidue : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let ty := relationHead (← instantiateMVars (← g.getType))
  let groups ← ledgerGroups (← diagnosticPools ty)
  let mut batches := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if let some batch ← ledgerBatch? d then batches := batches.push batch
  if groups.isEmpty && batches.isEmpty && !ty.isAppOf `Kernel.Ledger.LedgerBound then return false
  let some rel ← ledgerOrder? ty | return false
  let saved ← saveState
  try
    evalTactic (← `(tactic| ton_ledger))
    unless (← getUnsolvedGoals).isEmpty do throwError "open ledger goal"
    let proof ← instantiateMVars (mkMVar g)
    if proof.hasExprMVar then throwError "incomplete ledger proof"
    let closed ← mkLambdaFVars ((← getLCtx).getFVarIds.map mkFVar) proof
    unless (Lean.Kernel.check (← getEnv) {} closed).isOk do throwError "invalid ledger proof"
    logInfo "#ton_residue: certified by ton_ledger"
    return true
  catch _ => restoreState saved
  if ty.isAppOf `Kernel.Ledger.LedgerBound then
    let args := ty.getAppArgs
    let quantity := args[args.size - 2]!
    let zero ← mkNumeral (← inferType quantity) 0
    if ← withReducible (isDefEq quantity zero) then
      let carrier ← inferType rel.upper
      let z ← mkNumeral carrier 0
      let bounds := groups.flatMap (fun group => group.2.map (·.bound))
      let witness? ← ledgerWitness? g { lower := z, upper := z, strict := true } bounds
      let evidence := witness?.getD m!"no concrete model of the premises verified"
      logInfo m!"#ton_residue (ledger): the required nonzero quantity is zero ({quantity} = 0)\n  {evidence}"
      setGoals []
      return true
    -- A covered quantity can still fail the other field of LedgerBound. Check
    -- coverage independently before attributing the failure to a budget gap.
    let saved ← saveState
    let covered ← try
      let coverage ← mkFreshExprMVar (← mkAppM ``LE.le #[rel.lower, rel.upper])
      setGoals [coverage.mvarId!]
      evalTactic (← `(tactic| ton_ledger))
      let proof ← instantiateMVars coverage
      let ok := !proof.hasExprMVar && (← getUnsolvedGoals).isEmpty
      let closed ← mkLambdaFVars ((← getLCtx).getFVarIds.map mkFVar) proof
      pure (ok && (Lean.Kernel.check (← getEnv) {} closed).isOk)
    catch _ => pure false
    restoreState saved
    if covered then
      let bounds := groups.flatMap (fun group => group.2.map (·.bound))
      let evidence ← if ← isScalar (← inferType quantity) then do
        let square ← mkAppM ``HMul.hMul #[quantity, quantity]
        let model ← ledgerWitness? g { lower := zero, upper := square, strict := true } bounds
        pure (model.getD m!"no concrete zero-quantity model verified")
      else pure m!"no concrete zero-quantity model verified"
      logInfo m!"#ton_residue (ledger): the posting is covered; unresolved nonzero obligation: {quantity} ≠ 0\n  {evidence}"
      setGoals []
      return true
  let source ← mkAppM ``HSub.hSub #[rel.upper, rel.lower]
  let ((goal, dg), initial) ← (reifyScalar source).run { carrier := ← inferType source }
  let mut st := initial
  let mut budgets : Array LedgerBudget := #[]
  let mut bounds := #[]
  let quoteBudget := fun (paid : Expr) (length weight : Nat) (heading : MessageData) (state : ReifyState) => do
    let some budget ← orderRelation? (← inferType paid) | return (none, state)
    unless ← isDefEq (← inferType budget.upper) state.carrier do return (none, state)
    let ((net, dn), state) ← (reifyScalar budget.upper).run state
    return (some (LedgerBudget.mk (compileS net) dn length weight heading), state)
  for (_, postings) in groups do
    bounds := bounds ++ postings.map (·.bound)
    for cycle in ← accountCertificates postings do
      let mut labels := #[]
      let mut factors := #[]
      let mut total := 0
      for (posting, w) in cycle.legs do
        labels := labels.push m!"{posting.label} × {w}"
        let args := (← inferType posting.bound).getAppArgs
        let quantity := args[args.size - 2]!
        factors := factors.push (if w == 1 then m!"({quantity})" else m!"({quantity})^{w}")
        total := total + w
      let heading := m!"support-minimal zero-sum cycle: {MessageData.joinSep labels.toList m!", "}\n  {MessageData.joinSep factors.toList m!" * "} = 1"
      let (budget, next) ← quoteBudget cycle.paid cycle.legs.size total heading st
      st := next
      if let some b := budget then budgets := budgets.push b
  for (label, places, paid) in batches do
    let heading := m!"certified NoFreeLunch traversal: {label}, once per occurrence in {places} (supplied product = 1)"
    let count := (← ledgerListMembers places).size
    let length := if count > 0 then count else bounds.size + 1
    let (budget, next) ← quoteBudget paid length length heading st
    st := next
    if let some b := budget then budgets := budgets.push b
  let (constraints, normalized) ← (collectAllConstraints none).run st
  let equations := constraints.map (·.gBag)
  let (s, rem, _) := reduceModIdeal (compileS goal) equations
  let reducedBudgets := budgets.map fun b =>
    let (scale, poly, _) := reduceModIdeal b.polynomial equations
    { b with polynomial := poly, denom := b.denom * scale }
  let msg ← explainLedgerBudgets rem (dg*s) normalized.atoms reducedBudgets
  let targetMsg ← ledgerPolynomial normalized.atoms rem (dg*s)
  let witness? ← ledgerWitness? g rel bounds
  let evidence := witness?.getD m!"no concrete counterexample verified"
  logInfo m!"#ton_residue (ledger): {msg}\n  target gap (upper − lower): {targetMsg}\n  {evidence}"
  setGoals []
  return true

/-- Internal diagnostic tactic used by `#ton_residue` — prints exact physical remainder without failing! -/
syntax (name := tonResidueTac) "ton_residue_inspect" : tactic

@[tactic tonResidueTac]
def evalTonResidueInspect : Tactic := fun _ => do
  if ← inspectLedgerResidue then return
  exposeRecordPremises
  normalizeQuatAndUnfold
  evalTactic (← `(tactic| try dsimp only))
  if (← getGoals).isEmpty then
    logInfo "#ton_residue: closed by definitional simplification"
    return
  let g ← getMainGoal
  let ty ← g.withContext do pure (relationHead (← instantiateMVars (← g.getType)))
  let inspectScalar (sg : MVarId) (lbl : String) : TacticM MessageData := do
    sg.withContext do
      let sty := relationHead (← instantiateMVars (← sg.getType))
      let some (_, lhs, rhs) := sty.eq?
        | return m!"(non-equality {sty})"
      let ((s1, d1), st1) ← (reifyScalar lhs).run { carrier := ← inferType lhs }
      let ((s2, d2), st2) ← (reifyScalar rhs).run st1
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
    if let some rel ← orderRelation? ty then
      checkOrder g rel none true
      return
    let some (eqTy, left, right) := ty.eq?
      | throwError "#ton_residue: expected an equality or order relation, got {ty}"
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
    else if eqTyW.isConstOf ``Nat then
      evalTactic (← `(tactic| apply ToNDSL.nat_eq_of_rat_eq; push_cast))
      let m ← inspectScalar (← getMainGoal) ""
      logInfo m!"#ton_residue (Nat): {m}"
    else if ← isScalar eqTy then
      let m ← inspectScalar g ""
      logInfo m!"#ton_residue ({eqTy}): {m}"
    else if isStructure (← getEnv) (eqTyW.getAppFn.constName?.getD .anonymous) then
      splitStructure g eqTyW left right
      for sg in ← getGoals do
        setGoals [sg]
        evalTactic (← `(tactic| ton_residue_inspect))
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

/-- Named transaction hypotheses identify diagnostic postings even when the target
expression does not mention their proof names. -/
@[unused_variables_ignore_fn] private def residuePostingLabels : Lean.Linter.IgnoreFunction :=
  fun _ stack _ => stack.any (fun (s, i) => s.isOfKind ``tonNamedGiven && i == 1) &&
    stack.any (fun (s, _) => s.isOfKind ``tonResidueCmd1)

private def runTonResidueProp (propStx : TSyntax `term) : CommandElabM Unit := do
  runTermElabM fun _ => do
    let propExpr ← Term.elabType propStx
    Term.synthesizeSyntheticMVarsNoPostponing
    let propExpr ← instantiateMVars propExpr
    forallTelescope propExpr fun _ target => do
      let mv ← mkFreshExprMVar target
      let _ ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| ton_residue_inspect)))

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
