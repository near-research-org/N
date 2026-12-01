import Lean.Elab.Tactic
import Lean.Elab.Command
import Lean.LabelAttribute
import Kernel.Algebra
import Kernel.Prover

/-!
# ToN polynomial and order tactics

`ton_prove` and `ton_nonneg` reflect rational and integer arithmetic. Tracked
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

/-- Ordered endpoints are always rational. For Int the equivalence recovers the original goal. -/
private structure OrderRelation where
  lower : Expr
  upper : Expr
  strict : Bool
  castEquiv? : Option Expr := none
  deriving Inhabited

private def orderRelation? (ty : Expr) : MetaM (Option OrderRelation) := do
  let ty := ty.consumeMData
  let strict := ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GT.gt 4
  let reversed := ty.isAppOfArity ``GE.ge 4 || ty.isAppOfArity ``GT.gt 4
  unless strict || reversed || ty.isAppOfArity ``LE.le 4 do return none
  let (lower, upper) := if reversed then (ty.getArg! 3, ty.getArg! 2)
                        else (ty.getArg! 2, ty.getArg! 3)
  let dom ← whnf (ty.getArg! 0)
  if dom.isConstOf ``Rat then return some { lower, upper, strict }
  unless dom.isConstOf ``Int do return none
  let equiv ← mkAppOptM (if strict then ``Rat.intCast_lt_intCast else ``Rat.intCast_le_intCast)
    #[some lower, some upper]
  let lower ← mkAppOptM ``Int.cast #[mkConst ``Rat, none, lower]
  let upper ← mkAppOptM ``Int.cast #[mkConst ``Rat, none, upper]
  return some { lower, upper, strict, castEquiv? := some equiv }

private structure OrderHyp where
  rel : OrderRelation
  gap : SExpr
  denom : Nat
  proof : Expr
  deriving Inhabited

private structure ReifyState where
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
    evalTactic (← `(tactic|
      first | assumption | exact Rat.ne_of_gt (by assumption)
            | exact Rat.ne_of_lt (by assumption) | grind))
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
  if e.isAppOfArity ``Int.cast 3 then
    let mut thms : SimpTheorems := {}
    for n in #[``Rat.intCast_add, ``Rat.intCast_sub, ``Rat.intCast_mul, ``Rat.intCast_neg,
               ``Rat.intCast_pow] do
      thms ← thms.addConst n
    let ctx ← Simp.mkContext (simpTheorems := #[thms])
    let (result, _) ← simp e ctx
    if result.expr != e then return ← reifyRat result.expr collectDivCs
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
      let (sNum, numScale) ← reifyRat numE collectDivCs
      let (sDen, denScale) ← reifyRat denE collectDivCs
      let numBag := compileS sNum
      let denBag := compileS sDen
      let st2 ← get
      set { st2 with divAtoms := st2.divAtoms.push {
        atomIdx := idx, numExpr := numE, denExpr := denE, numBag, denBag, numScale, denScale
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
      let (gap, denom) ← reifyRat (← mkAppM ``HSub.hSub #[rel.upper, rel.lower])
      let proof ← match rel.castEquiv? with
        | some equiv => mkAppM ``Iff.mpr #[equiv, h]
        | none => pure h
      modify fun st => { st with orderHyps := st.orderHyps.push { rel, gap, denom, proof } }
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
        let hRat ← mkAppM ``Iff.mpr #[← mkAppOptM ``Rat.intCast_inj #[lhs, rhs], h]
        return acc.push { gSExpr := gSExpr, gBag := gBag, hypProof? := some hRat }
    else if eqTyW.isConstOf ``Kernel.Algebra.QuatQ then
      let mut out := acc
      for projName in #[``QuatQ.w, ``QuatQ.x, ``QuatQ.y, ``QuatQ.z] do
        let hProj ← mkAppM ``congrArg #[mkConst projName, h]
        let (tyProj, _) ← dsimp (← inferType hProj) (← Simp.mkContext)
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
    let ty := relationHead (← instantiateMVars (← g.getType))
    let some (_, lhs, rhs) := ty.eq?
      | throwError "ton_prove: expected an equality goal, got {ty}"
    let ((s1, d1), st1) ← (reifyRat lhs).run {}
    let ((s2, d2), st2) ← (reifyRat rhs).run st1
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
  let basis := sosBasis p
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
    (nonnegs : Array ToNProver.Bag) : Option SOSCertificate := do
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
  let mut squares : Array (Rat × SExpr × List Nat) := #[]
  for (weights, poly) in groups do
    for (factor, square) in ← sosWeightedSquares poly do
      squares := squares.push (factor, bagToSExpr square, weights)
  let d := squares.foldl (fun n t => Nat.lcm n t.1.den) 1
  let terms := squares.toList.map (fun (q, s, ws) => (q.num.toNat * (d / q.den), s, ws))
  return { scale := d * baseScale, terms, cofacs := baseCofs.map (bagScaleInt d),
           bias := 0, strictIdxs := [] }

/-- Enumerate hypothesis products on demand. Each nonconstant factor raises
the degree, which bounds the depth independently of the number of hypotheses. -/
private def sosTryProducts (reduced : Nat × ToNProver.Bag × Array ToNProver.Bag)
    (eqs nonnegs : Array ToNProver.Bag) (strictHyps : Array Bool)
    (strictGoal : Bool) : Option SOSCertificate := do
  let maxDeg := bagMaxDeg reduced.2.1
  if let some c := sosFromProduct reduced eqs [] [(1, [])] true strictGoal then return c
  if !strictGoal then
    if let some c := sosByWeights reduced nonnegs then return c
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

private theorem scaledGap_nonneg (a b v : Rat) (d : Nat) (hd : 0 < d)
    (hv : v = (d : Rat) * (b - a)) : 0 ≤ v ↔ a ≤ b := by
  rw [hv, Rat.le_iff_sub_nonneg a b]
  constructor
  · intro h
    apply Rat.le_of_mul_le_mul_left (c := (d : Rat)) _ (Rat.natCast_pos.mpr hd)
    simpa only [Rat.mul_zero] using h
  · exact Rat.mul_nonneg (Rat.le_of_lt (Rat.natCast_pos.mpr hd))

private theorem scaledGap_pos (a b v : Rat) (d : Nat) (hd : 0 < d)
    (hv : v = (d : Rat) * (b - a)) : 0 < v ↔ a < b := by
  rw [hv, Rat.lt_iff_sub_pos a b]
  exact Rat.mul_pos_iff_of_pos_left (Rat.natCast_pos.mpr hd)

private def natPosProof (n : Nat) : MetaM Expr := do
  mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit n])

/-- The bridge checks only the equality between a reified value and its source
    expression. The order proof itself is supplied by the SOS kernel. -/
private def gapEquiv (rel : OrderRelation) (env : Expr) (gap : SExpr) (d : Nat) : TacticM Expr := do
  let value := mkApp2 (mkConst ``evalS) env (mkSExprLit gap)
  let dRat ← mkAppOptM ``Nat.cast #[mkConst ``Rat, none, mkNatLit d]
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

private def checkOrder (g : MVarId) (rel : OrderRelation) (explicitHyps? : Option (Array Expr))
    (diagnostic := false) : TacticM Unit := g.withContext do
  let source ← mkAppM ``HSub.hSub #[rel.upper, rel.lower]
  let ((gap, denom), st₀) ← (reifyRat source).run { collectOrders := true }
  let (cs, st) ← (collectAllConstraints explicitHyps?).run st₀
  let eqs := cs.map (·.gBag)
  let nonnegs := st.orderHyps.map (compileS ·.gap)
  let stricts := st.orderHyps.map (·.rel.strict)
  let some cert := discoverSOS (compileS gap) eqs nonnegs stricts rel.strict
    | let msg ← failedOrderMessage rel gap denom st eqs nonnegs stricts
      if diagnostic then logInfo m!"#ton_residue: {msg}"; return
      throwError "ton_prove: {msg}"
  let env ← mkEnvExpr st.atoms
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
    hNN := hNN.push (← if hyp.rel.strict then mkAppM ``Rat.le_of_lt #[h] else pure h)
  let nnProof ← mkAndChain hNN.toList
  let terms ← cert.terms.mapM fun (c, sq, idxs) =>
    mkAppM ``PosTerm.mk #[mkNatLit c, mkSExprLit sq, toExpr idxs]
  let termList ← mkListLit (mkConst ``PosTerm) terms
  let exprs := #[mkSExprLit gap, mkSExprLit (.const 0), eqList, nonnegList, termList]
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

private def normalizeQuatAndUnfold : TacticM Unit := do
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

private partial def solveGoalRec (explicitHyps? : Option (Array Expr)) : TacticM Unit := do
  evalTactic (← `(tactic| try dsimp only))
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let ty ← g.withContext do pure (relationHead (← instantiateMVars (← g.getType)))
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
    let some (eqTy, _, _) := ty.eq?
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
        solveRatEqGoal (← getMainGoal) explicitHyps? lbl
      setGoals []
    else if eqTyW.isConstOf ``Int then
      evalTactic (← `(tactic| apply ToNDSL.int_eq_of_rat_eq; push_cast))
      solveRatEqGoal (← getMainGoal) explicitHyps?
    else if eqTyW.isConstOf ``Rat then
      solveRatEqGoal g explicitHyps?
    else if isStructure (← getEnv) (eqTyW.getAppFn.constName?.getD .anonymous) then
      -- Split one structure level, then certify its scalar coordinates.
      evalTactic (← `(tactic| ext1))
      for sg in ← getGoals do
        setGoals [sg]
        solveGoalRec explicitHyps?
      setGoals []
    else
      throwError "ton_prove: unsupported equality type {eqTyW}"

syntax (name := tonProveTac) "ton_prove" (" using " "[" term,* "]")? : tactic

@[tactic tonProveTac]
def evalTonProve : Tactic := fun stx => do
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
  solveGoalRec explicitHyps?

macro "ton_nonneg" : tactic => `(tactic| ton_prove)
macro "ton_nonneg" " using " "[" hs:term,* "]" : tactic => `(tactic| ton_prove using [$hs,*])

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
    if let some rel ← orderRelation? ty then
      checkOrder g rel none true
      return
    let some (eqTy, _, _) := ty.eq?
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
