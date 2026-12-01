import Kernel.Algebra

/-!
# ToNProver — Native `ToN` (`Cancel` + `Split`) Verified Reflective Proof Engine

Scalar polynomials over rational environments compile to canonical bags of integer
coefficients and monomials. Equality certificates cancel to the empty bag.
Order certificates do the same after subtracting a sum of weighted squares and,
for strict goals, a positive bias. Both kinds of certificate can use ideal
multiples of equality hypotheses. All certificates are checked by kernel reduction.

The quaternion and vector tests below use only this symbolic algebra.
-/

set_option autoImplicit false

namespace ToNProver

/-! ## 1. Elementary Particles (`Monom`), Bags (`Bag`), and Local `Cancel` + `Split` -/

/-- A monomial is a sorted list of variable indices (representing `∏ x_i`). -/
abbrev Monom := List Nat

/-- A `ToN` particle bag: signed integer coefficients paired with monomials (sorted by `Monom`). -/
abbrev Bag := List (Int × Monom)

/-- Strict lexicographic ordering on monomials for canonical local collisions. -/
def monomCmp : Monom → Monom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt
    else if b < a then .gt
    else monomCmp as bs

/-- Insert a variable index into a sorted monomial (structurally recursive!). -/
def insertVar (x : Nat) : Monom → Monom
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertVar x ys

/-- `Split`-product of two monomials: structurally recursive merge of sorted variable lists. -/
def mergeMonom : Monom → Monom → Monom
  | [], ys => ys
  | x :: xs, ys => insertVar x (mergeMonom xs ys)

/-- **Local `Cancel` (Annihilation):**
    insert particle `(c, m)` into a canonical bag.
    - If `c = 0`, it vanishes immediately.
    - If `m` collides with `(c', m)`, their charges add (`c + c'`); if `c + c' = 0`,
      the pair **annihilates completely (`∅`)**! -/
def cancelInsert (c : Int) (m : Monom) : Bag → Bag
  | [] => if c == 0 then [] else [(c, m)]
  | (c', m') :: rest =>
    if c == 0 then (c', m') :: rest
    else
      match monomCmp m m' with
      | .lt => (c, m) :: (c', m') :: rest
      | .eq =>
        let s := c + c'
        if s == 0 then rest else (s, m') :: rest
      | .gt => (c', m') :: cancelInsert c m rest

/-- Add two bags by colliding every particle of the first into the second. -/
def bagAdd : Bag → Bag → Bag
  | [], b2 => b2
  | (c, m) :: rest, b2 => cancelInsert c m (bagAdd rest b2)

/-- Negate every particle in a bag (flip orientation `q ↦ -q`). -/
def bagNeg : Bag → Bag
  | [] => []
  | (c, m) :: rest => (-c, m) :: bagNeg rest

/-- Multiply a single particle `(c, m)` across a bag (`Split` distribution). -/
def bagScaleTerm (c : Int) (m : Monom) : Bag → Bag
  | [] => []
  | (c', m') :: rest => cancelInsert (c * c') (mergeMonom m m') (bagScaleTerm c m rest)

/-- Multiply two bags (`Split` every pair, `Cancel` all collisions). -/
def bagMul : Bag → Bag → Bag
  | [], _ => []
  | (c, m) :: rest, b2 => bagAdd (bagScaleTerm c m b2) (bagMul rest b2)

/-! ## 2. Scalar Expression Syntax (`SExpr`) & Semantics over `Rat` -/

inductive SExpr where
  | const : Int → SExpr
  | var   : Nat → SExpr
  | neg   : SExpr → SExpr
  | add   : SExpr → SExpr → SExpr
  | sub   : SExpr → SExpr → SExpr
  | mul   : SExpr → SExpr → SExpr
  deriving Repr

/-- Compile a scalar expression into its canonical annihilated `ToN` particle bag. -/
def compileS : SExpr → Bag
  | .const c => cancelInsert c [] []
  | .var k   => [(1, [k])]
  | .neg e   => bagNeg (compileS e)
  | .add a b => bagAdd (compileS a) (compileS b)
  | .sub a b => bagAdd (compileS a) (bagNeg (compileS b))
  | .mul a b => bagMul (compileS a) (compileS b)

/-- Semantics in `Rat`. -/
def evalMonom (env : Nat → Rat) : Monom → Rat
  | [] => 1
  | k :: ks => env k * evalMonom env ks

def evalBag (env : Nat → Rat) : Bag → Rat
  | [] => 0
  | (c, m) :: rest => (c : Rat) * evalMonom env m + evalBag env rest

def evalS (env : Nat → Rat) : SExpr → Rat
  | .const c => (c : Rat)
  | .var k   => env k
  | .neg e   => -(evalS env e)
  | .add a b => evalS env a + evalS env b
  | .sub a b => evalS env a - evalS env b
  | .mul a b => evalS env a * evalS env b

/-! ## 3. ONE Master Soundness Proof for `Cancel` + `Split` -/

private theorem monomCmp_eq_iff : ∀ m₁ m₂ : Monom, monomCmp m₁ m₂ = .eq → m₁ = m₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [monomCmp] at h
  | _ :: _, [], h => by simp [monomCmp] at h
  | a :: as, b :: bs, h => by
    unfold monomCmp at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · have hab : a = b := by omega
        have htl := monomCmp_eq_iff as bs h
        rw [hab, htl]

private theorem evalMonom_insertVar (env : Nat → Rat) (x : Nat) :
    ∀ ys : Monom, evalMonom env (insertVar x ys) = env x * evalMonom env ys
  | [] => by simp [insertVar, evalMonom]
  | y :: ys => by
    unfold insertVar
    split
    · simp [evalMonom]
    · simp only [evalMonom]
      rw [evalMonom_insertVar env x ys]
      grind

private theorem evalMonom_merge (env : Nat → Rat) :
    ∀ m₁ m₂ : Monom, evalMonom env (mergeMonom m₁ m₂) = evalMonom env m₁ * evalMonom env m₂
  | [], ys => by simp [mergeMonom, evalMonom]
  | x :: xs, ys => by
    simp only [mergeMonom, evalMonom]
    rw [evalMonom_insertVar, evalMonom_merge env xs ys]
    grind

private theorem evalBag_cancelInsert (env : Nat → Rat) (c : Int) (m : Monom) :
    ∀ b : Bag, evalBag env (cancelInsert c m b) = (c : Rat) * evalMonom env m + evalBag env b
  | [] => by
    unfold cancelInsert
    split
    · next hc =>
      have hc0 : c = 0 := by simpa using hc
      subst hc0
      simp only [evalBag]; grind
    · simp only [evalBag]
  | (c', m') :: rest => by
    unfold cancelInsert
    split
    · next hc =>
      have hc0 : c = 0 := by simpa using hc
      subst hc0
      simp only [evalBag]; grind
    · cases hcmp : monomCmp m m'
      · simp only [evalBag]
      · have hm : m = m' := monomCmp_eq_iff m m' hcmp
        subst hm
        dsimp only
        split
        · next hs =>
          have hs0 : c + c' = 0 := by simpa using hs
          have hrat : (c : Rat) + (c' : Rat) = 0 := by exact_mod_cast hs0
          simp only [evalBag]
          grind
        · simp only [evalBag]
          have hadd : ((c + c' : Int) : Rat) = (c : Rat) + (c' : Rat) := by push_cast; rfl
          rw [hadd]
          grind
      · simp only [evalBag]
        rw [evalBag_cancelInsert env c m rest]
        grind

private theorem evalBag_add (env : Nat → Rat) :
    ∀ b₁ b₂ : Bag, evalBag env (bagAdd b₁ b₂) = evalBag env b₁ + evalBag env b₂
  | [], b2 => by simp only [bagAdd, evalBag]; grind
  | (c, m) :: rest, b2 => by
    simp only [bagAdd, evalBag]
    rw [evalBag_cancelInsert, evalBag_add env rest b2]
    grind

private theorem evalBag_neg (env : Nat → Rat) :
    ∀ b : Bag, evalBag env (bagNeg b) = -(evalBag env b)
  | [] => by simp [bagNeg, evalBag]
  | (c, m) :: rest => by
    simp only [bagNeg, evalBag]
    rw [evalBag_neg env rest]
    have hneg : ((-c : Int) : Rat) = -(c : Rat) := by push_cast; rfl
    rw [hneg]
    grind

private theorem evalBag_scaleTerm (env : Nat → Rat) (c : Int) (m : Monom) :
    ∀ b : Bag, evalBag env (bagScaleTerm c m b) = (c : Rat) * evalMonom env m * evalBag env b
  | [] => by simp [bagScaleTerm, evalBag]
  | (c', m') :: rest => by
    simp only [bagScaleTerm, evalBag]
    rw [evalBag_cancelInsert, evalMonom_merge, evalBag_scaleTerm env c m rest]
    have hmul : ((c * c' : Int) : Rat) = (c : Rat) * (c' : Rat) := by push_cast; rfl
    rw [hmul]
    grind

private theorem evalBag_mul (env : Nat → Rat) :
    ∀ b₁ b₂ : Bag, evalBag env (bagMul b₁ b₂) = evalBag env b₁ * evalBag env b₂
  | [], _ => by simp [bagMul, evalBag]
  | (c, m) :: rest, b2 => by
    simp only [bagMul, evalBag]
    rw [evalBag_add, evalBag_scaleTerm, evalBag_mul env rest b2]
    grind

/-- **Compile Soundness:** evaluating a `ToN` particle bag equals evaluating the original expression. -/
theorem evalBag_compileS (env : Nat → Rat) :
    ∀ e : SExpr, evalBag env (compileS e) = evalS env e
  | .const c => by
    simp only [compileS, evalS]
    rw [evalBag_cancelInsert]
    simp only [evalMonom, evalBag]; grind
  | .var k => by
    simp only [compileS, evalS, evalBag, evalMonom]; grind
  | .neg e => by
    simp only [compileS, evalS]
    rw [evalBag_neg, evalBag_compileS]
  | .add a b => by
    simp only [compileS, evalS]
    rw [evalBag_add, evalBag_compileS, evalBag_compileS]
  | .sub a b => by
    simp only [compileS, evalS]
    rw [evalBag_add, evalBag_neg, evalBag_compileS, evalBag_compileS]
    grind
  | .mul a b => by
    simp only [compileS, evalS]
    rw [evalBag_mul, evalBag_compileS, evalBag_compileS]

/-- **MASTER THEOREM 1 (Proof = Total Annihilation to `∅`):**
    If `e₁ − e₂` annihilates to `[]`, then `e₁ = e₂` for EVERY rational environment! -/
theorem ton_prove_eq (env : Nat → Rat) (e₁ e₂ : SExpr)
    (h : compileS (.sub e₁ e₂) = []) : evalS env e₁ = evalS env e₂ := by
  have hev := evalBag_compileS env (.sub e₁ e₂)
  rw [h] at hev
  simp only [evalBag, evalS] at hev
  grind

/-- **MASTER THEOREM 2 (Conditional / Ideal Annihilation — e.g. unit spheres `‖sᵢ‖² = 1`):**
    If `e₁ − e₂ − (w₁·r₁ + w₂·r₂)` annihilates to `[]` and `r₁ = 0, r₂ = 0`, then `e₁ = e₂`! -/
theorem ton_prove_eq_mod2 (env : Nat → Rat) (e₁ e₂ w₁ r₁ w₂ r₂ : SExpr)
    (hr₁ : evalS env r₁ = 0) (hr₂ : evalS env r₂ = 0)
    (h : compileS (.sub (.sub e₁ e₂) (.add (.mul w₁ r₁) (.mul w₂ r₂))) = []) :
    evalS env e₁ = evalS env e₂ := by
  have hev := evalBag_compileS env (.sub (.sub e₁ e₂) (.add (.mul w₁ r₁) (.mul w₂ r₂)))
  rw [h] at hev
  simp only [evalBag, evalS] at hev
  rw [hr₁, hr₂] at hev
  grind

/-- Sum of cofactor-weighted constraint polynomials `∑ (kᵢ · gᵢ)`. -/
def sumIdeal : List (SExpr × SExpr) → SExpr
  | [] => .const 0
  | (k, g) :: rest => .add (.mul k g) (sumIdeal rest)

/-- Conjunction stating every constraint polynomial `gᵢ` evaluates to `0` under `env`. -/
def AllEvalZero (env : Nat → Rat) : List (SExpr × SExpr) → Prop
  | [] => True
  | (_, g) :: rest => evalS env g = 0 ∧ AllEvalZero env rest

private theorem evalS_sumIdeal_zero (env : Nat → Rat) :
    ∀ cs : List (SExpr × SExpr), AllEvalZero env cs → evalS env (sumIdeal cs) = 0
  | [], _ => by simp [sumIdeal, evalS]
  | (k, g) :: rest, ⟨hg, hrest⟩ => by
    simp only [sumIdeal, evalS]
    rw [hg, evalS_sumIdeal_zero env rest hrest]
    grind

/-- **MASTER THEOREM 3 (Arbitrary-Arity Conditional Ideal Annihilation with Positive Scale `S > 0`):**
    If `S · (e₁ − e₂) + ∑ (kᵢ · gᵢ)` annihilates to `[]` and every `gᵢ = 0`, then `e₁ = e₂`! -/
theorem ton_prove_eq_mod_list (env : Nat → Rat) (S : Nat) (hS : 0 < S)
    (e₁ e₂ : SExpr) (cs : List (SExpr × SExpr))
    (hZero : AllEvalZero env cs)
    (hAnn : compileS (.add (.mul (.const (S : Int)) (.sub e₁ e₂)) (sumIdeal cs)) = []) :
    evalS env e₁ = evalS env e₂ := by
  have hev := evalBag_compileS env (.add (.mul (.const (S : Int)) (.sub e₁ e₂)) (sumIdeal cs))
  rw [hAnn] at hev
  simp only [evalBag, evalS] at hev
  rw [evalS_sumIdeal_zero env cs hZero] at hev
  have hSpos : (0 : Rat) < (S : Rat) := Rat.natCast_pos.mpr hS
  have hScast : ((S : Int) : Rat) = (S : Rat) := rfl
  rw [hScast] at hev
  grind

/-! ## Verified sum-of-squares and strict positivity certificates -/

/-- The summand `c * sq² * ∏ nonnegs[idx]` in a positivity certificate. -/
structure PosTerm where
  c : Nat
  sq : SExpr
  idxs : List Nat
  deriving Repr

def AllEvalNonneg (env : Nat → Rat) : List SExpr → Prop
  | [] => True
  | g :: gs => 0 ≤ evalS env g ∧ AllEvalNonneg env gs

def AllEvalPos (env : Nat → Rat) : List SExpr → Prop
  | [] => True
  | g :: gs => 0 < evalS env g ∧ AllEvalPos env gs

def prodExpr : List SExpr → SExpr
  | [] => .const 1
  | g :: gs => .mul g (prodExpr gs)

/-- Out-of-range indices denote zero, so they cannot certify a positive contribution. -/
def posProduct (nonnegs : List SExpr) (idxs : List Nat) : SExpr :=
  prodExpr (idxs.map fun i => nonnegs[i]?.getD (.const 0))

def sumPos (nonnegs : List SExpr) : List PosTerm → SExpr
  | [] => .const 0
  | t :: ts => .add (.mul (.mul (.const (t.c : Int)) (.mul t.sq t.sq))
                       (posProduct nonnegs t.idxs)) (sumPos nonnegs ts)

def leResidual (scale : Nat) (e₁ e₂ : SExpr) (eqs : List (SExpr × SExpr))
    (nonnegs : List SExpr) (terms : List PosTerm) : SExpr :=
  .add (.sub (.mul (.const (scale : Int)) (.sub e₁ e₂)) (sumPos nonnegs terms)) (sumIdeal eqs)

def ltResidual (scale : Nat) (e₁ e₂ : SExpr) (eqs : List (SExpr × SExpr))
    (nonnegs : List SExpr) (terms : List PosTerm) (bias : Nat) (stricts : List SExpr) : SExpr :=
  .sub (leResidual scale e₁ e₂ eqs nonnegs terms) (.mul (.const (bias : Int)) (prodExpr stricts))

private theorem eval_index_nonneg (env : Nat → Rat) :
    ∀ (gs : List SExpr) (i : Nat), AllEvalNonneg env gs →
      0 ≤ evalS env (gs[i]?.getD (.const 0))
  | [], _, _ => Rat.le_refl
  | _ :: _, 0, h => h.1
  | _ :: gs, i + 1, h => eval_index_nonneg env gs i h.2

private theorem eval_posProduct_nonneg (env : Nat → Rat) (gs : List SExpr)
    (hgs : AllEvalNonneg env gs) : ∀ idxs, 0 ≤ evalS env (posProduct gs idxs)
  | [] => (by decide : (0 : Rat) ≤ 1)
  | i :: is => Rat.mul_nonneg (eval_index_nonneg env gs i hgs) (eval_posProduct_nonneg env gs hgs is)

private theorem eval_sumPos_nonneg (env : Nat → Rat) (gs : List SExpr)
    (hgs : AllEvalNonneg env gs) : ∀ ts, 0 ≤ evalS env (sumPos gs ts)
  | [] => Rat.le_refl
  | t :: ts =>
    Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := t.c))
        (Kernel.Algebra.rat_sq_nonneg (evalS env t.sq))) (eval_posProduct_nonneg env gs hgs t.idxs))
      (eval_sumPos_nonneg env gs hgs ts)

private theorem eval_product_pos (env : Nat → Rat) :
    ∀ gs, AllEvalPos env gs → 0 < evalS env (prodExpr gs)
  | [], _ => (by decide : (0 : Rat) < 1)
  | _ :: gs, h => Rat.mul_pos h.1 (eval_product_pos env gs h.2)

private theorem eval_of_empty (env : Nat → Rat) (e : SExpr) (h : compileS e = []) :
    evalS env e = 0 := by
  rw [← evalBag_compileS, h]
  rfl

private theorem eq_of_sub_zero {x y : Rat} (h : x - y = 0) : x = y := by
  simpa only [Rat.sub_add_cancel, Rat.zero_add] using congrArg (· + y) h

/-- A positive scale times the goal difference is a certified sum of nonnegative terms,
    modulo equality hypotheses. -/
theorem ton_prove_le (env : Nat → Rat) (S : Nat) (hS : 0 < S)
    (e₁ e₂ : SExpr) (eqs : List (SExpr × SExpr)) (nonnegs : List SExpr) (posTerms : List PosTerm)
    (hZero : AllEvalZero env eqs) (hNN : AllEvalNonneg env nonnegs)
    (hAnn : compileS (leResidual S e₁ e₂ eqs nonnegs posTerms) = []) :
    evalS env e₂ ≤ evalS env e₁ := by
  have he := eval_of_empty env _ hAnn
  simp only [leResidual, evalS, evalS_sumIdeal_zero env eqs hZero, Rat.add_zero] at he
  rw [show ((S : Int) : Rat) = (S : Rat) from rfl] at he
  have hn := eval_sumPos_nonneg env nonnegs hNN posTerms
  rw [← eq_of_sub_zero he] at hn
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  apply Rat.le_of_mul_le_mul_left (c := (S : Rat)) _ (Rat.natCast_pos.mpr hS)
  simpa only [Rat.mul_zero] using hn

/-- Subtracting a positive bias times a product of strictly positive hypotheses
    certifies strict ordering. An empty product gives an ordinary constant bias. -/
theorem ton_prove_lt (env : Nat → Rat) (S : Nat) (hS : 0 < S)
    (e₁ e₂ : SExpr) (eqs : List (SExpr × SExpr)) (nonnegs : List SExpr) (posTerms : List PosTerm)
    (bias : Nat) (hBias : 0 < bias) (stricts : List SExpr)
    (hZero : AllEvalZero env eqs) (hNN : AllEvalNonneg env nonnegs) (hStrict : AllEvalPos env stricts)
    (hAnn : compileS (ltResidual S e₁ e₂ eqs nonnegs posTerms bias stricts) = []) :
    evalS env e₂ < evalS env e₁ := by
  have he := eval_of_empty env _ hAnn
  simp only [ltResidual, leResidual, evalS, evalS_sumIdeal_zero env eqs hZero, Rat.add_zero] at he
  rw [show ((S : Int) : Rat) = (S : Rat) from rfl, show ((bias : Int) : Rat) = (bias : Rat) from rfl] at he
  have hb := Rat.mul_pos (Rat.natCast_pos.mpr hBias) (eval_product_pos env stricts hStrict)
  rw [← eq_of_sub_zero he] at hb
  have hgt := Rat.lt_sub_right_iff_add_lt.mp hb
  rw [Rat.zero_add] at hgt
  apply (Rat.lt_iff_sub_pos _ _).mpr
  apply (Rat.mul_pos_iff_of_pos_left (Rat.natCast_pos.mpr hS)).mp
  apply Rat.not_le.mp
  intro hle
  exact Rat.not_le.mpr hgt (Rat.le_trans hle (eval_sumPos_nonneg env nonnegs hNN posTerms))

/-! Certificate unit tests cover indexed factors, ideal cancellation and both kinds of strict bias. -/

example (env : Nat → Rat) (hg : 0 ≤ env 0) (heq : env 2 = 0) :
    evalS env (.const 0) ≤ evalS env (.add (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 2)) :=
  ton_prove_le env 2 (by decide) _ _ [(.const (-2), .var 2)] [.var 0] [⟨2, .var 1, [0]⟩]
    ⟨heq, ⟨⟩⟩ ⟨hg, ⟨⟩⟩ (by decide)

example (env : Nat → Rat) :
    evalS env (.const 0) < evalS env (.add (.mul (.var 0) (.var 0)) (.const 1)) :=
  ton_prove_lt env 1 (by decide) _ _ [] [] [⟨1, .var 0, []⟩] 1 (by decide) []
    ⟨⟩ ⟨⟩ ⟨⟩ (by decide)

example (env : Nat → Rat) (hx : 0 < env 0) (hy : 0 < env 1) :
    evalS env (.const 0) < evalS env (.mul (.const 3) (.mul (.var 0) (.var 1))) :=
  ton_prove_lt env 1 (by decide) _ _ [] [] [] 3 (by decide) [.var 0, .var 1]
    ⟨⟩ ⟨⟩ ⟨hx, hy, ⟨⟩⟩ (by decide)

/-! ## 4. Non-Commutative Quaternion Algebra `(-a, -b)_ℚ` & 3D Vector Front-End -/

/-- Symbolic 4-component quaternion expression over arbitrary algebra `(-a, -b)_ℚ`. -/
structure Q4 where
  w : SExpr
  x : SExpr
  y : SExpr
  z : SExpr

/-- Symbolic 3D vector expression. -/
structure V3 where
  x : SExpr
  y : SExpr
  z : SExpr

def q4Add (p q : Q4) : Q4 := ⟨.add p.w q.w, .add p.x q.x, .add p.y q.y, .add p.z q.z⟩
def q4Sub (p q : Q4) : Q4 := ⟨.sub p.w q.w, .sub p.x q.x, .sub p.y q.y, .sub p.z q.z⟩
def q4Conj (p : Q4) : Q4 := ⟨p.w, .neg p.x, .neg p.y, .neg p.z⟩
def q4Scale (s : SExpr) (p : Q4) : Q4 := ⟨.mul s p.w, .mul s p.x, .mul s p.y, .mul s p.z⟩

/-- Non-commutative multiplication in ANY definite quaternion algebra `B = (-a, -b)_ℚ`
    (`i² = -a, j² = -b, ij = -ji = k, k² = -ab`). -/
def q4Mul (a b : SExpr) (p q : Q4) : Q4 :=
  let ab := SExpr.mul a b
  ⟨.sub (.sub (.sub (.mul p.w q.w) (.mul a (.mul p.x q.x))) (.mul b (.mul p.y q.y))) (.mul ab (.mul p.z q.z)),
   .sub (.add (.add (.mul p.w q.x) (.mul p.x q.w)) (.mul b (.mul p.y q.z))) (.mul b (.mul p.z q.y)),
   .add (.add (.sub (.mul p.w q.y) (.mul a (.mul p.x q.z))) (.mul p.y q.w)) (.mul a (.mul p.z q.x)),
   .add (.sub (.add (.mul p.w q.z) (.mul p.x q.y)) (.mul p.y q.x)) (.mul p.z q.w)⟩

/-- Reduced norm `N(q) = w² + a x² + b y² + ab z²` in `(-a, -b)_ℚ`. -/
def q4Norm (a b : SExpr) (p : Q4) : SExpr :=
  .add (.add (.add (.mul p.w p.w) (.mul a (.mul p.x p.x))) (.mul b (.mul p.y p.y)))
       (.mul (.mul a b) (.mul p.z p.z))

def q4Dot (p q : Q4) : SExpr :=
  .add (.add (.add (.mul p.w q.w) (.mul p.x q.x)) (.mul p.y q.y)) (.mul p.z q.z)

def v3Add (u v : V3) : V3 := ⟨.add u.x v.x, .add u.y v.y, .add u.z v.z⟩
def v3Sub (u v : V3) : V3 := ⟨.sub u.x v.x, .sub u.y v.y, .sub u.z v.z⟩
def v3Scale (s : SExpr) (u : V3) : V3 := ⟨.mul s u.x, .mul s u.y, .mul s u.z⟩
def v3Dot (u v : V3) : SExpr := .add (.add (.mul u.x v.x) (.mul u.y v.y)) (.mul u.z v.z)
def v3Cross (u v : V3) : V3 :=
  ⟨.sub (.mul u.y v.z) (.mul u.z v.y),
   .sub (.mul u.z v.x) (.mul u.x v.z),
   .sub (.mul u.x v.y) (.mul u.y v.x)⟩

/-- Check annihilation of all 4 quaternion components simultaneously. -/
def q4Annihilates (p q : Q4) : Bool :=
  (compileS (.sub p.w q.w)).isEmpty &&
  (compileS (.sub p.x q.x)).isEmpty &&
  (compileS (.sub p.y q.y)).isEmpty &&
  (compileS (.sub p.z q.z)).isEmpty

/-- Check annihilation of all 3 vector components simultaneously. -/
def v3Annihilates (u v : V3) : Bool :=
  (compileS (.sub u.x v.x)).isEmpty &&
  (compileS (.sub u.y v.y)).isEmpty &&
  (compileS (.sub u.z v.z)).isEmpty

/-- Exact `QuatQ` evaluation of a symbolic `Q4`. -/
def evalQ4 (env : Nat → Rat) (p : Q4) : Kernel.Algebra.QuatQ :=
  ⟨evalS env p.w, evalS env p.x, evalS env p.y, evalS env p.z⟩

/-- **MASTER THEOREM 3 (Quaternion Annihilation):**
    If all 4 components of `p − q` annihilate to `[]`, then `evalQ4 env p = evalQ4 env q`! -/
theorem ton_prove_q4_eq (env : Nat → Rat) (p q : Q4) (h : q4Annihilates p q = true) :
    evalQ4 env p = evalQ4 env q := by
  unfold q4Annihilates at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨hw, hx⟩, hy⟩, hz⟩
  unfold evalQ4
  rw [ton_prove_eq env p.w q.w hw,
      ton_prove_eq env p.x q.x hx,
      ton_prove_eq env p.y q.y hy,
      ton_prove_eq env p.z q.z hz]

/-- **MASTER THEOREM 4 (3D Vector Annihilation):**
    If all 3 components of `u − v` annihilate to `[]`, then `u = v` componentwise! -/
theorem ton_prove_v3_eq (env : Nat → Rat) (u v : V3) (h : v3Annihilates u v = true) :
    evalS env u.x = evalS env v.x ∧
    evalS env u.y = evalS env v.y ∧
    evalS env u.z = evalS env v.z := by
  unfold v3Annihilates at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with ⟨⟨hx, hy⟩, hz⟩
  exact ⟨ton_prove_eq env u.x v.x hx,
         ton_prove_eq env u.y v.y hy,
         ton_prove_eq env u.z v.z hz⟩

/-! ## 5. LIVE BENCHMARK: 10 REAL THEOREMS PROVED BY ONE-LINE `ToN` ANNIHILATION!
    (Zero `grind`, zero `omega`, zero `rw` — pure `Cancel` + `Split` to `[]`!) -/

-- Helper symbolic variables:
private def qa : SExpr := .var 0
private def qb : SExpr := .var 1
private def qP : Q4 := ⟨.var 2, .var 3, .var 4, .var 5⟩
private def qQ : Q4 := ⟨.var 6, .var 7, .var 8, .var 9⟩
private def qR : Q4 := ⟨.var 10, .var 11, .var 12, .var 13⟩
private def vA : V3 := ⟨.var 0, .var 1, .var 2⟩
private def vB : V3 := ⟨.var 3, .var 4, .var 5⟩
private def vC : V3 := ⟨.var 6, .var 7, .var 8⟩

/-- **1. Universal Quaternion Norm Multiplicativity `N(x · y) = N(x) · N(y)`:**
    Proved SIMULTANEOUSLY for EVERY definite quaternion algebra `(-a, -b)_ℚ`
    (Hamilton `ℍ`, `B_{11,∞}`, `B_{37,∞}`, `B_{389,∞}`, ALL at once!) in ONE `decide`! -/
theorem universal_quat_norm_mul (env : Nat → Rat) :
    evalS env (q4Norm qa qb (q4Mul qa qb qP qQ)) =
    evalS env (.mul (q4Norm qa qb qP) (q4Norm qa qb qQ)) :=
  ton_prove_eq env _ _ (by decide)

/-- **2. Universal Non-Commutative Quaternion Associativity `(x · y) · z = x · (y · z)`**
    for EVERY algebra `(-a, -b)_ℚ` in ONE line! -/
theorem universal_quat_assoc (env : Nat → Rat) :
    evalQ4 env (q4Mul qa qb (q4Mul qa qb qP qQ) qR) =
    evalQ4 env (q4Mul qa qb qP (q4Mul qa qb qQ qR)) :=
  ton_prove_q4_eq env _ _ (by decide)

/-- **3. Universal Conjugation Anti-Homomorphism `conj(x · y) = conj(y) · conj(x)`**
    for EVERY algebra `(-a, -b)_ℚ` in ONE line! -/
theorem universal_quat_conj_mul (env : Nat → Rat) :
    evalQ4 env (q4Conj (q4Mul qa qb qP qQ)) =
    evalQ4 env (q4Mul qa qb (q4Conj qQ) (q4Conj qP)) :=
  ton_prove_q4_eq env _ _ (by decide)

/-- **4. Universal `x · conj(x) = N(x) · 1`** for EVERY algebra `(-a, -b)_ℚ` in ONE line! -/
theorem universal_quat_mul_conj (env : Nat → Rat) :
    evalQ4 env (q4Mul qa qb qP (q4Conj qP)) =
    evalQ4 env ⟨q4Norm qa qb qP, .const 0, .const 0, .const 0⟩ :=
  ton_prove_q4_eq env _ _ (by decide)

/-- **5. Master Mass–Disagreement Identity (Conditional Ideal Annihilation!):**
    `(E₁ + E₂)² − ‖E₁ s₁ + E₂ s₂‖² = 2 E₁ E₂ (1 − s₁ · s₂)` whenever `‖s₁‖² = 1` and `‖s₂‖² = 1`! -/
theorem dynamics_mass_disagreement (env : Nat → Rat)
    (hs1 : evalS env (.sub (q4Norm (.const 1) (.const 1) qP) (.const 1)) = 0)
    (hs2 : evalS env (.sub (q4Norm (.const 1) (.const 1) qQ) (.const 1)) = 0) :
    let E1 := qa
    let E2 := qb
    let totQ := q4Add (q4Scale E1 qP) (q4Scale E2 qQ)
    evalS env (.sub (.mul (.add E1 E2) (.add E1 E2)) (q4Norm (.const 1) (.const 1) totQ)) =
    evalS env (.mul (.const 2) (.mul E1 (.mul E2 (.sub (.const 1) (q4Dot qP qQ))))) :=
  ton_prove_eq_mod2 env _ _ (.neg (.mul qa qa)) _ (.neg (.mul qb qb)) _ hs1 hs2 (by decide)

/-- **6. Smooth Pairwise Energy Conservation:**
    With `d = s₁ − s₂` and `F = (d × n) × d`, total energy rate `s₁ · F + s₂ · (−F) = d · F = 0`! -/
theorem dynamics_sForce_conserves_energy (env : Nat → Rat) :
    let d := v3Sub vA vB
    let F := v3Cross (v3Cross d vC) d
    evalS env (.add (v3Dot vA F) (v3Dot vB (v3Scale (.const (-1)) F))) = evalS env (.const 0) :=
  ton_prove_eq env _ _ (by decide)

/-- **7. 3D Vector Triple Product (BAC–CAB Law):** `a × (b × c) = (a · c) b − (a · b) c`! -/
theorem vector_bac_cab (env : Nat → Rat) :
    let lhs := v3Cross vA (v3Cross vB vC)
    let rhs := v3Sub (v3Scale (v3Dot vA vC) vB) (v3Scale (v3Dot vA vB) vC)
    evalS env lhs.x = evalS env rhs.x ∧
    evalS env lhs.y = evalS env rhs.y ∧
    evalS env lhs.z = evalS env rhs.z :=
  ton_prove_v3_eq env _ _ (by decide)

/-- **8. 3D Cross-Product Jacobi Identity:** `a × (b × c) + b × (c × a) + c × (a × b) = 0`! -/
theorem vector_jacobi (env : Nat → Rat) :
    let j := v3Add (v3Cross vA (v3Cross vB vC))
             (v3Add (v3Cross vB (v3Cross vC vA)) (v3Cross vC (v3Cross vA vB)))
    evalS env j.x = evalS env (.const 0) ∧
    evalS env j.y = evalS env (.const 0) ∧
    evalS env j.z = evalS env (.const 0) :=
  ton_prove_v3_eq env _ ⟨.const 0, .const 0, .const 0⟩ (by decide)

/-- **9. `BSDQuaternion` Exact `12 Q₂` Four-Squares Identity:**
    `12(x² + xy + y² + xz + yw + 4z² − 4zw + 4w²) = 3(2x+y+z)² + (3y+2w−z)² + 11(2z−w)² + 33w²`! -/
theorem bsd_Q2_sum_of_squares (env : Nat → Rat) :
    let x := SExpr.var 0
    let y := SExpr.var 1
    let z := SExpr.var 2
    let w := SExpr.var 3
    let sq (e : SExpr) := SExpr.mul e e
    let lhs := SExpr.mul (.const 12)
      (.add (.add (.add (.add (.add (.add (.sub (.add (sq x) (.mul x y)) (.const 0)) (sq y)) (.mul x z)) (.mul y w))
            (.mul (.const 4) (sq z))) (.mul (.const (-4)) (.mul z w))) (.mul (.const 4) (sq w)))
    let rhs := SExpr.add (.add (.add
      (.mul (.const 3) (sq (.add (.add (.mul (.const 2) x) y) z)))
      (sq (.sub (.add (.mul (.const 3) y) (.mul (.const 2) w)) z)))
      (.mul (.const 11) (sq (.sub (.mul (.const 2) z) w))))
      (.mul (.const 33) (sq w))
    evalS env lhs = evalS env rhs :=
  ton_prove_eq env _ _ (by decide)

/-- **10. Hurwitz Order-6 Law `(2t)³ = −8` (`t = (1 + i + j + k)/2`):**
    Proved directly by non-commutative quaternion annihilation! -/
theorem hurwitzT_cube_law (env : Nat → Rat) :
    let t2 : Q4 := ⟨.const 1, .const 1, .const 1, .const 1⟩
    let one := SExpr.const 1
    evalQ4 env (q4Mul one one (q4Mul one one t2 t2) t2) =
    evalQ4 env ⟨.const (-8), .const 0, .const 0, .const 0⟩ :=
  ton_prove_q4_eq env _ _ (by decide)

end ToNProver

#print axioms ToNProver.ton_prove_le
#print axioms ToNProver.ton_prove_lt
#print axioms ToNProver.ton_prove_eq_mod_list
#print axioms ToNProver.ton_prove_eq
#print axioms ToNProver.ton_prove_eq_mod2
#print axioms ToNProver.ton_prove_q4_eq
#print axioms ToNProver.ton_prove_v3_eq
#print axioms ToNProver.universal_quat_norm_mul
#print axioms ToNProver.universal_quat_assoc
#print axioms ToNProver.universal_quat_conj_mul
#print axioms ToNProver.universal_quat_mul_conj
#print axioms ToNProver.dynamics_mass_disagreement
#print axioms ToNProver.dynamics_sForce_conserves_energy
#print axioms ToNProver.vector_bac_cab
#print axioms ToNProver.vector_jacobi
#print axioms ToNProver.bsd_Q2_sum_of_squares
#print axioms ToNProver.hurwitzT_cube_law
