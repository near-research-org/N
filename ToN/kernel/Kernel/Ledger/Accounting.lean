import Kernel.Operators
import Kernel.Ledger.Adelic
import Kernel.Ledger.Ratios

/-! An account turns multiplication of nonzero quantities into addition of postings.
At a rational prime the posting is the valuation. A balanced portfolio has
nonnegative total budget at each account, and across any finite list of places. -/

set_option autoImplicit false

namespace Kernel.Ledger

open Lean.Grind Std Kernel.Operators
universe u v w

/-- An additive account on the nonzero elements of a field. Its value at zero
is unused. Examples include a prime valuation and the log of an absolute value. -/
structure Account (K : Type u) (F : Type v) [Field K] [Scalar F] where
  post : K → F
  post_one : post 1 = 0
  post_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → post (x*y) = post x + post y

variable {K : Type u} {F : Type v} [Field K] [Scalar F]

attribute [local instance] Semiring.natCast

attribute [ton_fold] Account.post_one Account.post_mul

/-- Sum the postings at the indicated places. -/
def Account.overPlaces {V : Type w} (places : List V) (v : V → Account K F) : Account K F where
  post x := listSum (fun i => (v i).post x) places
  post_one := by simp only [Account.post_one, listSum_zero]
  post_mul {x y} hx hy := by
    change listSum (fun i => (v i).post (x*y)) places = _
    rw [show (fun i => (v i).post (x*y)) = (fun i => (v i).post x + (v i).post y) from
      funext fun i => (v i).post_mul hx hy, listSum_add]

@[ton_fold] theorem Account.post_div (A : Account K F) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    A.post (x/y) = A.post x - A.post y := by
  have hc : x/y*y=x := Field.div_mul_cancel hy
  have hn : x/y ≠ 0 := by intro h; rw [h, Semiring.zero_mul] at hc; exact hx hc.symm
  have h := A.post_mul hn hy
  rw [hc] at h
  grind only

@[ton_fold] theorem Account.post_inv (A : Account K F) {x : K} (hx : x ≠ 0) :
    A.post x⁻¹ = -A.post x := by
  have h := A.post_div (x := 1) (Ne.symm Field.zero_ne_one) hx
  simpa only [Field.div_eq_mul_inv, Semiring.one_mul, A.post_one,
    AddCommGroup.sub_eq_add_neg, AddCommMonoid.zero_add] using h

@[ton_fold] theorem Account.post_pow (A : Account K F) {x : K} (hx : x ≠ 0) (n : Nat) :
    A.post (x^n) = (n : F)*A.post x := by
  induction n with
  | zero => simp only [Semiring.pow_zero, Account.post_one, Semiring.natCast_zero, Semiring.zero_mul]
  | succ n ih =>
    rw [Semiring.pow_succ, A.post_mul (fun h => hx (Field.of_pow_eq_zero x n h)) hx, ih, Semiring.natCast_succ]
    grind only

/-- A transaction with nonzero quantity and a budget covering its posting. -/
structure LedgerBound (A : Account K F) (quantity : K) (budget : F) : Prop where
  nonzero : quantity ≠ 0
  covers : A.post quantity ≤ budget

variable {A : Account K F} {x y : K} {c d : F}

@[ton_law] theorem LedgerBound.mul (hx : LedgerBound A x c) (hy : LedgerBound A y d) :
    LedgerBound A (x*y) (c+d) :=
  ⟨fun h => (Field.of_mul_eq_zero h).elim hx.nonzero hy.nonzero, by
    rw [A.post_mul hx.nonzero hy.nonzero]; have := hx.covers; have := hy.covers; grind only⟩

@[ton_law] theorem LedgerBound.one (A : Account K F) : LedgerBound A 1 0 :=
  ⟨Ne.symm Field.zero_ne_one, by rw [A.post_one]; exact le_refl _⟩

theorem LedgerBound.mono (h : LedgerBound A x c) (b : c ≤ d) : LedgerBound A x d :=
  ⟨h.nonzero, IsPreorder.le_trans _ _ _ h.covers b⟩

/-- Decreasing the posting and increasing the budget preserves coverage. -/
theorem LedgerBound.mono_account {B : Account K F} (h : LedgerBound A x c)
    (posting : B.post x ≤ A.post x) (budget : c ≤ d) : LedgerBound B x d :=
  ⟨h.nonzero, IsPreorder.le_trans _ _ _ posting (h.mono budget).covers⟩

/-- Pooling finitely many placewise bounds adds their budgets. The explicit
nonzero hypothesis also covers a ledger with no selected places. -/
@[ton_law] theorem LedgerBound.overPlaces {V : Type w} (places : List V) (v : V → Account K F)
    (budgets : V → F) (hx : x ≠ 0) (h : ∀ i ∈ places, LedgerBound (v i) x (budgets i)) :
    LedgerBound (Account.overPlaces places v) x (listSum budgets places) :=
  ⟨hx, listSum_mono places (fun i hi => (h i hi).covers)⟩

/-- At a nonempty family of places, any local bound supplies the unit witness. -/
theorem LedgerBound.overPlaces_nonempty {V : Type w} (places : List V) (v : V → Account K F)
    (budgets : V → F) (hne : places ≠ []) (h : ∀ i ∈ places, LedgerBound (v i) x (budgets i)) :
    LedgerBound (Account.overPlaces places v) x (listSum budgets places) := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil places hne
  exact LedgerBound.overPlaces places v budgets (h i hi).nonzero h

/-- An unrestricted family on an inhabited index type already certifies
the quantity as nonzero, even when the selected list is empty. -/
theorem LedgerBound.overPlaces_all {V : Type w} [Nonempty V] (places : List V)
    (v : V → Account K F) (budgets : V → F) (h : ∀ i, LedgerBound (v i) x (budgets i)) :
    LedgerBound (Account.overPlaces places v) x (listSum budgets places) :=
  LedgerBound.overPlaces places v budgets (h (Classical.choice inferInstance)).nonzero (fun i _ => h i)

theorem LedgerBound.overPlaces_nil {V : Type w} (v : V → Account K F) (hx : x ≠ 0) :
    LedgerBound (Account.overPlaces [] v) x 0 := ⟨hx, le_refl _⟩

theorem LedgerBound.overPlaces_cons {V : Type w} {places : List V} {v : V → Account K F} {i : V}
    (head : LedgerBound (v i) x c) (tail : LedgerBound (Account.overPlaces places v) x d) :
    LedgerBound (Account.overPlaces (i :: places) v) x (c + d) := by
  refine ⟨head.nonzero, ?_⟩
  change (v i).post x + (Account.overPlaces places v).post x ≤ c + d
  have := head.covers
  have := tail.covers
  grind only

/-- Comparing each selected place suffices to compare the pooled accounts. -/
theorem LedgerBound.mono_places {V : Type w} (places : List V) {v w : V → Account K F}
    (h : LedgerBound (Account.overPlaces places v) x c)
    (postings : ∀ i ∈ places, (w i).post x ≤ (v i).post x) (budget : c ≤ d) :
    LedgerBound (Account.overPlaces places w) x d :=
  h.mono_account (listSum_mono places postings) budget

@[ton_law] theorem LedgerBound.pow (h : LedgerBound A x c) (n : Nat) : LedgerBound A (x^n) ((n : F)*c) := by
  induction n with
  | zero => simpa only [Semiring.pow_zero, Semiring.natCast_zero, Semiring.zero_mul] using LedgerBound.one A
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul]
    exact ih.mul h

@[ton_law] theorem LedgerBound.prod {I : Type w} (is : List I) (y : I → K) (c : I → F)
    (h : ∀ i ∈ is, LedgerBound A (y i) (c i)) :
    LedgerBound A (is.map y).prod (listSum c is) := by
  induction is with
  | nil => exact .one A
  | cons i is ih =>
    exact (h i (List.mem_cons_self ..)).mul (ih fun j hj => h j (List.mem_cons_of_mem i hj))

@[ton_law] theorem LedgerBound.nonneg (h : LedgerBound A 1 c) : 0 ≤ c := A.post_one ▸ h.covers

/-- The budget of a certified product closing at the unit is nonnegative. -/
theorem LedgerBound.closed (h : LedgerBound A x c) (balance : x = 1) : 0 ≤ c :=
  (balance ▸ h : LedgerBound A 1 c).nonneg

/-- A round trip has zero posting, so its total budget is nonnegative. -/
@[ton_law] theorem NoFreeLunch {I : Type w} (is : List I) (y : I → K) (c : I → F)
    (h : ∀ i ∈ is, LedgerBound A (y i) (c i)) (balance : (is.map y).prod = 1) : 0 ≤ listSum c is :=
  (LedgerBound.prod is y c h).closed balance

law ratio_cancel {G : Type u} [Field G] {a b c : G} (hb : b ≠ 0) :
    (a/b)*(b/c) = a/c

law ratio_round_trip {G : Type u} [Field G] {a b : G} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a/b)*(b/a) = 1

attribute [ton_fold] ratio_cancel ratio_round_trip

/-- Charging the lower fee on every step and clearing it against the pool
caps the square of the leverage. A strictly positive log scale permits cancellation. -/
law clearinghouse_sqrt_wall {m logN logB c₁ c₂ c₃ budget x : F}
    (hm : 0 ≤ m) (hc₁ : 0 ≤ c₁) (hB : 0 < logB)
    (ramp : c₂*m*logB ≤ logN) (fee : c₁*m*logN ≤ budget)
    (pool : budget ≤ c₃*x*logB) : c₁*c₂*m^2 ≤ c₃*x

/-- The same clearing cap covers both the realized remainder and the required leverage. -/
law clearinghouse_budget {m rem logN logB c₁ c₂ c₃ budget x : F}
    (hm : 0 ≤ m) (hc₁ : 0 ≤ c₁) (hB : 0 < logB) (remainder : m*rem ≤ budget)
    (ramp : c₂*m*logB ≤ logN) (fee : c₁*m*logN ≤ budget) (pool : budget ≤ c₃*x*logB) :
    m*rem ≤ c₃*x*logB ∧ c₁*c₂*m^2 ≤ c₃*x

/-- Dividing a positive fee out of a quadratic clearing constraint. -/
@[ton_law] theorem clearinghouse_normalized_wall {m logN logB c₁ c₂ x : F}
    (hm : 0 ≤ m) (hB : 0 < logB) (hc : 0 < c₁)
    (fee : c₁*m*logB ≤ logN) (budget : m*logN ≤ c₂*x*logB) :
    m^2 ≤ (c₂/c₁)*x := by
  have paid : m*(c₁*m*logB) ≤ m*logN := OrderedRing.mul_le_mul_of_nonneg_left fee hm
  have net : (c₁*m^2)*logB ≤ (c₂*x)*logB := by grind only
  have cleared : c₁*m^2 ≤ c₂*x := (Field.IsOrdered.mul_le_mul_iff_of_pos_right hB).mp net
  have unit := Field.div_mul_cancel (x := c₂) (show c₁ ≠ 0 from Preorder.ne_of_gt hc)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hc).mp
  rwa [show c₁*((c₂/c₁)*x) = c₂*x by grind only]

attribute [local instance] Ring.intCast

/-- The p-th rational prime account with values in any ordered scalar field. -/
def primeAccount {F : Type _} [Scalar F] (p : Nat) (hp : Near.IsPrime p) : Account Rat F where
  post q := (padicValRat p q : F)
  post_one := by
    change (((padicValNat p 1 : Int) - (padicValNat p 1 : Int) : Int) : F) = 0
    rw [Int.sub_self, Ring.intCast_zero]
  post_mul hx hy := by rw [padicValRat_mul hp hx hy, Ring.intCast_add]

/-- Scale a rational prime valuation to realize exact fractional postings.
The finite primality condition is decidable for a proposed witness prime. -/
def valuationWitnessAccount (p : Nat) (scale : Rat)
    (hp : 2 ≤ p ∧ ∀ d : Fin (p+1), d.val ∣ p → d.val = 1 ∨ d.val = p) : Account Rat Rat :=
  let prime : Near.IsPrime p := ⟨hp.1, fun d hd =>
    hp.2 ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide) hp.1) hd)⟩ hd⟩
  let A := primeAccount (F := Rat) p prime
  { post := fun q => scale * A.post q
    post_one := by rw [A.post_one, Rat.mul_zero]
    post_mul := fun hx hy => by rw [A.post_mul hx hy, Rat.mul_add] }

end Kernel.Ledger
