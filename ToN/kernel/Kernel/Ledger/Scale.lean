import Kernel.Ledger.Accounting

/-!
# Logarithmic scale comparisons

An additive posting evaluates products as sums. When a scale also reflects the
order of positive quantities, a linear estimate on its postings compares the
original monomials. Prime valuations need only the additive account interface.
-/

set_option autoImplicit false

namespace Kernel.Ledger

open Lean.Grind Std Kernel.Operators
universe u v w
attribute [local instance] Semiring.natCast

variable {K : Type u} {F : Type v} {I : Type w} [Field K] [Scalar F]

/-- Evaluate a finite portfolio at any additive account. The empty portfolio
posts zero, and a repeated index is charged once per occurrence. -/
@[ton_fold] theorem Account.post_product (A : Account K F) (xs : List I) (q : I → K)
    (hq : ∀ i ∈ xs, q i ≠ 0) : A.post (xs.map q).prod = listSum (fun i => A.post (q i)) xs := by
  induction xs with
  | nil => exact A.post_one
  | cons i xs ih =>
    have hi := hq i (by simp)
    have ht : ∀ j ∈ xs, q j ≠ 0 := fun j hj => hq j (List.mem_cons_of_mem _ hj)
    have covered := LedgerBound.prod (A := A) xs q (fun j => A.post (q j))
      (fun j hj => ⟨ht j hj, le_refl _⟩)
    change A.post (q i * (xs.map q).prod) = A.post (q i) + listSum _ xs
    rw [A.post_mul hi covered.nonzero, ih ht]

/-- The logarithmic cost of a monomial is linear in its multiplicities. -/
@[ton_fold] theorem Account.post_monomial (A : Account K F) (xs : List I)
    (q : I → K) (multiplicity : I → Nat) (hq : ∀ i ∈ xs, q i ≠ 0) :
    A.post (xs.map (fun i => q i ^ multiplicity i)).prod =
      listSum (fun i => (multiplicity i : F) * A.post (q i)) xs := by
  rw [A.post_product xs _ (fun i hi h => hq i hi (Field.of_pow_eq_zero _ _ h))]
  exact listSum_congr_on fun i hi => A.post_pow (hq i hi) _

/-- A positive quantity can be compared on the logarithmic scale. -/
class LogScale (F : Type v) [Scalar F] extends Account F F where
  compare {x y : F} : 0 < x → 0 < y → (toAccount.post x ≤ toAccount.post y ↔ x ≤ y)

variable [S : LogScale F]

def LogScale.log (x : F) : F := S.post x

@[ton_fold] theorem LogScale.log_one : log (1 : F) = 0 := S.post_one

@[ton_fold] theorem LogScale.log_mul {a b : F} (ha : 0 < a) (hb : 0 < b) :
    log (a*b) = log a + log b :=
  S.post_mul (Preorder.ne_of_gt ha) (Preorder.ne_of_gt hb)

@[ton_fold] theorem LogScale.log_div {a b : F} (ha : 0 < a) (hb : 0 < b) :
    log (a/b) = log a - log b :=
  S.toAccount.post_div (Preorder.ne_of_gt ha) (Preorder.ne_of_gt hb)

@[ton_fold] theorem LogScale.log_pow {a : F} (ha : 0 < a) (n : Nat) :
    log (a^n) = (n : F) * log a := S.toAccount.post_pow (Preorder.ne_of_gt ha) n

@[ton_law] theorem LogScale.le_of_log_le {a b : F} (ha : 0 < a) (hb : 0 < b)
    (h : log a ≤ log b) : a ≤ b := (S.compare ha hb).mp h

@[ton_law] theorem LogScale.lt_of_log_lt {a b : F} (ha : 0 < a) (hb : 0 < b)
    (h : log a < log b) : a < b := by
  apply LinearOrder.lt_of_not_le
  intro hba
  exact Preorder.not_ge_of_lt h ((S.compare hb ha).mpr hba)

omit S in
@[ton_law] theorem positive_power {a : F} (ha : 0 < a) (n : Nat) : 0 < a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind only
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih ha

omit S in
@[ton_law] theorem positive_quotient {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr hb)

end Kernel.Ledger
