import grh.Scales

/-! Finite integral jets of products of determinant differential operators.
The coefficients of an integral formal series may be supplied on demand.
The Frobenius construction here treats one directed height-one coupling.
`grh.MixedFrames` proves the simultaneous valuation-ring frame bound.
Applying it to the theta series requires the corresponding null-cone integrality theorem. -/
set_option autoImplicit false
namespace RH.GRH.JetDivisibility

open Lean.Grind Kernel.Ledger Kernel.Operators

/-- Column statistics below the rank cutoff, in the order of LiveSum.lean. -/
structure ColumnCounts where
  singles : Nat
  otherColumns : Nat
  otherBoxes : Nat

def columnCounts (N : Nat) (κ : Nat → Nat) (exempt : Bool) : ColumnCounts :=
  let heights := List.range N
  ⟨(heights.map fun h => if h = 1 && !exempt then κ h else 0).sum,
   (heights.map fun h => if h = 1 then 0 else κ h).sum,
   (heights.map fun h => if h = 1 then 0 else h * κ h).sum⟩

/-- The exact rational coupling count of a directed pair of places. -/
def couplingCount (p e : Nat) (a b : ColumnCounts) : Rat :=
  let d := (p : Rat)^e
  min ((a.singles : Rat) / d) (b.otherColumns + b.singles : Nat) +
    (a.otherColumns : Rat) / d + min ((a.otherBoxes : Rat) / d) (b.otherBoxes : Rat)

/-- Frobenius pairing on two height-one rows. -/
def frobeniusPair {I : Type} (points : List I) (d : Nat) (a b : I → Int) : Int :=
  listSum (fun i => (a i)^d * b i) points

theorem frobeniusPair_scale {I : Type} (points : List I) (d : Nat) (a b : I → Int) (s t : Int) :
    frobeniusPair points d (fun i => s * a i) (fun i => t * b i) =
      (s^d * t) * frobeniusPair points d a b := by
  unfold frobeniusPair
  rw [← listSum_scale]
  apply listSum_congr_on
  intro i _
  rw [Int.mul_pow]
  grind only

/-- For two independent height-one rows the cheaper of scaling the source
by u or the target by u^d kills the pairing modulo u^d. The weighted
determinant equals u raised to the exact integer cost d·couplingCount.
The pairing statement includes u = 0. -/
theorem exists_null_coupling_frames {I : Type} (points : List I) (p e a b : Nat)
    (Y Z : I → Int) (u : Int) :
    ∃ s t : Int, u^(p^e) ∣ frobeniusPair points (p^e) (fun i => s * Y i) (fun i => t * Z i) ∧
      s^a * t^b = u^(min a (p^e*b)) := by
  by_cases h : a ≤ p^e*b
  · refine ⟨u, 1, ?_, ?_⟩
    · rw [frobeniusPair_scale, Int.mul_one]
      exact Int.dvd_mul_right ..
    · simp [Nat.min_eq_left h, Int.one_pow, Int.mul_one]
  · refine ⟨1, u^(p^e), ?_, ?_⟩
    · rw [frobeniusPair_scale, Int.one_pow, Int.one_mul]
      exact Int.dvd_mul_right ..
    · simp [Nat.min_eq_right (by omega : p^e*b ≤ a), Int.pow_mul, Int.one_pow, Int.one_mul]

/-- Legendre's sum truncated after the first s prime powers. -/
def legendreSum (p n : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => legendreSum p n s + n / p^(s+1)

theorem legendreSum_step {p : Nat} (hp : 1 < p) (n s : Nat) :
    legendreSum p (n+1) s = legendreSum p n s + min s (padicValNat p (n+1)) := by
  induction s with
  | zero => simp [legendreSum]
  | succ s ih =>
    simp only [legendreSum, ih]
    by_cases h : p^(s+1) ∣ n+1
    · rw [Nat.succ_div_of_dvd h]
      have := (prime_pow_dvd_iff_le_padicValNat hp (Nat.succ_pos _) _).mp h
      simp only [Nat.succ_eq_add_one] at *
      omega
    · rw [Nat.succ_div_of_not_dvd h]
      have := mt (prime_pow_dvd_iff_le_padicValNat hp (Nat.succ_pos _) _).mpr h
      simp only [Nat.succ_eq_add_one] at *
      omega

@[ton_fold] theorem factorial_step (n : Nat) : factorial (n+1) = factorial n * (n+1) := by
  unfold factorial
  rw [List.range_succ, List.map_append, List.prod_append_nat]
  simp

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => rw [factorial_step]; exact Nat.mul_pos ih (Nat.succ_pos _)

/-- Every truncation supplies a valid simultaneous lower bound, prime by prime. -/
theorem legendreSum_le_factorial {p : Nat} (hp : Near.IsPrime p) (n s : Nat) :
    legendreSum p n s ≤ padicValNat p (factorial n) := by
  induction n with
  | zero =>
    have hz : legendreSum p 0 s = 0 := by induction s <;> simp [legendreSum, *]
    omega
  | succ n ih =>
    rw [legendreSum_step hp.1, factorial_step, padicValNat_mul hp (factorial_pos _) (Nat.succ_pos _)]
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- A word in partial derivatives, expanded with its signed multiplicity. -/
abbrev Word := List Nat
abbrev Operator := List (Int × Word)

/-- Leibniz expansion along the first remaining row. Entries name variables,
so repeated entries and repeated differentiations are allowed. -/
def minorTerms (entry : Nat → Nat → Nat) : List Nat → List Nat → Operator
  | [], cols => if cols.isEmpty then [(1, [])] else []
  | i :: rows, cols => cols.zipIdx.flatMap fun (j, k) =>
      (minorTerms entry rows (cols.eraseIdx k)).map fun (c, w) =>
        (if k % 2 = 0 then c else -c, entry i j :: w)

def compose (A B : Operator) : Operator :=
  A.flatMap fun (a, u) => B.map fun (b, v) => (a*b, u ++ v)

/-- The determinant product associated with an ordered family of square minors. -/
def schurOperator (entry : Nat → Nat → Nat) (minors : List (List Nat × List Nat)) : Operator :=
  minors.foldr (fun (rows, cols) B => compose (minorTerms entry rows cols) B) [(1, [])]

/-- Sorted support of a derivative word, carrying the multi-index. -/
def orders (w : Word) : List (Nat × Nat) :=
  (w.mergeSort.eraseDups).map fun i => (i, w.count i)

def multiFactorial (α : List (Nat × Nat)) : Nat :=
  (α.map fun j => factorial j.2).prod

def factorialGain (p levels : Nat) (α : List (Nat × Nat)) : Nat :=
  (α.map fun j => legendreSum p j.2 levels).sum

/-- Action at zero of a constant-coefficient differential operator on a
formal series in ordinary power-series coordinates. -/
def jet (A : Operator) (series : List (Nat × Nat) → Int) : Int :=
  listSum (fun (c, w) => c * (multiFactorial (orders w) : Int) * series (orders w)) A

theorem gain_dvd_multiFactorial (p levels : Nat) (hp : Near.IsPrime p) (α : List (Nat × Nat)) :
    p^(factorialGain p levels α) ∣ multiFactorial α := by
  induction α with
  | nil => simp [factorialGain, multiFactorial]
  | cons j α ih =>
    have h := (prime_pow_dvd_iff_le_padicValNat hp.1 (factorial_pos j.2) _).mpr
      (legendreSum_le_factorial hp j.2 levels)
    simpa [factorialGain, multiFactorial, Nat.pow_add] using Nat.mul_dvd_mul h ih

/-- Valuation gain shared by all the differential words survives arbitrary
signed cancellations, including a zero jet. -/
theorem pow_dvd_jet (p levels E : Nat) (hp : Near.IsPrime p) (A : Operator)
    (series : List (Nat × Nat) → Int)
    (gain : ∀ t ∈ A, E ≤ factorialGain p levels (orders t.2)) :
    ((p^E : Nat) : Int) ∣ jet A series := by
  induction A with
  | nil => exact Int.dvd_zero _
  | cons t A ih =>
    have h := Nat.dvd_trans (Nat.pow_dvd_pow p (gain t (by simp)))
      (gain_dvd_multiFactorial p levels hp (orders t.2))
    have hz : ((p^E : Nat) : Int) ∣ (multiFactorial (orders t.2) : Int) := Int.natCast_dvd_natCast.mpr h
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hz))
      (ih fun s hs => gain s (List.mem_cons_of_mem _ hs))

/-- An all-primes estimate for determinant-product jets of integral series.
E is computable from the exponents in the differential operator alone. -/
theorem norm_schurJet_le (p levels E : Nat) (hp : Near.IsPrime p) (entry : Nat → Nat → Nat)
    (minors : List (List Nat × List Nat)) (series : List (Nat × Nat) → Int)
    (gain : ∀ t ∈ schurOperator entry minors, E ≤ factorialGain p levels (orders t.2)) :
    primeNorm p ((jet (schurOperator entry minors) series : Int) : Rat) ≤ ((p : Rat)^E)⁻¹ := by
  obtain ⟨z, hz⟩ := pow_dvd_jet p levels E hp _ series gain
  rw [hz, Rat.intCast_mul, primeNorm_mul hp]
  have hpval : padicValInt p (p : Int) = 1 := by
    change padicValNat p p = 1
    conv => lhs; arg 2; rw [← Nat.mul_one p]
    rw [padicValNat_mul_self hp.1 (by decide), padicValNat_one]
  have hprime := primeNorm_intCast (p := p) (z := (p : Int)) (by have := hp.1; omega)
  rw [hpval, Nat.pow_one, Rat.intCast_natCast] at hprime
  have hnorm := (padicNorm p hp).norm_int_le_one z
  change primeNorm p (z : Rat) ≤ 1 at hnorm
  have ep (n : Nat) : (p : Rat)⁻¹ ^ n = ((p : Rat)^n)⁻¹ := by
    induction n with
    | zero => simp only [Rat.pow_zero, Field.inv_one]
    | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, ih, Field.inv_mul]
  rw [Rat.intCast_natCast, Rat.natCast_pow, primeNorm_pow hp, hprime, ep]
  simpa using Rat.mul_le_mul_of_nonneg_left hnorm
    (Field.IsOrdered.inv_nonneg_iff.mpr (Rat.pow_nonneg Rat.natCast_nonneg))

/-- Clearing the Frobenius degree identifies the weighted determinant cost
of the height-one frame construction with the upstream rational count. -/
theorem couplingCount_singles {p : Nat} (hp : 0 < p) (e a b : Nat) :
    couplingCount p e ⟨a, 0, 0⟩ ⟨b, 0, 0⟩ * (p : Rat)^e = ((min a (p^e*b) : Nat) : Rat) := by
  let d : Rat := (p : Rat)^e
  have hd : 0 < d := Rat.pow_pos (Rat.natCast_pos.mpr hp)
  have E : (a : Rat) / d ≤ b ↔ a ≤ p^e*b := by
    rw [Kernel.Algebra.rat_div_le_iff hd, Nat.mul_comm (p^e) b]
    dsimp only [d]
    rw [← Rat.natCast_pow, ← Rat.natCast_mul, Rat.natCast_le_natCast]
  change (min ((a : Rat)/d) ((0 + b : Nat) : Rat) + 0/d + min (0/d) 0) * d = _
  have zero : (0 : Rat)/d = 0 := by rw [Field.div_eq_mul_inv, Rat.zero_mul]
  simp only [Nat.zero_add, zero, Rat.min_def, ite_self, Rat.add_zero]
  by_cases h : a ≤ p^e*b
  · rw [ite_eq_left (E.mpr h), Nat.min_eq_left h, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  · rw [ite_eq_right (mt E.mp h), Nat.min_eq_right (by omega : p^e*b ≤ a),
      Rat.natCast_mul, Rat.natCast_pow, Rat.mul_comm]

/-- Digit-sum loss through level s. Summing the remainders of successive
base-p divisions costs at most (p−1)s. -/
theorem legendre_digit_bound {p : Nat} (hp : 1 < p) (n s : Nat) :
    n ≤ (p-1)*(legendreSum p n s + s) + n / p^s := by
  induction s with
  | zero => simp [legendreSum]
  | succ s ih =>
    let q := n / p^s
    have rem := Nat.mod_lt q (by omega : 0 < p)
    have hsplit := Nat.div_add_mod q p
    have down : n / p^(s+1) = q/p := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have he : (p-1)*(legendreSum p n (s+1) + (s+1)) + n / p^(s+1) =
        (p-1)*(legendreSum p n s + s) + ((p-1)+1)*(q/p) + (p-1) := by
      rw [legendreSum, down]
      grind only
    rw [he, show p-1+1 = p by omega]
    change n ≤ (p-1)*(legendreSum p n s + s) + q at ih
    omega

/-- Summing the digit loss over the occupied coordinates yields the
multivariable factorial allowance used by the prime-by-prime jet bound. -/
theorem order_bound {p : Nat} (hp : 1 < p) (s : Nat) (α : List (Nat × Nat))
    (small : ∀ j ∈ α, j.2 < p^s) :
    (α.map Prod.snd).sum ≤ (p-1)*(factorialGain p s α + α.length*s) := by
  induction α with
  | nil => simp [factorialGain]
  | cons j js ih =>
    have hj := legendre_digit_bound hp j.2 s
    rw [Nat.div_eq_of_lt (small j (by simp)), Nat.add_zero] at hj
    have rest := ih (fun t ht => small t (List.mem_cons_of_mem _ ht))
    change j.2 + (js.map Prod.snd).sum ≤
      (p-1)*((legendreSum p j.2 s + factorialGain p s js) + (js.length+1)*s)
    have h := Nat.add_le_add hj rest
    grind only

/-- A homogeneous product of minor derivatives of degree B, with at most v
occupied coordinates per term and exponents below p^s, gains at least
⌊B/(p−1)⌋ − vs powers of p for every integral coefficient series. -/
theorem norm_schurJet_of_degree (p s B v : Nat) (hp : Near.IsPrime p) (entry : Nat → Nat → Nat)
    (minors : List (List Nat × List Nat)) (series : List (Nat × Nat) → Int)
    (shape : ∀ t ∈ schurOperator entry minors,
      ((orders t.2).map Prod.snd).sum = B ∧ (orders t.2).length ≤ v ∧
      ∀ j ∈ orders t.2, j.2 < p^s) :
    primeNorm p ((jet (schurOperator entry minors) series : Int) : Rat) ≤
      ((p : Rat)^(B/(p-1) - v*s))⁻¹ := by
  apply norm_schurJet_le p s _ hp
  intro t ht
  obtain ⟨degree, size, digits⟩ := shape t ht
  have h := order_bound hp.1 s _ digits
  rw [degree] at h
  have := Nat.div_le_of_le_mul h
  have := Nat.mul_le_mul_right s size
  omega

/-- A determinant entry of order two differentiates along the two diagonals
with opposite signs. This closed test exercises expansion and factorials. -/
theorem two_by_two_plane : jet (schurOperator (fun i j => 2*i+j) [([0,1], [0,1])])
    (fun α => if α = [(0,1),(3,1)] then 7 else 2) = 5 := by cbv

end RH.GRH.JetDivisibility
