import Mathlib

/-!
# FTN: the shared definition of N

This is the authoritative theory, moved from GRH/093. The namespace `N` is
retained so existing proofs use the same declarations. Mathematics imports
Mathlib as its foundation; no new axioms or admitted proofs are introduced.

`Isomorphism` is the current transition rule. The clock, births, spin and
walk below define its state. Benchmark claims belong under `math/`.
The executable readings at the end are proved equal to these definitions.
-/

namespace N

open Finset ArithmeticFunction Real

/-! The class arrow (078): keep a finite set S of centers. A tick's arrow is the product over the
centers in S of the local arrow: +1 away, −1 home once, 0 home twice deep. -/

/-- The local arrow of center `p` at tick `n`. -/
def localArrow (p n : ℕ) : ℤ :=
  if p ^ 2 ∣ n then 0 else if p ∣ n then -1 else 1

/-- The class arrow of a tick, over the centers born so far. -/
def classArrow (S : Finset ℕ) (n : ℕ) : ℤ := ∏ p ∈ S, localArrow p n

/-- The tally (the walk) of class arrows up to reach `N`. -/
def tally (S : Finset ℕ) (N : ℕ) : ℤ := ∑ n ∈ Icc 1 N, classArrow S n

theorem localArrow_eq (p n : ℕ) :
    localArrow p n = 1 - 2 * (if p ∣ n then 1 else 0) + (if p ^ 2 ∣ n then 1 else 0) := by
  unfold localArrow
  by_cases h2 : p ^ 2 ∣ n
  · have h1 : p ∣ n := (dvd_pow_self p two_ne_zero).trans h2
    simp [h2, h1]
  · by_cases h1 : p ∣ n <;> simp [h2, h1]

/-- Adding a center multiplies each tick's arrow by the new local arrow. -/
theorem classArrow_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) (n : ℕ) :
    classArrow (insert p S) n = localArrow p n * classArrow S n := by
  unfold classArrow
  rw [Finset.prod_insert hp]

/-- Counting the multiples of `p` up to `N` is the tally at reach `N / p`:
`∑_{n ≤ N, p | n} f(n) = ∑_{m ≤ N/p} f(p m)`. -/
theorem sum_multiples (f : ℕ → ℤ) {p : ℕ} (hp : 0 < p) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (if p ∣ n then f n else 0) = ∑ m ∈ Icc 1 (N / p), f (p * m) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun n => n / p) (fun m => p * m)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨h1, h2⟩, hd⟩ := hn
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp, Nat.div_le_div_right h2⟩
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    obtain ⟨h1, h2⟩ := hm
    refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right p m⟩
    calc p * m ≤ p * (N / p) := Nat.mul_le_mul_left p h2
      _ ≤ N := Nat.mul_div_le N p
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro m hm
    exact Nat.mul_div_cancel_left m hp
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    rw [Nat.mul_div_cancel' hn.2]

/-- An old center's arrow does not see a new coprime factor: for `p ∉ S` with every center in `S`
prime and different from `p`, `classArrow S (p * m) = classArrow S m`. -/
theorem classArrow_mul_new {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ S) (m : ℕ) : classArrow S (p * m) = classArrow S m := by
  unfold classArrow
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqp : q.Prime := hS q hq
  have hne : q ≠ p := fun h => hpS (h ▸ hq)
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hqp hp).mpr hne
  unfold localArrow
  have h1 : q ∣ p * m ↔ q ∣ m := by
    constructor
    · intro h; exact hcop.dvd_of_dvd_mul_left h
    · intro h; exact h.mul_left p
  have h2 : q ^ 2 ∣ p * m ↔ q ^ 2 ∣ m := by
    constructor
    · intro h; exact (Nat.Coprime.pow_left 2 hcop).dvd_of_dvd_mul_left h
    · intro h; exact h.mul_left p
  simp only [h1, h2]

/-- **078's birth-update identity.** Adding a new center `p` to the centers `S`:
`G_{S∪{p}}(N) = G_S(N) − 2·G_S(⌊N/p⌋) + G_S(⌊N/p²⌋)`.
Every birth is a bust of size `2·G_S(N/p)` (its first homecomings) and a rebirth of size
`G_S(N/p²)` (its deaths). -/
theorem birth_update {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S)
    (N : ℕ) :
    tally (insert p S) N = tally S N - 2 * tally S (N / p) + tally S (N / p ^ 2) := by
  unfold tally
  have hp0 : 0 < p := hp.pos
  have hp20 : 0 < p ^ 2 := by positivity
  simp_rw [classArrow_insert hpS, localArrow_eq]
  have expand : ∀ n, (1 - 2 * (if p ∣ n then (1:ℤ) else 0) + (if p ^ 2 ∣ n then 1 else 0)) * classArrow S n
      = classArrow S n - 2 * (if p ∣ n then classArrow S n else 0) + (if p ^ 2 ∣ n then classArrow S n else 0) := by
    intro n
    by_cases h1 : p ∣ n <;> by_cases h2 : p ^ 2 ∣ n <;> simp [h1, h2] <;> ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_multiples (classArrow S) hp0, sum_multiples (classArrow S) hp20]
  have e1 : ∑ m ∈ Icc 1 (N / p), classArrow S (p * m) = ∑ m ∈ Icc 1 (N / p), classArrow S m :=
    Finset.sum_congr rfl fun m _ => classArrow_mul_new hS hp hpS m
  have e2 : ∑ m ∈ Icc 1 (N / p ^ 2), classArrow S (p ^ 2 * m)
      = ∑ m ∈ Icc 1 (N / p ^ 2), classArrow S m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_two, mul_assoc, classArrow_mul_new hS hp hpS, classArrow_mul_new hS hp hpS]
  rw [e1, e2]

/-- The centers born by tick `t`: the births (primes) up to and including `t`. A birth comes home
at its own birth tick, so the newborn counts. -/
def bornBy (t : ℕ) : Finset ℕ := (Finset.range (t + 1)).filter Nat.Prime

theorem mem_bornBy {t p : ℕ} : p ∈ bornBy t ↔ p ≤ t ∧ p.Prime := by
  simp [bornBy]

/-- Centers that never come home at `n` contribute +1, so only `n`'s own prime factors matter. -/
theorem classArrow_eq_prod_primeFactors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : n ≠ 0)
    (hsub : n.primeFactors ⊆ S) :
    classArrow S n = ∏ p ∈ n.primeFactors, localArrow p n := by
  unfold classArrow
  rw [← Finset.prod_subset hsub]
  intro p hpS hpn
  have hp := hS p hpS
  have hnd : ¬ p ∣ n := fun h => hpn (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)
  have hnd2 : ¬ p ^ 2 ∣ n := fun h => hnd ((dvd_pow_self p two_ne_zero).trans h)
  simp [localArrow, hnd, hnd2]

/-- On its own prime factors, the local arrow is −1 when the factor is simple and 0 when repeated. -/
theorem localArrow_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    localArrow p n = if p ^ 2 ∣ n then 0 else -1 := by
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  unfold localArrow
  split_ifs <;> simp_all

/-- **The gears read μ.** At every tick `t ≥ 1`, the class arrow over the centers born by `t` is
the Möbius arrow of `t`. -/
theorem classArrow_bornBy (t : ℕ) (ht : 1 ≤ t) : classArrow (bornBy t) t = moebius t := by
  have hS : ∀ p ∈ bornBy t, p.Prime := fun p hp => (mem_bornBy.mp hp).2
  have hsub : t.primeFactors ⊆ bornBy t := by
    intro p hp
    obtain ⟨hpp, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact mem_bornBy.mpr ⟨Nat.le_of_dvd (by omega) hdvd, hpp⟩
  rw [classArrow_eq_prod_primeFactors hS (by omega) hsub]
  by_cases hsq : Squarefree t
  · -- every factor simple: the product is (−1)^(number of distinct factors), which is μ
    rw [moebius_apply_of_squarefree hsq]
    have hall : ∀ p ∈ t.primeFactors, localArrow p t = -1 := by
      intro p hp
      rw [localArrow_of_mem_primeFactors hp]
      have hpp := (Nat.mem_primeFactors.mp hp).1
      have : ¬ p ^ 2 ∣ t := fun h => by
        have hu := hsq p (by rw [pow_two] at h; exact h)
        exact hpp.ne_one (Nat.isUnit_iff.mp hu)
      simp [this]
    rw [Finset.prod_congr rfl hall, Finset.prod_const]
    congr 1
    have h0 : t ≠ 0 := by omega
    have hω : ArithmeticFunction.cardDistinctFactors t = t.primeFactors.card := by
      rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
    rw [← hω]
    exact (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree h0).mpr hsq
  · -- a repeated factor: that gear is home deep, its arrow is 0, so the product is 0, as is μ
    rw [moebius_eq_zero_of_not_squarefree hsq]
    obtain ⟨p, hpp, hp2⟩ : ∃ p, p.Prime ∧ p ^ 2 ∣ t := by
      rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push_neg at hsq
      obtain ⟨p, hpp, hp2⟩ := hsq
      exact ⟨p, hpp, by rw [pow_two]; exact hp2⟩
    have hmem : p ∈ t.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpp, (dvd_pow_self p two_ne_zero).trans hp2, by omega⟩
    apply Finset.prod_eq_zero hmem
    rw [localArrow_of_mem_primeFactors hmem]
    simp [hp2]


/-- **The birth shock.** At a birth tick (a prime), the spin is exactly −1: the newborn gear is
home once, every older gear is away. -/
theorem classArrow_at_birth {p : ℕ} (hp : p.Prime) : classArrow (bornBy p) p = -1 := by
  have hS : ∀ q ∈ bornBy p, q.Prime := fun q hq => (mem_bornBy.mp hq).2
  have hsub : p.primeFactors ⊆ bornBy p := by
    intro q hq
    obtain ⟨hqp, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
    exact mem_bornBy.mpr ⟨Nat.le_of_dvd hp.pos hdvd, hqp⟩
  rw [classArrow_eq_prod_primeFactors hS hp.ne_zero hsub, Nat.Prime.primeFactors hp,
    Finset.prod_singleton]
  have h1 : p ∣ p := dvd_refl p
  have h2 : ¬ p ^ 2 ∣ p := by
    intro h
    have := Nat.le_of_dvd hp.pos h
    nlinarith [hp.two_le]
  simp [localArrow, h2]

/-- **The walk splits into births and composites.** Up to reach `N`, the births contribute exactly
`−π(N)` (one shock of size 2 below the +1 baseline each), and the composites the rest. -/
theorem walk_split (N : ℕ) :
    ∑ n ∈ Icc 1 N, classArrow (bornBy n) n
      = ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), classArrow (bornBy n) n
        - ((Icc 1 N).filter Nat.Prime).card := by
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime]
  have hb : ∑ n ∈ (Icc 1 N).filter Nat.Prime, classArrow (bornBy n) n
      = -(((Icc 1 N).filter Nat.Prime).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun n hn => classArrow_at_birth (Finset.mem_filter.mp hn).2)]
    simp
  rw [hb]; ring

/-! ## Time

Time is the turn. A ball of period `p` at time `t` is the point `e^(iτ·t/p)` of the unit circle, where
`τ = 2π` is one whole turn. Time is real and no ball ever leaves its circle; a reading happens when a
turn closes. Births, arrows and spins below are read off these turns alone: no prime, no divisor and
no power is assumed. The theorems then show that they are the arithmetic above. -/

/-- One whole turn. -/
noncomputable def τ : ℝ := 2 * π

/-- Ball `p` at time `t`: `e^(iτ·t/p)`. The exponent `t/p` is the ball's own time, counted in laps. -/
noncomputable def ball (p : ℕ) (t : ℝ) : ℂ := Complex.exp (Complex.I * τ * t / p)

/-- A ball never leaves the unit circle: nothing grows, it only turns. -/
theorem norm_ball (p : ℕ) (t : ℝ) : ‖ball p t‖ = 1 := by
  unfold ball
  have h : Complex.I * τ * t / p = ((τ * t / p : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Times add, turns compose. -/
theorem ball_add (p : ℕ) (s t : ℝ) : ball p (s + t) = ball p s * ball p t := by
  unfold ball
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Half a turn points backwards: `e^(iπ) = −1`. -/
theorem half_turn : ball 1 (1 / 2) = -1 := by
  unfold ball τ
  rw [← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- The turn closes exactly at whole numbers of laps. -/
theorem ball_eq_one_iff {p : ℕ} (hp : 0 < p) (t : ℝ) : ball p t = 1 ↔ ∃ k : ℤ, t = p * k := by
  unfold ball τ
  rw [Complex.exp_eq_one_iff]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : Complex.I * ((2 * π : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne')
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [div_eq_iff hp'] at hk
    have h : (t : ℂ) = p * k := by
      apply mul_left_cancel₀ hc
      rw [hk]
      push_cast
      ring
    exact_mod_cast h
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [div_eq_iff hp']
    push_cast
    ring

/-- Home: the ball's turn has closed. -/
def Home (p : ℕ) (t : ℝ) : Prop := ball p t = 1

/-- **A tick is ball 1 home.** Ball 1 has period 1, so its own time is time itself, and the times at
which it is home are the whole numbers. The roll is continuous; only the reading is discrete. -/
theorem tick_iff (t : ℝ) : Home 1 t ↔ ∃ k : ℤ, t = k := by
  unfold Home
  rw [ball_eq_one_iff one_pos]
  simp

/-- **Home is the reading.** At a tick, a ball is home exactly when its period divides the tick. -/
theorem home_iff {p : ℕ} (hp : 0 < p) (t : ℕ) : Home p t ↔ p ∣ t := by
  unfold Home
  rw [ball_eq_one_iff hp]
  constructor
  · rintro ⟨k, hk⟩
    have h : (t : ℤ) = p * k := by exact_mod_cast hk
    exact Int.natCast_dvd_natCast.mp ⟨k, h⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

/-- **A lap count is a time.** At tick `t` ball `p` has done `t/p` laps, and it runs in that time too.
It is home there exactly when its period divides the tick twice: this is where `p²` comes from. -/
theorem home_lap_iff {p : ℕ} (hp : 0 < p) (t : ℕ) : Home p ((t : ℝ) / p) ↔ p ^ 2 ∣ t := by
  unfold Home
  rw [ball_eq_one_iff hp]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · rintro ⟨k, hk⟩
    rw [div_eq_iff hp'] at hk
    have h : (t : ℤ) = (p ^ 2 : ℕ) * k := by
      have h' : (t : ℝ) = ((p ^ 2 : ℕ) : ℝ) * k := by rw [hk]; push_cast; ring
      exact_mod_cast h'
    exact Int.natCast_dvd_natCast.mp ⟨k, h⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [div_eq_iff hp']
    push_cast
    ring

open Classical in
/-- The arrow ball `p` carries at time `t`: `+1` away, `−1` home, `0` home at its own lap count too. -/
noncomputable def arrow (p : ℕ) (t : ℝ) : ℤ :=
  if Home p t then (if Home p (t / p) then 0 else -1) else 1

/-- At a tick, the arrow read off the turn is the local arrow of the arithmetic. -/
theorem arrow_eq_localArrow {p : ℕ} (hp : 0 < p) (t : ℕ) : arrow p t = localArrow p t := by
  unfold arrow localArrow
  simp only [home_iff hp, home_lap_iff hp]
  by_cases h2 : p ^ 2 ∣ t
  · have h1 : p ∣ t := (dvd_pow_self p two_ne_zero).trans h2
    simp [h1, h2]
  · by_cases h1 : p ∣ t <;> simp [h1, h2]

open Classical in
/-- The balls born by tick `t`. Nothing is born at ticks 0 and 1 (ball 1 is time's own clock, not a
birth). At a later tick, if some ball is home nothing is born; if no ball is home, a ball is born
with that tick as its period. -/
noncomputable def births : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => ∅
  | (t + 2) =>
    if ∃ b ∈ births (t + 1), Home b ((t + 2 : ℕ) : ℝ) then births (t + 1)
    else insert (t + 2) (births (t + 1))

/-- **Births are the primes.** The balls the turns give birth to, by any tick, are exactly the
primes up to it. -/
theorem births_eq_bornBy : ∀ t : ℕ, births t = bornBy t
  | 0 => by
    ext p
    simp only [births, mem_bornBy, Finset.notMem_empty, false_iff, not_and]
    intro h hp
    exact hp.ne_zero (by omega)
  | 1 => by
    ext p
    simp only [births, mem_bornBy, Finset.notMem_empty, false_iff, not_and]
    intro h hp
    have := hp.two_le
    omega
  | (t + 2) => by
    have ih := births_eq_bornBy (t + 1)
    have hstep : bornBy (t + 2)
        = if (t + 2).Prime then insert (t + 2) (bornBy (t + 1)) else bornBy (t + 1) := by
      unfold bornBy
      rw [Finset.range_add_one (n := t + 2), Finset.filter_insert]
    have hhome : (∃ b ∈ births (t + 1), Home b ((t + 2 : ℕ) : ℝ)) ↔ ¬ (t + 2).Prime := by
      rw [ih]
      constructor
      · rintro ⟨b, hb, hh⟩ hprime
        obtain ⟨hle, hbp⟩ := mem_bornBy.mp hb
        rcases (Nat.dvd_prime hprime).mp ((home_iff hbp.pos _).mp hh) with h | h
        · exact hbp.ne_one h
        · omega
      · intro hnp
        have hlt := (Nat.not_prime_iff_minFac_lt (show 2 ≤ t + 2 by omega)).mp hnp
        have hmp := Nat.minFac_prime (show t + 2 ≠ 1 by omega)
        exact ⟨(t + 2).minFac, mem_bornBy.mpr ⟨by omega, hmp⟩,
          (home_iff hmp.pos _).mpr (Nat.minFac_dvd _)⟩
    rw [births, hstep]
    by_cases hp : (t + 2).Prime
    · simp only [hhome, hp, not_true_eq_false, ↓reduceIte]
      rw [ih]
    · simp only [hhome, hp, not_false_eq_true, ↓reduceIte]
      rw [ih]

theorem mem_births {t p : ℕ} : p ∈ births t ↔ p ≤ t ∧ p.Prime := by
  rw [births_eq_bornBy, mem_bornBy]

/-- The spin of a tick: the product of the arrows of the balls born by it. -/
noncomputable def spin (t : ℕ) : ℤ := ∏ b ∈ births t, arrow b t

theorem spin_eq_classArrow (t : ℕ) : spin t = classArrow (bornBy t) t := by
  unfold spin classArrow
  rw [births_eq_bornBy]
  exact Finset.prod_congr rfl fun b hb => arrow_eq_localArrow (mem_bornBy.mp hb).2.pos t

/-- **The turns read μ.** At every tick `t ≥ 1`, the spin is the Möbius arrow of `t`. -/
theorem spin_eq_moebius (t : ℕ) (ht : 1 ≤ t) : spin t = moebius t := by
  rw [spin_eq_classArrow, classArrow_bornBy t ht]

/-! ## The product

Time adds: each tick is one more turn of ball 1. The product composes: a tick at which exactly one ball
is home multiplies the product by that ball. The exponential is the translation between the two: the
product's logarithm is the sum of `log p` over those ticks, the weighted count of the births. -/

open Classical in
/-- The balls home at tick `t`, among those born by it. -/
noncomputable def homeBalls (t : ℕ) : Finset ℕ := (births t).filter (fun b => Home b (t : ℝ))

open Classical in
/-- The balls home at a tick are the primes that divide it. -/
theorem homeBalls_eq (t : ℕ) : homeBalls t = t.primeFactors := by
  ext p
  unfold homeBalls
  rw [Finset.mem_filter, mem_births, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hle, hp⟩, hh⟩
    exact ⟨hp, (home_iff hp.pos t).mp hh, by have := hp.two_le; omega⟩
  · rintro ⟨hp, hd, h0⟩
    exact ⟨⟨Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd, hp⟩, (home_iff hp.pos t).mpr hd⟩

/-- What a tick multiplies the product by: the ball, when exactly one ball is home; otherwise 1. -/
noncomputable def lift (t : ℕ) : ℕ := if (homeBalls t).card = 1 then ∏ b ∈ homeBalls t, b else 1

theorem lift_pos (t : ℕ) : 0 < lift t := by
  unfold lift
  split_ifs
  · exact Finset.prod_pos fun b hb => by
      rw [homeBalls_eq] at hb; exact (Nat.prime_of_mem_primeFactors hb).pos
  · exact one_pos

/-- **Composition into addition.** The logarithm of a tick's lift is its weight in the count of the
births: `log p` at a power of `p`, and 0 elsewhere (von Mangoldt's Λ). -/
theorem log_lift (t : ℕ) : Real.log (lift t) = Λ t := by
  unfold lift
  rw [homeBalls_eq, vonMangoldt_apply]
  by_cases h : IsPrimePow t
  · have hc := isPrimePow_iff_card_primeFactors_eq_one.mp h
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hmem : t.minFac ∈ t.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h.ne_one, Nat.minFac_dvd t, h.ne_zero⟩
    rw [hp, Finset.mem_singleton] at hmem
    rw [if_pos hc, if_pos h, hp, Finset.prod_singleton, hmem]
  · have hc : ¬ t.primeFactors.card = 1 := fun hc => h (isPrimePow_iff_card_primeFactors_eq_one.mpr hc)
    rw [if_neg hc, if_neg h]; simp

/-- The product at time `t`: every lift so far, composed. -/
noncomputable def product (t : ℕ) : ℕ := ∏ n ∈ Icc 1 t, lift n

theorem product_pos (t : ℕ) : 0 < product t := Finset.prod_pos fun n _ => lift_pos n

/-- **The exponential is the translation.** The product's logarithm is the weighted count of the
births (Chebyshev's ψ): `product t = e^ψ(t)`. -/
theorem log_product (t : ℕ) : Real.log (product t) = Chebyshev.psi t := by
  unfold product Chebyshev.psi
  rw [Nat.floor_natCast, Nat.cast_prod, Real.log_prod (fun n _ => by exact_mod_cast (lift_pos n).ne')]
  exact Finset.sum_congr (by ext n; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega) fun n _ => log_lift n

/-- **The law, as a product.** Time adds and the product composes: for every θ > 1/2, the product at
time `t` stays between `e^(t − C·t^θ)` and `e^(t + C·t^θ)`. -/
def ProductLaw : Prop := ∀ θ : ℝ, 1 / 2 < θ → ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
    Real.exp (t - C * (t : ℝ) ^ θ) ≤ product t ∧ (product t : ℝ) ≤ Real.exp (t + C * (t : ℝ) ^ θ)

/-- The product within `e^(t ± a)` is the weighted count within `t ± a`. -/
theorem product_bounds_iff (t : ℕ) (a : ℝ) :
    (Real.exp (t - a) ≤ product t ∧ (product t : ℝ) ≤ Real.exp (t + a)) ↔ |Chebyshev.psi t - t| ≤ a := by
  have hpos : (0 : ℝ) < product t := by exact_mod_cast product_pos t
  rw [← Real.le_log_iff_exp_le hpos, ← Real.log_le_iff_le_exp hpos, log_product, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## The log clock

The balls turn in `t`. The product is read against its trend `e^t`, and its swings turn on another
clock: `u = log t`, so `t = e^u`. Carried to that clock in units of the root (the root of `e^u` is
`e^(u/2)`), the product's drift is the wobble. The law says no spin of the wobble grows: against any
decay `e^(−εu)`, `ε > 0`, its energy is finite. -/

/-- The drift: the product against its trend `e^t`, read on the additive side. -/
noncomputable def drift (t : ℝ) : ℝ := Real.log (product ⌊t⌋₊) - t

/-- The drift is the weighted count of the births against the trend `t` (Chebyshev's ψ(t) − t). -/
theorem drift_eq (t : ℝ) : drift t = Chebyshev.psi t - t := by
  unfold drift; rw [log_product, ← Chebyshev.psi_eq_psi_coe_floor]

/-- The wobble: the drift on the log clock (time `e^u`), in units of the root `e^(u/2)`. -/
noncomputable def wobble (u : ℝ) : ℝ := drift (Real.exp u) / Real.exp (u / 2)

/-- The wobble's energy against the decay `e^(−εu)` is finite. -/
def WobbleAt (ε : ℝ) : Prop :=
  MeasureTheory.IntegrableOn (fun u : ℝ => wobble u ^ 2 * Real.exp (-2 * ε * u)) (Set.Ioi 0)

/-- **The law, on the log clock.** No spin of the wobble grows: its energy is finite against every
decay `e^(−εu)`, `ε > 0`. -/
def SpinLaw : Prop := ∀ ε : ℝ, 0 < ε → WobbleAt ε

/-! ## The walk on the log clock

The walk is the running sum of the spins: +1, −1 and 0, one per tick. Carried to the log clock
(time `e^u`) in units of the root `e^(u/2)`, it is the sway. The law says no spin of the sway grows:
against any decay `e^(−εu)`, `ε > 0`, its energy is finite. -/

/-- The walk: the running sum of the spins. -/
noncomputable def walk (t : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 t, spin n

/-- The walk is the walk of μ (Mertens' function). -/
theorem walk_eq_moebius (t : ℕ) : walk t = ∑ n ∈ Finset.Icc 1 t, ArithmeticFunction.moebius n :=
  Finset.sum_congr rfl fun n hn => spin_eq_moebius n (Finset.mem_Icc.mp hn).1

/-- The sway: the walk on the log clock (time `e^u`), in units of the root `e^(u/2)`. -/
noncomputable def sway (u : ℝ) : ℝ := (walk ⌊Real.exp u⌋₊ : ℝ) / Real.exp (u / 2)

/-- The sway's energy against the decay `e^(−εu)` is finite. -/
def SwayAt (ε : ℝ) : Prop :=
  MeasureTheory.IntegrableOn (fun u : ℝ => sway u ^ 2 * Real.exp (-2 * ε * u)) (Set.Ioi 0)

/-- **The law, on the spins.** No spin of the sway grows: its energy is finite against every decay
`e^(−εu)`, `ε > 0`. -/
def WalkLaw : Prop := ∀ ε : ℝ, 0 < ε → SwayAt ε

/-! ## Experimental force-driven Isomorphism

This isolated worktree tests two completions of the old spin-force specification.
The canonical arithmetic above remains a reference, not an input to this update.
The dipole field and translational force come from ToE's arrow potential. The
motion law, units, time stepping and numerical return tolerance are explicit
choices; this is not an adopted physical law or a proof about continuous motion.
-/
namespace Isomorphism

structure Vec where
  x : Float := 0
  y : Float := 0
  z : Float := 0
  deriving Inhabited, Repr

namespace Vec

def zero : Vec := ⟨0, 0, 0⟩
def red : Vec := ⟨1, 0, 0⟩
def green : Vec := ⟨0, 1, 0⟩
def add (a b : Vec) : Vec := ⟨a.x+b.x, a.y+b.y, a.z+b.z⟩
def sub (a b : Vec) : Vec := ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩
def scale (k : Float) (a : Vec) : Vec := ⟨k*a.x, k*a.y, k*a.z⟩
def dot (a b : Vec) : Float := a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩
def norm (a : Vec) : Float := Float.sqrt (dot a a)
def finite (a : Vec) : Bool :=
  !(a.x.isNaN || a.y.isNaN || a.z.isNaN || a.x.isInf || a.y.isInf || a.z.isInf)
end Vec

inductive Motion where
  /-- Unit-spin rolling, matching the old compass/rolling wording. -/
  | rolling
  /-- Unit-mass dipole translation as well as spin precession. -/
  | inertial
  deriving Inhabited, Repr, BEq

structure Config where
  motion : Motion := .rolling
  kappa : Float := 1
  gamma : Float := 1
  speed : Float := 1
  substeps : Nat := 256
  /-- Every center within this multiple of the present time contributes. -/
  reachScale : Float := 1
  /-- Abort near a singularity; never soften the force silently. -/
  collisionEps : Float := 1e-12
  /-- Numerical diagnostic only: this is not an exact home predicate. -/
  homeTolerance : Float := 1e-8
  deriving Inhabited, Repr

structure Body where
  label : Nat
  pos : Vec
  spin : Vec
  velocity : Vec
  /-- Count sampled home events, including birth; no divisibility oracle. -/
  returns : Nat := 1
  home : Bool := true
  deriving Inhabited, Repr

structure State where
  tick : Nat := 0
  bodies : Array Body := #[]
  /-- Geometric direction convention from 093, carried separately from evolved spins. -/
  lastBirthDirection : Vec := Vec.red
  homes : Array Nat := #[]
  born : Bool := false
  spin : Int := 1
  accumulated : Int := 0
  deriving Inhabited, Repr

def empty : State := {}

/-- Full-population dipole field and translational force. The source potential is
κ[si·sj - 3(si·n)(sj·n)]/r³. All fields use the same old state. -/
def fields (cfg : Config) (time : Float) (bodies : Array Body) (i : Body) :
    Except String (Vec × Vec) := do
  let mut field := Vec.zero
  let mut force := Vec.zero
  for j in bodies do
    if j.label != i.label then
      let separation := Vec.sub i.pos j.pos
      let r := separation.norm
      if r.isNaN || r.isInf then
        throw s!"non-finite separation at time {time} between {i.label} and {j.label}"
      if r ≤ cfg.collisionEps then
        throw s!"singular collision at time {time} between {i.label} and {j.label}: r={r}"
      if r ≤ cfg.reachScale * time then
        let n := Vec.scale (1/r) separation
        let a := Vec.dot i.spin n
        let b := Vec.dot j.spin n
        let ab := Vec.dot i.spin j.spin
        let r3 := r*r*r
        field := Vec.add field (Vec.scale (cfg.kappa/r3)
          (Vec.sub (Vec.scale (3*b) n) j.spin))
        force := Vec.add force (Vec.scale (3*cfg.kappa/(r3*r))
          (Vec.add (Vec.scale (ab-5*a*b) n)
            (Vec.add (Vec.scale a j.spin) (Vec.scale b i.spin))))
  return (field, force)

/-- Exact frozen-field rotation and integrated unit-speed rolling arc.
The axis is -γB, so the derivative convention is s' = γ(s × B).
No clock label or imposed 2π/p frequency enters. -/
def rotateAndRoll (s field : Vec) (gamma dt : Float) : Vec × Vec :=
  let omega := Vec.scale (-gamma) field
  let w := omega.norm
  if w == 0 then (s, Vec.scale dt s) else
    let axis := Vec.scale (1/w) omega
    let par := Vec.scale (Vec.dot axis s) axis
    let perp := Vec.sub s par
    let cp := Vec.cross axis perp
    let angle := w*dt
    let sn := Float.sin angle
    let co := Float.cos angle
    let next := Vec.add par (Vec.add (Vec.scale co perp) (Vec.scale sn cp))
    -- Stable 1-cos(angle), including small nonzero fields.
    let halfSin := Float.sin (angle/2)
    let arc := Vec.add (Vec.scale dt par)
      (Vec.add (Vec.scale (sn/w) perp) (Vec.scale (2*halfSin*halfSin/w) cp))
    (next, arc)

/-- One synchronous substep. Inertial mode uses constant-acceleration position
and explicit velocity updates; rolling mode integrates the frozen rotation arc.
Neither numerical method is claimed to preserve the full-system energy. -/
def substep (cfg : Config) (time dt : Float) (bodies : Array Body) :
    Except String (Array Body) := do
  let mut out := #[]
  for i in bodies do
    let (field, force) ← fields cfg time bodies i
    let (nextSpin, arc) := rotateAndRoll i.spin field cfg.gamma dt
    let (nextPos, nextVelocity) := match cfg.motion with
      | .rolling =>
        (Vec.add i.pos (Vec.scale cfg.speed arc), Vec.scale cfg.speed nextSpin)
      | .inertial =>
        (Vec.add i.pos (Vec.add (Vec.scale dt i.velocity)
          (Vec.scale (dt*dt/2) force)), Vec.add i.velocity (Vec.scale dt force))
    if !(nextSpin.finite && nextPos.finite && nextVelocity.finite) then
      throw s!"non-finite update at time {time}, center {i.label}"
    out := out.push { i with spin := nextSpin, pos := nextPos, velocity := nextVelocity }
  return out

/-- Sampled home readings. Deep home is tested by the actual accumulated
return count, not by divisibility of the global tick. This continuation of the
old depth reading is an explicit experimental choice. -/
def bodyArrow (b : Body) : Int :=
  if b.label == 1 || !b.home then 1
  else if b.returns % b.label == 0 then 0 else -1

/-- The actual candidate inference step: force → movement → home events → birth.
The numerical home test excludes time's reference center 1 from the birth veto,
as the original clock birth rule does. All centers, including 1, exert force. -/
def evolve (cfg : Config) (state : State) : Except String State := do
  if cfg.substeps == 0 then throw "substeps must be positive"
  if cfg.homeTolerance < 0 || cfg.collisionEps < 0 then
    throw "tolerances must be nonnegative"
  let tick := state.tick+1
  if state.tick == 0 then
    let seed : Body := ⟨1, Vec.zero, Vec.red, Vec.scale cfg.speed Vec.red, 1, true⟩
    return { tick := 1, bodies := #[seed], accumulated := 1 }
  let dt := 1/cfg.substeps.toFloat
  let mut bodies := state.bodies
  for k in [:cfg.substeps] do
    let time := state.tick.toFloat+k.toFloat*dt
    bodies ← substep cfg time dt bodies
  let mut homes := #[]
  bodies := bodies.map fun b =>
    let isHome := b.pos.norm ≤ cfg.homeTolerance
    { b with home := isHome, returns := b.returns + if isHome then 1 else 0 }
  for b in bodies do
    if b.label != 1 && b.home then homes := homes.push b.label
  let born := homes.isEmpty
  let mut direction := state.lastBirthDirection
  if born then
    direction := Vec.cross Vec.green direction
    bodies := bodies.push ⟨tick, Vec.zero, direction, Vec.scale cfg.speed direction, 1, true⟩
    homes := homes.push tick
  let spin := bodies.foldl (fun total b => total * bodyArrow b) 1
  return { tick := tick, bodies := bodies, homes := homes, born := born, lastBirthDirection := direction, spin := spin, accumulated := state.accumulated+spin }

/-- A successful inference advances the external sampling tick exactly once. -/
def advance (cfg : Config) (state : State) : Except String State := do
  let next ← evolve cfg state
  return { next with tick := state.tick+1 }

theorem advance_tick (cfg : Config) (state next : State)
    (h : advance cfg state = .ok next) : next.tick = state.tick+1 := by
  unfold advance at h
  cases he : evolve cfg state with
  | error message => simp [he] at h
  | ok result =>
    simp [he] at h
    cases h
    rfl

/-- Executable full history, retaining successful states on failure. -/
def run (cfg : Config) (ticks : Nat) : Array State × Option String := Id.run do
  let mut history := #[]
  let mut state := empty
  for _ in [:ticks] do
    match advance cfg state with
    | .error message => return (history, some message)
    | .ok next =>
      history := history.push next
      state := next
  return (history, none)

end Isomorphism

/-- Experimental force-generated histories. A successful numerical inference
step is required for every appended state. The Dirichlet character is a reading
of the same state and supplies no force, period, prime list or Möbius sign. -/
inductive Isomorphism {q : ℕ} (χ : DirichletCharacter ℂ q) (cfg : Isomorphism.Config) :
    List (Isomorphism.State × ℂ) → Prop
  | bigbang : Isomorphism χ cfg []
  | next {history : List (Isomorphism.State × ℂ)} {state : Isomorphism.State}
      (before : Isomorphism χ cfg history)
      (step : Isomorphism.advance cfg
        ((history.getLast?).map Prod.fst |>.getD Isomorphism.empty) = .ok state) :
      Isomorphism χ cfg (history ++ [(state, χ (state.tick : ZMod q))])

theorem NoBankruptcy : ∀ N : ℕ, ∃ time, N < time ∧ 2 ≤ time ∧
    ∀ d < time, 2 ≤ d → ¬ d ∣ time := by
  intro N
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (N + 1)
  refine ⟨p, by omega, hp.two_le, fun d hlt h2 hd => ?_⟩
  have := (Nat.prime_def_lt.mp hp).2 d hlt hd
  omega

/-! ## Executable readings of the same rule -/

/-- Births obtained by running the birth test, without a primality oracle. -/
def tickBirths : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => ∅
  | n + 2 =>
      if ∃ b ∈ tickBirths (n + 1), b ∣ n + 2 then tickBirths (n + 1)
      else insert (n + 2) (tickBirths (n + 1))

theorem tickBirths_eq_births : ∀ t, tickBirths t = births t
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      classical
      rw [tickBirths, births, tickBirths_eq_births (n + 1)]
      have hhome : (∃ b ∈ births (n + 1), b ∣ n + 2) ↔
          (∃ b ∈ births (n + 1), Home b ((n + 2 : ℕ) : ℝ)) := by
        constructor
        · rintro ⟨b, hb, hd⟩
          exact ⟨b, hb, (home_iff (mem_births.mp hb).2.pos _).mpr hd⟩
        · rintro ⟨b, hb, hd⟩
          exact ⟨b, hb, (home_iff (mem_births.mp hb).2.pos _).mp hd⟩
      exact if_congr hhome rfl rfl

/-- The computable integer spin, with equality to the clock definition proved below. -/
def tickSpin (t : ℕ) : ℤ := classArrow (tickBirths t) t

theorem tickSpin_eq_spin (t : ℕ) : tickSpin t = spin t := by
  rw [tickSpin, tickBirths_eq_births, births_eq_bornBy, spin_eq_classArrow]

/-- The computable accumulated force. -/
def tickForce (t : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 t, tickSpin n

theorem tickForce_eq_walk (t : ℕ) : tickForce t = walk t := by
  simp only [tickForce, tickSpin_eq_spin, walk]

end N
