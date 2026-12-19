module

public import ToE.Photon.Antiparticle
public import ToE.Photon.Statistics
public import ToE.Photon.Propagation
public import N.NearsHypothesis
public import Mathlib.Algebra.Quaternion

/-!
# A signed cycle on a time prime

A tick advances absolute time. We test a local rule for its orientation.
The natural numbers below count applications of that rule. They do not
index Lean universes or assign a frequency to the photon.
-/

@[expose] public section

namespace N.Photon

open Planck Planck.Modifier

/-- Observe the local state after n applications of the turn. -/
def phase (n : ℕ) : Phase := clockwise^[n] start

/-- One more tick makes one clockwise turn. -/
theorem phase_succ (n : ℕ) : phase (n + 1) = clockwise (phase n) :=
  Function.iterate_succ_apply' clockwise n start

/-- Apply the chosen turn once per absolute tick, whether the local step cycles or lifts. -/
def advance.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {after : Sort (𝒩 + 1)} {localState : Sort 𝒦𝒾𝓇𝒶}
    (direction : Direction) (tick : Planck.Tick before after localState)
    (state : PProd before Phase) : PProd after Phase :=
  turnMemory direction ⟨tick.advance state.1, state.2⟩

/-- Reversing the turn preserves w and reverses the other coordinate at every tick. -/
theorem reverse_phase (n : ℕ) :
    counterclockwise^[n] start = ⟨(phase n).w, opposite (phase n).y⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, phase_succ]
    simp [counterclockwise, clockwise, opposite_twice]

/-- The recurrence returns to the starting state every four ticks. -/
theorem four : Function.Periodic phase 4 := by
  intro n
  rw [phase, Function.iterate_add_apply]
  exact congrArg (clockwise^[n]) (full_turn .forward start)

/-- Even observing just w, no shorter positive period works. -/
theorem period_iff (d : ℕ) : Function.Periodic (fun n => (phase n).w) d ↔ 4 ∣ d := by
  constructor
  · intro periodic
    have eq : (phase d).w = θ := by
      have h := periodic 0
      rw [zero_add] at h
      exact h
    have step := four.nat_mul (d / 4) (d % 4)
    rw [Nat.cast_id, Nat.mul_comm, Nat.mod_add_div] at step
    rw [step] at eq
    apply Nat.dvd_of_mod_eq_zero
    have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
    rcases this with h | h | h | h
    · exact h
    all_goals rw [h] at eq; contradiction
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_comm]
    exact (four.nat_mul k).comp Phase.w

/-! ## Does the orientation change the period?

For a prime of positive period p, its original phase after n steps is n % p.
The return tests concern only local state. Absolute time always advances.
-/

/-- If the prime has p phases, can its existing phase alone determine the orientation?
This is possible exactly when its period already contains whole four-tick cycles. -/
theorem readout_iff (p : ℕ) :
    (∃ read : ℕ → Phase, ∀ n, read (n % p) = phase n) ↔ 4 ∣ p := by
  constructor
  · rintro ⟨read, h⟩
    apply (period_iff p).mp
    intro n
    change (phase (n + p)).w = (phase n).w
    rw [← h (n + p), ← h n, Nat.add_mod_right]
  · intro divides
    refine ⟨phase, fun n => ?_⟩
    obtain ⟨k, rfl⟩ := divides
    have h := four.nat_mul (k * (n / (4 * k))) (n % (4 * k))
    rw [Nat.cast_id, Nat.mul_comm _ 4, ← Nat.mul_assoc, Nat.mod_add_div] at h
    exact h.symm

/-- A local return in the phase is exactly a multiple of four ticks. -/
theorem returns_iff (n : ℕ) : phase n = start ↔ 4 ∣ n := by
  constructor
  · intro same
    apply (period_iff n).mp
    intro t
    change (phase (t + n)).w = (phase t).w
    unfold phase at *
    rw [Function.iterate_add_apply, same]
  · intro divides
    obtain ⟨read, h⟩ := (readout_iff n).mpr divides
    rw [← h n, Nat.mod_self]
    have h0 := h 0
    rw [Nat.zero_mod] at h0
    exact h0

/-- Holding a single prime fixed still gives four distinct moments in its cycle. -/
theorem same_prime_iff {α : Type*} (prime : α) (n : ℕ) :
    (prime, phase n) = (prime, start) ↔ 4 ∣ n := by
  rw [Prod.mk.injEq, and_iff_right rfl, returns_iff]

/-- If every tick has a fresh prime, only the orientation returns.
The full state cannot repeat because its first coordinate distinguishes ticks. -/
theorem fresh_prime_iff {α : Type*} {prime : ℕ → α} (fresh : Function.Injective prime)
    (m n : ℕ) : (prime m, phase m) = (prime n, phase n) ↔ m = n := by
  exact ⟨fun same => fresh (congrArg Prod.fst same), fun h => h ▸ rfl⟩

/-- Let the prime and the orientation advance on every tick. -/
def parallel (p n : ℕ) := (n % p, phase n)

/-- Wait for all four orientations before advancing the prime. -/
def nested (p n : ℕ) := ((n / 4) % p, phase n)

/-- With simultaneous updates the first joint return is the least common multiple. -/
theorem parallel_iff (p n : ℕ) : parallel p n = parallel p 0 ↔ p.lcm 4 ∣ n := by
  unfold parallel
  rw [Prod.mk.injEq, Nat.zero_mod, Nat.lcm_dvd_iff, ← Nat.dvd_iff_mod_eq_zero,
    show phase 0 = start from rfl, returns_iff]

/-- With nested updates the first joint return takes four times as long. -/
theorem nested_iff (p n : ℕ) : nested p n = nested p 0 ↔ 4 * p ∣ n := by
  unfold nested
  rw [Prod.mk.injEq, Nat.zero_div, Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero,
    show phase 0 = start from rfl, returns_iff]
  constructor
  · rintro ⟨base, turn⟩
    exact (Nat.dvd_div_iff_mul_dvd turn).mp base
  · intro joint
    have turn := dvd_trans (dvd_mul_right 4 p) joint
    exact ⟨(Nat.dvd_div_iff_mul_dvd turn).mpr joint, turn⟩

/-- For odd p, both clocks return at exactly the multiples of 4p.
Their intermediate states can differ. -/
theorem odd_period {p : ℕ} (odd : Odd p) (n : ℕ) :
    (parallel p n = parallel p 0 ↔ 4 * p ∣ n) ∧
    (nested p n = nested p 0 ↔ 4 * p ∣ n) := by
  have coprime : p.Coprime 4 := (Nat.coprime_two_right.mpr odd).pow_right 2
  rw [parallel_iff, nested_iff, coprime.lcm_eq_mul, Nat.mul_comm p 4]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ## Near’s Hypothesis at the first return of the prime

Look once every p ticks. The prime is back at the same point each time.
Can the orientation still tell the first two visits apart?
-/

/-- The clock seen on successive returns of the prime. -/
def onReturn (p : ℕ) (a b : Phase) : Prop :=
  ∃ n, a = phase n ∧ b = phase (n + p)

/-- Mark whether the orientation has moved away from its starting point. -/
def moved (point : Phase) : Bool := decide (point ≠ start)

/-- The mark separates the two visits exactly when four does not divide p. -/
theorem moved_iff (p : ℕ) : moved (phase p) = true ↔ ¬ 4 ∣ p := by
  rw [moved, decide_eq_true_eq, Ne, returns_iff]

/-- Only one edge of this clock is needed for the observation part.
The step still has to produce a value in an arbitrary family. -/
def ofPrimeReturn.{𝒩, 𝒦𝒾𝓇𝒶} {carrier : Sort 𝒩} {relates : carrier → carrier → Prop}
    {p : ℕ} (separated : ¬ 4 ∣ p)
    (cross : ObservationStep.{1, 𝒦𝒾𝓇𝒶} (onReturn p) start (phase p))
    (identify : ∀ x y, relates x y → Quot.mk relates x = Quot.mk relates y) :
    «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} relates :=
  «Near’s Hypothesis».ofClock moved rfl ((moved_iff p).mpr separated) cross identify

/-- The restricted obligation is itself an instance of the original hypothesis. -/
def firstReturn.{𝒦𝒾𝓇𝒶} (p : ℕ) (hypothesis : «Near’s Hypothesis».{1, 𝒦𝒾𝓇𝒶} (onReturn p)) :
    ObservationStep.{1, 𝒦𝒾𝓇𝒶} (onReturn p) start (phase p) :=
  hypothesis.observationStep ⟨0, rfl, by rw [zero_add]⟩

/-! ## Comparison with the Hurwitz clock

Use the w,j plane with positive w to the right and positive j up.
The earlier photon rule turns a transverse vector A into −(heading × A).
We take j as the heading to compare the signs directly.
-/

open scoped Quaternion

/-! ## Comparison with circular polarization

Interpret the two readings as components in a transverse plane at a fixed
position. The angle is optical phase. Identifying one quarter-period with
a Planck tick would impose an additional physical assumption.
-/

private theorem coordinate_opposite (s : Modifier) :
    coordinate (opposite s) = -coordinate s := by
  cases s <;> rfl

/-- The two signed coordinates as a point in the real plane. -/
def components (p : Phase) : ℝ × ℝ := (coordinate p.w, coordinate p.y)

/-- Both directions agree with the circular wave sampled every quarter-period. -/
theorem circular_samples (n : ℕ) :
    let angle := (n : ℝ) * (Real.pi / 2)
    components (phase n) = (Real.cos angle, -Real.sin angle) ∧
    components (counterclockwise^[n] start) = (Real.cos angle, Real.sin angle) := by
  have forward : components (phase n) =
      (Real.cos (n * (Real.pi / 2)), -Real.sin (n * (Real.pi / 2))) := by
    induction n with
    | zero => simp [phase, components, start, coordinate]
    | succ n ih =>
      have step : components (phase (n + 1)) =
          ((components (phase n)).2, -(components (phase n)).1) := by
        simp [components, phase_succ, clockwise, coordinate_opposite]
      rw [step, ih, Nat.cast_succ, add_mul, one_mul, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two]
  refine ⟨forward, ?_⟩
  rw [reverse_phase]
  have reverse : components ⟨(phase n).w, opposite (phase n).y⟩ =
      ((components (phase n)).1, -(components (phase n)).2) := by
    simp [components, coordinate_opposite]
  rw [reverse, forward]
  simp

/-- The clock axis used in the earlier Hurwitz model. -/
def j : ℍ[ℤ] := ⟨0, 0, 1, 0⟩

/-- Embed the two readings in the w,j plane. -/
def rotor (p : Phase) : ℍ[ℤ] := ⟨coordinate p.w, 0, coordinate p.y, 0⟩

/-- On the common clock axis, the two signed phases compose in either order. -/
theorem rotor_commute (p q : Phase) : rotor p * rotor q = rotor q * rotor p := by
  ext <;> simp [rotor] <;> ring

/-- Looking along the chosen axis, clockwise corresponds to left multiplication by −j. -/
theorem clockwise_eq (p : Phase) : rotor (clockwise p) = -j * rotor p := by
  obtain ⟨w, y⟩ := p
  cases w <;> cases y <;> rfl

/-- The reverse step is left multiplication by j. -/
theorem counterclockwise_eq (p : Phase) : rotor (counterclockwise p) = j * rotor p := by
  obtain ⟨w, y⟩ := p
  cases w <;> cases y <;> rfl

/-- The signed recurrence agrees with quaternion powers at every tick. -/
theorem rotor_eq (n : ℕ) : rotor (phase n) = (-j) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [phase_succ, clockwise_eq, ih, pow_succ']

/-- The old photon frame uses A ↦ −(j × A) when the heading is j.
A transverse vector has only i and k coordinates. -/
theorem transverse_step (x z : ℤ) :
    -j * (⟨0, x, 0, z⟩ : ℍ[ℤ]) = ⟨0, -z, 0, x⟩ := by
  ext <;> simp [j]

/-- On the transverse plane, reversing multiplication order reverses the turn. -/
theorem order_reverses_turn (x z : ℤ) :
    (⟨0, x, 0, z⟩ : ℍ[ℤ]) * -j = j * ⟨0, x, 0, z⟩ := by
  ext <;> simp [j]

/-- Apply the local rotation to a starting quaternion in doubled coordinates. -/
def orbit (q : ℍ[ℤ]) (n : ℕ) := rotor (phase n) * q

/-- A doubled Hurwitz unit stays on the same shell, including half-integral starts. -/
theorem stays_on_shell {q : ℍ[ℤ]} (unit : Quaternion.normSq q = 4) (n : ℕ) :
    Quaternion.normSq (orbit q n) = 4 := by
  have norm : Quaternion.normSq (-j) = 1 := rfl
  rw [orbit, rotor_eq, map_mul, map_pow, norm, one_pow, unit, one_mul]

/-- The four phases stay distinct for every nonzero starting quaternion. -/
theorem orbit_returns_iff {q : ℍ[ℤ]} (hq : q ≠ 0) (n : ℕ) :
    orbit q n = q ↔ 4 ∣ n := by
  rw [← returns_iff]
  constructor
  · intro h
    have equal : rotor (phase n) = rotor start :=
      mul_right_cancel₀ hq (h.trans (one_mul q).symm)
    have injective : Function.Injective coordinate := by
      intro a b
      cases a <;> cases b <;> decide
    exact congrArg₂ Phase.mk (injective (congrArg QuaternionAlgebra.re equal))
      (injective (congrArg QuaternionAlgebra.imJ equal))
  · intro h
    rw [orbit, h]
    exact one_mul q

/-- The oriented axis read by conjugating j stays fixed through every turn. -/
theorem fixed_axis (q : ℍ[ℤ]) (n : ℕ) :
    star (orbit q n) * j * orbit q n = star q * j * q := by
  induction n with
  | zero =>
    change star (1 * q) * j * (1 * q) = star q * j * q
    rw [one_mul]
  | succ n ih =>
    have step : orbit q (n + 1) = -j * orbit q n := by
      rw [orbit, phase_succ, clockwise_eq, mul_assoc, orbit]
    have preserve : star (-j) * (j * -j) = j := rfl
    rw [step, star_mul, mul_assoc, mul_assoc, ← mul_assoc j, ← mul_assoc (star (-j)),
      preserve, ← mul_assoc, ih]

/-- Comparing with the starting point recovers the same w signal on every orbit. -/
theorem relative_reading {q : ℍ[ℤ]} (unit : Quaternion.normSq q = 4) (n : ℕ) :
    (orbit q n * star q).re = 4 * coordinate (phase n).w := by
  rw [orbit, mul_assoc, Quaternion.self_mul_star, unit, Quaternion.mul_coe_eq_smul,
    Quaternion.re_smul, smul_eq_mul]
  rfl

/-! ## Finite check of the six directions

Doubling a Hurwitz unit gives integer coordinates with sum of squares four.
Each coordinate is therefore between −2 and 2. The only possibilities
are one ±2 with three zeros, or four ±1s.
-/

/-- Candidate doubled units. Completeness is proved in `mem_shell`. -/
def shell : List ℍ[ℤ] :=
  let values : List ℤ := [-2, -1, 0, 1, 2]
  values.flatMap fun w => values.flatMap fun x => values.flatMap fun y =>
    values.filterMap fun z =>
      let q : ℍ[ℤ] := ⟨w, x, y, z⟩
      if Quaternion.normSq q = 4 then some q else none

/-- Scalar and three imaginary components. -/
def coordinates (q : ℍ[ℤ]) := (q.re, q.imI, q.imJ, q.imK)

/-- Conjugate the clock axis, retaining the factor from the squared norm. -/
def axis (q : ℍ[ℤ]) := coordinates (star q * j * q)

/-- The six signed coordinate directions, scaled by the squared norm. -/
def signedAxes : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 4, 0, 0), (0, -4, 0, 0), (0, 0, 4, 0), (0, 0, -4, 0), (0, 0, 0, 4), (0, 0, 0, -4)]

-- Each group with the same signed axis is exactly one four-tick orbit.
private def sixDirections : Bool :=
  let axes := (shell.map axis).eraseDups
  shell.length == 24 && axes.length == 6 && signedAxes.all axes.contains && shell.all fun q =>
    let group := shell.filter fun r => axis r == axis q
    let cycle := (List.range 4).map fun n => coordinates (orbit q n)
    group.length == 4 && group.all fun r => cycle.contains (coordinates r)

example : sixDirections = true := by decide +kernel

/-- In doubled coordinates the Hurwitz condition means that all four coordinates
are even (integral) or all four are odd (half-integral). -/
def Hurwitz (q : ℍ[ℤ]) : Prop :=
  q.imI % 2 = q.re % 2 ∧ q.imJ % 2 = q.re % 2 ∧ q.imK % 2 = q.re % 2

private theorem small_coordinate {x : ℤ} (h : x ^ 2 ≤ 4) :
    x ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
  have bound : -2 ≤ x ∧ x ≤ 2 := by
    constructor
    · by_contra! hneg
      have : x ≤ -3 := by omega
      nlinarith
    · by_contra! hpos
      have : 3 ≤ x := by omega
      nlinarith
  simp
  omega

/-- The finite search captures every integer quaternion of squared norm four. -/
theorem mem_shell (q : ℍ[ℤ]) : q ∈ shell ↔ Quaternion.normSq q = 4 := by
  simp only [shell, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨w, _, x, _, y, _, z, _, eq⟩
    split at eq
    · cases eq
      assumption
    · contradiction
  · intro h
    have e := h
    rw [Quaternion.normSq_def'] at e
    have := sq_nonneg q.re
    have := sq_nonneg q.imI
    have := sq_nonneg q.imJ
    have := sq_nonneg q.imK
    refine ⟨q.re, small_coordinate (by omega), q.imI, small_coordinate (by omega),
      q.imJ, small_coordinate (by omega), q.imK, small_coordinate (by omega), ?_⟩
    exact ite_eq_left h

/-- Every doubled unit is Hurwitz and its oriented axis is a signed coordinate axis. -/
theorem unit_axis {q : ℍ[ℤ]} (h : Quaternion.normSq q = 4) :
    Hurwitz q ∧ axis q ∈ signedAxes := by
  have all : ∀ r ∈ shell, (r.imI % 2 = r.re % 2 ∧ r.imJ % 2 = r.re % 2 ∧
      r.imK % 2 = r.re % 2) ∧ axis r ∈ signedAxes := by decide +kernel
  exact all q ((mem_shell q).mpr h)

/-- Each signed direction occurs. -/
theorem axis_realized {a : ℤ × ℤ × ℤ × ℤ} (ha : a ∈ signedAxes) :
    ∃ q : ℍ[ℤ], Quaternion.normSq q = 4 ∧ axis q = a := by
  have all : ∀ b ∈ signedAxes, ∃ q ∈ shell, axis q = b := by decide +kernel
  obtain ⟨q, hq, eq⟩ := all a ha
  exact ⟨q, (mem_shell q).mp hq, eq⟩

private theorem odd_square {x : ℤ} (h : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, hx | hx⟩ : ∃ k : ℤ, x = 4 * k + 1 ∨ x = 4 * k + 3 := by
    exact ⟨x / 4, by omega⟩
  · rw [hx, show (4 * k + 1) ^ 2 = 8 * (2 * k ^ 2 + k) + 1 by ring]
    omega
  · rw [hx, show (4 * k + 3) ^ 2 = 8 * (2 * k ^ 2 + 3 * k + 1) + 1 by ring]
    omega

/-- For an actual Hurwitz quaternion of squared norm four, doubling the
coordinates gives squared norm sixteen. Four odd squares would sum to four
modulo eight, so all coordinates must be even. Halving recovers the same shell. -/
theorem norm_four_iff (q : ℍ[ℤ]) :
    Hurwitz q ∧ Quaternion.normSq q = 16 ↔ ∃ r ∈ shell, q = (2 : ℤ) • r := by
  constructor
  · rintro ⟨⟨hi, hj, hk⟩, h⟩
    have even : q.re % 2 = 0 := by
      by_contra odd
      have h₀ := odd_square (x := q.re) (by omega)
      have h₁ := odd_square (x := q.imI) (by omega)
      have h₂ := odd_square (x := q.imJ) (by omega)
      have h₃ := odd_square (x := q.imK) (by omega)
      rw [Quaternion.normSq_def'] at h
      omega
    let r : ℍ[ℤ] := ⟨q.re / 2, q.imI / 2, q.imJ / 2, q.imK / 2⟩
    have eq : q = (2 : ℤ) • r := by
      ext <;> simp [r] <;> omega
    refine ⟨r, (mem_shell r).mpr ?_, eq⟩
    rw [eq, Quaternion.normSq_smul] at h
    norm_num at h
    omega
  · rintro ⟨r, hr, rfl⟩
    constructor
    · simp [Hurwitz]
    · rw [Quaternion.normSq_smul, (mem_shell r).mp hr]
      norm_num

/-- A common signed axis determines the orbit up to the choice of starting tick. -/
theorem same_axis_iff {q r : ℍ[ℤ]} (hq : Quaternion.normSq q = 4)
    (hr : Quaternion.normSq r = 4) :
    axis q = axis r ↔ ∃ n < 4, orbit q n = r := by
  constructor
  · have all : ∀ a ∈ shell, ∀ b ∈ shell, axis a = axis b →
        ∃ n ∈ List.range 4, coordinates (orbit a n) = coordinates b := by decide +kernel
    intro h
    obtain ⟨n, hn, eq⟩ := all q ((mem_shell q).mpr hq) r ((mem_shell r).mpr hr) h
    refine ⟨n, List.mem_range.mp hn, ?_⟩
    simp [coordinates] at eq
    ext <;> tauto
  · rintro ⟨n, _, rfl⟩
    exact congrArg coordinates (fixed_axis q n).symm

end N.Photon
