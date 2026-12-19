module

public import ToE.StandardModel.Photon
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Axial spin from the two clock directions

Take a square root of the circular rotation law along a fixed ray.
This is an extra choice of representation. Its sign after a turn is forced
by the clock even if we choose a different square root at a quarter-turn.
The spin projections below describe rotations about this axis. Assigning
a representation to a species requires additional information.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Spin

open Constants Photon
open Complex (I)

noncomputable section

/-- Split the signed area of a single clock step equally between two factors. -/
def half (d : Direction) : ℝ :=
  (Photon.handedness (Photon.atTick d 0) (Photon.atTick d 1) : ℝ) / 2

/-- The choice of the initial tick is immaterial. -/
theorem half_at (d : Direction) (n : ℕ) :
    2 * half d = (Photon.handedness (Photon.atTick d n) (Photon.atTick d (n + 1)) : ℝ) := by
  unfold half
  rw [Photon.handedness_at d 0, Photon.handedness_at d n]
  ring

/-- Opposite traversals give opposite spin projections. -/
theorem half_forward : half .forward = -(1 / 2) := by
  norm_num [half, Photon.handedness_at]

/-- A backward turn gives the positive projection. -/
theorem half_backward : half .backward = 1 / 2 := by
  norm_num [half, Photon.handedness_at]

/-- A single factor has only two spin projections, in units of ħ. -/
theorem half_values (d : Direction) : half d = -(1 / 2) ∨ half d = 1 / 2 := by
  cases d
  · exact .inl half_forward
  · exact .inr half_backward

/-- The two factors carry the clock's opposite circular phases at half the rate. -/
def root (d : Direction) (angle : ℝ) : ℂ :=
  Complex.exp (-(half d : ℂ) * angle * I)

/-- Rotations compose by adding their angles. -/
theorem root_add (d : Direction) (a b : ℝ) :
    root d (a + b) = root d a * root d b := by
  unfold root
  rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

/-- Two copies recover the full photon rotation on either circular vector. -/
theorem square (d : Direction) (a : ℝ) :
    Photon.rotate a (Photon.circular d) = root d a ^ 2 • Photon.circular d := by
  rw [sq, ← root_add]
  cases d
  · rw [(Photon.spin_one a).1, root, half_forward]
    push_cast
    congr 2
    ring
  · rw [(Photon.spin_one a).2, root, half_backward]
    push_cast
    congr 2
    ring

/-- Once a multiplicative square root is required for every angle, even the
choice of sign is forced. Compare the two factors at half the angle. -/
theorem root_unique (d : Direction) (f : ℝ → ℂ)
    (compose : ∀ x y, f (x + y) = f x * f y)
    (lift : ∀ x, f x ^ 2 = root d x ^ 2) : f = root d := by
  funext x
  calc
    f x = f (x / 2 + x / 2) := by rw [add_halves]
    _ = root d (x / 2 + x / 2) := by rw [compose, ← sq, lift, sq, ← root_add]
    _ = root d x := by rw [add_halves]

/-- At one full turn both factors have changed sign. -/
theorem one_turn (d : Direction) : root d (2 * Real.pi) = -1 := by
  cases d
  · rw [root, half_forward]
    push_cast
    convert Complex.exp_pi_mul_I using 2
    ring
  · rw [root, half_backward]
    push_cast
    rw [show -(1 / 2 : ℂ) * (2 * Real.pi) * I = -(Real.pi * I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- A second turn restores the original amplitude. -/
theorem two_turns (d : Direction) : root d (4 * Real.pi) = 1 := by
  rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, root_add, one_turn]
  norm_num

/-- For any square root of the same quarter-turn the fourth power is −1. -/
theorem quarter_sign (d : Direction) (z : ℂ) (lift : z ^ 2 = root d (Real.pi / 2) ^ 2) :
    z ^ 4 = -1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, lift, sq, sq, ← root_add, ← root_add]
  convert one_turn d using 2
  ring

/-- A spinor amplitude cannot be read from the four clock positions alone.
The lift needs to retain the sign of the previous full turn. -/
theorem extra_memory (d : Direction) :
    ¬ ∃ read : Phase → ℂ, ∀ n : ℕ,
      read (Photon.atTick d n) = root d (Real.pi / 2) ^ n := by
  rintro ⟨read, value⟩
  have first := value 0
  have last := value 4
  rw [Photon.atTick, full_turn, quarter_sign d _ rfl] at last
  rw [pow_zero] at first
  change read start = 1 at first
  rw [first] at last
  norm_num at last

/-! ## Remembering the sign when a prime returns

Count quarter-turns of the representation, independently of optical frequency.
For an odd prime period p the photon clock returns at 4p steps in either
timing scheme. The square root retains the parity of those returns.
-/

/-- The lifted amplitude over the existing four-step clock. -/
def lift (d : Direction) (steps : ℕ) : ℂ := root d (Real.pi / 2) ^ steps

/-- At every fourth step the only remaining information is the sign. -/
theorem sign_bit (d : Direction) (n : ℕ) :
    lift d n = (-1 : ℂ) ^ (n / 4) * lift d (n % 4) := by
  unfold lift
  rw [← quarter_sign d _ rfl, ← pow_mul, ← pow_add, Nat.div_add_mod]

/-- Each odd prime return of the combined clock flips that sign. -/
theorem odd_return (d : Direction) {p : ℕ} (odd : Odd p) (k : ℕ) :
    lift d (4 * p * k) = (-1 : ℂ) ^ k := by
  rw [lift, pow_mul, pow_mul, quarter_sign d _ rfl, odd.neg_one_pow]

/-- Requiring the spinor amplitude as well as the original state to return
doubles the period, in both the parallel and nested clocks. -/
theorem lifted_period (d : Direction) {p : ℕ} (odd : Odd p) (n : ℕ) :
    (Photon.parallel p n = Photon.parallel p 0 ∧ lift d n = 1 ↔ 8 * p ∣ n) ∧
    (Photon.nested p n = Photon.nested p 0 ∧ lift d n = 1 ↔ 8 * p ∣ n) := by
  rw [(Photon.odd_period odd n).1, (Photon.odd_period odd n).2, and_self]
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩
    rw [odd_return d odd] at h
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hk
    · exact ⟨j, by ring⟩
    · rw [hk.neg_one_pow] at h
      norm_num at h
  · rintro ⟨k, rfl⟩
    rw [show 8 * p * k = 4 * p * (2 * k) by ring, odd_return d odd, pow_mul]
    exact ⟨dvd_mul_right _ _, by norm_num⟩

/-! ## What the four sampled angles determine

Here the phase is a response to axial rotation. Optical frequency never enters.
The comparison uses complex amplitudes, retaining the sign of each lift.
-/

/-- Rotation by n quarter-turns for an axial weight measured in units of ħ. -/
def axial (w : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(w : ℂ) * (n * (Real.pi / 2)) * I)

/-- Sampling the half weight recovers the signed lift at every tick. -/
theorem axial_half (d : Direction) (n : ℕ) : axial (half d) n = lift d n := by
  unfold axial lift root
  rw [← Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

/-- Even sampling every quarter-turn cannot distinguish weights four units apart. -/
theorem axial_alias (b : ℝ) (k : ℤ) (n : ℕ) : axial (b + 4 * k) n = axial b n := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-(k * n), ?_⟩
  push_cast
  ring

/-- The first four samples determine the weight precisely modulo four. -/
theorem axial_samples_iff (a b : ℝ) :
    (∀ n : ℕ, n < 4 → axial a n = axial b n) ↔ ∃ k : ℤ, a = b + 4 * k := by
  constructor
  · intro agree
    obtain ⟨k, h⟩ := Complex.exp_eq_exp_iff_exists_int.mp (agree 1 (by decide))
    refine ⟨-k, Complex.ofReal_injective ?_⟩
    apply mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      Complex.I_ne_zero)
    push_cast at h ⊢
    linear_combination -2 * h
  · rintro ⟨k, rfl⟩ n _
    exact axial_alias b k n

/-- In the range of the scalar, spinor and vector projections here, a bound on
the weights eliminates the ambiguity. -/
theorem axial_unique {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (agree : ∀ n : ℕ, n < 4 → axial a n = axial b n) : a = b := by
  obtain ⟨k, eq⟩ := (axial_samples_iff a b).mp agree
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  have lo : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have hi : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  simpa [show k = 0 by omega] using eq

/-- Axial weight on a product of two spinor components. -/
def vector (a b : Direction) : ℝ := half a + half b

/-- Two identical directions give a transverse weight. Mixed directions give zero. -/
theorem vector_range (w : ℝ) :
    (∃ a b, vector a b = w) ↔ w = -1 ∨ w = 0 ∨ w = 1 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    cases a <;> cases b <;> norm_num [vector, half_forward, half_backward]
  · rintro (rfl | rfl | rfl)
    · exact ⟨.forward, .forward, by norm_num [vector, half_forward]⟩
    · exact ⟨.forward, .backward, by norm_num [vector, half_forward, half_backward]⟩
    · exact ⟨.backward, .backward, by norm_num [vector, half_backward]⟩

/-- The rotation of a product has the sum of the two weights. -/
theorem product (a b : Direction) (angle : ℝ) :
    root a angle * root b angle = Complex.exp (-(vector a b : ℂ) * angle * I) := by
  unfold root vector
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

/-! ## Resolving two spinor indices

Order the amplitudes FF, FB, BF, BB. The middle two supply distinct
weight-zero channels, one symmetric and one alternating.
-/

/-- Separate a symmetric triplet and an alternating scalar. -/
def decompose (p : ℂ × ℂ × ℂ × ℂ) : (ℂ × ℂ × ℂ) × ℂ :=
  let (ff, fb, bf, bb) := p
  ((ff, fb + bf, bb), fb - bf)

/-- Recover all four amplitudes from the triplet and scalar. -/
theorem decompose_bijective : Function.Bijective decompose := by
  let recover : (ℂ × ℂ × ℂ) × ℂ → ℂ × ℂ × ℂ × ℂ :=
    fun ((ff, z, bb), s) => (ff, (z + s) / 2, (z - s) / 2, bb)
  have left : Function.LeftInverse recover decompose := by
    rintro ⟨ff, fb, bf, bb⟩
    simp [recover, decompose]
  have right : Function.RightInverse recover decompose := by
    rintro ⟨⟨ff, z, bb⟩, s⟩
    simp [recover, decompose]
    constructor <;> ring
  exact ⟨left.injective, right.surjective⟩

/-- Equal axial weights need not have the same exchange sign. -/
theorem exchange (ff fb bf bb : ℂ) :
    decompose (ff, bf, fb, bb) =
      ((decompose (ff, fb, bf, bb)).1, -(decompose (ff, fb, bf, bb)).2) := by
  simp [decompose, add_comm]

/-- The opposite phases cancel on both mixed components. -/
theorem decompose_rotation (angle : ℝ) (ff fb bf bb : ℂ) :
    let f := root .forward angle
    let b := root .backward angle
    decompose (f * f * ff, f * b * fb, b * f * bf, b * b * bb) =
      ((f ^ 2 * ff, fb + bf, b ^ 2 * bb), fb - bf) := by
  have cancel : root .forward angle * root .backward angle = 1 := by
    rw [product]
    simp [vector, half_forward, half_backward]
  dsimp only [decompose]
  rw [mul_comm (root .backward angle) (root .forward angle), cancel, one_mul, one_mul, sq, sq]

/-- On a pair of spinors the alternating part is a scalar even under a common
change of basis with determinant one, including rotations away from this axis. -/
theorem scalar_invariant (a b c d : ℂ) (unit : a * d - b * c = 1) (x y u v : ℂ) :
    (a * x + b * y) * (c * u + d * v) - (c * x + d * y) * (a * u + b * v) =
      (decompose (x * u, x * v, y * u, y * v)).2 := by
  calc
    _ = (a * d - b * c) * (x * v - y * u) := by ring
    _ = _ := by rw [unit, one_mul]; rfl

end

end ToE.StandardModel.Particle.Spin
