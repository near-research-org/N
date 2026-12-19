module

public import ToE.StandardModel.Photon.Statistics

/-!
# Exchange on isolated modes

A label specifies the whole mode, including momentum and internal state. The
clock admits both exchange signs. Choosing the negative sign for spinors and
the positive sign for scalars and vectors is the spin-statistics input here.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Statistics

open Constants Photon

variable {M : Type*}

/-- Swapping the two labels multiplies the amplitude by a fixed weight. -/
def Exchange (f : M → M → ℂ) (weight : ℂ) : Prop :=
  ∀ x y, f y x = weight * f x y

/-- Stable samples realize either exchange law, with a signal on opposite turns. -/
theorem clock_weights (z : ℂ) :
    (∃ f, StablePair f ∧ Exchange (fun a b => f (sample a 0) (sample b 0)) z ∧
      f (sample .forward 0) (sample .backward 0) ≠ 0) ↔ z = 1 ∨ z = -1 := by
  rw [← exchange_weights]
  constructor
  · rintro ⟨f, stable, swap, signal⟩
    refine ⟨f, stable, ?_, signal⟩
    intro a b i j
    rw [stable b a j i, stable a b i j]
    exact swap a b
  · rintro ⟨f, stable, swap, signal⟩
    exact ⟨f, stable, fun a b => swap a b 0 0, signal⟩

/-- Exchanging two copies leaves the labels fixed, so an odd amplitude vanishes. -/
theorem exclusion {f : M → M → ℂ} (law : Exchange f (-1)) (x : M) : f x x = 0 :=
  neg_eq_self.mp (by simpa using (law x x).symm)

/-- Every distinct pair supports an alternating amplitude, even if only the
internal states distinguish the two modes. -/
theorem allowed_iff (x y : M) :
    (∃ f, Exchange f (-1) ∧ f x y ≠ 0) ↔ x ≠ y := by
  classical
  constructor
  · rintro ⟨f, law, signal⟩ rfl
    exact signal (exclusion law x)
  · intro distinct
    let basis := fun a b => if a = x ∧ b = y then (1 : ℂ) else 0
    refine ⟨fun a b => basis a b - basis b a, ?_, ?_⟩
    · intro a b
      simp only [neg_one_mul, neg_sub]
    · simp [basis, distinct, distinct.symm]

/-- With any number of slots, a nonzero alternating amplitude needs distinct labels. -/
theorem exclusion_many {n : ℕ} (f : (Fin n → M) → ℂ)
    (swap : ∀ (s : Fin n → M) (i j : Fin n), i ≠ j → f (s ∘ Equiv.swap i j) = -f s)
    (s : Fin n → M) (signal : f s ≠ 0) : Function.Injective s := by
  intro i j same
  by_contra distinct
  have fixed : s ∘ Equiv.swap i j = s := by
    funext k
    by_cases hi : k = i
    · simp [hi, same]
    by_cases hj : k = j
    · simp [hj, same]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have odd := swap s i j distinct
  rw [fixed] at odd
  exact signal (neg_eq_self.mp odd.symm)

/-- Sampling the commuting mode variables gives a symmetric pair amplitude. -/
theorem symmetric (read : MvPolynomial M ℂ → ℂ) :
    Exchange (fun x y => read (MvPolynomial.X x * MvPolynomial.X y)) 1 := by
  intro x y
  simp only [one_mul]
  rw [mul_comm]

/-- The symmetric polynomial representation allows any number of copies. -/
theorem bosonic (x : M) (n : ℕ) :
    (MvPolynomial.X x : MvPolynomial M ℂ) ^ n ≠ 0 :=
  pow_ne_zero _ (MvPolynomial.X_ne_zero x)

end ToE.StandardModel.Particle.Statistics
