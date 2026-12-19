module

public import ToE.StandardModel.Particles.Free
public import ToE.StandardModel.Photon.Propagation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith

/-!
# Free propagation and what a tick can resolve

Read a mode along its momentum axis in Planck lengths and Planck times.
Extend the photon's plane wave to the two light-cone rates. The real-time
equation determines the rest scale. Sampling every integer tick loses
whole turns of phase, even with access to every spatial point.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Flow

open Complex (I)

noncomputable section

/-- Scalar phase factor of a free mode. The internal polarization is separate. -/
def wave (f : Flow) (x t : ℝ) : ℂ := Complex.exp ((f.net * x - f.rate * t : ℝ) * I)

variable (f : Flow)

theorem wave_unit (x t : ℝ) : ‖f.wave x t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Recover the original transverse photon for every positive energy. -/
theorem photon_wave (m : Photon.Mode) (x t : ℝ) :
    (photon m).wave x t • m.amplitude 0 = m.wave x t := by
  simp [wave, photon, net, rate, Photon.Mode.wave, Photon.Mode.propagate,
    Photon.Mode.radiansPerTick, mul_sub]

/-- The free phase of successive displacements multiplies. -/
theorem translate (x t dx dt : ℝ) :
    f.wave (x + dx) (t + dt) = f.wave x t * f.wave dx dt := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- Along the trajectory read from the two rates the phase per tick is
controlled by the rest scale. A lightlike mode is stationary along its ray. -/
theorem along_ray (t : ℝ) :
    f.wave (f.velocity * t) t = Complex.exp ((-(f.rest ^ 2) / f.rate * t : ℝ) * I) := by
  have live : 0 < f.rate := f.positive
  have eq : f.net * (f.velocity * t) - f.rate * t = -(f.rest ^ 2) / f.rate * t := by
    unfold velocity
    field_simp
    linear_combination -t * f.shell
  rw [wave, eq]

theorem time_derivative (x t : ℝ) :
    HasDerivAt (f.wave x) (f.wave x t * (-(f.rate : ℂ) * I)) t := by
  unfold wave
  simpa only [mul_one, Complex.ofReal_neg] using
    (((((hasDerivAt_id' t).const_mul f.rate).const_sub (f.net * x)).ofReal_comp).mul_const I).cexp

theorem space_derivative (x t : ℝ) :
    HasDerivAt (fun y => f.wave y t) (f.wave x t * ((f.net : ℂ) * I)) x := by
  simpa only [wave, mul_one] using
    (((((hasDerivAt_id' x).const_mul f.net).sub_const (f.rate * t)).ofReal_comp).mul_const I).cexp

/-- The free Klein–Gordon equation for this plane wave characterizes the
nonnegative mass. This applies to each fixed component of a free mode. -/
theorem equation_iff {m : ℝ} (hm : 0 ≤ m) (x t : ℝ) :
    deriv (deriv (f.wave x)) t - deriv (deriv (fun y => f.wave y t)) x +
      (m : ℂ) ^ 2 * f.wave x t = 0 ↔ f.rest = m := by
  have time : deriv (f.wave x) = fun u => f.wave x u * (-(f.rate : ℂ) * I) :=
    funext fun u => (f.time_derivative x u).deriv
  have space : deriv (fun y => f.wave y t) = fun y => f.wave y t * ((f.net : ℂ) * I) :=
    funext fun y => (f.space_derivative y t).deriv
  rw [time, space, ((f.time_derivative x t).mul_const _).deriv,
    ((f.space_derivative x t).mul_const _).deriv]
  have shell : (f.rate : ℂ) ^ 2 = (f.net : ℂ) ^ 2 + (f.rest : ℂ) ^ 2 := by
    exact_mod_cast f.shell
  have nonzero : f.wave x t ≠ 0 := Complex.exp_ne_zero _
  have rest : 0 ≤ f.rest := by unfold Flow.rest; positivity
  rw [← sq_eq_sq₀ rest hm, ← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_pow,
    eq_comm (a := (f.rest : ℂ) ^ 2)]
  conv_rhs => rw [← sub_eq_zero, ← mul_eq_zero_iff_left nonzero]
  apply iff_of_eq
  congr 1
  linear_combination f.wave x t * ((f.rate : ℂ)^2 - (f.net : ℂ)^2) * Complex.I_sq -
    f.wave x t * shell

private theorem step_difference (g : Flow) (step : f.wave 0 1 = g.wave 0 1) :
    ∃ k : ℤ, f.rate = g.rate + k * (2 * Real.pi) := by
  obtain ⟨k, h⟩ := Complex.exp_eq_exp_iff_exists_int.mp step
  refine ⟨-k, Complex.ofReal_injective ?_⟩
  apply mul_right_cancel₀ Complex.I_ne_zero
  push_cast at h ⊢
  linear_combination -h

/-- At fixed momentum only the number of whole phase turns per tick is lost. -/
theorem samples_iff (g : Flow) (same : f.net = g.net) :
    (∀ (x : ℝ) (n : ℕ), f.wave x n = g.wave x n) ↔
      ∃ k : ℤ, f.rate = g.rate + k * (2 * Real.pi) := by
  constructor
  · intro agree
    exact f.step_difference g (by simpa using agree 0 1)
  · rintro ⟨k, eq⟩ x n
    unfold wave
    rw [same, eq]
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨-(k * n), ?_⟩
    push_cast
    ring

/-- Add half a turn to each ray. Translation is unchanged, the energy
increases by a whole turn, and every sampled phase stays the same. -/
theorem heavier :
    ∃ g : Flow, g.net = f.net ∧ g.rest > f.rest ∧ g.rate = f.rate + 2 * Real.pi ∧
      ∀ (x : ℝ) (n : ℕ), g.wave x n = f.wave x n := by
  have r := f.right_nonneg
  have l := f.left_nonneg
  let g : Flow := ⟨f.right + Real.pi, f.left + Real.pi, by positivity, by positivity,
    by positivity⟩
  have same : g.net = f.net := by simp only [net, g]; ring
  have step : g.rate = f.rate + 2 * Real.pi := by simp only [rate, g]; ring
  have growing : f.rate < g.rate := by rw [step]; linarith [Real.pi_pos]
  have massive : f.rest < g.rest := by
    apply lt_of_pow_lt_pow_left₀ 2 (show 0 ≤ g.rest by unfold Flow.rest; positivity)
    have h := g.shell
    rw [same] at h
    linarith [f.shell, pow_lt_pow_left₀ growing (show 0 ≤ f.rate from f.positive.le)
      (by decide : 2 ≠ 0)]
  exact ⟨g, same, massive, step, (g.samples_iff f same).mpr ⟨1, by simpa⟩⟩

/-- If the allowed rates differ by less than a turn, sampled phases
at fixed momentum determine the complete flow and hence the mass. -/
theorem samples_unique (g : Flow) (same : f.net = g.net)
    (band : |f.rate - g.rate| < 2 * Real.pi)
    (agree : ∀ (x : ℝ) (n : ℕ), f.wave x n = g.wave x n) : f = g := by
  obtain ⟨k, eq⟩ := (f.samples_iff g same).mp agree
  rw [eq, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at band
  have bound : |(k : ℝ)| < 1 := (mul_lt_mul_iff_of_pos_right
    (by positivity : 0 < 2 * Real.pi)).mp (by simpa)
  have zero : |k| < 1 := by exact_mod_cast bound
  rw [abs_lt] at zero
  simp only [show k = 0 by omega, Int.cast_zero, zero_mul, add_zero] at eq
  unfold rate at eq
  unfold net at same
  ext <;> linarith

/-- On a positive ray the energy increases by at most the increase in momentum. -/
theorem rate_gap (g : Flow) (hp : 0 ≤ f.net) (forward : f.net < g.net)
    (sameMass : f.rest = g.rest) :
    0 < g.rate - f.rate ∧ g.rate - f.rate ≤ g.net - f.net := by
  have identity : (g.rate - f.rate) * (g.rate + f.rate) =
      (g.net - f.net) * (g.net + f.net) := by
    rw [mul_comm (_ - _), mul_comm (_ - _), ← sq_sub_sq, ← sq_sub_sq,
      g.shell, f.shell, sameMass]
    ring
  have live := add_pos (show 0 < g.rate from g.positive) (show 0 < f.rate from f.positive)
  have net_bound (a : Flow) : a.net ≤ a.rate := by
    unfold net rate
    linarith [a.left_nonneg]
  constructor
  · apply pos_of_mul_pos_left _ live.le
    rw [identity]
    exact mul_pos (sub_pos.mpr forward) (add_pos_of_pos_of_nonneg (hp.trans_lt forward) hp)
  · apply (mul_le_mul_iff_left₀ live).mp
    rw [identity]
    exact mul_le_mul_of_nonneg_left (add_le_add (net_bound g) (net_bound f))
      (sub_nonneg.mpr forward.le)

/-- Compare the two phase factors after one tick. Any common phase cancels. -/
def relative (g : Flow) : ℂ := g.wave 0 1 / f.wave 0 1

theorem relative_eq (g : Flow) :
    f.relative g = Complex.exp (-((g.rate - f.rate : ℝ) : ℂ) * I) := by
  rw [relative, wave, wave, ← Complex.exp_sub]
  push_cast
  congr 1
  ring

/-- Two momenta less than a whole turn apart resolve the mass without any
upper bound on energy. The two candidates must each keep one rest scale
across both momenta. One relative phase at one tick suffices. -/
theorem two_momenta (b c d : Flow)
    (hp : 0 ≤ f.net) (forward : f.net < b.net) (small : b.net - f.net < 2 * Real.pi)
    (low : f.net = c.net) (high : b.net = d.net)
    (firstMass : f.rest = b.rest) (secondMass : c.rest = d.rest)
    (phase : f.relative b = c.relative d) :
    f.rest = c.rest := by
  rw [relative_eq, relative_eq] at phase
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp phase
  have shifted : b.rate - f.rate = d.rate - c.rate - k * (2 * Real.pi) := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast at hk ⊢
    linear_combination -hk
  have a := f.rate_gap b hp forward firstMass
  have h := c.rate_gap d (low ▸ hp) (by rwa [← low, ← high]) secondMass
  rw [← low, ← high] at h
  have diff : b.rate - f.rate = d.rate - c.rate := by
    rcases lt_trichotomy k 0 with neg | zero | pos
    · have bound : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right bound Real.pi_pos.le]
    · simpa [zero] using shifted
    · have bound : (1 : ℝ) ≤ k := by exact_mod_cast pos
      nlinarith [mul_le_mul_of_nonneg_right bound Real.pi_pos.le]
  have sum : b.rate + f.rate = d.rate + c.rate := by
    apply mul_left_cancel₀ a.1.ne'
    conv_rhs => rw [diff]
    rw [mul_comm (_ - _), mul_comm (_ - _), ← sq_sub_sq, ← sq_sub_sq,
      b.shell, f.shell, d.shell, c.shell, firstMass, secondMass,
      high, low]
    ring
  have eq : f.rate = c.rate := by linarith
  apply (sq_eq_sq₀ (by unfold Flow.rest; positivity) (by unfold Flow.rest; positivity)).mp
  have shell := f.shell
  rw [eq, low] at shell
  linarith [c.shell]

end

end ToE.StandardModel.Particle.Flow
