import FTN
import MuPNT

/-!
# ε: the base of growth, built from the births

Proposal. `FTN.lean` is unchanged. Here `ε` is a constant, defined from FTN's own product with
no exponential in the definition: the limit of the `t`-th root of the product of the lifts.
The growth rate that `FTN.lean` calls `ε` is written `δ` here.

Proved: the limit exists and `ε` is the usual base (`ε_eq`); `ε` is the only base that is its own
rate of change (`eps_unique`); and FTN's turning, product and decay are all powers of `ε`.
Standard axioms only; the limit uses the prime number theorem from `MuPNT`.
-/

namespace N

open Filter Topology

/-- **ε, from the births.** The limit of the `t`-th root of the product of all lifts up to `t`. -/
noncomputable def ε : ℝ := limUnder atTop (fun t : ℕ => (product t : ℝ) ^ (1 / (t : ℝ)))

/-- The `t`-th root of the product tends to the base of the exponential. -/
theorem tendsto_root_product :
    Tendsto (fun t : ℕ => (product t : ℝ) ^ (1 / (t : ℝ))) atTop (𝓝 (Real.exp 1)) := by
  have hpsi : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one
      (u := Chebyshev.psi) (v := fun x : ℝ => x) (l := atTop)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => hx.ne')).mp WeakPNT''
    exact h
  have hnat : Tendsto (fun t : ℕ => Chebyshev.psi (t : ℝ) / (t : ℝ)) atTop (𝓝 1) :=
    hpsi.comp tendsto_natCast_atTop_atTop
  have hexp := (Real.continuous_exp.tendsto 1).comp hnat
  refine hexp.congr fun t => ?_
  have hpos : (0 : ℝ) < product t := by exact_mod_cast product_pos t
  simp only [Function.comp]
  rw [Real.rpow_def_of_pos hpos, log_product]
  congr 1
  ring

/-- **ε is the base of the exponential.** -/
theorem ε_eq : ε = Real.exp 1 := tendsto_root_product.limUnder_eq

theorem ε_pos : 0 < ε := by rw [ε_eq]; exact Real.exp_pos 1

/-- Growing: a real power of ε is the exponential. -/
theorem eps_rpow (x : ℝ) : ε ^ x = Real.exp x := by rw [ε_eq, Real.exp_one_rpow]

/-- Turning and growing together: a complex power of ε is the exponential. -/
theorem eps_cpow (z : ℂ) : (ε : ℂ) ^ z = Complex.exp z := by
  have h1 : ((ε : ℝ) : ℂ) = Complex.exp 1 := by rw [ε_eq]; simp
  have hne : Complex.exp 1 ≠ 0 := Complex.exp_ne_zero 1
  rw [h1, Complex.cpow_def_of_ne_zero hne,
    Complex.log_exp (by simp; exact Real.pi_pos) (by simp; exact Real.pi_pos.le), one_mul]

/-- **ε is its own rate of change.** -/
theorem eps_hasDerivAt (x : ℝ) : HasDerivAt (fun x : ℝ => ε ^ x) (ε ^ x) x := by
  have h := (Real.hasStrictDerivAt_const_rpow ε_pos x).hasDerivAt
  have hlog : Real.log ε = 1 := by rw [ε_eq, Real.log_exp]
  rwa [hlog, mul_one] at h

/-- The rate of change of any base `b` is `log b` times itself: below `ε` slower than itself,
above `ε` faster. -/
theorem base_hasDerivAt {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun x : ℝ => b ^ x) (b ^ x * Real.log b) x :=
  (Real.hasStrictDerivAt_const_rpow hb x).hasDerivAt

/-- **Only ε.** A positive base is its own rate of change exactly when it is ε. -/
theorem eps_unique {b : ℝ} (hb : 0 < b) :
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => b ^ x) (b ^ x) x) ↔ b = ε := by
  constructor
  · intro h
    have h0 := (base_hasDerivAt hb 0).unique (h 0)
    simp only [Real.rpow_zero, one_mul] at h0
    rw [ε_eq, ← Real.exp_log hb, h0]
  · rintro rfl
    exact eps_hasDerivAt

/-- A ball is ε turning: `ball p t = ε^(i·τ·t/p)`. -/
theorem ball_eq_eps (p : ℕ) (t : ℝ) : ball p t = (ε : ℂ) ^ (Complex.I * τ * t / p) := by
  rw [eps_cpow]; rfl

/-- The product is ε growing: `product t = ε^ψ(t)`. -/
theorem product_eq_eps (t : ℕ) : (product t : ℝ) = ε ^ Chebyshev.psi t := by
  have hpos : (0 : ℝ) < product t := by exact_mod_cast product_pos t
  rw [eps_rpow, ← log_product, Real.exp_log hpos]

/-- The sway's law in powers of ε, with the growth rate written `δ`. -/
theorem swayAt_iff_eps (δ : ℝ) : SwayAt δ ↔ MeasureTheory.IntegrableOn
    (fun u : ℝ => ((walk ⌊ε ^ u⌋₊ : ℝ) / ε ^ (u / 2)) ^ 2 * ε ^ (-2 * δ * u)) (Set.Ioi 0) := by
  unfold SwayAt sway
  simp only [eps_rpow]

end N

#print axioms N.ε_eq
#print axioms N.eps_unique
#print axioms N.ball_eq_eps
#print axioms N.product_eq_eps
#print axioms N.swayAt_iff_eps
