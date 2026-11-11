import FTNLaplaceGap
import FTNDistanceEquality

/-!
# The PDE in FTN's power syntax

The other files state the PDE with ordinary real rates. This file writes it
with power expressions. The integral's result is recorded as an amount next
to τ; each derivative is a power expression; the PDE is a written equality
between power expressions. In these displayed expressions there is no
derivative marker, no product of two variable coefficients and no new base.
The integral itself is defined in `FTNSwayPDE` with ordinary products and the
ordinary exponential; only its result is written as a power.

`PDE` is the gap's equation: one equation for one quantity. `RatePairPDE` is
the pair of first-derivative equalities between the integral's two parts. On
the gap's range it holds exactly when RH does (`FTNRangeGap.RH_iff_ratePairGap`);
the two forms are not proved equivalent pair by pair.
-/
namespace FTNGapPDE
open FTNNative FTNSwayPDE
open scoped FTNSurfaceSyntax FTNDistanceEquality

/-- The integral's result at the variables `t` (not a number of turns: it sets
the decay) and `u` (the number of turns in `ε^(u·τ)`): its two parts, each
recorded as the amount next to τ. -/
noncomputable def integral (t u : ℝ) : Expression × Expression :=
  (ε^((part₁ t u)·τ), ε^((part₂ t u)·τ))

theorem integral_fst_amount (t u : ℝ) : (integral t u).1.epsilonAmount = part₁ t u := by
  simp [integral, epsilon_amount]

theorem integral_snd_amount (t u : ℝ) : (integral t u).2.epsilonAmount = part₂ t u := by
  simp [integral, epsilon_amount]

/-! ## The PDE: one equation for the integral's first part -/

/-- The second rates of the integral's first part at one pair of variables,
each written as a power expression: `r₁` is the rate of its rate varying `t`
(with `u` fixed), `r₂` is the rate of its rate varying `u` (with `t` fixed).
The first part is twice continuously differentiable near the pair. -/
def SecondRatesAt (t u : ℝ) (r₁ r₂ : Expression) : Prop :=
  ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (integral p.1 p.2).1.epsilonAmount) (t, u) ∧
    deriv (fun x => deriv (fun y => (integral y u).1.epsilonAmount) x) t = r₁.epsilonAmount ∧
    deriv (fun y => deriv (fun z => (integral t z).1.epsilonAmount) y) u = r₂.epsilonAmount

/-- **The PDE at one pair of variables, in power syntax.**

    second derivative, changing t:  ε^(g·τ)
    second derivative, changing u:  ε^(h·τ)

    ε^((g + h)·τ) = ε^(0·τ)

`SecondRatesAt` also requires the first part to be twice continuously
differentiable near the pair. For this integral that requirement carries the
whole content: see `FTNNarrowing`. -/
def PDE (t u : ℝ) : Prop :=
  ∃ g h : ℝ, SecondRatesAt t u (ε^(g·τ)) (ε^(h·τ)) ∧ ε^((g + h)·τ) = ε^(0·τ)

/-- The power-syntax PDE is exactly the Laplace equation of `FTNLaplaceGap`. -/
theorem pde_iff (t u : ℝ) : PDE t u ↔ FTNLaplaceGap.LaplaceAt t u := by
  unfold PDE SecondRatesAt FTNLaplaceGap.LaplaceAt
  simp only [integral_fst_amount, epsilon_amount]
  constructor
  · rintro ⟨g, h, ⟨hC, h1, h2⟩, hs⟩
    have hs' : g + h = 0 := by simpa [DistanceEq, epsilon_amount] using hs
    exact ⟨hC, by rw [h1, h2]; exact hs'⟩
  · rintro ⟨hC, hE⟩
    refine ⟨_, _, ⟨hC, rfl, rfl⟩, ?_⟩
    show DistanceEq _ _
    simpa [DistanceEq, epsilon_amount] using hE

/-! ## The pair of first-derivative equalities -/

/-- The first rates of the integral's two parts at one pair of variables, each
written as a power expression. Varying `t` (with `u` fixed) the two parts
change at rates `r₁` and `r₂`; varying `u` (with `t` fixed) they change at
rates `r₃` and `r₄`. This is one joint rate, not four unrelated ones. -/
def RatesAt (t u : ℝ) (r₁ r₂ r₃ r₄ : Expression) : Prop :=
  HasFDerivAt
    (fun p : ℝ × ℝ => ((integral p.1 p.2).1.epsilonAmount, (integral p.1 p.2).2.epsilonAmount))
    ((r₁.epsilonAmount • ContinuousLinearMap.fst ℝ ℝ ℝ +
        r₃.epsilonAmount • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (r₂.epsilonAmount • ContinuousLinearMap.fst ℝ ℝ ℝ +
        r₄.epsilonAmount • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (t, u)

/-- **The pair form.**

    vary t:  ε^(a·τ)   ε^(b·τ)
    vary u:  ε^(c·τ)   ε^(d·τ)

    ε^(a·τ) = ε^(d·τ)        ε^(c·τ) = ε^((-b)·τ)
-/
def RatePairPDE (t u : ℝ) : Prop :=
  ∃ a b c d : ℝ,
    RatesAt t u (ε^(a·τ)) (ε^(b·τ)) (ε^(c·τ)) (ε^(d·τ)) ∧
      ε^(a·τ) = ε^(d·τ) ∧ ε^(c·τ) = ε^((-b)·τ)

/-- The power-syntax pair form is exactly `FTNSwayPDE.PDEAt`. -/
theorem ratePairPDE_iff (t u : ℝ) : RatePairPDE t u ↔ PDEAt t u := by
  constructor
  · rintro ⟨a, b, c, d, hr, had, hcb⟩
    have had' : a = d := by simpa [DistanceEq, epsilon_amount] using had
    have hcb' : c = -b := by simpa [DistanceEq, epsilon_amount] using hcb
    refine ⟨a, b, ?_⟩
    unfold RatesAt at hr
    simp only [integral_fst_amount, integral_snd_amount, epsilon_amount] at hr
    have hL : rates a b =
        ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (b • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      subst had' hcb'
      apply ContinuousLinearMap.ext
      intro p
      apply Prod.ext
      · simp [rates]
        ring
      · simp [rates]
    rw [hL]
    exact hr
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, -b, a, ?_, ?_, ?_⟩
    · unfold RatesAt
      simp only [integral_fst_amount, integral_snd_amount, epsilon_amount]
      have hL : rates a b =
          ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + (-b) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            (b • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
        apply ContinuousLinearMap.ext
        intro p
        apply Prod.ext
        · simp [rates]
          ring
        · simp [rates]
      rw [← hL]
      exact h
    · show DistanceEq (ε^(a·τ)) (ε^(a·τ))
      rfl
    · show DistanceEq (ε^((-b)·τ)) (ε^((-b)·τ))
      rfl

end FTNGapPDE
#print axioms FTNGapPDE.pde_iff
#print axioms FTNGapPDE.ratePairPDE_iff
