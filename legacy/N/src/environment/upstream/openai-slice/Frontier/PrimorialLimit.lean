import Frontier.PrimeBridges
import ProofConstruction.FloorExamples
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
The exact interface from the prime number theorem to the user's primorial-root
completion. The local theorem retains PNT as an explicit hypothesis; a separate
upstream application supplies the independently proved PNT. Finite stages are
not identified with e.
-/
namespace Frontier.PrimorialLimit
open ProofConstruction AllSyntax RHSerialization.Native PrimeBridges Filter
open scoped Topology
noncomputable section

def ePrimeTerm : Term := .completion (fun k => primorialRootTerm (primeStage k))

theorem log_primorialRoot (n : ℕ) (hn : 0 < n) :
    Real.log (primorialRootValue n) = Chebyshev.theta (n : ℝ) / n := by
  have h := log_primorialRoot_sub_one n hn
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sub_div, div_self hne] at h
  linarith

theorem primorialRoot_eq_exp (n : ℕ) (hn : 0 < n) :
    primorialRootValue n = Real.exp (Chebyshev.theta (n : ℝ) / n) := by
  rw [← log_primorialRoot n hn, Real.exp_log (primorialRootValue_pos n)]

theorem prime_theta_ratio_tendsto
    (pnt : Asymptotics.IsEquivalent atTop Chebyshev.theta (fun x : ℝ => x)) :
    Tendsto (fun k : ℕ => Chebyshev.theta (primeStage k : ℝ) / (primeStage k : ℝ))
      atTop (𝓝 1) := by
  have hne : ∀ᶠ x : ℝ in atTop, (fun x : ℝ => x) x ≠ 0 :=
    eventually_atTop.mpr ⟨1, fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)⟩
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp pnt
  exact h.comp ((tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp FloorExamples.prime_stages_cofinal)

theorem ePrime_derives_of_pnt (z : ℂ)
    (pnt : Asymptotics.IsEquivalent atTop Chebyshev.theta (fun x : ℝ => x)) :
    Derives z ePrimeTerm (Real.exp 1 : ℂ) := by
  have hp (k : ℕ) : 0 < primeStage k := (primeStage_prime k).pos
  have hlim : Tendsto (fun k : ℕ => primorialRootValue (primeStage k))
      atTop (𝓝 (Real.exp 1)) := by
    simpa only [primorialRoot_eq_exp _ (hp _), Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp (prime_theta_ratio_tendsto pnt)
  exact .completion (fun k => primorialRoot_derives z (primeStage k) (hp k))
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)

end
end Frontier.PrimorialLimit
