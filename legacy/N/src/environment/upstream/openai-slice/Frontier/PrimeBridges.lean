import ProofConstruction.AllSyntax
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto

/-!
Prime constructions connected to existing analytic theorems.

Every displayed operation below is an existing AllSyntax constructor. Natural
operands are factored into prime rings; no composite primitive ring, logarithm
primitive, or zeta primitive is introduced. A completion always contains its
actual stage family and a convergence proof. In particular, the finite
primorial roots are not silently completed to e: that would require PNT.
-/
namespace Frontier.PrimeBridges
open ProofConstruction ProofConstruction.AllSyntax RHSerialization.Native
open Filter
open scoped Topology
noncomputable section

/-- A natural operand expressed through prime rings and the unit/null cases. -/
def natTerm (n : ℕ) : Term := ofExpr (factoredNatural n)

theorem natTerm_derives (z : ℂ) (n : ℕ) : Derives z (natTerm n) (n : ℂ) := by
  apply legacy_derivation
  simpa only [factoredNatural_value] using
    Evaluation.complete z (factoredNatural n) (factoredNatural_defined z n)

def minusOne : Term := .click (-1) AllSyntax.unit

theorem minusOne_derives (z : ℂ) : Derives z minusOne (-1) := by
  simpa only [minusOne, Int.cast_neg, Int.cast_one, div_one] using
    Derives.click (z := z) (-1) (unit_derives z) one_ne_zero

/-- The degree and the whole accumulated prime product retain separate scopes. -/
def primorialRootTerm (n : ℕ) : Term :=
  .root (natTerm n) (natTerm (primorial n))

def primorialRootValue (n : ℕ) : ℝ :=
  (primorial n : ℝ) ^ (n : ℝ)⁻¹

theorem primorialRoot_derives (z : ℂ) (n : ℕ) (hn : 0 < n) :
    Derives z (primorialRootTerm n) (primorialRootValue n : ℂ) := by
  have hdegree : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hoperand : (primorial n : ℂ) ≠ 0 := by
    exact_mod_cast (primorial_pos n).ne'
  simpa only [primorialRootTerm, primorialRootValue, Complex.ofReal_cpow
    (show (0 : ℝ) ≤ primorial n by positivity), Complex.ofReal_inv,
    Complex.ofReal_natCast] using
    Derives.root (natTerm_derives z n) (natTerm_derives z (primorial n))
      (show RootDomain (n : ℂ) (primorial n : ℂ) from ⟨hdegree, Or.inl hoperand⟩)

theorem primorialRootValue_pos (n : ℕ) : 0 < primorialRootValue n :=
  Real.rpow_pos_of_pos (by exact_mod_cast primorial_pos n) _

/-- Exact finite error identity. This is not an asymptotic or a PNT premise. -/
theorem log_primorialRoot_sub_one (n : ℕ) (hn : 0 < n) :
    Real.log (primorialRootValue n) - 1 =
      (Chebyshev.theta (n : ℝ) - n) / n := by
  rw [primorialRootValue, Real.log_rpow (by exact_mod_cast primorial_pos n)]
  have ht : Chebyshev.theta (n : ℝ) = Real.log (primorial n : ℝ) := by
    simpa only [Nat.floor_natCast] using Chebyshev.theta_eq_log_primorial (n : ℝ)
  rw [← ht]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- A bound inherited from Chebyshev; it does not assert convergence to e. -/
theorem log_primorialRoot_le_log_four (n : ℕ) (hn : 0 < n) :
    Real.log (primorialRootValue n) ≤ Real.log 4 := by
  have he := log_primorialRoot_sub_one n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn'.le
  have hdiv : Chebyshev.theta (n : ℝ) / n ≤ Real.log 4 :=
    (div_le_iff₀ hn').mpr ht
  rw [sub_div, div_self hn'.ne'] at he
  linarith

def primorialRootConstruction (z : ℂ) (n : ℕ) (hn : 0 < n) : Construction z :=
  ⟨primorialRootTerm n, primorialRootValue n, primorialRoot_derives z n hn⟩

def spinList : List Term → Term
  | [] => AllSyntax.unit
  | a :: rest => .spin a (spinList rest)

def windList : List Term → Term
  | [] => AllSyntax.zero
  | a :: rest => .wind a (windList rest)

theorem spinList_derives (z : ℂ) (xs : List ℕ) (terms : ℕ → Term) (values : ℕ → ℂ)
    (h : ∀ n ∈ xs, Derives z (terms n) (values n)) :
    Derives z (spinList (xs.map terms)) (xs.map values).prod := by
  induction xs with
  | nil => exact unit_derives z
  | cons n xs ih =>
    exact .spin (h n (by simp)) (ih (fun k hk => h k (by simp [hk])))

theorem windList_derives (z : ℂ) (xs : List ℕ) (terms : ℕ → Term) (values : ℕ → ℂ)
    (h : ∀ n ∈ xs, Derives z (terms n) (values n)) :
    Derives z (windList (xs.map terms)) (xs.map values).sum := by
  induction xs with
  | nil => exact zero_derives z
  | cons n xs ih =>
    exact .wind (h n (by simp)) (ih (fun k hk => h k (by simp [hk])))

/-- `1 / (1 - 1 / p^input)`, including the whole denominator's scope. -/
def eulerFactorTerm (p : ℕ) : Term :=
  .click 1 (.wind AllSyntax.unit (.click (-1) (.power (natTerm p) .input)))

theorem eulerFactor_derives (z : ℂ) (hz : 1 < z.re) (p : ℕ) (hp : p.Prime) :
    Derives z (eulerFactorTerm p) ((1 - (p : ℂ) ^ (-z))⁻¹) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpow := Derives.power (natTerm_derives z p) (Derives.input (z := z))
    (show PowerDomain (p : ℂ) z from Or.inl hp0)
  have hneg := Derives.click (-1) hpow (Complex.cpow_ne_zero_iff.mpr (Or.inl hp0))
  have hden : Derives z (.wind AllSyntax.unit (.click (-1) (.power (natTerm p) .input)))
      (1 - (p : ℂ) ^ (-z)) := by
    simpa only [Int.cast_neg, Int.cast_one, neg_div, one_div, Complex.cpow_neg,
      sub_eq_add_neg] using Derives.wind (unit_derives z) hneg
  simpa only [eulerFactorTerm, Int.cast_one, one_div] using
    Derives.click 1 hden (Complex.one_sub_prime_cpow_ne_zero hp hz)

def eulerPartialTerm (n : ℕ) : Term :=
  spinList ((Nat.primesBelow n).toList.map eulerFactorTerm)

theorem eulerPartial_derives (z : ℂ) (hz : 1 < z.re) (n : ℕ) :
    Derives z (eulerPartialTerm n)
      (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-z))⁻¹) := by
  have h := spinList_derives z (Nat.primesBelow n).toList eulerFactorTerm
    (fun p => (1 - (p : ℂ) ^ (-z))⁻¹) (fun p hp =>
      eulerFactor_derives z hz p (Nat.mem_primesBelow.mp (Finset.mem_toList.mp hp)).2)
  simpa only [eulerPartialTerm, ← List.prod_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset] using h

def eulerCompletedTerm : Term := .completion eulerPartialTerm

/-- This is a construction theorem, with every finite reciprocal domain proved. -/
theorem eulerCompleted_derives (z : ℂ) (hz : 1 < z.re) :
    Derives z eulerCompletedTerm (riemannZeta z) :=
  .completion (eulerPartial_derives z hz) (riemannZeta_eulerProduct hz)

def eulerConstruction (z : ℂ) (hz : 1 < z.re) : Construction z :=
  ⟨eulerCompletedTerm, riemannZeta z, eulerCompleted_derives z hz⟩

/-- At a selected prime p, the accumulated product includes every q ≤ p. -/
def eulerPrimeCutoffTerm (p : ℕ) : Term := eulerPartialTerm (p + 1)

theorem eulerPrimeCutoff_derives (z : ℂ) (hz : 1 < z.re) (p : ℕ) :
    Derives z (eulerPrimeCutoffTerm p)
      (∏ q ∈ Nat.primesLE p, (1 - (q : ℂ) ^ (-z))⁻¹) :=
  eulerPartial_derives z hz (p + 1)

def eulerPrimeCompletedTerm : Term :=
  .completion (fun k => eulerPrimeCutoffTerm (primeStage k))

/-- The outer stage selects an actual prime; the inner spin accumulates all primes up to it. -/
theorem eulerPrimeCompleted_derives (z : ℂ) (hz : 1 < z.re) :
    Derives z eulerPrimeCompletedTerm (riemannZeta z) := by
  have hp : Tendsto primeStage atTop atTop :=
    (Nat.nth_strictMono
      (Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime)).tendsto_atTop
  exact Derives.completion (fun k => eulerPrimeCutoff_derives z hz (primeStage k))
    ((riemannZeta_eulerProduct hz).comp ((tendsto_add_atTop_nat 1).comp hp))

/-- Finite logarithm approximant `(k+1) * (root_(k+1) operand - 1)`. -/
def logApproxTerm (operand : Term) (k : ℕ) : Term :=
  .spin (natTerm (k + 1)) (.wind (.root (natTerm (k + 1)) operand) minusOne)

def logApproxValue (x : ℝ) (k : ℕ) : ℝ :=
  (k + 1 : ℕ) * (x ^ ((k + 1 : ℕ) : ℝ)⁻¹ - 1)

theorem logApprox_derives (z : ℂ) (operand : Term) (x : ℝ)
    (hx : 0 < x) (hoperand : Derives z operand (x : ℂ)) (k : ℕ) :
    Derives z (logApproxTerm operand k) (logApproxValue x k : ℂ) := by
  have hdegree : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hroot : Derives z (.root (natTerm (k + 1)) operand)
      ((x ^ ((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_cpow hx.le, Complex.ofReal_inv, Complex.ofReal_natCast] using
      Derives.root (natTerm_derives z (k + 1)) hoperand
        (show RootDomain ((k + 1 : ℕ) : ℂ) (x : ℂ) from ⟨hdegree, Or.inl hx0⟩)
  simpa only [logApproxTerm, logApproxValue, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one, sub_eq_add_neg, Complex.ofReal_add,
    Complex.ofReal_neg] using
    Derives.spin (natTerm_derives z (k + 1))
      (Derives.wind hroot (minusOne_derives z))

theorem logApprox_tendsto (x : ℝ) (hx : 0 < x) :
    Tendsto (logApproxValue x) atTop (𝓝 (Real.log x)) := by
  change Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) *
    (x ^ ((k + 1 : ℕ) : ℝ)⁻¹ - 1)) atTop (𝓝 (Real.log x))
  have htop : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp htop
  simpa only [Function.comp_def, inv_inv, logApproxValue] using
    (tendsto_rpow_sub_one_log hx).comp hinv

/-- Logarithm is a nested construction, not an added atomic constant. -/
def logTerm (operand : Term) : Term := .completion (logApproxTerm operand)

theorem logTerm_derives (z : ℂ) (operand : Term) (x : ℝ)
    (hx : 0 < x) (hoperand : Derives z operand (x : ℂ)) :
    Derives z (logTerm operand) (Real.log x : ℂ) := by
  apply Derives.completion (fun k => logApprox_derives z operand x hx hoperand k)
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (logApprox_tendsto x hx)

def thetaTerm (n : ℕ) : Term := logTerm (natTerm (primorial n))

theorem thetaTerm_derives (z : ℂ) (n : ℕ) :
    Derives z (thetaTerm n) (Chebyshev.theta (n : ℝ) : ℂ) := by
  have h := logTerm_derives z (natTerm (primorial n)) (primorial n : ℝ)
    (by exact_mod_cast primorial_pos n) (natTerm_derives z (primorial n))
  have ht : Chebyshev.theta (n : ℝ) = Real.log (primorial n : ℝ) := by
    simpa only [Nat.floor_natCast] using Chebyshev.theta_eq_log_primorial (n : ℝ)
  simpa only [thetaTerm, ht] using h

def primorialLogErrorTerm (n : ℕ) : Term :=
  .wind (logTerm (primorialRootTerm n)) minusOne

def thetaErrorTerm (n : ℕ) : Term :=
  .spin (.wind (thetaTerm n) (.click (-(n : Int)) AllSyntax.unit)) (.click 1 (natTerm n))

theorem primorialLogError_derives (z : ℂ) (n : ℕ) (hn : 0 < n) :
    Derives z (primorialLogErrorTerm n)
      (((Chebyshev.theta (n : ℝ) - n) / n : ℝ) : ℂ) := by
  have h := Derives.wind
    (logTerm_derives z (primorialRootTerm n) (primorialRootValue n)
      (primorialRootValue_pos n) (primorialRoot_derives z n hn))
    (minusOne_derives z)
  rw [← log_primorialRoot_sub_one n hn]
  simpa only [primorialLogErrorTerm, Complex.ofReal_sub, Complex.ofReal_one,
    sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_neg] using h

theorem thetaError_derives (z : ℂ) (n : ℕ) (hn : 0 < n) :
    Derives z (thetaErrorTerm n)
      (((Chebyshev.theta (n : ℝ) - n) / n : ℝ) : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hneg : Derives z (.click (-(n : Int)) AllSyntax.unit) (-(n : ℂ)) := by
    simpa only [Int.cast_neg, Int.cast_natCast, div_one] using
      Derives.click (-(n : Int)) (unit_derives z) one_ne_zero
  have hinv : Derives z (.click 1 (natTerm n)) (n : ℂ)⁻¹ := by
    simpa only [Int.cast_one, one_div] using Derives.click 1 (natTerm_derives z n) hn0
  simpa only [thetaErrorTerm, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_natCast, sub_eq_add_neg, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_inv] using
    Derives.spin (Derives.wind (thetaTerm_derives z n) hneg) hinv

/-- Both sides retain complete native trees and obtain exactly one shared value. -/
theorem primorialLogError_equation (z : ℂ) (n : ℕ) (hn : 0 < n) :
    Equation z (primorialLogErrorTerm n) (thetaErrorTerm n) :=
  .common (primorialLogError_derives z n hn) (thetaError_derives z n hn)

/-- A prime-power weight uses the logarithm construction of its actual prime. -/
def mangoldtTerm (n : ℕ) : Term :=
  if IsPrimePow n then logTerm (natTerm n.minFac) else AllSyntax.zero

theorem mangoldtTerm_derives (z : ℂ) (n : ℕ) :
    Derives z (mangoldtTerm n) (ArithmeticFunction.vonMangoldt n : ℂ) := by
  classical
  by_cases hn : IsPrimePow n
  · simpa only [mangoldtTerm, hn, ite_true, ArithmeticFunction.vonMangoldt_apply] using
      logTerm_derives z (natTerm n.minFac) (n.minFac : ℝ)
        (by exact_mod_cast Nat.minFac_pos n) (natTerm_derives z n.minFac)
  · simpa only [mangoldtTerm, hn, ite_false, ArithmeticFunction.vonMangoldt_apply,
      Complex.ofReal_zero] using zero_derives z

/-- The zero index is explicitly null; it never constructs a reciprocal of zero. -/
def mangoldtQuotientTerm (n : ℕ) : Term :=
  if n = 0 then AllSyntax.zero else
    .spin (mangoldtTerm n) (.click 1 (.power (natTerm n) .input))

theorem mangoldtQuotient_derives (z : ℂ) (n : ℕ) :
    Derives z (mangoldtQuotientTerm n)
      (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) z n) := by
  by_cases hn : n = 0
  · subst n
    simpa [mangoldtQuotientTerm] using zero_derives z
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpower := Derives.power (natTerm_derives z n) (Derives.input (z := z))
      (show PowerDomain (n : ℂ) z from Or.inl hn0)
    have hinv := Derives.click 1 hpower (Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))
    simpa only [mangoldtQuotientTerm, ite_eq_right hn, LSeries.term_of_ne_zero hn,
      Int.cast_one, one_div, div_eq_mul_inv, one_mul] using
      Derives.spin (mangoldtTerm_derives z n) hinv

def mangoldtPartialTerm (n : ℕ) : Term :=
  windList ((List.range n).map mangoldtQuotientTerm)

theorem mangoldtPartial_derives (z : ℂ) (n : ℕ) :
    Derives z (mangoldtPartialTerm n)
      (∑ k ∈ Finset.range n,
        LSeries.term (fun j => (ArithmeticFunction.vonMangoldt j : ℂ)) z k) := by
  have h := windList_derives z (List.range n) mangoldtQuotientTerm
    (LSeries.term (fun j => (ArithmeticFunction.vonMangoldt j : ℂ)) z)
    (fun k _ => mangoldtQuotient_derives z k)
  simpa only [mangoldtPartialTerm, ← List.sum_toFinset _ (show (List.range n).Nodup from
    List.nodup_range),
    List.toFinset_range] using h

def mangoldtCompletedTerm : Term := .completion mangoldtPartialTerm

/-- Native prime-power logarithmic weights sum to the analytic logarithmic derivative.
The outer completion requires Re(z)>1; every nested logarithm was constructed above. -/
theorem mangoldtCompleted_derives (z : ℂ) (hz : 1 < z.re) :
    Derives z mangoldtCompletedTerm (-deriv riemannZeta z / riemannZeta z) := by
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt hz
  have h : Derives z mangoldtCompletedTerm
      (LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) z) :=
    .completion (mangoldtPartial_derives z) hs.hasSum.tendsto_sum_nat
  simpa only [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz] using h

def mangoldtConstruction (z : ℂ) (hz : 1 < z.re) : Construction z :=
  ⟨mangoldtCompletedTerm, -deriv riemannZeta z / riemannZeta z,
    mangoldtCompleted_derives z hz⟩

#print axioms primorialRoot_derives
#print axioms log_primorialRoot_sub_one
#print axioms log_primorialRoot_le_log_four
#print axioms eulerPartial_derives
#print axioms eulerCompleted_derives
#print axioms eulerPrimeCompleted_derives
#print axioms logTerm_derives
#print axioms primorialLogError_equation
#print axioms mangoldtQuotient_derives
#print axioms mangoldtCompleted_derives

end
end Frontier.PrimeBridges
