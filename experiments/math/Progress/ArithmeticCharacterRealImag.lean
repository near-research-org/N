import FTN

/-! Real and imaginary coefficient projections preserve continuous Dirichlet
series extensions. They are coefficient projections, not taking the real part
of an L-series at a complex argument. -/
namespace Benchmarks.CharacterComponents
open Complex Set
open scoped ComplexConjugate

theorem term_conjugate (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => conj (a n)) s n = conj (LSeries.term a (conj s) n) := by
  by_cases hn : n = 0
  · subst n; simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast]

theorem LSeries_conjugate (a : ℕ → ℂ) (s : ℂ) :
    LSeries (fun n => conj (a n)) s = conj (LSeries a (conj s)) := by
  unfold LSeries
  rw [conj_tsum]
  exact tsum_congr fun n => term_conjugate a s n

theorem summable_conjugate {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a (conj s)) :
    LSeriesSummable (fun n => conj (a n)) s := by
  unfold LSeriesSummable at *
  change Summable (fun n => LSeries.term (fun n => conj (a n)) s n)
  simp_rw [term_conjugate]
  exact Complex.summable_conj.mpr ha

theorem real_coefficients (a : ℕ → ℂ) :
    (fun n => ((a n).re : ℂ)) = (1 / 2 : ℂ) • (a + fun n => conj (a n)) := by
  funext n
  apply Complex.ext <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

theorem imag_coefficients (a : ℕ → ℂ) :
    (fun n => ((a n).im : ℂ)) = (-I / 2 : ℂ) • (a - fun n => conj (a n)) := by
  funext n
  apply Complex.ext <;> simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

noncomputable def realExtension (G : ℂ → ℂ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (G s + conj (G (conj s)))
noncomputable def imagExtension (G : ℂ → ℂ) (s : ℂ) : ℂ :=
  (-I / 2 : ℂ) * (G s - conj (G (conj s)))

theorem conjugate_extension_continuous {G : ℂ → ℂ}
    (hG : ContinuousOn G {s | 1 ≤ s.re}) :
    ContinuousOn (fun s => conj (G (conj s))) {s | 1 ≤ s.re} := by
  exact continuous_conj.comp_continuousOn
    (hG.comp continuous_conj.continuousOn (fun s hs => by simpa using hs))

theorem realExtension_continuous {G : ℂ → ℂ}
    (hG : ContinuousOn G {s | 1 ≤ s.re}) :
    ContinuousOn (realExtension G) {s | 1 ≤ s.re} :=
  continuousOn_const.mul (hG.add (conjugate_extension_continuous hG))

theorem imagExtension_continuous {G : ℂ → ℂ}
    (hG : ContinuousOn G {s | 1 ≤ s.re}) :
    ContinuousOn (imagExtension G) {s | 1 ≤ s.re} :=
  continuousOn_const.mul (hG.sub (conjugate_extension_continuous hG))

theorem realExtension_eq {a : ℕ → ℂ} {G : ℂ → ℂ}
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (heq : EqOn G (LSeries a) {s | 1 < s.re}) :
    EqOn (realExtension G) (LSeries (fun n => ((a n).re : ℂ))) {s | 1 < s.re} := by
  intro s hs
  rw [real_coefficients, LSeries_smul,
    LSeries_add (hsum s hs) (summable_conjugate (hsum (conj s) (by simpa using hs))),
    LSeries_conjugate]
  simp only [realExtension, heq hs, heq (show conj s ∈ {s | 1 < s.re} by simpa using hs)]

theorem imagExtension_eq {a : ℕ → ℂ} {G : ℂ → ℂ}
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (heq : EqOn G (LSeries a) {s | 1 < s.re}) :
    EqOn (imagExtension G) (LSeries (fun n => ((a n).im : ℂ))) {s | 1 < s.re} := by
  intro s hs
  rw [imag_coefficients, LSeries_smul,
    LSeries_sub (hsum s hs) (summable_conjugate (hsum (conj s) (by simpa using hs))),
    LSeries_conjugate]
  simp only [imagExtension, heq hs, heq (show conj s ∈ {s | 1 < s.re} by simpa using hs)]

end Benchmarks.CharacterComponents

#print axioms Benchmarks.CharacterComponents.LSeries_conjugate
#print axioms Benchmarks.CharacterComponents.realExtension_continuous
#print axioms Benchmarks.CharacterComponents.imagExtension_continuous
#print axioms Benchmarks.CharacterComponents.realExtension_eq
#print axioms Benchmarks.CharacterComponents.imagExtension_eq
