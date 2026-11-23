import FTN

/-!
Exact semantics of the current history rule, relevant to interpreting the
arbitrary input data quantified by the geometric and physical benchmarks.
These results concern fixed character and fixed tick. They do not rule out
encoding inputs in characters, times, observables, or a richer interpretation.
-/
namespace Benchmarks.Geometry

abbrev Frame := ℕ × Quaternion ℝ × Quaternion ℝ × ℂ
abbrev History := List Frame

/-- At a fixed character and tick, the rule has exactly one reachable history. -/
theorem history_unique_of_length {q : ℕ} {χ : DirichletCharacter ℂ q}
    {a b : History} (ha : N.Isomorphism χ a) (hb : N.Isomorphism χ b)
    (hlen : a.length = b.length) : a = b := by
  induction ha generalizing b with
  | bigbang =>
    have hz : b.length = 0 := by simpa using hlen.symm
    exact (List.eq_nil_of_length_eq_zero hz).symm
  | @next a ha ih =>
    cases hb with
    | bigbang => simp at hlen
    | @next b hb =>
      simp only [List.length_append, List.length_singleton] at hlen
      have he : a = b := ih hb (by omega)
      subst b
      rfl

/-- The constructor supplies a history at every tick, so uniqueness is not
caused by an empty reachability predicate. -/
theorem history_exists_at {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ∃ h : History, N.Isomorphism χ h ∧ h.length = n := by
  induction n with
  | zero => exact ⟨[], .bigbang, rfl⟩
  | succ n ih =>
    obtain ⟨h, hh, hl⟩ := ih
    exact ⟨_, .next hh, by simp [hl]⟩

/-- No single reading of that unique state can realize two distinct data at
the same fixed tick and character. This is an obstruction to a proposed
encoding with all of those choices held fixed, not to all interpretations. -/
theorem no_fixed_reading_realizes_all {V : Type*} [Nontrivial V]
    {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (read : History → V) :
    ¬ ∀ v : V, ∃ h : History, N.Isomorphism χ h ∧ h.length = n ∧ read h = v := by
  intro hall
  obtain ⟨v, w, hvw⟩ := exists_pair_ne V
  obtain ⟨a, ha, hla, hva⟩ := hall v
  obtain ⟨b, hb, hlb, hwb⟩ := hall w
  have he : a = b := history_unique_of_length ha hb (hla.trans hlb.symm)
  subst b
  exact hvw (hva.symm.trans hwb)

/-- Even allowing every finite tick gives only countably many reachable
histories at a fixed character. A continuum interpretation therefore cannot
identify real points bijectively with those histories without another
construction, such as limits. -/
theorem reachable_histories_countable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Countable {h : History // N.Isomorphism χ h} := by
  have hi : Function.Injective
      (fun h : {h : History // N.Isomorphism χ h} => h.val.length) := by
    intro a b hab
    apply Subtype.ext
    exact history_unique_of_length a.property b.property hab
  exact hi.countable

/-- This excludes only a surjection from finite reached histories at a fixed
character onto all reals. Approximation, limits, varying characters and other
interpretations are not excluded. -/
theorem no_real_surjection_from_finite_histories {q : ℕ}
    (χ : DirichletCharacter ℂ q)
    (read : {h : History // N.Isomorphism χ h} → ℝ) :
    ¬ Function.Surjective read := by
  letI := reachable_histories_countable χ
  exact not_surjective_countable_uncountable read

end Benchmarks.Geometry

#print axioms Benchmarks.Geometry.history_unique_of_length
#print axioms Benchmarks.Geometry.history_exists_at
#print axioms Benchmarks.Geometry.no_fixed_reading_realizes_all
#print axioms Benchmarks.Geometry.reachable_histories_countable
#print axioms Benchmarks.Geometry.no_real_surjection_from_finite_histories
