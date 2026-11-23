import FTN

/-! Exact finite-difference operator used by spectrum.py. The mesh, reduced
mass, radial potential and boundary condition are specified model choices.
This proves finite-operator mathematics, not a continuum approximation theorem
or a selection of the physical Hamiltonian from N.Isomorphism. -/
namespace Physics.ParticleSpectrum.Operator

noncomputable def kineticCoefficient (hc reducedMass meshWidth : ℝ) : ℝ :=
  (hc^2/(2*reducedMass))/meshWidth^2

theorem kinetic_coefficient_positive (hc reducedMass meshWidth : ℝ)
    (hhc : hc ≠ 0) (hm : 0 < reducedMass) (hh : meshWidth ≠ 0) :
    0 < kineticCoefficient hc reducedMass meshWidth := by
  unfold kineticCoefficient
  exact div_pos (div_pos (sq_pos_of_ne_zero hhc) (by positivity)) (sq_pos_of_ne_zero hh)

/-- spectrum.py uses alpha = (hbar c)^2/(2 mu h^2). The effective diagonal
potential includes the centrifugal term and the selected Cornell potential. -/
noncomputable def hamiltonian (n : ℕ) (α : ℝ) (V : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i = j then 2*α + V i
  else if i.val+1 = j.val ∨ j.val+1 = i.val then -α else 0

theorem hamiltonian_symmetric (n : ℕ) (α : ℝ) (V : Fin n → ℝ) :
    (hamiltonian n α V).transpose = hamiltonian n α V := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [hamiltonian]
  · simp only [Matrix.transpose_apply, hamiltonian, h, Ne.symm h, ↓reduceIte]
    simp only [or_comm]

theorem hamiltonian_hermitian (n : ℕ) (α : ℝ) (V : Fin n → ℝ) :
    (hamiltonian n α V).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hamiltonian_symmetric]

theorem diagonal_entry (n : ℕ) (α : ℝ) (V : Fin n → ℝ) (i : Fin n) :
    hamiltonian n α V i i = 2*α + V i := by simp [hamiltonian]

theorem adjacent_entry (n : ℕ) (α : ℝ) (V : Fin n → ℝ) (i j : Fin n)
    (h : i.val+1 = j.val) : hamiltonian n α V i j = -α := by
  have hne : i ≠ j := by intro hh; subst j; omega
  simp [hamiltonian, hne, h]

/-- Every row has at most two off-diagonal entries, each of magnitude alpha. -/
theorem off_diagonal_radius_bound (n : ℕ) (α : ℝ) (hα : 0 ≤ α)
    (V : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, ‖hamiltonian n α V i j‖ ≤ 2*α := by
  classical
  let F := Finset.univ.filter (fun j : Fin n => i.val+1 = j.val)
  let B := Finset.univ.filter (fun j : Fin n => j.val+1 = i.val)
  have hF : F.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    apply Fin.ext
    omega
  have hB : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    apply Fin.ext
    omega
  have hFr : (F.card : ℝ) ≤ 1 := by exact_mod_cast hF
  have hBr : (B.card : ℝ) ≤ 1 := by exact_mod_cast hB
  have hf : (∑ j : Fin n, if i.val+1 = j.val then α else 0) = (F.card : ℝ)*α := by
    simp [F, Finset.sum_ite]
  have hb : (∑ j : Fin n, if j.val+1 = i.val then α else 0) = (B.card : ℝ)*α := by
    simp [B, Finset.sum_ite]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i,
        ((if i.val+1 = j.val then α else 0) + (if j.val+1 = i.val then α else 0)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      by_cases ha : i.val+1 = j.val <;> by_cases hb : j.val+1 = i.val <;>
        simp [hamiltonian, Ne.symm hji, ha, hb, Real.norm_eq_abs, abs_of_nonneg hα] <;> linarith
    _ ≤ ∑ j : Fin n,
        ((if i.val+1 = j.val then α else 0) + (if j.val+1 = i.val then α else 0)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro j _ _
      positivity
    _ = (F.card : ℝ)*α + (B.card : ℝ)*α := by rw [Finset.sum_add_distrib, hf, hb]
    _ ≤ 2*α := by nlinarith [mul_nonneg (sub_nonneg.mpr hFr) hα, mul_nonneg (sub_nonneg.mpr hBr) hα]

/-- Exact mathematical brackets for every real eigenvalue of the source's
finite matrix. Float rounding and a continuum limit are separate obligations. -/
theorem eigenvalue_bracket (n : ℕ) (α lower upper ev : ℝ) (hα : 0 ≤ α)
    (V : Fin n → ℝ) (hV : ∀ i, lower ≤ V i ∧ V i ≤ upper)
    (hev : Module.End.HasEigenvalue (Matrix.toLin' (hamiltonian n α V)) ev) :
    lower ≤ ev ∧ ev ≤ 4*α+upper := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hev
  have habs : |ev-(2*α+V i)| ≤ ∑ j ∈ Finset.univ.erase i, ‖hamiltonian n α V i j‖ := by
    simpa [Metric.mem_closedBall, Real.dist_eq, diagonal_entry] using hi
  have hbound := habs.trans (off_diagonal_radius_bound n α hα V i)
  obtain ⟨ha, hb⟩ := abs_le.mp hbound
  obtain ⟨hlo, hhi⟩ := hV i
  constructor <;> linarith

/-- A constant shift of the potential shifts every diagonal by the same amount. -/
theorem potential_shift (n : ℕ) (α c : ℝ) (V : Fin n → ℝ) :
    hamiltonian n α (fun i => V i+c) =
      hamiltonian n α V + Matrix.diagonal (fun _ => c) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [hamiltonian]
    ring
  · simp [hamiltonian, h, Matrix.diagonal]

theorem shifted_action (n : ℕ) (α c : ℝ) (V : Fin n → ℝ) (u : Fin n → ℝ) :
    (hamiltonian n α (fun i => V i+c)).mulVec u =
      (hamiltonian n α V).mulVec u + c • u := by
  rw [potential_shift, Matrix.add_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- The same eigenvector acquires eigenvalue lambda+c. Symmetry and normalized
eigenvectors therefore do not set an absolute energy zero. -/
theorem eigenpair_shift (n : ℕ) (α c ev : ℝ) (V : Fin n → ℝ) (u : Fin n → ℝ)
    (h : (hamiltonian n α V).mulVec u = ev • u) :
    (hamiltonian n α (fun i => V i+c)).mulVec u = (ev+c) • u := by
  rw [shifted_action, h, add_smul]

/-- Dirichlet edge differences include both exterior zero values. -/
noncomputable def edgeSquares (previous : ℝ) : List ℝ → ℝ
  | [] => previous^2
  | x :: xs => (x-previous)^2 + edgeSquares x xs

/-- The tridiagonal quadratic-form expansion: diagonal 2alpha, and twice
each adjacent off-diagonal -alpha. The initial exterior coordinate is zero. -/
noncomputable def kineticFormFrom (α previous : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => 2*α*x^2 - 2*α*previous*x + kineticFormFrom α x xs

theorem kinetic_form_identity (α previous : ℝ) (xs : List ℝ) :
    kineticFormFrom α previous xs = α*(edgeSquares previous xs - previous^2) := by
  induction xs generalizing previous with
  | nil => simp [kineticFormFrom, edgeSquares]
  | cons x xs ih =>
    simp only [kineticFormFrom, edgeSquares, ih]
    ring

theorem edge_squares_nonneg (previous : ℝ) (xs : List ℝ) : 0 ≤ edgeSquares previous xs := by
  induction xs generalizing previous with
  | nil => exact sq_nonneg previous
  | cons x xs ih => exact add_nonneg (sq_nonneg _) (ih x)

theorem edge_squares_zero (previous : ℝ) (xs : List ℝ)
    (he : edgeSquares previous xs = 0) :
    previous = 0 ∧ ∀ x ∈ xs, x = 0 := by
  induction xs generalizing previous with
  | nil =>
    refine ⟨?_, by simp⟩
    exact sq_eq_zero_iff.mp he
  | cons x xs ih =>
    have hnon := edge_squares_nonneg x xs
    have hstep : (x-previous)^2 = 0 := by
      simp only [edgeSquares] at he
      nlinarith
    have htail : edgeSquares x xs = 0 := by
      simp only [edgeSquares] at he
      nlinarith [sq_nonneg (x-previous)]
    obtain ⟨hx, hxs⟩ := ih x htail
    have hp : previous = 0 := by
      have hd := sq_eq_zero_iff.mp hstep
      linarith
    refine ⟨hp, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · simpa [h] using hx
    · exact hxs y h

theorem kinetic_nonnegative (α : ℝ) (hα : 0 ≤ α) (xs : List ℝ) :
    0 ≤ kineticFormFrom α 0 xs := by
  rw [kinetic_form_identity]
  simpa using mul_nonneg hα (edge_squares_nonneg 0 xs)

/-- The fixed finite Dirichlet kinetic energy vanishes only on the zero vector.
This is not a uniform continuum spectral gap or a Yang–Mills mass-gap claim. -/
theorem kinetic_positive (α : ℝ) (hα : 0 < α) (xs : List ℝ)
    (hu : ∃ x ∈ xs, x ≠ 0) : 0 < kineticFormFrom α 0 xs := by
  have he : 0 < edgeSquares 0 xs := by
    by_contra h
    have hz : edgeSquares 0 xs = 0 :=
      le_antisymm (le_of_not_gt h) (edge_squares_nonneg 0 xs)
    have hall := (edge_squares_zero 0 xs hz).2
    obtain ⟨x, hx, hne⟩ := hu
    exact hne (hall x hx)
  rw [kinetic_form_identity]
  simpa using mul_pos hα he

noncomputable def squares : List ℝ → ℝ
  | [] => 0
  | x :: xs => x^2 + squares xs

noncomputable def potentialForm (V : ℕ → ℝ) (offset : ℕ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => V offset*x^2 + potentialForm V (offset+1) xs

theorem potential_form_nonnegative (V : ℕ → ℝ) (hV : ∀ i, 0 ≤ V i)
    (offset : ℕ) (xs : List ℝ) : 0 ≤ potentialForm V offset xs := by
  induction xs generalizing offset with
  | nil => simp [potentialForm]
  | cons x xs ih => exact add_nonneg (mul_nonneg (hV offset) (sq_nonneg x)) (ih _)

theorem potential_form_shift (V : ℕ → ℝ) (c : ℝ) (offset : ℕ) (xs : List ℝ) :
    potentialForm (fun i => V i-c) offset xs = potentialForm V offset xs - c*squares xs := by
  induction xs generalizing offset with
  | nil => simp [potentialForm, squares]
  | cons x xs ih =>
    simp only [potentialForm, squares, ih]
    ring

/-- A lower bound on the sampled potential gives the same lower bound on the
finite Dirichlet energy, after normalization by sum of squares. -/
theorem radial_energy_lower_bound (α c : ℝ) (hα : 0 ≤ α)
    (V : ℕ → ℝ) (hV : ∀ i, c ≤ V i) (xs : List ℝ) :
    c*squares xs ≤ kineticFormFrom α 0 xs + potentialForm V 0 xs := by
  have hk := kinetic_nonnegative α hα xs
  have hv := potential_form_nonnegative (fun i => V i-c) (fun i => sub_nonneg.mpr (hV i)) 0 xs
  rw [potential_form_shift] at hv
  linarith

end Physics.ParticleSpectrum.Operator

#print axioms Physics.ParticleSpectrum.Operator.hamiltonian_symmetric
#print axioms Physics.ParticleSpectrum.Operator.kinetic_coefficient_positive
#print axioms Physics.ParticleSpectrum.Operator.hamiltonian_hermitian
#print axioms Physics.ParticleSpectrum.Operator.adjacent_entry
#print axioms Physics.ParticleSpectrum.Operator.off_diagonal_radius_bound
#print axioms Physics.ParticleSpectrum.Operator.eigenvalue_bracket
#print axioms Physics.ParticleSpectrum.Operator.eigenpair_shift
#print axioms Physics.ParticleSpectrum.Operator.kinetic_form_identity
#print axioms Physics.ParticleSpectrum.Operator.kinetic_nonnegative
#print axioms Physics.ParticleSpectrum.Operator.kinetic_positive
#print axioms Physics.ParticleSpectrum.Operator.radial_energy_lower_bound
