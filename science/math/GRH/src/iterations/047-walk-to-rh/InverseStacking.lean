import Stacking

/-! The inverse stacking. Squares compose like their roots: placing f on the
see-through words (`onSquares f`) turns convolution into convolution. So the
see-through words have an inverse, μ placed on squares, and the class walk is
the direction walk unstacked:
  M(N) = Σ_{UU ≤ N} μ(U) · L(N / UU). -/

open ArithmeticFunction Finset

/-- `f` placed on the see-through words: `UU ↦ f U`, and 0 off the squares. -/
def onSquares (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then f (Nat.sqrt n) else 0, by simp⟩

theorem onSquares_apply (f : ArithmeticFunction ℤ) (n : ℕ) :
    onSquares f n = if n ≠ 0 ∧ IsSquare n then f (Nat.sqrt n) else 0 := rfl

theorem onSquares_mul_self (f : ArithmeticFunction ℤ) (u : ℕ) (hu : u ≠ 0) :
    onSquares f (u * u) = f u := by
  rw [onSquares_apply, if_pos ⟨by positivity, ⟨u, rfl⟩⟩, Nat.sqrt_eq]

/-- Squares compose like their roots. -/
theorem onSquares_mul (f g : ArithmeticFunction ℤ) :
    onSquares (f * g) = onSquares f * onSquares g := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hsq : IsSquare n
  · obtain ⟨m, rfl⟩ := hsq
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    rw [onSquares_mul_self _ _ hm, mul_apply, mul_apply]
    have himg : (m.divisorsAntidiagonal).image (fun x => (x.1 * x.1, x.2 * x.2)) ⊆
        (m * m).divisorsAntidiagonal := by
      intro y hy
      simp only [mem_image, Nat.mem_divisorsAntidiagonal] at hy ⊢
      obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hy
      exact ⟨by rw [← hx]; ring, hn⟩
    rw [← sum_subset himg, sum_image]
    · refine sum_congr rfl fun x hx => ?_
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have h1 : x.1 ≠ 0 := by rintro h; simp [h] at hx'; exact hm hx'.1.symm
      have h2 : x.2 ≠ 0 := by rintro h; simp [h] at hx'; exact hm hx'.1.symm
      rw [onSquares_mul_self _ _ h1, onSquares_mul_self _ _ h2]
    · intro a ha b hb hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Nat.mul_self_inj.mp hab.1) (Nat.mul_self_inj.mp hab.2)
    · intro y hy hyn
      rw [onSquares_apply, onSquares_apply]
      by_contra hne
      have hy' := Nat.mem_divisorsAntidiagonal.mp hy
      split_ifs at hne with ha hb
      · obtain ⟨a, ha2⟩ := ha.2
        obtain ⟨b, hb2⟩ := hb.2
        apply hyn
        refine mem_image.mpr ⟨(a, b), ?_, ?_⟩
        · refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hm⟩
          have : (a * b) * (a * b) = m * m := by rw [← hy'.1, ha2, hb2]; ring
          exact Nat.mul_self_inj.mp this
        · exact Prod.ext ha2.symm hb2.symm
      all_goals simp at hne
  · rw [onSquares_apply, if_neg (by tauto), mul_apply]
    refine (sum_eq_zero fun x hx => ?_).symm
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    rw [onSquares_apply, onSquares_apply]
    split_ifs with ha hb
    · exfalso
      obtain ⟨a, ha2⟩ := ha.2
      obtain ⟨b, hb2⟩ := hb.2
      exact hsq ⟨a * b, by rw [← hx'.1, ha2, hb2]; ring⟩
    all_goals simp

theorem onSquares_zeta : onSquares (zeta : ArithmeticFunction ℤ) = seeThrough := by
  ext n
  rw [onSquares_apply, seeThrough_apply]
  split_ifs with h
  · obtain ⟨hn0, ⟨r, rfl⟩⟩ := h
    have hr : r ≠ 0 := by rintro rfl; simp at hn0
    rw [Nat.sqrt_eq]; simp [hr]
  · rfl

theorem onSquares_one : onSquares (1 : ArithmeticFunction ℤ) = 1 := by
  ext n
  rw [onSquares_apply, one_apply]
  by_cases h : n ≠ 0 ∧ IsSquare n
  · obtain ⟨hn0, ⟨r, rfl⟩⟩ := h
    rw [if_pos ⟨hn0, ⟨r, rfl⟩⟩, Nat.sqrt_eq, one_apply]
    by_cases hr : r = 1
    · subst hr; simp
    · rw [if_neg hr, if_neg]
      intro h1
      exact hr (Nat.mul_self_inj.mp (by rw [h1]))
  · rw [if_neg h, one_apply, if_neg]
    rintro rfl
    exact h ⟨one_ne_zero, ⟨1, rfl⟩⟩

/-- The see-through words are inverted by μ on the squares. -/
theorem onSquares_moebius_mul_seeThrough :
    onSquares (moebius : ArithmeticFunction ℤ) * seeThrough = 1 := by
  rw [← onSquares_zeta, ← onSquares_mul, moebius_mul_coe_zeta, onSquares_one]

/-- The class (Möbius) function, from the direction function by unstacking. -/
theorem moebius_eq_unstack :
    onSquares (moebius : ArithmeticFunction ℤ) * liouville = moebius := by
  rw [← unfold_eq_liouville, ← mul_assoc, onSquares_moebius_mul_seeThrough, one_mul]

/-- **The inverse stacking.** The class walk is the direction walk unstacked:
M(N) = Σ_{U ≤ √N} μ(U) · L(N / UU). -/
theorem class_walk_unstacks (N : ℕ) :
    ∑ n ∈ Ioc 0 N, moebius n =
      ∑ u ∈ Ioc 0 (Nat.sqrt N), moebius u * ∑ m ∈ Ioc 0 (N / (u * u)), liouville m := by
  have h := sum_Ioc_mul_eq_sum_sum (onSquares moebius) liouville N
  rw [moebius_eq_unstack] at h
  rw [h]
  simp_rw [onSquares_apply, ite_mul, zero_mul]
  rw [← sum_filter, squares_Ioc,
    sum_image (fun a _ b _ hab => Nat.mul_self_inj.mp hab)]
  refine sum_congr rfl fun u _ => by rw [Nat.sqrt_eq]

#print axioms onSquares_mul
#print axioms moebius_eq_unstack
#print axioms class_walk_unstacks
