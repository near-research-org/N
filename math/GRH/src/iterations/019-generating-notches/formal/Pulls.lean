import NotchesRH

/-!
# The h-th pull: spin every generating notch `h` times as far

* `hpull n h` : spin every generating notch of the n-ring `h` times as far, and add.
* `all_notches_pow` : all notches of the n-ring, each spun `h` times as far, cancel unless
  `n ∣ h` (spin the ring once, Codex's `spin_sum_eq_zero`); if `n ∣ h` each sits at the origin.
* `hpull_eq` : `hpull n h = Σ_{d ∣ n, d ∣ h} μ(n/d)·d` (Ramanujan's sum).
* `hpull_one` : `h = 1` is the pull of `Notches.lean`.
* `hpull_prime` : prime ring: `p − 1` if `p ∣ h`, else `−1`.
* `notchPull N h` : the h-th pull of all generating notches of all rings up to `N`.
* `notchPull_eq` : `notchPull N h = Σ_{d ≤ N, d ∣ h} d · M(⌊N/d⌋)`.
-/

open Finset Complex

namespace Notches

/-- The h-th pull of the n-ring: spin every generating notch `h` times as far, and add. -/
noncomputable def hpull (n h : ℕ) : ℂ :=
  ∑ k ∈ (range n).filter (fun k => Nat.Coprime k n), notch n (h * k)

theorem hpull_one (n : ℕ) : hpull n 1 = pull n := by
  simp [hpull, pull]

theorem pow_mod_of_pow_eq_one {w : ℂ} {n : ℕ} (hw : w ^ n = 1) (a : ℕ) :
    w ^ (a % n) = w ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hw, one_pow, one_mul]

/-- All notches of the n-ring, each spun `h` times as far, cancel unless `n ∣ h`: spinning the
ring once multiplies the total by `z ^ h ≠ 1`. When `n ∣ h` every notch lands on the origin. -/
theorem all_notches_pow (n h : ℕ) (hn : 0 < n) :
    ∑ k ∈ range n, (Complex.exp (2 * Real.pi * Complex.I / n) ^ h) ^ k =
      if n ∣ h then (n : ℂ) else 0 := by
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  set z := Complex.exp (2 * Real.pi * Complex.I / n)
  have : NeZero n := ⟨hn.ne'⟩
  split_ifs with hdvd
  · have h1 : z ^ h = 1 := (hz.pow_eq_one_iff_dvd h).mpr hdvd
    simp [h1]
  · have hw : (z ^ h) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hne : z ^ h ≠ 1 := fun h1 => hdvd ((hz.pow_eq_one_iff_dvd h).mp h1)
    have hn2 : 2 ≤ n := by
      rcases (show n = 1 ∨ 2 ≤ n by omega) with h1 | h2
      · exfalso
        apply hdvd
        rw [h1]
        exact one_dvd h
      · exact h2
    have hspin : ∑ x : ZMod n, (z ^ h) ^ x.val = 0 := by
      refine spin_sum_eq_zero (ring n 1) (fun x => (z ^ h) ^ x.val) (z ^ h) hne ?_
      intro x
      change (z ^ h) ^ (x + ((1 : ℕ) : ZMod n)).val = z ^ h * (z ^ h) ^ x.val
      rw [Nat.cast_one, ZMod.val_add, ZMod.val_one'' (by omega), pow_mod_of_pow_eq_one hw,
        pow_succ']
    rw [← hspin]
    symm
    refine Finset.sum_bij (fun (x : ZMod n) _ => x.val) ?_ ?_ ?_ ?_
    · intro x _
      exact mem_range.mpr (ZMod.val_lt x)
    · intro x _ y _ hxy
      exact ZMod.val_injective n hxy
    · intro k hk
      exact ⟨(k : ZMod n), mem_univ _, ZMod.val_cast_of_lt (mem_range.mp hk)⟩
    · intro x _
      rfl

theorem sum_nthRootsFinset_pow (n h : ℕ) (hn : 0 < n) :
    ∑ x ∈ Polynomial.nthRootsFinset n (1 : ℂ), x ^ h = if n ∣ h then (n : ℂ) else 0 := by
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  set z := Complex.exp (2 * Real.pi * Complex.I / n)
  have : NeZero n := ⟨hn.ne'⟩
  have hsum : ∑ x ∈ Polynomial.nthRootsFinset n (1 : ℂ), x ^ h = ∑ k ∈ range n, (z ^ h) ^ k := by
    symm
    refine Finset.sum_bij (fun k _ => z ^ k) ?_ ?_ ?_ ?_
    · intro k _
      rw [Polynomial.mem_nthRootsFinset hn]
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    · intro i hi j hj H
      exact hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) H
    · intro x hx
      rw [Polynomial.mem_nthRootsFinset hn] at hx
      obtain ⟨i, hi, H⟩ := hz.eq_pow_of_pow_eq_one hx
      exact ⟨i, mem_range.mpr hi, H⟩
    · intro k _
      rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hsum]
  exact all_notches_pow n h hn

theorem hpull_eq_sum_primitiveRoots {n : ℕ} (h : ℕ) (hn : 0 < n) :
    hpull n h = ∑ x ∈ primitiveRoots n ℂ, x ^ h := by
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  set z := Complex.exp (2 * Real.pi * Complex.I / n)
  rw [hpull]
  simp_rw [notch_eq_pow]
  refine Finset.sum_bij (fun i _ => z ^ i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    rw [mem_primitiveRoots hn]
    exact hz.pow_of_coprime i hi.2
  · intro i hi j hj H
    simp only [mem_filter, mem_range] at hi hj
    exact hz.pow_inj hi.1 hj.1 H
  · intro x hx
    have : NeZero n := ⟨hn.ne'⟩
    rw [mem_primitiveRoots hn, hz.isPrimitiveRoot_iff] at hx
    obtain ⟨i, hin, hi, H⟩ := hx
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hin, hi⟩, H⟩
  · intro i _
    rw [← pow_mul, Nat.mul_comm i h]

theorem sum_divisors_hpull (h : ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, (∑ x ∈ primitiveRoots d ℂ, x ^ h) = if m ∣ h then (m : ℂ) else 0 := by
  rw [← sum_nthRootsFinset_pow m h hm, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
    Finset.sum_biUnion]
  intro i _ j _ hij
  exact IsPrimitiveRoot.disjoint hij

/-- **The h-th pull of the n-ring** (Ramanujan's sum): `Σ_{d ∣ n, d ∣ h} μ(n/d)·d`. -/
theorem hpull_eq (n h : ℕ) (hn : 0 < n) :
    hpull n h = ∑ d ∈ n.divisors with d ∣ h, (ArithmeticFunction.moebius (n / d) : ℂ) * d := by
  rw [hpull_eq_sum_primitiveRoots h hn]
  have key : ∀ m > 0, ∑ d ∈ m.divisors, (∑ x ∈ primitiveRoots d ℂ, x ^ h) =
      (fun m : ℕ => if m ∣ h then (m : ℂ) else 0) m := fun m hm => sum_divisors_hpull h hm
  have inv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp key) n hn
  rw [← inv, Nat.sum_divisorsAntidiagonal'
    (fun a b => (ArithmeticFunction.moebius a : ℂ) * (if b ∣ h then (b : ℂ) else 0)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- A prime ring: its generating notches spun `h` times as far add to `p − 1` if `p ∣ h`
(they all land on the origin), and to `−1` otherwise. -/
theorem hpull_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    hpull p h = if p ∣ h then (p : ℂ) - 1 else -1 := by
  rw [hpull_eq p h hp.pos, Finset.sum_filter, Nat.Prime.divisors hp,
    Finset.sum_pair (Nat.Prime.one_lt hp).ne]
  rw [Nat.div_one, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_one]
  split_ifs with h1 <;> simp_all
  ring

/-- The h-th pull of all generating notches of all rings up to `N`. -/
noncomputable def notchPull (N h : ℕ) : ℂ :=
  ∑ x ∈ notchSet N, exp (2 * Real.pi * I * (((h : ℝ) * pos x : ℝ) : ℂ))

theorem notchPull_eq_sum_hpull (N h : ℕ) : notchPull N h = ∑ n ∈ Icc 1 N, hpull n h := by
  rw [notchPull, notchSet, Finset.sum_sigma]
  refine sum_congr rfl fun n _ => ?_
  rw [hpull]
  refine sum_congr rfl fun k _ => ?_
  rw [notch, pos]
  congr 1
  push_cast
  ring

/-- The arithmetic function `d ↦ d` if `d ∣ h`, else `0`. -/
noncomputable def dvdWeight (h : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun d => if d ∣ h then (d : ℂ) else 0, by simp⟩

theorem hpull_eq_mul (n h : ℕ) (hn : 0 < n) :
    hpull n h = (dvdWeight h * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) n := by
  rw [hpull_eq n h hn, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => dvdWeight h a *
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ) b), Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [dvdWeight, ArithmeticFunction.coe_mk, ArithmeticFunction.intCoe_apply]
  split_ifs <;> simp [mul_comm]

/-- **The h-th pull of all notches up to `N`**: `Σ_{d ≤ N, d ∣ h} d · M(⌊N/d⌋)`. -/
theorem notchPull_eq (N h : ℕ) :
    notchPull N h = ∑ d ∈ (Icc 1 N).filter (· ∣ h), (d : ℂ) * (RH.F001Bwd.M (N / d) : ℂ) := by
  rw [notchPull_eq_sum_hpull]
  have hI : ∀ x : ℕ, Icc 1 x = Ioc 0 x := fun x => by
    ext i
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [Finset.sum_congr rfl (fun n hn => hpull_eq_mul n h (by simp at hn; omega)), hI,
    ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, ← hI, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [dvdWeight, ArithmeticFunction.coe_mk, ArithmeticFunction.intCoe_apply, RH.F001Bwd.M,
    ← hI]
  split_ifs <;> simp

/-- `h = 1`: the plain pull of all notches up to `N` is Mertens' `M(N)`. -/
theorem notchPull_one (N : ℕ) : notchPull N 1 = (RH.F001Bwd.M N : ℂ) := by
  rw [notchPull_eq]
  have : (Icc 1 N).filter (· ∣ 1) ⊆ {1} := by
    intro d hd
    simp only [mem_filter] at hd
    simp [Nat.dvd_one.mp hd.2]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp [RH.F001Bwd.M]
  · have hfilt : (Icc 1 N).filter (· ∣ 1) = {1} := by
      refine Finset.Subset.antisymm this ?_
      intro d hd
      simp only [mem_singleton] at hd
      subst hd
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨le_refl 1, hpos⟩, dvd_refl 1⟩
    rw [hfilt, Finset.sum_singleton, Nat.div_one]
    simp

end Notches
