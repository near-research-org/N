import Rules
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.ZMod.Units

/-!
# Generating notches: RH's Mertens sum written with N's two rules

* `ring n k` : the n-ring, spun `k` notches at a time (an `FTM.Spin`).
* `all_notches_cancel` : spinning a ring once moves every notch to the next, so all notches of
  a ring with two or more notches cancel (Codex's spin cancellation, `spin_sum_eq_zero`).
* `Generates n k` : spinning `k` at a time is isomorphic (`FTM.Isomorphism`) to spinning `1`
  at a time.
* `generates_iff_coprime` : that happens exactly when `k` and `n` share no prime.
* `pull n` : the total of the generating notches of the n-ring, each notch placed on the
  circle at `k / n` of a full turn.
* `pull_eq_moebius` : `pull n = μ n`.
* `sum_pull` : the total pull of all rings up to `N` is Mertens' `M(N)`.
-/

open Finset

namespace Notches

/-- The n-ring, spun `k` notches at a time. -/
def ring (n k : ℕ) : FTM.Spin (ZMod n) where
  forward x := x + k
  backward x := x - k
  backward_forward x := by simp
  forward_backward x := by simp

/-- Notch `k` generates the n-ring: the `k`-step spin is isomorphic to the `1`-step spin. -/
def Generates (n k : ℕ) : Prop := Nonempty (FTM.Isomorphism (ring n k) (ring n 1))

theorem forward_add_nsmul {n k : ℕ} (e : FTM.Isomorphism (ring n k) (ring n 1))
    (x : ZMod n) (j : ℕ) : e.forward (x + j • (k : ZMod n)) = e.forward x + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := e.preserves_spin (x + j • (k : ZMod n))
    change e.forward (x + j • (k : ZMod n) + k) = e.forward (x + j • (k : ZMod n)) + ((1 : ℕ) : ZMod n) at h
    rw [succ_nsmul, ← add_assoc, h, ih]
    push_cast
    ring

theorem coprime_of_generates {n k : ℕ} (hn : n ≠ 0) (h : Generates n k) : Nat.Coprime k n := by
  obtain ⟨e⟩ := h
  have hord : addOrderOf (k : ZMod n) = n / n.gcd k := ZMod.addOrderOf_coe k hn
  have h2 := forward_add_nsmul e 0 (addOrderOf (k : ZMod n))
  rw [addOrderOf_nsmul_eq_zero, add_zero] at h2
  have h3 : ((addOrderOf (k : ZMod n) : ℕ) : ZMod n) = 0 := by
    have := congrArg (fun y => y - e.forward 0) h2
    simpa using this.symm
  rw [ZMod.natCast_eq_zero_iff, hord] at h3
  have hg : 0 < n.gcd k := Nat.gcd_pos_of_pos_left k (Nat.pos_of_ne_zero hn)
  have hpos : 0 < n / n.gcd k := Nat.div_pos (Nat.gcd_le_left k (Nat.pos_of_ne_zero hn)) hg
  have hle : n ≤ n / n.gcd k := Nat.le_of_dvd hpos h3
  have heq : n / n.gcd k = n := le_antisymm (Nat.div_le_self n _) hle
  have hone : n.gcd k = 1 := by
    rcases Nat.lt_or_ge 1 (n.gcd k) with h1 | h1
    · exfalso
      have : n / n.gcd k < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) h1
      omega
    · omega
  rw [Nat.Coprime, Nat.gcd_comm]
  exact hone

theorem generates_of_coprime {n k : ℕ} (h : Nat.Coprime k n) : Generates n k := by
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime k h
  have hu : ((u : ZMod n)) = k := ZMod.coe_unitOfCoprime k h
  refine ⟨{
    forward := fun x => (u⁻¹ : (ZMod n)ˣ) * x
    backward := fun x => (u : ZMod n) * x
    backward_forward := fun x => by simp
    forward_backward := fun x => by simp
    preserves_spin := fun x => ?_ }⟩
  change (u⁻¹ : (ZMod n)ˣ) * (x + k) = (u⁻¹ : (ZMod n)ˣ) * x + ((1 : ℕ) : ZMod n)
  rw [mul_add, ← hu]
  simp

/-- N's two rules decide which notches generate a ring: exactly the ones sharing no prime
with the ring's size. -/
theorem generates_iff_coprime {n k : ℕ} (hn : n ≠ 0) : Generates n k ↔ Nat.Coprime k n :=
  ⟨coprime_of_generates hn, generates_of_coprime⟩

/-- Where notch `k` of the n-ring sits: `k / n` of a full turn. -/
noncomputable def notch (n k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / n)

/-- The pull of the n-ring: the total of its generating notches. -/
noncomputable def pull (n : ℕ) : ℂ :=
  ∑ k ∈ (range n).filter (fun k => Nat.Coprime k n), notch n k

theorem notch_eq_pow (n k : ℕ) : notch n k = Complex.exp (2 * Real.pi * Complex.I / n) ^ k := by
  rw [notch, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The pull of a ring is the sum of its primitive roots of unity. -/
theorem pull_eq_sum_primitiveRoots {n : ℕ} (hn : 0 < n) :
    pull n = ∑ x ∈ primitiveRoots n ℂ, x := by
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  set z := Complex.exp (2 * Real.pi * Complex.I / n)
  rw [pull]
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
    rfl

/-- Codex's spin cancellation (n1 `FTM/SpinCancellation.lean`, commit 4dc6960af, restated here
with the same proof): if one spin multiplies every weight by a phase other than `1`, the total
weight is zero. -/
theorem spin_sum_eq_zero {α K : Type*} [Fintype α] [Field K]
    (spin : FTM.Spin α) (weight : α → K) (phase : K)
    (nontrivial : phase ≠ 1)
    (rotates : ∀ x, weight (spin.forward x) = phase * weight x) :
    ∑ x, weight x = 0 := by
  let rotation : α ≃ α := {
    toFun := spin.forward
    invFun := spin.backward
    left_inv := spin.backward_forward
    right_inv := spin.forward_backward }
  have unchanged : ∑ x, weight (spin.forward x) = ∑ x, weight x :=
    Equiv.sum_comp rotation weight
  have fixed : phase * (∑ x, weight x) = ∑ x, weight x := by
    calc
      phase * (∑ x, weight x) = ∑ x, phase * weight x := Finset.mul_sum ..
      _ = ∑ x, weight (spin.forward x) :=
        Finset.sum_congr rfl (fun x _ => (rotates x).symm)
      _ = ∑ x, weight x := unchanged
  have annihilates : (phase - 1) * (∑ x, weight x) = 0 := by
    rw [sub_mul, one_mul, fixed, sub_self]
  exact (mul_eq_zero.mp annihilates).resolve_left (sub_ne_zero.mpr nontrivial)

/-- All notches of a ring with at least two notches cancel: spin the ring once
(`ring n 1`); every notch moves to the next one, so the total gets multiplied by one notch. -/
theorem all_notches_cancel {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ range n, Complex.exp (2 * Real.pi * Complex.I / n) ^ k = 0 := by
  have hz := Complex.isPrimitiveRoot_exp n (by omega)
  set z := Complex.exp (2 * Real.pi * Complex.I / n)
  have : NeZero n := ⟨by omega⟩
  have hspin : ∑ x : ZMod n, z ^ x.val = 0 := by
    refine spin_sum_eq_zero (ring n 1) (fun x => z ^ x.val) z (hz.ne_one (by omega)) ?_
    intro x
    change z ^ (x + ((1 : ℕ) : ZMod n)).val = z * z ^ x.val
    have key : ∀ a : ℕ, z ^ (a % n) = z ^ a := by
      intro a
      have h := pow_mod_orderOf z a
      rwa [← hz.eq_orderOf] at h
    rw [Nat.cast_one, ZMod.val_add, ZMod.val_one'' (by omega), key, pow_succ']
  rw [← hspin]
  symm
  refine Finset.sum_bij (fun (x : ZMod n) _ => x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_range.mpr (ZMod.val_lt x)
  · intro x _ y _ h
    exact ZMod.val_injective n h
  · intro k hk
    exact ⟨(k : ZMod n), mem_univ _, ZMod.val_cast_of_lt (mem_range.mp hk)⟩
  · intro x _
    rfl

/-- All the notches of a ring cancel, unless the ring is the one-notch ring. -/
theorem sum_nthRootsFinset (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ Polynomial.nthRootsFinset n (1 : ℂ), x = if n = 1 then 1 else 0 := by
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  set z := Complex.exp (2 * Real.pi * Complex.I / n)
  have : NeZero n := ⟨hn.ne'⟩
  have hsum : ∑ x ∈ Polynomial.nthRootsFinset n (1 : ℂ), x = ∑ i ∈ range n, z ^ i := by
    symm
    refine Finset.sum_bij (fun i _ => z ^ i) ?_ ?_ ?_ ?_
    · intro i _
      rw [Polynomial.mem_nthRootsFinset hn]
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    · intro i hi j hj H
      exact hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) H
    · intro x hx
      rw [Polynomial.mem_nthRootsFinset hn] at hx
      obtain ⟨i, hi, H⟩ := hz.eq_pow_of_pow_eq_one hx
      exact ⟨i, mem_range.mpr hi, H⟩
    · intro i _
      rfl
  rw [hsum]
  split_ifs with h1
  · subst h1
    simp
  · exact all_notches_cancel (by omega)

/-- **The pull of the n-ring is the Möbius function.** -/
theorem pull_eq_moebius {n : ℕ} (hn : 0 < n) : pull n = (ArithmeticFunction.moebius n : ℂ) := by
  rw [pull_eq_sum_primitiveRoots hn]
  have key : ∀ m > 0, ∑ d ∈ m.divisors, (∑ x ∈ primitiveRoots d ℂ, x) =
      (if m = 1 then 1 else 0 : ℂ) := by
    intro m hm
    rw [← sum_nthRootsFinset m hm, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    rw [Finset.sum_biUnion]
    intro i _ j _ hij
    exact IsPrimitiveRoot.disjoint hij
  have inv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp key) n hn
  rw [← inv]
  rw [Finset.sum_eq_single (n, 1)]
  · simp
  · intro x hx hne
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have : x.2 ≠ 1 := by
      intro h2
      apply hne
      have h1 : x.1 = n := by rw [← hx.1, h2, mul_one]
      exact Prod.ext h1 h2
    simp [this]
  · intro h
    exfalso
    apply h
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one n, hn.ne'⟩

/-- **Total pull of every ring up to `N` is Mertens' `M(N)`.** -/
theorem sum_pull (N : ℕ) :
    ∑ n ∈ Icc 1 N, pull n = ∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℂ) :=
  Finset.sum_congr rfl fun n hn => pull_eq_moebius (by simp at hn; omega)

/-- Pull of a prime ring is `-1`: all its notches cancel, and the origin is not generating. -/
example : pull 3 = -1 := by
  rw [pull_eq_moebius (by norm_num)]
  rw [ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  simp

end Notches
