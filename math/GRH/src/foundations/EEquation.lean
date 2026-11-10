import SpinComposition
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.ZMod.Basic

namespace FTM.EEquation

open FTM.SpinComposition ArithmeticFunction
open scoped BigOperators

universe u v w

def refl {α : Type u} (a : FTM.Spin α) : FTM.Isomorphism a a where
  forward := id
  backward := id
  backward_forward := fun _ => rfl
  forward_backward := fun _ => rfl
  preserves_spin := fun _ => rfl

def symm {α : Type u} {β : Type v} {a : FTM.Spin α} {b : FTM.Spin β}
    (e : FTM.Isomorphism a b) : FTM.Isomorphism b a where
  forward := e.backward
  backward := e.forward
  backward_forward := e.forward_backward
  forward_backward := e.backward_forward
  preserves_spin := fun y => by
    have h := congrArg e.backward (e.preserves_spin (e.backward y))
    rw [e.backward_forward, e.forward_backward] at h
    exact h.symm

def trans {α : Type u} {β : Type v} {γ : Type w} {a : FTM.Spin α} {b : FTM.Spin β}
    {c : FTM.Spin γ} (e : FTM.Isomorphism a b) (f : FTM.Isomorphism b c) :
    FTM.Isomorphism a c where
  forward := fun x => f.forward (e.forward x)
  backward := fun z => e.backward (f.backward z)
  backward_forward := fun x => by
    change e.backward (f.backward (f.forward (e.forward x))) = x
    rw [f.backward_forward, e.backward_forward]
  forward_backward := fun z => by
    change f.forward (e.forward (e.backward (f.backward z))) = z
    rw [e.forward_backward, f.forward_backward]
  preserves_spin := fun x => by
    change f.forward (e.forward (a.forward x)) = c.forward (f.forward (e.forward x))
    rw [e.preserves_spin, f.preserves_spin]

/-- The slow dial of a carry spin may be replaced by an isomorphic ring. -/
def together_congr {α : Type u} {β : Type v} {γ : Type w} [DecidableEq α]
    (a : FTM.Spin α) (o : α) {b : FTM.Spin β} {c : FTM.Spin γ} (e : FTM.Isomorphism b c) :
    FTM.Isomorphism (a.together b o) (a.together c o) where
  forward := fun x => (x.1, e.forward x.2)
  backward := fun x => (x.1, e.backward x.2)
  backward_forward := fun x => by
    change (x.1, e.backward (e.forward x.2)) = x
    rw [e.backward_forward]
  forward_backward := fun x => by
    change (x.1, e.forward (e.backward x.2)) = x
    rw [e.forward_backward]
  preserves_spin := by
    rintro ⟨x, y⟩
    change (a.forward x, e.forward (if a.forward x = o then b.forward y else y)) =
      (a.forward x, if a.forward x = o then c.forward (e.forward y) else e.forward y)
    by_cases h : a.forward x = o
    · rw [if_pos h, if_pos h, e.preserves_spin]
    · rw [if_neg h, if_neg h]

def cycleCongr {m n : ℕ} (h : m = n) : FTM.Isomorphism (cycle m) (cycle n) := by
  subst h
  exact refl _

/-! ## Every prime ring is an N axiom -/

def modularToCycle (m : ℕ) : FTM.Isomorphism (modular_cycle (m + 1)) (cycle (m + 1)) where
  forward := (ZMod.finEquiv (m + 1)).symm
  backward := ZMod.finEquiv (m + 1)
  backward_forward := (ZMod.finEquiv (m + 1)).apply_symm_apply
  forward_backward := (ZMod.finEquiv (m + 1)).symm_apply_apply
  preserves_spin := by
    intro x
    change (ZMod.finEquiv (m + 1)).symm (x + 1) =
      finRotate (m + 1) ((ZMod.finEquiv (m + 1)).symm x)
    rw [finRotate_succ_apply, map_add, map_one]

theorem iterate_project {p : ℕ} {β : Type} (other : FTM.Spin β) (project : ZMod p → β)
    (commutes : ∀ x, project ((modular_cycle p).forward x) = other.forward (project x))
    (x : ZMod p) (k : ℕ) : project (x + k) = other.forward^[k] (project x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, ← commutes]
    change project (x + ((k + 1 : ℕ) : ZMod p)) = project (x + k + 1)
    rw [Nat.cast_succ, add_assoc]

theorem prime_axioms {p : ℕ} (hp : p.Prime) : FTM.Axioms (modular_cycle p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨⟨0⟩, ?_, ?_⟩
  · intro x h
    change x + 1 = x at h
    exact one_ne_zero (add_eq_left.mp h)
  · intro β other project represent inverse commutes
    by_cases inj : Function.Injective project
    · refine Or.inr ⟨{
        forward := project
        backward := represent
        backward_forward := fun x => inj (inverse (project x))
        forward_backward := inverse
        preserves_spin := commutes }, rfl, rfl⟩
    · left
      obtain ⟨x, y, hxy, hne⟩ : ∃ x y, project x = project y ∧ x ≠ y := by
        by_contra hcon
        push_neg at hcon
        exact inj hcon
      have step : ∀ z, project (z + (y - x)) = project z := by
        intro z
        have hz := iterate_project other project commutes x (z - x).val
        have hy := iterate_project other project commutes y (z - x).val
        rw [ZMod.natCast_zmod_val] at hz hy
        have e1 : z + (y - x) = y + (z - x) := by ring
        have e2 : x + (z - x) = z := by ring
        rw [e1, hy, ← hxy, ← hz, e2]
      have many : ∀ (k : ℕ) (z : ZMod p), project (z + k * (y - x)) = project z := by
        intro k
        induction k with
        | zero => intro z; simp
        | succ k ih =>
          intro z
          have : z + ((k + 1 : ℕ) : ZMod p) * (y - x) = (z + k * (y - x)) + (y - x) := by
            push_cast; ring
          rw [this, step, ih]
      have d0 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have const : ∀ w : ZMod p, project w = project 0 := by
        intro w
        have h := many (w * (y - x)⁻¹).val 0
        rwa [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ d0, zero_add] at h
      intro a b
      rw [← inverse a, ← inverse b, const (represent a), const (represent b)]

theorem prime_ring_generated {p : ℕ} (hp : p.Prime) : FTM.Theorems (cycle p) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
  exact FTM.Theorems.isomorphism (modularToCycle m) (.axioms _ (prime_axioms hp))

/-- A composite ring is not an N axiom: it projects onto a smaller ring. -/
theorem composite_not_axioms {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ FTM.Axioms (modular_cycle (a * b)) := by
  intro h
  haveI : NeZero a := ⟨by omega⟩
  haveI : NeZero (a * b) := ⟨by positivity⟩
  have hdvd : a ∣ a * b := dvd_mul_right a b
  let project : ZMod (a * b) → ZMod a := ZMod.castHom hdvd (ZMod a)
  let represent : ZMod a → ZMod (a * b) := fun y => (y.val : ZMod (a * b))
  have inverse : ∀ y, project (represent y) = y := by
    intro y
    change ZMod.castHom hdvd (ZMod a) (y.val : ZMod (a * b)) = y
    rw [map_natCast, ZMod.natCast_zmod_val]
  have commutes : ∀ x, project ((modular_cycle (a * b)).forward x) =
      (modular_cycle a).forward (project x) := by
    intro x
    change ZMod.castHom hdvd (ZMod a) (x + 1) = ZMod.castHom hdvd (ZMod a) x + 1
    rw [map_add, map_one]
  rcases h.indivisible (ZMod a) (modular_cycle a) project represent inverse commutes with
    hall | ⟨iso, hf, -⟩
  · haveI : Fact (1 < a) := ⟨by omega⟩
    exact zero_ne_one (hall 0 1)
  · have hinj : Function.Injective project := by
      intro x y hxy
      have := congrArg iso.backward (show iso.forward x = iso.forward y by rw [hf]; exact hxy)
      rwa [iso.backward_forward, iso.backward_forward] at this
    have hcard := Fintype.card_le_of_injective project hinj
    rw [ZMod.card, ZMod.card] at hcard
    nlinarith

/-! ## Spinning all prime rings up to n (carry spin, `Spin.together`) -/

/-- Carrier of the carry spin of the rings `k₁+1, k₂+1, ...`; the empty list is the unit ring τ1. -/
def Carrier : List ℕ → Type
  | [] => Fin 1
  | k :: ks => Fin (k + 1) × Carrier ks

/-- The carry spin: the first ring is the fast dial and carries into the rest at its origin. -/
def carry : (ks : List ℕ) → FTM.Spin (Carrier ks)
  | [] => cycle 1
  | k :: ks => (cycle (k + 1)).together (carry ks) 0

/-- The size of the carry spin. -/
def size (ks : List ℕ) : ℕ := (ks.map (· + 1)).prod

theorem size_pos (ks : List ℕ) : 0 < size ks := by
  unfold size
  induction ks with
  | nil => simp
  | cons k ks ih => simp only [List.map_cons, List.prod_cons]; positivity

def carryIso : (ks : List ℕ) → FTM.Isomorphism (carry ks) (cycle (size ks))
  | [] => cycleCongr (by simp [size])
  | k :: ks =>
    trans (together_congr (cycle (k + 1)) 0 (carryIso ks))
      (trans (together_congr (cycle (k + 1)) 0
          (cycleCongr (Nat.sub_add_cancel (size_pos ks)).symm))
        (trans (carry_isomorphism k (size ks - 1))
          (cycleCongr (by
            rw [Nat.sub_add_cancel (size_pos ks)]
            simp only [size, List.map_cons, List.prod_cons]
            ring))))

theorem carry_generated : (ks : List ℕ) → ks ≠ [] → (∀ k ∈ ks, (k + 1).Prime) →
    FTM.Theorems (carry ks)
  | [], h, _ => absurd rfl h
  | [k], _, hp => by
    have e : FTM.Isomorphism (cycle (k + 1)) (carry [k]) :=
      symm (trans (carry_isomorphism k 0) (cycleCongr (by ring)))
    exact FTM.Theorems.isomorphism e (prime_ring_generated (hp k (by simp)))
  | k :: k' :: ks, _, hp =>
    FTM.Theorems.spin (prime_ring_generated (hp k (by simp)))
      (carry_generated (k' :: ks) (by simp) (fun j hj => hp j (List.mem_cons_of_mem k hj))) 0

/-- The prime rings up to `n`, as a list `2, 3, 5, ...`. -/
def primeList (n : ℕ) : List ℕ := (List.range (n + 1)).filter (fun p => p.Prime)

theorem primeList_prod (n : ℕ) : (primeList n).prod = primorial n := by
  unfold primeList primorial
  rw [Finset.prod_eq_multiset_prod]
  simp only [Finset.filter_val, Finset.range_val, ← Multiset.coe_range, Multiset.filter_coe,
    Multiset.map_coe, Multiset.prod_coe, List.map_id_fun', id_eq]

/-- **Spin all prime rings up to n**: the carry spin of τ2 τ3 τ5 ... τp. -/
def primeSpin (n : ℕ) : FTM.Spin (Carrier ((primeList n).map (· - 1))) :=
  carry ((primeList n).map (· - 1))

theorem primeSpin_size (n : ℕ) : size ((primeList n).map (· - 1)) = primorial n := by
  rw [← primeList_prod, size, List.map_map]
  congr 1
  rw [List.map_congr_left (g := id), List.map_id]
  intro p hp
  simp only [primeList, List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
  simp only [Function.comp_apply, id_eq]
  exact Nat.sub_add_cancel hp.2.one_lt.le

/-- The spun ring of all prime rings up to `n` is one ring of `primorial n` notches. -/
def primeSpinIso (n : ℕ) : FTM.Isomorphism (primeSpin n) (cycle (primorial n)) :=
  trans (carryIso _) (cycleCongr (primeSpin_size n))

theorem primeSpin_generated {n : ℕ} (hn : 2 ≤ n) : FTM.Theorems (primeSpin n) := by
  apply carry_generated
  · intro h
    have h2 : 2 ∈ primeList n := by
      simp only [primeList, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, Nat.prime_two⟩
    have : 2 - 1 ∈ (primeList n).map (· - 1) := List.mem_map_of_mem h2
    rw [h] at this
    simp at this
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    simp only [primeList, List.mem_filter, decide_eq_true_eq] at hp
    rw [Nat.sub_add_cancel hp.2.one_lt.le]
    exact hp.2

/-! ## Spinning all rings 1..n at once: the realigned ring -/

/-- All rings `1, 2, ..., n` turned one notch per tick (towers included). -/
def realign (n : ℕ) : FTM.Spin ((k : Fin n) → ZMod (k.val + 1)) where
  forward x := fun k => x k + 1
  backward x := fun k => x k - 1
  backward_forward x := funext fun k => add_sub_cancel_right (x k) 1
  forward_backward x := funext fun k => sub_add_cancel (x k) 1

theorem realign_iterate (n t : ℕ) (x : (k : Fin n) → ZMod (k.val + 1)) :
    (realign n).forward^[t] x = fun k => x k + (t : ZMod (k.val + 1)) := by
  induction t with
  | zero => funext k; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k
    change x k + (t : ZMod (k.val + 1)) + 1 = x k + ((t + 1 : ℕ) : ZMod (k.val + 1))
    rw [Nat.cast_succ, add_assoc]

/-- The rings all come back to where they started exactly at multiples of `lcm(1..n)`. -/
theorem realign_returns_iff (n t : ℕ) (x : (k : Fin n) → ZMod (k.val + 1)) :
    (realign n).forward^[t] x = x ↔ Nat.lcmUpto n ∣ t := by
  rw [realign_iterate, Nat.lcmUpto]
  constructor
  · intro h
    apply Finset.lcm_dvd
    intro m hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    have hk := congrFun h ⟨m - 1, by omega⟩
    simp only [add_eq_left] at hk
    have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    have := (ZMod.natCast_eq_zero_iff t (m - 1 + 1)).mp hk
    rwa [hm'] at this
  · intro h
    funext k
    have hlt := k.isLt
    have hk : (k.val + 1) ∣ t :=
      (Finset.dvd_lcm (s := Finset.Icc 1 n) (f := id) (b := k.val + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans h
    simp [(ZMod.natCast_eq_zero_iff t (k.val + 1)).mpr hk]

theorem realign_period (n : ℕ) (x : (k : Fin n) → ZMod (k.val + 1)) :
    Function.minimalPeriod (realign n).forward x = Nat.lcmUpto n := by
  apply Nat.dvd_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_dvd ((realign_returns_iff n _ x).mpr dvd_rfl)
  · exact (realign_returns_iff n _ x).mp (Function.isPeriodicPt_minimalPeriod _ x)

/-- The size of the realigned ring: ticks until all rings `1..n` are back at the origin. -/
noncomputable def realignSize (n : ℕ) : ℕ :=
  Function.minimalPeriod (realign n).forward (fun _ => 0)

theorem realignSize_eq (n : ℕ) : realignSize n = Nat.lcmUpto n :=
  realign_period n _

theorem realignSize_pos (n : ℕ) : 0 < realignSize n := by
  rw [realignSize_eq]; exact Nat.lcmUpto_pos n

theorem log_realignSize (n : ℕ) : Real.log (realignSize n) = Chebyshev.psi n := by
  rw [realignSize_eq, Chebyshev.psi_eq_log_lcmUpto]

theorem log_primeSpin_size (n : ℕ) :
    Real.log (size ((primeList n).map (· - 1))) = Chebyshev.theta n := by
  rw [primeSpin_size, Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]

/-! ## Growth of the realigned ring, one ring at a time -/

theorem psi_succ_sub (n : ℕ) :
    Chebyshev.psi ((n + 1 : ℕ) : ℝ) - Chebyshev.psi (n : ℝ) = Λ (n + 1) := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast,
    Finset.sum_Icc_succ_top (by omega)]
  ring

/-- Adding the ring `n+1` multiplies the realigned ring by `p` when `n+1` is a tower level `p^k`,
and leaves it unchanged otherwise. -/
theorem realign_growth (n : ℕ) :
    realignSize (n + 1) = realignSize n * (if IsPrimePow (n + 1) then (n + 1).minFac else 1) := by
  have hpos := realignSize_pos n
  have hg : 0 < (if IsPrimePow (n + 1) then (n + 1).minFac else 1) := by
    split_ifs
    · exact Nat.minFac_pos _
    · exact one_pos
  have hlog : Real.log (realignSize (n + 1)) =
      Real.log ((realignSize n * (if IsPrimePow (n + 1) then (n + 1).minFac else 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hpos.ne') (by exact_mod_cast hg.ne'),
      log_realignSize, log_realignSize]
    have h := psi_succ_sub n
    rw [vonMangoldt_apply] at h
    split_ifs at h ⊢
    · linarith
    · simp only [Nat.cast_one, Real.log_one, add_zero]
      linarith
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast realignSize_pos (n + 1)))
    (Set.mem_Ioi.mpr (by positivity)) hlog
  exact_mod_cast this

/-! ## The e relationship and its wobble -/

/-- How far the realigned ring is from `e^n`: log of its size minus the count. -/
noncomputable def wobble (n : ℕ) : ℝ := Real.log (realignSize n) - n

/-- The same for the prime-only carry spin (size `primorial n`). -/
noncomputable def primeWobble (n : ℕ) : ℝ := Real.log (size ((primeList n).map (· - 1))) - n

theorem wobble_eq (n : ℕ) : wobble n = Chebyshev.psi n - n := by
  rw [wobble, log_realignSize]

theorem primeWobble_eq (n : ℕ) : primeWobble n = Chebyshev.theta n - n := by
  rw [primeWobble, log_primeSpin_size]

/-- Each tick: the spin grows by `Λ(n+1)` and the count by one click. -/
theorem wobble_step (n : ℕ) : wobble (n + 1) - wobble n = Λ (n + 1) - 1 := by
  rw [wobble_eq, wobble_eq, ← psi_succ_sub n]
  push_cast
  ring

/-- The prime-only spin always lags the realigned ring by its missing tower levels. -/
theorem primeWobble_le_wobble (n : ℕ) : primeWobble n ≤ wobble n := by
  rw [wobble_eq, primeWobble_eq]
  linarith [Chebyshev.theta_le_psi (n : ℝ)]

theorem wobble_sub_primeWobble_le {n : ℕ} (hn : 1 ≤ n) :
    wobble n - primeWobble n ≤ 2 * Real.sqrt n * Real.log n := by
  rw [wobble_eq, primeWobble_eq]
  have := Chebyshev.psi_sub_theta_le (x := (n : ℝ)) (by exact_mod_cast hn)
  linarith

/-! ## Carry spin of all rings = carry spin of the realigned rings at every scale -/

theorem log_factorial_eq (n : ℕ) :
    Real.log (n.factorial) = ∑ m ∈ Finset.Ioc 0 n, Real.log m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ← ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'), add_comm]

theorem sum_log_eq_sum_vonMangoldt (n : ℕ) :
    ∑ m ∈ Finset.Ioc 0 n, Real.log m = ∑ d ∈ Finset.Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  have h := sum_Ioc_mul_zeta_eq_sum (R := ℝ) Λ n
  rw [vonMangoldt_mul_zeta] at h
  simpa [log_apply] using h

theorem scales_mem (n e k : ℕ) :
    e ∈ Finset.Icc 1 n ∧ k ∈ Finset.Ioc 0 (n / e) ↔
      e ∈ Finset.Icc 1 (n / k) ∧ k ∈ Finset.Ioc 0 n := by
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨he1, hen⟩, hk0, hke⟩
    rw [Nat.le_div_iff_mul_le (by omega)] at hke
    exact ⟨⟨he1, (Nat.le_div_iff_mul_le hk0).mpr (by nlinarith)⟩, hk0, by nlinarith⟩
  · rintro ⟨⟨he1, hek⟩, hk0, hkn⟩
    rw [Nat.le_div_iff_mul_le hk0] at hek
    exact ⟨⟨he1, by nlinarith⟩, hk0, (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)⟩

/-- **The carry spin of all rings up to `n` (size `n!`) against the realigned rings at every
scale `n/d`**: `log n! = Σ_{d ≤ n} ψ(n/d)`. -/
theorem log_factorial_eq_sum_psi (n : ℕ) :
    Real.log (n.factorial) = ∑ d ∈ Finset.Icc 1 n, Chebyshev.psi ((n / d : ℕ) : ℝ) := by
  rw [log_factorial_eq, sum_log_eq_sum_vonMangoldt]
  simp only [Chebyshev.psi, Nat.floor_natCast]
  rw [Finset.sum_comm' (scales_mem n)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]

theorem factorial_eq_prod_lcmUpto (n : ℕ) :
    n.factorial = ∏ d ∈ Finset.Icc 1 n, Nat.lcmUpto (n / d) := by
  have hpos : 0 < ∏ d ∈ Finset.Icc 1 n, Nat.lcmUpto (n / d) :=
    Finset.prod_pos fun d _ => Nat.lcmUpto_pos _
  have hlog : Real.log (n.factorial) = Real.log ((∏ d ∈ Finset.Icc 1 n, Nat.lcmUpto (n / d) : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum_psi, Nat.cast_prod, Real.log_prod]
    · exact Finset.sum_congr rfl fun d _ => Chebyshev.psi_eq_log_lcmUpto _
    · intro d _
      exact_mod_cast (Nat.lcmUpto_pos _).ne'
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast Nat.factorial_pos n))
    (Set.mem_Ioi.mpr (by exact_mod_cast hpos)) hlog
  exact_mod_cast this

#print axioms prime_axioms
#print axioms prime_ring_generated
#print axioms composite_not_axioms
#print axioms carryIso
#print axioms carry_generated
#print axioms primeSpinIso
#print axioms primeSpin_generated
#print axioms realign_returns_iff
#print axioms realign_period
#print axioms realignSize_eq
#print axioms log_realignSize
#print axioms log_primeSpin_size
#print axioms realign_growth
#print axioms wobble_eq
#print axioms primeWobble_eq
#print axioms wobble_step
#print axioms primeWobble_le_wobble
#print axioms wobble_sub_primeWobble_le
#print axioms log_factorial_eq_sum_psi
#print axioms factorial_eq_prod_lcmUpto

end FTM.EEquation
