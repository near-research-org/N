-- ============================================================================
-- Cubic Laplacian Rigidity, Forced Prime Order, and Spectral Un-Crossing
--
-- Standalone Lean 4 (zero explicit imports, Lean Init prelude only, no Mathlib,
-- STRICTLY ZERO axioms across all 192 declarations: not even `propext`,
-- `Classical.choice`, `Quot.sound`, or `ofReduceBool`).
--
-- Verify in ~3s with:
--   lean SpectralPrimeOrder.lean
--
-- Repo: https://github.com/near-research-org/N
--
-- Proved theorems on arbitrary finite loopless weighted undirected graphs G:
--   1. Depth-2 Laplacian Rigidity (`cubic_exact_laplacian`,
--      `depth_two_unique_exact_laplacian`, `higher_depth_nonconstant_ratio`):
--      For E_d(V) = vol(V)^(d+1) and bipartition energy
--      E_d(A, A^c) = vol(A)^(d+1) + vol(A^c)^(d+1) + beta * vol(V)^d * cut(A),
--      d = 2 is the UNIQUE degree where E_d(V) - E_d(A, A^c) equals
--      3*(f_A^T D f_A) - beta*(f_A^T L f_A) identically across all balances
--      with zero Cheeger slack. Every d >= 3 strictly violates balance invariance.
--   2. Complete-Prime Rigidity & Fixed-Size Birth Order
--      (`universal_rayleigh_ceiling`, `prime_size_ceiling`,
--      `kn_exact_rayleigh`, `kn_is_prime_at_birth`, `complete_prime_rigidity`):
--      Every loopless n-vertex graph (n >= 2) has a nontrivial singleton cut
--      satisfying (n-1)*(f^T L f) <= n*(f^T D f), so no positive-degree n-vertex
--      graph is beta-prime below beta = 3*(n-1)/n.
--      For every n >= 2 and every simple graph G with no isolated vertices:
--        G is (3*(n-1)/n)-prime  <->  G = K_n.
--      Thus K_n is the unique simple positive-degree prime at size n at its birth
--      scale, ordering complete primes strictly as K_2 (3/2) < K_3 (2) < K_4 (9/4) < ... -> 3.
--   3. Exact Cubic Un-Crossing & `mu > 4*gamma` Sufficient Phase Boundary
--      (`cubic_uncrossing_exact_identity`, `expander_atom_uncrossing`,
--      `cubic_phase_boundary`, `uncross_all_atoms`):
--      No optimal cut can slice an internal mu-expander block P with boundary
--      leakage <= gamma once beta*(mu - 2*gamma) > 3*(1 + gamma).
--      Whenever mu > 4*gamma, at beta* = 6*(1 + gamma)/mu both un-crossing
--      and composite reducibility hold simultaneously, forcing every global
--      minimum cut to respect all prime atoms.
--   4. Non-Unique Prime Partition Counterexample
--      (`c4_non_unique_prime_factorization`):
--      Exhaustive kernel-checked proof over all 16 cuts of C_4 and all 4 cuts
--      of K_2 at beta = 2: C_4 has two distinct crossing globally optimal
--      bipartitions ({0,1}|{2,3} and {0,3}|{1,2}) into strictly 2-prime K_2 atoms.
--   5. Quotient Renormalization, Concrete Witness & Realized Graph Tower
--      (`quotient_rayleigh_renormalization`, `quasiprime_two_scale_existence`,
--      `twoK3_quasiprime_witness`, `quasiprime_tower_unbounded`,
--      `quasiprime_graph_tower`):
--      A composite graph built from mu-expander atoms wired along quotient H
--      at coupling ratio gamma obeys R_G(f_S) = (gamma/(1+gamma))*R_H(f_S).
--      When mu > 4*gamma (under the quotient/gap/uncrossing hypotheses), the
--      exact same graph is strictly composite at fine scale beta_1 and
--      beta_2-prime (no nontrivial cut reduces energy) at coarse scale beta_2,
--      witnessed constructively on `twoK3Coupled : WGraph 6` at beta_1 = 5
--      and beta_2 = 15/2. Iterated K_2 refinement builds an explicit infinite
--      graph family `towerGraph gd gn L` on 2^(L+1) vertices whose EXACT prime
--      birth scale is beta_L = (3/2)*((gd+gn)/gn)^L -> infinity (beta_L-prime
--      at beta_L and strictly non-prime at every rational scale < beta_L; e.g.
--      gn=1, gd=3 yields exact thresholds 3/2, 6, 24, 96, ... on 2, 4, 8, 16, ...
--      vertices).
-- ============================================================================

namespace SpectralPrimeOrder

-- ----------------------------------------------------------------------------
-- 0. Strict Zero-Axiom Nat / Int / Fin / Finite-Sum Micro-Prelude
--    (Lean 4's Init uses `propext` in several basic lemmas such as
--     `Nat.mul_assoc` and `Fin.cases`; we prove these directly for 0 axioms.)
-- ----------------------------------------------------------------------------

def sq (x : Nat) : Nat := x * x
def cube (x : Nat) : Nat := x * x * x
def sqInt (x : Int) : Nat := x.natAbs * x.natAbs
def sqDiff (x y : Int) : Nat := (x - y).natAbs * (x - y).natAbs

private def finCases {n : Nat} {motive : Fin (n + 1) → Sort u}
    (z : motive ⟨0, Nat.zero_lt_succ n⟩)
    (s : ∀ i : Fin n, motive i.succ) : ∀ i : Fin (n + 1), motive i
  | ⟨0, _⟩ => z
  | ⟨k + 1, h⟩ => s ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem ite_pos0 {α : Sort u} {P : Prop} [h : Decidable P] (hp : P) (t e : α) :
    (if P then t else e) = t := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_neg0 {α : Sort u} {P : Prop} [h : Decidable P] (hnp : ¬P) (t e : α) :
    (if P then t else e) = e := by
  cases h with
  | isTrue hp => exact False.elim (hnp hp)
  | isFalse _ => rfl

private theorem add_mul0 (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc0 (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change a * b * k + a * b = a * (b * k + b)
    rw [ih, Nat.mul_add]

private theorem mul_lcomm0 (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc0 a b c, Nat.mul_comm a b, mul_assoc0 b a c]

private theorem mul_rcomm0 (a b c : Nat) : a * b * c = a * c * b := by
  rw [mul_assoc0, Nat.mul_comm b c, ← mul_assoc0]

private theorem add_lcancel0 : ∀ {c a b : Nat}, c + a = c + b → a = b
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | c + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_lcancel0 (Nat.succ.inj h)

private theorem add_rcancel0 {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact add_lcancel0 h

private theorem le_of_add_le_l0 : ∀ {c a b : Nat}, c + a ≤ c + b → a ≤ b
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | c + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact le_of_add_le_l0 (Nat.le_of_succ_le_succ h)

private theorem le_of_add_le_r0 {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact le_of_add_le_l0 h

private theorem lt_of_mul_lt_l0 {c a b : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c hge) h))

private theorem lt_of_mul_lt_r0 {c a b : Nat} (h : a * c < b * c) : a < b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact lt_of_mul_lt_l0 h

private theorem le_of_mul_le_r0 {c a b : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact Nat.le_of_mul_le_mul_left h hc

private theorem sub_add_cancel0 : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => by rw [Nat.sub_zero, Nat.add_zero]
  | 0, _ + 1, h => by cases h
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (sub_add_cancel0 (Nat.le_of_succ_le_succ h))

private theorem sub_zero_of_le0 : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    exact sub_zero_of_le0 (Nat.le_of_succ_le_succ h)

private theorem lt_of_sub_succ0 : ∀ {a b k : Nat}, a - b = k + 1 → b < a
  | 0, b, k, h => by rw [Nat.zero_sub] at h; cases h
  | a + 1, 0, _, _ => Nat.zero_lt_succ a
  | a + 1, b + 1, k, h => by
    rw [Nat.succ_sub_succ] at h
    exact Nat.succ_lt_succ (lt_of_sub_succ0 h)

private theorem beq_refl0 : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_refl0 n

private theorem fin_beq_true_iff {n : Nat} (i j : Fin n) : (i == j) = true ↔ i = j := by
  constructor
  · intro h; exact of_decide_eq_true h
  · intro h; cases h; exact decide_eq_true rfl

private theorem fin_beq_refl {n : Nat} (i : Fin n) : (i == i) = true :=
  decide_eq_true rfl

private theorem fin_beq_false_of_ne {n : Nat} {i j : Fin n} (h : i ≠ j) : (i == j) = false := by
  cases hb : (i == j) with
  | false => rfl
  | true => exact False.elim (h ((fin_beq_true_iff i j).mp hb))

private theorem two_mul0 (a : Nat) : 2 * a = a + a := by
  change (1 + 1) * a = a + a
  rw [add_mul0, Nat.one_mul]

private theorem not_lt_of_le0 {a b : Nat} (h : b ≤ a) : ¬(a < b) :=
  fun hlt => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt h)

private theorem lt_or_eq_of_le0 {a b : Nat} (h : a ≤ b) : a < b ∨ a = b := by
  cases Nat.lt_trichotomy a b with
  | inl hlt => exact Or.inl hlt
  | inr hr =>
    cases hr with
    | inl heq => exact Or.inr heq
    | inr hgt => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h hgt))

private theorem eq_zero_of_le_zero0 {a : Nat} (h : a ≤ 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ _ => cases h

private theorem one_pow0 : ∀ n : Nat, 1 ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ, one_pow0 n]

-- Tiny zero-axiom AC permutation normalizer for Nat sums and products
private def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBle a b

private def insertKV (k : Nat) (x : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, x)]
  | (k', x') :: xs => if natBle k k' then (k, x) :: (k', x') :: xs else (k', x') :: insertKV k x xs

private def sortKV : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k, x) :: xs => insertKV k x (sortKV xs)

private def evalAddKV : List (Nat × Nat) → Nat
  | [] => 0
  | (_, x) :: xs => x + evalAddKV xs

private def evalMulKV : List (Nat × Nat) → Nat
  | [] => 1
  | (_, x) :: xs => x * evalMulKV xs

private theorem evalAddKV_insert (k x : Nat) (xs : List (Nat × Nat)) :
    evalAddKV (insertKV k x xs) = x + evalAddKV xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k' x' =>
      unfold insertKV
      cases natBle k k' with
      | true => rfl
      | false =>
        change x' + evalAddKV (insertKV k x tl) = x + (x' + evalAddKV tl)
        rw [ih, Nat.add_left_comm]

private theorem evalAddKV_sort (xs : List (Nat × Nat)) :
    evalAddKV (sortKV xs) = evalAddKV xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k x =>
      change evalAddKV (insertKV k x (sortKV tl)) = x + evalAddKV tl
      rw [evalAddKV_insert, ih]

private theorem evalMulKV_insert (k x : Nat) (xs : List (Nat × Nat)) :
    evalMulKV (insertKV k x xs) = x * evalMulKV xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k' x' =>
      unfold insertKV
      cases natBle k k' with
      | true => rfl
      | false =>
        change x' * evalMulKV (insertKV k x tl) = x * (x' * evalMulKV tl)
        rw [ih, mul_lcomm0]

private theorem evalMulKV_sort (xs : List (Nat × Nat)) :
    evalMulKV (sortKV xs) = evalMulKV xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k x =>
      change evalMulKV (insertKV k x (sortKV tl)) = x * evalMulKV tl
      rw [evalMulKV_insert, ih]

private theorem add_perm {xs ys : List (Nat × Nat)} (h : sortKV xs = sortKV ys) :
    evalAddKV xs = evalAddKV ys := by
  rw [← evalAddKV_sort xs, ← evalAddKV_sort ys, h]

private theorem mul_perm {xs ys : List (Nat × Nat)} (h : sortKV xs = sortKV ys) :
    evalMulKV xs = evalMulKV ys := by
  rw [← evalMulKV_sort xs, ← evalMulKV_sort ys, h]

-- Int-to-Nat squared difference helpers (0 axioms)
private theorem subNatNat_self (n : Nat) : Int.subNatNat n n = Int.ofNat 0 := by
  unfold Int.subNatNat
  rw [Nat.sub_self]

theorem sqInt_ofNat (b : Nat) : sqInt (Int.ofNat b) = sq b := rfl

theorem sqInt_negOfNat (a : Nat) : sqInt (Int.negOfNat a) = sq a := by
  cases a with
  | zero => rfl
  | succ _ => rfl

theorem sqDiff_same (x : Int) : sqDiff x x = 0 := by
  unfold sqDiff
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      change (Int.subNatNat (k + 1) (k + 1)).natAbs * (Int.subNatNat (k + 1) (k + 1)).natAbs = 0
      rw [subNatNat_self]; rfl
  | negSucc n =>
    change (Int.subNatNat (n + 1) (n + 1)).natAbs * (Int.subNatNat (n + 1) (n + 1)).natAbs = 0
    rw [subNatNat_self]; rfl

theorem sqDiff_pos_neg (a b : Nat) : sqDiff (Int.ofNat b) (Int.negOfNat a) = sq (a + b) := by
  unfold sqDiff sq
  cases a with
  | zero =>
    change (Int.ofNat (b + 0)).natAbs * (Int.ofNat (b + 0)).natAbs = (0 + b) * (0 + b)
    rw [Nat.add_zero, Nat.zero_add]; rfl
  | succ k =>
    change (Int.ofNat (b + (k + 1))).natAbs * (Int.ofNat (b + (k + 1))).natAbs = (k + 1 + b) * (k + 1 + b)
    rw [Nat.add_comm b (k + 1)]; rfl

theorem sqDiff_neg_pos (a b : Nat) : sqDiff (Int.negOfNat a) (Int.ofNat b) = sq (a + b) := by
  unfold sqDiff sq
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ m =>
      change (Int.subNatNat 0 (m + 1)).natAbs * (Int.subNatNat 0 (m + 1)).natAbs = (0 + (m + 1)) * (0 + (m + 1))
      unfold Int.subNatNat
      rw [Nat.zero_add]; rfl
  | succ k =>
    cases b with
    | zero =>
      change (Int.negSucc k).natAbs * (Int.negSucc k).natAbs = (k + 1 + 0) * (k + 1 + 0)
      rw [Nat.add_zero]; rfl
    | succ m =>
      change (Int.negSucc (k + m + 1)).natAbs * (Int.negSucc (k + m + 1)).natAbs =
             (k + 1 + (m + 1)) * (k + 1 + (m + 1))
      have h : k + m + 1 + 1 = k + 1 + (m + 1) := by
        rw [Nat.add_assoc k m 1, Nat.add_comm m 1, ← Nat.add_assoc k 1 m, Nat.add_assoc, Nat.add_comm m 1]
      change (k + m + 1 + 1) * (k + m + 1 + 1) = (k + 1 + (m + 1)) * (k + 1 + (m + 1))
      rw [h]

-- Pure structural finite sums over Fin n
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ)

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ) =
           g ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => g i.succ)
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + sumFin n (fun _ => 0) = 0
    rw [Nat.zero_add, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f ⟨0, Nat.zero_lt_succ n⟩ + g ⟨0, Nat.zero_lt_succ n⟩) +
           sumFin n (fun i => f i.succ + g i.succ) =
           (f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ)) +
           (g ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => g i.succ))
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [Nat.add_assoc, Nat.add_left_comm (g ⟨0, Nat.zero_lt_succ n⟩), ← Nat.add_assoc]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => exact (Nat.mul_zero c).symm
  | succ n ih =>
    change c * f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => c * f i.succ) =
           c * (f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ))
    rw [ih (fun i => f i.succ), Nat.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ n ih =>
    change f ⟨0, Nat.zero_lt_succ n⟩ * c + sumFin n (fun i => f i.succ * c) =
           (f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ)) * c
    rw [ih (fun i => f i.succ), add_mul0]

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    change f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ) ≤
           g ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => g i.succ)
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩) (ih (fun i => h i.succ))

theorem sumFin_lt_of_le_and_lt {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (u : Fin n) (hlt : f u < g u) :
    sumFin n f < sumFin n g := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    change f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ) <
           g ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => g i.succ)
    revert hlt
    refine finCases (motive := fun u => f u < g u → _) ?_ ?_ u
    · intro h0; exact Nat.add_lt_add_of_lt_of_le h0 (sumFin_le (fun i => hle i.succ))
    · intro u' hu'; exact Nat.add_lt_add_of_le_of_lt (hle ⟨0, Nat.zero_lt_succ n⟩) (ih (fun i => hle i.succ) u' hu')

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ n ih =>
    change c + sumFin n (fun _ => c) = (n + 1) * c
    rw [ih, add_mul0, Nat.one_mul, Nat.add_comm]

theorem sumFin_swap {m n : Nat} (h : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => h i j)) =
    sumFin n (fun j => sumFin m (fun i => h i j)) := by
  induction m with
  | zero =>
    change 0 = sumFin n (fun _ => 0)
    exact (sumFin_zero n).symm
  | succ m ih =>
    change sumFin n (fun j => h ⟨0, Nat.zero_lt_succ m⟩ j) +
           sumFin m (fun i => sumFin n (fun j => h i.succ j)) =
           sumFin n (fun j => h ⟨0, Nat.zero_lt_succ m⟩ j + sumFin m (fun i => h i.succ j))
    rw [ih (fun i j => h i.succ j), ← sumFin_add]

theorem sumFin_split_bool {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat) :
    sumFin n (fun i => cond (p i) (f i) 0) +
    sumFin n (fun i => cond (!p i) (f i) 0) = sumFin n f := by
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  cases p i with
  | true => exact Nat.add_zero (f i)
  | false => exact Nat.zero_add (f i)

theorem sumFin_single {n : Nat} (u : Fin n) (f : Fin n → Nat) :
    sumFin n (fun i => cond (i == u) (f i) 0) = f u := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    refine finCases (motive := fun u => sumFin (n + 1) (fun i => cond (i == u) (f i) 0) = f u) ?_ ?_ u
    · change cond ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == ⟨0, Nat.zero_lt_succ n⟩) (f ⟨0, Nat.zero_lt_succ n⟩) 0 +
             sumFin n (fun i => cond (i.succ == (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))) (f i.succ) 0) =
             f ⟨0, Nat.zero_lt_succ n⟩
      have hrest : sumFin n (fun i => cond (i.succ == (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))) (f i.succ) 0) = 0 := by
        apply Eq.trans _ (sumFin_zero n)
        apply sumFin_congr; intro i
        rw [fin_beq_false_of_ne (fun h => by have := congrArg Fin.val h; cases this)]; rfl
      rw [hrest, Nat.add_zero, fin_beq_refl]; rfl
    · intro u'
      change cond ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == u'.succ) (f ⟨0, Nat.zero_lt_succ n⟩) 0 +
             sumFin n (fun i => cond (i.succ == u'.succ) (f i.succ) 0) = f u'.succ
      have h0 : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == u'.succ) = false :=
        fin_beq_false_of_ne (fun h => by have := congrArg Fin.val h; cases this)
      have hsub : sumFin n (fun i => cond (i.succ == u'.succ) (f i.succ) 0) =
                  sumFin n (fun i => cond (i == u') (f i.succ) 0) := by
        apply sumFin_congr; intro i
        have heq : (i.succ == u'.succ) = (i == u') := by
          cases hb : (i == u') with
          | true => rw [(fin_beq_true_iff i u').mp hb]; exact fin_beq_refl u'.succ
          | false =>
            apply fin_beq_false_of_ne
            intro hsucc
            have hv : i.1 = u'.1 := Nat.succ.inj (congrArg Fin.val hsucc)
            have hi : i = u' := by cases i; cases u'; cases hv; rfl
            rw [hi, fin_beq_refl] at hb; cases hb
        rw [heq]
      rw [h0, hsub, ih u' (fun i => f i.succ)]
      exact Nat.zero_add (f u'.succ)

theorem sumFin_pair_distinct {n : Nat} {u v : Fin n} (huv : u ≠ v) (f : Fin n → Nat) :
    sumFin n (fun i => cond ((i == u) || (i == v)) (f i) 0) = f u + f v := by
  have hsplit : sumFin n (fun i => cond ((i == u) || (i == v)) (f i) 0) =
                sumFin n (fun i => cond (i == u) (f i) 0 + cond (i == v) (f i) 0) := by
    apply sumFin_congr; intro i
    cases hiu : (i == u) with
    | true =>
      have hiEq : i = u := (fin_beq_true_iff i u).mp hiu
      rw [fin_beq_false_of_ne (fun h => huv (hiEq.symm.trans h))]
      exact (Nat.add_zero (f i)).symm
    | false =>
      cases (i == v) with
      | true => exact (Nat.zero_add (f i)).symm
      | false => rfl
  rw [hsplit, sumFin_add, sumFin_single, sumFin_single]

theorem sumFin_le_of_single {n : Nat} (u : Fin n) (f : Fin n → Nat) :
    f u ≤ sumFin n f := by
  rw [← sumFin_single u f]
  apply sumFin_le; intro i
  cases (i == u) with
  | true => exact Nat.le_refl _
  | false => exact Nat.zero_le _

theorem sumFin_upper_double {n : Nat} (h : Fin n → Fin n → Nat)
    (hsymm : ∀ i j, h i j = h j i) (hdiag : ∀ i, h i i = 0) :
    2 * sumFin n (fun i => sumFin n (fun j => if i.1 < j.1 then h i j else 0)) =
    sumFin n (fun i => sumFin n (fun j => h i j)) := by
  have hpair : ∀ i j : Fin n,
      h i j = (if i.1 < j.1 then h i j else 0) + (if j.1 < i.1 then h i j else 0) := by
    intro i j
    cases Nat.lt_trichotomy i.1 j.1 with
    | inl hlt =>
      rw [ite_pos0 hlt, ite_neg0 (not_lt_of_le0 (Nat.le_of_lt hlt)), Nat.add_zero]
    | inr hrest =>
      cases hrest with
      | inl heq =>
        have hfin : i = j := by cases i; cases j; cases heq; rfl
        have h1 : ¬(i.1 < j.1) := by rw [heq]; exact Nat.lt_irrefl _
        have h2 : ¬(j.1 < i.1) := by rw [heq]; exact Nat.lt_irrefl _
        rw [ite_neg0 h1, ite_neg0 h2, hfin, hdiag j]
      | inr hgt =>
        rw [ite_neg0 (not_lt_of_le0 (Nat.le_of_lt hgt)), ite_pos0 hgt, Nat.zero_add]
  have hsum : sumFin n (fun i => sumFin n (fun j => h i j)) =
      sumFin n (fun i => sumFin n (fun j => if i.1 < j.1 then h i j else 0)) +
      sumFin n (fun i => sumFin n (fun j => if j.1 < i.1 then h i j else 0)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro i
    rw [← sumFin_add]
    apply sumFin_congr; intro j
    exact hpair i j
  have hflip : sumFin n (fun i => sumFin n (fun j => if j.1 < i.1 then h i j else 0)) =
      sumFin n (fun i => sumFin n (fun j => if i.1 < j.1 then h i j else 0)) := by
    rw [sumFin_swap]
    apply sumFin_congr; intro j
    apply sumFin_congr; intro i
    rw [hsymm i j]
  rw [hsum, hflip, two_mul0]

-- ----------------------------------------------------------------------------
-- 1. Finite Weighted Undirected Graphs, Laplacian, and Cubic Partition Energy
-- ----------------------------------------------------------------------------

structure WGraph (n : Nat) where
  w : Fin n → Fin n → Nat
  symm : ∀ i j, w i j = w j i
  loopless : ∀ i, w i i = 0

def deg {n : Nat} (G : WGraph n) (i : Fin n) : Nat :=
  sumFin n (fun j => G.w i j)

def volTotal {n : Nat} (G : WGraph n) : Nat :=
  sumFin n (fun i => deg G i)

def volMask {n : Nat} (G : WGraph n) (m : Fin n → Bool) : Nat :=
  sumFin n (fun i => cond (m i) (deg G i) 0)

def volSide {n : Nat} (G : WGraph n) (inA : Fin n → Bool) (side : Bool) : Nat :=
  sumFin n (fun i => cond (inA i == side) (deg G i) 0)

def crossWeight {n : Nat} (G : WGraph n) (m1 m2 : Fin n → Bool) : Nat :=
  sumFin n (fun i => cond (m1 i) (sumFin n (fun j => cond (m2 j) (G.w i j) 0)) 0)

def cutWeight {n : Nat} (G : WGraph n) (inA : Fin n → Bool) : Nat :=
  crossWeight G inA (fun j => !inA j)

-- Exact D-orthogonal cut vector: f_A(i) = vol(A^c) on A, -vol(A) on A^c
def cutVec {n : Nat} (G : WGraph n) (inA : Fin n → Bool) (i : Fin n) : Int :=
  cond (inA i) (Int.ofNat (volSide G inA false)) (Int.negOfNat (volSide G inA true))

-- Standard weighted D-norm squared: f^T D f = sum_i d_i f_i^2
def quadD {n : Nat} (G : WGraph n) (f : Fin n → Int) : Nat :=
  sumFin n (fun i => deg G i * sqInt (f i))

-- Standard undirected graph Laplacian quadratic form: f^T L f = sum_{i < j} w_ij (f_i - f_j)^2
def quadL {n : Nat} (G : WGraph n) (f : Fin n → Int) : Nat :=
  sumFin n (fun i => sumFin n (fun j => if i.1 < j.1 then G.w i j * sqDiff (f i) (f j) else 0))

def IsNontrivial {n : Nat} (inA : Fin n → Bool) : Prop :=
  (∃ i : Fin n, inA i = true) ∧ (∃ j : Fin n, inA j = false)

-- Cleared-denominator cubic partition energy at coupling beta = p / q (q > 0):
--   Unified: q * vol(V)^3
--   Split:   q * (vol(A)^3 + vol(A^c)^3) + p * vol(V)^2 * cut(A)
def cubicUnified {n : Nat} (G : WGraph n) (q : Nat) : Nat :=
  q * cube (volTotal G)

def cubicSplit {n : Nat} (G : WGraph n) (inA : Fin n → Bool) (p q : Nat) : Nat :=
  q * (cube (volSide G inA true) + cube (volSide G inA false)) +
  p * sq (volTotal G) * cutWeight G inA

def IsBetaPrime {n : Nat} (G : WGraph n) (p q : Nat) : Prop :=
  0 < q ∧ ∀ inA : Fin n → Bool, IsNontrivial inA → cubicUnified G q ≤ cubicSplit G inA p q

-- Core graph identities

theorem volSide_true_eq_mask {n : Nat} (G : WGraph n) (inA : Fin n → Bool) :
    volSide G inA true = volMask G inA := by
  unfold volSide volMask
  apply sumFin_congr; intro i
  cases inA i <;> rfl

theorem volSide_false_eq_mask {n : Nat} (G : WGraph n) (inA : Fin n → Bool) :
    volSide G inA false = volMask G (fun i => !inA i) := by
  unfold volSide volMask
  apply sumFin_congr; intro i
  dsimp only
  cases inA i <;> rfl

theorem volSide_add {n : Nat} (G : WGraph n) (inA : Fin n → Bool) :
    volSide G inA true + volSide G inA false = volTotal G := by
  rw [volSide_true_eq_mask, volSide_false_eq_mask]
  exact sumFin_split_bool inA (fun i => deg G i)

theorem crossWeight_symm {n : Nat} (G : WGraph n) (m1 m2 : Fin n → Bool) :
    crossWeight G m1 m2 = crossWeight G m2 m1 := by
  unfold crossWeight
  have h1 : sumFin n (fun i => cond (m1 i) (sumFin n (fun j => cond (m2 j) (G.w i j) 0)) 0) =
            sumFin n (fun i => sumFin n (fun j => cond (m1 i) (cond (m2 j) (G.w i j) 0) 0)) := by
    apply sumFin_congr; intro i
    cases m1 i with
    | true => rfl
    | false => exact (sumFin_zero n).symm
  have h2 : sumFin n (fun j => cond (m2 j) (sumFin n (fun i => cond (m1 i) (G.w j i) 0)) 0) =
            sumFin n (fun j => sumFin n (fun i => cond (m2 j) (cond (m1 i) (G.w j i) 0) 0)) := by
    apply sumFin_congr; intro j
    cases m2 j with
    | true => rfl
    | false => exact (sumFin_zero n).symm
  rw [h1, h2, sumFin_swap]
  apply sumFin_congr; intro j
  apply sumFin_congr; intro i
  cases m1 i <;> cases m2 j
  · rfl
  · rfl
  · rfl
  · exact G.symm i j

theorem volMask_eq_cross_all {n : Nat} (G : WGraph n) (m : Fin n → Bool) :
    volMask G m = crossWeight G m (fun _ => true) := by
  unfold volMask crossWeight deg
  apply sumFin_congr; intro i
  cases m i <;> rfl

theorem crossWeight_split_right {n : Nat} (G : WGraph n) (m p : Fin n → Bool) :
    crossWeight G m p + crossWeight G m (fun j => !p j) = volMask G m := by
  rw [volMask_eq_cross_all]
  unfold crossWeight
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  cases m i with
  | false => rfl
  | true => exact sumFin_split_bool p (fun j => G.w i j)

theorem crossWeight_split_right_mask {n : Nat} (G : WGraph n) (m m2 p : Fin n → Bool) :
    crossWeight G m (fun j => m2 j && p j) + crossWeight G m (fun j => m2 j && !p j) =
    crossWeight G m m2 := by
  unfold crossWeight
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  cases m i with
  | false => rfl
  | true =>
    change sumFin n (fun j => cond (m2 j && p j) (G.w i j) 0) +
           sumFin n (fun j => cond (m2 j && !p j) (G.w i j) 0) =
           sumFin n (fun j => cond (m2 j) (G.w i j) 0)
    rw [← sumFin_add]
    apply sumFin_congr; intro j
    cases m2 j with
    | false => rfl
    | true => cases p j with | true => exact Nat.add_zero _ | false => exact Nat.zero_add _

theorem crossWeight_split_left_mask {n : Nat} (G : WGraph n) (m1 m2 p : Fin n → Bool) :
    crossWeight G (fun i => m1 i && p i) m2 + crossWeight G (fun i => m1 i && !p i) m2 =
    crossWeight G m1 m2 := by
  rw [crossWeight_symm, crossWeight_symm (m1 := fun i => m1 i && !p i), crossWeight_symm (m1 := m1)]
  exact crossWeight_split_right_mask G m2 m1 p

theorem crossWeight_le_of_imp_right {n : Nat} (G : WGraph n) {m1 m2 m3 : Fin n → Bool}
    (h : ∀ j, m2 j = true → m3 j = true) :
    crossWeight G m1 m2 ≤ crossWeight G m1 m3 := by
  unfold crossWeight
  apply sumFin_le; intro i
  cases m1 i with
  | false => exact Nat.le_refl 0
  | true =>
    apply sumFin_le; intro j
    cases hm2 : m2 j with
    | false => exact Nat.zero_le _
    | true => rw [h j hm2]; exact Nat.le_refl _

theorem volMask_split {n : Nat} (G : WGraph n) (m p : Fin n → Bool) :
    volMask G (fun i => m i && p i) + volMask G (fun i => m i && !p i) = volMask G m := by
  unfold volMask
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  dsimp only
  cases m i with
  | false => rfl
  | true => cases p i with | true => exact Nat.add_zero _ | false => exact Nat.zero_add _

-- Exact verification that `quadL G f` is (1/2) * sum_{i,j} w_ij (f_i - f_j)^2
theorem two_mul_quadL_eq_full {n : Nat} (G : WGraph n) (f : Fin n → Int) :
    2 * quadL G f = sumFin n (fun i => sumFin n (fun j => G.w i j * sqDiff (f i) (f j))) := by
  unfold quadL
  apply sumFin_upper_double (fun i j => G.w i j * sqDiff (f i) (f j))
  · intro i j
    rw [G.symm i j]
    unfold sqDiff
    have habs : (f i - f j).natAbs = (f j - f i).natAbs := by
      have hneg : f i - f j = -(f j - f i) := by
        cases f i with
        | ofNat a =>
          cases f j with
          | ofNat b =>
            cases a with
            | zero => cases b with | zero => rfl | succ _ => rfl
            | succ a' =>
              cases b with
              | zero => rfl
              | succ b' =>
                change Int.subNatNat (a' + 1) (b' + 1) = -(Int.subNatNat (b' + 1) (a' + 1))
                unfold Int.subNatNat
                cases h1 : (b' + 1) - (a' + 1) with
                | zero => cases h2 : (a' + 1) - (b' + 1) with | zero => rfl | succ _ => rfl
                | succ _ =>
                  rw [sub_zero_of_le0 (Nat.le_of_lt (lt_of_sub_succ0 h1))]; rfl
          | negSucc b =>
            cases a with
            | zero => change Int.ofNat (0 + (b + 1)) = -(Int.negSucc b); rw [Nat.zero_add]; rfl
            | succ a' =>
              change Int.ofNat ((a' + 1) + (b + 1)) = -(Int.negSucc (b + (a' + 1)))
              have heq : (a' + 1) + (b + 1) = b + (a' + 1) + 1 := by
                rw [Nat.add_comm (a' + 1) (b + 1), Nat.add_assoc b 1 (a' + 1), Nat.add_comm 1 (a' + 1), ← Nat.add_assoc]
              rw [heq]; rfl
        | negSucc a =>
          cases f j with
          | ofNat b =>
            cases b with
            | zero => change Int.negSucc a = -(Int.ofNat (0 + (a + 1))); rw [Nat.zero_add]; rfl
            | succ b' =>
              change Int.negSucc (a + (b' + 1)) = -(Int.ofNat ((b' + 1) + (a + 1)))
              have heq : a + (b' + 1) + 1 = (b' + 1) + (a + 1) := by
                rw [Nat.add_comm a (b' + 1), Nat.add_assoc (b' + 1) a 1]
              change Int.negSucc (a + (b' + 1)) = Int.negOfNat ((b' + 1) + (a + 1))
              rw [← heq]; rfl
          | negSucc b =>
            change Int.subNatNat (b + 1) (a + 1) = -(Int.subNatNat (a + 1) (b + 1))
            unfold Int.subNatNat
            cases h1 : (a + 1) - (b + 1) with
            | zero => cases h2 : (b + 1) - (a + 1) with | zero => rfl | succ _ => rfl
            | succ _ =>
              rw [sub_zero_of_le0 (Nat.le_of_lt (lt_of_sub_succ0 h1))]; rfl
      rw [hneg]
      cases (f j - f i) with
      | ofNat k => cases k with | zero => rfl | succ _ => rfl
      | negSucc _ => rfl
    rw [habs]
  · intro i; rw [G.loopless i, Nat.zero_mul]

-- Cut vector orthogonality: f_A^T D 1 = 0
theorem cutVec_orthogonal {n : Nat} (G : WGraph n) (inA : Fin n → Bool) :
    sumFin n (fun i => cond (inA i) (deg G i * volSide G inA false) 0) =
    sumFin n (fun i => cond (!inA i) (deg G i * volSide G inA true) 0) := by
  have h1 : sumFin n (fun i => cond (inA i) (deg G i * volSide G inA false) 0) =
            volSide G inA true * volSide G inA false := by
    rw [volSide_true_eq_mask]; unfold volMask; rw [← sumFin_mul_right]
    apply sumFin_congr; intro i
    cases inA i with | true => rfl | false => exact (Nat.zero_mul _).symm
  have h2 : sumFin n (fun i => cond (!inA i) (deg G i * volSide G inA true) 0) =
            volSide G inA false * volSide G inA true := by
    rw [volSide_false_eq_mask]; unfold volMask; rw [← sumFin_mul_right]
    apply sumFin_congr; intro i
    dsimp only
    cases inA i with | true => exact (Nat.zero_mul _).symm | false => rfl
  rw [h1, h2, Nat.mul_comm]

theorem quadD_cutVec {n : Nat} (G : WGraph n) (inA : Fin n → Bool) :
    quadD G (cutVec G inA) = volSide G inA true * volSide G inA false * volTotal G := by
  unfold quadD
  rw [← sumFin_split_bool inA (fun i => deg G i * sqInt (cutVec G inA i))]
  have hT : sumFin n (fun i => cond (inA i) (deg G i * sqInt (cutVec G inA i)) 0) =
            volSide G inA true * sq (volSide G inA false) := by
    rw [volSide_true_eq_mask]; unfold volMask; rw [← sumFin_mul_right]
    apply sumFin_congr; intro i; unfold cutVec
    cases inA i with | false => exact (Nat.zero_mul _).symm | true => rfl
  have hF : sumFin n (fun i => cond (!inA i) (deg G i * sqInt (cutVec G inA i)) 0) =
            volSide G inA false * sq (volSide G inA true) := by
    rw [volSide_false_eq_mask]; unfold volMask; rw [← sumFin_mul_right]
    apply sumFin_congr; intro i; unfold cutVec
    dsimp only
    cases inA i with
    | true => exact (Nat.zero_mul _).symm
    | false =>
      change deg G i * sqInt (Int.negOfNat (volSide G inA true)) = deg G i * sq (volSide G inA true)
      rw [sqInt_negOfNat]
  rw [hT, hF, ← volSide_add G inA]
  unfold sq
  let a := volSide G inA true
  let b := volSide G inA false
  change a * (b * b) + b * (a * a) = a * b * (a + b)
  rw [Nat.mul_add (a * b) a b]
  have h1 : a * (b * b) = a * b * b := (mul_assoc0 a b b).symm
  have h2 : b * (a * a) = a * b * a := by rw [← mul_assoc0 b a a, Nat.mul_comm b a]
  rw [h1, h2, Nat.add_comm]

theorem quadL_cutVec {n : Nat} (G : WGraph n) (inA : Fin n → Bool) :
    quadL G (cutVec G inA) = sq (volTotal G) * cutWeight G inA := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_quadL_eq_full]
  let a := volSide G inA true
  let b := volSide G inA false
  have hV : a + b = volTotal G := volSide_add G inA
  have hpair : ∀ i j : Fin n,
      G.w i j * sqDiff (cutVec G inA i) (cutVec G inA j) =
      cond (inA i) (cond (!inA j) (G.w i j * sq (a + b)) 0) 0 +
      cond (!inA i) (cond (inA j) (G.w i j * sq (a + b)) 0) 0 := by
    intro i j; unfold cutVec
    cases inA i <;> cases inA j
    · change G.w i j * sqDiff (Int.negOfNat a) (Int.negOfNat a) = 0 + 0
      rw [sqDiff_same, Nat.mul_zero]
    · change G.w i j * sqDiff (Int.negOfNat a) (Int.ofNat b) = 0 + G.w i j * sq (a + b)
      rw [sqDiff_neg_pos, Nat.zero_add]
    · change G.w i j * sqDiff (Int.ofNat b) (Int.negOfNat a) = G.w i j * sq (a + b) + 0
      rw [sqDiff_pos_neg, Nat.add_zero]
    · change G.w i j * sqDiff (Int.ofNat b) (Int.ofNat b) = 0 + 0
      rw [sqDiff_same, Nat.mul_zero]
  have hsum : sumFin n (fun i => sumFin n (fun j => G.w i j * sqDiff (cutVec G inA i) (cutVec G inA j))) =
      sumFin n (fun i => sumFin n (fun j => cond (inA i) (cond (!inA j) (G.w i j * sq (a + b)) 0) 0)) +
      sumFin n (fun i => sumFin n (fun j => cond (!inA i) (cond (inA j) (G.w i j * sq (a + b)) 0) 0)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro i
    rw [← sumFin_add]
    apply sumFin_congr; intro j
    exact hpair i j
  have h1 : sumFin n (fun i => sumFin n (fun j => cond (inA i) (cond (!inA j) (G.w i j * sq (a + b)) 0) 0)) =
            cutWeight G inA * sq (a + b) := by
    unfold cutWeight crossWeight
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro i
    cases inA i with
    | false =>
      change sumFin n (fun _ => 0) = 0 * sq (a + b)
      rw [Nat.zero_mul]; exact sumFin_zero n
    | true =>
      change sumFin n (fun j => cond (!inA j) (G.w i j * sq (a + b)) 0) =
             sumFin n (fun j => cond (!inA j) (G.w i j) 0) * sq (a + b)
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro j
      cases inA j with | true => exact (Nat.zero_mul _).symm | false => rfl
  have h2 : sumFin n (fun i => sumFin n (fun j => cond (!inA i) (cond (inA j) (G.w i j * sq (a + b)) 0) 0)) =
            cutWeight G inA * sq (a + b) := by
    rw [sumFin_swap]
    have hsw : sumFin n (fun j => sumFin n (fun i => cond (!inA i) (cond (inA j) (G.w i j * sq (a + b)) 0) 0)) =
               sumFin n (fun j => sumFin n (fun i => cond (inA j) (cond (!inA i) (G.w j i * sq (a + b)) 0) 0)) := by
      apply sumFin_congr; intro j
      apply sumFin_congr; intro i
      cases inA i <;> cases inA j
      · rfl
      · change G.w i j * sq (a + b) = G.w j i * sq (a + b); rw [G.symm i j]
      · rfl
      · rfl
    rw [hsw]; exact h1
  rw [hsum, h1, h2, hV, ← two_mul0, Nat.mul_comm (cutWeight G inA) (sq (volTotal G))]

-- ----------------------------------------------------------------------------
-- ACT I: Depth-2 Laplacian Rigidity
-- ----------------------------------------------------------------------------

private theorem cube_add (a b : Nat) :
    cube (a + b) = cube a + cube b + 3 * (a * b * (a + b)) := by
  unfold cube
  have h1 : (a + b) * (a + b) * (a + b) =
            a * a * a + a * a * b + a * b * a + a * b * b +
            (b * a * a + b * a * b + b * b * a + b * b * b) := by
    rw [add_mul0 a b (a + b), Nat.mul_add a a b, Nat.mul_add b a b]
    rw [add_mul0, add_mul0, add_mul0, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    rw [← Nat.add_assoc (a * a * a + a * a * b) (a * b * a) (a * b * b)]
    rw [← Nat.add_assoc (b * a * a + b * a * b) (b * b * a) (b * b * b)]
  have haab : a * a * b = a * b * a := mul_rcomm0 a a b
  have hbaa : b * a * a = a * b * a := by rw [Nat.mul_comm b a]
  have hbab : b * a * b = a * b * b := by rw [Nat.mul_comm b a]
  have hbba : b * b * a = a * b * b := by rw [Nat.mul_comm (b * b) a, ← mul_assoc0]
  have hrhs : 3 * (a * b * (a + b)) =
      (a * b * a + a * b * a + a * b * a) + (a * b * b + a * b * b + a * b * b) := by
    rw [Nat.mul_add (a * b) a b, Nat.mul_add 3]
    change (1 + 1 + 1) * (a * b * a) + (1 + 1 + 1) * (a * b * b) = _
    rw [add_mul0, add_mul0, Nat.one_mul, add_mul0, add_mul0, Nat.one_mul]
  rw [h1, haab, hbaa, hbab, hbba, hrhs]
  let X := a * a * a; let Y := b * b * b; let U := a * b * a; let W := a * b * b
  change X + U + U + W + (U + W + W + Y) = X + Y + (U + U + U + (W + W + W))
  have hL : X + U + U + W + (U + W + W + Y) =
            evalAddKV [(0, X), (1, U), (1, U), (2, W), (1, U), (2, W), (2, W), (3, Y)] := by
    dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  have hR : X + Y + (U + U + U + (W + W + W)) =
            evalAddKV [(0, X), (3, Y), (1, U), (1, U), (1, U), (2, W), (2, W), (2, W)] := by
    dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  rw [hL, hR]; exact add_perm rfl

-- THEOREM 1a: Exact balance-free cubic Laplacian identity on EVERY finite weighted graph
theorem cubic_exact_laplacian {n : Nat} (G : WGraph n) (inA : Fin n → Bool) (p q : Nat) :
    cubicSplit G inA p q + 3 * q * quadD G (cutVec G inA) =
    cubicUnified G q + p * quadL G (cutVec G inA) := by
  unfold cubicSplit cubicUnified
  rw [quadD_cutVec, quadL_cutVec, ← volSide_add G inA]
  let a := volSide G inA true
  let b := volSide G inA false
  let C := p * sq (a + b) * cutWeight G inA
  change q * (cube a + cube b) + C + 3 * q * (a * b * (a + b)) =
         q * cube (a + b) + p * (sq (a + b) * cutWeight G inA)
  have hL : p * (sq (a + b) * cutWeight G inA) = C := (mul_assoc0 p (sq (a + b)) (cutWeight G inA)).symm
  rw [hL, cube_add a b, Nat.mul_add q (cube a + cube b) (3 * (a * b * (a + b)))]
  have h3 : 3 * q * (a * b * (a + b)) = q * (3 * (a * b * (a + b))) := by
    rw [Nat.mul_comm 3 q, mul_assoc0]
  rw [h3, Nat.add_right_comm]

theorem cubic_ge_iff_rayleigh {n : Nat} (G : WGraph n) (inA : Fin n → Bool) (p q : Nat) :
    cubicUnified G q ≤ cubicSplit G inA p q ↔
    3 * q * quadD G (cutVec G inA) ≤ p * quadL G (cutVec G inA) := by
  have hid := cubic_exact_laplacian G inA p q
  constructor
  · intro h
    have h1 := Nat.add_le_add_right h (3 * q * quadD G (cutVec G inA))
    rw [hid] at h1; exact le_of_add_le_l0 h1
  · intro h
    have h1 := Nat.add_le_add_left h (cubicSplit G inA p q)
    rw [hid] at h1; exact le_of_add_le_r0 h1

theorem cubic_lt_iff_rayleigh {n : Nat} (G : WGraph n) (inA : Fin n → Bool) (p q : Nat) :
    cubicSplit G inA p q < cubicUnified G q ↔
    p * quadL G (cutVec G inA) < 3 * q * quadD G (cutVec G inA) := by
  have hid := cubic_exact_laplacian G inA p q
  constructor
  · intro h
    have h1 := Nat.add_lt_add_right h (3 * q * quadD G (cutVec G inA))
    rw [hid] at h1; exact Nat.lt_of_add_lt_add_left h1
  · intro h
    have h1 := Nat.add_lt_add_left h (cubicSplit G inA p q)
    rw [hid] at h1; exact Nat.lt_of_add_lt_add_right h1

-- THEOREM 1b: Sharp zero-slack expander irreducibility
theorem expander_globally_prime {n : Nat} (G : WGraph n) (p q : Nat) (hq : 0 < q)
    (hgap : ∀ inA : Fin n → Bool, IsNontrivial inA →
      3 * q * quadD G (cutVec G inA) ≤ p * quadL G (cutVec G inA)) :
    IsBetaPrime G p q :=
  ⟨hq, fun inA hnt => (cubic_ge_iff_rayleigh G inA p q).mpr (hgap inA hnt)⟩

private theorem pow2_gt_four {k : Nat} (hk : 3 ≤ k) : 4 < 2 ^ k := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ m ih =>
    cases m with
    | zero => exact absurd hk (by decide)
    | succ m1 =>
      cases m1 with
      | zero => exact absurd hk (by decide)
      | succ r =>
        cases r with
        | zero => decide
        | succ r' =>
          have hih : 4 < 2 ^ (r' + 3) := ih (Nat.le_add_left 3 r')
          rw [Nat.pow_succ 2 (r' + 3)]
          exact Nat.lt_of_lt_of_le hih (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

private theorem pow4_eq_pow2_sq : ∀ k : Nat, 4 ^ k = 2 ^ k * 2 ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ 4 k, pow4_eq_pow2_sq k, Nat.pow_succ 2 k]
    change 2 ^ k * 2 ^ k * (2 * 2) = 2 ^ k * 2 * (2 ^ k * 2)
    rw [mul_assoc0 (2 ^ k) (2 ^ k) (2 * 2), mul_lcomm0 (2 ^ k) 2 2, ← mul_assoc0 (2 ^ k) 2 (2 ^ k * 2)]

-- THEOREM 1c: d = 2 is the UNIQUE degree with exact volume-to-(f^T D f) identity
theorem depth_two_unique_exact_laplacian (d : Nat) :
    (∃ c : Nat, 0 < c ∧ ∀ a b : Nat, 0 < a → 0 < b →
      (a + b) ^ (d + 1) = a ^ (d + 1) + b ^ (d + 1) + c * a * b * (a + b)) ↔ d = 2 := by
  constructor
  · intro ⟨c, hcpos, hlaw⟩
    have h11 := hlaw 1 1 (by decide) (by decide)
    have h22 := hlaw 2 2 (by decide) (by decide)
    have eq1 : 2 ^ (d + 1) = 2 + 2 * c := by
      have hterm : c * 1 * 1 * (1 + 1) = 2 * c := by rw [Nat.mul_one, Nat.mul_one, Nat.mul_comm]
      rw [one_pow0 (d + 1), hterm] at h11; exact h11
    have eq2 : 4 ^ (d + 1) = 2 * 2 ^ (d + 1) + 16 * c := by
      have hterm : c * 2 * 2 * (2 + 2) = 16 * c := by
        rw [mul_assoc0 c 2 2, mul_assoc0 c (2 * 2) (2 + 2), Nat.mul_comm]
      have hsum : 2 ^ (d + 1) + 2 ^ (d + 1) = 2 * 2 ^ (d + 1) := (two_mul0 _).symm
      change 4 ^ (d + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) + c * 2 * 2 * (2 + 2) at h22
      rw [hsum, hterm] at h22; exact h22
    have h16 : 8 * 2 ^ (d + 1) = 16 + 16 * c := by
      rw [eq1, Nat.mul_add]
      have h82 : 8 * (2 * c) = 16 * c := (mul_assoc0 8 2 c).symm
      rw [h82]
    have hpoly : 4 ^ (d + 1) + 16 = 10 * 2 ^ (d + 1) := by
      have hcomb : 4 ^ (d + 1) + 16 = 2 * 2 ^ (d + 1) + (16 + 16 * c) := by
        rw [eq2, Nat.add_assoc, Nat.add_comm (16 * c) 16]
      rw [hcomb, ← h16, ← add_mul0]
    cases d with
    | zero =>
      have h0 : 2 = 2 + 2 * c := eq1
      have hcz : 0 = 2 * c := add_lcancel0 (by rw [Nat.add_zero]; exact h0)
      have hgt : 0 < 2 * c := Nat.mul_pos (by decide) hcpos
      rw [← hcz] at hgt; cases hgt
    | succ d1 =>
      cases d1 with
      | zero => exact absurd (show (16 + 16 : Nat) = 40 from hpoly) (by decide)
      | succ d2 =>
        cases d2 with
        | zero => rfl
        | succ d3 =>
          have hm : 4 < 2 ^ (d3 + 3) := pow2_gt_four (Nat.le_add_left 3 d3)
          have h2m1 : 2 ^ (d3 + 3 + 1) = 2 ^ (d3 + 3) * 2 := Nat.pow_succ 2 (d3 + 3)
          have h4m1 : 4 ^ (d3 + 3 + 1) = (2 ^ (d3 + 3) * 2) * (2 ^ (d3 + 3) * 2) := by
            rw [pow4_eq_pow2_sq (d3 + 3 + 1), h2m1]
          have hge10 : 10 ≤ 2 ^ (d3 + 3) * 2 := Nat.mul_le_mul_right 2 hm
          have hlt1 : 10 * (2 ^ (d3 + 3) * 2) < (2 ^ (d3 + 3) * 2) * (2 ^ (d3 + 3) * 2) + 16 :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hge10) (Nat.lt_add_of_pos_right (by decide : 0 < 16))
          rw [← h4m1, ← h2m1, hpoly] at hlt1
          exact False.elim (Nat.lt_irrefl _ hlt1)
  · intro hd
    cases hd
    refine ⟨3, by decide, ?_⟩
    intro a b _ _
    have hc : ∀ x : Nat, x ^ 3 = cube x := fun x => by
      unfold cube; rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hc (a + b), hc a, hc b, cube_add a b, mul_assoc0 3 a b, mul_assoc0 3 (a * b) (a + b)]

private theorem pow3_le_pow4_shifted {k : Nat} (hk : 4 ≤ k) : 3 ^ (k + 1) ≤ 4 ^ k := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ m ih =>
    cases m with
    | zero => exact absurd hk (by decide)
    | succ m1 =>
      cases m1 with
      | zero => exact absurd hk (by decide)
      | succ m2 =>
        cases m2 with
        | zero => exact absurd hk (by decide)
        | succ r =>
          cases r with
          | zero => decide
          | succ r' =>
            have hih : 3 ^ (r' + 5) ≤ 4 ^ (r' + 4) := ih (Nat.le_add_left 4 r')
            rw [Nat.pow_succ 3 (r' + 5), Nat.pow_succ 4 (r' + 4)]
            exact Nat.le_trans (Nat.mul_le_mul_right 3 hih) (Nat.mul_le_mul_left _ (by decide : 3 ≤ 4))

private theorem pow2_pos : ∀ k : Nat, 1 ≤ 2 ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by rw [Nat.pow_succ]; exact Nat.le_trans (pow2_pos k) (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

private theorem pow2_le_pow4 : ∀ k : Nat, 2 ^ k ≤ 4 ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by rw [Nat.pow_succ 2 k, Nat.pow_succ 4 k]; exact Nat.mul_le_mul (pow2_le_pow4 k) (by decide : 2 ≤ 4)

-- THEOREM 1d: For EVERY d >= 3, balance invariance strictly fails even with (a+b)^(d-1) rescaling
theorem higher_depth_nonconstant_ratio (d : Nat) (hd : 3 ≤ d) :
    3 * (4 ^ (d + 1) - 2 * 2 ^ (d + 1)) < 4 * (4 ^ (d + 1) - (3 ^ (d + 1) + 1)) := by
  have hmain : 4 * 3 ^ (d + 1) + 4 < 4 ^ (d + 1) + 6 * 2 ^ (d + 1) := by
    cases d with
    | zero => exact absurd hd (by decide)
    | succ d1 =>
      cases d1 with
      | zero => exact absurd hd (by decide)
      | succ d2 =>
        cases d2 with
        | zero => exact absurd hd (by decide)
        | succ r =>
          cases r with
          | zero => decide
          | succ r' =>
            have h34 := pow3_le_pow4_shifted (Nat.le_add_left 4 r')
            have h4mul : 4 * 3 ^ (r' + 4 + 1) ≤ 4 ^ (r' + 4 + 1) := by
              rw [Nat.pow_succ 4 (r' + 4), Nat.mul_comm (4 ^ (r' + 4)) 4]
              exact Nat.mul_le_mul_left 4 h34
            have h2ge : 4 < 6 * 2 ^ (r' + 4 + 1) := by
              have h6 : 6 ≤ 6 * 2 ^ (r' + 4 + 1) := by
                have := Nat.mul_le_mul_left 6 (pow2_pos (r' + 4 + 1))
                rw [Nat.mul_one] at this; exact this
              exact Nat.lt_of_lt_of_le (by decide : 4 < 6) h6
            exact Nat.add_lt_add_of_le_of_lt h4mul h2ge
  have hsub1 : 2 * 2 ^ (d + 1) ≤ 4 ^ (d + 1) := by
    rw [pow4_eq_pow2_sq (d + 1)]
    have hge2 : 2 ≤ 2 ^ (d + 1) := by
      rw [Nat.pow_succ]; have := Nat.mul_le_mul_right 2 (pow2_pos d); rw [Nat.one_mul] at this; exact this
    exact Nat.mul_le_mul_right (2 ^ (d + 1)) hge2
  have hsub2 : 3 ^ (d + 1) + 1 ≤ 4 ^ (d + 1) := by
    cases d with
    | zero => exact absurd hd (by decide)
    | succ d1 =>
      cases d1 with
      | zero => exact absurd hd (by decide)
      | succ d2 =>
        cases d2 with
        | zero => exact absurd hd (by decide)
        | succ r =>
          cases r with
          | zero => decide
          | succ r' =>
            have h34 := pow3_le_pow4_shifted (Nat.le_add_left 4 r')
            have hpos : 1 ≤ 4 ^ (r' + 4) := Nat.le_trans (pow2_pos (r' + 4)) (pow2_le_pow4 (r' + 4))
            have h4m : 4 ^ (r' + 4) + 1 ≤ 4 ^ (r' + 4 + 1) := by
              rw [Nat.pow_succ 4 (r' + 4)]
              have h4 : 4 ^ (r' + 4) * 4 = 4 ^ (r' + 4) + 4 ^ (r' + 4) * 3 := by
                rw [Nat.mul_comm (4 ^ (r' + 4)) 4, Nat.mul_comm (4 ^ (r' + 4)) 3]
                change (1 + 3) * 4 ^ (r' + 4) = 4 ^ (r' + 4) + 3 * 4 ^ (r' + 4)
                rw [add_mul0, Nat.one_mul]
              rw [h4]
              exact Nat.add_le_add_left (Nat.le_trans hpos (Nat.le_mul_of_pos_right _ (by decide : 0 < 3))) _
            exact Nat.le_trans (Nat.add_le_add_right h34 1) h4m
  have h1 : 3 * (4 ^ (d + 1) - 2 * 2 ^ (d + 1)) + 6 * 2 ^ (d + 1) = 3 * 4 ^ (d + 1) := by
    have h6 : 6 * 2 ^ (d + 1) = 3 * (2 * 2 ^ (d + 1)) := mul_assoc0 3 2 _
    rw [h6, ← Nat.mul_add, sub_add_cancel0 hsub1]
  have h2 : 4 * (4 ^ (d + 1) - (3 ^ (d + 1) + 1)) + (4 * 3 ^ (d + 1) + 4) = 4 * 4 ^ (d + 1) := by
    have h4 : 4 * 3 ^ (d + 1) + 4 = 4 * (3 ^ (d + 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
    rw [h4, ← Nat.mul_add, sub_add_cancel0 hsub2]
  have hstep : 3 * (4 ^ (d + 1) - 2 * 2 ^ (d + 1)) + (6 * 2 ^ (d + 1) + (4 * 3 ^ (d + 1) + 4)) <
               4 * (4 ^ (d + 1) - (3 ^ (d + 1) + 1)) + (6 * 2 ^ (d + 1) + (4 * 3 ^ (d + 1) + 4)) := by
    have hL : 3 * (4 ^ (d + 1) - 2 * 2 ^ (d + 1)) + (6 * 2 ^ (d + 1) + (4 * 3 ^ (d + 1) + 4)) =
              3 * 4 ^ (d + 1) + (4 * 3 ^ (d + 1) + 4) := by rw [← Nat.add_assoc, h1]
    have hR : 4 * (4 ^ (d + 1) - (3 ^ (d + 1) + 1)) + (6 * 2 ^ (d + 1) + (4 * 3 ^ (d + 1) + 4)) =
              3 * 4 ^ (d + 1) + (4 ^ (d + 1) + 6 * 2 ^ (d + 1)) := by
      rw [Nat.add_comm (6 * 2 ^ (d + 1)), ← Nat.add_assoc, h2]
      have h4split : 4 * 4 ^ (d + 1) = 3 * 4 ^ (d + 1) + 4 ^ (d + 1) := by
        change (3 + 1) * 4 ^ (d + 1) = _; rw [add_mul0, Nat.one_mul]
      rw [h4split, Nat.add_assoc]
    rw [hL, hR]; exact Nat.add_lt_add_left hmain _
  exact Nat.lt_of_add_lt_add_right hstep

-- ----------------------------------------------------------------------------
-- ACT II: Universal Rayleigh Ceiling & Complete-Prime Rigidity
-- ----------------------------------------------------------------------------

private theorem min_fn_exists : ∀ (n : Nat) (f : Fin (n + 1) → Nat),
    ∃ u : Fin (n + 1), ∀ v : Fin (n + 1), f u ≤ f v
  | 0, _ => ⟨⟨0, by decide⟩, finCases (Nat.le_refl _) (fun v' => Fin.elim0 v')⟩
  | n + 1, f => by
    have ⟨u', hu'⟩ := min_fn_exists n (fun i => f i.succ)
    cases Nat.le_total (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (f u'.succ) with
    | inl h0 =>
      exact ⟨⟨0, Nat.zero_lt_succ (n + 1)⟩, finCases (Nat.le_refl _) (fun v' => Nat.le_trans h0 (hu' v'))⟩
    | inr h1 =>
      exact ⟨u'.succ, finCases h1 hu'⟩

theorem min_deg_exists {n : Nat} (hn : 1 ≤ n) (G : WGraph n) :
    ∃ u : Fin n, (∀ v : Fin n, deg G u ≤ deg G v) ∧ n * deg G u ≤ volTotal G := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have ⟨u, hu⟩ := min_fn_exists m (deg G)
    refine ⟨u, hu, ?_⟩
    unfold volTotal; rw [← sumFin_const (m + 1) (deg G u)]; exact sumFin_le hu

theorem min_deg_strict_of_non_regular {n : Nat} (G : WGraph n) (u : Fin n)
    (hmin : ∀ v : Fin n, deg G u ≤ deg G v)
    (hnonreg : ∃ v : Fin n, deg G v ≠ deg G u) :
    n * deg G u < volTotal G := by
  have ⟨v, hvne⟩ := hnonreg
  have hvlt : deg G u < deg G v := by
    cases lt_or_eq_of_le0 (hmin v) with
    | inl hlt => exact hlt
    | inr heq => exact False.elim (hvne heq.symm)
  unfold volTotal; rw [← sumFin_const n (deg G u)]
  exact sumFin_lt_of_le_and_lt hmin v hvlt

private theorem volSide_singleton_true {n : Nat} (G : WGraph n) (u : Fin n) :
    volSide G (fun i => i == u) true = deg G u := by
  rw [volSide_true_eq_mask]; exact sumFin_single u (deg G)

private theorem cutWeight_singleton {n : Nat} (G : WGraph n) (u : Fin n) :
    cutWeight G (fun i => i == u) = deg G u := by
  unfold cutWeight crossWeight
  have h1 : sumFin n (fun i => cond (i == u) (sumFin n (fun j => cond (!(j == u)) (G.w i j) 0)) 0) =
            sumFin n (fun j => cond (!(j == u)) (G.w u j) 0) :=
    sumFin_single u (fun i => sumFin n (fun j => cond (!(j == u)) (G.w i j) 0))
  rw [h1]; unfold deg
  apply sumFin_congr; intro j
  cases hju : (j == u) with
  | false => rfl
  | true => rw [(fin_beq_true_iff j u).mp hju, G.loopless u]; rfl

-- THEOREM 2a: Universal Rayleigh Ceiling on EVERY finite loopless weighted graph (n >= 2)
theorem universal_rayleigh_ceiling {n : Nat} (hn : 2 ≤ n) (G : WGraph n) :
    ∃ u : Fin n,
      let inA := fun i : Fin n => i == u
      IsNontrivial inA ∧
      (n - 1) * quadL G (cutVec G inA) ≤ n * quadD G (cutVec G inA) := by
  have ⟨u, _, havg⟩ := min_deg_exists (Nat.le_trans (by decide : 1 ≤ 2) hn) G
  refine ⟨u, ?_, ?_⟩
  · constructor
    · exact ⟨u, fin_beq_refl u⟩
    · cases n with
      | zero => exact absurd hn (by decide)
      | succ m =>
        cases m with
        | zero => exact absurd hn (by decide)
        | succ k =>
          cases h0 : Nat.beq u.1 0 with
          | true =>
            have hu0 := Nat.eq_of_beq_eq_true h0
            refine ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩, ?_⟩
            apply fin_beq_false_of_ne; intro heq
            have : (1 : Nat) = 0 := by rw [← hu0]; exact congrArg Fin.val heq
            cases this
          | false =>
            refine ⟨⟨0, Nat.zero_lt_succ (k + 1)⟩, ?_⟩
            apply fin_beq_false_of_ne; intro heq
            have hu0 : u.1 = 0 := (congrArg Fin.val heq).symm
            rw [hu0] at h0; cases h0
  · rw [quadL_cutVec, quadD_cutVec, cutWeight_singleton]
    let a := volSide G (fun i => i == u) true
    let b := volSide G (fun i => i == u) false
    let V := volTotal G
    have ha : a = deg G u := volSide_singleton_true G u
    have hV : a + b = V := volSide_add G (fun i => i == u)
    have hstep : (n - 1) * V ≤ n * b := by
      have hn1 : (n - 1) + 1 = n := sub_add_cancel0 (Nat.le_trans (by decide : 1 ≤ 2) hn)
      have h1 : (n - 1) * V + V = n * V := by
        have := add_mul0 (n - 1) 1 V; rw [hn1, Nat.one_mul] at this; exact this.symm
      have h2 : n * a + n * b = n * V := by rw [← Nat.mul_add, hV]
      have h3 : (n - 1) * V + V ≤ n * b + V := by
        rw [h1, ← h2, Nat.add_comm (n * a) (n * b)]
        exact Nat.add_le_add_left (by rw [ha]; exact havg) (n * b)
      exact le_of_add_le_r0 h3
    change (n - 1) * (sq V * deg G u) ≤ n * (a * b * V)
    rw [← ha]; unfold sq
    have hL : (n - 1) * (V * V * a) = ((n - 1) * V) * (V * a) := by
      rw [mul_assoc0 V V a, ← mul_assoc0 (n - 1) V (V * a)]
    have hR : n * (a * b * V) = (n * b) * (V * a) := by
      rw [Nat.mul_comm a b, mul_assoc0 b a V, Nat.mul_comm a V, ← mul_assoc0 n b (V * a)]
    rw [hL, hR]; exact Nat.mul_le_mul_right (V * a) hstep

theorem non_regular_strict_ceiling {n : Nat} (hn : 2 ≤ n) (G : WGraph n)
    (hpos : ∀ i : Fin n, 0 < deg G i)
    (u : Fin n) (hmin : ∀ v : Fin n, deg G u ≤ deg G v)
    (hnonreg : ∃ v : Fin n, deg G v ≠ deg G u) :
    let inA := fun i : Fin n => i == u
    (n - 1) * quadL G (cutVec G inA) < n * quadD G (cutVec G inA) := by
  have havg : n * deg G u < volTotal G := min_deg_strict_of_non_regular G u hmin hnonreg
  dsimp only
  rw [quadL_cutVec, quadD_cutVec, cutWeight_singleton]
  let a := volSide G (fun i => i == u) true
  let b := volSide G (fun i => i == u) false
  let V := volTotal G
  have ha : a = deg G u := volSide_singleton_true G u
  have hV : a + b = V := volSide_add G (fun i => i == u)
  have hstep : (n - 1) * V < n * b := by
    have hn1 : (n - 1) + 1 = n := sub_add_cancel0 (Nat.le_trans (by decide : 1 ≤ 2) hn)
    have h1 : (n - 1) * V + V = n * V := by
      have := add_mul0 (n - 1) 1 V; rw [hn1, Nat.one_mul] at this; exact this.symm
    have h2 : n * a + n * b = n * V := by rw [← Nat.mul_add, hV]
    have h3 : (n - 1) * V + V < n * b + V := by
      rw [h1, ← h2, Nat.add_comm (n * a) (n * b)]
      exact Nat.add_lt_add_left (by rw [ha]; exact havg) (n * b)
    exact Nat.lt_of_add_lt_add_right h3
  have haPos : 0 < a := by rw [ha]; exact hpos u
  have hVPos : 0 < V := Nat.lt_of_lt_of_le haPos (by rw [← hV]; exact Nat.le_add_right a b)
  change (n - 1) * (sq V * deg G u) < n * (a * b * V)
  rw [← ha]; unfold sq
  have hL : (n - 1) * (V * V * a) = ((n - 1) * V) * (V * a) := by
    rw [mul_assoc0 V V a, ← mul_assoc0 (n - 1) V (V * a)]
  have hR : n * (a * b * V) = (n * b) * (V * a) := by
    rw [Nat.mul_comm a b, mul_assoc0 b a V, Nat.mul_comm a V, ← mul_assoc0 n b (V * a)]
  rw [hL, hR]; exact Nat.mul_lt_mul_of_pos_right hstep (Nat.mul_pos hVPos haPos)

-- THEOREM 2b: Universal Prime Size Ceiling (no n-vertex positive-degree graph is prime below 3*(n-1)/n)
theorem prime_size_ceiling {n : Nat} (hn : 2 ≤ n) (G : WGraph n)
    (hpos : ∀ i : Fin n, 0 < deg G i) {p q : Nat}
    (hbelow : p * n < 3 * q * (n - 1)) :
    ¬ IsBetaPrime G p q := by
  intro ⟨_, hprime⟩
  have ⟨u, hnt, hceil⟩ := universal_rayleigh_ceiling hn G
  let inA := fun i : Fin n => i == u
  have hge := (cubic_ge_iff_rayleigh G inA p q).mp (hprime inA hnt)
  have hdPos : 0 < quadD G (cutVec G inA) := by
    rw [quadD_cutVec]
    have ⟨i, hi⟩ := hnt.1
    have ⟨j, hj⟩ := hnt.2
    have hApos : 0 < volSide G inA true := by
      rw [volSide_true_eq_mask]
      have hle : cond (inA i) (deg G i) 0 ≤ volMask G inA := sumFin_le_of_single i (fun k => cond (inA k) (deg G k) 0)
      have hi' : inA i = true := hi
      rw [hi'] at hle; exact Nat.lt_of_lt_of_le (hpos i) hle
    have hBpos : 0 < volSide G inA false := by
      rw [volSide_false_eq_mask]
      have hle : cond (!inA j) (deg G j) 0 ≤ volMask G (fun k => !inA k) :=
        sumFin_le_of_single j (fun k => cond (!inA k) (deg G k) 0)
      have hj' : inA j = false := hj
      rw [hj'] at hle; exact Nat.lt_of_lt_of_le (hpos j) hle
    have hVpos : 0 < volTotal G := by rw [← volSide_add G inA]; exact Nat.lt_of_lt_of_le hApos (Nat.le_add_right _ _)
    exact Nat.mul_pos (Nat.mul_pos hApos hBpos) hVpos
  have h1 := Nat.mul_le_mul_left (n - 1) hge
  have h2 : (n - 1) * (p * quadL G (cutVec G inA)) ≤ p * (n * quadD G (cutVec G inA)) := by
    rw [mul_lcomm0 (n - 1) p (quadL G (cutVec G inA))]; exact Nat.mul_le_mul_left p hceil
  have h3 : (3 * q * (n - 1)) * quadD G (cutVec G inA) ≤ (p * n) * quadD G (cutVec G inA) := by
    have hL : (n - 1) * (3 * q * quadD G (cutVec G inA)) = (3 * q * (n - 1)) * quadD G (cutVec G inA) := by
      rw [← mul_assoc0, Nat.mul_comm (n - 1) (3 * q)]
    have hR : p * (n * quadD G (cutVec G inA)) = (p * n) * quadD G (cutVec G inA) := (mul_assoc0 p n _).symm
    rw [← hL, ← hR]; exact Nat.le_trans h1 h2
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h3 (Nat.mul_lt_mul_of_pos_right hbelow hdPos))

-- Complete Graph K_n
def completeGraph (n : Nat) : WGraph n where
  w i j := cond (i == j) 0 1
  symm i j := by
    cases hij : (i == j) with
    | true => rw [(fin_beq_true_iff i j).mp hij, fin_beq_refl j]
    | false =>
      have hne : i ≠ j := fun h => by rw [h, fin_beq_refl] at hij; cases hij
      rw [fin_beq_false_of_ne (fun h => hne h.symm)]
  loopless i := by rw [fin_beq_refl i]; rfl

private def countBool {n : Nat} (p : Fin n → Bool) : Nat :=
  sumFin n (fun i => cond (p i) 1 0)

private theorem countBool_add {n : Nat} (p : Fin n → Bool) :
    countBool p + countBool (fun i => !p i) = n := by
  unfold countBool; rw [sumFin_split_bool p (fun _ => 1), sumFin_const, Nat.mul_one]

private theorem deg_completeGraph {n : Nat} (i : Fin n) :
    deg (completeGraph n) i = n - 1 := by
  unfold deg completeGraph
  have hsum : sumFin n (fun j => cond (i == j) 1 0) +
              sumFin n (fun j => cond (i == j) 0 1) = n := by
    rw [← sumFin_add]
    have hall : sumFin n (fun j => cond (i == j) 1 0 + cond (i == j) 0 1) = sumFin n (fun _ => 1) := by
      apply sumFin_congr; intro j; cases (i == j) <;> rfl
    rw [hall, sumFin_const, Nat.mul_one]
  have h1 : sumFin n (fun j => cond (i == j) 1 0) = 1 := by
    have hsw : sumFin n (fun j => cond (i == j) 1 0) = sumFin n (fun j => cond (j == i) 1 0) := by
      apply sumFin_congr; intro j
      cases hij : (i == j) with
      | true => rw [(fin_beq_true_iff i j).mp hij, fin_beq_refl]
      | false =>
        have hne : j ≠ i := fun h => by rw [h, fin_beq_refl] at hij; cases hij
        rw [fin_beq_false_of_ne hne]
    rw [hsw]; exact sumFin_single i (fun _ => 1)
  have hsub : 1 + (n - 1) = n := by
    have hpos : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)
    rw [Nat.add_comm, sub_add_cancel0 hpos]
  rw [h1] at hsum
  exact add_lcancel0 (hsum.trans hsub.symm)

private theorem cutWeight_completeGraph {n : Nat} (inA : Fin n → Bool) :
    cutWeight (completeGraph n) inA = countBool inA * countBool (fun i => !inA i) := by
  unfold cutWeight crossWeight completeGraph countBool
  have hinner : ∀ i : Fin n, inA i = true →
      sumFin n (fun j => cond (!inA j) (cond (i == j) 0 1) 0) =
      sumFin n (fun j => cond (!inA j) 1 0) := by
    intro i hi
    apply sumFin_congr; intro j
    cases hj : inA j with
    | true => rfl
    | false =>
      have hne : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
      rw [fin_beq_false_of_ne hne]; rfl
  have hstep : sumFin n (fun i => cond (inA i) (sumFin n (fun j => cond (!inA j) (cond (i == j) 0 1) 0)) 0) =
               sumFin n (fun i => cond (inA i) 1 0 * sumFin n (fun j => cond (!inA j) 1 0)) := by
    apply sumFin_congr; intro i
    cases hi : inA i with
    | false => exact (Nat.zero_mul _).symm
    | true =>
      change sumFin n (fun j => cond (!inA j) (cond (i == j) 0 1) 0) = 1 * sumFin n (fun j => cond (!inA j) 1 0)
      rw [Nat.one_mul]; exact hinner i hi
  rw [hstep, sumFin_mul_right]

-- THEOREM 2c: Complete graph K_n achieves EXACT Rayleigh quotient n/(n-1) on EVERY cut
theorem kn_exact_rayleigh {n : Nat} (inA : Fin n → Bool) :
    (n - 1) * quadL (completeGraph n) (cutVec (completeGraph n) inA) =
    n * quadD (completeGraph n) (cutVec (completeGraph n) inA) := by
  rw [quadL_cutVec, quadD_cutVec, cutWeight_completeGraph]
  have hVT : volSide (completeGraph n) inA true = countBool inA * (n - 1) := by
    rw [volSide_true_eq_mask]; unfold volMask countBool; rw [← sumFin_mul_right]
    apply sumFin_congr; intro i
    cases inA i with
    | false => exact (Nat.zero_mul _).symm
    | true => change deg (completeGraph n) i = 1 * (n - 1); rw [deg_completeGraph, Nat.one_mul]
  have hVF : volSide (completeGraph n) inA false = countBool (fun i => !inA i) * (n - 1) := by
    rw [volSide_false_eq_mask]; unfold volMask countBool; rw [← sumFin_mul_right]
    apply sumFin_congr; intro i
    dsimp only
    cases inA i with
    | true => exact (Nat.zero_mul _).symm
    | false => change deg (completeGraph n) i = 1 * (n - 1); rw [deg_completeGraph, Nat.one_mul]
  have hV : volTotal (completeGraph n) = n * (n - 1) := by
    rw [← volSide_add (completeGraph n) inA, hVT, hVF, ← add_mul0, countBool_add]
  rw [hVT, hVF, hV]; unfold sq
  let k := countBool inA; let m := countBool (fun i => !inA i); let d := n - 1
  change d * (n * d * (n * d) * (k * m)) = n * (k * d * (m * d) * (n * d))
  have hL : d * (n * d * (n * d) * (k * m)) = evalMulKV [(2, d), (0, n), (2, d), (0, n), (2, d), (3, k), (4, m)] := by
    dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
  have hR : n * (k * d * (m * d) * (n * d)) = evalMulKV [(0, n), (3, k), (2, d), (4, m), (2, d), (0, n), (2, d)] := by
    dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
  rw [hL, hR]; exact mul_perm rfl

theorem kn_is_prime_at_birth (n : Nat) (hn : 0 < n) :
    IsBetaPrime (completeGraph n) (3 * (n - 1)) n := by
  apply expander_globally_prime _ _ _ hn
  intro inA _
  have heq := kn_exact_rayleigh (n := n) inA
  rw [mul_assoc0 3 (n - 1) _, heq, ← mul_assoc0 3 n _]
  exact Nat.le_refl _

private theorem cutWeight_pair {n : Nat} (G : WGraph n) {u v : Fin n} (huv : u ≠ v) :
    cutWeight G (fun i => (i == u) || (i == v)) + 2 * G.w u v = deg G u + deg G v := by
  let inA := fun i : Fin n => (i == u) || (i == v)
  have hsplit := crossWeight_split_right G inA inA
  have hvol : volMask G inA = deg G u + deg G v := sumFin_pair_distinct huv (deg G)
  have hself : crossWeight G inA inA = 2 * G.w u v := by
    unfold crossWeight
    rw [sumFin_pair_distinct huv (fun i => sumFin n (fun j => cond (inA j) (G.w i j) 0))]
    rw [sumFin_pair_distinct huv (fun j => G.w u j)]
    rw [sumFin_pair_distinct huv (fun j => G.w v j)]
    rw [G.loopless u, G.loopless v, Nat.zero_add, Nat.add_zero, G.symm v u, two_mul0]
  rw [hvol, hself, Nat.add_comm] at hsplit; exact hsplit

theorem regular_weighted_breaks_at_birth {n : Nat} (hn : 3 ≤ n) (G : WGraph n) (d : Nat)
    (hdPos : 0 < d) (hreg : ∀ i : Fin n, deg G i = d)
    {u v : Fin n} (huv : u ≠ v) (hheavy : d < (n - 1) * G.w u v) :
    ¬ IsBetaPrime G (3 * (n - 1)) n := by
  intro ⟨_, hprime⟩
  let inA := fun i : Fin n => (i == u) || (i == v)
  have hnt : IsNontrivial inA := by
    constructor
    · refine ⟨u, ?_⟩
      change ((u == u) || (u == v)) = true
      rw [fin_beq_refl u]; rfl
    · let i0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hn⟩
      let i1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn⟩
      let i2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hn⟩
      cases h0 : inA i0 with
      | false => exact ⟨i0, h0⟩
      | true =>
        cases h1 : inA i1 with
        | false => exact ⟨i1, h1⟩
        | true =>
          cases h2 : inA i2 with
          | false => exact ⟨i2, h2⟩
          | true =>
            have memOf : ∀ k : Fin n, inA k = true → k = u ∨ k = v := fun k hk => by
              change ((k == u) || (k == v)) = true at hk
              cases hku : (k == u) with
              | true => exact Or.inl ((fin_beq_true_iff k u).mp hku)
              | false => rw [hku] at hk; exact Or.inr ((fin_beq_true_iff k v).mp hk)
            have ne01 : i0 ≠ i1 := fun h => absurd (show (0 : Nat) = 1 from congrArg Fin.val h) (by decide)
            have ne02 : i0 ≠ i2 := fun h => absurd (show (0 : Nat) = 2 from congrArg Fin.val h) (by decide)
            have ne12 : i1 ≠ i2 := fun h => absurd (show (1 : Nat) = 2 from congrArg Fin.val h) (by decide)
            cases memOf i0 h0 with
            | inl h0u =>
              cases memOf i1 h1 with
              | inl h1u => exact False.elim (ne01 (h0u.trans h1u.symm))
              | inr h1v =>
                cases memOf i2 h2 with
                | inl h2u => exact False.elim (ne02 (h0u.trans h2u.symm))
                | inr h2v => exact False.elim (ne12 (h1v.trans h2v.symm))
            | inr h0v =>
              cases memOf i1 h1 with
              | inr h1v => exact False.elim (ne01 (h0v.trans h1v.symm))
              | inl h1u =>
                cases memOf i2 h2 with
                | inl h2u => exact False.elim (ne12 (h1u.trans h2u.symm))
                | inr h2v => exact False.elim (ne02 (h0v.trans h2v.symm))
  have hge := (cubic_ge_iff_rayleigh G inA (3 * (n - 1)) n).mp (hprime inA hnt)
  have hge' : n * quadD G (cutVec G inA) ≤ (n - 1) * quadL G (cutVec G inA) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
    rw [← mul_assoc0 3 n _, ← mul_assoc0 3 (n - 1) _]; exact hge
  have hVT : volSide G inA true = 2 * d := by
    rw [volSide_true_eq_mask]; unfold volMask
    rw [sumFin_pair_distinct huv (deg G), hreg u, hreg v, two_mul0]
  have hV : volTotal G = n * d := by unfold volTotal; rw [sumFin_congr hreg, sumFin_const]
  have hVF : volSide G inA false = (n - 2) * d := by
    have hadd := volSide_add G inA; rw [hVT, hV] at hadd
    have hn2 : 2 + (n - 2) = n := by rw [Nat.add_comm, sub_add_cancel0 (Nat.le_trans (by decide : 2 ≤ 3) hn)]
    have hsum : 2 * d + (n - 2) * d = n * d := by rw [← add_mul0, hn2]
    rw [← hsum] at hadd; exact add_lcancel0 hadd
  have hcut := cutWeight_pair G huv; rw [hreg u, hreg v, ← two_mul0] at hcut
  have hcutLt : (n - 1) * cutWeight G inA < 2 * (n - 2) * d := by
    have hadd : (n - 1) * cutWeight G inA + 2 * ((n - 1) * G.w u v) = 2 * (n - 1) * d := by
      rw [mul_lcomm0 2 (n - 1) (G.w u v), ← Nat.mul_add, hcut, mul_lcomm0 (n - 1) 2 d, ← mul_assoc0 2 (n - 1) d]
    have hsplit : 2 * (n - 1) * d = 2 * (n - 2) * d + 2 * d := by
      have hn12 : (n - 2) + 1 = n - 1 := by
        cases n with
        | zero => exact absurd hn (by decide)
        | succ m => cases m with | zero => exact absurd hn (by decide) | succ _ => rfl
      rw [← hn12, Nat.mul_add 2 (n - 2) 1, add_mul0, Nat.mul_one]
    have hlt2 := Nat.mul_lt_mul_of_pos_left hheavy (by decide : 0 < 2)
    have hcomb : (n - 1) * cutWeight G inA + 2 * ((n - 1) * G.w u v) <
                 2 * (n - 2) * d + 2 * ((n - 1) * G.w u v) := by
      rw [hadd, hsplit]; exact Nat.add_lt_add_left hlt2 _
    exact Nat.lt_of_add_lt_add_right hcomb
  have hLltR : (n - 1) * quadL G (cutVec G inA) < n * quadD G (cutVec G inA) := by
    rw [quadL_cutVec, quadD_cutVec, hVT, hVF, hV]; unfold sq
    have hnPos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
    have hndPos : 0 < n * d * (n * d) := Nat.mul_pos (Nat.mul_pos hnPos hdPos) (Nat.mul_pos hnPos hdPos)
    have h1 : (n - 1) * (n * d * (n * d) * cutWeight G inA) =
              ((n - 1) * cutWeight G inA) * (n * d * (n * d)) := by
      rw [Nat.mul_comm (n * d * (n * d)) (cutWeight G inA), ← mul_assoc0]
    have h2 : n * (2 * d * ((n - 2) * d) * (n * d)) =
              (2 * (n - 2) * d) * (n * d * (n * d)) := by
      have hA : n * (2 * d * ((n - 2) * d) * (n * d)) =
                evalMulKV [(0, n), (1, 2), (2, d), (3, n - 2), (2, d), (0, n), (2, d)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (2 * (n - 2) * d) * (n * d * (n * d)) =
                evalMulKV [(1, 2), (3, n - 2), (2, d), (0, n), (2, d), (0, n), (2, d)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    rw [h1, h2]; exact Nat.mul_lt_mul_of_pos_right hcutLt hndPos
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hge' hLltR)

def IsSimple {n : Nat} (G : WGraph n) : Prop :=
  ∀ i j : Fin n, G.w i j = 0 ∨ G.w i j = 1

private theorem exists_or_forall_not {n : Nat} (P : Fin n → Bool) :
    (∃ i : Fin n, P i = true) ∨ (∀ i : Fin n, P i = false) := by
  induction n with
  | zero => exact Or.inr (fun i => Fin.elim0 i)
  | succ m ih =>
    cases h0 : P ⟨0, Nat.zero_lt_succ m⟩ with
    | true => exact Or.inl ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩
    | false =>
      cases ih (fun i => P i.succ) with
      | inl hex => have ⟨i, hi⟩ := hex; exact Or.inl ⟨i.succ, hi⟩
      | inr hall => exact Or.inr (finCases h0 hall)

private theorem sumFin_le_of_le_one_with_two_zeros {n : Nat} (f : Fin n → Nat)
    (hle : ∀ k, f k ≤ 1) {a b : Fin n} (hab : a ≠ b) (ha : f a = 0) (hb : f b = 0) :
    sumFin n f + 2 ≤ n := by
  have hle' : ∀ k : Fin n, f k + cond ((k == a) || (k == b)) 1 0 ≤ 1 := by
    intro k
    cases hka : (k == a) with
    | true => rw [(fin_beq_true_iff k a).mp hka, ha]; exact Nat.le_refl 1
    | false =>
      cases hkb : (k == b) with
      | true => rw [(fin_beq_true_iff k b).mp hkb, hb]; exact Nat.le_refl 1
      | false => change f k + 0 ≤ 1; rw [Nat.add_zero]; exact hle k
  have hsum := sumFin_le hle'
  rw [sumFin_add, sumFin_pair_distinct hab (fun _ => 1), sumFin_const, Nat.mul_one] at hsum
  exact hsum

-- THEOREM 2d (COMPLETE-PRIME RIGIDITY):
-- For EVERY n >= 2 and EVERY simple graph G on n vertices with no isolated vertices:
--   G is (3*(n-1)/n)-prime  <->  G is the complete graph K_n!
theorem complete_prime_rigidity {n : Nat} (hn : 2 ≤ n) (G : WGraph n)
    (hSimple : IsSimple G) (hPos : ∀ i : Fin n, 0 < deg G i) :
    IsBetaPrime G (3 * (n - 1)) n ↔ (∀ i j : Fin n, i ≠ j → G.w i j = 1) := by
  constructor
  · intro hprime i j hij
    cases hSimple i j with
    | inr h1 => exact h1
    | inl h0 =>
      have ⟨u, hmin, _⟩ := min_deg_exists (Nat.le_trans (by decide : 1 ≤ 2) hn) G
      cases exists_or_forall_not (fun v => !(Nat.beq (deg G v) (deg G u))) with
      | inl hnonreg =>
        have ⟨v, hv⟩ := hnonreg
        have hvne : deg G v ≠ deg G u := by
          intro heq; rw [heq, beq_refl0] at hv; cases hv
        have hstrict := non_regular_strict_ceiling hn G hPos u hmin ⟨v, hvne⟩
        have hntU : IsNontrivial (fun k : Fin n => k == u) := by
          constructor
          · exact ⟨u, fin_beq_refl u⟩
          · cases hui : (i == u) with
            | false => exact ⟨i, hui⟩
            | true =>
              have hiu := (fin_beq_true_iff i u).mp hui
              exact ⟨j, fin_beq_false_of_ne (fun h => hij (hiu.trans h.symm))⟩
        have hge := (cubic_ge_iff_rayleigh G (fun k => k == u) (3 * (n - 1)) n).mp (hprime.2 _ hntU)
        have hge' : n * quadD G (cutVec G (fun k => k == u)) ≤
                    (n - 1) * quadL G (cutVec G (fun k => k == u)) := by
          apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
          rw [← mul_assoc0 3 n _, ← mul_assoc0 3 (n - 1) _]; exact hge
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hge' hstrict))
      | inr hallreg =>
        let d := deg G u
        have hreg : ∀ v : Fin n, deg G v = d := by
          intro v
          have hv : (!(Nat.beq (deg G v) d)) = false := hallreg v
          cases hbeq : Nat.beq (deg G v) d with
          | true => exact Nat.eq_of_beq_eq_true hbeq
          | false => rw [hbeq] at hv; cases hv
        have hd2 : d + 2 ≤ n := by
          rw [← hreg i]; unfold deg
          apply sumFin_le_of_le_one_with_two_zeros (fun k => G.w i k) _ hij (G.loopless i) h0
          intro k
          cases hSimple i k with
          | inl hz => rw [hz]; exact Nat.zero_le 1
          | inr ho => rw [ho]; exact Nat.le_refl 1
        have hn3 : 3 ≤ n := Nat.le_trans (Nat.add_le_add_right (hPos u) 2) hd2
        have hdLt : d < n - 1 := by
          have h1 : d + 1 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self (d + 1)) hd2
          have hn1 : (n - 1) + 1 = n := sub_add_cancel0 (Nat.le_trans (by decide : 1 ≤ 2) hn)
          rw [← hn1] at h1; exact Nat.lt_of_add_lt_add_right h1
        cases exists_or_forall_not (fun k => Nat.beq (G.w i k) 1) with
        | inr hnoedge =>
          have hzero : deg G i = 0 := by
            unfold deg
            apply Eq.trans _ (sumFin_zero n)
            apply sumFin_congr; intro k
            cases hSimple i k with
            | inl hz => exact hz
            | inr ho =>
              have hk : Nat.beq (G.w i k) 1 = false := hnoedge k
              rw [ho] at hk; cases hk
          have hposI := hPos i; rw [hzero] at hposI; cases hposI
        | inl hedge =>
          have ⟨v, hv1⟩ := hedge
          have hwiv : G.w i v = 1 := Nat.eq_of_beq_eq_true hv1
          have hiv : i ≠ v := fun heq => by rw [heq, G.loopless v] at hwiv; cases hwiv
          have hheavy : d < (n - 1) * G.w i v := by rw [hwiv, Nat.mul_one]; exact hdLt
          exact False.elim (regular_weighted_breaks_at_birth hn3 G d (hPos u) hreg hiv hheavy hprime)
  · intro hall
    have hwEq : ∀ i j : Fin n, G.w i j = (completeGraph n).w i j := by
      intro i j
      change G.w i j = cond (i == j) 0 1
      cases hij : (i == j) with
      | true => rw [(fin_beq_true_iff i j).mp hij, G.loopless j]; rfl
      | false =>
        have hne : i ≠ j := fun h => by rw [h, fin_beq_refl] at hij; cases hij
        exact hall i j hne
    have hdegEq : ∀ i : Fin n, deg G i = deg (completeGraph n) i := fun i => sumFin_congr (fun j => hwEq i j)
    refine ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) hn, ?_⟩
    intro inA hnt
    have hK := (kn_is_prime_at_birth n (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)).2 inA hnt
    have hVT : volSide G inA true = volSide (completeGraph n) inA true := by
      unfold volSide; apply sumFin_congr; intro i; cases (inA i == true) with | false => rfl | true => exact hdegEq i
    have hVF : volSide G inA false = volSide (completeGraph n) inA false := by
      unfold volSide; apply sumFin_congr; intro i; cases (inA i == false) with | false => rfl | true => exact hdegEq i
    have hV : volTotal G = volTotal (completeGraph n) := sumFin_congr hdegEq
    have hC : cutWeight G inA = cutWeight (completeGraph n) inA := by
      unfold cutWeight crossWeight
      apply sumFin_congr; intro i
      cases inA i with
      | false => rfl
      | true =>
        apply sumFin_congr; intro j
        dsimp only
        cases (!inA j) with | false => rfl | true => exact hwEq i j
    unfold cubicUnified cubicSplit at hK ⊢
    rw [hVT, hVF, hV, hC]; exact hK

-- ----------------------------------------------------------------------------
-- ACT III: Exact Cubic Un-Crossing & Sharp `mu > 4*gamma` Phase Boundary
-- ----------------------------------------------------------------------------

def pushOut {n : Nat} (P inA : Fin n → Bool) (i : Fin n) : Bool := inA i && !(P i)
def pullIn {n : Nat} (P inA : Fin n → Bool) (i : Fin n) : Bool := inA i || P i

private theorem cubic_uncrossing_vol_identity (u w x y : Nat) :
    y * (cube u + cube (w + (x + y))) + x * (cube (u + (x + y)) + cube w) =
    (x + y) * (cube (u + x) + cube (w + y)) +
    3 * ((u + x) + (w + y)) * x * y * (x + y) := by
  let A := u + x; let B := w + y; let V := A + B
  have ha1 : cube (w + (x + y)) = cube B + cube x + 3 * (B * x * (B + x)) := by
    have heq : w + (x + y) = B + x := by
      change w + (x + y) = (w + y) + x; rw [Nat.add_comm x y, Nat.add_assoc]
    rw [heq, cube_add]
  have ha2 : cube (u + (x + y)) = cube A + cube y + 3 * (A * y * (A + y)) := by
    have heq : u + (x + y) = A + y := (Nat.add_assoc u x y).symm
    rw [heq, cube_add]
  have hb1 : cube A = cube u + cube x + 3 * (u * x * A) := cube_add u x
  have hb2 : cube B = cube w + cube y + 3 * (w * y * B) := cube_add w y
  have hquad : B * (B + x) + A * (A + y) = u * A + w * B + V * (x + y) := by
    have hB : B * (B + x) = w * B + y * B + x * B := by
      rw [Nat.mul_add B B x]; have hBB : B * B = w * B + y * B := add_mul0 w y B; rw [hBB, Nat.mul_comm B x]
    have hA : A * (A + y) = u * A + x * A + y * A := by
      rw [Nat.mul_add A A y]; have hAA : A * A = u * A + x * A := add_mul0 u x A; rw [hAA, Nat.mul_comm A y]
    have hVxy : V * (x + y) = x * A + y * A + x * B + y * B := by
      change (A + B) * (x + y) = _
      rw [add_mul0 A B (x + y), Nat.mul_add A x y, Nat.mul_add B x y]
      rw [Nat.mul_comm A x, Nat.mul_comm A y, Nat.mul_comm B x, Nat.mul_comm B y, ← Nat.add_assoc]
    rw [hB, hA, hVxy]
    have h1 : w * B + y * B + x * B + (u * A + x * A + y * A) =
              evalAddKV [(0, w * B), (1, y * B), (2, x * B), (3, u * A), (4, x * A), (5, y * A)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have h2 : u * A + w * B + (x * A + y * A + x * B + y * B) =
              evalAddKV [(3, u * A), (0, w * B), (4, x * A), (5, y * A), (2, x * B), (1, y * B)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    rw [h1, h2]; exact add_perm rfl
  have htail :
      y * (3 * (B * x * (B + x))) + x * (3 * (A * y * (A + y))) =
      y * (3 * (u * x * A)) + x * (3 * (w * y * B)) + 3 * V * x * y * (x + y) := by
    have t1 : y * (3 * (B * x * (B + x))) = (3 * x * y) * (B * (B + x)) := by
      have hA : y * (3 * (B * x * (B + x))) = evalMulKV [(2, y), (0, 3), (3, B), (1, x), (4, B + x)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (3 * x * y) * (B * (B + x)) = evalMulKV [(0, 3), (1, x), (2, y), (3, B), (4, B + x)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    have t2 : x * (3 * (A * y * (A + y))) = (3 * x * y) * (A * (A + y)) := by
      have hA : x * (3 * (A * y * (A + y))) = evalMulKV [(1, x), (0, 3), (3, A), (2, y), (4, A + y)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (3 * x * y) * (A * (A + y)) = evalMulKV [(0, 3), (1, x), (2, y), (3, A), (4, A + y)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    have t3 : y * (3 * (u * x * A)) = (3 * x * y) * (u * A) := by
      have hA : y * (3 * (u * x * A)) = evalMulKV [(2, y), (0, 3), (3, u), (1, x), (4, A)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (3 * x * y) * (u * A) = evalMulKV [(0, 3), (1, x), (2, y), (3, u), (4, A)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    have t4 : x * (3 * (w * y * B)) = (3 * x * y) * (w * B) := by
      have hA : x * (3 * (w * y * B)) = evalMulKV [(1, x), (0, 3), (3, w), (2, y), (4, B)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (3 * x * y) * (w * B) = evalMulKV [(0, 3), (1, x), (2, y), (3, w), (4, B)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    have t5 : 3 * V * x * y * (x + y) = (3 * x * y) * (V * (x + y)) := by
      have hA : 3 * V * x * y * (x + y) = evalMulKV [(0, 3), (3, V), (1, x), (2, y), (4, x + y)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (3 * x * y) * (V * (x + y)) = evalMulKV [(0, 3), (1, x), (2, y), (3, V), (4, x + y)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    rw [t1, t2, t3, t4, t5, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hquad]
  let P1 := y * cube u; let P2 := y * cube w; let P3 := y * cube x; let P4 := y * cube y
  let P5 := x * cube u; let P6 := x * cube w; let P7 := x * cube x; let P8 := x * cube y
  let Q1 := y * (3 * (w * y * B)); let Q2 := x * (3 * (u * x * A))
  let T1 := y * (3 * (B * x * (B + x))); let T2 := x * (3 * (A * y * (A + y)))
  let R1 := y * (3 * (u * x * A)); let R2 := x * (3 * (w * y * B)); let R3 := 3 * V * x * y * (x + y)
  have hLHS :
      y * (cube u + cube (w + (x + y))) + x * (cube (u + (x + y)) + cube w) =
      evalAddKV [(0, P1), (1, P2), (2, P3), (3, P4), (4, P5), (5, P6), (6, P7), (7, P8),
                 (8, Q1), (9, Q2), (10, T1 + T2)] := by
    have h1 : y * (cube u + cube (w + (x + y))) = P1 + (P2 + P4 + Q1 + P3 + T1) := by
      rw [ha1, hb2, Nat.mul_add y (cube u), Nat.mul_add y (cube w + cube y + 3 * (w * y * B) + cube x),
          Nat.mul_add y (cube w + cube y + 3 * (w * y * B)), Nat.mul_add y (cube w + cube y),
          Nat.mul_add y (cube w)]
    have h2 : x * (cube (u + (x + y)) + cube w) = (P5 + P7 + Q2 + P8 + T2) + P6 := by
      rw [ha2, hb1, Nat.mul_add x _ (cube w), Nat.mul_add x (cube u + cube x + 3 * (u * x * A) + cube y),
          Nat.mul_add x (cube u + cube x + 3 * (u * x * A)), Nat.mul_add x (cube u + cube x),
          Nat.mul_add x (cube u)]
    rw [h1, h2]
    have hL1 : (P1 + (P2 + P4 + Q1 + P3 + T1)) + ((P5 + P7 + Q2 + P8 + T2) + P6) =
               evalAddKV [(0, P1), (1, P2), (3, P4), (8, Q1), (2, P3), (10, T1),
                          (4, P5), (6, P7), (9, Q2), (7, P8), (11, T2), (5, P6)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have hL2 : evalAddKV [(0, P1), (1, P2), (2, P3), (3, P4), (4, P5), (5, P6), (6, P7), (7, P8),
                          (8, Q1), (9, Q2), (10, T1 + T2)] =
               evalAddKV [(0, P1), (1, P2), (2, P3), (3, P4), (4, P5), (5, P6), (6, P7), (7, P8),
                          (8, Q1), (9, Q2), (10, T1), (11, T2)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero, Nat.add_zero]
    rw [hL1, hL2]; exact add_perm rfl
  have hRHS :
      (x + y) * (cube A + cube B) + 3 * V * x * y * (x + y) =
      evalAddKV [(0, P1), (1, P2), (2, P3), (3, P4), (4, P5), (5, P6), (6, P7), (7, P8),
                 (8, Q1), (9, Q2), (10, R1 + R2 + R3)] := by
    have h1 : (x + y) * (cube A + cube B) =
              ((P5 + P7 + Q2) + (P6 + P8 + R2)) + ((P1 + P3 + R1) + (P2 + P4 + Q1)) := by
      rw [add_mul0 x y (cube A + cube B), Nat.mul_add x (cube A) (cube B), Nat.mul_add y (cube A) (cube B)]
      rw [hb1, hb2]
      rw [Nat.mul_add x (cube u + cube x), Nat.mul_add x (cube u),
          Nat.mul_add x (cube w + cube y), Nat.mul_add x (cube w),
          Nat.mul_add y (cube u + cube x), Nat.mul_add y (cube u),
          Nat.mul_add y (cube w + cube y), Nat.mul_add y (cube w)]
    rw [h1]
    have hR1 : (((P5 + P7 + Q2) + (P6 + P8 + R2)) + ((P1 + P3 + R1) + (P2 + P4 + Q1))) + R3 =
               evalAddKV [(4, P5), (6, P7), (9, Q2), (5, P6), (7, P8), (11, R2),
                          (0, P1), (2, P3), (10, R1), (1, P2), (3, P4), (8, Q1), (12, R3)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have hR2 : evalAddKV [(0, P1), (1, P2), (2, P3), (3, P4), (4, P5), (5, P6), (6, P7), (7, P8),
                          (8, Q1), (9, Q2), (10, R1 + R2 + R3)] =
               evalAddKV [(0, P1), (1, P2), (2, P3), (3, P4), (4, P5), (5, P6), (6, P7), (7, P8),
                          (8, Q1), (9, Q2), (10, R1), (11, R2), (12, R3)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero, Nat.add_zero, Nat.add_assoc R1 R2 R3]
    rw [hR1, hR2]; exact add_perm rfl
  change y * (cube u + cube (w + (x + y))) + x * (cube (u + (x + y)) + cube w) =
         (x + y) * (cube A + cube B) + 3 * V * x * y * (x + y)
  rw [hLHS, hRHS, htail]

-- THEOREM 3a: Exact Cubic Un-Crossing Identity on EVERY finite weighted graph G
theorem cubic_uncrossing_exact_identity {n : Nat} (G : WGraph n)
    (P inA : Fin n → Bool) (p q : Nat) :
    let X := fun i => P i && inA i
    let Y := fun i => P i && !inA i
    let U := fun i => !P i && inA i
    let W := fun i => !P i && !inA i
    let x := volMask G X
    let y := volMask G Y
    let V := volTotal G
    y * cubicSplit G (pushOut P inA) p q + x * cubicSplit G (pullIn P inA) p q +
    p * sq V * ((x + y) * crossWeight G X Y + y * crossWeight G X W + x * crossWeight G U Y) =
    (x + y) * cubicSplit G inA p q +
    3 * q * V * x * y * (x + y) +
    p * sq V * (y * crossWeight G U X + x * crossWeight G Y W) := by
  intro X Y U W x y V
  let u := volMask G U
  let w := volMask G W
  have hAT : volSide G inA true = u + x := by
    rw [volSide_true_eq_mask]
    have h := volMask_split G inA P
    have h1 : volMask G (fun i => inA i && P i) = x := by
      unfold volMask; apply sumFin_congr; intro i; dsimp only [X]; cases inA i <;> cases P i <;> rfl
    have h2 : volMask G (fun i => inA i && !P i) = u := by
      unfold volMask; apply sumFin_congr; intro i; dsimp only [U]; cases inA i <;> cases P i <;> rfl
    rw [h1, h2, Nat.add_comm] at h; exact h.symm
  have hAF : volSide G inA false = w + y := by
    rw [volSide_false_eq_mask]
    have h := volMask_split G (fun i => !inA i) P
    have h1 : volMask G (fun i => !inA i && P i) = y := by
      unfold volMask; apply sumFin_congr; intro i; dsimp only [Y]; cases inA i <;> cases P i <;> rfl
    have h2 : volMask G (fun i => !inA i && !P i) = w := by
      unfold volMask; apply sumFin_congr; intro i; dsimp only [W]; cases inA i <;> cases P i <;> rfl
    rw [h1, h2, Nat.add_comm] at h; exact h.symm
  have hVeq : volTotal G = (u + x) + (w + y) := by
    have := volSide_add G inA; rw [hAT, hAF] at this; exact this.symm
  have hA1T : volSide G (pushOut P inA) true = u := by
    rw [volSide_true_eq_mask]; unfold volMask pushOut
    apply sumFin_congr; intro i; dsimp only [U]; cases P i <;> cases inA i <;> rfl
  have hA1F : volSide G (pushOut P inA) false = w + (x + y) := by
    have hadd := volSide_add G (pushOut P inA)
    rw [hA1T, hVeq] at hadd
    have hre : u + (w + (x + y)) = (u + x) + (w + y) := by
      have h1 : u + (w + (x + y)) = evalAddKV [(0, u), (1, w), (2, x), (3, y)] := by
        dsimp only [evalAddKV]; rw [Nat.add_zero]
      have h2 : (u + x) + (w + y) = evalAddKV [(0, u), (2, x), (1, w), (3, y)] := by
        dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
      rw [h1, h2]; exact add_perm rfl
    rw [← hre] at hadd; exact add_lcancel0 hadd
  have hA2F : volSide G (pullIn P inA) false = w := by
    rw [volSide_false_eq_mask]; unfold volMask pullIn
    apply sumFin_congr; intro i; dsimp only [W]; cases P i <;> cases inA i <;> rfl
  have hA2T : volSide G (pullIn P inA) true = u + (x + y) := by
    have hadd := volSide_add G (pullIn P inA)
    rw [hA2F, hVeq] at hadd
    have hre : (u + (x + y)) + w = (u + x) + (w + y) := by
      have h1 : (u + (x + y)) + w = evalAddKV [(0, u), (2, x), (3, y), (1, w)] := by
        dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
      have h2 : (u + x) + (w + y) = evalAddKV [(0, u), (2, x), (1, w), (3, y)] := by
        dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
      rw [h1, h2]; exact add_perm rfl
    rw [← hre] at hadd; exact add_rcancel0 hadd
  have hcutA : cutWeight G inA =
      crossWeight G X Y + crossWeight G X W + crossWeight G U Y + crossWeight G U W := by
    unfold cutWeight
    rw [← crossWeight_split_left_mask G inA (fun j => !inA j) P]
    rw [← crossWeight_split_right_mask G (fun i => inA i && P i) (fun j => !inA j) P]
    rw [← crossWeight_split_right_mask G (fun i => inA i && !P i) (fun j => !inA j) P]
    have e1 : crossWeight G (fun i => inA i && P i) (fun j => !inA j && P j) = crossWeight G X Y := by
      unfold crossWeight; apply sumFin_congr; intro i; dsimp only [X]
      cases P i <;> cases inA i
      · rfl
      · rfl
      · rfl
      · apply sumFin_congr; intro j; dsimp only [Y]; cases P j <;> cases inA j <;> rfl
    have e2 : crossWeight G (fun i => inA i && P i) (fun j => !inA j && !P j) = crossWeight G X W := by
      unfold crossWeight; apply sumFin_congr; intro i; dsimp only [X]
      cases P i <;> cases inA i
      · rfl
      · rfl
      · rfl
      · apply sumFin_congr; intro j; dsimp only [W]; cases P j <;> cases inA j <;> rfl
    have e3 : crossWeight G (fun i => inA i && !P i) (fun j => !inA j && P j) = crossWeight G U Y := by
      unfold crossWeight; apply sumFin_congr; intro i; dsimp only [U]
      cases P i <;> cases inA i
      · rfl
      · apply sumFin_congr; intro j; dsimp only [Y]; cases P j <;> cases inA j <;> rfl
      · rfl
      · rfl
    have e4 : crossWeight G (fun i => inA i && !P i) (fun j => !inA j && !P j) = crossWeight G U W := by
      unfold crossWeight; apply sumFin_congr; intro i; dsimp only [U]
      cases P i <;> cases inA i
      · rfl
      · apply sumFin_congr; intro j; dsimp only [W]; cases P j <;> cases inA j <;> rfl
      · rfl
      · rfl
    rw [e1, e2, e3, e4, ← Nat.add_assoc]
  have hcut1 : cutWeight G (pushOut P inA) =
      crossWeight G U X + crossWeight G U Y + crossWeight G U W := by
    unfold cutWeight
    have hL : crossWeight G (pushOut P inA) (fun j => !(pushOut P inA j)) =
              crossWeight G U (fun j => !(pushOut P inA j)) := by
      unfold crossWeight pushOut; apply sumFin_congr; intro i; dsimp only [U]; cases P i <;> cases inA i <;> rfl
    rw [hL, ← crossWeight_split_right_mask G U (fun j => !(pushOut P inA j)) P]
    rw [← crossWeight_split_right_mask G U (fun j => !(pushOut P inA j) && P j) inA]
    have e1 : crossWeight G U (fun j => (!(pushOut P inA j) && P j) && inA j) = crossWeight G U X := by
      unfold crossWeight pushOut; apply sumFin_congr; intro i
      cases U i with | false => rfl | true => apply sumFin_congr; intro j; dsimp only [X]; cases P j <;> cases inA j <;> rfl
    have e2 : crossWeight G U (fun j => (!(pushOut P inA j) && P j) && !inA j) = crossWeight G U Y := by
      unfold crossWeight pushOut; apply sumFin_congr; intro i
      cases U i with | false => rfl | true => apply sumFin_congr; intro j; dsimp only [Y]; cases P j <;> cases inA j <;> rfl
    have e3 : crossWeight G U (fun j => !(pushOut P inA j) && !P j) = crossWeight G U W := by
      unfold crossWeight pushOut; apply sumFin_congr; intro i
      cases U i with | false => rfl | true => apply sumFin_congr; intro j; dsimp only [W]; cases P j <;> cases inA j <;> rfl
    rw [e1, e2, e3]
  have hcut2 : cutWeight G (pullIn P inA) =
      crossWeight G X W + crossWeight G Y W + crossWeight G U W := by
    unfold cutWeight
    have hR : crossWeight G (pullIn P inA) (fun j => !(pullIn P inA j)) =
              crossWeight G (pullIn P inA) W := by
      unfold crossWeight pullIn; apply sumFin_congr; intro i
      cases (inA i || P i) with | false => rfl | true => apply sumFin_congr; intro j; dsimp only [W]; cases P j <;> cases inA j <;> rfl
    rw [hR, ← crossWeight_split_left_mask G (pullIn P inA) W P]
    rw [← crossWeight_split_left_mask G (fun i => pullIn P inA i && P i) W inA]
    have e1 : crossWeight G (fun i => (pullIn P inA i && P i) && inA i) W = crossWeight G X W := by
      unfold crossWeight pullIn; apply sumFin_congr; intro i; dsimp only [X]; cases P i <;> cases inA i <;> rfl
    have e2 : crossWeight G (fun i => (pullIn P inA i && P i) && !inA i) W = crossWeight G Y W := by
      unfold crossWeight pullIn; apply sumFin_congr; intro i; dsimp only [Y]; cases P i <;> cases inA i <;> rfl
    have e3 : crossWeight G (fun i => pullIn P inA i && !P i) W = crossWeight G U W := by
      unfold crossWeight pullIn; apply sumFin_congr; intro i; dsimp only [U]; cases P i <;> cases inA i <;> rfl
    rw [e1, e2, e3]
  unfold cubicSplit
  rw [hAT, hAF, hA1T, hA1F, hA2T, hA2F, hcutA, hcut1, hcut2]
  have hvol := congrArg (fun z => q * z) (cubic_uncrossing_vol_identity u w x y)
  have hvolClean :
      y * (q * (cube u + cube (w + (x + y)))) + x * (q * (cube (u + (x + y)) + cube w)) =
      (x + y) * (q * (cube (u + x) + cube (w + y))) + 3 * q * V * x * y * (x + y) := by
    rw [mul_lcomm0 y q, mul_lcomm0 x q, ← Nat.mul_add q, hvol]
    rw [Nat.mul_add q, mul_lcomm0 q (x + y), ← hVeq]
    have h3 : q * (3 * V * x * y * (x + y)) = 3 * q * V * x * y * (x + y) := by
      rw [← mul_assoc0 q (3 * V * x * y), ← mul_assoc0 q (3 * V * x), ← mul_assoc0 q (3 * V),
          ← mul_assoc0 q 3 V, Nat.mul_comm q 3]
    rw [h3]
  let K := p * sq V
  let wXY := crossWeight G X Y; let wXW := crossWeight G X W; let wUY := crossWeight G U Y
  let wUW := crossWeight G U W; let wUX := crossWeight G U X; let wYW := crossWeight G Y W
  have hcutComb :
      y * (K * (wUX + wUY + wUW)) + x * (K * (wXW + wYW + wUW)) +
      K * ((x + y) * wXY + y * wXW + x * wUY) =
      (x + y) * (K * (wXY + wXW + wUY + wUW)) + K * (y * wUX + x * wYW) := by
    rw [mul_lcomm0 y K, mul_lcomm0 x K, mul_lcomm0 (x + y) K]
    rw [← Nat.mul_add K, ← Nat.mul_add K, ← Nat.mul_add K]
    apply congrArg (fun z => K * z)
    rw [Nat.mul_add y, Nat.mul_add y, Nat.mul_add x, Nat.mul_add x]
    rw [Nat.mul_add (x + y), Nat.mul_add (x + y), Nat.mul_add (x + y)]
    rw [add_mul0 x y wXW, add_mul0 x y wUY, add_mul0 x y wUW]
    have hL : (y * wUX + y * wUY + y * wUW) + (x * wXW + x * wYW + x * wUW) +
              ((x + y) * wXY + y * wXW + x * wUY) =
              evalAddKV [(0, y * wUX), (1, y * wUY), (2, y * wUW), (3, x * wXW), (4, x * wYW),
                         (5, x * wUW), (6, (x + y) * wXY), (7, y * wXW), (8, x * wUY)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have hR : ((x + y) * wXY + (x * wXW + y * wXW) + (x * wUY + y * wUY) + (x * wUW + y * wUW)) +
              (y * wUX + x * wYW) =
              evalAddKV [(6, (x + y) * wXY), (3, x * wXW), (7, y * wXW), (8, x * wUY), (1, y * wUY),
                         (5, x * wUW), (2, y * wUW), (0, y * wUX), (4, x * wYW)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    rw [hL, hR]; exact add_perm rfl
  change y * (q * (cube u + cube (w + (x + y))) + K * (wUX + wUY + wUW)) +
         x * (q * (cube (u + (x + y)) + cube w) + K * (wXW + wYW + wUW)) +
         K * ((x + y) * wXY + y * wXW + x * wUY) =
         (x + y) * (q * (cube (u + x) + cube (w + y)) + K * (wXY + wXW + wUY + wUW)) +
         3 * q * V * x * y * (x + y) + K * (y * wUX + x * wYW)
  rw [Nat.mul_add y, Nat.mul_add x, Nat.mul_add (x + y)]
  let A1 := y * (q * (cube u + cube (w + (x + y)))); let B1 := y * (K * (wUX + wUY + wUW))
  let A2 := x * (q * (cube (u + (x + y)) + cube w)); let B2 := x * (K * (wXW + wYW + wUW))
  let B3 := K * ((x + y) * wXY + y * wXW + x * wUY)
  let C1 := (x + y) * (q * (cube (u + x) + cube (w + y))); let D1 := (x + y) * (K * (wXY + wXW + wUY + wUW))
  let C2 := 3 * q * V * x * y * (x + y); let D2 := K * (y * wUX + x * wYW)
  change (A1 + B1) + (A2 + B2) + B3 = (C1 + D1) + C2 + D2
  have hL : (A1 + B1) + (A2 + B2) + B3 = (A1 + A2) + (B1 + B2 + B3) := by
    have h1 : (A1 + B1) + (A2 + B2) + B3 = evalAddKV [(0, A1), (1, B1), (2, A2), (3, B2), (4, B3)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have h2 : (A1 + A2) + (B1 + B2 + B3) = evalAddKV [(0, A1), (2, A2), (1, B1), (3, B2), (4, B3)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    rw [h1, h2]; exact add_perm rfl
  have hR : (C1 + D1) + C2 + D2 = (C1 + C2) + (D1 + D2) := by
    have h1 : (C1 + D1) + C2 + D2 = evalAddKV [(0, C1), (1, D1), (2, C2), (3, D2)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have h2 : (C1 + C2) + (D1 + D2) = evalAddKV [(0, C1), (2, C2), (1, D1), (3, D2)] := by
      dsimp only [evalAddKV]; rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    rw [h1, h2]; exact add_perm rfl
  rw [hL, hR, hvolClean, hcutComb]

private theorem or_lt_of_weighted_sum_lt {x y a b c : Nat}
    (h : y * a + x * b < (x + y) * c) : a < c ∨ b < c := by
  cases Nat.lt_or_ge a c with
  | inl ha => exact Or.inl ha
  | inr ha =>
    cases Nat.lt_or_ge b c with
    | inl hb => exact Or.inr hb
    | inr hb =>
      have hge : (x + y) * c ≤ y * a + x * b := by
        rw [add_mul0, Nat.add_comm (x * c) (y * c)]
        exact Nat.add_le_add (Nat.mul_le_mul_left y ha) (Nat.mul_le_mul_left x hb)
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hge h))

-- THEOREM 3b: Constructive Expander Atom Un-Crossing
theorem expander_atom_uncrossing {n : Nat} (G : WGraph n) (P inA : Fin n → Bool)
    {p q μn μd gn gd : Nat}
    (hxInPos : 0 < crossWeight G (fun i => P i && inA i) P)
    (hyInPos : 0 < crossWeight G (fun i => P i && !inA i) P)
    (hExp : μn * (crossWeight G (fun i => P i && inA i) P *
                  crossWeight G (fun i => P i && !inA i) P) ≤
            μd * (crossWeight G (fun i => P i && inA i) P +
                  crossWeight G (fun i => P i && !inA i) P) *
                 crossWeight G (fun i => P i && inA i) (fun i => P i && !inA i))
    (hLeakX : gd * crossWeight G (fun i => P i && inA i) (fun i => !P i) ≤
              gn * crossWeight G (fun i => P i && inA i) P)
    (hLeakY : gd * crossWeight G (fun i => P i && !inA i) (fun i => !P i) ≤
              gn * crossWeight G (fun i => P i && !inA i) P)
    (hThresh : 3 * q * μd * (gd + gn) + 2 * p * gn * μd < p * μn * gd) :
    cubicSplit G (pushOut P inA) p q < cubicSplit G inA p q ∨
    cubicSplit G (pullIn P inA) p q < cubicSplit G inA p q := by
  let X := fun i => P i && inA i
  let Y := fun i => P i && !inA i
  let U := fun i => !P i && inA i
  let W := fun i => !P i && !inA i
  let x := volMask G X; let y := volMask G Y; let V := volTotal G
  let xIn := crossWeight G X P; let yIn := crossWeight G Y P
  let eX := crossWeight G X (fun i => !P i); let eY := crossWeight G Y (fun i => !P i)
  let wXY := crossWeight G X Y
  have hxEq : xIn + eX = x := crossWeight_split_right G X P
  have hyEq : yIn + eY = y := crossWeight_split_right G Y P
  have hxPos : 0 < x := by rw [← hxEq]; exact Nat.lt_of_lt_of_le hxInPos (Nat.le_add_right _ _)
  have hyPos : 0 < y := by rw [← hyEq]; exact Nat.lt_of_lt_of_le hyInPos (Nat.le_add_right _ _)
  have hxyLeV : x + y ≤ V := by
    have hP : x + y = volMask G P := volMask_split G P inA
    rw [hP]
    have htot := sumFin_split_bool P (deg G)
    change volMask G P ≤ volTotal G; unfold volTotal; rw [← htot]; exact Nat.le_add_right _ _
  have hVPos : 0 < V := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hxPos (Nat.le_add_right x y)) hxyLeV
  have hxUp : gd * x ≤ (gd + gn) * xIn := by
    rw [← hxEq, Nat.mul_add, add_mul0]; exact Nat.add_le_add_left hLeakX (gd * xIn)
  have hyUp : gd * y ≤ (gd + gn) * yIn := by
    rw [← hyEq, Nat.mul_add, add_mul0]; exact Nat.add_le_add_left hLeakY (gd * yIn)
  have heX : (gd + gn) * eX ≤ gn * x := by
    rw [← hxEq, add_mul0, Nat.mul_add]; exact Nat.add_le_add_right hLeakX (gn * eX)
  have heY : (gd + gn) * eY ≤ gn * y := by
    rw [← hyEq, add_mul0, Nat.mul_add]; exact Nat.add_le_add_right hLeakY (gn * eY)
  have hHarm : gd * (x * y * (xIn + yIn)) ≤ (gd + gn) * (xIn * yIn * (x + y)) := by
    have t1 : gd * (x * y * xIn) ≤ (gd + gn) * (xIn * yIn * x) := by
      have hL : gd * (x * y * xIn) = (gd * y) * (x * xIn) := by
        rw [Nat.mul_comm x y, mul_assoc0 y x xIn, ← mul_assoc0 gd y (x * xIn)]
      have hR : (gd + gn) * (xIn * yIn * x) = ((gd + gn) * yIn) * (x * xIn) := by
        rw [Nat.mul_comm xIn yIn, mul_assoc0 yIn xIn x, Nat.mul_comm xIn x, ← mul_assoc0 (gd + gn) yIn (x * xIn)]
      rw [hL, hR]; exact Nat.mul_le_mul_right (x * xIn) hyUp
    have t2 : gd * (x * y * yIn) ≤ (gd + gn) * (xIn * yIn * y) := by
      have hL : gd * (x * y * yIn) = (gd * x) * (y * yIn) := by
        rw [mul_assoc0 x y yIn, ← mul_assoc0 gd x (y * yIn)]
      have hR : (gd + gn) * (xIn * yIn * y) = ((gd + gn) * xIn) * (y * yIn) := by
        rw [mul_assoc0 xIn yIn y, Nat.mul_comm yIn y, ← mul_assoc0 (gd + gn) xIn (y * yIn)]
      rw [hL, hR]; exact Nat.mul_le_mul_right (y * yIn) hxUp
    rw [Nat.mul_add (x * y) xIn yIn, Nat.mul_add gd, Nat.mul_add (xIn * yIn) x y, Nat.mul_add (gd + gn)]
    exact Nat.add_le_add t1 t2
  have hExpFull : μn * gd * (x * y) ≤ μd * (gd + gn) * ((x + y) * wXY) := by
    have hxyInPos : 0 < xIn + yIn := Nat.lt_of_lt_of_le hxInPos (Nat.le_add_right _ _)
    apply le_of_mul_le_r0 hxyInPos
    have s1 : μn * gd * (x * y) * (xIn + yIn) ≤ μn * ((gd + gn) * (xIn * yIn * (x + y))) := by
      have hL : μn * gd * (x * y) * (xIn + yIn) = μn * (gd * (x * y * (xIn + yIn))) := by
        rw [mul_assoc0 μn gd (x * y), mul_assoc0 μn (gd * (x * y)) (xIn + yIn), mul_assoc0 gd (x * y) (xIn + yIn)]
      rw [hL]; exact Nat.mul_le_mul_left μn hHarm
    have s2 : μn * ((gd + gn) * (xIn * yIn * (x + y))) ≤
              μd * (gd + gn) * ((x + y) * wXY) * (xIn + yIn) := by
      have hL : μn * ((gd + gn) * (xIn * yIn * (x + y))) = ((gd + gn) * (x + y)) * (μn * (xIn * yIn)) := by
        rw [mul_lcomm0 μn (gd + gn), Nat.mul_comm (xIn * yIn) (x + y), mul_lcomm0 μn (x + y), ← mul_assoc0 (gd + gn) (x + y)]
      have hR : μd * (gd + gn) * ((x + y) * wXY) * (xIn + yIn) =
                ((gd + gn) * (x + y)) * (μd * (xIn + yIn) * wXY) := by
        have hA : μd * (gd + gn) * ((x + y) * wXY) * (xIn + yIn) =
                  evalMulKV [(0, μd), (1, gd + gn), (2, x + y), (3, wXY), (4, xIn + yIn)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : ((gd + gn) * (x + y)) * (μd * (xIn + yIn) * wXY) =
                  evalMulKV [(1, gd + gn), (2, x + y), (0, μd), (4, xIn + yIn), (3, wXY)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      rw [hL, hR]; exact Nat.mul_le_mul_left ((gd + gn) * (x + y)) hExp
    exact Nat.le_trans s1 s2
  have hwUX : crossWeight G U X ≤ eX := by
    rw [crossWeight_symm G U X]
    exact crossWeight_le_of_imp_right G (fun j hj => by
      change (!P j && inA j) = true at hj
      cases hP : P j with | false => rfl | true => rw [hP] at hj; cases hj)
  have hwYW : crossWeight G Y W ≤ eY :=
    crossWeight_le_of_imp_right G (fun j hj => by
      change (!P j && !inA j) = true at hj
      cases hP : P j with | false => rfl | true => rw [hP] at hj; cases hj)
  have hLeakComb : μd * (gd + gn) * (y * crossWeight G U X + x * crossWeight G Y W) ≤
                   2 * gn * μd * (x * y) := by
    have t1 : (gd + gn) * (y * crossWeight G U X) ≤ gn * (x * y) := by
      have h1 := Nat.mul_le_mul_left (gd + gn) (Nat.mul_le_mul_left y hwUX)
      rw [mul_lcomm0 (gd + gn) y eX] at h1
      have h3 : y * (gn * x) = gn * (x * y) := by rw [mul_lcomm0 y gn x, Nat.mul_comm y x]
      exact Nat.le_trans h1 (by rw [← h3]; exact Nat.mul_le_mul_left y heX)
    have t2 : (gd + gn) * (x * crossWeight G Y W) ≤ gn * (x * y) := by
      have h1 := Nat.mul_le_mul_left (gd + gn) (Nat.mul_le_mul_left x hwYW)
      rw [mul_lcomm0 (gd + gn) x eY] at h1
      have h3 : x * (gn * y) = gn * (x * y) := mul_lcomm0 x gn y
      exact Nat.le_trans h1 (by rw [← h3]; exact Nat.mul_le_mul_left x heY)
    have hsum : (gd + gn) * (y * crossWeight G U X + x * crossWeight G Y W) ≤ 2 * gn * (x * y) := by
      rw [Nat.mul_add (gd + gn), two_mul0 gn, add_mul0 gn gn (x * y)]; exact Nat.add_le_add t1 t2
    have hL : μd * (gd + gn) * (y * crossWeight G U X + x * crossWeight G Y W) =
              μd * ((gd + gn) * (y * crossWeight G U X + x * crossWeight G Y W)) := mul_assoc0 μd (gd + gn) _
    have hR : 2 * gn * μd * (x * y) = μd * (2 * gn * (x * y)) := by
      rw [Nat.mul_comm (2 * gn) μd, mul_assoc0 μd (2 * gn) (x * y)]
    rw [hL, hR]; exact Nat.mul_le_mul_left μd hsum
  let S := μd * (gd + gn)
  have hid := congrArg (fun z => S * z) (cubic_uncrossing_exact_identity G P inA p q)
  have hVolLe : S * (3 * q * V * x * y * (x + y)) ≤ (3 * q * μd * (gd + gn)) * (sq V * (x * y)) := by
    have h1 : V * (x + y) ≤ sq V := Nat.mul_le_mul_left V hxyLeV
    have hL : S * (3 * q * V * x * y * (x + y)) = (3 * q * S * (x * y)) * (V * (x + y)) := by
      have hA : S * (3 * q * V * x * y * (x + y)) =
                evalMulKV [(0, S), (1, 3), (2, q), (3, V), (4, x), (5, y), (6, x + y)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (3 * q * S * (x * y)) * (V * (x + y)) =
                evalMulKV [(1, 3), (2, q), (0, S), (4, x), (5, y), (3, V), (6, x + y)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    have hR : (3 * q * μd * (gd + gn)) * (sq V * (x * y)) = (3 * q * S * (x * y)) * sq V := by
      rw [mul_assoc0 (3 * q) μd (gd + gn)]
      change (3 * q * S) * (sq V * (x * y)) = (3 * q * S * (x * y)) * sq V
      rw [Nat.mul_comm (sq V) (x * y), ← mul_assoc0]
    rw [hL, hR]; exact Nat.mul_le_mul_left _ h1
  have hLeakLe : S * (p * sq V * (y * crossWeight G U X + x * crossWeight G Y W)) ≤
                 (2 * p * gn * μd) * (sq V * (x * y)) := by
    have hL : S * (p * sq V * (y * crossWeight G U X + x * crossWeight G Y W)) =
              (p * sq V) * (S * (y * crossWeight G U X + x * crossWeight G Y W)) := mul_lcomm0 S (p * sq V) _
    have hR : (2 * p * gn * μd) * (sq V * (x * y)) = (p * sq V) * (2 * gn * μd * (x * y)) := by
      have hA : (2 * p * gn * μd) * (sq V * (x * y)) =
                evalMulKV [(0, 2), (1, p), (2, gn), (3, μd), (4, sq V), (5, x * y)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (p * sq V) * (2 * gn * μd * (x * y)) =
                evalMulKV [(1, p), (4, sq V), (0, 2), (2, gn), (3, μd), (5, x * y)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    rw [hL, hR]; exact Nat.mul_le_mul_left (p * sq V) hLeakComb
  have hExpGe : (p * μn * gd) * (sq V * (x * y)) ≤
                S * (p * sq V * ((x + y) * wXY + y * crossWeight G X W + x * crossWeight G U Y)) := by
    have h1 : (p * μn * gd) * (sq V * (x * y)) ≤ (p * sq V) * (S * ((x + y) * wXY)) := by
      have hL : (p * μn * gd) * (sq V * (x * y)) = (p * sq V) * (μn * gd * (x * y)) := by
        have hA : (p * μn * gd) * (sq V * (x * y)) = evalMulKV [(0, p), (1, μn), (2, gd), (3, sq V), (4, x * y)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (p * sq V) * (μn * gd * (x * y)) = evalMulKV [(0, p), (3, sq V), (1, μn), (2, gd), (4, x * y)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      rw [hL]; exact Nat.mul_le_mul_left (p * sq V) hExpFull
    have h2 : (p * sq V) * (S * ((x + y) * wXY)) ≤
              S * (p * sq V * ((x + y) * wXY + y * crossWeight G X W + x * crossWeight G U Y)) := by
      rw [mul_lcomm0 (p * sq V) S]
      apply Nat.mul_le_mul_left S; apply Nat.mul_le_mul_left (p * sq V)
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact Nat.le_trans h1 h2
  have hStrictPos : 0 < sq V * (x * y) := Nat.mul_pos (Nat.mul_pos hVPos hVPos) (Nat.mul_pos hxPos hyPos)
  have hStrict :
      S * (3 * q * V * x * y * (x + y)) +
      S * (p * sq V * (y * crossWeight G U X + x * crossWeight G Y W)) <
      S * (p * sq V * ((x + y) * wXY + y * crossWeight G X W + x * crossWeight G U Y)) := by
    have hsumLe := Nat.add_le_add hVolLe hLeakLe
    rw [← add_mul0] at hsumLe
    exact Nat.lt_of_le_of_lt hsumLe (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hThresh hStrictPos) hExpGe)
  have hFinalS :
      S * (y * cubicSplit G (pushOut P inA) p q + x * cubicSplit G (pullIn P inA) p q) <
      S * ((x + y) * cubicSplit G inA p q) := by
    let LHS := S * (y * cubicSplit G (pushOut P inA) p q + x * cubicSplit G (pullIn P inA) p q)
    let RHS := S * ((x + y) * cubicSplit G inA p q)
    let Aterm := S * (p * sq V * ((x + y) * wXY + y * crossWeight G X W + x * crossWeight G U Y))
    let Bterm := S * (3 * q * V * x * y * (x + y)) +
                 S * (p * sq V * (y * crossWeight G U X + x * crossWeight G Y W))
    have hid' : LHS + Aterm = RHS + Bterm := by
      have hLhid : S * (y * cubicSplit G (pushOut P inA) p q + x * cubicSplit G (pullIn P inA) p q +
                        p * sq V * ((x + y) * wXY + y * crossWeight G X W + x * crossWeight G U Y)) =
                   LHS + Aterm := Nat.mul_add S _ _
      have hRhid : S * ((x + y) * cubicSplit G inA p q + 3 * q * V * x * y * (x + y) +
                        p * sq V * (y * crossWeight G U X + x * crossWeight G Y W)) =
                   RHS + Bterm := by
        rw [Nat.mul_add S, Nat.mul_add S, Nat.add_assoc]
      exact hLhid.symm.trans (hid.trans hRhid)
    have hlt : LHS + Aterm < RHS + Aterm := by rw [hid']; exact Nat.add_lt_add_left hStrict RHS
    exact Nat.lt_of_add_lt_add_right hlt
  exact or_lt_of_weighted_sum_lt (lt_of_mul_lt_l0 hFinalS)

-- THEOREM 3c: Sharp `mu > 4*gamma` Phase Boundary with explicit constructive beta* = 6*(1+gamma)/mu
theorem cubic_phase_boundary {μn μd gn gd : Nat}
    (hμd : 0 < μd) (hgd : 0 < gd)
    (hphase : 4 * gn * μd < μn * gd) :
    let pStar := 6 * (gd + gn) * μd
    let qStar := gd * μn
    (3 * qStar * μd * (gd + gn) + 2 * pStar * gn * μd < pStar * μn * gd) ∧
    (∀ {n : Nat} (G : WGraph n) (P : Fin n → Bool),
      0 < volMask G P →
      2 * volMask G P ≤ volTotal G →
      gd * cutWeight G P ≤ gn * crossWeight G P P →
      cubicSplit G P pStar qStar < cubicUnified G qStar) := by
  intro pStar qStar
  constructor
  · let F := 3 * (gd + gn) * μd
    have hFPos : 0 < F :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) (Nat.lt_of_lt_of_le hgd (Nat.le_add_right gd gn))) hμd
    have hL : 3 * qStar * μd * (gd + gn) + 2 * pStar * gn * μd = F * (μn * gd + 4 * gn * μd) := by
      have t1 : 3 * qStar * μd * (gd + gn) = F * (μn * gd) := by
        have hA : 3 * (gd * μn) * μd * (gd + gn) = evalMulKV [(0, 3), (3, gd), (4, μn), (2, μd), (1, gd + gn)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (3 * (gd + gn) * μd) * (μn * gd) = evalMulKV [(0, 3), (1, gd + gn), (2, μd), (4, μn), (3, gd)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      have t2 : 2 * pStar * gn * μd = F * (4 * gn * μd) := by
        have h6 : 6 = 3 * 2 := rfl
        have h4 : 4 = 2 * 2 := rfl
        have hA : 2 * (6 * (gd + gn) * μd) * gn * μd =
                  evalMulKV [(0, 2), (1, 3), (0, 2), (2, gd + gn), (3, μd), (4, gn), (3, μd)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one, h6]; repeat rw [mul_assoc0]
        have hB : (3 * (gd + gn) * μd) * (4 * gn * μd) =
                  evalMulKV [(1, 3), (2, gd + gn), (3, μd), (0, 2), (0, 2), (4, gn), (3, μd)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one, h4]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      rw [t1, t2, ← Nat.mul_add]
    have hR : pStar * μn * gd = F * (μn * gd + μn * gd) := by
      rw [← two_mul0 (μn * gd)]
      have h6 : 6 = 3 * 2 := rfl
      have hA : 6 * (gd + gn) * μd * μn * gd =
                evalMulKV [(0, 3), (1, 2), (2, gd + gn), (3, μd), (4, μn), (5, gd)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one, h6]; repeat rw [mul_assoc0]
      have hB : (3 * (gd + gn) * μd) * (2 * (μn * gd)) =
                evalMulKV [(0, 3), (2, gd + gn), (3, μd), (1, 2), (4, μn), (5, gd)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hphase (μn * gd)) hFPos
  · intro n G P haPos hhalf hLeak
    apply (cubic_lt_iff_rayleigh G P pStar qStar).mpr
    rw [quadL_cutVec, quadD_cutVec]
    let a := volSide G P true; let b := volSide G P false; let V := volTotal G
    have haEq : a = volMask G P := volSide_true_eq_mask G P
    have hV : a + b = V := volSide_add G P
    have haPos' : 0 < a := by rw [haEq]; exact haPos
    have hVPos : 0 < V := Nat.lt_of_lt_of_le haPos' (by rw [← hV]; exact Nat.le_add_right a b)
    have hVle2b : V ≤ 2 * b := by
      have h1 : 2 * a ≤ a + b := by rw [hV, haEq]; exact hhalf
      rw [two_mul0 a] at h1
      have hab : a ≤ b := le_of_add_le_l0 h1
      rw [← hV, two_mul0 b]; exact Nat.add_le_add_right hab b
    have hcutLe : (gd + gn) * cutWeight G P ≤ gn * a := by
      have hsp : crossWeight G P P + cutWeight G P = a := by rw [haEq]; exact crossWeight_split_right G P P
      rw [← hsp, add_mul0, Nat.mul_add]; exact Nat.add_le_add_right hLeak (gn * cutWeight G P)
    have hcore : 2 * pStar * cutWeight G P < 3 * qStar * a := by
      have h1 : 2 * pStar * cutWeight G P ≤ 12 * gn * μd * a := by
        have hL : 2 * pStar * cutWeight G P = (12 * μd) * ((gd + gn) * cutWeight G P) := by
          have h12 : 12 = 2 * 6 := rfl
          have hA : 2 * (6 * (gd + gn) * μd) * cutWeight G P =
                    evalMulKV [(0, 2), (1, 6), (2, gd + gn), (3, μd), (4, cutWeight G P)] := by
            dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
          have hB : (12 * μd) * ((gd + gn) * cutWeight G P) =
                    evalMulKV [(0, 2), (1, 6), (3, μd), (2, gd + gn), (4, cutWeight G P)] := by
            dsimp only [evalMulKV]; rw [Nat.mul_one, h12]; repeat rw [mul_assoc0]
          rw [hA, hB]; exact mul_perm rfl
        have hR : 12 * gn * μd * a = (12 * μd) * (gn * a) := by
          rw [mul_rcomm0 12 gn μd, mul_assoc0 (12 * μd) gn a]
        rw [hL, hR]; exact Nat.mul_le_mul_left (12 * μd) hcutLe
      have h2 : 12 * gn * μd * a < 3 * qStar * a := by
        have h12 : 12 * gn * μd = 3 * (4 * gn * μd) := by
          have h34 : 12 = 3 * 4 := rfl
          rw [h34, mul_assoc0 3 4 gn, mul_assoc0 3 (4 * gn) μd]
        have hR : 3 * qStar = 3 * (μn * gd) := by
          change 3 * (gd * μn) = 3 * (μn * gd); rw [Nat.mul_comm gd μn]
        rw [h12, hR]
        exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hphase (by decide : 0 < 3)) haPos'
      exact Nat.lt_of_le_of_lt h1 h2
    have hV2Pos : 0 < sq V := Nat.mul_pos hVPos hVPos
    have hstep1 : 2 * (pStar * (sq V * cutWeight G P)) < (3 * qStar * a) * sq V := by
      have hL : 2 * (pStar * (sq V * cutWeight G P)) = (2 * pStar * cutWeight G P) * sq V := by
        rw [Nat.mul_comm (sq V) (cutWeight G P), ← mul_assoc0 pStar (cutWeight G P),
            ← mul_assoc0 2 (pStar * cutWeight G P), ← mul_assoc0 2 pStar (cutWeight G P)]
      rw [hL]; exact Nat.mul_lt_mul_of_pos_right hcore hV2Pos
    have hstep2 : (3 * qStar * a) * sq V ≤ 2 * (3 * qStar * (a * b * V)) := by
      unfold sq
      have hL : (3 * qStar * a) * (V * V) = (3 * qStar * a * V) * V := (mul_assoc0 _ V V).symm
      have hR : 2 * (3 * qStar * (a * b * V)) = (3 * qStar * a * V) * (2 * b) := by
        have hA : 2 * (3 * qStar * (a * b * V)) = evalMulKV [(0, 2), (1, 3 * qStar), (2, a), (3, b), (4, V)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (3 * qStar * a * V) * (2 * b) = evalMulKV [(1, 3 * qStar), (2, a), (4, V), (0, 2), (3, b)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      rw [hL, hR]; exact Nat.mul_le_mul_left _ hVle2b
    exact lt_of_mul_lt_l0 (Nat.lt_of_lt_of_le hstep1 hstep2)

-- Constructive Un-Crossing Induction over an m-block partition
def AtomMask {n m : Nat} (blockOf : Fin n → Fin m) (r : Fin m) (i : Fin n) : Bool :=
  blockOf i == r

def RespectsBlock {n m : Nat} (blockOf : Fin n → Fin m) (r : Fin m) (inA : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, blockOf i = r → blockOf j = r → inA i = inA j

def AtomRespecting {n m : Nat} (blockOf : Fin n → Fin m) (inA : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, blockOf i = blockOf j → inA i = inA j

def isBlockSliced {n m : Nat} (blockOf : Fin n → Fin m) (inA : Fin n → Bool) (r : Fin m) : Bool :=
  decide (0 < sumFin n (fun i => cond ((blockOf i == r) && inA i) 1 0)) &&
  decide (0 < sumFin n (fun i => cond ((blockOf i == r) && !inA i) 1 0))

def countSliced {n m : Nat} (blockOf : Fin n → Fin m) (inA : Fin n → Bool) : Nat :=
  sumFin m (fun r => cond (isBlockSliced blockOf inA r) 1 0)

private theorem sumFin_pos_iff_exists {n : Nat} (p : Fin n → Bool) :
    0 < sumFin n (fun i => cond (p i) 1 0) ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    change 0 < cond (p ⟨0, Nat.zero_lt_succ k⟩) 1 0 + sumFin k (fun i => cond (p i.succ) 1 0) ↔ _
    cases h0 : p ⟨0, Nat.zero_lt_succ k⟩ with
    | true =>
      constructor
      · intro _; exact ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩
      · intro _; exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right 1 _)
    | false =>
      change 0 < 0 + sumFin k (fun i => cond (p i.succ) 1 0) ↔ _
      rw [Nat.zero_add]
      constructor
      · intro h; have ⟨i, hi⟩ := (ih (fun i => p i.succ)).mp h; exact ⟨i.succ, hi⟩
      · intro ⟨i, hi⟩
        revert hi
        refine finCases (motive := fun i => p i = true → _) ?_ ?_ i
        · intro hz; rw [h0] at hz; cases hz
        · intro i' hi'; exact (ih (fun j => p j.succ)).mpr ⟨i', hi'⟩

private theorem not_sliced_implies_respects {n m : Nat} (blockOf : Fin n → Fin m)
    (inA : Fin n → Bool) (r : Fin m) (hns : isBlockSliced blockOf inA r = false) :
    RespectsBlock blockOf r inA := by
  intro i j hi hj
  cases hAi : inA i with
  | true =>
    cases hAj : inA j with
    | true => rfl
    | false =>
      have ht := (sumFin_pos_iff_exists (fun k => (blockOf k == r) && inA k)).mpr
        ⟨i, by change ((blockOf i == r) && inA i) = true; rw [hi, fin_beq_refl r, hAi]; rfl⟩
      have hf := (sumFin_pos_iff_exists (fun k => (blockOf k == r) && !inA k)).mpr
        ⟨j, by change ((blockOf j == r) && !inA j) = true; rw [hj, fin_beq_refl r, hAj]; rfl⟩
      have htrue : isBlockSliced blockOf inA r = true := by
        unfold isBlockSliced; rw [decide_eq_true ht, decide_eq_true hf]; rfl
      rw [htrue] at hns; cases hns
  | false =>
    cases hAj : inA j with
    | false => rfl
    | true =>
      have ht := (sumFin_pos_iff_exists (fun k => (blockOf k == r) && inA k)).mpr
        ⟨j, by change ((blockOf j == r) && inA j) = true; rw [hj, fin_beq_refl r, hAj]; rfl⟩
      have hf := (sumFin_pos_iff_exists (fun k => (blockOf k == r) && !inA k)).mpr
        ⟨i, by change ((blockOf i == r) && !inA i) = true; rw [hi, fin_beq_refl r, hAi]; rfl⟩
      have htrue : isBlockSliced blockOf inA r = true := by
        unfold isBlockSliced; rw [decide_eq_true ht, decide_eq_true hf]; rfl
      rw [htrue] at hns; cases hns

private theorem countSliced_pushOut_lt {n m : Nat} (blockOf : Fin n → Fin m)
    (inA : Fin n → Bool) (r : Fin m) (hsl : isBlockSliced blockOf inA r = true) :
    countSliced blockOf (pushOut (AtomMask blockOf r) inA) < countSliced blockOf inA := by
  unfold countSliced
  apply sumFin_lt_of_le_and_lt _ r
  · have hfalse : isBlockSliced blockOf (pushOut (AtomMask blockOf r) inA) r = false := by
      unfold isBlockSliced
      have hz : sumFin n (fun i => cond ((blockOf i == r) && pushOut (AtomMask blockOf r) inA i) 1 0) = 0 := by
        apply Eq.trans _ (sumFin_zero n)
        apply sumFin_congr; intro i; unfold pushOut AtomMask
        cases (blockOf i == r) <;> cases inA i <;> rfl
      rw [hz]; rfl
    change cond (isBlockSliced blockOf (pushOut (AtomMask blockOf r) inA) r) 1 0 < cond (isBlockSliced blockOf inA r) 1 0
    rw [hfalse, hsl]; decide
  · intro s
    cases hrs : (s == r) with
    | true =>
      change cond (isBlockSliced blockOf (pushOut (AtomMask blockOf r) inA) s) 1 0 ≤ cond (isBlockSliced blockOf inA s) 1 0
      rw [(fin_beq_true_iff s r).mp hrs, hsl]
      cases isBlockSliced blockOf (pushOut (AtomMask blockOf r) inA) r <;> decide
    | false =>
      have hne : s ≠ r := fun h => by rw [h, fin_beq_refl] at hrs; cases hrs
      have hsame : isBlockSliced blockOf (pushOut (AtomMask blockOf r) inA) s =
                   isBlockSliced blockOf inA s := by
        unfold isBlockSliced
        have h1 : sumFin n (fun i => cond ((blockOf i == s) && pushOut (AtomMask blockOf r) inA i) 1 0) =
                  sumFin n (fun i => cond ((blockOf i == s) && inA i) 1 0) := by
          apply sumFin_congr; intro i
          cases his : (blockOf i == s) with
          | false => rfl
          | true =>
            have hbi := (fin_beq_true_iff (blockOf i) s).mp his
            have hir := fin_beq_false_of_ne (fun h => hne (hbi.symm.trans h))
            unfold pushOut AtomMask; rw [hir]; cases inA i <;> rfl
        have h2 : sumFin n (fun i => cond ((blockOf i == s) && !pushOut (AtomMask blockOf r) inA i) 1 0) =
                  sumFin n (fun i => cond ((blockOf i == s) && !inA i) 1 0) := by
          apply sumFin_congr; intro i
          cases his : (blockOf i == s) with
          | false => rfl
          | true =>
            have hbi := (fin_beq_true_iff (blockOf i) s).mp his
            have hir := fin_beq_false_of_ne (fun h => hne (hbi.symm.trans h))
            unfold pushOut AtomMask; rw [hir]; cases inA i <;> rfl
        rw [h1, h2]
      change cond (isBlockSliced blockOf (pushOut (AtomMask blockOf r) inA) s) 1 0 ≤ cond (isBlockSliced blockOf inA s) 1 0
      rw [hsame]; exact Nat.le_refl _

private theorem countSliced_pullIn_lt {n m : Nat} (blockOf : Fin n → Fin m)
    (inA : Fin n → Bool) (r : Fin m) (hsl : isBlockSliced blockOf inA r = true) :
    countSliced blockOf (pullIn (AtomMask blockOf r) inA) < countSliced blockOf inA := by
  unfold countSliced
  apply sumFin_lt_of_le_and_lt _ r
  · have hfalse : isBlockSliced blockOf (pullIn (AtomMask blockOf r) inA) r = false := by
      unfold isBlockSliced
      have hz : sumFin n (fun i => cond ((blockOf i == r) && !pullIn (AtomMask blockOf r) inA i) 1 0) = 0 := by
        apply Eq.trans _ (sumFin_zero n)
        apply sumFin_congr; intro i; unfold pullIn AtomMask
        cases (blockOf i == r) <;> cases inA i <;> rfl
      rw [hz]
      cases decide (0 < sumFin n (fun i => cond ((blockOf i == r) && pullIn (AtomMask blockOf r) inA i) 1 0)) <;> rfl
    change cond (isBlockSliced blockOf (pullIn (AtomMask blockOf r) inA) r) 1 0 < cond (isBlockSliced blockOf inA r) 1 0
    rw [hfalse, hsl]; decide
  · intro s
    cases hrs : (s == r) with
    | true =>
      change cond (isBlockSliced blockOf (pullIn (AtomMask blockOf r) inA) s) 1 0 ≤ cond (isBlockSliced blockOf inA s) 1 0
      rw [(fin_beq_true_iff s r).mp hrs, hsl]
      cases isBlockSliced blockOf (pullIn (AtomMask blockOf r) inA) r <;> decide
    | false =>
      have hne : s ≠ r := fun h => by rw [h, fin_beq_refl] at hrs; cases hrs
      have hsame : isBlockSliced blockOf (pullIn (AtomMask blockOf r) inA) s =
                   isBlockSliced blockOf inA s := by
        unfold isBlockSliced
        have h1 : sumFin n (fun i => cond ((blockOf i == s) && pullIn (AtomMask blockOf r) inA i) 1 0) =
                  sumFin n (fun i => cond ((blockOf i == s) && inA i) 1 0) := by
          apply sumFin_congr; intro i
          cases his : (blockOf i == s) with
          | false => rfl
          | true =>
            have hbi := (fin_beq_true_iff (blockOf i) s).mp his
            have hir := fin_beq_false_of_ne (fun h => hne (hbi.symm.trans h))
            unfold pullIn AtomMask; rw [hir]; cases inA i <;> rfl
        have h2 : sumFin n (fun i => cond ((blockOf i == s) && !pullIn (AtomMask blockOf r) inA i) 1 0) =
                  sumFin n (fun i => cond ((blockOf i == s) && !inA i) 1 0) := by
          apply sumFin_congr; intro i
          cases his : (blockOf i == s) with
          | false => rfl
          | true =>
            have hbi := (fin_beq_true_iff (blockOf i) s).mp his
            have hir := fin_beq_false_of_ne (fun h => hne (hbi.symm.trans h))
            unfold pullIn AtomMask; rw [hir]; cases inA i <;> rfl
        rw [h1, h2]
      change cond (isBlockSliced blockOf (pullIn (AtomMask blockOf r) inA) s) 1 0 ≤ cond (isBlockSliced blockOf inA s) 1 0
      rw [hsame]; exact Nat.le_refl _

private theorem uncross_fuel {n m : Nat} (G : WGraph n) (blockOf : Fin n → Fin m) (p q : Nat)
    (hUncross : ∀ (r : Fin m) (inA : Fin n → Bool),
      isBlockSliced blockOf inA r = true →
      cubicSplit G (pushOut (AtomMask blockOf r) inA) p q < cubicSplit G inA p q ∨
      cubicSplit G (pullIn (AtomMask blockOf r) inA) p q < cubicSplit G inA p q) :
    ∀ (fuel : Nat) (inA : Fin n → Bool), countSliced blockOf inA ≤ fuel →
      ∃ inA' : Fin n → Bool,
        AtomRespecting blockOf inA' ∧
        cubicSplit G inA' p q ≤ cubicSplit G inA p q ∧
        (0 < countSliced blockOf inA → cubicSplit G inA' p q < cubicSplit G inA p q)
  | 0, inA, hle => by
    have hz : countSliced blockOf inA = 0 := eq_zero_of_le_zero0 hle
    refine ⟨inA, ?_, Nat.le_refl _, fun hpos => by rw [hz] at hpos; cases hpos⟩
    intro i j hij
    have hns : isBlockSliced blockOf inA (blockOf i) = false := by
      cases hs : isBlockSliced blockOf inA (blockOf i) with
      | false => rfl
      | true =>
        have h1 : 1 ≤ countSliced blockOf inA := by
          have hle1 := sumFin_le_of_single (blockOf i) (fun r => cond (isBlockSliced blockOf inA r) 1 0)
          change cond (isBlockSliced blockOf inA (blockOf i)) 1 0 ≤ countSliced blockOf inA at hle1
          rw [hs] at hle1; exact hle1
        rw [hz] at h1; cases h1
    exact not_sliced_implies_respects blockOf inA (blockOf i) hns i j rfl hij.symm
  | fuel + 1, inA, hle => by
    cases exists_or_forall_not (isBlockSliced blockOf inA) with
    | inr hnone =>
      have hz : countSliced blockOf inA = 0 := by
        unfold countSliced
        apply Eq.trans _ (sumFin_zero m)
        apply sumFin_congr; intro r; rw [hnone r]; rfl
      refine ⟨inA, ?_, Nat.le_refl _, fun hpos => by rw [hz] at hpos; cases hpos⟩
      intro i j hij
      exact not_sliced_implies_respects blockOf inA (blockOf i) (hnone (blockOf i)) i j rfl hij.symm
    | inl hsliced =>
      have ⟨r, hr⟩ := hsliced
      cases hUncross r inA hr with
      | inl h1 =>
        have hlt := countSliced_pushOut_lt blockOf inA r hr
        have hle' : countSliced blockOf (pushOut (AtomMask blockOf r) inA) ≤ fuel :=
          Nat.le_of_succ_le_succ (Nat.lt_of_lt_of_le hlt hle)
        have ⟨inA', hresp, hleE, _⟩ := uncross_fuel G blockOf p q hUncross fuel _ hle'
        exact ⟨inA', hresp, Nat.le_trans hleE (Nat.le_of_lt h1), fun _ => Nat.lt_of_le_of_lt hleE h1⟩
      | inr h2 =>
        have hlt := countSliced_pullIn_lt blockOf inA r hr
        have hle' : countSliced blockOf (pullIn (AtomMask blockOf r) inA) ≤ fuel :=
          Nat.le_of_succ_le_succ (Nat.lt_of_lt_of_le hlt hle)
        have ⟨inA', hresp, hleE, _⟩ := uncross_fuel G blockOf p q hUncross fuel _ hle'
        exact ⟨inA', hresp, Nat.le_trans hleE (Nat.le_of_lt h2), fun _ => Nat.lt_of_le_of_lt hleE h2⟩

-- THEOREM 3d: Constructive Global Atom-Respecting Projection
theorem uncross_all_atoms {n m : Nat} (G : WGraph n) (blockOf : Fin n → Fin m) (p q : Nat)
    (hUncross : ∀ (r : Fin m) (inA : Fin n → Bool),
      isBlockSliced blockOf inA r = true →
      cubicSplit G (pushOut (AtomMask blockOf r) inA) p q < cubicSplit G inA p q ∨
      cubicSplit G (pullIn (AtomMask blockOf r) inA) p q < cubicSplit G inA p q)
    (inA : Fin n → Bool) :
    ∃ inA' : Fin n → Bool,
      AtomRespecting blockOf inA' ∧
      cubicSplit G inA' p q ≤ cubicSplit G inA p q ∧
      (0 < countSliced blockOf inA → cubicSplit G inA' p q < cubicSplit G inA p q) :=
  uncross_fuel G blockOf p q hUncross (countSliced blockOf inA) inA (Nat.le_refl _)

theorem atom_stable_and_uncrossing_implies_prime {n m : Nat} (G : WGraph n)
    (blockOf : Fin n → Fin m) (p q : Nat) (hq : 0 < q)
    (hUncross : ∀ (r : Fin m) (inA : Fin n → Bool),
      isBlockSliced blockOf inA r = true →
      cubicSplit G (pushOut (AtomMask blockOf r) inA) p q < cubicSplit G inA p q ∨
      cubicSplit G (pullIn (AtomMask blockOf r) inA) p q < cubicSplit G inA p q)
    (hStable : ∀ inA' : Fin n → Bool, AtomRespecting blockOf inA' →
      cubicUnified G q ≤ cubicSplit G inA' p q) :
    IsBetaPrime G p q := by
  refine ⟨hq, fun inA _ => ?_⟩
  have ⟨inA', hresp, hle, _⟩ := uncross_all_atoms G blockOf p q hUncross inA
  exact Nat.le_trans (hStable inA' hresp) hle

-- ----------------------------------------------------------------------------
-- ACT IV: Sharp Counterexample (C_4 Non-Unique Prime Factorization at beta = 2)
-- ----------------------------------------------------------------------------

def cycle4 : WGraph 4 where
  w i j :=
    cond ((Nat.beq i.1 0 && Nat.beq j.1 1) || (Nat.beq i.1 1 && Nat.beq j.1 0) ||
          (Nat.beq i.1 1 && Nat.beq j.1 2) || (Nat.beq i.1 2 && Nat.beq j.1 1) ||
          (Nat.beq i.1 2 && Nat.beq j.1 3) || (Nat.beq i.1 3 && Nat.beq j.1 2) ||
          (Nat.beq i.1 3 && Nat.beq j.1 0) || (Nat.beq i.1 0 && Nat.beq j.1 3)) 1 0
  symm i j := by revert i j; decide
  loopless i := by revert i; decide

def cut4 (b0 b1 b2 b3 : Bool) (i : Fin 4) : Bool :=
  match i.1 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3

def cut2 (b0 b1 : Bool) (i : Fin 2) : Bool :=
  match i.1 with | 0 => b0 | _ => b1

def c4Cut01 : Fin 4 → Bool := cut4 true true false false   -- {0, 1} | {2, 3}
def c4Cut03 : Fin 4 → Bool := cut4 true false false true   -- {0, 3} | {1, 2}

private theorem cut4_ext (inA : Fin 4 → Bool) (i : Fin 4) :
    inA i = cut4 (inA ⟨0, by decide⟩) (inA ⟨1, by decide⟩) (inA ⟨2, by decide⟩) (inA ⟨3, by decide⟩) i := by
  let b0 := inA ⟨0, by decide⟩; let b1 := inA ⟨1, by decide⟩
  let b2 := inA ⟨2, by decide⟩; let b3 := inA ⟨3, by decide⟩
  refine finCases (motive := fun k : Fin 4 => inA k = cut4 b0 b1 b2 b3 k) rfl
    (finCases (motive := fun k : Fin 3 => inA k.succ = cut4 b0 b1 b2 b3 k.succ) rfl
      (finCases (motive := fun k : Fin 2 => inA k.succ.succ = cut4 b0 b1 b2 b3 k.succ.succ) rfl
        (finCases (motive := fun k : Fin 1 => inA k.succ.succ.succ = cut4 b0 b1 b2 b3 k.succ.succ.succ) rfl
          (fun k => Fin.elim0 k)))) i

private theorem cut2_ext (inA : Fin 2 → Bool) (i : Fin 2) :
    inA i = cut2 (inA ⟨0, by decide⟩) (inA ⟨1, by decide⟩) i := by
  let b0 := inA ⟨0, by decide⟩; let b1 := inA ⟨1, by decide⟩
  refine finCases (motive := fun k : Fin 2 => inA k = cut2 b0 b1 k) rfl
    (finCases (motive := fun k : Fin 1 => inA k.succ = cut2 b0 b1 k.succ) rfl
      (fun k => Fin.elim0 k)) i

private theorem cubicSplit_congr_cut {n : Nat} (G : WGraph n) {f g : Fin n → Bool}
    (h : ∀ i, f i = g i) (p q : Nat) :
    cubicSplit G f p q = cubicSplit G g p q := by
  unfold cubicSplit volSide cutWeight crossWeight
  have hT : sumFin n (fun i => cond (f i == true) (deg G i) 0) =
            sumFin n (fun i => cond (g i == true) (deg G i) 0) := sumFin_congr (fun i => by rw [h i])
  have hF : sumFin n (fun i => cond (f i == false) (deg G i) 0) =
            sumFin n (fun i => cond (g i == false) (deg G i) 0) := sumFin_congr (fun i => by rw [h i])
  have hC : sumFin n (fun i => cond (f i) (sumFin n (fun j => cond (!f j) (G.w i j) 0)) 0) =
            sumFin n (fun i => cond (g i) (sumFin n (fun j => cond (!g j) (G.w i j) 0)) 0) :=
    sumFin_congr (fun i => by
      rw [h i]; cases g i with
      | false => rfl
      | true => exact sumFin_congr (fun j => by rw [h j]))
  rw [hT, hF, hC]

-- THEOREM 4: Exhaustive kernel-checked C_4 non-unique prime factorization at beta = 2
theorem c4_non_unique_prime_factorization :
    cubicSplit cycle4 c4Cut01 2 1 < cubicUnified cycle4 1 ∧
    cubicSplit cycle4 c4Cut03 2 1 = cubicSplit cycle4 c4Cut01 2 1 ∧
    (∀ inA : Fin 4 → Bool, cubicSplit cycle4 c4Cut01 2 1 ≤ cubicSplit cycle4 inA 2 1) ∧
    (c4Cut01 ⟨0, by decide⟩ = true ∧ c4Cut01 ⟨1, by decide⟩ = true ∧ c4Cut01 ⟨3, by decide⟩ = false ∧
     c4Cut03 ⟨0, by decide⟩ = true ∧ c4Cut03 ⟨1, by decide⟩ = false ∧ c4Cut03 ⟨3, by decide⟩ = true) ∧
    (∀ inA : Fin 2 → Bool, IsNontrivial inA →
      cubicUnified (completeGraph 2) 1 < cubicSplit (completeGraph 2) inA 2 1) := by
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · intro inA
    rw [cubicSplit_congr_cut cycle4 (cut4_ext inA) 2 1]
    have hall : ∀ b0 b1 b2 b3 : Bool, cubicSplit cycle4 c4Cut01 2 1 ≤ cubicSplit cycle4 (cut4 b0 b1 b2 b3) 2 1 := by
      intro b0 b1 b2 b3
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    exact hall (inA ⟨0, by decide⟩) (inA ⟨1, by decide⟩) (inA ⟨2, by decide⟩) (inA ⟨3, by decide⟩)
  · intro inA hnt
    rw [cubicSplit_congr_cut (completeGraph 2) (cut2_ext inA) 2 1]
    cases h0 : inA ⟨0, by decide⟩ with
    | false =>
      cases h1 : inA ⟨1, by decide⟩ with
      | true => decide
      | false =>
        have ⟨i, hi⟩ := hnt.1
        revert hi
        refine finCases (motive := fun i => inA i = true → _) ?_ (finCases ?_ (fun k => Fin.elim0 k)) i
        · intro ht; rw [h0] at ht; cases ht
        · intro ht; change inA ⟨1, by decide⟩ = true at ht; rw [h1] at ht; cases ht
    | true =>
      cases h1 : inA ⟨1, by decide⟩ with
      | false => decide
      | true =>
        have ⟨j, hj⟩ := hnt.2
        revert hj
        refine finCases (motive := fun j => inA j = false → _) ?_ (finCases ?_ (fun k => Fin.elim0 k)) j
        · intro hf; rw [h0] at hf; cases hf
        · intro hf; change inA ⟨1, by decide⟩ = false at hf; rw [h1] at hf; cases hf

-- ----------------------------------------------------------------------------
-- ACT V: Quotient Renormalization & Two-Scale Quasi-Prime Hierarchy
-- ----------------------------------------------------------------------------

structure QuotientCoupled {n m : Nat} (G : WGraph n) (H : WGraph m)
    (blockOf : Fin n → Fin m) (gn gd c : Nat) where
  hgd : 0 < gd
  hgn : 0 < gn
  hc : 0 < c
  vol_block : ∀ r : Fin m, volMask G (AtomMask blockOf r) = c * (gd + gn) * deg H r
  cut_lift : ∀ S : Fin m → Bool,
    cutWeight G (fun i => S (blockOf i)) = c * gn * cutWeight H S

private theorem volSide_lift {n m : Nat} {G : WGraph n} {H : WGraph m}
    {blockOf : Fin n → Fin m} {gn gd c : Nat}
    (qc : QuotientCoupled G H blockOf gn gd c) (S : Fin m → Bool) (side : Bool) :
    volSide G (fun i => S (blockOf i)) side = c * (gd + gn) * volSide H S side := by
  unfold volSide
  have h1 : sumFin n (fun i => cond (S (blockOf i) == side) (deg G i) 0) =
            sumFin n (fun i => sumFin m (fun r => cond ((blockOf i == r) && (S r == side)) (deg G i) 0)) := by
    apply sumFin_congr; intro i
    have hs := sumFin_single (blockOf i) (fun r => cond (S r == side) (deg G i) 0)
    rw [← hs]
    apply sumFin_congr; intro r
    cases hbr : (blockOf i == r) with
    | true => rw [(fin_beq_true_iff (blockOf i) r).mp hbr, fin_beq_refl r]; cases (S r == side) <;> rfl
    | false =>
      have hne : r ≠ blockOf i := fun h => by rw [h, fin_beq_refl] at hbr; cases hbr
      rw [fin_beq_false_of_ne hne]; rfl
  rw [h1, sumFin_swap]
  have h2 : sumFin m (fun r => sumFin n (fun i => cond ((blockOf i == r) && (S r == side)) (deg G i) 0)) =
            sumFin m (fun r => cond (S r == side) (volMask G (AtomMask blockOf r)) 0) := by
    apply sumFin_congr; intro r
    cases (S r == side) with
    | false =>
      apply Eq.trans _ (sumFin_zero n)
      apply sumFin_congr; intro i; cases (blockOf i == r) <;> rfl
    | true =>
      unfold volMask AtomMask
      apply sumFin_congr; intro i; cases (blockOf i == r) <;> rfl
  rw [h2, ← sumFin_mul_left]
  apply sumFin_congr; intro r
  cases (S r == side) with
  | false => exact (Nat.mul_zero _).symm
  | true => exact qc.vol_block r

private theorem volTotal_lift {n m : Nat} {G : WGraph n} {H : WGraph m}
    {blockOf : Fin n → Fin m} {gn gd c : Nat}
    (qc : QuotientCoupled G H blockOf gn gd c) :
    volTotal G = c * (gd + gn) * volTotal H := by
  have hS := volSide_add G (fun i => (fun _ => true) (blockOf i))
  rw [volSide_lift qc (fun _ => true) true, volSide_lift qc (fun _ => true) false, ← Nat.mul_add] at hS
  rw [volSide_add H (fun _ => true)] at hS
  exact hS.symm

-- THEOREM 5a: Exact Quotient Rayleigh Renormalization Law
--   R_G(f_{lift S}) = (gamma / (1 + gamma)) * R_H(f_S)
theorem quotient_rayleigh_renormalization {n m : Nat} {G : WGraph n} {H : WGraph m}
    {blockOf : Fin n → Fin m} {gn gd c : Nat}
    (qc : QuotientCoupled G H blockOf gn gd c) (S : Fin m → Bool) :
    let liftS := fun i => S (blockOf i)
    (gd + gn) * quadL G (cutVec G liftS) * quadD H (cutVec H S) =
    gn * quadL H (cutVec H S) * quadD G (cutVec G liftS) := by
  intro liftS
  rw [quadL_cutVec, quadL_cutVec, quadD_cutVec, quadD_cutVec]
  rw [volSide_lift qc S true, volSide_lift qc S false, volTotal_lift qc, qc.cut_lift S]
  unfold sq
  let K := c * (gd + gn); let a := volSide H S true; let b := volSide H S false
  let V := volTotal H; let C := cutWeight H S
  change (gd + gn) * (K * V * (K * V) * (c * gn * C)) * (a * b * V) =
         gn * (V * V * C) * (K * a * (K * b) * (K * V))
  have hL : (gd + gn) * (K * V * (K * V) * (c * gn * C)) * (a * b * V) =
            evalMulKV [(0, gd + gn), (1, K), (2, V), (1, K), (2, V), (3, c), (4, gn), (5, C), (6, a), (7, b), (2, V)] := by
    dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
  have hR : gn * (V * V * C) * (K * a * (K * b) * (K * V)) =
            evalMulKV [(4, gn), (2, V), (2, V), (5, C), (1, K), (6, a), (1, K), (7, b), (1, K), (2, V)] := by
    dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
  have hKeq : evalMulKV [(0, gd + gn), (1, K), (2, V), (1, K), (2, V), (3, c), (4, gn), (5, C), (6, a), (7, b), (2, V)] =
              evalMulKV [(1, K), (1, K), (1, K), (4, gn), (2, V), (2, V), (2, V), (5, C), (6, a), (7, b)] := by
    have hperm := mul_perm (xs := [(0, gd + gn), (1, K), (2, V), (1, K), (2, V), (3, c), (4, gn), (5, C), (6, a), (7, b), (2, V)])
                           (ys := [(3, c), (0, gd + gn), (1, K), (1, K), (4, gn), (2, V), (2, V), (2, V), (5, C), (6, a), (7, b)]) rfl
    rw [hperm]; dsimp only [evalMulKV]; rw [← mul_assoc0 c (gd + gn)]
  rw [hL, hKeq, hR]; exact mul_perm rfl

private theorem atomRespecting_eq_lift {n m : Nat} {blockOf : Fin n → Fin m}
    {inA : Fin n → Bool} (hresp : AtomRespecting blockOf inA) :
    ∃ S : Fin m → Bool, ∀ i : Fin n, inA i = S (blockOf i) := by
  let S : Fin m → Bool := fun r =>
    decide (0 < sumFin n (fun i => cond ((blockOf i == r) && inA i) 1 0))
  refine ⟨S, fun i => ?_⟩
  cases hAi : inA i with
  | true =>
    have hpos := (sumFin_pos_iff_exists (fun k => (blockOf k == blockOf i) && inA k)).mpr
      ⟨i, by change ((blockOf i == blockOf i) && inA i) = true; rw [fin_beq_refl, hAi]; rfl⟩
    exact (decide_eq_true hpos).symm
  | false =>
    have hzero : sumFin n (fun k => cond ((blockOf k == blockOf i) && inA k) 1 0) = 0 := by
      apply Eq.trans _ (sumFin_zero n)
      apply sumFin_congr; intro k
      cases hbk : (blockOf k == blockOf i) with
      | false => rfl
      | true => rw [(hresp k i ((fin_beq_true_iff _ _).mp hbk)).trans hAi]; rfl
    show false = decide (0 < sumFin n (fun k => cond ((blockOf k == blockOf i) && inA k) 1 0))
    rw [hzero]; rfl

private theorem exists_true_of_sumFin_cond_pos {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat)
    (h : 0 < sumFin n (fun i => cond (p i) (f i) 0)) : ∃ i : Fin n, p i = true := by
  induction n with
  | zero => cases h
  | succ k ih =>
    change 0 < cond (p ⟨0, Nat.zero_lt_succ k⟩) (f ⟨0, Nat.zero_lt_succ k⟩) 0 +
               sumFin k (fun i => cond (p i.succ) (f i.succ) 0) at h
    cases h0 : p ⟨0, Nat.zero_lt_succ k⟩ with
    | true => exact ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩
    | false =>
      rw [h0] at h
      change 0 < 0 + sumFin k (fun i => cond (p i.succ) (f i.succ) 0) at h
      rw [Nat.zero_add] at h
      have ⟨i, hi⟩ := ih (fun i => p i.succ) (fun i => f i.succ) h
      exact ⟨i.succ, hi⟩

-- THEOREM 5b: Two-Scale Quasi-Prime Existence on Actual Weighted Graphs
theorem quasiprime_two_scale_existence {n m : Nat} (G : WGraph n) (H : WGraph m)
    (blockOf : Fin n → Fin m) {gn gd c μn μd hn hd : Nat}
    (qc : QuotientCoupled G H blockOf gn gd c)
    (hμd : 0 < μd) (hhn : 0 < hn) (hhd : 0 < hd)
    (hPhase : 4 * gn * μd < μn * gd)
    (hMuHLe2 : hn ≤ 2 * hd)
    (hHgap : ∀ S : Fin m → Bool, hn * quadD H (cutVec H S) ≤ hd * quadL H (cutVec H S))
    (hBlockUncross : ∀ (p q : Nat),
      3 * q * μd * (gd + gn) + 2 * p * gn * μd < p * μn * gd →
      ∀ (r : Fin m) (inA : Fin n → Bool),
        isBlockSliced blockOf inA r = true →
        cubicSplit G (pushOut (AtomMask blockOf r) inA) p q < cubicSplit G inA p q ∨
        cubicSplit G (pullIn (AtomMask blockOf r) inA) p q < cubicSplit G inA p q)
    (r0 : Fin m) (hr0Pos : 0 < volMask G (AtomMask blockOf r0))
    (hr0Half : 2 * volMask G (AtomMask blockOf r0) ≤ volTotal G)
    (hr0Leak : gd * cutWeight G (AtomMask blockOf r0) ≤
               gn * crossWeight G (AtomMask blockOf r0) (AtomMask blockOf r0)) :
    let p1 := 6 * (gd + gn) * μd
    let q1 := gd * μn
    let p2 := 3 * (gd + gn) * hd
    let q2 := gn * hn
    (0 < q1 ∧ 0 < q2) ∧
    (p1 * q2 < p2 * q1) ∧
    (¬ IsBetaPrime G p1 q1) ∧
    (cubicSplit G (AtomMask blockOf r0) p1 q1 < cubicUnified G q1) ∧
    (∀ inA : Fin n → Bool, ∃ inA' : Fin n → Bool,
      AtomRespecting blockOf inA' ∧
      cubicSplit G inA' p1 q1 ≤ cubicSplit G inA p1 q1 ∧
      (0 < countSliced blockOf inA → cubicSplit G inA' p1 q1 < cubicSplit G inA p1 q1)) ∧
    IsBetaPrime G p2 q2 := by
  intro p1 q1 p2 q2
  have hPB := cubic_phase_boundary hμd qc.hgd hPhase
  have hScale : p1 * q2 < p2 * q1 := by
    have hFPos : 0 < 3 * (gd + gn) :=
      Nat.mul_pos (by decide : 0 < 3) (Nat.lt_of_lt_of_le qc.hgd (Nat.le_add_right gd gn))
    have h1 : 2 * μd * gn * hn ≤ 4 * gn * μd * hd := by
      have hL : 2 * μd * gn * hn = (2 * gn * μd) * hn := by rw [mul_rcomm0 2 μd gn]
      have hR : 4 * gn * μd * hd = (2 * gn * μd) * (2 * hd) := by
        have h4 : 4 = 2 * 2 := rfl
        have hA : 4 * gn * μd * hd = evalMulKV [(0, 2), (0, 2), (1, gn), (2, μd), (3, hd)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one, h4]; repeat rw [mul_assoc0]
        have hB : (2 * gn * μd) * (2 * hd) = evalMulKV [(0, 2), (1, gn), (2, μd), (0, 2), (3, hd)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      rw [hL, hR]; exact Nat.mul_le_mul_left (2 * gn * μd) hMuHLe2
    have h3 : 2 * μd * gn * hn < μn * gd * hd :=
      Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hPhase hhd)
    have hL : p1 * q2 = (3 * (gd + gn)) * (2 * μd * gn * hn) := by
      have h6 : 6 = 3 * 2 := rfl
      have hA : 6 * (gd + gn) * μd * (gn * hn) =
                evalMulKV [(0, 3), (1, 2), (2, gd + gn), (3, μd), (4, gn), (5, hn)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one, h6]; repeat rw [mul_assoc0]
      have hB : (3 * (gd + gn)) * (2 * μd * gn * hn) =
                evalMulKV [(0, 3), (2, gd + gn), (1, 2), (3, μd), (4, gn), (5, hn)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    have hR : p2 * q1 = (3 * (gd + gn)) * (μn * gd * hd) := by
      have hA : 3 * (gd + gn) * hd * (gd * μn) =
                evalMulKV [(0, 3 * (gd + gn)), (1, hd), (2, gd), (3, μn)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (3 * (gd + gn)) * (μn * gd * hd) =
                evalMulKV [(0, 3 * (gd + gn)), (3, μn), (2, gd), (1, hd)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    rw [hL, hR]; exact Nat.mul_lt_mul_of_pos_left h3 hFPos
  have hThresh2 : 3 * q2 * μd * (gd + gn) + 2 * p2 * gn * μd < p2 * μn * gd := by
    have h1 : 3 * q2 * μd * (gd + gn) * p1 < 3 * q1 * μd * (gd + gn) * p2 := by
      have hPos : 0 < 3 * μd * (gd + gn) :=
        Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) hμd) (Nat.lt_of_lt_of_le qc.hgd (Nat.le_add_right gd gn))
      have hL : 3 * q2 * μd * (gd + gn) * p1 = (3 * μd * (gd + gn)) * (p1 * q2) := by
        have hA : 3 * q2 * μd * (gd + gn) * p1 = evalMulKV [(0, 3), (1, q2), (2, μd), (3, gd + gn), (4, p1)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (3 * μd * (gd + gn)) * (p1 * q2) = evalMulKV [(0, 3), (2, μd), (3, gd + gn), (4, p1), (1, q2)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      have hR : 3 * q1 * μd * (gd + gn) * p2 = (3 * μd * (gd + gn)) * (p2 * q1) := by
        have hA : 3 * q1 * μd * (gd + gn) * p2 = evalMulKV [(0, 3), (1, q1), (2, μd), (3, gd + gn), (4, p2)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (3 * μd * (gd + gn)) * (p2 * q1) = evalMulKV [(0, 3), (2, μd), (3, gd + gn), (4, p2), (1, q1)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      rw [hL, hR]; exact Nat.mul_lt_mul_of_pos_left hScale hPos
    have hp2Pos : 0 < p2 :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) (Nat.lt_of_lt_of_le qc.hgd (Nat.le_add_right gd gn))) hhd
    have h2 := Nat.mul_lt_mul_of_pos_right hPB.1 hp2Pos
    have h3 : (3 * q2 * μd * (gd + gn) + 2 * p2 * gn * μd) * p1 < (p2 * μn * gd) * p1 := by
      rw [add_mul0]
      have heq : 2 * p2 * gn * μd * p1 = 2 * p1 * gn * μd * p2 := by
        have hA : 2 * p2 * gn * μd * p1 = evalMulKV [(0, 2), (1, p2), (2, gn), (3, μd), (4, p1)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : 2 * p1 * gn * μd * p2 = evalMulKV [(0, 2), (4, p1), (2, gn), (3, μd), (1, p2)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      have hmid : 3 * q2 * μd * (gd + gn) * p1 + 2 * p2 * gn * μd * p1 <
                  (3 * q1 * μd * (gd + gn) + 2 * p1 * gn * μd) * p2 := by
        rw [add_mul0, heq]; exact Nat.add_lt_add_right h1 _
      have hrhs : (p1 * μn * gd) * p2 = (p2 * μn * gd) * p1 := by
        have hA : (p1 * μn * gd) * p2 = evalMulKV [(0, p1), (1, μn), (2, gd), (3, p2)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (p2 * μn * gd) * p1 = evalMulKV [(3, p2), (1, μn), (2, gd), (0, p1)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      exact Nat.lt_trans hmid (by rw [← hrhs]; exact h2)
    exact lt_of_mul_lt_r0 h3
  have hq1Pos : 0 < q1 := by
    change 0 < gd * μn
    rw [Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hPhase
  have hq2Pos : 0 < q2 := Nat.mul_pos qc.hgn hhn
  have hSplit1 : cubicSplit G (AtomMask blockOf r0) p1 q1 < cubicUnified G q1 :=
    hPB.2 G (AtomMask blockOf r0) hr0Pos hr0Half hr0Leak
  have hNotPrime1 : ¬ IsBetaPrime G p1 q1 := by
    intro ⟨_, hpr⟩
    have hnt : IsNontrivial (AtomMask blockOf r0) := by
      constructor
      · exact exists_true_of_sumFin_cond_pos (AtomMask blockOf r0) (deg G) hr0Pos
      · have hcompPos : 0 < volMask G (fun i => !(AtomMask blockOf r0 i)) := by
          have htot : volMask G (AtomMask blockOf r0) + volMask G (fun i => !(AtomMask blockOf r0 i)) = volTotal G :=
            sumFin_split_bool (AtomMask blockOf r0) (deg G)
          rw [two_mul0, ← htot] at hr0Half
          exact Nat.lt_of_lt_of_le hr0Pos (le_of_add_le_l0 hr0Half)
        have ⟨j, hj⟩ := exists_true_of_sumFin_cond_pos (fun i => !(AtomMask blockOf r0 i)) (deg G) hcompPos
        refine ⟨j, ?_⟩
        cases hbj : AtomMask blockOf r0 j with
        | false => rfl
        | true => rw [hbj] at hj; cases hj
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hpr _ hnt) hSplit1)
  refine ⟨⟨hq1Pos, hq2Pos⟩, hScale, hNotPrime1, hSplit1,
          uncross_all_atoms G blockOf p1 q1 (hBlockUncross p1 q1 hPB.1), ?_⟩
  apply atom_stable_and_uncrossing_implies_prime G blockOf p2 q2 hq2Pos (hBlockUncross p2 q2 hThresh2)
  intro inA' hresp
  have ⟨S, hS⟩ := atomRespecting_eq_lift hresp
  rw [cubicSplit_congr_cut G hS p2 q2]
  apply (cubic_ge_iff_rayleigh G (fun i => S (blockOf i)) p2 q2).mpr
  cases hDH : quadD H (cutVec H S) with
  | zero =>
    have hDG0 : quadD G (cutVec G (fun i => S (blockOf i))) = 0 := by
      rw [quadD_cutVec, volSide_lift qc S true, volSide_lift qc S false, volTotal_lift qc]
      rw [quadD_cutVec] at hDH
      let K := c * (gd + gn)
      change K * volSide H S true * (K * volSide H S false) * (K * volTotal H) = 0
      have hfact : K * volSide H S true * (K * volSide H S false) * (K * volTotal H) =
                   (K * K * K) * (volSide H S true * volSide H S false * volTotal H) := by
        have hA : K * volSide H S true * (K * volSide H S false) * (K * volTotal H) =
                  evalMulKV [(0, K), (1, volSide H S true), (0, K), (2, volSide H S false), (0, K), (3, volTotal H)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (K * K * K) * (volSide H S true * volSide H S false * volTotal H) =
                  evalMulKV [(0, K), (0, K), (0, K), (1, volSide H S true), (2, volSide H S false), (3, volTotal H)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      rw [hfact, hDH, Nat.mul_zero]
    rw [hDG0, Nat.mul_zero]; exact Nat.zero_le _
  | succ dH =>
    have hDHPos : 0 < quadD H (cutVec H S) := by rw [hDH]; exact Nat.zero_lt_succ dH
    apply le_of_mul_le_r0 hDHPos
    have hRen := quotient_rayleigh_renormalization qc S
    have hGap := hHgap S
    let DG := quadD G (cutVec G (fun i => S (blockOf i)))
    let LG := quadL G (cutVec G (fun i => S (blockOf i)))
    let DH := quadD H (cutVec H S)
    let LH := quadL H (cutVec H S)
    have hL : 3 * q2 * DG * DH = (3 * gn * DG) * (hn * DH) := by
      have hA : 3 * (gn * hn) * DG * DH = evalMulKV [(0, 3), (1, gn), (2, hn), (3, DG), (4, DH)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (3 * gn * DG) * (hn * DH) = evalMulKV [(0, 3), (1, gn), (3, DG), (2, hn), (4, DH)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    have hM : (3 * gn * DG) * (hd * LH) = (3 * hd) * (gn * LH * DG) := by
      have hA : (3 * gn * DG) * (hd * LH) = evalMulKV [(0, 3), (1, gn), (2, DG), (3, hd), (4, LH)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (3 * hd) * (gn * LH * DG) = evalMulKV [(0, 3), (3, hd), (1, gn), (4, LH), (2, DG)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    have hR : (3 * hd) * ((gd + gn) * LG * DH) = p2 * LG * DH := by
      have hA : (3 * hd) * ((gd + gn) * LG * DH) = evalMulKV [(0, 3), (1, hd), (2, gd + gn), (3, LG), (4, DH)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : 3 * (gd + gn) * hd * LG * DH = evalMulKV [(0, 3), (2, gd + gn), (1, hd), (3, LG), (4, DH)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    change 3 * q2 * DG * DH ≤ p2 * LG * DH
    have hRen' : (gd + gn) * LG * DH = gn * LH * DG := hRen
    rw [hL, ← hR, hRen', ← hM]
    exact Nat.mul_le_mul_left _ hGap

-- Concrete non-vacuous witness instantiating Acts III and V end-to-end:
-- Two K_3 atoms ({0,1,2} and {3,4,5}) with internal edge weight 2 and 1-to-1
-- cross edges of weight 1, quotient H = K_2, mu_in = 3/2, gamma = 1/4:
--   4*gamma = 1 < 3/2 = mu_in,
--   fine scale beta_1 = 60/12 = 5 (strictly composite; every sliced cut un-crosses),
--   coarse scale beta_2 = 15/2 (globally beta_2-prime).
def twoK3Coupled : WGraph 6 where
  w i j :=
    cond (i == j) 0
      (cond ((Nat.blt i.1 3 && Nat.blt j.1 3) || (!Nat.blt i.1 3 && !Nat.blt j.1 3)) 2
        (cond (Nat.beq (i.1 + 3) j.1 || Nat.beq (j.1 + 3) i.1) 1 0))
  symm i j := by revert i j; decide
  loopless i := by revert i; decide

def twoK3Block (i : Fin 6) : Fin 2 :=
  cond (Nat.blt i.1 3) ⟨0, by decide⟩ ⟨1, by decide⟩

private def cut6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) : Bool :=
  match i.1 with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5

private theorem crossWeight_congr {n : Nat} (G : WGraph n) {m1 m1' m2 m2' : Fin n → Bool}
    (h1 : ∀ i, m1 i = m1' i) (h2 : ∀ j, m2 j = m2' j) :
    crossWeight G m1 m2 = crossWeight G m1' m2' := by
  unfold crossWeight
  apply sumFin_congr; intro i
  rw [h1 i]
  cases m1' i with
  | false => rfl
  | true => exact sumFin_congr (fun j => by rw [h2 j])

private theorem isBlockSliced_congr {n m : Nat} (blockOf : Fin n → Fin m)
    {f g : Fin n → Bool} (r : Fin m)
    (h : ∀ i : Fin n, blockOf i = r → f i = g i) :
    isBlockSliced blockOf f r = isBlockSliced blockOf g r := by
  unfold isBlockSliced
  have h1 : sumFin n (fun i => cond ((blockOf i == r) && f i) 1 0) =
            sumFin n (fun i => cond ((blockOf i == r) && g i) 1 0) := by
    apply sumFin_congr; intro i
    cases hb : (blockOf i == r) with
    | false => rfl
    | true => rw [h i ((fin_beq_true_iff _ _).mp hb)]
  have h2 : sumFin n (fun i => cond ((blockOf i == r) && !f i) 1 0) =
            sumFin n (fun i => cond ((blockOf i == r) && !g i) 1 0) := by
    apply sumFin_congr; intro i
    cases hb : (blockOf i == r) with
    | false => rfl
    | true => rw [h i ((fin_beq_true_iff _ _).mp hb)]
  rw [h1, h2]

theorem twoK3_qc : QuotientCoupled twoK3Coupled (completeGraph 2) twoK3Block 1 4 3 where
  hgd := by decide
  hgn := by decide
  hc := by decide
  vol_block r := by
    refine finCases (motive := fun k : Fin 2 =>
      volMask twoK3Coupled (AtomMask twoK3Block k) = 3 * (4 + 1) * deg (completeGraph 2) k)
      (by decide)
      (finCases (motive := fun k : Fin 1 =>
        volMask twoK3Coupled (AtomMask twoK3Block k.succ) = 3 * (4 + 1) * deg (completeGraph 2) k.succ)
        (by decide) (fun k => Fin.elim0 k)) r
  cut_lift S := by
    have hS := cut2_ext S
    let b0 := S ⟨0, by decide⟩; let b1 := S ⟨1, by decide⟩
    have hG : cutWeight twoK3Coupled (fun i => S (twoK3Block i)) =
              cutWeight twoK3Coupled (fun i => cut2 b0 b1 (twoK3Block i)) :=
      crossWeight_congr twoK3Coupled (fun i => hS (twoK3Block i)) (fun j => by dsimp only; rw [hS (twoK3Block j)])
    have hH : cutWeight (completeGraph 2) S = cutWeight (completeGraph 2) (cut2 b0 b1) :=
      crossWeight_congr (completeGraph 2) hS (fun j => by rw [hS j])
    rw [hG, hH]
    have hall : ∀ c0 c1 : Bool,
        cutWeight twoK3Coupled (fun i => cut2 c0 c1 (twoK3Block i)) =
        3 * 1 * cutWeight (completeGraph 2) (cut2 c0 c1) := by
      intro c0 c1; cases c0 <;> cases c1 <;> decide
    exact hall b0 b1

private def twoK3BlockHyp (r : Fin 2) (inA : Fin 6 → Bool) : Prop :=
  let P := AtomMask twoK3Block r
  (0 < crossWeight twoK3Coupled (fun i => P i && inA i) P) ∧
  (0 < crossWeight twoK3Coupled (fun i => P i && !inA i) P) ∧
  (3 * (crossWeight twoK3Coupled (fun i => P i && inA i) P *
        crossWeight twoK3Coupled (fun i => P i && !inA i) P) ≤
   2 * (crossWeight twoK3Coupled (fun i => P i && inA i) P +
        crossWeight twoK3Coupled (fun i => P i && !inA i) P) *
       crossWeight twoK3Coupled (fun i => P i && inA i) (fun i => P i && !inA i)) ∧
  (4 * crossWeight twoK3Coupled (fun i => P i && inA i) (fun i => !P i) ≤
   1 * crossWeight twoK3Coupled (fun i => P i && inA i) P) ∧
  (4 * crossWeight twoK3Coupled (fun i => P i && !inA i) (fun i => !P i) ≤
   1 * crossWeight twoK3Coupled (fun i => P i && !inA i) P)

private theorem twoK3_block_hyp (r : Fin 2) (inA : Fin 6 → Bool)
    (hsl : isBlockSliced twoK3Block inA r = true) :
    twoK3BlockHyp r inA := by
  revert hsl
  refine finCases (motive := fun k : Fin 2 => isBlockSliced twoK3Block inA k = true → twoK3BlockHyp k inA) ?_
    (finCases (motive := fun k : Fin 1 => isBlockSliced twoK3Block inA k.succ = true → twoK3BlockHyp k.succ inA)
      ?_ (fun k => Fin.elim0 k)) r
  · intro hsl
    let P := AtomMask twoK3Block ⟨0, by decide⟩
    let b0 := inA ⟨0, by decide⟩; let b1 := inA ⟨1, by decide⟩; let b2 := inA ⟨2, by decide⟩
    let g := cut6 b0 b1 b2 false false false
    have hblk : ∀ i : Fin 6, twoK3Block i = ⟨0, by decide⟩ → inA i = g i := fun i =>
      finCases (motive := fun k : Fin 6 => twoK3Block k = ⟨0, by decide⟩ → inA k = g k) (fun _ => rfl)
        (finCases (motive := fun k : Fin 5 => twoK3Block k.succ = ⟨0, by decide⟩ → inA k.succ = g k.succ) (fun _ => rfl)
          (finCases (motive := fun k : Fin 4 => twoK3Block k.succ.succ = ⟨0, by decide⟩ → inA k.succ.succ = g k.succ.succ) (fun _ => rfl)
            (finCases (motive := fun k : Fin 3 => twoK3Block k.succ.succ.succ = ⟨0, by decide⟩ → inA k.succ.succ.succ = g k.succ.succ.succ)
              (fun h => absurd (show (1 : Nat) = 0 from congrArg Fin.val h) (by decide))
              (finCases (motive := fun k : Fin 2 => twoK3Block k.succ.succ.succ.succ = ⟨0, by decide⟩ → inA k.succ.succ.succ.succ = g k.succ.succ.succ.succ)
                (fun h => absurd (show (1 : Nat) = 0 from congrArg Fin.val h) (by decide))
                (finCases (motive := fun k : Fin 1 => twoK3Block k.succ.succ.succ.succ.succ = ⟨0, by decide⟩ → inA k.succ.succ.succ.succ.succ = g k.succ.succ.succ.succ.succ)
                  (fun h => absurd (show (1 : Nat) = 0 from congrArg Fin.val h) (by decide))
                  (fun k => Fin.elim0 k)))))) i
    have hX : ∀ i : Fin 6, (P i && inA i) = (P i && g i) := fun i => by
      cases hp : P i with
      | false => rfl
      | true => rw [hblk i ((fin_beq_true_iff _ _).mp hp)]
    have hY : ∀ i : Fin 6, (P i && !inA i) = (P i && !g i) := fun i => by
      cases hp : P i with
      | false => rfl
      | true => rw [hblk i ((fin_beq_true_iff _ _).mp hp)]
    have hsl' : isBlockSliced twoK3Block g ⟨0, by decide⟩ = true :=
      (isBlockSliced_congr twoK3Block ⟨0, by decide⟩ hblk).symm.trans hsl
    unfold twoK3BlockHyp; dsimp only
    rw [crossWeight_congr twoK3Coupled hX (fun _ => rfl),
        crossWeight_congr twoK3Coupled hY (fun _ => rfl),
        crossWeight_congr twoK3Coupled hX hY]
    have hall : ∀ c0 c1 c2 : Bool,
        isBlockSliced twoK3Block (cut6 c0 c1 c2 false false false) ⟨0, by decide⟩ = true →
        twoK3BlockHyp ⟨0, by decide⟩ (cut6 c0 c1 c2 false false false) := by
      intro c0 c1 c2 hf
      cases c0 <;> cases c1 <;> cases c2
      · exact absurd hf (by decide)
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact absurd hf (by decide)
    exact hall b0 b1 b2 hsl'
  · intro hsl
    let P := AtomMask twoK3Block ⟨1, by decide⟩
    let b3 := inA ⟨3, by decide⟩; let b4 := inA ⟨4, by decide⟩; let b5 := inA ⟨5, by decide⟩
    let g := cut6 false false false b3 b4 b5
    have hblk : ∀ i : Fin 6, twoK3Block i = ⟨1, by decide⟩ → inA i = g i := fun i =>
      finCases (motive := fun k : Fin 6 => twoK3Block k = ⟨1, by decide⟩ → inA k = g k)
        (fun h => absurd (show (0 : Nat) = 1 from congrArg Fin.val h) (by decide))
        (finCases (motive := fun k : Fin 5 => twoK3Block k.succ = ⟨1, by decide⟩ → inA k.succ = g k.succ)
          (fun h => absurd (show (0 : Nat) = 1 from congrArg Fin.val h) (by decide))
          (finCases (motive := fun k : Fin 4 => twoK3Block k.succ.succ = ⟨1, by decide⟩ → inA k.succ.succ = g k.succ.succ)
            (fun h => absurd (show (0 : Nat) = 1 from congrArg Fin.val h) (by decide))
            (finCases (motive := fun k : Fin 3 => twoK3Block k.succ.succ.succ = ⟨1, by decide⟩ → inA k.succ.succ.succ = g k.succ.succ.succ) (fun _ => rfl)
              (finCases (motive := fun k : Fin 2 => twoK3Block k.succ.succ.succ.succ = ⟨1, by decide⟩ → inA k.succ.succ.succ.succ = g k.succ.succ.succ.succ) (fun _ => rfl)
                (finCases (motive := fun k : Fin 1 => twoK3Block k.succ.succ.succ.succ.succ = ⟨1, by decide⟩ → inA k.succ.succ.succ.succ.succ = g k.succ.succ.succ.succ.succ) (fun _ => rfl)
                  (fun k => Fin.elim0 k)))))) i
    have hX : ∀ i : Fin 6, (P i && inA i) = (P i && g i) := fun i => by
      cases hp : P i with
      | false => rfl
      | true => rw [hblk i ((fin_beq_true_iff _ _).mp hp)]
    have hY : ∀ i : Fin 6, (P i && !inA i) = (P i && !g i) := fun i => by
      cases hp : P i with
      | false => rfl
      | true => rw [hblk i ((fin_beq_true_iff _ _).mp hp)]
    have hsl' : isBlockSliced twoK3Block g ⟨1, by decide⟩ = true :=
      (isBlockSliced_congr twoK3Block ⟨1, by decide⟩ hblk).symm.trans hsl
    change twoK3BlockHyp ⟨1, by decide⟩ inA
    unfold twoK3BlockHyp; dsimp only
    rw [crossWeight_congr twoK3Coupled hX (fun _ => rfl),
        crossWeight_congr twoK3Coupled hY (fun _ => rfl),
        crossWeight_congr twoK3Coupled hX hY]
    have hall : ∀ c3 c4 c5 : Bool,
        isBlockSliced twoK3Block (cut6 false false false c3 c4 c5) ⟨1, by decide⟩ = true →
        twoK3BlockHyp ⟨1, by decide⟩ (cut6 false false false c3 c4 c5) := by
      intro c3 c4 c5 hf
      cases c3 <;> cases c4 <;> cases c5
      · exact absurd hf (by decide)
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact absurd hf (by decide)
    exact hall b3 b4 b5 hsl'

-- THEOREM 5b-witness: Non-vacuous concrete instantiation of Acts III and V on WGraph 6
theorem twoK3_quasiprime_witness :
    (0 < 12 ∧ 0 < 2) ∧
    (60 * 2 < 15 * 12) ∧
    (¬ IsBetaPrime twoK3Coupled 60 12) ∧
    (cubicSplit twoK3Coupled (AtomMask twoK3Block ⟨0, by decide⟩) 60 12 < cubicUnified twoK3Coupled 12) ∧
    (∀ inA : Fin 6 → Bool, ∃ inA' : Fin 6 → Bool,
      AtomRespecting twoK3Block inA' ∧
      cubicSplit twoK3Coupled inA' 60 12 ≤ cubicSplit twoK3Coupled inA 60 12 ∧
      (0 < countSliced twoK3Block inA →
        cubicSplit twoK3Coupled inA' 60 12 < cubicSplit twoK3Coupled inA 60 12)) ∧
    IsBetaPrime twoK3Coupled 15 2 := by
  exact quasiprime_two_scale_existence twoK3Coupled (completeGraph 2) twoK3Block
    twoK3_qc (μn := 3) (μd := 2) (hn := 2) (hd := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun S => by
      have h := kn_exact_rayleigh (n := 2) S
      rw [h]; exact Nat.le_refl _)
    (fun p q hThresh r inA hsl => by
      have ⟨h1, h2, h3, h4, h5⟩ := twoK3_block_hyp r inA hsl
      exact expander_atom_uncrossing twoK3Coupled (AtomMask twoK3Block r) inA h1 h2 h3 h4 h5 hThresh)
    ⟨0, by decide⟩ (by decide) (by decide) (by decide)

-- THEOREM 5c: Infinite Strictly Ascending Unbounded Quasi-Prime Epoch Tower
theorem quasiprime_tower_unbounded {gn gd : Nat} (hgn : 0 < gn) (hgd : 0 < gd) :
    (∀ L : Nat, 3 * (gd + gn) ^ L * gn ^ (L + 1) < 3 * (gd + gn) ^ (L + 1) * gn ^ L) ∧
    (∀ M : Nat, ∃ L : Nat, M * gn ^ L < 3 * (gd + gn) ^ L) := by
  have hgnPowPos : ∀ L : Nat, 0 < gn ^ L := fun L => by
    induction L with | zero => exact Nat.zero_lt_one | succ _ ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hgn
  have hSumPos : ∀ L : Nat, 0 < (gd + gn) ^ L := fun L => by
    induction L with
    | zero => exact Nat.zero_lt_one
    | succ _ ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (Nat.lt_of_lt_of_le hgd (Nat.le_add_right gd gn))
  constructor
  · intro L
    rw [Nat.pow_succ (gd + gn) L, Nat.pow_succ gn L]
    have hL : 3 * (gd + gn) ^ L * (gn ^ L * gn) = (3 * (gd + gn) ^ L * gn ^ L) * gn :=
      (mul_assoc0 (3 * (gd + gn) ^ L) (gn ^ L) gn).symm
    have hR : 3 * ((gd + gn) ^ L * (gd + gn)) * gn ^ L = (3 * (gd + gn) ^ L * gn ^ L) * (gd + gn) := by
      rw [← mul_assoc0 3 ((gd + gn) ^ L) (gd + gn), mul_rcomm0 (3 * (gd + gn) ^ L) (gd + gn) (gn ^ L)]
    rw [hL, hR]
    have hlt : gn < gd + gn := by rw [Nat.add_comm]; exact Nat.lt_add_of_pos_right hgd
    exact Nat.mul_lt_mul_of_pos_left hlt
      (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) (hSumPos L)) (hgnPowPos L))
  · have hbern : ∀ k : Nat, gn ^ k + k * gd * gn ^ (k - 1) ≤ (gd + gn) ^ k := fun k => by
      induction k with
      | zero =>
        rw [Nat.pow_zero, Nat.pow_zero, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
        exact Nat.le_refl 1
      | succ r ih =>
        cases r with
        | zero =>
          change gn ^ 1 + 1 * gd * gn ^ 0 ≤ (gd + gn) ^ 1
          rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
              Nat.one_mul, Nat.mul_one, Nat.add_comm]
          exact Nat.le_refl _
        | succ r' =>
          have hstep : (gd + gn) ^ (r' + 2) = (gd + gn) ^ (r' + 1) * gd + (gd + gn) ^ (r' + 1) * gn := by
            rw [Nat.pow_succ, Nat.mul_add]
          have h1 : gn ^ (r' + 1) * gd ≤ (gd + gn) ^ (r' + 1) * gd :=
            Nat.mul_le_mul_right gd (Nat.le_trans (Nat.le_add_right _ _) ih)
          have h2 : (gn ^ (r' + 1) + (r' + 1) * gd * gn ^ r') * gn ≤ (gd + gn) ^ (r' + 1) * gn :=
            Nat.mul_le_mul_right gn ih
          rw [hstep]
          have hcomb := Nat.add_le_add h1 h2; rw [add_mul0] at hcomb
          have hpow1 : gn ^ (r' + 2) = gn ^ (r' + 1) * gn := Nat.pow_succ gn (r' + 1)
          have hpow2 : gn ^ (r' + 1) = gn ^ r' * gn := Nat.pow_succ gn r'
          have hL : gn ^ (r' + 2) + (r' + 2) * gd * gn ^ (r' + 1) =
                    gn ^ (r' + 1) * gd + (gn ^ (r' + 1) * gn + (r' + 1) * gd * gn ^ r' * gn) := by
            rw [hpow1]
            have hcoeff : (r' + 2) * gd * gn ^ (r' + 1) =
                          gn ^ (r' + 1) * gd + (r' + 1) * gd * gn ^ r' * gn := by
              change ((r' + 1) + 1) * gd * gn ^ (r' + 1) = _
              rw [add_mul0 (r' + 1) 1 gd, Nat.one_mul, add_mul0, Nat.add_comm]
              rw [Nat.mul_comm gd (gn ^ (r' + 1)), hpow2, ← mul_assoc0 ((r' + 1) * gd) (gn ^ r') gn]
            rw [hcoeff, Nat.add_left_comm]
          have hsub : (r' + 2) - 1 = r' + 1 := rfl
          rw [hsub, hL]; exact hcomb
    intro M
    refine ⟨M * gn + 1, ?_⟩
    let L := M * gn + 1
    have hb := hbern L
    have hsub : L - 1 = M * gn := rfl
    rw [hsub] at hb
    have hpow : gn ^ L = gn ^ (M * gn) * gn := Nat.pow_succ gn (M * gn)
    have hMle : M * gn ^ L < L * gd * gn ^ (M * gn) + gn ^ L := by
      have h1 : M * gn ^ L ≤ L * gd * gn ^ (M * gn) := by
        rw [hpow]
        have hL : M * (gn ^ (M * gn) * gn) = (M * gn) * 1 * gn ^ (M * gn) := by
          rw [Nat.mul_one, Nat.mul_comm (gn ^ (M * gn)) gn, ← mul_assoc0 M gn (gn ^ (M * gn))]
        rw [hL]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ (M * gn)) hgd)
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_add_of_pos_right (hgnPowPos L))
    have hlt1 : M * gn ^ L < (gd + gn) ^ L := by
      rw [Nat.add_comm] at hMle; exact Nat.lt_of_lt_of_le hMle hb
    exact Nat.lt_of_lt_of_le hlt1 (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))

-- Explicit recursive graph tower realizing EVERY level L of the ascending epoch sequence:
-- `refineK2 gd gn H` replaces each vertex r of H with a K_2 atom of internal weight
-- `gd * deg H r` and couples adjacent atoms with a 2-edge matching of weight `gn * H.w r s`.
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

def pair0 : {m : Nat} → Fin m → Fin (double m)
  | 0, r => Fin.elim0 r
  | k + 1, r =>
    finCases (motive := fun _ => Fin (double (k + 1)))
      ⟨0, Nat.zero_lt_succ _⟩ (fun r' => (pair0 r').succ.succ) r

def pair1 : {m : Nat} → Fin m → Fin (double m)
  | 0, r => Fin.elim0 r
  | k + 1, r =>
    finCases (motive := fun _ => Fin (double (k + 1)))
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ (fun r' => (pair1 r').succ.succ) r

def blockOfDouble : {m : Nat} → Fin (double m) → Fin m
  | 0, i => Fin.elim0 i
  | k + 1, i =>
    finCases (motive := fun _ => Fin (k + 1)) ⟨0, Nat.zero_lt_succ k⟩
      (finCases (motive := fun _ => Fin (k + 1)) ⟨0, Nat.zero_lt_succ k⟩
        (fun j => (blockOfDouble j).succ)) i

def sideOfDouble : {m : Nat} → Fin (double m) → Bool
  | 0, i => Fin.elim0 i
  | _ + 1, i =>
    finCases (motive := fun _ => Bool) false
      (finCases (motive := fun _ => Bool) true (fun j => sideOfDouble j)) i

private theorem blockOfDouble_pair0 : ∀ {m : Nat} (r : Fin m), blockOfDouble (pair0 r) = r
  | 0, r => Fin.elim0 r
  | _ + 1, r =>
    finCases (motive := fun r => blockOfDouble (pair0 r) = r) rfl
      (fun r' => congrArg Fin.succ (blockOfDouble_pair0 r')) r

private theorem blockOfDouble_pair1 : ∀ {m : Nat} (r : Fin m), blockOfDouble (pair1 r) = r
  | 0, r => Fin.elim0 r
  | _ + 1, r =>
    finCases (motive := fun r => blockOfDouble (pair1 r) = r) rfl
      (fun r' => congrArg Fin.succ (blockOfDouble_pair1 r')) r

private theorem sideOfDouble_pair0 : ∀ {m : Nat} (r : Fin m), sideOfDouble (pair0 r) = false
  | 0, r => Fin.elim0 r
  | _ + 1, r =>
    finCases (motive := fun r => sideOfDouble (pair0 r) = false) rfl
      (fun r' => sideOfDouble_pair0 r') r

private theorem sideOfDouble_pair1 : ∀ {m : Nat} (r : Fin m), sideOfDouble (pair1 r) = true
  | 0, r => Fin.elim0 r
  | _ + 1, r =>
    finCases (motive := fun r => sideOfDouble (pair1 r) = true) rfl
      (fun r' => sideOfDouble_pair1 r') r

private theorem double_cases : ∀ {m : Nat} (P : Fin (double m) → Prop),
    (∀ r : Fin m, P (pair0 r)) → (∀ r : Fin m, P (pair1 r)) → ∀ i : Fin (double m), P i
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, P, h0, h1, i =>
    finCases (motive := P) (h0 ⟨0, Nat.zero_lt_succ k⟩)
      (finCases (motive := fun j => P j.succ) (h1 ⟨0, Nat.zero_lt_succ k⟩)
        (double_cases (fun j => P j.succ.succ) (fun r => h0 r.succ) (fun r => h1 r.succ))) i

private theorem sumFin_double : ∀ {m : Nat} (f : Fin (double m) → Nat),
    sumFin (double m) f = sumFin m (fun r => f (pair0 r) + f (pair1 r))
  | 0, _ => rfl
  | k + 1, f => by
    change f (pair0 ⟨0, Nat.zero_lt_succ k⟩) +
           (f (pair1 ⟨0, Nat.zero_lt_succ k⟩) + sumFin (double k) (fun i => f i.succ.succ)) =
           (f (pair0 ⟨0, Nat.zero_lt_succ k⟩) + f (pair1 ⟨0, Nat.zero_lt_succ k⟩)) +
           sumFin k (fun r => f (pair0 r.succ) + f (pair1 r.succ))
    rw [sumFin_double (fun i => f i.succ.succ), Nat.add_assoc]
    rfl

def refineK2 (gd gn : Nat) {m : Nat} (H : WGraph m) : WGraph (double m) where
  w i j :=
    cond (blockOfDouble i == blockOfDouble j)
      (cond (sideOfDouble i == sideOfDouble j) 0 (gd * deg H (blockOfDouble i)))
      (cond (sideOfDouble i == sideOfDouble j) (gn * H.w (blockOfDouble i) (blockOfDouble j)) 0)
  symm i j := by
    cases hbij : (blockOfDouble i == blockOfDouble j) with
    | true =>
      have heq := (fin_beq_true_iff _ _).mp hbij
      rw [heq, fin_beq_refl]
      cases sideOfDouble i <;> cases sideOfDouble j <;> rfl
    | false =>
      have hne : blockOfDouble j ≠ blockOfDouble i :=
        fun h => by rw [h, fin_beq_refl] at hbij; cases hbij
      rw [fin_beq_false_of_ne hne]
      cases sideOfDouble i <;> cases sideOfDouble j
      · exact congrArg (fun z => gn * z) (H.symm (blockOfDouble i) (blockOfDouble j))
      · rfl
      · rfl
      · exact congrArg (fun z => gn * z) (H.symm (blockOfDouble i) (blockOfDouble j))
  loopless i := by
    rw [fin_beq_refl]; cases sideOfDouble i <;> rfl

private theorem deg_refineK2_pair0 (gd gn : Nat) {m : Nat} (H : WGraph m) (r : Fin m) :
    deg (refineK2 gd gn H) (pair0 r) = (gd + gn) * deg H r := by
  unfold deg
  rw [sumFin_double]
  have hterm : ∀ s : Fin m,
      (refineK2 gd gn H).w (pair0 r) (pair0 s) + (refineK2 gd gn H).w (pair0 r) (pair1 s) =
      gn * H.w r s + cond (s == r) (gd * deg H r) 0 := by
    intro s
    change cond (blockOfDouble (pair0 r) == blockOfDouble (pair0 s))
             (cond (sideOfDouble (pair0 r) == sideOfDouble (pair0 s)) 0 (gd * deg H (blockOfDouble (pair0 r))))
             (cond (sideOfDouble (pair0 r) == sideOfDouble (pair0 s)) (gn * H.w (blockOfDouble (pair0 r)) (blockOfDouble (pair0 s))) 0) +
           cond (blockOfDouble (pair0 r) == blockOfDouble (pair1 s))
             (cond (sideOfDouble (pair0 r) == sideOfDouble (pair1 s)) 0 (gd * deg H (blockOfDouble (pair0 r))))
             (cond (sideOfDouble (pair0 r) == sideOfDouble (pair1 s)) (gn * H.w (blockOfDouble (pair0 r)) (blockOfDouble (pair1 s))) 0) = _
    rw [blockOfDouble_pair0, blockOfDouble_pair0, blockOfDouble_pair1,
        sideOfDouble_pair0, sideOfDouble_pair0, sideOfDouble_pair1]
    cases hrs : (r == s) with
    | true =>
      have heq := (fin_beq_true_iff r s).mp hrs
      rw [← heq, fin_beq_refl, H.loopless r, Nat.mul_zero]
      rfl
    | false =>
      have hne : s ≠ r := fun h => by rw [h, fin_beq_refl] at hrs; cases hrs
      rw [fin_beq_false_of_ne hne]; rfl
  rw [sumFin_congr hterm, sumFin_add, sumFin_mul_left, sumFin_single r (fun _ => gd * deg H r)]
  change gn * deg H r + gd * deg H r = (gd + gn) * deg H r
  rw [Nat.add_comm, ← add_mul0]

private theorem deg_refineK2_pair1 (gd gn : Nat) {m : Nat} (H : WGraph m) (r : Fin m) :
    deg (refineK2 gd gn H) (pair1 r) = (gd + gn) * deg H r := by
  unfold deg
  rw [sumFin_double]
  have hterm : ∀ s : Fin m,
      (refineK2 gd gn H).w (pair1 r) (pair0 s) + (refineK2 gd gn H).w (pair1 r) (pair1 s) =
      cond (s == r) (gd * deg H r) 0 + gn * H.w r s := by
    intro s
    change cond (blockOfDouble (pair1 r) == blockOfDouble (pair0 s))
             (cond (sideOfDouble (pair1 r) == sideOfDouble (pair0 s)) 0 (gd * deg H (blockOfDouble (pair1 r))))
             (cond (sideOfDouble (pair1 r) == sideOfDouble (pair0 s)) (gn * H.w (blockOfDouble (pair1 r)) (blockOfDouble (pair0 s))) 0) +
           cond (blockOfDouble (pair1 r) == blockOfDouble (pair1 s))
             (cond (sideOfDouble (pair1 r) == sideOfDouble (pair1 s)) 0 (gd * deg H (blockOfDouble (pair1 r))))
             (cond (sideOfDouble (pair1 r) == sideOfDouble (pair1 s)) (gn * H.w (blockOfDouble (pair1 r)) (blockOfDouble (pair1 s))) 0) = _
    rw [blockOfDouble_pair1, blockOfDouble_pair0, blockOfDouble_pair1,
        sideOfDouble_pair1, sideOfDouble_pair0, sideOfDouble_pair1]
    cases hrs : (r == s) with
    | true =>
      have heq := (fin_beq_true_iff r s).mp hrs
      rw [← heq, fin_beq_refl, H.loopless r, Nat.mul_zero]
      rfl
    | false =>
      have hne : s ≠ r := fun h => by rw [h, fin_beq_refl] at hrs; cases hrs
      rw [fin_beq_false_of_ne hne]; rfl
  rw [sumFin_congr hterm, sumFin_add, sumFin_mul_left, sumFin_single r (fun _ => gd * deg H r)]
  change gd * deg H r + gn * deg H r = (gd + gn) * deg H r
  rw [← add_mul0]

theorem refineK2_qc {gd gn m : Nat} (hgd : 0 < gd) (hgn : 0 < gn) (H : WGraph m) :
    QuotientCoupled (refineK2 gd gn H) H blockOfDouble gn gd 2 where
  hgd := hgd
  hgn := hgn
  hc := by decide
  vol_block r := by
    unfold volMask AtomMask
    rw [sumFin_double]
    have hterm : ∀ s : Fin m,
        cond (blockOfDouble (pair0 s) == r) (deg (refineK2 gd gn H) (pair0 s)) 0 +
        cond (blockOfDouble (pair1 s) == r) (deg (refineK2 gd gn H) (pair1 s)) 0 =
        cond (s == r) (2 * (gd + gn) * deg H s) 0 := by
      intro s
      rw [blockOfDouble_pair0, blockOfDouble_pair1]
      cases (s == r) with
      | false => rfl
      | true =>
        change deg (refineK2 gd gn H) (pair0 s) + deg (refineK2 gd gn H) (pair1 s) = 2 * (gd + gn) * deg H s
        rw [deg_refineK2_pair0, deg_refineK2_pair1, ← two_mul0, mul_assoc0 2 (gd + gn)]
    rw [sumFin_congr hterm, sumFin_single r (fun s => 2 * (gd + gn) * deg H s)]
  cut_lift S := by
    unfold cutWeight crossWeight
    rw [sumFin_double]
    have hinner : ∀ (r : Fin m) (b : Bool),
        S r = true →
        sumFin (double m) (fun j => cond (!S (blockOfDouble j))
          (cond b ((refineK2 gd gn H).w (pair1 r) j) ((refineK2 gd gn H).w (pair0 r) j)) 0) =
        gn * sumFin m (fun s => cond (!S s) (H.w r s) 0) := by
      intro r b hSr
      rw [sumFin_double, ← sumFin_mul_left]
      apply sumFin_congr; intro s
      rw [blockOfDouble_pair0, blockOfDouble_pair1]
      cases hSs : S s with
      | true => exact (Nat.mul_zero gn).symm
      | false =>
        have hne : r ≠ s := fun h => by rw [h, hSs] at hSr; cases hSr
        cases b with
        | false =>
          change (refineK2 gd gn H).w (pair0 r) (pair0 s) + (refineK2 gd gn H).w (pair0 r) (pair1 s) = gn * H.w r s
          change cond (blockOfDouble (pair0 r) == blockOfDouble (pair0 s)) _ _ +
                 cond (blockOfDouble (pair0 r) == blockOfDouble (pair1 s)) _ _ = gn * H.w r s
          rw [blockOfDouble_pair0, blockOfDouble_pair0, blockOfDouble_pair1,
              sideOfDouble_pair0, sideOfDouble_pair0, sideOfDouble_pair1,
              fin_beq_false_of_ne hne]
          exact Nat.add_zero _
        | true =>
          change (refineK2 gd gn H).w (pair1 r) (pair0 s) + (refineK2 gd gn H).w (pair1 r) (pair1 s) = gn * H.w r s
          change cond (blockOfDouble (pair1 r) == blockOfDouble (pair0 s)) _ _ +
                 cond (blockOfDouble (pair1 r) == blockOfDouble (pair1 s)) _ _ = gn * H.w r s
          rw [blockOfDouble_pair1, blockOfDouble_pair0, blockOfDouble_pair1,
              sideOfDouble_pair1, sideOfDouble_pair0, sideOfDouble_pair1,
              fin_beq_false_of_ne hne]
          exact Nat.zero_add _
    have houter : ∀ r : Fin m,
        cond (S (blockOfDouble (pair0 r)))
          (sumFin (double m) (fun j => cond (!S (blockOfDouble j)) ((refineK2 gd gn H).w (pair0 r) j) 0)) 0 +
        cond (S (blockOfDouble (pair1 r)))
          (sumFin (double m) (fun j => cond (!S (blockOfDouble j)) ((refineK2 gd gn H).w (pair1 r) j) 0)) 0 =
        (2 * gn) * cond (S r) (sumFin m (fun s => cond (!S s) (H.w r s) 0)) 0 := by
      intro r
      rw [blockOfDouble_pair0, blockOfDouble_pair1]
      cases hSr : S r with
      | false => exact (Nat.mul_zero _).symm
      | true =>
        have h0 : sumFin (double m) (fun j => cond (!S (blockOfDouble j)) ((refineK2 gd gn H).w (pair0 r) j) 0) =
                  gn * sumFin m (fun s => cond (!S s) (H.w r s) 0) := hinner r false hSr
        have h1 : sumFin (double m) (fun j => cond (!S (blockOfDouble j)) ((refineK2 gd gn H).w (pair1 r) j) 0) =
                  gn * sumFin m (fun s => cond (!S s) (H.w r s) 0) := hinner r true hSr
        change sumFin (double m) (fun j => cond (!S (blockOfDouble j)) ((refineK2 gd gn H).w (pair0 r) j) 0) +
               sumFin (double m) (fun j => cond (!S (blockOfDouble j)) ((refineK2 gd gn H).w (pair1 r) j) 0) =
               2 * gn * sumFin m (fun s => cond (!S s) (H.w r s) 0)
        rw [h0, h1, ← two_mul0, ← mul_assoc0 2 gn]
    rw [sumFin_congr houter, sumFin_mul_left]

private theorem crossWeight_refineK2_block (gd gn : Nat) {m : Nat} (H : WGraph m)
    (r : Fin m) (f g : Fin (double m) → Bool) :
    crossWeight (refineK2 gd gn H) (fun i => AtomMask blockOfDouble r i && f i)
      (fun j => AtomMask blockOfDouble r j && g j) =
    cond (f (pair0 r)) (cond (g (pair1 r)) (gd * deg H r) 0) 0 +
    cond (f (pair1 r)) (cond (g (pair0 r)) (gd * deg H r) 0) 0 := by
  let G := refineK2 gd gn H
  let P := AtomMask blockOfDouble r
  change crossWeight G (fun i => P i && f i) (fun j => P j && g j) = _
  unfold crossWeight
  rw [sumFin_double]
  have hinner : ∀ (u : Fin (double m)), blockOfDouble u = r →
      sumFin (double m) (fun j => cond (P j && g j) (G.w u j) 0) =
      cond (g (pair0 r)) (G.w u (pair0 r)) 0 + cond (g (pair1 r)) (G.w u (pair1 r)) 0 := by
    intro u _
    rw [sumFin_double]
    have ht : ∀ s : Fin m,
        cond (P (pair0 s) && g (pair0 s)) (G.w u (pair0 s)) 0 +
        cond (P (pair1 s) && g (pair1 s)) (G.w u (pair1 s)) 0 =
        cond (s == r) (cond (g (pair0 s)) (G.w u (pair0 s)) 0 + cond (g (pair1 s)) (G.w u (pair1 s)) 0) 0 := by
      intro s; unfold P AtomMask
      rw [blockOfDouble_pair0, blockOfDouble_pair1]
      cases (s == r) <;> rfl
    rw [sumFin_congr ht, sumFin_single r (fun s => cond (g (pair0 s)) (G.w u (pair0 s)) 0 + cond (g (pair1 s)) (G.w u (pair1 s)) 0)]
  have houter : ∀ s : Fin m,
      cond (P (pair0 s) && f (pair0 s)) (sumFin (double m) (fun j => cond (P j && g j) (G.w (pair0 s) j) 0)) 0 +
      cond (P (pair1 s) && f (pair1 s)) (sumFin (double m) (fun j => cond (P j && g j) (G.w (pair1 s) j) 0)) 0 =
      cond (s == r)
        (cond (f (pair0 s)) (cond (g (pair1 s)) (gd * deg H s) 0) 0 +
         cond (f (pair1 s)) (cond (g (pair0 s)) (gd * deg H s) 0) 0) 0 := by
    intro s; unfold P AtomMask
    rw [blockOfDouble_pair0, blockOfDouble_pair1]
    cases hsr : (s == r) with
    | false => rfl
    | true =>
      have heq := (fin_beq_true_iff s r).mp hsr
      cases heq
      have h0 := hinner (pair0 r) (blockOfDouble_pair0 r)
      have h1 := hinner (pair1 r) (blockOfDouble_pair1 r)
      have hw00 : G.w (pair0 r) (pair0 r) = 0 := G.loopless _
      have hw11 : G.w (pair1 r) (pair1 r) = 0 := G.loopless _
      have hw01 : G.w (pair0 r) (pair1 r) = gd * deg H r := by
        change cond (blockOfDouble (pair0 r) == blockOfDouble (pair1 r)) _ _ = _
        rw [blockOfDouble_pair0, blockOfDouble_pair1, fin_beq_refl,
            sideOfDouble_pair0, sideOfDouble_pair1]; rfl
      have hw10 : G.w (pair1 r) (pair0 r) = gd * deg H r := (G.symm (pair0 r) (pair1 r)).symm.trans hw01
      rw [hw00, hw01] at h0; rw [hw10, hw11] at h1
      change cond (f (pair0 r)) (sumFin (double m) (fun j => cond (P j && g j) (G.w (pair0 r) j) 0)) 0 +
             cond (f (pair1 r)) (sumFin (double m) (fun j => cond (P j && g j) (G.w (pair1 r) j) 0)) 0 = _
      rw [h0, h1]
      cases f (pair0 r) <;> cases f (pair1 r) <;> cases g (pair0 r) <;> cases g (pair1 r) <;>
        (dsimp only [cond]; repeat rw [Nat.zero_add]; repeat rw [Nat.add_zero])
  rw [sumFin_congr houter,
      sumFin_single r (fun s => cond (f (pair0 s)) (cond (g (pair1 s)) (gd * deg H s) 0) 0 +
                                cond (f (pair1 s)) (cond (g (pair0 s)) (gd * deg H s) 0) 0)]

private theorem refineK2_block_uncross {gd gn m : Nat} (H : WGraph m)
    (hgd : 0 < gd) (hpos : ∀ r : Fin m, 0 < deg H r)
    {p q : Nat} (hThresh : 3 * q * 1 * (gd + gn) + 2 * p * gn * 1 < p * 2 * gd)
    (r : Fin m) (inA : Fin (double m) → Bool)
    (hsl : isBlockSliced blockOfDouble inA r = true) :
    cubicSplit (refineK2 gd gn H) (pushOut (AtomMask blockOfDouble r) inA) p q <
    cubicSplit (refineK2 gd gn H) inA p q ∨
    cubicSplit (refineK2 gd gn H) (pullIn (AtomMask blockOfDouble r) inA) p q <
    cubicSplit (refineK2 gd gn H) inA p q := by
  let G := refineK2 gd gn H
  let P := AtomMask blockOfDouble r
  have hne : inA (pair0 r) ≠ inA (pair1 r) := by
    intro heq
    have hsumT : sumFin (double m) (fun i => cond ((blockOfDouble i == r) && inA i) 1 0) =
                 cond (inA (pair0 r)) 1 0 + cond (inA (pair1 r)) 1 0 := by
      rw [sumFin_double]
      have ht : ∀ s : Fin m,
          cond ((blockOfDouble (pair0 s) == r) && inA (pair0 s)) 1 0 +
          cond ((blockOfDouble (pair1 s) == r) && inA (pair1 s)) 1 0 =
          cond (s == r) (cond (inA (pair0 s)) 1 0 + cond (inA (pair1 s)) 1 0) 0 := by
        intro s; rw [blockOfDouble_pair0, blockOfDouble_pair1]; cases (s == r) <;> rfl
      rw [sumFin_congr ht, sumFin_single r (fun s => cond (inA (pair0 s)) 1 0 + cond (inA (pair1 s)) 1 0)]
    have hsumF : sumFin (double m) (fun i => cond ((blockOfDouble i == r) && !inA i) 1 0) =
                 cond (!inA (pair0 r)) 1 0 + cond (!inA (pair1 r)) 1 0 := by
      rw [sumFin_double]
      have ht : ∀ s : Fin m,
          cond ((blockOfDouble (pair0 s) == r) && !inA (pair0 s)) 1 0 +
          cond ((blockOfDouble (pair1 s) == r) && !inA (pair1 s)) 1 0 =
          cond (s == r) (cond (!inA (pair0 s)) 1 0 + cond (!inA (pair1 s)) 1 0) 0 := by
        intro s; rw [blockOfDouble_pair0, blockOfDouble_pair1]; cases (s == r) <;> rfl
      rw [sumFin_congr ht, sumFin_single r (fun s => cond (!inA (pair0 s)) 1 0 + cond (!inA (pair1 s)) 1 0)]
    unfold isBlockSliced at hsl
    rw [hsumT, hsumF, heq] at hsl
    cases hb : inA (pair1 r) with
    | false => rw [hb] at hsl; exact absurd hsl (by decide)
    | true => rw [hb] at hsl; exact absurd hsl (by decide)
  have hPeq : ∀ j : Fin (double m), (P j && true) = P j := fun j => by cases P j <;> rfl
  have hxInEq : crossWeight G (fun i => P i && inA i) P = gd * deg H r := by
    have hc := crossWeight_refineK2_block gd gn H r inA (fun _ => true)
    rw [crossWeight_congr G (fun _ => rfl) hPeq] at hc
    rw [hc]
    cases h0 : inA (pair0 r) with
    | true => cases h1 : inA (pair1 r) with
      | true => exact False.elim (hne (h0.trans h1.symm))
      | false => exact Nat.add_zero _
    | false => cases h1 : inA (pair1 r) with
      | false => exact False.elim (hne (h0.trans h1.symm))
      | true => exact Nat.zero_add _
  have hyInEq : crossWeight G (fun i => P i && !inA i) P = gd * deg H r := by
    have hc := crossWeight_refineK2_block gd gn H r (fun i => !inA i) (fun _ => true)
    rw [crossWeight_congr G (fun _ => rfl) hPeq] at hc
    rw [hc]
    cases h0 : inA (pair0 r) with
    | true => cases h1 : inA (pair1 r) with
      | true => exact False.elim (hne (h0.trans h1.symm))
      | false => exact Nat.zero_add _
    | false => cases h1 : inA (pair1 r) with
      | false => exact False.elim (hne (h0.trans h1.symm))
      | true => exact Nat.add_zero _
  have hwXYEq : crossWeight G (fun i => P i && inA i) (fun j => P j && !inA j) = gd * deg H r := by
    rw [crossWeight_refineK2_block gd gn H r inA (fun j => !inA j)]
    cases h0 : inA (pair0 r) with
    | true => cases h1 : inA (pair1 r) with
      | true => exact False.elim (hne (h0.trans h1.symm))
      | false => exact Nat.add_zero _
    | false => cases h1 : inA (pair1 r) with
      | false => exact False.elim (hne (h0.trans h1.symm))
      | true => exact Nat.zero_add _
  have hvolX : volMask G (fun i => P i && inA i) = (gd + gn) * deg H r := by
    unfold volMask; rw [sumFin_double]
    have ht : ∀ s : Fin m,
        cond (P (pair0 s) && inA (pair0 s)) (deg G (pair0 s)) 0 +
        cond (P (pair1 s) && inA (pair1 s)) (deg G (pair1 s)) 0 =
        cond (s == r) (cond (inA (pair0 s)) ((gd + gn) * deg H s) 0 +
                       cond (inA (pair1 s)) ((gd + gn) * deg H s) 0) 0 := by
      intro s; unfold P AtomMask
      rw [blockOfDouble_pair0, blockOfDouble_pair1, deg_refineK2_pair0, deg_refineK2_pair1]
      cases (s == r) <;> rfl
    rw [sumFin_congr ht,
        sumFin_single r (fun s => cond (inA (pair0 s)) ((gd + gn) * deg H s) 0 +
                                  cond (inA (pair1 s)) ((gd + gn) * deg H s) 0)]
    cases h0 : inA (pair0 r) with
    | true => cases h1 : inA (pair1 r) with
      | true => exact False.elim (hne (h0.trans h1.symm))
      | false => exact Nat.add_zero _
    | false => cases h1 : inA (pair1 r) with
      | false => exact False.elim (hne (h0.trans h1.symm))
      | true => exact Nat.zero_add _
  have hvolY : volMask G (fun i => P i && !inA i) = (gd + gn) * deg H r := by
    unfold volMask; rw [sumFin_double]
    have ht : ∀ s : Fin m,
        cond (P (pair0 s) && !inA (pair0 s)) (deg G (pair0 s)) 0 +
        cond (P (pair1 s) && !inA (pair1 s)) (deg G (pair1 s)) 0 =
        cond (s == r) (cond (!inA (pair0 s)) ((gd + gn) * deg H s) 0 +
                       cond (!inA (pair1 s)) ((gd + gn) * deg H s) 0) 0 := by
      intro s; unfold P AtomMask
      rw [blockOfDouble_pair0, blockOfDouble_pair1, deg_refineK2_pair0, deg_refineK2_pair1]
      cases (s == r) <;> rfl
    rw [sumFin_congr ht,
        sumFin_single r (fun s => cond (!inA (pair0 s)) ((gd + gn) * deg H s) 0 +
                                  cond (!inA (pair1 s)) ((gd + gn) * deg H s) 0)]
    cases h0 : inA (pair0 r) with
    | true => cases h1 : inA (pair1 r) with
      | true => exact False.elim (hne (h0.trans h1.symm))
      | false => exact Nat.zero_add _
    | false => cases h1 : inA (pair1 r) with
      | false => exact False.elim (hne (h0.trans h1.symm))
      | true => exact Nat.add_zero _
  have heXEq : crossWeight G (fun i => P i && inA i) (fun j => !P j) = gn * deg H r := by
    have hsp := crossWeight_split_right G (fun i => P i && inA i) P
    rw [hxInEq, hvolX, add_mul0] at hsp
    exact add_lcancel0 hsp
  have heYEq : crossWeight G (fun i => P i && !inA i) (fun j => !P j) = gn * deg H r := by
    have hsp := crossWeight_split_right G (fun i => P i && !inA i) P
    rw [hyInEq, hvolY, add_mul0] at hsp
    exact add_lcancel0 hsp
  have hdPos : 0 < gd * deg H r := Nat.mul_pos hgd (hpos r)
  apply expander_atom_uncrossing G P inA (μn := 2) (μd := 1) (gn := gn) (gd := gd)
  · rw [hxInEq]; exact hdPos
  · rw [hyInEq]; exact hdPos
  · rw [hxInEq, hyInEq, hwXYEq, Nat.one_mul, ← two_mul0, mul_assoc0 2 (gd * deg H r)]
    exact Nat.le_refl _
  · rw [heXEq, hxInEq, ← mul_assoc0, ← mul_assoc0, Nat.mul_comm gd gn]; exact Nat.le_refl _
  · rw [heYEq, hyInEq, ← mul_assoc0, ← mul_assoc0, Nat.mul_comm gd gn]; exact Nat.le_refl _
  · exact hThresh

def towerSize : Nat → Nat
  | 0 => 2
  | L + 1 => double (towerSize L)

def towerGraph (gd gn : Nat) : (L : Nat) → WGraph (towerSize L)
  | 0 => completeGraph 2
  | L + 1 => refineK2 gd gn (towerGraph gd gn L)

def towerTopCut : (L : Nat) → Fin (towerSize L) → Bool
  | 0 => fun i => i == ⟨0, by decide⟩
  | L + 1 => fun i => towerTopCut L (blockOfDouble i)

private theorem quadD_pos_of_nontrivial {n : Nat} (G : WGraph n)
    (hpos : ∀ i : Fin n, 0 < deg G i) {inA : Fin n → Bool} (hnt : IsNontrivial inA) :
    0 < quadD G (cutVec G inA) := by
  rw [quadD_cutVec]
  have ⟨i, hi⟩ := hnt.1
  have ⟨j, hj⟩ := hnt.2
  have hApos : 0 < volSide G inA true := by
    rw [volSide_true_eq_mask]
    have hle : cond (inA i) (deg G i) 0 ≤ volMask G inA := sumFin_le_of_single i (fun k => cond (inA k) (deg G k) 0)
    rw [hi] at hle; exact Nat.lt_of_lt_of_le (hpos i) hle
  have hBpos : 0 < volSide G inA false := by
    rw [volSide_false_eq_mask]
    have hle : cond (!inA j) (deg G j) 0 ≤ volMask G (fun k => !inA k) :=
      sumFin_le_of_single j (fun k => cond (!inA k) (deg G k) 0)
    rw [hj] at hle; exact Nat.lt_of_lt_of_le (hpos j) hle
  have hVpos : 0 < volTotal G := by rw [← volSide_add G inA]; exact Nat.lt_of_lt_of_le hApos (Nat.le_add_right _ _)
  exact Nat.mul_pos (Nat.mul_pos hApos hBpos) hVpos

private theorem pow_le_pow_of_le {a b : Nat} (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ a k, Nat.pow_succ b k]
    exact Nat.mul_le_mul (pow_le_pow_of_le hab k) hab

private theorem tower_invariant {gn gd : Nat} (hgn : 0 < gn) (hgap2 : 2 * gn < gd) :
    ∀ L : Nat,
      (∀ i : Fin (towerSize L), 0 < deg (towerGraph gd gn L) i) ∧
      IsNontrivial (towerTopCut L) ∧
      ((gd + gn) ^ L * quadL (towerGraph gd gn L) (cutVec (towerGraph gd gn L) (towerTopCut L)) =
       2 * gn ^ L * quadD (towerGraph gd gn L) (cutVec (towerGraph gd gn L) (towerTopCut L))) ∧
      IsBetaPrime (towerGraph gd gn L) (3 * (gd + gn) ^ L) (2 * gn ^ L)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      let i' : Fin 2 := i
      change 0 < deg (completeGraph 2) i'
      rw [deg_completeGraph]; decide
    · exact ⟨⟨⟨0, by decide⟩, by decide⟩, ⟨⟨1, by decide⟩, by decide⟩⟩
    · have h := kn_exact_rayleigh (n := 2) (towerTopCut 0)
      change 1 * quadL (completeGraph 2) (cutVec (completeGraph 2) (towerTopCut 0)) =
             2 * 1 * quadD (completeGraph 2) (cutVec (completeGraph 2) (towerTopCut 0))
      exact h
    · change IsBetaPrime (completeGraph 2) 3 2
      exact kn_is_prime_at_birth 2 (by decide)
  | L + 1 => by
    have ⟨hposH, hntH, hrayH, hprimeH⟩ := tower_invariant hgn hgap2 L
    have hgd : 0 < gd := Nat.lt_of_le_of_lt (Nat.zero_le _) hgap2
    have hsumPos : 0 < gd + gn := Nat.lt_of_lt_of_le hgd (Nat.le_add_right gd gn)
    have hgnPowPos : ∀ k : Nat, 0 < gn ^ k := fun k => by
      induction k with | zero => exact Nat.zero_lt_one | succ _ ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hgn
    have hsumPowPos : ∀ k : Nat, 0 < (gd + gn) ^ k := fun k => by
      induction k with | zero => exact Nat.zero_lt_one | succ _ ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hsumPos
    let H := towerGraph gd gn L
    let G := refineK2 gd gn H
    have qc : QuotientCoupled G H blockOfDouble gn gd 2 := refineK2_qc hgd hgn H
    have hposG : ∀ i : Fin (double (towerSize L)), 0 < deg G i :=
      double_cases (fun i => 0 < deg G i)
        (fun r => by rw [deg_refineK2_pair0]; exact Nat.mul_pos hsumPos (hposH r))
        (fun r => by rw [deg_refineK2_pair1]; exact Nat.mul_pos hsumPos (hposH r))
    have hntG : IsNontrivial (towerTopCut (L + 1)) := by
      have ⟨r, hr⟩ := hntH.1
      have ⟨s, hs⟩ := hntH.2
      refine ⟨⟨pair0 r, ?_⟩, ⟨pair0 s, ?_⟩⟩
      · change towerTopCut L (blockOfDouble (pair0 r)) = true; rw [blockOfDouble_pair0]; exact hr
      · change towerTopCut L (blockOfDouble (pair0 s)) = false; rw [blockOfDouble_pair0]; exact hs
    have hrayG :
        (gd + gn) ^ (L + 1) * quadL G (cutVec G (towerTopCut (L + 1))) =
        2 * gn ^ (L + 1) * quadD G (cutVec G (towerTopCut (L + 1))) := by
      have hDHPos : 0 < quadD H (cutVec H (towerTopCut L)) := quadD_pos_of_nontrivial H hposH hntH
      apply Nat.eq_of_mul_eq_mul_right hDHPos
      have hRen := quotient_rayleigh_renormalization qc (towerTopCut L)
      let DG := quadD G (cutVec G (towerTopCut (L + 1)))
      let LG := quadL G (cutVec G (towerTopCut (L + 1)))
      let DH := quadD H (cutVec H (towerTopCut L))
      let LH := quadL H (cutVec H (towerTopCut L))
      have hRen' : (gd + gn) * LG * DH = gn * LH * DG := hRen
      have hL : (gd + gn) ^ (L + 1) * LG * DH = (gd + gn) ^ L * ((gd + gn) * LG * DH) := by
        rw [Nat.pow_succ (gd + gn) L]
        have hA : (gd + gn) ^ L * (gd + gn) * LG * DH = evalMulKV [(0, (gd + gn) ^ L), (1, gd + gn), (2, LG), (3, DH)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (gd + gn) ^ L * ((gd + gn) * LG * DH) = evalMulKV [(0, (gd + gn) ^ L), (1, gd + gn), (2, LG), (3, DH)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]
      have hM : (gd + gn) ^ L * (gn * LH * DG) = gn * DG * ((gd + gn) ^ L * LH) := by
        have hA : (gd + gn) ^ L * (gn * LH * DG) = evalMulKV [(0, (gd + gn) ^ L), (1, gn), (2, LH), (3, DG)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : gn * DG * ((gd + gn) ^ L * LH) = evalMulKV [(1, gn), (3, DG), (0, (gd + gn) ^ L), (2, LH)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      have hR : gn * DG * (2 * gn ^ L * DH) = 2 * gn ^ (L + 1) * DG * DH := by
        rw [Nat.pow_succ gn L]
        have hA : gn * DG * (2 * gn ^ L * DH) = evalMulKV [(0, gn), (1, DG), (2, 2), (3, gn ^ L), (4, DH)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : 2 * (gn ^ L * gn) * DG * DH = evalMulKV [(2, 2), (3, gn ^ L), (0, gn), (1, DG), (4, DH)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      change (gd + gn) ^ (L + 1) * LG * DH = 2 * gn ^ (L + 1) * DG * DH
      rw [hL, hRen', hM, hrayH, hR]
    have hThresh :
        3 * (2 * gn ^ (L + 1)) * 1 * (gd + gn) + 2 * (3 * (gd + gn) ^ (L + 1)) * gn * 1 <
        (3 * (gd + gn) ^ (L + 1)) * 2 * gd := by
      have hpowLe : gn ^ L ≤ (gd + gn) ^ L := pow_le_pow_of_le (Nat.le_add_left gn gd) L
      have hcore : gn ^ L * gn + (gd + gn) ^ L * gn < (gd + gn) ^ L * gd := by
        have h1 : gn ^ L * gn + (gd + gn) ^ L * gn ≤ (gd + gn) ^ L * (2 * gn) := by
          rw [two_mul0 gn, Nat.mul_add]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right gn hpowLe) _
        exact Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left hgap2 (hsumPowPos L))
      have hFPos : 0 < 6 * (gd + gn) := Nat.mul_pos (by decide : 0 < 6) hsumPos
      have h6 : 6 = 3 * 2 := rfl
      have hL1 : 3 * (2 * gn ^ (L + 1)) * 1 * (gd + gn) = (6 * (gd + gn)) * (gn ^ L * gn) := by
        rw [Nat.pow_succ gn L, Nat.mul_one]
        have hA : 3 * (2 * (gn ^ L * gn)) * (gd + gn) = evalMulKV [(0, 3), (1, 2), (2, gn ^ L), (3, gn), (4, gd + gn)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (6 * (gd + gn)) * (gn ^ L * gn) = evalMulKV [(0, 3), (1, 2), (4, gd + gn), (2, gn ^ L), (3, gn)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one, h6]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      have hL2 : 2 * (3 * (gd + gn) ^ (L + 1)) * gn * 1 = (6 * (gd + gn)) * ((gd + gn) ^ L * gn) := by
        rw [Nat.pow_succ (gd + gn) L, Nat.mul_one]
        have hA : 2 * (3 * ((gd + gn) ^ L * (gd + gn))) * gn = evalMulKV [(1, 2), (0, 3), (2, (gd + gn) ^ L), (4, gd + gn), (3, gn)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (6 * (gd + gn)) * ((gd + gn) ^ L * gn) = evalMulKV [(0, 3), (1, 2), (4, gd + gn), (2, (gd + gn) ^ L), (3, gn)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one, h6]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      have hR : (3 * (gd + gn) ^ (L + 1)) * 2 * gd = (6 * (gd + gn)) * ((gd + gn) ^ L * gd) := by
        rw [Nat.pow_succ (gd + gn) L]
        have hA : (3 * ((gd + gn) ^ L * (gd + gn))) * 2 * gd = evalMulKV [(0, 3), (2, (gd + gn) ^ L), (4, gd + gn), (1, 2), (3, gd)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
        have hB : (6 * (gd + gn)) * ((gd + gn) ^ L * gd) = evalMulKV [(0, 3), (1, 2), (4, gd + gn), (2, (gd + gn) ^ L), (3, gd)] := by
          dsimp only [evalMulKV]; rw [Nat.mul_one, h6]; repeat rw [mul_assoc0]
        rw [hA, hB]; exact mul_perm rfl
      rw [hL1, hL2, ← Nat.mul_add, hR]
      exact Nat.mul_lt_mul_of_pos_left hcore hFPos
    have hprimeG : IsBetaPrime G (3 * (gd + gn) ^ (L + 1)) (2 * gn ^ (L + 1)) := by
      apply atom_stable_and_uncrossing_implies_prime G blockOfDouble
        (3 * (gd + gn) ^ (L + 1)) (2 * gn ^ (L + 1)) (Nat.mul_pos (by decide : 0 < 2) (hgnPowPos (L + 1)))
        (refineK2_block_uncross H hgd hposH hThresh)
      intro inA' hresp
      have ⟨S, hS⟩ := atomRespecting_eq_lift hresp
      rw [cubicSplit_congr_cut G hS]
      apply (cubic_ge_iff_rayleigh G (fun i => S (blockOfDouble i)) _ _).mpr
      cases hDH : quadD H (cutVec H S) with
      | zero =>
        have hDG0 : quadD G (cutVec G (fun i => S (blockOfDouble i))) = 0 := by
          rw [quadD_cutVec, volSide_lift qc S true, volSide_lift qc S false, volTotal_lift qc]
          rw [quadD_cutVec] at hDH
          let K := 2 * (gd + gn)
          change K * volSide H S true * (K * volSide H S false) * (K * volTotal H) = 0
          have hfact : K * volSide H S true * (K * volSide H S false) * (K * volTotal H) =
                       (K * K * K) * (volSide H S true * volSide H S false * volTotal H) := by
            have hA : K * volSide H S true * (K * volSide H S false) * (K * volTotal H) =
                      evalMulKV [(0, K), (1, volSide H S true), (0, K), (2, volSide H S false), (0, K), (3, volTotal H)] := by
              dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
            have hB : (K * K * K) * (volSide H S true * volSide H S false * volTotal H) =
                      evalMulKV [(0, K), (0, K), (0, K), (1, volSide H S true), (2, volSide H S false), (3, volTotal H)] := by
              dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
            rw [hA, hB]; exact mul_perm rfl
          rw [hfact, hDH, Nat.mul_zero]
        rw [hDG0, Nat.mul_zero]; exact Nat.zero_le _
      | succ dH =>
        have hDHPos : 0 < quadD H (cutVec H S) := by rw [hDH]; exact Nat.zero_lt_succ dH
        have hntS : IsNontrivial S := by
          rw [quadD_cutVec] at hDHPos
          have hAT : 0 < volSide H S true := by
            cases hv : volSide H S true with
            | zero => rw [hv, Nat.zero_mul, Nat.zero_mul] at hDHPos; cases hDHPos
            | succ k => exact Nat.zero_lt_succ k
          have hAF : 0 < volSide H S false := by
            cases hv : volSide H S false with
            | zero => rw [hv, Nat.mul_zero, Nat.zero_mul] at hDHPos; cases hDHPos
            | succ k => exact Nat.zero_lt_succ k
          rw [volSide_true_eq_mask] at hAT; rw [volSide_false_eq_mask] at hAF
          constructor
          · exact exists_true_of_sumFin_cond_pos S (deg H) hAT
          · have ⟨j, hj⟩ := exists_true_of_sumFin_cond_pos (fun i => !S i) (deg H) hAF
            refine ⟨j, ?_⟩; cases hSj : S j with | false => rfl | true => rw [hSj] at hj; cases hj
        have hHge := (cubic_ge_iff_rayleigh H S _ _).mp (hprimeH.2 S hntS)
        have hGap : 2 * gn ^ L * quadD H (cutVec H S) ≤ (gd + gn) ^ L * quadL H (cutVec H S) := by
          apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
          rw [← mul_assoc0 3 (2 * gn ^ L), ← mul_assoc0 3 ((gd + gn) ^ L)]; exact hHge
        apply le_of_mul_le_r0 hDHPos
        have hRen := quotient_rayleigh_renormalization qc S
        let DG := quadD G (cutVec G (fun i => S (blockOfDouble i)))
        let LG := quadL G (cutVec G (fun i => S (blockOfDouble i)))
        let DH := quadD H (cutVec H S)
        let LH := quadL H (cutVec H S)
        have hRen' : (gd + gn) * LG * DH = gn * LH * DG := hRen
        have hL : 3 * (2 * gn ^ (L + 1)) * DG * DH = (3 * gn * DG) * (2 * gn ^ L * DH) := by
          rw [Nat.pow_succ gn L]
          have hA : 3 * (2 * (gn ^ L * gn)) * DG * DH = evalMulKV [(0, 3), (1, 2), (2, gn ^ L), (3, gn), (4, DG), (5, DH)] := by
            dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
          have hB : (3 * gn * DG) * (2 * gn ^ L * DH) = evalMulKV [(0, 3), (3, gn), (4, DG), (1, 2), (2, gn ^ L), (5, DH)] := by
            dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
          rw [hA, hB]; exact mul_perm rfl
        have hM : (3 * gn * DG) * ((gd + gn) ^ L * LH) = (3 * (gd + gn) ^ L) * (gn * LH * DG) := by
          have hA : (3 * gn * DG) * ((gd + gn) ^ L * LH) = evalMulKV [(0, 3), (1, gn), (2, DG), (3, (gd + gn) ^ L), (4, LH)] := by
            dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
          have hB : (3 * (gd + gn) ^ L) * (gn * LH * DG) = evalMulKV [(0, 3), (3, (gd + gn) ^ L), (1, gn), (4, LH), (2, DG)] := by
            dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
          rw [hA, hB]; exact mul_perm rfl
        have hR : (3 * (gd + gn) ^ L) * ((gd + gn) * LG * DH) = 3 * (gd + gn) ^ (L + 1) * LG * DH := by
          rw [Nat.pow_succ (gd + gn) L]
          have hA : (3 * (gd + gn) ^ L) * ((gd + gn) * LG * DH) = evalMulKV [(0, 3), (1, (gd + gn) ^ L), (2, gd + gn), (3, LG), (4, DH)] := by
            dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
          have hB : 3 * ((gd + gn) ^ L * (gd + gn)) * LG * DH = evalMulKV [(0, 3), (1, (gd + gn) ^ L), (2, gd + gn), (3, LG), (4, DH)] := by
            dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
          rw [hA, hB]
        change 3 * (2 * gn ^ (L + 1)) * DG * DH ≤ 3 * (gd + gn) ^ (L + 1) * LG * DH
        rw [hL, ← hR, hRen', ← hM]
        exact Nat.mul_le_mul_left _ hGap
    exact ⟨hposG, hntG, hrayG, hprimeG⟩

-- THEOREM 5d: Constructive Infinite Graph Tower with Exact Sharp Birth Scales
--   For every gn > 0, gd > 2*gn, the concrete recursive graph family
--   `towerGraph gd gn L` on 2^(L+1) vertices has EXACT prime birth scale
--   beta_L = (3/2) * ((gd + gn) / gn)^L:
--     1. Globally prime at beta_L for every L >= 0.
--     2. Strictly non-prime at EVERY rational scale p/q < beta_L (sharp threshold).
--     3. Strictly ascending epochs (so level L+1 is composite at beta_L, prime at beta_{L+1}).
--     4. Unbounded: for every M : Nat, some concrete graph `towerGraph gd gn L` is
--        still composite at scale M (`¬ IsBetaPrime G_L M 1`), yet globally beta_L-prime.
theorem quasiprime_graph_tower {gn gd : Nat} (hgn : 0 < gn) (hgap2 : 2 * gn < gd) :
    (∀ L : Nat, IsBetaPrime (towerGraph gd gn L) (3 * (gd + gn) ^ L) (2 * gn ^ L)) ∧
    (∀ (L p q : Nat), p * (2 * gn ^ L) < 3 * q * (gd + gn) ^ L →
      ¬ IsBetaPrime (towerGraph gd gn L) p q) ∧
    (∀ L : Nat, ¬ IsBetaPrime (towerGraph gd gn (L + 1)) (3 * (gd + gn) ^ L) (2 * gn ^ L)) ∧
    (∀ M : Nat, ∃ L : Nat,
      ¬ IsBetaPrime (towerGraph gd gn L) M 1 ∧
      IsBetaPrime (towerGraph gd gn L) (3 * (gd + gn) ^ L) (2 * gn ^ L)) := by
  have hgd : 0 < gd := Nat.lt_of_le_of_lt (Nat.zero_le _) hgap2
  have hsharp : ∀ (L p q : Nat), p * (2 * gn ^ L) < 3 * q * (gd + gn) ^ L →
      ¬ IsBetaPrime (towerGraph gd gn L) p q := by
    intro L p q hlt ⟨_, hpr⟩
    have ⟨hposL, hntL, hrayL, _⟩ := tower_invariant hgn hgap2 L
    have hDPos : 0 < quadD (towerGraph gd gn L) (cutVec (towerGraph gd gn L) (towerTopCut L)) :=
      quadD_pos_of_nontrivial _ hposL hntL
    have hge := (cubic_ge_iff_rayleigh (towerGraph gd gn L) (towerTopCut L) p q).mp (hpr _ hntL)
    have h1 := Nat.mul_le_mul_left ((gd + gn) ^ L) hge
    let DL := quadD (towerGraph gd gn L) (cutVec (towerGraph gd gn L) (towerTopCut L))
    let LL := quadL (towerGraph gd gn L) (cutVec (towerGraph gd gn L) (towerTopCut L))
    have hLHS : (gd + gn) ^ L * (3 * q * DL) = (3 * q * (gd + gn) ^ L) * DL := by
      have hA : (gd + gn) ^ L * (3 * q * DL) = evalMulKV [(0, (gd + gn) ^ L), (1, 3), (2, q), (3, DL)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : (3 * q * (gd + gn) ^ L) * DL = evalMulKV [(1, 3), (2, q), (0, (gd + gn) ^ L), (3, DL)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    have hRHS : (gd + gn) ^ L * (p * LL) = (p * (2 * gn ^ L)) * DL := by
      rw [mul_lcomm0 ((gd + gn) ^ L) p LL, hrayL, ← mul_assoc0 p (2 * gn ^ L) DL]
    change (gd + gn) ^ L * (3 * q * DL) ≤ (gd + gn) ^ L * (p * LL) at h1
    rw [hLHS, hRHS] at h1
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hlt hDPos))
  refine ⟨fun L => (tower_invariant hgn hgap2 L).2.2.2, hsharp, ?_, ?_⟩
  · intro L
    apply hsharp (L + 1)
    have hasc := (quasiprime_tower_unbounded hgn hgd).1 L
    have hL : 3 * (gd + gn) ^ L * (2 * gn ^ (L + 1)) = 2 * (3 * (gd + gn) ^ L * gn ^ (L + 1)) :=
      mul_lcomm0 (3 * (gd + gn) ^ L) 2 (gn ^ (L + 1))
    have hR : 3 * (2 * gn ^ L) * (gd + gn) ^ (L + 1) = 2 * (3 * (gd + gn) ^ (L + 1) * gn ^ L) := by
      have hA : 3 * (2 * gn ^ L) * (gd + gn) ^ (L + 1) = evalMulKV [(0, 3), (1, 2), (2, gn ^ L), (3, (gd + gn) ^ (L + 1))] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      have hB : 2 * (3 * (gd + gn) ^ (L + 1) * gn ^ L) = evalMulKV [(1, 2), (0, 3), (3, (gd + gn) ^ (L + 1)), (2, gn ^ L)] := by
        dsimp only [evalMulKV]; rw [Nat.mul_one]; repeat rw [mul_assoc0]
      rw [hA, hB]; exact mul_perm rfl
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_left hasc (by decide : 0 < 2)
  · intro M
    have ⟨L, hL⟩ := (quasiprime_tower_unbounded hgn hgd).2 (2 * M)
    refine ⟨L, ?_, (tower_invariant hgn hgap2 L).2.2.2⟩
    apply hsharp L M 1
    rw [Nat.mul_one]
    have hM : M * (2 * gn ^ L) = (2 * M) * gn ^ L := by
      rw [← mul_assoc0 M 2 (gn ^ L), Nat.mul_comm M 2]
    rw [hM]; exact hL

-- ----------------------------------------------------------------------------
-- Strict Zero-Axiom Verification Audit
-- Every single theorem prints: "does not depend on any axioms"
-- ----------------------------------------------------------------------------

#print axioms two_mul_quadL_eq_full
#print axioms cutVec_orthogonal
#print axioms cubic_exact_laplacian
#print axioms depth_two_unique_exact_laplacian
#print axioms higher_depth_nonconstant_ratio
#print axioms expander_globally_prime
#print axioms universal_rayleigh_ceiling
#print axioms prime_size_ceiling
#print axioms kn_exact_rayleigh
#print axioms kn_is_prime_at_birth
#print axioms complete_prime_rigidity
#print axioms cubic_uncrossing_exact_identity
#print axioms expander_atom_uncrossing
#print axioms cubic_phase_boundary
#print axioms uncross_all_atoms
#print axioms c4_non_unique_prime_factorization
#print axioms quotient_rayleigh_renormalization
#print axioms quasiprime_two_scale_existence
#print axioms twoK3_quasiprime_witness
#print axioms quasiprime_tower_unbounded
#print axioms quasiprime_graph_tower

end SpectralPrimeOrder
