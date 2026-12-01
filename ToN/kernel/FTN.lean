/-
  FTN.lean — The Fundamental Theorem of N

  Single canonical core file. Zero proof placeholders, zero custom axioms, zero external
  dependencies (Lean 4.34.1 core).

  Structure:
    0. The Fundamental Theorem of N (Axioms = Primes)
       • Completeness: every truth `n ≥ 1` follows from `1` and the primes
       • Independence: every prime is independent of all other primes (removing even
         one prime leaves an infinite yet incomplete axiom set)
       • No Finite Axiom Set: no bounded/finite axiom set can derive all truths
       • Uniqueness: the primes are the unique complete, irredundant axiom basis
    1–7. Spin Force, Near's Law, Reachability Induction & Annihilation-Resolution
         (angles-only quaternion spins over any commutative ring `α`)
-/

open Lean.Grind

namespace Near

-- =====================================================================
-- 0. THE FUNDAMENTAL THEOREM OF N: AXIOMS = PRIMES
-- =====================================================================

/-- A prime axiom: `p ≥ 2` with no nontrivial divisors. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Truths derived from an axiom set `S` by starting from the mint `1`
    and composing one axiom at a time (`a * b`). -/
inductive Derives (S : Nat → Prop) : Nat → Prop
  | one : Derives S 1
  | step {a b : Nat} : S a → Derives S b → Derives S (a * b)

theorem derives_mono {S T : Nat → Prop} (hST : ∀ a, S a → T a) {n : Nat}
    (h : Derives S n) : Derives T n := by
  induction h with
  | one => exact Derives.one
  | step ha _ ih => exact Derives.step (hST _ ha) ih

theorem derives_mul {S : Nat → Prop} {x y : Nat}
    (hx : Derives S x) (hy : Derives S y) : Derives S (x * y) := by
  induction hx with
  | one => simpa using hy
  | step ha _ ih =>
    rw [Nat.mul_assoc]
    exact Derives.step ha ih

theorem derives_pos {S : Nat → Prop} (hpos : ∀ a, S a → 1 ≤ a) {n : Nat}
    (h : Derives S n) : 1 ≤ n := by
  induction h with
  | one => exact Nat.le_refl 1
  | step ha _ ih =>
    have h1 := hpos _ ha
    exact Nat.mul_pos h1 ih

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hnot : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n := fun h => hp ⟨hn, h⟩
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        exact Classical.byContradiction fun h =>
          hnot fun d hd => Classical.byContradiction fun hne =>
            h ⟨d, hd, fun h1 => hne (Or.inl h1), fun hn' => hne (Or.inr hn')⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero (by
        intro h0; subst h0; cases hd with | intro k hk => omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hdlt : d < n := Nat.lt_of_le_of_ne hdle hdn
      have hd2 : 2 ≤ d := by omega
      rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

/-- Euclid's lemma for `IsPrime`: if prime `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | heq
      · exact h1
      · exfalso
        apply hpa
        rw [← heq]
        exact Nat.gcd_dvd_right p a
    exact hcop.dvd_of_dvd_mul_left h

/-- **Theorem 0a (Completeness of the Primes):**
    Every truth `n ≥ 1` follows from `1` and the prime axioms, and only truths `n ≥ 1` do. -/
theorem primes_complete {n : Nat} : Derives IsPrime n ↔ 1 ≤ n := by
  constructor
  · exact derives_pos fun _ hp => Nat.le_trans (by decide : 1 ≤ 2) hp.1
  · intro hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h1 : n = 1
      · subst h1; exact Derives.one
      · have h2 : 2 ≤ n := by omega
        rcases exists_prime_dvd h2 with ⟨p, hp, hpd⟩
        rcases hpd with ⟨q, hq⟩
        have hqpos : 1 ≤ q := by
          cases q with
          | zero => simp at hq; omega
          | succ _ => exact Nat.succ_pos _
        have hqlt : q < n := by
          have hp2 : 2 ≤ p := hp.1
          calc q = 1 * q := (Nat.one_mul q).symm
            _ < 2 * q := by omega
            _ ≤ p * q := Nat.mul_le_mul_right q hp2
            _ = n := hq.symm
        rw [hq]
        exact Derives.step hp (ih q hqlt hqpos)

/-- **Theorem 0b (Prime Independence — Missing Even One Prime Breaks Completeness):**
    No prime `p` can be derived from all other primes `IsPrime \ {p}`.
    Even an infinite axiom set missing a single prime is incomplete. -/
theorem primes_independent {p : Nat} (hp : IsPrime p) :
    ¬ Derives (fun q => IsPrime q ∧ q ≠ p) p := by
  intro h
  cases h with
  | one => exact absurd hp.1 (by decide)
  | step ha hb =>
    rename_i a b
    have hda : a ∣ a * b := Nat.dvd_mul_right a b
    rcases hp.2 a hda with h1 | heq
    · have := ha.1.1; omega
    · exact ha.2 heq

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

theorem fact_pos (k : Nat) : 1 ≤ fact k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem dvd_fact {k a : Nat} (ha1 : 1 ≤ a) (hak : a ≤ k) : a ∣ fact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [fact]
    by_cases h : a = k + 1
    · subst h; exact Nat.dvd_mul_right (k + 1) (fact k)
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left (fact k) (k + 1))

theorem not_dvd_of_derives_bounded {M : Nat} {S : Nat → Prop} (hM : ∀ a, S a → a ≤ M)
    {p : Nat} (hp : IsPrime p) (hMp : M < p) :
    ∀ {n : Nat}, Derives S n → n ≠ 0 → ¬ (p ∣ n) := by
  intro n hd
  induction hd with
  | one =>
    intro _ hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.1
    omega
  | step ha hb ih =>
    rename_i a b
    intro hab hdvd
    have ha0 : a ≠ 0 := fun h0 => hab (by simp [h0])
    have hb0 : b ≠ 0 := fun h0 => hab (by simp [h0])
    rcases prime_dvd_mul hp hdvd with hpa | hpb
    · have hale : p ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hpa
      have haM : a ≤ M := hM a ha
      omega
    · exact ih hb0 hpb

/-- **Theorem 0c (No Finite / Bounded Axiom Set Is Complete):**
    Every bounded axiom set misses infinitely many primes — new prime births never stop. -/
theorem finite_axioms_incomplete (M : Nat) (S : Nat → Prop) (hM : ∀ a, S a → a ≤ M) :
    ∃ p, IsPrime p ∧ M < p ∧ ¬ Derives S p := by
  have h2 : 2 ≤ fact M + 1 := Nat.succ_le_succ (fact_pos M)
  rcases exists_prime_dvd h2 with ⟨p, hp, hpd⟩
  have hMp : M < p := by
    by_cases hle : p ≤ M
    · exfalso
      have hpf : p ∣ fact M := dvd_fact (Nat.le_trans (by decide : 1 ≤ 2) hp.1) hle
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hpf).mp hpd
      have := Nat.le_of_dvd (by decide) hp1
      have := hp.1
      omega
    · omega
  refine ⟨p, hp, hMp, fun hd => ?_⟩
  have hp0 : p ≠ 0 := by have := hp.1; omega
  exact not_dvd_of_derives_bounded hM hp hMp hd hp0 (Nat.dvd_refl p)

/-- A valid axiom set `S` consists of positive truths (`1 ≤ a`), is complete if it derives
    every `n ≥ 1`, and is irredundant if no axiom `a ∈ S` is derivable from `S \ {a}`. -/
def AxiomBasis (S : Nat → Prop) : Prop :=
  (∀ a, S a → 1 ≤ a) ∧
  (∀ n, 1 ≤ n → Derives S n) ∧
  (∀ a, S a → ¬ Derives (fun x => S x ∧ x ≠ a) a)

theorem mem_of_derives_prime {S : Nat → Prop}
    {p : Nat} (hp : IsPrime p) (hd : Derives S p) : S p := by
  generalize hn : p = n at hd
  induction hd generalizing p with
  | one => subst hn; exact absurd hp.1 (by decide)
  | step ha hb ih =>
    rename_i a b
    have hda : a ∣ p := ⟨b, hn⟩
    rcases hp.2 a hda with h1 | heq
    · subst h1
      simp only [Nat.one_mul] at hn ⊢
      exact ih hp hn
    · subst heq
      have hb1 : b = 1 := by
        have hap : 0 < a := by have := hp.1; omega
        have hmul : a * 1 = a * b := by rw [Nat.mul_one]; exact hn
        exact (Nat.eq_of_mul_eq_mul_left hap hmul).symm
      subst hb1
      simpa using ha

theorem derives_primes_below {n : Nat} (hn : 1 ≤ n) (hnp : ¬ IsPrime n) :
    Derives (fun q => IsPrime q ∧ q ≠ n) n := by
  by_cases h1 : n = 1
  · subst h1; exact Derives.one
  · have h2 : 2 ≤ n := by omega
    rcases exists_prime_dvd h2 with ⟨p, hp, hpd⟩
    rcases hpd with ⟨q, hq⟩
    have hpne : p ≠ n := fun h => hnp (h ▸ hp)
    have hqpos : 1 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ _ => exact Nat.succ_pos _
    have hqlt : q < n := by
      have hp2 : 2 ≤ p := hp.1
      calc q = 1 * q := (Nat.one_mul q).symm
        _ < 2 * q := by omega
        _ ≤ p * q := Nat.mul_le_mul_right q hp2
        _ = n := hq.symm
    have hdq : Derives IsPrime q := primes_complete.mpr hqpos
    have hdq' : Derives (fun r => IsPrime r ∧ r ≠ n) q := by
      clear hq hpne hnp h1 h2 hp hqpos
      induction hdq with
      | one => exact Derives.one
      | step hr hrest ih =>
        rename_i r rest
        have hrle : r ≤ r * rest := by
          have hrestpos : 1 ≤ rest := derives_pos (fun _ hx => Nat.le_trans (by decide : 1 ≤ 2) hx.1) hrest
          calc r = r * 1 := (Nat.mul_one r).symm
            _ ≤ r * rest := Nat.mul_le_mul_left r hrestpos
        have hrne : r ≠ n := by omega
        have hrestlt : rest < n := by
          have hr2 : 2 ≤ r := hr.1
          have hrestpos : 1 ≤ rest := derives_pos (fun _ hx => Nat.le_trans (by decide : 1 ≤ 2) hx.1) hrest
          calc rest = 1 * rest := (Nat.one_mul rest).symm
            _ < 2 * rest := by omega
            _ ≤ r * rest := Nat.mul_le_mul_right rest hr2
            _ < n := hqlt
        exact Derives.step ⟨hr, hrne⟩ (ih hrestlt)
    have hstep : Derives (fun r => IsPrime r ∧ r ≠ n) (p * q) :=
      Derives.step ⟨hp, hpne⟩ hdq'
    rwa [← hq] at hstep

/-- **Theorem 0d (Uniqueness — The Fundamental Theorem of N):**
    The primes are the ONE AND ONLY complete, irredundant axiom set for all truths `n ≥ 1`
    under composition. -/
theorem primes_unique_basis (S : Nat → Prop) :
    AxiomBasis S ↔ ∀ a, S a ↔ IsPrime a := by
  constructor
  · rintro ⟨hpos, hcomp, hirr⟩ a
    constructor
    · intro ha
      by_cases hp : IsPrime a
      · exact hp
      · exfalso
        have hda : Derives (fun q => IsPrime q ∧ q ≠ a) a := derives_primes_below (hpos a ha) hp
        have hsub : ∀ q, (IsPrime q ∧ q ≠ a) → (S q ∧ q ≠ a) := fun q ⟨hq, hne⟩ =>
          ⟨mem_of_derives_prime hq (hcomp q (Nat.le_trans (by decide : 1 ≤ 2) hq.1)), hne⟩
        exact hirr a ha (derives_mono hsub hda)
    · intro hp
      exact mem_of_derives_prime hp (hcomp a (Nat.le_trans (by decide : 1 ≤ 2) hp.1))
  · intro heq
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      exact Nat.le_trans (by decide : 1 ≤ 2) ((heq a).mp ha).1
    · intro n hn
      exact derives_mono (fun a ha => (heq a).mpr ha) (primes_complete.mpr hn)
    · intro a ha hd
      have hp : IsPrime a := (heq a).mp ha
      exact primes_independent hp (derives_mono (fun x ⟨hx, hne⟩ => ⟨(heq x).mp hx, hne⟩) hd)


-- =====================================================================
-- 1. QUATERNIONS & SPINS
-- =====================================================================

/-- A quaternion `q = w + x·i + y·j + z·k` over any commutative ring `α`. -/
@[ext]
structure Quat (α : Type) where
  w : α
  x : α
  y : α
  z : α

variable {α : Type} [CommRing α]

def qZero : Quat α := ⟨0, 0, 0, 0⟩
def qOne  : Quat α := ⟨1, 0, 0, 0⟩
def qNegOne : Quat α := ⟨-1, 0, 0, 0⟩

def qAdd (a b : Quat α) : Quat α :=
  ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩

def qSub (a b : Quat α) : Quat α :=
  ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩

def qScale (c : α) (a : Quat α) : Quat α :=
  ⟨c * a.w, c * a.x, c * a.y, c * a.z⟩

def qConj (a : Quat α) : Quat α :=
  ⟨a.w, -a.x, -a.y, -a.z⟩

/-- Pure imaginary (3D spin-axis / torque) part of a quaternion. -/
def qIm (a : Quat α) : Quat α :=
  ⟨0, a.x, a.y, a.z⟩

/-- Hamilton quaternion product: the last associative energy-preserving algebra. -/
def qMul (a b : Quat α) : Quat α :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

/-- 4D inner product `⟨a, b⟩`. -/
def qDot (a b : Quat α) : α :=
  a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z

/-- Squared norm / spin energy `‖a‖² = w² + x² + y² + z²`. -/
def qNorm2 (a : Quat α) : α := qDot a a

/-- Unnormalized continuous agreement `2·P(a ≅ b) = 1 + ⟨a, b⟩`. -/
def agree2 (a b : Quat α) : α := 1 + qDot a b

/-- A living spin particle: state `q` and purely relational reaction `r` (zero external `ωᵢ`). -/
@[ext]
structure Spin (α : Type) where
  q : Quat α
  r : Quat α

/-- Rotate a spin's state in the global 4D frame (`q ↦ q · u`), leaving reaction `r` invariant. -/
def Spin.rotate (s : Spin α) (u : Quat α) : Spin α :=
  ⟨qMul s.q u, s.r⟩

/-- A universe state: a finite ensemble of living spins (no empty `(x, y, z)` space). -/
abbrev Universe (α : Type) := List (Spin α)

def rotateUniverse : Universe α → Quat α → Universe α
  | [], _     => []
  | s :: U, u => s.rotate u :: rotateUniverse U u

/-- Total universe spin vector `Q = Σ qᵢ`. -/
def totalQ : Universe α → Quat α
  | []     => qZero
  | s :: U => qAdd s.q (totalQ U)

/-- Diagonal self-energy `S = Σ ‖qᵢ‖²` (= particle count `N` when all spins are unit). -/
def selfEnergy : Universe α → α
  | []     => 0
  | s :: U => qNorm2 s.q + selfEnergy U

/-- Sum of pair alignments of `q` against a universe. -/
def dotUniverse (q : Quat α) : Universe α → α
  | []     => 0
  | s :: U => qDot q s.q + dotUniverse q U

/-- Off-diagonal pair alignment sum `Σ_{i ≠ j} ⟨qᵢ, qⱼ⟩ = 2 · Σ_{i < j} ⟨qᵢ, qⱼ⟩`. -/
def offDiag : Universe α → α
  | []     => 0
  | s :: U => 2 * dotUniverse s.q U + offDiag U

/-- Every living spin sits on the unit energy shell `‖q‖² = 1` with unit reaction `‖r‖² = 1`. -/
def AllUnit : Universe α → Prop
  | []     => True
  | s :: U => qNorm2 s.q = 1 ∧ qNorm2 s.r = 1 ∧ AllUnit U

-- Core quaternion algebra identities

theorem qMul_assoc (a b c : Quat α) :
    qMul (qMul a b) c = qMul a (qMul b c) := by
  ext <;> simp only [qMul] <;> grind

theorem qAdd_mul_right (a b u : Quat α) :
    qMul (qAdd a b) u = qAdd (qMul a u) (qMul b u) := by
  ext <;> simp only [qMul, qAdd] <;> grind

theorem qZero_mul (u : Quat α) : qMul qZero u = qZero := by
  ext <;> simp only [qMul, qZero] <;> grind

theorem norm2_mul (a b : Quat α) :
    qNorm2 (qMul a b) = qNorm2 a * qNorm2 b := by
  simp only [qNorm2, qDot, qMul]
  grind

theorem unit_turn_preserves_norm2 (e q : Quat α)
    (he : qNorm2 e = 1) (hq : qNorm2 q = 1) :
    qNorm2 (qMul e q) = 1 := by
  rw [norm2_mul, he, hq]
  grind

theorem dot_right_relativity (a b u : Quat α) (hu : qNorm2 u = 1) :
    qDot (qMul a u) (qMul b u) = qDot a b := by
  have h : qDot (qMul a u) (qMul b u) = qDot a b * qNorm2 u := by
    simp only [qDot, qMul, qNorm2]
    grind
  rw [h, hu]
  grind

theorem totalQ_rotate (U : Universe α) (u : Quat α) :
    totalQ (rotateUniverse U u) = qMul (totalQ U) u := by
  induction U with
  | nil => simp only [rotateUniverse, totalQ, qZero_mul]
  | cons s U ih =>
    simp only [rotateUniverse, totalQ, Spin.rotate, ih, qAdd_mul_right]

theorem selfEnergy_rotate (U : Universe α) (u : Quat α) (hu : qNorm2 u = 1) :
    selfEnergy (rotateUniverse U u) = selfEnergy U := by
  induction U with
  | nil => rfl
  | cons s U ih =>
    simp only [rotateUniverse, selfEnergy, Spin.rotate, norm2_mul, hu, ih]
    grind

-- =====================================================================
-- 2. LAW I: THE SPIN FORCE (LOCAL BONDING, HALF-SPINOR, RELATIVITY)
-- =====================================================================

/-- Exact `O(N)` `P¹` unification field: `2·Qᵢ^(P¹) = Σ_j (1 + ⟨qᵢ, qⱼ⟩)·qⱼ = Q + M·qᵢ`. -/
def p1Field2 (qi : Quat α) : Universe α → Quat α
  | []     => qZero
  | s :: U => qAdd (qScale (agree2 qi s.q) s.q) (p1Field2 qi U)

/-- Correlation tensor field: `Qᵢ^(E) = Σ_j ⟨qᵢ, qⱼ⟩·qⱼ = M·qᵢ`. -/
def eField (qi : Quat α) : Universe α → Quat α
  | []     => qZero
  | s :: U => qAdd (qScale (qDot qi s.q) s.q) (eField qi U)

/-- Agreement-squared local-bonding field: `4·Qᵢ^(P²) = Σ_j (1 + ⟨qᵢ, qⱼ⟩)²·qⱼ`. -/
def p2Field4 (qi : Quat α) : Universe α → Quat α
  | []     => qZero
  | s :: U =>
      let w := agree2 qi s.q
      qAdd (qScale (w * w) s.q) (p2Field4 qi U)

/-- Exact `O(N)` decomposition: `2·Qᵢ^(P¹) = Q + M·qᵢ`. -/
theorem p1Field2_eq_totalQ_add_eField (qi : Quat α) (U : Universe α) :
    p1Field2 qi U = qAdd (totalQ U) (eField qi U) := by
  induction U with
  | nil => ext <;> simp only [p1Field2, totalQ, eField, qAdd, qZero] <;> grind
  | cons s U ih =>
    simp only [p1Field2, totalQ, eField, agree2, ih]
    ext <;> simp only [qAdd, qScale] <;> grind

theorem torque_right_relativity_core (r F qi u : Quat α) (hu : qNorm2 u = 1) :
    qMul (qMul r (qMul F u)) (qConj (qMul qi u)) = qMul (qMul r F) (qConj qi) := by
  have hStep : qMul (qMul r (qMul F u)) (qConj (qMul qi u)) =
      qScale (qNorm2 u) (qMul (qMul r F) (qConj qi)) := by
    ext <;> simp only [qMul, qConj, qScale, qNorm2, qDot] <;> grind
  rw [hStep, hu]
  ext <;> simp only [qScale] <;> grind

theorem p1Field2_rotate (qi u : Quat α) (U : Universe α) (hu : qNorm2 u = 1) :
    p1Field2 (qMul qi u) (rotateUniverse U u) = qMul (p1Field2 qi U) u := by
  induction U with
  | nil => ext <;> simp only [rotateUniverse, p1Field2, qMul, qZero] <;> grind
  | cons s U ih =>
    simp only [rotateUniverse, p1Field2, Spin.rotate, agree2]
    rw [dot_right_relativity qi s.q u hu, ih]
    ext <;> simp only [qAdd, qScale, qMul] <;> grind

theorem p2Field4_rotate (qi u : Quat α) (U : Universe α) (hu : qNorm2 u = 1) :
    p2Field4 (qMul qi u) (rotateUniverse U u) = qMul (p2Field4 qi U) u := by
  induction U with
  | nil => ext <;> simp only [rotateUniverse, p2Field4, qMul, qZero] <;> grind
  | cons s U ih =>
    simp only [rotateUniverse, p2Field4, Spin.rotate, agree2]
    rw [dot_right_relativity qi s.q u hu, ih]
    ext <;> simp only [qAdd, qScale, qMul] <;> grind

/-- Exact 4D Right-Relativity of `P¹` Spin Force torque. -/
theorem p1_torque_right_relativity (r qi u : Quat α) (U : Universe α) (hu : qNorm2 u = 1) :
    qIm (qMul (qMul r (p1Field2 (qMul qi u) (rotateUniverse U u))) (qConj (qMul qi u))) =
    qIm (qMul (qMul r (p1Field2 qi U)) (qConj qi)) := by
  rw [p1Field2_rotate qi u U hu, torque_right_relativity_core r (p1Field2 qi U) qi u hu]

/-- Exact 4D Right-Relativity of `P²` Spin Force torque. -/
theorem p2_torque_right_relativity (r qi u : Quat α) (U : Universe α) (hu : qNorm2 u = 1) :
    qIm (qMul (qMul r (p2Field4 (qMul qi u) (rotateUniverse U u))) (qConj (qMul qi u))) =
    qIm (qMul (qMul r (p2Field4 qi U)) (qConj qi)) := by
  rw [p2Field4_rotate qi u U hu, torque_right_relativity_core r (p2Field4 qi U) qi u hu]

/-- Lone-particle isolation: with no neighbors, `P¹` and `P²` torque vanish identically. -/
theorem p1_isolation (r qi : Quat α) :
    qIm (qMul (qMul r (p1Field2 qi [])) (qConj qi)) = qZero := by
  ext <;> simp only [p1Field2, qIm, qMul, qConj, qZero] <;> grind

/-- Half-angle birth spinor: `(1 + r)² = ‖1 + r‖² · r` with `‖1 + r‖² = 2(1 + r.w)`. -/
theorem half_spinor_square (r : Quat α) (hr : qNorm2 r = 1) :
    qMul (qAdd qOne r) (qAdd qOne r) = qScale (2 * (1 + r.w)) r := by
  simp only [qNorm2, qDot] at hr
  ext <;> simp only [qMul, qAdd, qOne, qScale] <;> grind

-- =====================================================================
-- 3. LAW II: NEAR'S LAW (N × N TABLE, BIRTH, MIRROR DEATH, ANNIHILATION)
-- =====================================================================

theorem norm2_add (a b : Quat α) :
    qNorm2 (qAdd a b) = qNorm2 a + qNorm2 b + 2 * qDot a b := by
  simp only [qNorm2, qDot, qAdd]
  grind

theorem norm2_sub (a b : Quat α) :
    qNorm2 (qSub a b) = qNorm2 a + qNorm2 b - 2 * qDot a b := by
  simp only [qNorm2, qDot, qSub]
  grind

theorem dot_totalQ (q : Quat α) (U : Universe α) :
    qDot q (totalQ U) = dotUniverse q U := by
  induction U with
  | nil => simp only [totalQ, dotUniverse, qDot, qZero]; grind
  | cons s U ih =>
    simp only [totalQ, dotUniverse, ← ih, qDot, qAdd]
    grind

/-- The N × N Table Theorem: `‖Q‖² = S + OffDiag` for every universe state. -/
theorem table_split (U : Universe α) :
    qNorm2 (totalQ U) = selfEnergy U + offDiag U := by
  induction U with
  | nil => simp only [totalQ, selfEnergy, offDiag, qNorm2, qDot, qZero]; grind
  | cons s U ih =>
    simp only [totalQ, selfEnergy, offDiag]
    rw [norm2_add, dot_totalQ, ih]
    grind

/-- Exact Birth Shell: `‖Q + q‖² = ‖Q‖² ↔ 2⟨Q, q⟩ + ‖q‖² = 0`. -/
theorem birth_shell_iff (Q q : Quat α) :
    qNorm2 (qAdd Q q) = qNorm2 Q ↔ 2 * qDot Q q + qNorm2 q = 0 := by
  rw [norm2_add]
  constructor <;> intro h <;> grind

/-- Exact Mirror Death Shell: `‖Q - q‖² = ‖Q‖² ↔ 2⟨Q, q⟩ = ‖q‖²`. -/
theorem death_shell_iff (Q q : Quat α) :
    qNorm2 (qSub Q q) = qNorm2 Q ↔ 2 * qDot Q q = qNorm2 q := by
  rw [norm2_sub]
  constructor <;> intro h <;> grind

-- =====================================================================
-- 4. THE INDUCTIVE UNIVERSE: LEGAL MOVES (`Step`) & INDUCTION (`Reachable`)
-- =====================================================================

/-- Simultaneous unit Euler spin turn across all living spins (Spin Force move). -/
inductive SpinTurn : Universe α → Universe α → Prop where
  | nil : SpinTurn [] []
  | cons (e : Quat α) (s : Spin α) (U U' : Universe α) :
      qNorm2 e = 1 →
      SpinTurn U U' →
      SpinTurn (s :: U) (⟨qMul e s.q, s.r⟩ :: U')

/-- Structural removal of one spin `s` from a universe (order-preserving, index-free). -/
inductive RemoveOne (s : Spin α) : Universe α → Universe α → Prop where
  | here (U : Universe α) : RemoveOne s (s :: U) U
  | there (y : Spin α) {U U' : Universe α} :
      RemoveOne s U U' → RemoveOne s (y :: U) (y :: U')

/-- **The Legal Moves of N (`Step U U'`):**
    Every transition of a universe is strictly one of:
      1. `spin`       — Law I (Spin Force): unit Euler rotation of every living spin
      2. `birth`      — Law II (Near's Law): energy-neutral unit birth on `2⟨Q, q⟩ + 1 = 0`
      3. `death`      — Law II (Near's Law): energy-neutral mirror death on `2⟨Q, q⟩ = ‖q‖²`
      4. `annihilate` — Law II (Near's Law): exact opposite pair `qₐ + q_b = 0` vanishes -/
inductive Step : Universe α → Universe α → Prop where
  | spin {U U' : Universe α} :
      SpinTurn U U' →
      Step U U'
  | birth {U : Universe α} (s : Spin α) :
      qNorm2 s.q = 1 →
      qNorm2 s.r = 1 →
      2 * qDot (totalQ U) s.q + qNorm2 s.q = 0 →
      Step U (s :: U)
  | death {U U' : Universe α} (s : Spin α) :
      RemoveOne s U U' →
      2 * qDot (totalQ U) s.q = qNorm2 s.q →
      Step U U'
  | annihilate {U U₁ U₂ : Universe α} (sa sb : Spin α) :
      RemoveOne sa U U₁ →
      RemoveOne sb U₁ U₂ →
      qAdd sa.q sb.q = qZero →
      Step U U₂

/-- **The Induction Rule of N (`Reachable U₀ U`):**
    `U` is reachable from `U₀` by a finite sequence of legal Spin Force & Near's Law moves.
    Its eliminator `Reachable.rec` IS induction over all law-abiding universe histories! -/
inductive Reachable (U₀ : Universe α) : Universe α → Prop where
  | refl : Reachable U₀ U₀
  | step {U U' : Universe α} : Reachable U₀ U → Step U U' → Reachable U₀ U'

-- =====================================================================
-- 5. FUNDAMENTAL THEOREMS PROVED DIRECTLY BY NEAR'S INDUCTION RULE
-- =====================================================================

theorem removeOne_totalQ {s : Spin α} {U U' : Universe α} (h : RemoveOne s U U') :
    totalQ U = qAdd s.q (totalQ U') := by
  induction h with
  | here U => rfl
  | there y _ ih =>
    simp only [totalQ, ih]
    ext <;> simp only [qAdd] <;> grind

theorem removeOne_selfEnergy {s : Spin α} {U U' : Universe α} (h : RemoveOne s U U') :
    selfEnergy U = qNorm2 s.q + selfEnergy U' := by
  induction h with
  | here U => rfl
  | there y _ ih =>
    simp only [selfEnergy, ih]
    grind

theorem removeOne_allUnit {s : Spin α} {U U' : Universe α} (h : RemoveOne s U U')
    (hu : AllUnit U) : qNorm2 s.q = 1 ∧ AllUnit U' := by
  induction h with
  | here U => exact ⟨hu.1, hu.2.2⟩
  | there y _ ih =>
    have ⟨hs, hU'⟩ := ih hu.2.2
    exact ⟨hs, hu.1, hu.2.1, hU'⟩

theorem removeOne_rotate {s : Spin α} {U U' : Universe α} (h : RemoveOne s U U') (u : Quat α) :
    RemoveOne (s.rotate u) (rotateUniverse U u) (rotateUniverse U' u) := by
  induction h with
  | here U => exact RemoveOne.here (rotateUniverse U u)
  | there y _ ih => exact RemoveOne.there (y.rotate u) ih

theorem spinTurn_allUnit {U U' : Universe α} (h : SpinTurn U U') (hu : AllUnit U) :
    AllUnit U' := by
  induction h with
  | nil => trivial
  | cons e s U U' he _ ih =>
    exact ⟨unit_turn_preserves_norm2 e s.q he hu.1, hu.2.1, ih hu.2.2⟩

/-- **Theorem 5a (Eternal Unit Energy by Induction):**
    Starting from unit spins, EVERY reachable universe state (after arbitrarily many
    Spin Force turns, Births, Mirror Deaths, and Pair Annihilations) keeps every spin unit! -/
theorem reachable_allUnit {U₀ U : Universe α} (hR : Reachable U₀ U) (h0 : AllUnit U₀) :
    AllUnit U := by
  induction hR with
  | refl => exact h0
  | step _ hStep ih =>
    cases hStep with
    | spin hTurn => exact spinTurn_allUnit hTurn ih
    | birth s hq hr _ => exact ⟨hq, hr, ih⟩
    | death s hRem _ => exact (removeOne_allUnit hRem ih).2
    | annihilate sa sb hA hB _ =>
      exact (removeOne_allUnit hB (removeOne_allUnit hA ih).2).2

/-- **Theorem 5b (Exact `‖Q‖²` Conservation across Birth, Mirror Death, and Annihilation):** -/
theorem birth_preserves_totalQ_norm2 {U : Universe α} (s : Spin α)
    (hShell : 2 * qDot (totalQ U) s.q + qNorm2 s.q = 0) :
    qNorm2 (totalQ (s :: U)) = qNorm2 (totalQ U) := by
  have hComm : totalQ (s :: U) = qAdd (totalQ U) s.q := by
    ext <;> simp only [totalQ, qAdd] <;> grind
  rw [hComm]
  exact (birth_shell_iff (totalQ U) s.q).2 hShell

theorem death_preserves_totalQ_norm2 {U U' : Universe α} (s : Spin α)
    (hRem : RemoveOne s U U') (hShell : 2 * qDot (totalQ U) s.q = qNorm2 s.q) :
    qNorm2 (totalQ U') = qNorm2 (totalQ U) := by
  have hSub : totalQ U' = qSub (totalQ U) s.q := by
    have hQ := removeOne_totalQ hRem
    have hw := congrArg Quat.w hQ
    have hx := congrArg Quat.x hQ
    have hy := congrArg Quat.y hQ
    have hz := congrArg Quat.z hQ
    ext <;> simp only [qAdd, qSub] at hw hx hy hz ⊢ <;> grind
  rw [hSub]
  exact (death_shell_iff (totalQ U) s.q).2 hShell

theorem annihilate_preserves_totalQ {U U₁ U₂ : Universe α} (sa sb : Spin α)
    (hA : RemoveOne sa U U₁) (hB : RemoveOne sb U₁ U₂) (hOpp : qAdd sa.q sb.q = qZero) :
    totalQ U₂ = totalQ U := by
  have h1 := removeOne_totalQ hA
  have h2 := removeOne_totalQ hB
  rw [h2] at h1
  have hw := congrArg Quat.w h1; have hwo := congrArg Quat.w hOpp
  have hx := congrArg Quat.x h1; have hxo := congrArg Quat.x hOpp
  have hy := congrArg Quat.y h1; have hyo := congrArg Quat.y hOpp
  have hz := congrArg Quat.z h1; have hzo := congrArg Quat.z hOpp
  ext <;> simp only [qAdd, qZero] at hw hwo hx hxo hy hyo hz hzo ⊢ <;> grind

/-- **Theorem 5c (SpinTurn Commutes with 4D Rotation — via Quaternion Associativity!):** -/
theorem spinTurn_right_relativity {U U' : Universe α} (h : SpinTurn U U') (u : Quat α) :
    SpinTurn (rotateUniverse U u) (rotateUniverse U' u) := by
  induction h with
  | nil => exact SpinTurn.nil
  | cons e s U U' he _ ih =>
    simp only [rotateUniverse, Spin.rotate]
    rw [qMul_assoc e s.q u]
    exact SpinTurn.cons e (s.rotate u) (rotateUniverse U u) (rotateUniverse U' u) he ih

/-- **Theorem 5d (Every Single Legal Step of N Is 4D Origin-Free Relative):** -/
theorem step_right_relativity {U U' : Universe α} (h : Step U U')
    (u : Quat α) (hu : qNorm2 u = 1) :
    Step (rotateUniverse U u) (rotateUniverse U' u) := by
  cases h with
  | spin hTurn =>
    exact Step.spin (spinTurn_right_relativity hTurn u)
  | birth s hq hr hShell =>
    simp only [rotateUniverse]
    apply Step.birth (s.rotate u)
    · simp only [Spin.rotate, norm2_mul, hq, hu]; grind
    · exact hr
    · simp only [Spin.rotate, totalQ_rotate, dot_right_relativity _ _ u hu, norm2_mul, hu]
      grind
  | death s hRem hShell =>
    apply Step.death (s.rotate u) (removeOne_rotate hRem u)
    simp only [Spin.rotate, totalQ_rotate, dot_right_relativity _ _ u hu, norm2_mul, hu]
    grind
  | annihilate sa sb hA hB hOpp =>
    apply Step.annihilate (sa.rotate u) (sb.rotate u)
      (removeOne_rotate hA u) (removeOne_rotate hB u)
    simp only [Spin.rotate, ← qAdd_mul_right, hOpp, qZero_mul]

/-- **Theorem 5e (Global 4D Right-Relativity of All Universe Histories by Induction):**
    If ANY history of turns, births, mirror deaths, and annihilations carries `U₀` to `U`,
    then rotating the entire universe by any unit spin `u ∈ S³` gives a valid history
    carrying `U₀ · u` to `U · u`! -/
theorem reachable_right_relativity {U₀ U : Universe α} (hR : Reachable U₀ U)
    (u : Quat α) (hu : qNorm2 u = 1) :
    Reachable (rotateUniverse U₀ u) (rotateUniverse U u) := by
  induction hR with
  | refl => exact Reachable.refl
  | step _ hStep ih =>
    exact Reachable.step ih (step_right_relativity hStep u hu)

/-- **Theorem 5f (Derived Annihilation-Driven Birth — Compression with Exact `‖Q‖²` Conservation):**
    Annihilating an opposite pair (`qₐ + q_b = 0`) and birthing a composite unit spin `sc`
    on the Birth Shell is ALREADY reachable from Near's two primitive moves (`Step.annihilate`
    then `Step.birth`):
      • `‖Q‖²` stays strictly conserved
      • `selfEnergy` compresses strictly by 1 (`N ↦ N - 1`, 2 opposing spins → 1 composite spin)
      • unit energy (`AllUnit`) and 4D right-relativity hold automatically! -/
theorem reachable_annihilate_birth {U U₁ U₂ : Universe α} (sa sb sc : Spin α)
    (hA : RemoveOne sa U U₁)
    (hB : RemoveOne sb U₁ U₂)
    (hOpp : qAdd sa.q sb.q = qZero)
    (hq : qNorm2 sc.q = 1)
    (hr : qNorm2 sc.r = 1)
    (hShell : 2 * qDot (totalQ U) sc.q + qNorm2 sc.q = 0) :
    Reachable U (sc :: U₂) := by
  have hQ : totalQ U₂ = totalQ U := annihilate_preserves_totalQ sa sb hA hB hOpp
  have h1 : Reachable U U₂ := Reachable.step Reachable.refl (Step.annihilate sa sb hA hB hOpp)
  have hShell₂ : 2 * qDot (totalQ U₂) sc.q + qNorm2 sc.q = 0 := by rw [hQ]; exact hShell
  exact Reachable.step h1 (Step.birth sc hq hr hShell₂)

theorem annihilate_birth_preserves_totalQ_norm2 {U U₁ U₂ : Universe α} (sa sb sc : Spin α)
    (hA : RemoveOne sa U U₁)
    (hB : RemoveOne sb U₁ U₂)
    (hOpp : qAdd sa.q sb.q = qZero)
    (hShell : 2 * qDot (totalQ U) sc.q + qNorm2 sc.q = 0) :
    qNorm2 (totalQ (sc :: U₂)) = qNorm2 (totalQ U) := by
  have hQ : totalQ U₂ = totalQ U := annihilate_preserves_totalQ sa sb hA hB hOpp
  have hShell₂ : 2 * qDot (totalQ U₂) sc.q + qNorm2 sc.q = 0 := by rw [hQ]; exact hShell
  rw [birth_preserves_totalQ_norm2 sc hShell₂, hQ]

theorem annihilate_birth_compresses_selfEnergy {U U₁ U₂ : Universe α} (sa sb sc : Spin α)
    (hA : RemoveOne sa U U₁)
    (hB : RemoveOne sb U₁ U₂)
    (hUnit : AllUnit U)
    (hq : qNorm2 sc.q = 1) :
    selfEnergy (sc :: U₂) + 1 = selfEnergy U := by
  have ⟨hsa, hU₁⟩ := removeOne_allUnit hA hUnit
  have ⟨hsb, _⟩ := removeOne_allUnit hB hU₁
  have hS1 := removeOne_selfEnergy hA
  have hS2 := removeOne_selfEnergy hB
  simp only [selfEnergy, hq]
  rw [hS1, hS2, hsa, hsb]
  grind

-- =====================================================================
-- 6. COMPUTATION INSIDE N: BOOLEAN SPINS & EXACT k-SAT / 3-SAT EMBEDDING
-- =====================================================================

/-- Embed a Boolean switch into the two opposite poles `+1` (ON) and `-1` (OFF) on `S³`. -/
def boolSpin : Bool → Quat α
  | true  => qOne
  | false => qNegOne

theorem boolSpin_unit (b : Bool) : qNorm2 (boolSpin (α := α) b) = 1 := by
  cases b <;> simp only [boolSpin, qNorm2, qDot, qOne, qNegOne] <;> grind

/-- `NOT` is literally multiplying by the opposite pole `-1`. -/
theorem boolSpin_not (b : Bool) :
    qMul qNegOne (boolSpin (α := α) b) = boolSpin (α := α) (!b) := by
  cases b <;> ext <;> simp only [boolSpin, qMul, qOne, qNegOne] <;> grind

/-- Exact agreement `2·P(a ≅ b)`: `2` when switches match, `0` when opposite. -/
theorem boolSpin_agree_same (b : Bool) :
    agree2 (boolSpin (α := α) b) (boolSpin (α := α) b) = 2 := by
  cases b <;> simp only [boolSpin, agree2, qDot, qOne, qNegOne] <;> grind

theorem boolSpin_agree_opp (b : Bool) :
    agree2 (boolSpin (α := α) b) (boolSpin (α := α) (!b)) = 0 := by
  cases b <;> simp only [boolSpin, agree2, qDot, qOne, qNegOne] <;> grind

/-- A literal in a k-SAT clause: switch index `var` and polarity (`true` = ON, `false` = OFF). -/
structure SatLit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

abbrev SatClause := List SatLit
abbrev SatCNF := List SatClause

def SatLit.eval (asn : Nat → Bool) (l : SatLit) : Bool :=
  if l.pos then asn l.var else !(asn l.var)

def SatClause.eval (asn : Nat → Bool) : SatClause → Bool
  | []      => false
  | l :: ls => l.eval asn || SatClause.eval asn ls

def SatCNF.eval (asn : Nat → Bool) : SatCNF → Bool
  | []      => true
  | c :: cs => c.eval asn && SatCNF.eval asn cs

/-- Signed integer spin `w`-coordinate (`+1` for ON, `-1` for OFF) over `ℤ`. -/
def spinSign : Bool → Int
  | true  => 1
  | false => -1

def clauseLitField (asn : Nat → Bool) : SatClause → Quat Int
  | []      => qZero
  | l :: ls => qAdd (boolSpin (l.eval asn)) (clauseLitField asn ls)

/-- **Spin Force field on a compiled k-SAT clause spin:**
    `F_C = (Σ_{l ∈ C} q_l) + (|C| - 1)·(+1)`.
    For 3-SAT (`|C| = 3`), bias is `+2`:
      • all 3 switches fail → `(-1) + (-1) + (-1) + 2 = -1` (pulls strictly to OFF!)
      • ≥ 1 switch passes   → `≥ +1` (pulls strictly to ON!) -/
def clauseField (asn : Nat → Bool) (c : SatClause) : Quat Int :=
  qAdd (clauseLitField asn c) (qScale ((c.length : Int) - 1) qOne)

theorem clauseLitField_w_lb (asn : Nat → Bool) (c : SatClause) :
    -(c.length : Int) ≤ (clauseLitField asn c).w := by
  induction c with
  | nil => simp [clauseLitField, qZero]
  | cons l ls ih =>
    simp only [clauseLitField, qAdd, List.length_cons]
    cases l.eval asn <;> simp [boolSpin, qOne, qNegOne] <;> omega

theorem clauseField_w_of_false (asn : Nat → Bool) (c : SatClause)
    (h : c.eval asn = false) :
    (clauseField asn c).w = -1 := by
  have hsum : (clauseLitField asn c).w = -(c.length : Int) := by
    induction c with
    | nil => simp [clauseLitField, qZero]
    | cons l ls ih =>
      simp only [SatClause.eval, Bool.or_eq_false_iff] at h
      simp only [clauseLitField, qAdd, List.length_cons, h.1, boolSpin, qNegOne, ih h.2]
      omega
  simp only [clauseField, qAdd, qScale, qOne, hsum]
  omega

theorem clauseField_w_of_true (asn : Nat → Bool) (c : SatClause)
    (h : c.eval asn = true) :
    1 ≤ (clauseField asn c).w := by
  have hsum : -(c.length : Int) + 2 ≤ (clauseLitField asn c).w := by
    induction c with
    | nil => simp [SatClause.eval] at h
    | cons l ls ih =>
      simp only [SatClause.eval, Bool.or_eq_true] at h
      simp only [clauseLitField, qAdd, List.length_cons]
      cases h with
      | inl hl =>
        have hlb := clauseLitField_w_lb asn ls
        simp only [hl, boolSpin, qOne]
        omega
      | inr hls =>
        have hih := ih hls
        cases l.eval asn <;> simp [boolSpin, qOne, qNegOne] <;> omega
  simp only [clauseField, qAdd, qScale, qOne]
  omega

/-- **Theorem 6a (Exact k-SAT Clause Spin-Force Theorem):**
    The Spin Force field on ANY k-SAT clause spin points strictly toward `+1` (`w ≥ 1`)
    iff the clause is satisfied, and equals `-1` iff violated (never zero!). -/
theorem clauseField_pos_iff_eval (asn : Nat → Bool) (c : SatClause) :
    1 ≤ (clauseField asn c).w ↔ c.eval asn = true := by
  constructor
  · intro hPos
    cases he : c.eval asn with
    | true => rfl
    | false =>
      have hNeg := clauseField_w_of_false asn c he
      omega
  · exact clauseField_w_of_true asn c

def cnfSumField (asn : Nat → Bool) : SatCNF → Quat Int
  | []      => qZero
  | c :: cs => qAdd (boolSpin (c.eval asn)) (cnfSumField asn cs)

/-- **Spin Force field on the top-level CNF verdict spin:**
    `F_CNF = (Σ_{C ∈ F} q_C) - (|F| - 1)·(+1)`. -/
def cnfField (asn : Nat → Bool) (f : SatCNF) : Quat Int :=
  qSub (cnfSumField asn f) (qScale ((f.length : Int) - 1) qOne)

theorem cnfSumField_w_ub (asn : Nat → Bool) (f : SatCNF) :
    (cnfSumField asn f).w ≤ (f.length : Int) := by
  induction f with
  | nil => simp [cnfSumField, qZero]
  | cons c cs ih =>
    simp only [cnfSumField, qAdd, List.length_cons]
    cases c.eval asn <;> simp [boolSpin, qOne, qNegOne] <;> omega

/-- **Theorem 6b (Exact Forward Checking = NP Verifier in Spin Force):**
    A CNF / 3-SAT formula `F` is satisfied by switch assignment `asn` iff its compiled
    verdict Spin Force field points strictly toward `+1` (`w ≥ 1`); if even ONE clause
    fails, the verdict field is strictly negative (`≤ -1`). -/
theorem cnfField_pos_iff_eval (asn : Nat → Bool) (f : SatCNF) :
    1 ≤ (cnfField asn f).w ↔ f.eval asn = true := by
  constructor
  · intro hPos
    induction f with
    | nil => rfl
    | cons c cs ih =>
      simp only [cnfField, cnfSumField, qAdd, qSub, qScale, qOne, List.length_cons] at hPos
      cases hc : c.eval asn with
      | false =>
        have hub := cnfSumField_w_ub asn cs
        simp only [hc, boolSpin, qNegOne] at hPos
        omega
      | true =>
        simp only [hc, boolSpin, qOne] at hPos
        have hcs : SatCNF.eval asn cs = true := ih (by
          simp only [cnfField, qSub, qScale, qOne]; omega)
        simp [SatCNF.eval, hc, hcs]
  · intro hTrue
    have hsum : (cnfSumField asn f).w = (f.length : Int) := by
      induction f with
      | nil => simp [cnfSumField, qZero]
      | cons c cs ih =>
        simp only [SatCNF.eval, Bool.and_eq_true] at hTrue
        simp only [cnfSumField, qAdd, List.length_cons, hTrue.1, boolSpin, qOne, ih hTrue.2]
        omega
    simp only [cnfField, qSub, qScale, qOne, hsum]
    omega

/-- Concrete tiny 3-SAT example: 3 switches `(x0, x1, x2)` and 7 clauses whose ONLY
    solution is `(OFF, OFF, ON)`. Checking `(OFF, OFF, ON)` is instantaneous (`rfl`). -/
def toy3SAT : SatCNF :=
  [ [⟨0, true⟩,  ⟨1, true⟩,  ⟨2, true⟩],
    [⟨0, true⟩,  ⟨1, false⟩, ⟨2, true⟩],
    [⟨0, false⟩, ⟨1, true⟩,  ⟨2, true⟩],
    [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩],
    [⟨0, true⟩,  ⟨1, false⟩, ⟨2, false⟩],
    [⟨0, false⟩, ⟨1, true⟩,  ⟨2, false⟩],
    [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩] ]

def toySolution : Nat → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | _ => false

theorem toy3SAT_checked_by_spin_force :
    1 ≤ (cnfField toySolution toy3SAT).w := by
  exact (cnfField_pos_iff_eval toySolution toy3SAT).2 rfl

-- =====================================================================
-- 7. CONTRADICTION = PAIR ANNIHILATION → RESOLUTION BIRTH
-- =====================================================================

/-- **Theorem 7a (Contradiction IS Exact Pair Annihilation):**
    For EVERY switch assignment `asn` and EVERY variable `v`, the opposing literal spins
    `+v` and `−v` sum identically to `0` (`q_+v + q_-v = qZero`) — regardless of whether `v`
    is ON or OFF! A logical contradiction is literally a Near's Law pair annihilation. -/
theorem contradiction_is_annihilation (asn : Nat → Bool) (v : Nat) :
    qAdd (boolSpin (α := α) (SatLit.eval asn ⟨v, true⟩))
         (boolSpin (α := α) (SatLit.eval asn ⟨v, false⟩)) = qZero := by
  cases h : asn v <;> ext <;>
    simp only [SatLit.eval, h, Bool.not_true, Bool.not_false, boolSpin, qAdd, qOne, qNegOne, qZero] <;>
    grind

theorem clauseLitField_append (asn : Nat → Bool) (a b : SatClause) :
    clauseLitField asn (a ++ b) = qAdd (clauseLitField asn a) (clauseLitField asn b) := by
  induction a with
  | nil => ext <;> simp only [List.nil_append, clauseLitField, qAdd, qZero] <;> grind
  | cons l ls ih =>
    simp only [List.cons_append, clauseLitField, ih]
    ext <;> simp only [qAdd] <;> grind

/-- **Theorem 7b (Exact Field Cancellation — Annihilating `+v` and `−v` Births the Resolvent):**
    Adding the literal Spin Force fields of two conflicting clauses `(+v ∨ A)` and `(−v ∨ B)`
    cancels the opposing pivot spins identically to `qZero`, leaving EXACTLY the literal
    Spin Force field of the birthed composite constraint `A ++ B`! -/
theorem annihilation_yields_resolvent_field (asn : Nat → Bool) (v : Nat) (a b : SatClause) :
    qAdd (clauseLitField asn (⟨v, true⟩ :: a)) (clauseLitField asn (⟨v, false⟩ :: b)) =
    clauseLitField asn (a ++ b) := by
  have hAnn := contradiction_is_annihilation (α := Int) asn v
  rw [clauseLitField_append]
  simp only [clauseLitField]
  have hw := congrArg Quat.w hAnn
  have hx := congrArg Quat.x hAnn
  have hy := congrArg Quat.y hAnn
  have hz := congrArg Quat.z hAnn
  ext <;> simp only [qAdd, qZero] at hw hx hy hz ⊢ <;> grind

theorem satClause_eval_append (asn : Nat → Bool) (a b : SatClause) :
    SatClause.eval asn (a ++ b) = (SatClause.eval asn a || SatClause.eval asn b) := by
  induction a with
  | nil => simp [SatClause.eval]
  | cons l ls ih => simp [SatClause.eval, ih, Bool.or_assoc]

/-- **Theorem 7c (Soundness of Annihilation-Driven Birth):**
    Whenever both conflicting clauses `(+v ∨ A)` and `(−v ∨ B)` are satisfied under Spin Force
    (`w ≥ 1`), the birthed residual clause `A ++ B` is guaranteed satisfied (`w ≥ 1`). -/
theorem resolution_birth_sound (asn : Nat → Bool) (v : Nat) (a b : SatClause)
    (h1 : 1 ≤ (clauseField asn (⟨v, true⟩ :: a)).w)
    (h2 : 1 ≤ (clauseField asn (⟨v, false⟩ :: b)).w) :
    1 ≤ (clauseField asn (a ++ b)).w := by
  have he1 : SatClause.eval asn (⟨v, true⟩ :: a) = true := (clauseField_pos_iff_eval asn _).1 h1
  have he2 : SatClause.eval asn (⟨v, false⟩ :: b) = true := (clauseField_pos_iff_eval asn _).1 h2
  apply (clauseField_pos_iff_eval asn (a ++ b)).2
  rw [satClause_eval_append]
  simp only [SatClause.eval, SatLit.eval] at he1 he2
  cases hv : asn v <;> simp [hv] at he1 he2 ⊢
  · exact Or.inl he1
  · exact Or.inr he2

/-- **Theorem 7d (Complete Annihilation = Pure Contradiction `⊥`):**
    If two unit clauses `[+v]` and `[−v]` annihilate completely into the empty clause `[]`,
    its Spin Force field is locked strictly at `w = -1` — unsatisfiable by ANY assignment! -/
theorem empty_annihilation_unsat (asn : Nat → Bool) :
    (clauseField asn []).w = -1 := by
  exact clauseField_w_of_false asn [] rfl

theorem satCNF_eval_mem {asn : Nat → Bool} {f : SatCNF} {c : SatClause}
    (hf : SatCNF.eval asn f = true) (hc : c ∈ f) :
    SatClause.eval asn c = true := by
  induction f with
  | nil => cases hc
  | cons x xs ih =>
    simp only [SatCNF.eval, Bool.and_eq_true] at hf
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact hf.1
    · exact ih hf.2 hmem

/-- **Theorem 7e (Conservation of Solutions under Annihilation-Driven Birth):**
    Adding the resolvent `A ++ B` of two clauses already present in a CNF `F` preserves the
    exact set of satisfying Spin Force states (`1 ≤ (cnfField asn ((A ++ B) :: F)).w ↔ 1 ≤ (cnfField asn F).w`). -/
theorem cnf_annihilation_birth_preserves_solutions (asn : Nat → Bool) (f : SatCNF)
    (v : Nat) (a b : SatClause)
    (h1 : (⟨v, true⟩ :: a) ∈ f) (h2 : (⟨v, false⟩ :: b) ∈ f) :
    1 ≤ (cnfField asn ((a ++ b) :: f)).w ↔ 1 ≤ (cnfField asn f).w := by
  rw [cnfField_pos_iff_eval, cnfField_pos_iff_eval]
  simp only [SatCNF.eval, Bool.and_eq_true]
  constructor
  · exact fun h => h.2
  · intro hf
    refine ⟨?_, hf⟩
    have hc1 := (clauseField_pos_iff_eval asn _).2 (satCNF_eval_mem hf h1)
    have hc2 := (clauseField_pos_iff_eval asn _).2 (satCNF_eval_mem hf h2)
    exact (clauseField_pos_iff_eval asn _).1 (resolution_birth_sound asn v a b hc1 hc2)

#print axioms reachable_allUnit
#print axioms birth_preserves_totalQ_norm2
#print axioms death_preserves_totalQ_norm2
#print axioms annihilate_preserves_totalQ
#print axioms reachable_right_relativity
#print axioms reachable_annihilate_birth
#print axioms annihilate_birth_preserves_totalQ_norm2
#print axioms annihilate_birth_compresses_selfEnergy
#print axioms clauseField_pos_iff_eval
#print axioms cnfField_pos_iff_eval
#print axioms contradiction_is_annihilation
#print axioms annihilation_yields_resolvent_field
#print axioms resolution_birth_sound
#print axioms cnf_annihilation_birth_preserves_solutions
#print axioms toy3SAT_checked_by_spin_force


#print axioms primes_complete
#print axioms primes_independent
#print axioms finite_axioms_incomplete
#print axioms primes_unique_basis

end Near
