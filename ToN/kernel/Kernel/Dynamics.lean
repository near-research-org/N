/-
  ToN/kernel/Kernel/Dynamics.lean — Core Kernel Module 5:
                                    Unified Weighted Speed-c Motion, Local Directed Cancellation,
                                    and Exact (E, P)-Conserving Birth Laws

  Unifies the continuous interaction machine of N in one minimal, singularity-free core:
    1. Weighted Quaternions (`Ray := { E, s }`, `q = E · s`) & Exact Mass² = Total Disagreement:
         `(Σ Eᵢ)² - ‖Σ qᵢ‖² = Σ_{i ≠ j} Eᵢ Eⱼ (1 - sᵢ · sⱼ)`
    2. Smooth N-Body Speed-c Motion (`sForce`, zero `projPerp`, zero singularities):
         `ẋᵢ = sᵢ`,   `q̇ᵢ = Σ_{j ≠ i} (1/2) · (Eᵢ Eⱼ / (Eᵢ + Eⱼ)) · ((dᵢⱼ × nᵢⱼ) × dᵢⱼ)`
       Proves exact N-body momentum conservation (`Σ q̇ᵢ = 0`), exact N-body total energy
       conservation (`Σ Ėᵢ = 0`) with genuine energy transfer (`Ė₁ = -Ė₂`), full-agreement
       inertia (`s₁ = s₂ ⇒ F = 0`), boosted Lorentz clock (`R(v) = R₀`, `ω = ω₀ √(1 - v²)`),
       and straight-line collisions.
    3. Local Directed Cancellation (`Cancel`):
       Pick any disagreeing pair (`⟨a, b⟩ < 0`) → `a + b` (dropping `0`).
       Proves `totalSum` invariance, strict `selfEnergy` drop, right-relativity for every `v ≠ 0`,
       exact halting characterization (`AllAgree`), unconditional annihilation of every zero-sum
       state (`zero_sum_reduces_to_empty`), and the linear halting wall (`cancel_steps_bound`).
    4. Exact Birth Laws & No-Go Walls:
       Proves strict `(E, P)` conservation forbids non-parallel `2 → 1` / `2 → 0` and vacuum angled
       `1 → 2` decay, and constructs all 5 exact birth channels (`1 → 2` collinear copy, `2 → 2`
       sideways scattering, exact rational `2 → 3` creation, `0 → (+q, -q)` zero-net birth, and
       local `60°` unit split on `Re(ω) = 1/2` birthing exact antipairs).

  Imports `Kernel.Algebra` only. Zero `sorry`, zero custom axioms (Lean 4.34.1 core).
-/

import Kernel.Algebra

set_option autoImplicit false

namespace Kernel.Dynamics

open Kernel.Algebra

-- =====================================================================
-- 1. WEIGHTED QUATERNIONS (`Ray`) & MASS² = TOTAL PAIRWISE DISAGREEMENT
-- =====================================================================

/-- A weighted speed-`c` quaternion ray: scalar energy `E > 0` and unit 3D direction `s`
    (`PureIm s`, `‖s‖² = 1`). Its momentum vector is `q = E · s`. -/
structure Ray where
  E : Rat
  s : QuatQ

def Ray.mom (r : Ray) : QuatQ := qScale r.E r.s

def Ray.Valid (r : Ray) : Prop := 0 < r.E ∧ PureIm r.s ∧ qNorm2 r.s = 1

def totalE : List Ray → Rat
  | []      => 0
  | r :: rs => r.E + totalE rs

def totalP : List Ray → QuatQ
  | []      => qZero
  | r :: rs => qAdd r.mom (totalP rs)

def pairDisagreeOne (r : Ray) : List Ray → Rat
  | []      => 0
  | x :: xs => r.E * x.E * (1 - qDot r.s x.s) + pairDisagreeOne r xs

def totalDisagreement : List Ray → Rat
  | []      => 0
  | r :: rs => 2 * pairDisagreeOne r rs + totalDisagreement rs

def AllValid : List Ray → Prop
  | []      => True
  | r :: rs => r.Valid ∧ AllValid rs

/-- **Exact 2-Body Energy Deficit = Pairwise Disagreement = Invariant Mass²:**
    `(E₁ + E₂)² - ‖q₁ + q₂‖² = 2 E₁ E₂ (1 - s₁ · s₂) = E₁ E₂ ‖s₁ - s₂‖²`. -/
theorem energy_deficit_eq_disagreement (r₁ r₂ : Ray)
    (hu1 : qNorm2 r₁.s = 1) (hu2 : qNorm2 r₂.s = 1) :
    (r₁.E + r₂.E) * (r₁.E + r₂.E) - qNorm2 (qAdd r₁.mom r₂.mom) =
    2 * r₁.E * r₂.E * (1 - qDot r₁.s r₂.s) := by
  simp only [Ray.mom, qNorm2, qDot, qAdd, qScale] at hu1 hu2 ⊢
  grind

theorem energy_deficit_eq_diff_norm2 (r₁ r₂ : Ray)
    (hu1 : qNorm2 r₁.s = 1) (hu2 : qNorm2 r₂.s = 1) :
    (r₁.E + r₂.E) * (r₁.E + r₂.E) - qNorm2 (qAdd r₁.mom r₂.mom) =
    (r₁.E * r₂.E) * qNorm2 (qSub r₁.s r₂.s) := by
  have h1 := energy_deficit_eq_disagreement r₁ r₂ hu1 hu2
  have h2 : qNorm2 (qSub r₁.s r₂.s) = 2 * (1 - qDot r₁.s r₂.s) := by
    simp only [qNorm2, qDot, qSub] at hu1 hu2 ⊢; grind
  rw [h1, h2]; grind

theorem dot_totalP_eq (r : Ray) (rs : List Ray) :
    r.E * totalE rs - qDot r.mom (totalP rs) = pairDisagreeOne r rs := by
  induction rs with
  | nil => simp [totalE, totalP, pairDisagreeOne, qDot, qZero]; grind
  | cons x xs ih =>
    simp only [totalE, totalP, pairDisagreeOne, ← ih]
    simp only [Ray.mom, qDot, qAdd, qScale]
    grind

/-- **Master Mass-Disagreement Identity (Any `N` Rays):**
    `(Σ Eᵢ)² - ‖Σ qᵢ‖² = Σ_{i ≠ j} Eᵢ Eⱼ (1 - sᵢ · sⱼ)` — rest mass² IS total pairwise disagreement! -/
theorem nbody_mass2_eq_total_disagreement (rs : List Ray) (hVal : AllValid rs) :
    totalE rs * totalE rs - qNorm2 (totalP rs) = totalDisagreement rs := by
  induction rs with
  | nil => simp [totalE, totalP, totalDisagreement, qNorm2, qDot, qZero]; grind
  | cons r rs ih =>
    have hr := hVal.1
    have hrs := hVal.2
    have hNormR : qNorm2 r.mom = r.E * r.E := by
      have := hr.2.2; simp only [Ray.mom, qNorm2_scale, this]; grind
    have hAdd : qNorm2 (qAdd r.mom (totalP rs)) =
        qNorm2 r.mom + qNorm2 (totalP rs) + 2 * qDot r.mom (totalP rs) := by
      simp only [qNorm2, qDot, qAdd]; grind
    simp only [totalE, totalP, totalDisagreement]
    rw [hAdd, hNormR, ← ih hrs, ← dot_totalP_eq r rs]
    grind

-- =====================================================================
-- 2. SMOOTH `(E, P)`-CONSERVING CONTINUOUS MOTION (`sForce`)
-- =====================================================================

/-- **The Smooth Unified Pair Force (unit `κ = 1`, zero singularities):**
    `sForce(r₁, r₂, n₁₂) = (1/2) · (E₁ E₂ / (E₁ + E₂)) · ((d₁₂ × n₁₂) × d₁₂)`
    where `d₁₂ = s₁ - s₂` is the pairwise disagreement vector. -/
def sForce (r₁ r₂ : Ray) (n₁₂ : QuatQ) : QuatQ :=
  let d := qSub r₁.s r₂.s
  let mu := (r₁.E * r₂.E) / (r₁.E + r₂.E)
  qScale (mu / 2) (qCross (qCross d n₁₂) d)

theorem sForce_pureIm (r₁ r₂ : Ray) (n₁₂ : QuatQ) : PureIm (sForce r₁ r₂ n₁₂) := by
  simp only [sForce, PureIm, qScale, qCross]; grind

/-- **Exact Newton's 3rd Law (`F(r₂, r₁, -n) = -F(r₁, r₂, n)`) for any unequal `E₁, E₂`:** -/
theorem sForce_antisymm (r₁ r₂ : Ray) (n : QuatQ) :
    sForce r₂ r₁ (qNeg n) = qNeg (sForce r₁ r₂ n) := by
  simp only [sForce]
  have hMu : (r₂.E * r₁.E) / (r₂.E + r₁.E) = (r₁.E * r₂.E) / (r₁.E + r₂.E) := by grind
  rw [hMu]
  ext <;> simp only [qNeg, qSub, qScale, qCross] <;> grind

theorem sForce_conserves_pair_P (r₁ r₂ : Ray) (n : QuatQ) :
    qAdd (sForce r₁ r₂ n) (sForce r₂ r₁ (qNeg n)) = qZero := by
  rw [sForce_antisymm]
  ext <;> simp only [qAdd, qNeg, qZero] <;> grind

/-- **Exact Pair Energy Conservation (`Ė₁ + Ė₂ = ⟨F₁₂, s₁⟩ + ⟨F₂₁, s₂⟩ = 0`):**
    Because `⟨F₁₂, s₁ - s₂⟩ = 0`, any energy gained by particle 1 is identically lost by particle 2! -/
theorem sForce_conserves_pair_E (r₁ r₂ : Ray) (n : QuatQ) :
    qDot (sForce r₁ r₂ n) r₁.s + qDot (sForce r₂ r₁ (qNeg n)) r₂.s = 0 := by
  rw [sForce_antisymm]
  simp only [sForce, qDot, qNeg, qSub, qScale, qCross]
  grind

/-- **Nonzero Energy Exchange Witness (Gravitational Blueshift/Redshift & Compton Transfer):** -/
theorem sForce_transfers_energy_witness :
    let r₁ : Ray := ⟨1, ⟨0,  0, 3/5,  4/5⟩⟩
    let r₂ : Ray := ⟨1, ⟨0,  0, 3/5, -4/5⟩⟩
    let n  : QuatQ := ⟨0, 0, 1, 0⟩
    qDot (sForce r₁ r₂ n) r₁.s = 48 / 125 ∧
    qDot (sForce r₂ r₁ (qNeg n)) r₂.s = -(48 / 125) := by
  constructor <;> (simp [sForce, qDot, qNeg, qSub, qScale, qCross]; grind)

/-- **Regime 1 — Full Agreement (`v = c`, parallel light):** `s₁ = s₂ ⇒ F = 0` (completely inert). -/
theorem sForce_agree_zero (E₁ E₂ : Rat) (s n : QuatQ) :
    sForce ⟨E₁, s⟩ ⟨E₂, s⟩ n = qZero := by
  ext <;> simp only [sForce, qScale, qCross, qSub, qZero] <;> grind

/-- **Regime 2 — Rest Clock (`v = 0`):** `s₂ = -s₁`, `n ⊥ s₁` ⇒ `ṡ₁ = F/E = n` (exact circle). -/
theorem sForce_rest_clock {E : Rat} {s n : QuatQ}
    (hE : 0 < E) (hs : PureIm s) (hn : PureIm n)
    (hUnit : qNorm2 s = 1) (hPerp : qDot n s = 0) :
    qScale (1 / E) (sForce ⟨E, s⟩ ⟨E, qNeg s⟩ n) = n := by
  simp only [PureIm] at hs hn
  simp only [qNorm2, qDot] at hUnit hPerp
  ext <;> simp only [sForce, qScale, qCross, qSub, qNeg] <;> grind

/-- **Regime 3 — Boosted Relativistic Lorentz Clock (`0 < v < c`, `E = γ E₀`):**
    Turning rate `ṡ₁ = F₁₂ / E = (1 - v²) · n = w² · n` is independent of `γ` (and `Ė = 0`),
    keeping transverse radius `R(v) = R₀` boost-invariant and clock rate `ω(v) = ω₀ √(1 - v²)`! -/
theorem sForce_boosted_lorentz_clock (E : Rat) (hE : 0 < E) (v w : Rat) (hUnit : v * v + w * w = 1) :
    let r₁ : Ray := ⟨E, ⟨0, 0, v,  w⟩⟩
    let r₂ : Ray := ⟨E, ⟨0, 0, v, -w⟩⟩
    qScale (1 / E) (sForce r₁ r₂ ⟨0, 1, 0, 0⟩) = ⟨0, 1 - v * v, 0, 0⟩ ∧
    qDot (sForce r₁ r₂ ⟨0, 1, 0, 0⟩) r₁.s = 0 := by
  constructor
  · ext <;> simp only [sForce, qScale, qCross, qSub] <;> grind
  · simp only [sForce, qDot, qScale, qCross, qSub]; grind

/-- **Regime 4 — Head-On & Angled Collision Flight (`0 ≤ v < c`):**
    Zero bending along flight (`F = 0`), conserving `s₁ + s₂` identically into impact! -/
theorem sForce_collision_straight (E₁ E₂ v w : Rat) :
    sForce ⟨E₁, ⟨0, w, v, 0⟩⟩ ⟨E₂, ⟨0, -w, v, 0⟩⟩ ⟨0, 1, 0, 0⟩ = qZero := by
  ext <;> simp only [sForce, qScale, qCross, qSub, qZero] <;> grind

-- N-Body Sums & Exact Total `(E, P)` Conservation for ANY `N` Unequal-Energy Rays

def sumQ : List QuatQ → QuatQ
  | []      => qZero
  | q :: qs => qAdd q (sumQ qs)

def sumR : List Rat → Rat
  | []      => 0
  | x :: xs => x + sumR xs

def netSForce {N : Nat} (rays : Fin N → Ray) (dir : Fin N → Fin N → QuatQ) (i : Fin N) : QuatQ :=
  sumQ ((List.finRange N).map fun j => sForce (rays i) (rays j) (dir i j))

theorem sumQ_all_zero (qs : List QuatQ) (h : ∀ q ∈ qs, q = qZero) : sumQ qs = qZero := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have h1 := h q (by simp); have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [sumQ, h1, h2]; ext <;> simp [qAdd, qZero] <;> grind

theorem sumQ_map_add {α : Type} (xs : List α) (f g : α → QuatQ) :
    qAdd (sumQ (xs.map f)) (sumQ (xs.map g)) = sumQ (xs.map fun x => qAdd (f x) (g x)) := by
  induction xs with
  | nil => ext <;> simp [sumQ, qAdd, qZero] <;> grind
  | cons x xs ih => simp only [List.map_cons, sumQ, ← ih]; ext <;> simp [qAdd] <;> grind

theorem sumQ_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → QuatQ) :
    sumQ (xs.map fun x => sumQ (ys.map fun y => f x y)) =
    sumQ (ys.map fun y => sumQ (xs.map fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumQ]; symm
    apply sumQ_all_zero; intro q hq; simp only [List.mem_map] at hq
    rcases hq with ⟨_, _, rfl⟩; rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumQ, ih]
    exact sumQ_map_add ys (fun y => f x y) (fun y => sumQ (xs.map fun x' => f x' y))

theorem sumR_all_zero (xs : List Rat) (h : ∀ x ∈ xs, x = 0) : sumR xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 := h x (by simp); have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [sumR, h1, h2]; grind

theorem sumR_map_add {α : Type} (xs : List α) (f g : α → Rat) :
    sumR (xs.map f) + sumR (xs.map g) = sumR (xs.map fun x => f x + g x) := by
  induction xs with
  | nil => simp [sumR]; grind
  | cons x xs ih => simp only [List.map_cons, sumR, ← ih]; grind

theorem sumR_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    sumR (xs.map fun x => sumR (ys.map fun y => f x y)) =
    sumR (ys.map fun y => sumR (xs.map fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumR]; symm
    apply sumR_all_zero; intro r hr; simp only [List.mem_map] at hr
    rcases hr with ⟨_, _, rfl⟩; rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumR, ih]
    exact sumR_map_add ys (fun y => f x y) (fun y => sumR (xs.map fun x' => f x' y))

theorem qDot_sumQ_eq_sumR {α : Type} (xs : List α) (f : α → QuatQ) (v : QuatQ) :
    qDot (sumQ (xs.map f)) v = sumR (xs.map fun x => qDot (f x) v) := by
  induction xs with
  | nil => simp [sumQ, sumR, qDot, qZero]; grind
  | cons x xs ih =>
    simp only [List.map_cons, sumQ, sumR]
    rw [← ih]
    simp only [qDot, qAdd]; grind

/-- **Theorem (Smooth N-Body Total Momentum Conservation):** `Σᵢ q̇ᵢ = 0` for any `N` rays. -/
theorem smooth_nbody_conserves_P {N : Nat} (rays : Fin N → Ray) (dir : Fin N → Fin N → QuatQ)
    (hAnti : ∀ i j, dir j i = qNeg (dir i j)) :
    sumQ ((List.finRange N).map (netSForce rays dir)) = qZero := by
  let S := sumQ ((List.finRange N).map (netSForce rays dir))
  let T := sumQ ((List.finRange N).map fun i =>
      sumQ ((List.finRange N).map fun j => sForce (rays j) (rays i) (dir j i)))
  have hSwap : S = T := by
    dsimp only [S, T, netSForce]
    exact sumQ_swap (List.finRange N) (List.finRange N)
      (fun i j => sForce (rays i) (rays j) (dir i j))
  have hST : qAdd S T = qZero := by
    dsimp only [S, T, netSForce]
    rw [sumQ_map_add]
    apply sumQ_all_zero
    intro q hq; simp only [List.mem_map] at hq; rcases hq with ⟨i, _, rfl⟩
    unfold netSForce
    rw [sumQ_map_add]
    apply sumQ_all_zero
    intro r hr; simp only [List.mem_map] at hr; rcases hr with ⟨j, _, rfl⟩
    rw [hAnti i j]
    exact sForce_conserves_pair_P (rays i) (rays j) (dir i j)
  rw [← hSwap] at hST
  have hw := congrArg QuatQ.w hST; have hx := congrArg QuatQ.x hST
  have hy := congrArg QuatQ.y hST; have hz := congrArg QuatQ.z hST
  ext <;> simp only [qAdd, qZero] at hw hx hy hz ⊢ <;> grind

/-- **Theorem (Smooth N-Body Total Energy Conservation):** `Σᵢ Ėᵢ = Σᵢ ⟨q̇ᵢ, sᵢ⟩ = 0` for any `N` rays. -/
theorem smooth_nbody_conserves_total_E {N : Nat} (rays : Fin N → Ray) (dir : Fin N → Fin N → QuatQ)
    (hAnti : ∀ i j, dir j i = qNeg (dir i j)) :
    sumR ((List.finRange N).map fun i => qDot (netSForce rays dir i) (rays i).s) = 0 := by
  have hExpand :
      sumR ((List.finRange N).map fun i => qDot (netSForce rays dir i) (rays i).s) =
      sumR ((List.finRange N).map fun i =>
        sumR ((List.finRange N).map fun j => qDot (sForce (rays i) (rays j) (dir i j)) (rays i).s)) := by
    congr 1; apply List.map_congr_left; intro i _
    unfold netSForce
    exact qDot_sumQ_eq_sumR (List.finRange N) (fun j => sForce (rays i) (rays j) (dir i j)) (rays i).s
  rw [hExpand]
  let S := sumR ((List.finRange N).map fun i =>
        sumR ((List.finRange N).map fun j => qDot (sForce (rays i) (rays j) (dir i j)) (rays i).s))
  let T := sumR ((List.finRange N).map fun i =>
        sumR ((List.finRange N).map fun j => qDot (sForce (rays j) (rays i) (dir j i)) (rays j).s))
  have hSwap : S = T :=
    sumR_swap (List.finRange N) (List.finRange N)
      (fun i j => qDot (sForce (rays i) (rays j) (dir i j)) (rays i).s)
  have hST : S + T = 0 := by
    dsimp only [S, T]
    rw [sumR_map_add]
    apply sumR_all_zero
    intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩
    rw [sumR_map_add]
    apply sumR_all_zero
    intro y hy; simp only [List.mem_map] at hy; rcases hy with ⟨j, _, rfl⟩
    rw [hAnti i j]
    exact sForce_conserves_pair_E (rays i) (rays j) (dir i j)
  grind

-- =====================================================================
-- 3. LOCAL DIRECTED CANCELLATION / PROOF ENGINE (`Cancel`)
-- =====================================================================

abbrev Bag := List QuatQ

def bagSum : Bag → QuatQ
  | []     => qZero
  | q :: U => qAdd q (bagSum U)

def bagSelfEnergy : Bag → Rat
  | []     => 0
  | q :: U => qNorm2 q + bagSelfEnergy U

def bagDot (q : QuatQ) : Bag → Rat
  | []     => 0
  | r :: U => qDot q r + bagDot q U

def bagOffDiag : Bag → Rat
  | []     => 0
  | q :: U => 2 * bagDot q U + bagOffDiag U

def rightRel (v : QuatQ) : Bag → Bag
  | []     => []
  | q :: U => qMul q v :: rightRel v U

def AllNonZero : Bag → Prop
  | []     => True
  | q :: U => q ≠ qZero ∧ AllNonZero U

def AllNonNegDot (q : QuatQ) : Bag → Prop
  | []     => True
  | r :: U => 0 ≤ qDot q r ∧ AllNonNegDot q U

/-- Halted / finalized state: EVERY surviving pair agrees (`⟨qᵢ, qⱼ⟩ ≥ 0`). -/
def AllAgree : Bag → Prop
  | []     => True
  | q :: U => AllNonNegDot q U ∧ AllAgree U

theorem bagDot_eq_dot_bagSum (q : QuatQ) (U : Bag) :
    qDot q (bagSum U) = bagDot q U := by
  induction U with
  | nil => simp [bagSum, bagDot, qDot, qZero]; grind
  | cons r U ih => simp only [bagSum, bagDot, ← ih, qDot, qAdd]; grind

theorem bag_table_split (U : Bag) :
    qNorm2 (bagSum U) = bagSelfEnergy U + bagOffDiag U := by
  induction U with
  | nil => simp [bagSum, bagSelfEnergy, bagOffDiag, qNorm2, qDot, qZero]; grind
  | cons q U ih =>
    simp only [bagSum, bagSelfEnergy, bagOffDiag]
    have hAdd : qNorm2 (qAdd q (bagSum U)) = qNorm2 q + qNorm2 (bagSum U) + 2 * qDot q (bagSum U) := by
      simp only [qNorm2, qDot, qAdd]; grind
    rw [hAdd, bagDot_eq_dot_bagSum, ih]; grind

theorem qNorm2_pos_of_ne_zero {q : QuatQ} (hq : q ≠ qZero) : 0 < qNorm2 q := by
  have hnn := qNorm2_nonneg q
  have hne : qNorm2 q ≠ 0 := fun h0 => hq ((qNorm2_eq_zero_iff q).1 h0)
  grind

theorem bagSelfEnergy_nonneg (U : Bag) : 0 ≤ bagSelfEnergy U := by
  induction U with
  | nil => simp [bagSelfEnergy]
  | cons q U ih => simp only [bagSelfEnergy]; have := qNorm2_nonneg q; grind

theorem bagSelfEnergy_pos {U : Bag} (hNe : U ≠ []) (hNZ : AllNonZero U) : 0 < bagSelfEnergy U := by
  cases U with
  | nil => contradiction
  | cons q U =>
    simp only [bagSelfEnergy]
    have := qNorm2_pos_of_ne_zero hNZ.1
    have := bagSelfEnergy_nonneg U
    grind

theorem allNonNegDot_bagDot_nonneg {q : QuatQ} {U : Bag} (h : AllNonNegDot q U) : 0 ≤ bagDot q U := by
  induction U with
  | nil => simp [bagDot]
  | cons r U ih => simp only [bagDot]; have := ih h.2; have := h.1; grind

theorem allAgree_bagOffDiag_nonneg {U : Bag} (h : AllAgree U) : 0 ≤ bagOffDiag U := by
  induction U with
  | nil => simp [bagOffDiag]
  | cons q U ih => simp only [bagOffDiag]; have := allNonNegDot_bagDot_nonneg h.1; have := ih h.2; grind

inductive RemoveBag (a : QuatQ) : Bag → Bag → Prop where
  | here (U : Bag) : RemoveBag a (a :: U) U
  | there (x : QuatQ) {U U' : Bag} : RemoveBag a U U' → RemoveBag a (x :: U) (x :: U')

theorem removeBag_sum {a : QuatQ} {U U' : Bag} (h : RemoveBag a U U') :
    bagSum U = qAdd a (bagSum U') := by
  induction h with
  | here => rfl
  | there _ _ ih => simp only [bagSum, ih]; ext <;> simp [qAdd] <;> grind

theorem removeBag_selfEnergy {a : QuatQ} {U U' : Bag} (h : RemoveBag a U U') :
    bagSelfEnergy U = qNorm2 a + bagSelfEnergy U' := by
  induction h with
  | here => rfl
  | there _ _ ih => simp only [bagSelfEnergy, ih]; grind

theorem removeBag_length {a : QuatQ} {U U' : Bag} (h : RemoveBag a U U') :
    U.length = U'.length + 1 := by
  induction h with
  | here => simp
  | there _ _ ih => simp [ih]

theorem removeBag_allNonZero {a : QuatQ} {U U' : Bag} (h : RemoveBag a U U') (hNZ : AllNonZero U) :
    a ≠ qZero ∧ AllNonZero U' := by
  induction h with
  | here => exact hNZ
  | there _ _ ih => have ⟨ha, hU'⟩ := ih hNZ.2; exact ⟨ha, hNZ.1, hU'⟩

theorem removeBag_rightRel {a : QuatQ} {U U' : Bag} (h : RemoveBag a U U') (v : QuatQ) :
    RemoveBag (qMul a v) (rightRel v U) (rightRel v U') := by
  induction h with
  | here => exact RemoveBag.here (rightRel v _)
  | there x _ ih => exact RemoveBag.there (qMul x v) ih

/-- Constructive decidable equality on `QuatQ`. -/
@[instance_reducible]
def decEqQuatQ : DecidableEq QuatQ := fun a b =>
  if hw : a.w = b.w then
    if hx : a.x = b.x then
      if hy : a.y = b.y then
        if hz : a.z = b.z then
          isTrue (by cases a; cases b; simp_all)
        else isFalse (fun h => hz (congrArg QuatQ.z h))
      else isFalse (fun h => hy (congrArg QuatQ.y h))
    else isFalse (fun h => hx (congrArg QuatQ.x h))
  else isFalse (fun h => hw (congrArg QuatQ.w h))

attribute [local instance] decEqQuatQ

def consNZ (q : QuatQ) (U : Bag) : Bag :=
  if q = qZero then U else q :: U

/-- **Local Directed Cancellation (`Cancel`):**
    Pick ANY two disagreeing quaternions (`⟨a, b⟩ < 0`) and merge them into `a + b`
    (dropping `0` if they annihilate). -/
inductive Cancel : Bag → Bag → Prop where
  | pair {U U₁ U₂ : Bag} (a b : QuatQ) :
      RemoveBag a U U₁ →
      RemoveBag b U₁ U₂ →
      qDot a b < 0 →
      Cancel U (consNZ (qAdd a b) U₂)

inductive CancelSteps : Nat → Bag → Bag → Prop where
  | zero (U : Bag) : CancelSteps 0 U U
  | succ {k : Nat} {U V W : Bag} : Cancel U V → CancelSteps k V W → CancelSteps (k + 1) U W

theorem cancel_preserves_bagSum {U V : Bag} (h : Cancel U V) : bagSum V = bagSum U := by
  cases h with
  | pair a b hA hB _ =>
    have h1 := removeBag_sum hA; have h2 := removeBag_sum hB; rw [h2] at h1
    unfold consNZ; split
    · rename_i hZ; rw [h1]
      have hw := congrArg QuatQ.w hZ; have hx := congrArg QuatQ.x hZ
      have hy := congrArg QuatQ.y hZ; have hz := congrArg QuatQ.z hZ
      ext <;> simp only [qAdd, qZero] at hw hx hy hz ⊢ <;> grind
    · rw [h1]; ext <;> simp [bagSum, qAdd] <;> grind

theorem cancel_drops_selfEnergy {U V : Bag} (h : Cancel U V) :
    bagSelfEnergy V < bagSelfEnergy U := by
  cases h with
  | pair a b hA hB hNeg =>
    have h1 := removeBag_selfEnergy hA; have h2 := removeBag_selfEnergy hB; rw [h2] at h1
    have hAddNorm : qNorm2 (qAdd a b) = qNorm2 a + qNorm2 b + 2 * qDot a b := by
      simp only [qNorm2, qDot, qAdd]; grind
    unfold consNZ; split
    · rename_i hZ; rw [hZ] at hAddNorm
      have hZ0 : qNorm2 qZero = 0 := by simp [qNorm2, qDot, qZero]; grind
      grind
    · simp only [bagSelfEnergy]; grind

theorem cancel_drops_length {U V : Bag} (h : Cancel U V) : V.length + 1 ≤ U.length := by
  cases h with
  | pair _ _ hA hB _ =>
    have := removeBag_length hA; have := removeBag_length hB
    unfold consNZ; split <;> simp <;> omega

/-- **Computation Wall (`Cancel` Alone Always Terminates in ≤ `N` Steps, Zero Copying/Loops):** -/
theorem cancel_steps_bound {k : Nat} {U V : Bag} (h : CancelSteps k U V) :
    V.length + k ≤ U.length := by
  induction h with
  | zero => simp
  | succ hc _ ih => have := cancel_drops_length hc; omega

theorem cancel_preserves_allNonZero {U V : Bag} (h : Cancel U V) (hNZ : AllNonZero U) :
    AllNonZero V := by
  cases h with
  | pair _ _ hA hB _ =>
    have hU₂ := (removeBag_allNonZero hB (removeBag_allNonZero hA hNZ).2).2
    unfold consNZ; split
    · exact hU₂
    · rename_i hne; exact ⟨hne, hU₂⟩

/-- `Cancel` is right-relative for EVERY nonzero quaternion `v ∈ ℍ`. -/
theorem cancel_rightRel {U V : Bag} (h : Cancel U V) {v : QuatQ} (hv : v ≠ qZero) :
    Cancel (rightRel v U) (rightRel v V) := by
  cases h with
  | pair a b hA hB hNeg =>
    rename_i U₁ U₂
    have hDot : qDot (qMul a v) (qMul b v) = qDot a b * qNorm2 v := by
      simp only [qDot, qMul, qNorm2]; grind
    have hvPos := qNorm2_pos_of_ne_zero hv
    have hNeg' : qDot (qMul a v) (qMul b v) < 0 := by
      rw [hDot]; have := Rat.mul_pos (by grind : 0 < -qDot a b) hvPos; grind
    have hDist : qAdd (qMul a v) (qMul b v) = qMul (qAdd a b) v := by
      ext <;> simp [qMul, qAdd] <;> grind
    have hC := Cancel.pair (qMul a v) (qMul b v)
      (removeBag_rightRel hA v) (removeBag_rightRel hB v) hNeg'
    rw [hDist] at hC
    have hEq : consNZ (qMul (qAdd a b) v) (rightRel v U₂) = rightRel v (consNZ (qAdd a b) U₂) := by
      unfold consNZ
      by_cases hZ : qAdd a b = qZero
      · have hMZ : qMul (qAdd a b) v = qZero := by rw [hZ]; ext <;> simp [qMul, qZero] <;> grind
        rw [hMZ, hZ]; simp
      · have hMNZ : qMul (qAdd a b) v ≠ qZero := by
          intro h0
          have hN0 : qNorm2 (qMul (qAdd a b) v) = 0 := by rw [h0]; simp [qNorm2, qDot, qZero]; grind
          rw [qNorm2_mul] at hN0
          have := Rat.mul_pos (qNorm2_pos_of_ne_zero hZ) hvPos; grind
        simp [hZ, hMNZ, rightRel]
    rw [hEq] at hC; exact hC

theorem not_allNonNegDot_exists {q : QuatQ} {U : Bag} (h : ¬ AllNonNegDot q U) :
    ∃ r U', RemoveBag r U U' ∧ qDot q r < 0 := by
  induction U with
  | nil => exact False.elim (h trivial)
  | cons r U ih =>
    by_cases hr : qDot q r < 0
    · exact ⟨r, U, RemoveBag.here U, hr⟩
    · have hGe : 0 ≤ qDot q r := by grind
      obtain ⟨r', U', hRem, hNeg⟩ := ih (fun hU => h ⟨hGe, hU⟩)
      exact ⟨r', r :: U', RemoveBag.there r hRem, hNeg⟩

theorem not_allAgree_exists_cancel {U : Bag} (h : ¬ AllAgree U) : ∃ V, Cancel U V := by
  induction U with
  | nil => exact False.elim (h trivial)
  | cons q U ih =>
    by_cases hq : AllNonNegDot q U
    · obtain ⟨V, hC⟩ := ih (fun hU => h ⟨hq, hU⟩)
      cases hC with
      | pair a b hA hB hNeg =>
        exact ⟨consNZ (qAdd a b) (q :: _),
          Cancel.pair a b (RemoveBag.there q hA) (RemoveBag.there q hB) hNeg⟩
    · obtain ⟨r, U', hRem, hNeg⟩ := not_allNonNegDot_exists hq
      exact ⟨consNZ (qAdd q r) U', Cancel.pair q r (RemoveBag.here U) hRem hNeg⟩

theorem allNonNegDot_of_removeBag {q a : QuatQ} {U U' : Bag}
    (h : RemoveBag a U U') (hAll : AllNonNegDot q U) :
    0 ≤ qDot q a ∧ AllNonNegDot q U' := by
  induction h with
  | here => exact hAll
  | there _ _ ih => have ⟨ha, hU'⟩ := ih hAll.2; exact ⟨ha, hAll.1, hU'⟩

theorem removeBag_pair_nonneg {a b : QuatQ} {U U₁ U₂ : Bag}
    (hA : RemoveBag a U U₁) (hB : RemoveBag b U₁ U₂) (hAll : AllAgree U) :
    0 ≤ qDot a b := by
  induction hA generalizing b U₂ with
  | here => exact (allNonNegDot_of_removeBag hB hAll.1).1
  | there x hA' ih =>
    cases hB with
    | here =>
      have hSymm : qDot a x = qDot x a := by simp only [qDot]; grind
      rw [hSymm]; exact (allNonNegDot_of_removeBag hA' hAll.1).1
    | there _ hB' => exact ih hB' hAll.2

/-- **Halting Characterization:** `U` halts under `Cancel` iff every surviving pair agrees (`AllAgree U`). -/
theorem normalForm_iff_allAgree (U : Bag) : (∀ V, ¬ Cancel U V) ↔ AllAgree U := by
  constructor
  · intro hNF
    by_cases hA : AllAgree U
    · exact hA
    · obtain ⟨V, hC⟩ := not_allAgree_exists_cancel hA
      exact False.elim (hNF V hC)
  · intro hA V hC
    cases hC with
    | pair _ _ hA' hB' hNeg => have := removeBag_pair_nonneg hA' hB' hA; grind

theorem forced_annihilation_step {U : Bag}
    (hNe : U ≠ []) (hNZ : AllNonZero U) (hSum : bagSum U = qZero) :
    ∃ V, Cancel U V := by
  apply not_allAgree_exists_cancel
  intro hAgree
  have hS := bagSelfEnergy_pos hNe hNZ
  have hO := allAgree_bagOffDiag_nonneg hAgree
  have hT := bag_table_split U
  rw [hSum] at hT
  have hZ : qNorm2 qZero = 0 := by simp [qNorm2, qDot, qZero]; grind
  grind

/-- **Unconditional Complete Annihilation of Every Zero-Sum State (Proof = Emptying to `[]`):** -/
theorem zero_sum_reduces_to_empty :
    ∀ n (U : Bag), U.length ≤ n → AllNonZero U → bagSum U = qZero → ∃ k, CancelSteps k U [] := by
  intro n
  induction n with
  | zero =>
    intro U hLen _ _
    cases U with
    | nil => exact ⟨0, CancelSteps.zero []⟩
    | cons _ _ => simp at hLen
  | succ n ih =>
    intro U hLen hNZ hSum
    cases U with
    | nil => exact ⟨0, CancelSteps.zero []⟩
    | cons _ _ =>
      obtain ⟨V, hC⟩ := forced_annihilation_step (by simp) hNZ hSum
      have hVLen : V.length ≤ n := by have := cancel_drops_length hC; omega
      obtain ⟨k, hRest⟩ := ih V hVLen (cancel_preserves_allNonZero hC hNZ) ((cancel_preserves_bagSum hC).trans hSum)
      exact ⟨k + 1, CancelSteps.succ hC hRest⟩

-- =====================================================================
-- 4. BIRTH LAWS & EXACT `(E, P)` NO-GO WALLS
-- =====================================================================

/-- **No-Go Wall A:** Under strict `(E, P)` conservation, NO `2 → 1` merge of speed-`c` rays
    is possible unless `s₁ = s₂` (forcing ≥ 2 outgoing births on every opposing collision!). -/
theorem two_to_one_forbidden_unless_parallel {r₁ r₂ r₃ : Ray}
    (h1 : r₁.Valid) (h2 : r₂.Valid) (h3 : r₃.Valid)
    (hP : qAdd r₁.mom r₂.mom = r₃.mom)
    (hE : r₁.E + r₂.E = r₃.E) :
    r₁.s = r₂.s := by
  have hNorm3 : qNorm2 r₃.mom = r₃.E * r₃.E := by
    have := h3.2.2; simp only [Ray.mom, qNorm2_scale, this]; grind
  have hDef := energy_deficit_eq_diff_norm2 r₁ r₂ h1.2.2 h2.2.2
  rw [hP, hNorm3, hE] at hDef
  have hZero : (r₁.E * r₂.E) * qNorm2 (qSub r₁.s r₂.s) = 0 := by grind
  have hProdPos : 0 < r₁.E * r₂.E := Rat.mul_pos h1.1 h2.1
  have hDiffZero : qNorm2 (qSub r₁.s r₂.s) = 0 := by
    have hnn := qNorm2_nonneg (qSub r₁.s r₂.s)
    exact Classical.byContradiction fun hne => by
      have hPos : 0 < qNorm2 (qSub r₁.s r₂.s) := by grind
      have hProd := Rat.mul_pos hProdPos hPos; grind
  have hSubZero : qSub r₁.s r₂.s = qZero := (qNorm2_eq_zero_iff _).1 hDiffZero
  have hw := congrArg QuatQ.w hSubZero; have hx := congrArg QuatQ.x hSubZero
  have hy := congrArg QuatQ.y hSubZero; have hz := congrArg QuatQ.z hSubZero
  ext <;> simp only [qSub, qZero] at hw hx hy hz ⊢ <;> grind

/-- **No-Go Wall B:** Under strict `(E, P)` conservation, a lone ray `1 → 2` split MUST be
    collinear (vacuum `γ → e⁻e⁺` is impossible without a 2nd body!). -/
theorem one_to_two_must_be_collinear {r₀ r₁ r₂ : Ray}
    (h0 : r₀.Valid) (h1 : r₁.Valid) (h2 : r₂.Valid)
    (hP : qAdd r₁.mom r₂.mom = r₀.mom)
    (hE : r₁.E + r₂.E = r₀.E) :
    r₁.s = r₀.s ∧ r₂.s = r₀.s := by
  have hEq : r₁.s = r₂.s := two_to_one_forbidden_unless_parallel h1 h2 h0 hP hE
  unfold Ray.mom at hP; rw [hEq] at hP
  have hScaled : qScale (r₁.E + r₂.E) r₂.s = qScale r₀.E r₀.s := by
    have hComb : qAdd (qScale r₁.E r₂.s) (qScale r₂.E r₂.s) = qScale (r₁.E + r₂.E) r₂.s := by
      ext <;> simp [qAdd, qScale] <;> grind
    rw [← hComb]; exact hP
  rw [hE] at hScaled
  have hNe : r₀.E ≠ 0 := by have := h0.1; grind
  have hCancel : ∀ a b : Rat, r₀.E * a = r₀.E * b → a = b := fun a b h => by
    have hd : (r₀.E * a) / r₀.E = (r₀.E * b) / r₀.E := congrArg (· / r₀.E) h; grind
  have h20 : r₂.s = r₀.s := by
    have hw := congrArg QuatQ.w hScaled; have hx := congrArg QuatQ.x hScaled
    have hy := congrArg QuatQ.y hScaled; have hz := congrArg QuatQ.z hScaled
    simp only [qScale] at hw hx hy hz
    exact QuatQ.ext (hCancel _ _ hw) (hCancel _ _ hx) (hCancel _ _ hy) (hCancel _ _ hz)
  exact ⟨hEq.trans h20, h20⟩

/-- **Birth 1 — Collinear Copy (`1 → 2`):** splits `E·s` into `(αE·s, (1-α)E·s)` conserving `(E, P)`. -/
theorem collinear_copy_conserves_EP (r : Ray) (α : Rat) (h0 : 0 < α) (h1 : α < 1) (hr : r.Valid) :
    let a : Ray := ⟨α * r.E, r.s⟩
    let b : Ray := ⟨(1 - α) * r.E, r.s⟩
    a.Valid ∧ b.Valid ∧ a.E + b.E = r.E ∧ qAdd a.mom b.mom = r.mom := by
  refine ⟨⟨Rat.mul_pos h0 hr.1, hr.2.1, hr.2.2⟩,
          ⟨Rat.mul_pos (by grind) hr.1, hr.2.1, hr.2.2⟩, by grind, ?_⟩
  ext <;> simp [Ray.mom, qAdd, qScale] <;> grind

/-- **Birth 2 — Sideways Scattering (`2 → 2`):** `(+E s, -E s) ↦ (+E u, -E u)` conserving `(E, P)`. -/
theorem birth_2to2_conserves_EP (E : Rat) (s u : QuatQ) (hE : 0 < E)
    (hs : PureIm s ∧ qNorm2 s = 1) (hu : PureIm u ∧ qNorm2 u = 1) :
    let a : Ray := ⟨E, s⟩;   let b : Ray := ⟨E, qNeg s⟩
    let c : Ray := ⟨E, u⟩;   let d : Ray := ⟨E, qNeg u⟩
    c.Valid ∧ d.Valid ∧ c.E + d.E = a.E + b.E ∧ qAdd c.mom d.mom = qAdd a.mom b.mom := by
  have hNegIm : PureIm (qNeg u) := by have := hu.1; simp only [PureIm, qNeg] at *; grind
  have hNegNorm : qNorm2 (qNeg u) = 1 := by have := hu.2; simp only [qNorm2, qDot, qNeg] at *; grind
  refine ⟨⟨hE, hu.1, hu.2⟩, ⟨hE, hNegIm, hNegNorm⟩, rfl, ?_⟩
  ext <;> simp [Ray.mom, qAdd, qScale, qNeg] <;> grind

/-- **Birth 3 — Exact Rational Particle Creation (`2 → 3`):**
    `(+16, -16) ↦ (12, 10, 10)` along 3 distinct directions conserving BOTH `E = 32` AND `P = 0`. -/
theorem birth_2to3_rational_conserves_EP :
    let in1  : Ray := ⟨16, ⟨0,  1, 0, 0⟩⟩
    let in2  : Ray := ⟨16, ⟨0, -1, 0, 0⟩⟩
    let out1 : Ray := ⟨12, ⟨0, 0, 1, 0⟩⟩
    let out2 : Ray := ⟨10, ⟨0,  4/5, -3/5, 0⟩⟩
    let out3 : Ray := ⟨10, ⟨0, -4/5, -3/5, 0⟩⟩
    out1.Valid ∧ out2.Valid ∧ out3.Valid ∧
    out1.E + out2.E + out3.E = in1.E + in2.E ∧
    qAdd out1.mom (qAdd out2.mom out3.mom) = qAdd in1.mom in2.mom := by
  refine ⟨⟨by decide, rfl, by simp [qNorm2, qDot]; grind⟩,
          ⟨by decide, rfl, by simp [qNorm2, qDot]; grind⟩,
          ⟨by decide, rfl, by simp [qNorm2, qDot]; grind⟩,
          by grind, ?_⟩
  ext <;> simp [Ray.mom, qAdd, qScale] <;> grind

/-- **Birth 4 — Zero-Net Birth from Literal `0` (`[] ↦ [+q, -q]`):**
    Conserves `totalP = 0` AND `selfEnergy + offDiag = 0` (positive self-energy `2E²` paid for
    identically by negative pair binding `-2E²`, generating invariant mass `M = 2E`)! -/
theorem birth_from_zero_conserves_P_and_table (E : Rat) (s : QuatQ)
    (hE : 0 < E) (hs : PureIm s ∧ qNorm2 s = 1) :
    let a : Ray := ⟨E, s⟩
    let b : Ray := ⟨E, qNeg s⟩
    let pair : List Ray := [a, b]
    a.Valid ∧ b.Valid ∧
    totalP pair = qZero ∧
    totalE pair = 2 * E ∧
    qNorm2 a.mom + qNorm2 b.mom + 2 * qDot a.mom b.mom = 0 ∧
    totalE pair * totalE pair - qNorm2 (totalP pair) = 4 * E * E := by
  have hNegIm : PureIm (qNeg s) := by have := hs.1; simp only [PureIm, qNeg] at *; grind
  have hNegNorm : qNorm2 (qNeg s) = 1 := by have := hs.2; simp only [qNorm2, qDot, qNeg] at *; grind
  refine ⟨⟨hE, hs.1, hs.2⟩, ⟨hE, hNegIm, hNegNorm⟩, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [totalP, Ray.mom, qAdd, qScale, qNeg, qZero] <;> grind
  · simp [totalE]; grind
  · have hns := hs.2; simp only [Ray.mom, qNorm2, qDot, qScale, qNeg] at hns ⊢; grind
  · have hP0 : totalP [⟨E, s⟩, ⟨E, qNeg s⟩] = qZero := by
      ext <;> simp [totalP, Ray.mom, qAdd, qScale, qNeg, qZero] <;> grind
    rw [hP0]; simp [totalE, qNorm2, qDot, qZero]; grind

/-- **Birth 5 — Local `60°` Unit Birth (`a ↦ ωa, ω̄a` on the `Re(ω) = 1/2` Critical Sphere):**
    Every unit `ω` with `ω.w = 1/2` satisfies `ω + ω̄ = 1`, `ω² = -ω̄`, `ω³ = -1`, preserves both
    sum and norm, has `Cancel` as its exact local inverse, and applying it twice automatically
    births an exact antipair `(-ω̄a, +ω̄a)` alongside `a`! -/
def IsSplit60 (ω : QuatQ) : Prop := qNorm2 ω = 1 ∧ ω.w = 1 / 2

theorem split60_local {ω : QuatQ} (hω : IsSplit60 ω) (a : QuatQ) :
    qAdd (qMul ω a) (qMul (qConj ω) a) = a ∧
    qNorm2 (qMul ω a) = qNorm2 a ∧
    qNorm2 (qMul (qConj ω) a) = qNorm2 a ∧
    qDot (qMul ω a) (qMul (qConj ω) a) = -(1 / 2) * qNorm2 a := by
  rcases hω with ⟨hNorm, hHalf⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp only [qAdd, qMul, qConj] <;> grind
  · rw [qNorm2_mul, hNorm]; grind
  · have hc : qNorm2 (qConj ω) = qNorm2 ω := by simp only [qNorm2, qDot, qConj]; grind
    rw [qNorm2_mul, hc, hNorm]; grind
  · simp only [qNorm2, qDot, qMul, qConj] at hNorm ⊢; grind

theorem split60_cancel_inverse {ω : QuatQ} (hω : IsSplit60 ω) {a : QuatQ} (ha : a ≠ qZero) :
    Cancel [qMul ω a, qMul (qConj ω) a] [a] := by
  have ⟨hSum, _, _, hDotEq⟩ := split60_local hω a
  have hDot : qDot (qMul ω a) (qMul (qConj ω) a) < 0 := by
    rw [hDotEq]; have := qNorm2_pos_of_ne_zero ha; grind
  have hC := Cancel.pair (qMul ω a) (qMul (qConj ω) a)
    (RemoveBag.here [qMul (qConj ω) a]) (RemoveBag.here []) hDot
  rw [hSum] at hC
  simpa [consNZ, ha] using hC

theorem split60_twice_births_antipair {ω : QuatQ} (hω : IsSplit60 ω) (a : QuatQ) :
    qMul ω (qMul ω a) = qNeg (qMul (qConj ω) a) ∧
    qMul (qConj ω) (qMul ω a) = a := by
  rcases hω with ⟨hn, hw⟩
  simp only [qNorm2, qDot] at hn
  constructor <;> (ext <;> simp only [qMul, qNeg, qConj] <;> grind)

/-- Concrete rational witness on the `Re(ω) = 1/2` shell: Hurwitz triality `t = (1+i+j+k)/2`. -/
def hurwitzT : QuatQ := ⟨1/2, 1/2, 1/2, 1/2⟩

theorem hurwitzT_isSplit60 : IsSplit60 hurwitzT := by
  constructor <;> simp [hurwitzT, qNorm2, qDot] <;> grind

#print axioms energy_deficit_eq_disagreement
#print axioms nbody_mass2_eq_total_disagreement
#print axioms sForce_antisymm
#print axioms sForce_conserves_pair_E
#print axioms sForce_transfers_energy_witness
#print axioms sForce_agree_zero
#print axioms sForce_rest_clock
#print axioms sForce_boosted_lorentz_clock
#print axioms sForce_collision_straight
#print axioms smooth_nbody_conserves_P
#print axioms smooth_nbody_conserves_total_E
#print axioms cancel_preserves_bagSum
#print axioms cancel_drops_selfEnergy
#print axioms cancel_steps_bound
#print axioms cancel_rightRel
#print axioms normalForm_iff_allAgree
#print axioms zero_sum_reduces_to_empty
#print axioms two_to_one_forbidden_unless_parallel
#print axioms one_to_two_must_be_collinear
#print axioms collinear_copy_conserves_EP
#print axioms birth_2to2_conserves_EP
#print axioms birth_2to3_rational_conserves_EP
#print axioms birth_from_zero_conserves_P_and_table
#print axioms split60_local
#print axioms split60_cancel_inverse
#print axioms split60_twice_births_antipair
#print axioms hurwitzT_isSplit60

end Kernel.Dynamics
