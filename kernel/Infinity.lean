/-
  kernel/Infinity.lean — Pillar 6 of the Foundation:
                        Infinity Dissolves into Outward Stepping (`ℵ₀`) vs. Inward Zoom (`2^ℵ₀`),
                        and Continuity Collapses Cantor's Higher Tower (`|C(ℝ, ℝ)| = 2^ℵ₀`)

  Builds directly on `Kernel.Axioms`, `Kernel.Halting`, `Kernel.E`, and `Kernel.Numbers`.
  Zero `sorry`, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Core Thesis (dissolving "infinity" from static monster sets into two faces of motion):
    "Infinity" is NOT a mystical giant static number or an endless zoo of Cantor
    monsters. Fundamentally, infinity splits cleanly into TWO concrete aspects of
    continuous motion — and staying continuous collapses Cantor's higher tower:

    1. Infinity #1 — Unbounded Outward Steps (`ℵ₀` / Countable Skeleton):
       - No largest step (`no_largest_nat`, `no_largest_rat`, `archimedean_nat`,
         `archimedean_inv`).
       - Hilbert's Hotel (explicit constructive bijections, zero axioms):
         `ℵ₀ + 1 = ℵ₀` (`bijection_option_nat`), `ℵ₀ + ℵ₀ = ℵ₀` (`bijection_sum_nat`),
         `ℵ₀ × ℵ₀ = ℵ₀` (`bijection_pair_nat` via exact Cantor pairing).
       - The ENTIRE discrete skeleton fits inside ONE numbered list (`ℵ₀`):
         `Int` (`bijection_int_nat`), `Rat` (`rat_countable`, `rat_enumerable`),
         `QuatQ` (`quatQ_countable`, `quatQ_enumerable`), `List Nat`
         (`bijection_list_nat_nat`, `list_nat_countable`), and `List Int` — i.e.,
         every finite integer polynomial (`bijection_list_int_nat`, `list_int_countable`).

    2. Infinity #2 — Endless Inward Zoom (`2^ℵ₀` / The Continuum):
       - Pinpointing an exact point inside `[0, 1]` is an endless sequence of binary
         zoom choices `ZoomPath := Nat → Bool`.
       - Dyadic zoom (`zoomBounds`, `zoomLo`, `zoomHi`) stays in `[0, 1]`, halves
         width `(1/2)^n`, nests monotonically, and produces a valid Cauchy real
         (`zoomLo_cauchy`, `zoomLo_eq_zoomHi`).
       - Honest Edge Case — Dyadic Endpoint Glue (`pathHalf_distinct`, `zoom_dyadic_glue`):
         `0.1000...` and `0.0111...` are distinct zoom paths that converge to the
         exact same Cauchy point `1/2`.
       - Ternary zoom (`terZoomBounds`, `terZoomLo`, `terZoomHi`) avoids boundary
         gluing completely (`terZoom_injective_mod_cauchy`: distinct zoom paths stay
         separated by `≥ (1/3)^(k+1)` forever).
       - True Continuum Uncountability: `zoomPath_uncountable` (1-liner from
         `Kernel.Halting.cantor_no_surjection`) and `cauchy_unit_interval_uncountable`
         (Cantor 1874 nested-thirds diagonal directly on Cauchy reals mod `CauchyEq` —
         zero `0.999...` bug!).

    3. The Continuous Collapse Theorem (`|C(ℝ, ℝ)| = 2^ℵ₀`, NEVER `2^(2^ℵ₀)`):
       - Cantor's higher tower (`cantor_higher_tower`) jumps above `2^ℵ₀` ONLY by
         admitting discontinuous `Bool`-snapping predicates `ZoomPath → Bool`.
       - Every continuous real function `F` (`IsContinuousCauchy F`) respects
         `CauchyEq` (`isContinuousCauchy_respects_eq`) and is 100% uniquely pinned
         by its values on the countable rational skeleton (`continuous_determined_by_rat`).
       - The exact same rational rigidity holds in 4D quaternions `ℍ`
         (`isQContinuousCauchy_respects_eq`, `qContinuous_determined_by_quatQ`).
       - Via `zoomPath_seq_bijection` (`(2^ℵ₀)^ℵ₀ = 2^ℵ₀`) and the 6-line pair-coding
         injection `(Nat → Nat) → ZoomPath` (`encodeNatSeq_injective`), EVERY Cauchy
         sequence (`cauchy_seq_injects_into_zoomPath`), EVERY rational-indexed family
         (`rat_to_cauchy_injects_into_zoomPath`), and EVERY continuous real or
         quaternion function modulo extensional Cauchy equality collapses back into
         a SINGLE `ZoomPath` (`encodeContFn_eq_iff`, `continuous_collapse_to_continuum`,
         `continuum_embeds_into_continuous`, `qContinuous_collapse_to_continuum`)!

    4. Outward ↔ Inward Duality & Geometric Circle Horizon (`QuatQ`):
       - Reciprocal involution `x ↦ 1 / x` flips spinning outward `[1, ∞)` strictly
         and order-reversingly into zooming inward `(0, 1]` (`recip_outward_to_inward`,
         `recip_inward_to_outward`, `recip_strict_anti`, `recip_involution`).
       - Rational stereographic projection `stereo (t : Rat) : QuatQ` wraps the ENTIRE
         unbounded rational line injectively onto the finite unit circle `qNorm2 = 1`
         inside `QuatQ` (`stereo_unit_circle`, `stereo_left_inv`, `stereo_injective`),
         turns reciprocal outward↔inward duality into exact reflection `w ↦ -w`
         (`stereo_recip_reflect`), omits ONLY the single horizon point `-1`
         (`stereo_never_neg_one`), and satisfies `‖stereo t - (-1)‖² = 4 / (1 + t²)`
         (`stereo_dist_to_horizon`, `stereo_approaches_horizon`).

    5. Unified with `Kernel.Axioms` (`infinityRuleSystem`):
       - Combines outward finite stepping, dyadic zoom refinement, and Step 1's
         infinitary `Kernel.Axioms.omegaRule` into ONE `RuleSystem`, proving soundness
         (`infinityRuleSystem_sound`), universal zoom-limit derivability
         (`infinityRuleSystem_zoomConverges`), and strict independence of both the
         infinitary zoom rule (`infinityRuleSystem_zoom_independent`) and outward
         stepping (`infinityRuleSystem_stepSucc_independent`).
-/

import Kernel.Axioms
import Kernel.Halting
import Kernel.E
import Kernel.Numbers

set_option autoImplicit false

namespace Kernel.Infinity

open Kernel.Halting
open Kernel.E
open Kernel.Numbers

universe u v w

-- =====================================================================
-- 1. INFINITY #1 — UNBOUNDED OUTWARD STEPS & COUNTABLE SKELETON (`ℵ₀`)
-- =====================================================================

/-- **Theorem 1a (No Largest Natural Step):**
    Outward discrete counting never terminates at a final giant number. -/
theorem no_largest_nat : ∀ n : Nat, ∃ m : Nat, n < m :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

/-- **Theorem 1b (No Largest Rational):** -/
theorem no_largest_rat : ∀ r : Rat, ∃ q : Rat, r < q :=
  fun r => ⟨r + 1, by grind⟩

/-- **Theorem 1c (Archimedean Outward Reach):**
    Every rational `r` is strictly surpassed by some finite natural step `n`. -/
theorem archimedean_nat : ∀ r : Rat, ∃ n : Nat, r < (n : Rat) := by
  intro r
  rcases exists_nat_ge_rat r with ⟨B, hB⟩
  refine ⟨B + 1, ?_⟩
  have hcast : ((B + 1 : Nat) : Rat) = (B : Rat) + 1 := by
    rw [Rat.natCast_add]; rfl
  rw [hcast]
  grind

/-- **Theorem 1d (Archimedean Inward Reach):**
    For every positive tolerance `ε > 0`, some unit fraction `1 / (n + 1)` falls strictly below `ε`. -/
theorem archimedean_inv :
    ∀ ε : Rat, 0 < ε → ∃ n : Nat, (1 : Rat) / ((n + 1 : Nat) : Rat) < ε := by
  intro ε hε
  rcases archimedean_nat (1 / ε) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hn1_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
  have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
    rw [Rat.natCast_add]; rfl
  have hlt1 : 1 / ε < ((n + 1 : Nat) : Rat) := by rw [hcast]; grind
  have hmul : (1 : Rat) < ((n + 1 : Nat) : Rat) * ε := (rat_div_lt_iff hε).mp hlt1
  exact (rat_div_lt_iff hn1_pos).mpr (by grind)

/-- Connection to `Kernel.Numbers`: outward counting IS iterating `Nat.succ` (`iterAction`). -/
theorem iterAction_succ_zero (n : Nat) : iterAction n Nat.succ 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Nat.succ (iterAction n Nat.succ 0) = n + 1
      rw [ih]

/-- Explicit two-sided bijection between types `α` and `β`. -/
structure Bijection (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

def Bijection.refl (α : Type u) : Bijection α α where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

def Bijection.symm {α : Type u} {β : Type v} (e : Bijection α β) : Bijection β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def Bijection.trans {α : Type u} {β : Type v} {γ : Type w}
    (e₁ : Bijection α β) (e₂ : Bijection β γ) : Bijection α γ where
  toFun x := e₂.toFun (e₁.toFun x)
  invFun z := e₁.invFun (e₂.invFun z)
  left_inv x := by simp only [e₂.left_inv, e₁.left_inv]
  right_inv z := by simp only [e₁.right_inv, e₂.right_inv]

theorem Bijection.toFun_injective {α : Type u} {β : Type v} (e : Bijection α β) :
    Function.Injective e.toFun := by
  intro x₁ x₂ h
  have := congrArg e.invFun h
  simpa only [e.left_inv] using this

theorem Bijection.toFun_surjective {α : Type u} {β : Type v} (e : Bijection α β) :
    ∀ y : β, ∃ x : α, e.toFun x = y :=
  fun y => ⟨e.invFun y, e.right_inv y⟩

/-- `α` is countable (`|α| ≤ ℵ₀`) if it injects into `Nat`. -/
def Countable (α : Type u) : Prop :=
  ∃ f : α → Nat, Function.Injective f

/-- `α` is enumerable if every element appears on one `Nat`-indexed list. -/
def Enumerable (α : Type u) : Prop :=
  ∃ e : Nat → α, ∀ x : α, ∃ n : Nat, e n = x

theorem countable_of_bijection {α : Type u} (e : Bijection α Nat) : Countable α :=
  ⟨e.toFun, e.toFun_injective⟩

theorem enumerable_of_bijection {α : Type u} (e : Bijection α Nat) : Enumerable α :=
  ⟨e.invFun, fun x => ⟨e.toFun x, e.left_inv x⟩⟩

theorem countable_of_injective {α : Type u} {β : Type v}
    (g : α → β) (hg : Function.Injective g) (hβ : Countable β) : Countable α := by
  rcases hβ with ⟨f, hf⟩
  exact ⟨fun x => f (g x), fun _ _ h => hg (hf h)⟩

theorem enumerable_of_countable {α : Type u} (x₀ : α) (hc : Countable α) :
    Enumerable α := by
  rcases hc with ⟨f, hf⟩
  letI := Classical.propDecidable
  refine ⟨fun n => if h : ∃ x : α, f x = n then Classical.choose h else x₀, ?_⟩
  intro x
  refine ⟨f x, ?_⟩
  dsimp only
  split
  · rename_i hex
    exact hf (Classical.choose_spec hex)
  · rename_i hne
    exact False.elim (hne ⟨x, rfl⟩)

theorem countable_of_enumerable {α : Type u} (he : Enumerable α) : Countable α := by
  rcases he with ⟨e, hsurj⟩
  refine ⟨fun x => Classical.choose (hsurj x), ?_⟩
  intro x₁ x₂ h
  dsimp only at h
  have h1 : e (Classical.choose (hsurj x₁)) = x₁ := Classical.choose_spec (hsurj x₁)
  have h2 : e (Classical.choose (hsurj x₂)) = x₂ := Classical.choose_spec (hsurj x₂)
  rw [← h1, ← h2, h]

-- Hilbert's Hotel: `ℵ₀ + 1 = ℵ₀`, `ℵ₀ + ℵ₀ = ℵ₀`, `ℵ₀ × ℵ₀ = ℵ₀` (explicit bijections, 0 axioms!)

/-- **Theorem 1e (Hilbert's Hotel — `ℵ₀ + 1 = ℵ₀`):**
    Shifting every guest forward by 1 room frees room `0` for one new arrival. -/
def bijection_option_nat : Bijection (Option Nat) Nat where
  toFun
    | none   => 0
    | some n => n + 1
  invFun
    | 0     => none
    | n + 1 => some n
  left_inv
    | none   => rfl
    | some _ => rfl
  right_inv
    | 0     => rfl
    | _ + 1 => rfl

/-- **Theorem 1f (Hilbert's Hotel — `ℵ₀ + ℵ₀ = ℵ₀`):**
    Even and odd rooms accommodate two full countably infinite buses inside one hotel. -/
def bijection_sum_nat : Bijection (Nat ⊕ Nat) Nat where
  toFun
    | Sum.inl n => 2 * n
    | Sum.inr n => 2 * n + 1
  invFun k :=
    if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr (k / 2)
  left_inv
    | Sum.inl n => by
        have hm : (2 * n) % 2 = 0 := by omega
        have hd : (2 * n) / 2 = n := by omega
        simp only [hm, ite_true, hd]
    | Sum.inr n => by
        have hm : (2 * n + 1) % 2 ≠ 0 := by omega
        have hd : (2 * n + 1) / 2 = n := by omega
        simp only [hm, ite_false, hd]
  right_inv k := by
    by_cases hm : k % 2 = 0
    · simp only [hm, ite_true]; omega
    · simp only [hm, ite_false]; omega

-- Exact Cantor pairing `(a, b) ↦ (a + b) * (a + b + 1) / 2 + b` and its diagonal inverse:

/-- Triangular number `T(s) = s * (s + 1) / 2`. -/
def tri (s : Nat) : Nat := s * (s + 1) / 2

theorem even_mul_succ (s : Nat) : (s * (s + 1)) % 2 = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
      have h : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
        have h1 : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
        rw [Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2] at h1
        exact h1
      rw [h]
      omega

theorem tri_succ (s : Nat) : tri (s + 1) = tri s + s + 1 := by
  unfold tri
  have hev := even_mul_succ s
  have hmul : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by
    have h1 : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
    rw [Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2] at h1
    exact h1
  rw [hmul]
  omega

theorem tri_mono {s₁ s₂ : Nat} (h : s₁ ≤ s₂) : tri s₁ ≤ tri s₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih => rw [tri_succ]; omega

/-- Classic Cantor pairing function `Nat × Nat → Nat`. -/
def cantorPair (a b : Nat) : Nat := tri (a + b) + b

/-- Exact inverse of Cantor pairing by stepping along antidiagonals. -/
def cantorUnpair : Nat → Nat × Nat
  | 0     => (0, 0)
  | n + 1 =>
      let p := cantorUnpair n
      match p.1 with
      | 0      => (p.2 + 1, 0)
      | a' + 1 => (a', p.2 + 1)

theorem cantorPair_injective {a₁ b₁ a₂ b₂ : Nat}
    (h : cantorPair a₁ b₁ = cantorPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  unfold cantorPair at h
  have hlt_contra : ∀ u₁ v₁ u₂ v₂ : Nat, u₁ + v₁ < u₂ + v₂ →
      tri (u₁ + v₁) + v₁ ≠ tri (u₂ + v₂) + v₂ := by
    intro u₁ v₁ u₂ v₂ hlt heq
    have hstep : tri (u₁ + v₁ + 1) ≤ tri (u₂ + v₂) := tri_mono (by omega)
    rw [tri_succ] at hstep
    omega
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_cases h1 : a₁ + b₁ < a₂ + b₂
    · exact False.elim (hlt_contra a₁ b₁ a₂ b₂ h1 h)
    · by_cases h2 : a₂ + b₂ < a₁ + b₁
      · exact False.elim (hlt_contra a₂ b₂ a₁ b₁ h2 h.symm)
      · omega
  rw [hsum] at h
  exact ⟨by omega, by omega⟩

theorem cantorPair_unpair (n : Nat) :
    cantorPair (cantorUnpair n).1 (cantorUnpair n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [cantorUnpair]
      cases ha : (cantorUnpair n).1 with
      | zero =>
          simp only [cantorPair] at ih ⊢
          rw [ha] at ih
          simp only [Nat.zero_add, Nat.add_zero] at ih ⊢
          rw [tri_succ]
          omega
      | succ a' =>
          simp only [cantorPair] at ih ⊢
          rw [ha] at ih
          have hsum : a' + ((cantorUnpair n).2 + 1) = (a' + 1) + (cantorUnpair n).2 := by omega
          rw [hsum]
          omega

theorem cantorUnpair_pair (a b : Nat) : cantorUnpair (cantorPair a b) = (a, b) := by
  have hr := cantorPair_unpair (cantorPair a b)
  rcases cantorPair_injective hr with ⟨h1, h2⟩
  exact Prod.ext h1 h2

theorem cantorPair_ge_right (a b : Nat) : b ≤ cantorPair a b := by
  unfold cantorPair
  omega

/-- **Theorem 1g (Hilbert's Hotel — `ℵ₀ × ℵ₀ = ℵ₀`):**
    Even a countably infinite grid of buses collapses into ONE numbered list via Cantor pairing. -/
def bijection_pair_nat : Bijection (Nat × Nat) Nat where
  toFun p := cantorPair p.1 p.2
  invFun := cantorUnpair
  left_inv p := cantorUnpair_pair p.1 p.2
  right_inv n := cantorPair_unpair n

-- Everything in the discrete skeleton (`ℤ`, `ℚ`, `QuatQ`, `List ℕ`, `List ℤ`) has size `ℵ₀`:

/-- Constructive bijection `Int → Nat` (`0 ↦ 0, -1 ↦ 1, 1 ↦ 2, -2 ↦ 3, ...`). -/
def intToNat : Int → Nat
  | Int.ofNat n   => 2 * n
  | Int.negSucc n => 2 * n + 1

def natToInt (k : Nat) : Int :=
  if k % 2 = 0 then Int.ofNat (k / 2) else Int.negSucc (k / 2)

/-- **Theorem 1h (`ℤ` Has Size `ℵ₀`):** -/
def bijection_int_nat : Bijection Int Nat where
  toFun := intToNat
  invFun := natToInt
  left_inv
    | Int.ofNat n => by
        unfold intToNat natToInt
        have hm : (2 * n) % 2 = 0 := by omega
        have hd : (2 * n) / 2 = n := by omega
        simp only [hm, ite_true, hd]
    | Int.negSucc n => by
        unfold intToNat natToInt
        have hm : (2 * n + 1) % 2 ≠ 0 := by omega
        have hd : (2 * n + 1) / 2 = n := by omega
        simp only [hm, ite_false, hd]
  right_inv k := by
    unfold natToInt
    by_cases hm : k % 2 = 0
    · simp only [hm, ite_true, intToNat]; omega
    · simp only [hm, ite_false, intToNat]; omega

/-- Constructive injection `Rat → Nat` via `(num, den)` and Cantor pairing. -/
def ratToNat (q : Rat) : Nat :=
  cantorPair (intToNat q.num) q.den

theorem ratToNat_injective : Function.Injective ratToNat := by
  intro q₁ q₂ h
  rcases cantorPair_injective h with ⟨hnum, hden⟩
  exact Rat.ext (bijection_int_nat.toFun_injective hnum) hden

/-- Constructive enumeration `Nat → Rat` hitting every rational. -/
def natToRat (n : Nat) : Rat :=
  let p := cantorUnpair n
  Rat.divInt (natToInt p.1) ((p.2 + 1 : Nat) : Int)

theorem natToRat_surjective : ∀ q : Rat, ∃ n : Nat, natToRat n = q := by
  intro q
  have hden_pos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  refine ⟨cantorPair (intToNat q.num) (q.den - 1), ?_⟩
  simp only [natToRat, cantorUnpair_pair]
  have hinv : natToInt (intToNat q.num) = q.num := bijection_int_nat.left_inv q.num
  have hsub : q.den - 1 + 1 = q.den := by omega
  rw [hinv, hsub]
  cases q with
  | mk' num den den_nz reduced =>
      simp [Rat.divInt, mkRat, Rat.normalize, den_nz, reduced]

/-- **Theorem 1i (`ℚ` Is Countable & Constructively Enumerable — `|ℚ| = ℵ₀`):** -/
theorem rat_countable : Countable Rat := ⟨ratToNat, ratToNat_injective⟩

theorem rat_enumerable : Enumerable Rat := ⟨natToRat, natToRat_surjective⟩

/-- Constructive injection `QuatQ → Nat` packing all 4 rational coordinates. -/
def quatQToNat (q : QuatQ) : Nat :=
  cantorPair (cantorPair (ratToNat q.w) (ratToNat q.x))
             (cantorPair (ratToNat q.y) (ratToNat q.z))

theorem quatQToNat_injective : Function.Injective quatQToNat := by
  intro a b h
  rcases cantorPair_injective h with ⟨hwx, hyz⟩
  rcases cantorPair_injective hwx with ⟨hw, hx⟩
  rcases cantorPair_injective hyz with ⟨hy, hz⟩
  exact QuatQ.ext (ratToNat_injective hw) (ratToNat_injective hx)
                  (ratToNat_injective hy) (ratToNat_injective hz)

/-- Constructive enumeration `Nat → QuatQ` hitting every rational quaternion. -/
def natToQuatQ (n : Nat) : QuatQ :=
  let p := cantorUnpair n
  let wx := cantorUnpair p.1
  let yz := cantorUnpair p.2
  ⟨natToRat wx.1, natToRat wx.2, natToRat yz.1, natToRat yz.2⟩

theorem natToQuatQ_surjective : ∀ q : QuatQ, ∃ n : Nat, natToQuatQ n = q := by
  intro q
  rcases natToRat_surjective q.w with ⟨nw, hnw⟩
  rcases natToRat_surjective q.x with ⟨nx, hnx⟩
  rcases natToRat_surjective q.y with ⟨ny, hny⟩
  rcases natToRat_surjective q.z with ⟨nz, hnz⟩
  refine ⟨cantorPair (cantorPair nw nx) (cantorPair ny nz), ?_⟩
  simp only [natToQuatQ, cantorUnpair_pair, hnw, hnx, hny, hnz]

/-- **Theorem 1j (The 4D Rational Quaternion Skeleton `QuatQ` Has Size `ℵ₀`):** -/
theorem quatQ_countable : Countable QuatQ := ⟨quatQToNat, quatQToNat_injective⟩

theorem quatQ_enumerable : Enumerable QuatQ := ⟨natToQuatQ, natToQuatQ_surjective⟩

/-- Constructive bijection `List Nat ≃ Nat` via Cantor-paired cons cells. -/
def encodeListNat : List Nat → Nat
  | []      => 0
  | x :: xs => cantorPair x (encodeListNat xs) + 1

def decodeListNat : Nat → List Nat
  | 0     => []
  | n + 1 =>
      let p := cantorUnpair n
      p.1 :: decodeListNat p.2
termination_by n => n
decreasing_by
  have h := cantorPair_ge_right (cantorUnpair n).1 (cantorUnpair n).2
  rw [cantorPair_unpair] at h
  omega

theorem encodeListNat_injective : Function.Injective encodeListNat := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ h
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp only [encodeListNat] at h; omega
  | cons x xs ih =>
      intro l₂ h
      cases l₂ with
      | nil => simp only [encodeListNat] at h; omega
      | cons y ys =>
          simp only [encodeListNat] at h
          have hp : cantorPair x (encodeListNat xs) = cantorPair y (encodeListNat ys) := by omega
          rcases cantorPair_injective hp with ⟨hxy, hxs⟩
          rw [hxy, ih hxs]

theorem decodeListNat_encode (l : List Nat) : decodeListNat (encodeListNat l) = l := by
  induction l with
  | nil => simp [encodeListNat, decodeListNat]
  | cons x xs ih =>
      simp only [encodeListNat]
      rw [decodeListNat]
      simp only [cantorUnpair_pair, ih]

theorem encodeListNat_decode (n : Nat) : encodeListNat (decodeListNat n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp [decodeListNat, encodeListNat]
      | succ k =>
          rw [decodeListNat]
          simp only [encodeListNat]
          have hlt : (cantorUnpair k).2 < k + 1 := by
            have h := cantorPair_ge_right (cantorUnpair k).1 (cantorUnpair k).2
            rw [cantorPair_unpair] at h
            omega
          rw [ih _ hlt, cantorPair_unpair]

def bijection_list_nat_nat : Bijection (List Nat) Nat where
  toFun := encodeListNat
  invFun := decodeListNat
  left_inv := decodeListNat_encode
  right_inv := encodeListNat_decode

/-- **Theorem 1k (All Finite Lists of Naturals Fit in `ℵ₀`):** -/
theorem list_nat_countable : Countable (List Nat) :=
  countable_of_bijection bijection_list_nat_nat

/-- Constructive bijection `List Int ≃ Nat` (every finite integer polynomial
    `c₀ + c₁ x + ⋯ + c_d x^d` lives inside ONE countable list `ℵ₀`). -/
def bijection_list_int_nat : Bijection (List Int) Nat where
  toFun l := encodeListNat (l.map intToNat)
  invFun n := (decodeListNat n).map natToInt
  left_inv l := by
    rw [decodeListNat_encode, List.map_map]
    have hcomp : natToInt ∘ intToNat = id := funext bijection_int_nat.left_inv
    rw [hcomp, List.map_id]
  right_inv n := by
    rw [List.map_map]
    have hcomp : intToNat ∘ natToInt = id := funext bijection_int_nat.right_inv
    rw [hcomp, List.map_id, encodeListNat_decode]

/-- **Theorem 1l (All Finite Integer Polynomials `List Int` Fit in `ℵ₀`):** -/
theorem list_int_countable : Countable (List Int) :=
  countable_of_bijection bijection_list_int_nat

theorem list_int_enumerable : Enumerable (List Int) :=
  enumerable_of_bijection bijection_list_int_nat

-- =====================================================================
-- 2. INFINITY #2 — ENDLESS INWARD ZOOM (`2^ℵ₀`) & CONTINUUM UNCOUNTABILITY
-- =====================================================================

/-- An endless sequence of left/right (`false`/`true`) zoom choices into `[0, 1]`. -/
abbrev ZoomPath : Type := Nat → Bool

/-- Exact equivalence between `ratPow (1 / 2) n` and `Kernel.Halting.pow2Inv n`. -/
theorem ratPow_half_eq_pow2Inv (n : Nat) : ratPow ((1 : Rat) / 2) n = pow2Inv n := by
  induction n with
  | zero => rw [ratPow_zero, pow2Inv_zero]
  | succ n ih => rw [ratPow_succ, pow2Inv_succ, ih]; grind

theorem pow2Inv_anti {m n : Nat} (hmn : m ≤ n) : pow2Inv n ≤ pow2Inv m := by
  induction hmn with
  | refl => grind
  | @step k _ ih =>
      rw [pow2Inv_succ]
      have hp := pow2Inv_pos k
      grind

/-- Dyadic zoom bracket on `[0, 1]`: `false` zooms into the left half `[lo, mid]`,
    `true` zooms into the right half `[mid, hi]`. -/
def zoomBounds (p : ZoomPath) : Nat → Rat × Rat
  | 0     => (0, 1)
  | n + 1 =>
      let b := zoomBounds p n
      let mid := (b.1 + b.2) / 2
      if p n then (mid, b.2) else (b.1, mid)

def zoomLo (p : ZoomPath) (n : Nat) : Rat := (zoomBounds p n).1
def zoomHi (p : ZoomPath) (n : Nat) : Rat := (zoomBounds p n).2

/-- **Theorem 2a (Dyadic Zoom Stays Inside `[0, 1]`):** -/
theorem zoom_in_unit (p : ZoomPath) (n : Nat) :
    0 ≤ zoomLo p n ∧ zoomLo p n ≤ zoomHi p n ∧ zoomHi p n ≤ 1 := by
  induction n with
  | zero => simp only [zoomLo, zoomHi, zoomBounds]; grind
  | succ n ih =>
      simp only [zoomLo, zoomHi, zoomBounds] at ih ⊢
      cases p n <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

/-- **Theorem 2b (Exact Dyadic Zoom Width `(1 / 2)^n`):** -/
theorem zoom_width (p : ZoomPath) (n : Nat) :
    zoomHi p n - zoomLo p n = ratPow ((1 : Rat) / 2) n := by
  induction n with
  | zero => simp only [zoomLo, zoomHi, zoomBounds, ratPow]; grind
  | succ n ih =>
      rw [ratPow_succ, ← ih]
      simp only [zoomLo, zoomHi, zoomBounds]
      cases p n <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

/-- **Theorem 2c (Dyadic Zoom Brackets Nest Monotonically):** -/
theorem zoom_nested (p : ZoomPath) (n : Nat) :
    zoomLo p n ≤ zoomLo p (n + 1) ∧ zoomHi p (n + 1) ≤ zoomHi p n := by
  have hu := zoom_in_unit p n
  simp only [zoomLo, zoomHi, zoomBounds] at hu ⊢
  cases p n <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

theorem zoom_nested_le (p : ZoomPath) {m n : Nat} (hmn : m ≤ n) :
    zoomLo p m ≤ zoomLo p n ∧ zoomHi p n ≤ zoomHi p m := by
  induction hmn with
  | refl => exact ⟨by grind, by grind⟩
  | @step k _ ih =>
      have hs := zoom_nested p k
      exact ⟨by grind, by grind⟩

/-- **Theorem 2d (Every Dyadic Zoom Path Yields a Valid Cauchy Point in `[0, 1]`):** -/
theorem zoomLo_cauchy (p : ZoomPath) : IsCauchy (zoomLo p) := by
  intro ε hε
  rcases exists_pow2Inv_le ε hε with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  have hNm := zoom_nested_le p hm
  have hNn := zoom_nested_le p hn
  have hm_le := (zoom_in_unit p m).2.1
  have hn_le := (zoom_in_unit p n).2.1
  have hw := zoom_width p N
  rw [ratPow_half_eq_pow2Inv] at hw
  rw [ratAbs_le_iff]
  grind

theorem zoomLo_eq_zoomHi (p : ZoomPath) : CauchyEq (zoomLo p) (zoomHi p) := by
  intro ε hε
  rcases exists_pow2Inv_le ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hw := zoom_width p n
  rw [ratPow_half_eq_pow2Inv] at hw
  have hanti := pow2Inv_anti hn
  have hpos := pow2Inv_pos n
  rw [ratAbs_le_iff]
  grind

theorem zoomHi_cauchy (p : ZoomPath) : IsCauchy (zoomHi p) :=
  cauchyEq_of_cauchy_eq (zoomLo_cauchy p) (zoomLo_eq_zoomHi p)

-- Honest Edge Case — Dyadic Endpoint Glue (`0.1000... = 0.0111... = 1/2`):

/-- `true, false, false, ...` (binary `0.1000...` approaching `1/2` from above). -/
def pathHalfRight (n : Nat) : Bool := n == 0

/-- `false, true, true, ...` (binary `0.0111...` approaching `1/2` from below). -/
def pathHalfLeft (n : Nat) : Bool := n != 0

theorem pathHalf_distinct : pathHalfRight ≠ pathHalfLeft := by
  intro h
  have h0 := congrFun h 0
  simp only [pathHalfRight, pathHalfLeft] at h0
  exact Bool.noConfusion h0

theorem zoomBounds_pathHalfRight (n : Nat) :
    zoomBounds pathHalfRight (n + 1) = (1 / 2, 1 / 2 + ratPow (1 / 2) (n + 1)) := by
  induction n with
  | zero =>
      simp only [zoomBounds, pathHalfRight, ratPow]
      ext <;> grind
  | succ n ih =>
      change (let b := zoomBounds pathHalfRight (n + 1)
              let mid := (b.1 + b.2) / 2
              if pathHalfRight (n + 1) then (mid, b.2) else (b.1, mid)) = _
      rw [ih]
      have hf : pathHalfRight (n + 1) = false := by simp [pathHalfRight]
      simp only [hf, Bool.false_eq_true, ite_false, ratPow_succ]
      ext <;> grind

theorem zoomBounds_pathHalfLeft (n : Nat) :
    zoomBounds pathHalfLeft (n + 1) = (1 / 2 - ratPow (1 / 2) (n + 1), 1 / 2) := by
  induction n with
  | zero =>
      simp only [zoomBounds, pathHalfLeft, ratPow]
      ext <;> grind
  | succ n ih =>
      change (let b := zoomBounds pathHalfLeft (n + 1)
              let mid := (b.1 + b.2) / 2
              if pathHalfLeft (n + 1) then (mid, b.2) else (b.1, mid)) = _
      rw [ih]
      have ht : pathHalfLeft (n + 1) = true := by simp [pathHalfLeft]
      simp only [ht, ite_true, ratPow_succ]
      ext <;> grind

/-- **Theorem 2e (Honest Edge Case — Dyadic Endpoint Glue):**
    Two distinct binary zoom paths (`0.1000...` and `0.0111...`) converge to the exact
    same Cauchy point `1/2` — showing cleanly why naive binary digits glue at dyadic cuts. -/
theorem zoom_dyadic_glue :
    CauchyEq (zoomLo pathHalfRight) (zoomLo pathHalfLeft) := by
  intro ε hε
  rcases exists_pow2Inv_le ε hε with ⟨N, hN⟩
  refine ⟨N + 1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ k =>
      have hr : zoomLo pathHalfRight (k + 1) = 1 / 2 := by
        simp only [zoomLo, zoomBounds_pathHalfRight]
      have hl : zoomLo pathHalfLeft (k + 1) = 1 / 2 - ratPow (1 / 2) (k + 1) := by
        simp only [zoomLo, zoomBounds_pathHalfLeft]
      rw [hr, hl, ratPow_half_eq_pow2Inv]
      have hanti := pow2Inv_anti (show N ≤ k + 1 by omega)
      have hpos := pow2Inv_pos (k + 1)
      rw [ratAbs_le_iff]
      grind

-- Ternary Zoom (`[0, 1/3]` vs. `[2/3, 1]` — Strict Separation Mod `CauchyEq`!):

/-- Ternary Cantor-set zoom on `[0, 1]`: `false` zooms into the left third `[lo, lo + w/3]`,
    `true` zooms into the right third `[lo + 2w/3, hi]`, leaving the middle third as an
    open separation moat. -/
def terZoomBounds (p : ZoomPath) : Nat → Rat × Rat
  | 0     => (0, 1)
  | n + 1 =>
      let b := terZoomBounds p n
      if p n then (b.1 + 2 * (b.2 - b.1) / 3, b.2)
      else (b.1, b.1 + (b.2 - b.1) / 3)

def terZoomLo (p : ZoomPath) (n : Nat) : Rat := (terZoomBounds p n).1
def terZoomHi (p : ZoomPath) (n : Nat) : Rat := (terZoomBounds p n).2

theorem terZoom_in_unit (p : ZoomPath) (n : Nat) :
    0 ≤ terZoomLo p n ∧ terZoomLo p n ≤ terZoomHi p n ∧ terZoomHi p n ≤ 1 := by
  induction n with
  | zero => simp only [terZoomLo, terZoomHi, terZoomBounds]; grind
  | succ n ih =>
      simp only [terZoomLo, terZoomHi, terZoomBounds] at ih ⊢
      cases p n <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

/-- **Theorem 2f (Exact Ternary Zoom Width `(1 / 3)^n`):** -/
theorem terZoom_width (p : ZoomPath) (n : Nat) :
    terZoomHi p n - terZoomLo p n = ratPow ((1 : Rat) / 3) n := by
  induction n with
  | zero => simp only [terZoomLo, terZoomHi, terZoomBounds, ratPow]; grind
  | succ n ih =>
      rw [ratPow_succ, ← ih]
      simp only [terZoomLo, terZoomHi, terZoomBounds]
      cases p n <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

theorem terZoom_nested (p : ZoomPath) (n : Nat) :
    terZoomLo p n ≤ terZoomLo p (n + 1) ∧ terZoomHi p (n + 1) ≤ terZoomHi p n := by
  have hu := terZoom_in_unit p n
  simp only [terZoomLo, terZoomHi, terZoomBounds] at hu ⊢
  cases p n <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

theorem terZoom_nested_le (p : ZoomPath) {m n : Nat} (hmn : m ≤ n) :
    terZoomLo p m ≤ terZoomLo p n ∧ terZoomHi p n ≤ terZoomHi p m := by
  induction hmn with
  | refl => exact ⟨by grind, by grind⟩
  | @step k _ ih =>
      have hs := terZoom_nested p k
      exact ⟨by grind, by grind⟩

theorem ratPow_third_le_pow2Inv (n : Nat) :
    ratPow ((1 : Rat) / 3) n ≤ pow2Inv n := by
  rw [← ratPow_half_eq_pow2Inv]
  exact ratPow_mono (by grind) (by grind) n

/-- **Theorem 2g (Every Ternary Zoom Path Yields a Valid Cauchy Point in `[0, 1]`):** -/
theorem terZoomLo_cauchy (p : ZoomPath) : IsCauchy (terZoomLo p) := by
  intro ε hε
  rcases exists_pow2Inv_le ε hε with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  have hNm := terZoom_nested_le p hm
  have hNn := terZoom_nested_le p hn
  have hm_le := (terZoom_in_unit p m).2.1
  have hn_le := (terZoom_in_unit p n).2.1
  have hw := terZoom_width p N
  have h32 := ratPow_third_le_pow2Inv N
  rw [ratAbs_le_iff]
  grind

private theorem exists_first_diff {p q : ZoomPath} (hne : p ≠ q) :
    ∃ k : Nat, (∀ j : Nat, j < k → p j = q j) ∧ p k ≠ q k := by
  have hex : ∃ n : Nat, p n ≠ q n := by
    apply Classical.byContradiction
    intro h
    apply hne
    funext n
    apply Classical.byContradiction
    intro hneq
    exact h ⟨n, hneq⟩
  rcases hex with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hprev : ∃ j : Nat, j < n ∧ p j ≠ q j
      · rcases hprev with ⟨j, hjn, hj⟩
        exact ih j hjn hj
      · refine ⟨n, ?_, hn⟩
        intro j hjn
        apply Classical.byContradiction
        intro hj
        exact hprev ⟨j, hjn, hj⟩

private theorem terZoomBounds_eq_of_prefix {p q : ZoomPath} {k : Nat}
    (hpre : ∀ j : Nat, j < k → p j = q j) :
    terZoomBounds p k = terZoomBounds q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [terZoomBounds]
      rw [ih (fun j hj => hpre j (by omega)), hpre k (by omega)]

/-- **Theorem 2h (Ternary Zoom Strict Separation Mod `CauchyEq`):**
    Distinct zoom paths stay separated by at least `(1/3)^(k+1) > 0` forever, so
    `terZoomLo` embeds `ZoomPath` (`2^ℵ₀`) INJECTIVELY into `[0, 1]` modulo `CauchyEq`! -/
theorem terZoom_injective_mod_cauchy (p q : ZoomPath) (hne : p ≠ q) :
    ¬ CauchyEq (terZoomLo p) (terZoomLo q) := by
  intro heq
  rcases exists_first_diff hne with ⟨k, hpre, hdiff⟩
  have hbk : terZoomBounds p k = terZoomBounds q k := terZoomBounds_eq_of_prefix hpre
  have hgap_pos : (0 : Rat) < ratPow ((1 : Rat) / 3) (k + 1) := ratPow_pos (by grind) (k + 1)
  have hsep : ∀ m : Nat, k + 1 ≤ m →
      ratPow ((1 : Rat) / 3) (k + 1) ≤ ratAbs (terZoomLo p m - terZoomLo q m) := by
    intro m hm
    have hpm := terZoom_nested_le p hm
    have hqm := terZoom_nested_le q hm
    have hpm_le := (terZoom_in_unit p m).2.1
    have hqm_le := (terZoom_in_unit q m).2.1
    have hwk := terZoom_width p k
    have hw_step : ratPow ((1 : Rat) / 3) (k + 1) = (terZoomHi p k - terZoomLo p k) / 3 := by
      rw [ratPow_succ, ← hwk]; grind
    have hlo_eq : terZoomLo q k = terZoomLo p k := congrArg Prod.fst hbk.symm
    have hhi_eq : terZoomHi q k = terZoomHi p k := congrArg Prod.snd hbk.symm
    cases hp : p k <;> cases hq : q k
    · rw [hp, hq] at hdiff; exact False.elim (hdiff rfl)
    · have hp_hi : terZoomHi p (k + 1) = terZoomLo p k + (terZoomHi p k - terZoomLo p k) / 3 := by
        simp only [terZoomHi, terZoomLo, terZoomBounds, hp, Bool.false_eq_true, ite_false]
      have hq_lo : terZoomLo q (k + 1) = terZoomLo p k + 2 * (terZoomHi p k - terZoomLo p k) / 3 := by
        have h1 : terZoomLo q (k + 1) = terZoomLo q k + 2 * (terZoomHi q k - terZoomLo q k) / 3 := by
          simp only [terZoomLo, terZoomHi, terZoomBounds, hq, ite_true]
        rw [h1, hlo_eq, hhi_eq]
      have hdiff_ge : ratPow ((1 : Rat) / 3) (k + 1) ≤ terZoomLo q m - terZoomLo p m := by
        rw [hw_step]; grind
      unfold ratAbs; split <;> grind
    · have hp_lo : terZoomLo p (k + 1) = terZoomLo p k + 2 * (terZoomHi p k - terZoomLo p k) / 3 := by
        simp only [terZoomLo, terZoomHi, terZoomBounds, hp, ite_true]
      have hq_hi : terZoomHi q (k + 1) = terZoomLo p k + (terZoomHi p k - terZoomLo p k) / 3 := by
        have h1 : terZoomHi q (k + 1) = terZoomLo q k + (terZoomHi q k - terZoomLo q k) / 3 := by
          simp only [terZoomHi, terZoomLo, terZoomBounds, hq, Bool.false_eq_true, ite_false]
        rw [h1, hlo_eq, hhi_eq]
      have hdiff_ge : ratPow ((1 : Rat) / 3) (k + 1) ≤ terZoomLo p m - terZoomLo q m := by
        rw [hw_step]; grind
      unfold ratAbs; split <;> grind
    · rw [hp, hq] at hdiff; exact False.elim (hdiff rfl)
  rcases heq (ratPow ((1 : Rat) / 3) (k + 1) / 2) (by grind) with ⟨N, hN⟩
  let m : Nat := Nat.max N (k + 1)
  have h1 := hN m (Nat.le_max_left _ _)
  have h2 := hsep m (Nat.le_max_right _ _)
  grind

-- Uncountability of the Continuum (`ℵ₀ < 2^ℵ₀`, directly on Cauchy reals mod `CauchyEq`!):

/-- **Theorem 2i (No Numbered List Covers All Zoom Paths — `ℵ₀ < 2^ℵ₀`):**
    Direct 3-line corollary of `Kernel.Halting.cantor_no_surjection`. -/
theorem zoomPath_uncountable :
    ¬ ∃ e : Nat → ZoomPath, ∀ p : ZoomPath, ∃ n : Nat, e n = p := by
  rintro ⟨e, hsurj⟩
  apply cantor_no_surjection Nat
  refine ⟨e, fun g => ?_⟩
  rcases hsurj g with ⟨n, hn⟩
  exact ⟨n, fun x => congrFun hn x⟩

-- Cantor 1874 nested-thirds diagonal construction directly on Cauchy sequences in `[0, 1]`:

private noncomputable def diagIndex (L : Nat → Nat → Rat)
    (hL : ∀ k : Nat, IsCauchy (L k)) (k : Nat) : Nat :=
  Classical.choose (hL k (ratPow ((1 : Rat) / 3) (k + 2)) (ratPow_pos (by grind) (k + 2)))

private theorem diagIndex_spec (L : Nat → Nat → Rat) (hL : ∀ k : Nat, IsCauchy (L k)) (k : Nat) :
    ∀ m n : Nat, diagIndex L hL k ≤ m → diagIndex L hL k ≤ n →
      ratAbs (L k m - L k n) ≤ ratPow ((1 : Rat) / 3) (k + 2) :=
  Classical.choose_spec (hL k (ratPow ((1 : Rat) / 3) (k + 2)) (ratPow_pos (by grind) (k + 2)))

private noncomputable def diagBounds (L : Nat → Nat → Rat)
    (hL : ∀ k : Nat, IsCauchy (L k)) : Nat → Rat × Rat
  | 0     => (0, 1)
  | k + 1 =>
      let b := diagBounds L hL k
      let v := L k (diagIndex L hL k)
      if v ≤ (b.1 + b.2) / 2 then
        (b.1 + 2 * (b.2 - b.1) / 3, b.2)
      else
        (b.1, b.1 + (b.2 - b.1) / 3)

private noncomputable def diagPath (L : Nat → Nat → Rat)
    (hL : ∀ k : Nat, IsCauchy (L k)) (k : Nat) : Bool :=
  let b := diagBounds L hL k
  decide (L k (diagIndex L hL k) ≤ (b.1 + b.2) / 2)

private theorem terZoomBounds_diagPath (L : Nat → Nat → Rat)
    (hL : ∀ k : Nat, IsCauchy (L k)) (k : Nat) :
    terZoomBounds (diagPath L hL) k = diagBounds L hL k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [terZoomBounds, diagBounds, diagPath, ih]
      by_cases hle : L k (diagIndex L hL k) ≤ ((diagBounds L hL k).1 + (diagBounds L hL k).2) / 2
      · simp only [hle, decide_true, ite_true]
      · simp only [hle, decide_false, Bool.false_eq_true, ite_false]

/-- **Theorem 2j (True Continuum Uncountability Directly on Cauchy Reals Mod `CauchyEq`):**
    For EVERY countable list `L : Nat → (Nat → Rat)` of Cauchy sequences, there exists
    a Cauchy sequence `x` in `[0, 1]` that is NOT `CauchyEq` to ANY `L k`!
    (Cantor 1874 nested-thirds diagonal: at step `k`, pick the opposite third from the
    stabilized tail of `L k`, guaranteeing a permanent gap `≥ (1/18)·(1/3)^k > 0`
    with zero dyadic `0.999...` ambiguity!) -/
theorem cauchy_unit_interval_uncountable :
    ∀ L : Nat → (Nat → Rat), (∀ k : Nat, IsCauchy (L k)) →
      ∃ x : Nat → Rat, IsCauchy x ∧
        (∀ n : Nat, 0 ≤ x n ∧ x n ≤ 1) ∧
        (∀ k : Nat, ¬ CauchyEq x (L k)) := by
  intro L hL
  let p : ZoomPath := diagPath L hL
  refine ⟨terZoomLo p, terZoomLo_cauchy p, ?_, ?_⟩
  · intro n
    have hu := terZoom_in_unit p n
    exact ⟨hu.1, by grind⟩
  · intro k heq
    let N_k : Nat := diagIndex L hL k
    let v : Rat := L k N_k
    let w : Rat := ratPow ((1 : Rat) / 3) k
    have hw_pos : (0 : Rat) < w := ratPow_pos (by grind) k
    have hwk : terZoomHi p k - terZoomLo p k = w := terZoom_width p k
    have hwk2 : ratPow ((1 : Rat) / 3) (k + 2) = w / 9 := by
      simp only [w, ratPow_succ]; grind
    have hbk : terZoomBounds p k = diagBounds L hL k := terZoomBounds_diagPath L hL k
    have hgap : ∀ m : Nat, Nat.max N_k (k + 1) ≤ m →
        w / 18 ≤ ratAbs (terZoomLo p m - L k m) := by
      intro m hm
      have hmN : N_k ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
      have hmk : k + 1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      have htail := (ratAbs_le_iff _ _).mp (diagIndex_spec L hL k m N_k hmN (Nat.le_refl N_k))
      rw [hwk2] at htail
      have hnest := terZoom_nested_le p hmk
      have hle_m := (terZoom_in_unit p m).2.1
      by_cases hle : v ≤ (terZoomLo p k + terZoomHi p k) / 2
      · have hp_true : p k = true := by
          simp only [p, diagPath, ← hbk]
          exact decide_eq_true hle
        have hlo_next : terZoomLo p (k + 1) = terZoomLo p k + 2 * w / 3 := by
          have h1 : terZoomLo p (k + 1) = terZoomLo p k + 2 * (terZoomHi p k - terZoomLo p k) / 3 := by
            simp only [terZoomLo, terZoomHi, terZoomBounds, hp_true, ite_true]
          rw [h1, hwk]
        have hdiff_ge : w / 18 ≤ terZoomLo p m - L k m := by
          have : terZoomLo p k + 2 * w / 3 ≤ terZoomLo p m := by rw [← hlo_next]; exact hnest.1
          have : L k m ≤ v + w / 9 := by grind
          grind
        unfold ratAbs; split <;> grind
      · have hp_false : p k = false := by
          simp only [p, diagPath, ← hbk]
          exact decide_eq_false hle
        have hhi_next : terZoomHi p (k + 1) = terZoomLo p k + w / 3 := by
          have h1 : terZoomHi p (k + 1) = terZoomLo p k + (terZoomHi p k - terZoomLo p k) / 3 := by
            simp only [terZoomHi, terZoomLo, terZoomBounds, hp_false, Bool.false_eq_true, ite_false]
          rw [h1, hwk]
        have hdiff_ge : w / 18 ≤ L k m - terZoomLo p m := by
          have : terZoomLo p m ≤ terZoomLo p k + w / 3 := by
            have := hnest.2; rw [hhi_next] at this; grind
          have : v - w / 9 ≤ L k m := by grind
          grind
        unfold ratAbs; split <;> grind
    rcases heq (w / 36) (by grind) with ⟨M, hM⟩
    let m : Nat := Nat.max M (Nat.max N_k (k + 1))
    have h1 := hM m (Nat.le_max_left _ _)
    have h2 := hgap m (Nat.le_max_right _ _)
    grind

-- =====================================================================
-- 3. THE CONTINUOUS COLLAPSE THEOREM (`|C(ℝ, ℝ)| = 2^ℵ₀`, NEVER `2^(2^ℵ₀)`)
-- =====================================================================

/-- **Theorem 3a (Cantor's Higher Tower Comes ONLY from Discontinuous `Bool` Snapping):**
    Allowing arbitrary discontinuous `Bool`-valued predicates on the continuum strictly
    jumps ABOVE `2^ℵ₀` (`2^ℵ₀ < 2^(2^ℵ₀)`) — another 3-line corollary of Lawvere/Cantor. -/
theorem cantor_higher_tower :
    ¬ ∃ f : ZoomPath → (ZoomPath → Bool), ∀ g : ZoomPath → Bool, ∃ p : ZoomPath, f p = g := by
  rintro ⟨f, hsurj⟩
  apply cantor_no_surjection ZoomPath
  refine ⟨f, fun g => ?_⟩
  rcases hsurj g with ⟨p, hp⟩
  exact ⟨p, fun x => congrFun hp x⟩

-- Continuous real functions on Cauchy sequences:

/-- Constant rational Cauchy sequence representing `q ∈ ℚ ⊂ ℝ`. -/
def constSeq (q : Rat) : Nat → Rat := fun _ => q

theorem constSeq_cauchy (q : Rat) : IsCauchy (constSeq q) := isCauchy_const q

/-- Eventual strict proximity `|x n - y n| < δ` for Cauchy sequences. -/
def CauchyNear (x y : Nat → Rat) (δ : Rat) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (x n - y n) < δ

/-- Continuity of an operator `F : (Nat → Rat) → (Nat → Rat)` on Cauchy reals:
    maps Cauchy sequences to Cauchy sequences, with standard `ε–δ` continuity. -/
def IsContinuousCauchy (F : (Nat → Rat) → (Nat → Rat)) : Prop :=
  (∀ x : Nat → Rat, IsCauchy x → IsCauchy (F x)) ∧
  (∀ x : Nat → Rat, IsCauchy x → ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧ ∀ y : Nat → Rat, IsCauchy y →
      CauchyNear x y δ → CauchyNear (F x) (F y) ε)

theorem cauchyNear_mono {x y : Nat → Rat} {δ₁ δ₂ : Rat}
    (h : CauchyNear x y δ₁) (hle : δ₁ ≤ δ₂) : CauchyNear x y δ₂ := by
  rcases h with ⟨N, hN⟩
  exact ⟨N, fun n hn => by have := hN n hn; grind⟩

theorem cauchyNear_of_cauchyEq {x y : Nat → Rat} {δ : Rat}
    (h : CauchyEq x y) (hδ : 0 < δ) : CauchyNear x y δ := by
  rcases h (δ / 2) (by grind) with ⟨N, hN⟩
  exact ⟨N, fun n hn => by have := hN n hn; grind⟩

/-- Non-vacuity witness: the identity function is continuous on Cauchy reals. -/
theorem id_isContinuousCauchy : IsContinuousCauchy (fun x => x) :=
  ⟨fun _ hx => hx, fun _ _ ε hε => ⟨ε, hε, fun _ _ hnear => hnear⟩⟩

/-- Non-vacuity witness: any constant Cauchy sequence gives a continuous constant function. -/
theorem const_isContinuousCauchy {c : Nat → Rat} (hc : IsCauchy c) :
    IsContinuousCauchy (fun _ => c) :=
  ⟨fun _ _ => hc, fun _ _ ε hε =>
    ⟨1, by grind, fun _ _ _ => ⟨0, fun _ _ => by unfold ratAbs; split <;> grind⟩⟩⟩

/-- **Theorem 3b (Continuous Operators Automatically Respect `CauchyEq`):** -/
theorem isContinuousCauchy_respects_eq {F : (Nat → Rat) → (Nat → Rat)}
    (hF : IsContinuousCauchy F) {x y : Nat → Rat}
    (hx : IsCauchy x) (hy : IsCauchy y) (heq : CauchyEq x y) :
    CauchyEq (F x) (F y) := by
  intro ε hε
  rcases hF.2 x hx ε hε with ⟨δ, hδ, hmod⟩
  rcases hmod y hy (cauchyNear_of_cauchyEq heq hδ) with ⟨N, hN⟩
  exact ⟨N, fun n hn => by have := hN n hn; grind⟩

/-- **Theorem 3c (Rational Rigidity of Continuous Real Functions):**
    Every continuous function `ℝ → ℝ` is 100% uniquely determined by its values on
    the COUNTABLE rational skeleton `ℚ`! If `F` and `G` agree on all `constSeq q`,
    they agree on EVERY Cauchy real `x`! -/
theorem continuous_determined_by_rat {F G : (Nat → Rat) → (Nat → Rat)}
    (hF : IsContinuousCauchy F) (hG : IsContinuousCauchy G)
    (hagree : ∀ q : Rat, CauchyEq (F (constSeq q)) (G (constSeq q))) :
    ∀ x : Nat → Rat, IsCauchy x → CauchyEq (F x) (G x) := by
  intro x hx ε hε
  rcases hF.2 x hx (ε / 3) (by grind) with ⟨δ₁, hδ₁, hmodF⟩
  rcases hG.2 x hx (ε / 3) (by grind) with ⟨δ₂, hδ₂, hmodG⟩
  let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  have hδ_pos : 0 < δ := by simp only [δ]; split <;> grind
  have hδ_le1 : δ ≤ δ₁ := by simp only [δ]; split <;> grind
  have hδ_le2 : δ ≤ δ₂ := by simp only [δ]; split <;> grind
  rcases hx (δ / 2) (by grind) with ⟨M, hM⟩
  let q : Rat := x M
  have hnear : CauchyNear x (constSeq q) δ :=
    ⟨M, fun n hn => by
      have h1 := hM n M hn (Nat.le_refl M)
      simp only [constSeq, q]; grind⟩
  rcases hmodF (constSeq q) (constSeq_cauchy q) (cauchyNear_mono hnear hδ_le1) with ⟨N₁, hN₁⟩
  rcases hmodG (constSeq q) (constSeq_cauchy q) (cauchyNear_mono hnear hδ_le2) with ⟨N₂, hN₂⟩
  rcases hagree q (ε / 3) (by grind) with ⟨N₃, hN₃⟩
  refine ⟨Nat.max N₁ (Nat.max N₂ N₃), fun n hn => ?_⟩
  have d1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
  have d3 := hN₃ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
  have hsp : F x n - G x n =
      (F x n - F (constSeq q) n) +
      ((F (constSeq q) n - G (constSeq q) n) + (G (constSeq q) n - G x n)) := by grind
  rw [hsp]
  have t1 := ratAbs_tri (F x n - F (constSeq q) n)
    ((F (constSeq q) n - G (constSeq q) n) + (G (constSeq q) n - G x n))
  have t2 := ratAbs_tri (F (constSeq q) n - G (constSeq q) n) (G (constSeq q) n - G x n)
  rw [ratAbs_sub_comm (G (constSeq q) n) (G x n)] at t2
  grind

-- Exact 4D Quaternion analogue (`ℍ → ℍ` pinned by countable `QuatQ`!):

def qConstSeq (q : QuatQ) : Nat → QuatQ := fun _ => q

theorem qConstSeq_cauchy (q : QuatQ) : QCauchy (qConstSeq q) := qcauchy_const q

def QCauchyNear (x y : Nat → QuatQ) (δ : Rat) : Prop :=
  CauchyNear (fun n => (x n).w) (fun n => (y n).w) δ ∧
  CauchyNear (fun n => (x n).x) (fun n => (y n).x) δ ∧
  CauchyNear (fun n => (x n).y) (fun n => (y n).y) δ ∧
  CauchyNear (fun n => (x n).z) (fun n => (y n).z) δ

def IsQContinuousCauchy (F : (Nat → QuatQ) → (Nat → QuatQ)) : Prop :=
  (∀ x : Nat → QuatQ, QCauchy x → QCauchy (F x)) ∧
  (∀ x : Nat → QuatQ, QCauchy x → ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧ ∀ y : Nat → QuatQ, QCauchy y →
      QCauchyNear x y δ → QCauchyNear (F x) (F y) ε)

theorem qCauchyNear_mono {x y : Nat → QuatQ} {δ₁ δ₂ : Rat}
    (h : QCauchyNear x y δ₁) (hle : δ₁ ≤ δ₂) : QCauchyNear x y δ₂ :=
  ⟨cauchyNear_mono h.1 hle, cauchyNear_mono h.2.1 hle,
   cauchyNear_mono h.2.2.1 hle, cauchyNear_mono h.2.2.2 hle⟩

theorem qCauchyNear_of_qCauchyEq {x y : Nat → QuatQ} {δ : Rat}
    (h : QCauchyEq x y) (hδ : 0 < δ) : QCauchyNear x y δ :=
  ⟨cauchyNear_of_cauchyEq h.1 hδ, cauchyNear_of_cauchyEq h.2.1 hδ,
   cauchyNear_of_cauchyEq h.2.2.1 hδ, cauchyNear_of_cauchyEq h.2.2.2 hδ⟩

theorem qId_isQContinuousCauchy : IsQContinuousCauchy (fun x => x) :=
  ⟨fun _ hx => hx, fun _ _ ε hε => ⟨ε, hε, fun _ _ hnear => hnear⟩⟩

theorem isQContinuousCauchy_respects_eq {F : (Nat → QuatQ) → (Nat → QuatQ)}
    (hF : IsQContinuousCauchy F) {x y : Nat → QuatQ}
    (hx : QCauchy x) (hy : QCauchy y) (heq : QCauchyEq x y) :
    QCauchyEq (F x) (F y) := by
  have hcomp : ∀ ε : Rat, 0 < ε → QCauchyNear (F x) (F y) ε := by
    intro ε hε
    rcases hF.2 x hx ε hε with ⟨δ, hδ, hmod⟩
    exact hmod y hy (qCauchyNear_of_qCauchyEq heq hδ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε; rcases (hcomp ε hε).1 with ⟨N, hN⟩; exact ⟨N, fun n hn => by have := hN n hn; grind⟩
  · intro ε hε; rcases (hcomp ε hε).2.1 with ⟨N, hN⟩; exact ⟨N, fun n hn => by have := hN n hn; grind⟩
  · intro ε hε; rcases (hcomp ε hε).2.2.1 with ⟨N, hN⟩; exact ⟨N, fun n hn => by have := hN n hn; grind⟩
  · intro ε hε; rcases (hcomp ε hε).2.2.2 with ⟨N, hN⟩; exact ⟨N, fun n hn => by have := hN n hn; grind⟩

/-- **Theorem 3d (Rational Rigidity of Continuous 4D Quaternion Functions):**
    Every continuous quaternion function `ℍ → ℍ` is 100% uniquely determined by its
    values on the COUNTABLE rational quaternion skeleton `QuatQ`! -/
theorem qContinuous_determined_by_quatQ {F G : (Nat → QuatQ) → (Nat → QuatQ)}
    (hF : IsQContinuousCauchy F) (hG : IsQContinuousCauchy G)
    (hagree : ∀ q : QuatQ, QCauchyEq (F (qConstSeq q)) (G (qConstSeq q))) :
    ∀ x : Nat → QuatQ, QCauchy x → QCauchyEq (F x) (G x) := by
  intro x hx
  have htri3 : ∀ (a b c d : Nat → Rat) (ε : Rat), 0 < ε →
      CauchyNear a b (ε / 3) → CauchyNear d c (ε / 3) → CauchyEq b c →
      ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (a n - d n) ≤ ε := by
    intro a b c d ε hε hab hdc hbc
    rcases hab with ⟨N₁, hN₁⟩
    rcases hdc with ⟨N₂, hN₂⟩
    rcases hbc (ε / 3) (by grind) with ⟨N₃, hN₃⟩
    refine ⟨Nat.max N₁ (Nat.max N₂ N₃), fun n hn => ?_⟩
    have d1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have d2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
    have d3 := hN₃ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
    have hsp : a n - d n = (a n - b n) + ((b n - c n) + (c n - d n)) := by grind
    rw [hsp]
    have t1 := ratAbs_tri (a n - b n) ((b n - c n) + (c n - d n))
    have t2 := ratAbs_tri (b n - c n) (c n - d n)
    rw [ratAbs_sub_comm (c n) (d n)] at t2
    grind
  have hstep : ∀ ε : Rat, 0 < ε →
      ∃ q : QuatQ, QCauchyNear (F x) (F (qConstSeq q)) (ε / 3) ∧
                   QCauchyNear (G x) (G (qConstSeq q)) (ε / 3) := by
    intro ε hε
    rcases hF.2 x hx (ε / 3) (by grind) with ⟨δ₁, hδ₁, hmodF⟩
    rcases hG.2 x hx (ε / 3) (by grind) with ⟨δ₂, hδ₂, hmodG⟩
    let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
    have hδ_pos : 0 < δ := by simp only [δ]; split <;> grind
    have hδ_le1 : δ ≤ δ₁ := by simp only [δ]; split <;> grind
    have hδ_le2 : δ ≤ δ₂ := by simp only [δ]; split <;> grind
    rcases hx.1 (δ / 2) (by grind) with ⟨Mw, hMw⟩
    rcases hx.2.1 (δ / 2) (by grind) with ⟨Mx, hMx⟩
    rcases hx.2.2.1 (δ / 2) (by grind) with ⟨My, hMy⟩
    rcases hx.2.2.2 (δ / 2) (by grind) with ⟨Mz, hMz⟩
    let M : Nat := Nat.max Mw (Nat.max Mx (Nat.max My Mz))
    have hMwM : Mw ≤ M := Nat.le_max_left _ _
    have hMxM : Mx ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hMyM : My ≤ M :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hMzM : Mz ≤ M :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    let q : QuatQ := x M
    have hnear : QCauchyNear x (qConstSeq q) δ :=
      ⟨⟨M, fun n hn => by have := hMw n M (Nat.le_trans hMwM hn) hMwM; simp only [qConstSeq, q]; grind⟩,
       ⟨M, fun n hn => by have := hMx n M (Nat.le_trans hMxM hn) hMxM; simp only [qConstSeq, q]; grind⟩,
       ⟨M, fun n hn => by have := hMy n M (Nat.le_trans hMyM hn) hMyM; simp only [qConstSeq, q]; grind⟩,
       ⟨M, fun n hn => by have := hMz n M (Nat.le_trans hMzM hn) hMzM; simp only [qConstSeq, q]; grind⟩⟩
    exact ⟨q,
      hmodF (qConstSeq q) (qConstSeq_cauchy q) (qCauchyNear_mono hnear hδ_le1),
      hmodG (qConstSeq q) (qConstSeq_cauchy q) (qCauchyNear_mono hnear hδ_le2)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    rcases hstep ε hε with ⟨q, h1, h2⟩
    exact htri3 _ _ _ _ ε hε h1.1 h2.1 (hagree q).1
  · intro ε hε
    rcases hstep ε hε with ⟨q, h1, h2⟩
    exact htri3 _ _ _ _ ε hε h1.2.1 h2.2.1 (hagree q).2.1
  · intro ε hε
    rcases hstep ε hε with ⟨q, h1, h2⟩
    exact htri3 _ _ _ _ ε hε h1.2.2.1 h2.2.2.1 (hagree q).2.2.1
  · intro ε hε
    rcases hstep ε hε with ⟨q, h1, h2⟩
    exact htri3 _ _ _ _ ε hε h1.2.2.2 h2.2.2.2 (hagree q).2.2.2

-- Exact Cardinality Collapse to `2^ℵ₀` (`ZoomPath`):

/-- **Theorem 3e (`(2^ℵ₀)^ℵ₀ = 2^ℵ₀` — Explicit Bijection):**
    A countably infinite sequence of zoom paths packs losslessly into ONE zoom path! -/
def zoomPath_seq_bijection : Bijection (Nat → ZoomPath) ZoomPath where
  toFun f k :=
    let p := cantorUnpair k
    f p.1 p.2
  invFun z i j := z (cantorPair i j)
  left_inv f := by
    funext i j
    simp only [cantorUnpair_pair]
  right_inv z := by
    funext k
    simp only [cantorPair_unpair]

/-- Clean pair-coding injection `(Nat → Nat) → ZoomPath` (zero prefix coding, zero axioms!). -/
def encodeNatSeq (a : Nat → Nat) : ZoomPath :=
  fun k =>
    let p := cantorUnpair k
    decide (a p.1 = p.2)

theorem encodeNatSeq_injective : Function.Injective encodeNatSeq := by
  intro a b hab
  funext i
  have hk := congrFun hab (cantorPair i (a i))
  simp only [encodeNatSeq, cantorUnpair_pair, decide_true] at hk
  exact (of_decide_eq_true hk.symm).symm

/-- Constructive injection `(Nat → Rat) → ZoomPath`: every rational sequence fits in ONE `ZoomPath`. -/
def encodeRatSeq (s : Nat → Rat) : ZoomPath :=
  encodeNatSeq (fun n => ratToNat (s n))

theorem encodeRatSeq_injective : Function.Injective encodeRatSeq := by
  intro s₁ s₂ h
  have hn := encodeNatSeq_injective h
  funext n
  exact ratToNat_injective (congrFun hn n)

/-- **Theorem 3f (Every Cauchy Sequence Encodes Injectively into `ZoomPath`):** -/
theorem cauchy_seq_injects_into_zoomPath :
    ∃ E : (Nat → Rat) → ZoomPath, Function.Injective E :=
  ⟨encodeRatSeq, encodeRatSeq_injective⟩

/-- Constructive injection `(Nat → QuatQ) → ZoomPath`. -/
def encodeQuatSeq (s : Nat → QuatQ) : ZoomPath :=
  encodeNatSeq (fun n => quatQToNat (s n))

theorem encodeQuatSeq_injective : Function.Injective encodeQuatSeq := by
  intro s₁ s₂ h
  have hn := encodeNatSeq_injective h
  funext n
  exact quatQToNat_injective (congrFun hn n)

/-- Constructive injection `(Rat → (Nat → Rat)) → ZoomPath` via `zoomPath_seq_bijection`. -/
def encodeRatFn (g : Rat → (Nat → Rat)) : ZoomPath :=
  zoomPath_seq_bijection.toFun (fun n => encodeRatSeq (g (natToRat n)))

theorem encodeRatFn_injective : Function.Injective encodeRatFn := by
  intro g₁ g₂ h
  have hseq := zoomPath_seq_bijection.toFun_injective h
  funext q
  rcases natToRat_surjective q with ⟨n, hn⟩
  rw [← hn]
  exact encodeRatSeq_injective (congrFun hseq n)

/-- **Theorem 3g (`|ℚ → ℝ| ≤ 2^ℵ₀` — Rational-Indexed Families Inject into `ZoomPath`):** -/
theorem rat_to_cauchy_injects_into_zoomPath :
    ∃ E : (Rat → (Nat → Rat)) → ZoomPath, Function.Injective E :=
  ⟨encodeRatFn, encodeRatFn_injective⟩

/-- Constructive injection `(QuatQ → (Nat → QuatQ)) → ZoomPath`. -/
def encodeQuatFn (g : QuatQ → (Nat → QuatQ)) : ZoomPath :=
  zoomPath_seq_bijection.toFun (fun n => encodeQuatSeq (g (natToQuatQ n)))

theorem encodeQuatFn_injective : Function.Injective encodeQuatFn := by
  intro g₁ g₂ h
  have hseq := zoomPath_seq_bijection.toFun_injective h
  funext q
  rcases natToQuatQ_surjective q with ⟨n, hn⟩
  rw [← hn]
  exact encodeQuatSeq_injective (congrFun hseq n)

-- Canonical Cauchy representatives (mod `CauchyEq`) & exact cardinality collapse of `C(ℝ, ℝ)` and `C(ℍ, ℍ)`:

/-- Pure Lean 4 core representative chooser on any `Quotient s` (using `Quotient.exists_rep`). -/
private noncomputable def quotOut {α : Type u} {s : Setoid α} (q : Quotient s) : α :=
  Classical.choose (Quotient.exists_rep q)

private theorem quotOut_eq {α : Type u} {s : Setoid α} (q : Quotient s) :
    Quotient.mk s (quotOut q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

def cauchySetoid : Setoid (Nat → Rat) where
  r := CauchyEq
  iseqv := ⟨cauchyEq_refl, fun h => cauchyEq_symm h, fun h1 h2 => cauchyEq_trans h1 h2⟩

abbrev CauchyReal : Type := Quotient cauchySetoid

/-- Canonical representative of each `CauchyEq` equivalence class. -/
noncomputable def canonicalRep (s : Nat → Rat) : Nat → Rat :=
  quotOut (Quotient.mk cauchySetoid s)

theorem canonicalRep_eq_of_cauchyEq {a b : Nat → Rat} (h : CauchyEq a b) :
    canonicalRep a = canonicalRep b :=
  congrArg quotOut (Quotient.sound (s := cauchySetoid) h)

theorem canonicalRep_cauchyEq (s : Nat → Rat) : CauchyEq (canonicalRep s) s :=
  Quotient.exact (s := cauchySetoid) (quotOut_eq (Quotient.mk cauchySetoid s))

/-- Extensional equality of continuous real functions on all Cauchy reals. -/
def ContFnEq (F G : (Nat → Rat) → (Nat → Rat)) : Prop :=
  ∀ x : Nat → Rat, IsCauchy x → CauchyEq (F x) (G x)

def contFnSetoid : Setoid { F : (Nat → Rat) → (Nat → Rat) // IsContinuousCauchy F } where
  r F G := ContFnEq F.1 G.1
  iseqv :=
    ⟨fun _ _ _ => cauchyEq_refl _,
     fun h x hx => cauchyEq_symm (h x hx),
     fun h1 h2 x hx => cauchyEq_trans (h1 x hx) (h2 x hx)⟩

/-- The space `C(ℝ, ℝ)` of continuous real functions modulo extensional Cauchy equality. -/
abbrev ContRealFn : Type := Quotient contFnSetoid

/-- Encode any continuous real function into ONE `ZoomPath` by canonically sampling on `ℚ`. -/
noncomputable def encodeContFn
    (F : { F : (Nat → Rat) → (Nat → Rat) // IsContinuousCauchy F }) : ZoomPath :=
  encodeRatFn (fun q => canonicalRep (F.1 (constSeq q)))

/-- **Theorem 3h (Exact Faithfulness of the Continuous Collapse Encoding):**
    Two continuous real functions get the EXACT same `ZoomPath` code IF AND ONLY IF
    they are extensionally equal on EVERY Cauchy real `x`! -/
theorem encodeContFn_eq_iff
    (F G : { F : (Nat → Rat) → (Nat → Rat) // IsContinuousCauchy F }) :
    encodeContFn F = encodeContFn G ↔ ContFnEq F.1 G.1 := by
  constructor
  · intro heq
    have hfun := encodeRatFn_injective heq
    refine continuous_determined_by_rat F.2 G.2 (fun q => ?_)
    have hq : canonicalRep (F.1 (constSeq q)) = canonicalRep (G.1 (constSeq q)) :=
      congrFun hfun q
    have h1 := canonicalRep_cauchyEq (F.1 (constSeq q))
    have h2 := canonicalRep_cauchyEq (G.1 (constSeq q))
    rw [hq] at h1
    exact cauchyEq_trans (cauchyEq_symm h1) h2
  · intro hce
    unfold encodeContFn
    apply congrArg encodeRatFn
    funext q
    exact canonicalRep_eq_of_cauchyEq (hce (constSeq q) (constSeq_cauchy q))

/-- **Theorem 3i (THE CONTINUOUS COLLAPSE THEOREM — `|C(ℝ, ℝ)| ≤ 2^ℵ₀`):**
    The ENTIRE space `ContRealFn` of continuous real functions `ℝ → ℝ` (modulo
    extensional Cauchy equality!) injects into a SINGLE `ZoomPath` (`2^ℵ₀`) —
    NEVER climbing Cantor's higher tower `2^(2^ℵ₀)`! -/
theorem continuous_collapse_to_continuum :
    ∃ E : ContRealFn → ZoomPath, Function.Injective E := by
  refine ⟨Quotient.lift encodeContFn (fun F G h => (encodeContFn_eq_iff F G).mpr h), ?_⟩
  intro c₁ c₂ h
  refine Quotient.inductionOn₂ c₁ c₂ (fun F G hfg => ?_) h
  exact Quotient.sound (s := contFnSetoid) ((encodeContFn_eq_iff F G).mp hfg)

private def terConstCont (p : ZoomPath) :
    { F : (Nat → Rat) → (Nat → Rat) // IsContinuousCauchy F } :=
  ⟨fun _ => terZoomLo p, const_isContinuousCauchy (terZoomLo_cauchy p)⟩

/-- Matching lower bound (`2^ℵ₀ ≤ |C(ℝ, ℝ)|`): constant ternary-zoom functions embed
    `ZoomPath` injectively into `ContRealFn` — pinning `|C(ℝ, ℝ)| = 2^ℵ₀` exactly! -/
theorem continuum_embeds_into_continuous :
    ∃ I : ZoomPath → ContRealFn, Function.Injective I := by
  refine ⟨fun p => Quotient.mk contFnSetoid (terConstCont p), ?_⟩
  intro p q h
  have hce : contFnSetoid.r (terConstCont p) (terConstCont q) :=
    Quotient.exact (s := contFnSetoid) h
  have h0 : CauchyEq (terZoomLo p) (terZoomLo q) := hce (constSeq 0) (constSeq_cauchy 0)
  apply Classical.byContradiction
  intro hne
  exact terZoom_injective_mod_cauchy p q hne h0

-- Exact 4D Quaternion Collapse (`|C(ℍ, ℍ)| ≤ 2^ℵ₀`):

def qCauchySetoid : Setoid (Nat → QuatQ) where
  r := QCauchyEq
  iseqv := ⟨qcauchyEq_refl, fun h => qcauchyEq_symm h, fun h1 h2 => qcauchyEq_trans h1 h2⟩

noncomputable def qCanonicalRep (s : Nat → QuatQ) : Nat → QuatQ :=
  quotOut (Quotient.mk qCauchySetoid s)

theorem qCanonicalRep_eq_of_qCauchyEq {a b : Nat → QuatQ} (h : QCauchyEq a b) :
    qCanonicalRep a = qCanonicalRep b :=
  congrArg quotOut (Quotient.sound (s := qCauchySetoid) h)

theorem qCanonicalRep_qCauchyEq (s : Nat → QuatQ) : QCauchyEq (qCanonicalRep s) s :=
  Quotient.exact (s := qCauchySetoid) (quotOut_eq (Quotient.mk qCauchySetoid s))

def QContFnEq (F G : (Nat → QuatQ) → (Nat → QuatQ)) : Prop :=
  ∀ x : Nat → QuatQ, QCauchy x → QCauchyEq (F x) (G x)

def qContFnSetoid : Setoid { F : (Nat → QuatQ) → (Nat → QuatQ) // IsQContinuousCauchy F } where
  r F G := QContFnEq F.1 G.1
  iseqv :=
    ⟨fun _ _ _ => qcauchyEq_refl _,
     fun h x hx => qcauchyEq_symm (h x hx),
     fun h1 h2 x hx => qcauchyEq_trans (h1 x hx) (h2 x hx)⟩

/-- The space `C(ℍ, ℍ)` of continuous 4D quaternion functions modulo extensional Cauchy equality. -/
abbrev QContFn : Type := Quotient qContFnSetoid

noncomputable def encodeQContFn
    (F : { F : (Nat → QuatQ) → (Nat → QuatQ) // IsQContinuousCauchy F }) : ZoomPath :=
  encodeQuatFn (fun q => qCanonicalRep (F.1 (qConstSeq q)))

theorem encodeQContFn_eq_iff
    (F G : { F : (Nat → QuatQ) → (Nat → QuatQ) // IsQContinuousCauchy F }) :
    encodeQContFn F = encodeQContFn G ↔ QContFnEq F.1 G.1 := by
  constructor
  · intro heq
    have hfun := encodeQuatFn_injective heq
    refine qContinuous_determined_by_quatQ F.2 G.2 (fun q => ?_)
    have hq : qCanonicalRep (F.1 (qConstSeq q)) = qCanonicalRep (G.1 (qConstSeq q)) :=
      congrFun hfun q
    have h1 := qCanonicalRep_qCauchyEq (F.1 (qConstSeq q))
    have h2 := qCanonicalRep_qCauchyEq (G.1 (qConstSeq q))
    rw [hq] at h1
    exact qcauchyEq_trans (qcauchyEq_symm h1) h2
  · intro hce
    unfold encodeQContFn
    apply congrArg encodeQuatFn
    funext q
    exact qCanonicalRep_eq_of_qCauchyEq (hce (qConstSeq q) (qConstSeq_cauchy q))

/-- **Theorem 3j (4D Quaternion Continuous Collapse — `|C(ℍ, ℍ)| ≤ 2^ℵ₀`):**
    Even ALL continuous 4D quaternion functions `ℍ → ℍ` collapse cleanly back into
    a single `ZoomPath` (`2^ℵ₀`)! -/
theorem qContinuous_collapse_to_continuum :
    ∃ E : QContFn → ZoomPath, Function.Injective E := by
  refine ⟨Quotient.lift encodeQContFn (fun F G h => (encodeQContFn_eq_iff F G).mpr h), ?_⟩
  intro c₁ c₂ h
  refine Quotient.inductionOn₂ c₁ c₂ (fun F G hfg => ?_) h
  exact Quotient.sound (s := qContFnSetoid) ((encodeQContFn_eq_iff F G).mp hfg)

-- =====================================================================
-- 4. OUTWARD ↔ INWARD DUALITY & GEOMETRIC CIRCLE HORIZON (`QuatQ`)
-- =====================================================================

/-- **Theorem 4a (Reciprocal Flips Outward `[1, ∞)` Into Inward `(0, 1]`):** -/
theorem recip_outward_to_inward {x : Rat} (hx : 1 ≤ x) :
    (0 : Rat) < (1 : Rat) / x ∧ (1 : Rat) / x ≤ 1 := by
  have hx_pos : (0 : Rat) < x := by grind
  exact ⟨rat_div_pos (by grind) hx_pos, (rat_div_le_iff hx_pos).mpr (by grind)⟩

/-- Dual direction: reciprocal flips inward `(0, 1]` right back into outward `[1, ∞)`. -/
theorem recip_inward_to_outward {x : Rat} (hpos : 0 < x) (hle : x ≤ 1) :
    (1 : Rat) ≤ (1 : Rat) / x :=
  (rat_le_div_iff hpos).mpr (by grind)

/-- **Theorem 4b (Reciprocal Strictly Reverses Order):**
    Stepping further outward (`x < y`) is strictly zooming further inward (`1/y < 1/x`). -/
theorem recip_strict_anti {x y : Rat} (hx : 0 < x) (hxy : x < y) :
    (1 : Rat) / y < (1 : Rat) / x := by
  have hy : (0 : Rat) < y := by grind
  have hx0 : x ≠ 0 := by grind
  have h1 : (0 : Rat) < (1 : Rat) / x := rat_div_pos (by grind) hx
  have hmul : ((1 : Rat) / x) * x < ((1 : Rat) / x) * y := Rat.mul_lt_mul_of_pos_left hxy h1
  have hcancel : ((1 : Rat) / x) * x = 1 := by grind
  rw [hcancel] at hmul
  exact (rat_div_lt_iff hy).mpr (by grind)

/-- **Theorem 4c (Exact Reciprocal Involution):** -/
theorem recip_involution {x : Rat} (hx : x ≠ 0) :
    (1 : Rat) / ((1 : Rat) / x) = x := by
  have _ := hx
  grind

/-- Rational stereographic projection wrapping the entire unbounded line `ℚ` onto
    the finite unit circle inside `QuatQ` (`w² + x² = 1`, `y = z = 0`). -/
def stereo (t : Rat) : QuatQ :=
  ⟨(1 - t * t) / (1 + t * t), (2 * t) / (1 + t * t), 0, 0⟩

/-- **Theorem 4d (Stereographic Denominator Is Strictly Positive Everywhere):** -/
theorem stereo_denom_pos (t : Rat) : (0 : Rat) < 1 + t * t := by
  have := rat_sq_nonneg t
  grind

/-- **Theorem 4e (Entire Unbounded Line Lands on the Finite Unit Circle `‖q‖² = 1`):** -/
theorem stereo_unit_circle (t : Rat) : qNorm2 (stereo t) = 1 := by
  have hd_pos := stereo_denom_pos t
  have hd : 1 + t * t ≠ 0 := by grind
  simp only [qNorm2, qDot, stereo]
  have hmul : (((1 - t * t) / (1 + t * t)) * ((1 - t * t) / (1 + t * t)) +
               ((2 * t) / (1 + t * t)) * ((2 * t) / (1 + t * t)) + 0 * 0 + 0 * 0) *
              ((1 + t * t) * (1 + t * t)) = (1 + t * t) * (1 + t * t) := by
    grind
  grind

theorem stereo_w_add_one (t : Rat) :
    (stereo t).w + 1 = 2 / (1 + t * t) := by
  have hd : 1 + t * t ≠ 0 := by have := stereo_denom_pos t; grind
  simp only [stereo]
  grind

/-- Exact algebraic inverse recovering `t` from `stereo t`. -/
theorem stereo_left_inv (t : Rat) :
    (stereo t).x / ((stereo t).w + 1) = t := by
  rw [stereo_w_add_one]
  have hd : 1 + t * t ≠ 0 := by have := stereo_denom_pos t; grind
  simp only [stereo]
  grind

/-- **Theorem 4f (Stereographic Projection Is Strictly Injective):** -/
theorem stereo_injective : Function.Injective stereo := by
  intro t₁ t₂ h
  rw [← stereo_left_inv t₁, ← stereo_left_inv t₂, h]

/-- **Theorem 4g (`-1` Is the Single Missing Geometric Horizon Point at `∞`):** -/
theorem stereo_never_neg_one (t : Rat) : stereo t ≠ qNeg qOne := by
  intro h
  have hw := congrArg QuatQ.w h
  have hsum := stereo_w_add_one t
  rw [hw] at hsum
  simp only [qNeg, qOne] at hsum
  have hpos : (0 : Rat) < 2 / (1 + t * t) := rat_div_pos (by grind) (stereo_denom_pos t)
  grind

/-- **Theorem 4h (Reciprocal Duality = Geometric Circle Reflection Across `w = 0`):**
    Flipping outward ↔ inward (`t ↦ 1/t`) literally reflects the stereographic circle
    `w ↦ -w`, swapping the origin `+1` (`t = 0`) with the horizon `-1` (`t = ∞`)! -/
theorem stereo_recip_reflect {t : Rat} (ht : t ≠ 0) :
    stereo (1 / t) = ⟨-(stereo t).w, (stereo t).x, 0, 0⟩ := by
  have hd : 1 + t * t ≠ 0 := by have := stereo_denom_pos t; grind
  have hd' : 1 + (1 / t) * (1 / t) ≠ 0 := by have := stereo_denom_pos (1 / t); grind
  ext <;> simp only [stereo] <;> grind

/-- **Theorem 4i (Exact Distance to the Horizon `-1`):**
    `‖stereo(t) - (-1)‖² = 4 / (1 + t²)`. -/
theorem stereo_dist_to_horizon (t : Rat) :
    qNorm2 (qSub (stereo t) (qNeg qOne)) = 4 / (1 + t * t) := by
  have hd : 1 + t * t ≠ 0 := by have := stereo_denom_pos t; grind
  simp only [qNorm2, qDot, qSub, qNeg, qOne, stereo]
  grind

/-- **Theorem 4j (Spinning Outward Arbitrarily Far Approaches the Single Horizon `-1`):** -/
theorem stereo_approaches_horizon :
    ∀ ε : Rat, 0 < ε →
      ∃ M : Rat, 0 < M ∧
        ∀ t : Rat, M ≤ ratAbs t → qNorm2 (qSub (stereo t) (qNeg qOne)) < ε := by
  intro ε hε
  let M : Rat := 4 / ε + 1
  have h4ε : (0 : Rat) < 4 / ε := rat_div_pos (by grind) hε
  have hM_pos : (0 : Rat) < M := by simp only [M]; grind
  have hM_ge1 : (1 : Rat) ≤ M := by simp only [M]; grind
  refine ⟨M, hM_pos, fun t ht => ?_⟩
  rw [stereo_dist_to_horizon]
  have hd_pos := stereo_denom_pos t
  have habs_sq : ratAbs t * ratAbs t = t * t := by unfold ratAbs; split <;> grind
  have hMM_le_tt : M * M ≤ t * t := by
    rw [← habs_sq]
    exact rat_mul_le_mul (by grind) (by grind) ht ht
  have hM_le_MM : M ≤ M * M := by
    have := Rat.mul_le_mul_of_nonneg_right hM_ge1 (by grind : (0 : Rat) ≤ M)
    grind
  have h4ε_lt : 4 / ε < 1 + t * t := by simp only [M] at hM_le_MM; grind
  have h4_lt : 4 < (1 + t * t) * ε := (rat_div_lt_iff hε).mp h4ε_lt
  exact (rat_div_lt_iff hd_pos).mpr (by grind)

-- =====================================================================
-- 5. UNIFIED WITH `Kernel.Axioms` (`infinityRuleSystem`) & AXIOM AUDIT
-- =====================================================================

/-- Judgments unifying outward finite stepping and inward zoom convergence inside `Kernel.Axioms`. -/
inductive InfinityJudgment where
  | stepReached   : Nat → InfinityJudgment
  | zoomBounded   : ZoomPath → Nat → InfinityJudgment
  | zoomConverges : ZoomPath → InfinityJudgment

/-- Rule identifiers for `infinityRuleSystem`:
    - `stepZero`, `stepSucc`: unbounded outward counting (`ℵ₀`)
    - `zoomInit`, `zoomRefine`: finite dyadic bracket refinement
    - `zoomOmega`: Step 1's infinitary `Kernel.Axioms.omegaRule` closing endless inward zoom -/
inductive InfinityRuleId where
  | stepZero   : InfinityRuleId
  | stepSucc   : InfinityRuleId
  | zoomInit   : InfinityRuleId
  | zoomRefine : InfinityRuleId
  | zoomOmega  : InfinityRuleId
  deriving DecidableEq, Repr

abbrev infinityRuleSystem : Kernel.Axioms.RuleSystem.{0, 0} InfinityJudgment where
  Id := InfinityRuleId
  step
    | .stepZero => Kernel.Axioms.axiomRule (.stepReached 0)
    | .stepSucc => fun P c =>
        ∃ n : Nat, P = (fun q => q = .stepReached n) ∧ c = .stepReached (n + 1)
    | .zoomInit => Kernel.Axioms.axiomSchemaRule (fun j => ∃ p : ZoomPath, j = .zoomBounded p 0)
    | .zoomRefine => fun P c =>
        ∃ (p : ZoomPath) (n : Nat),
          P = (fun q => q = .zoomBounded p n) ∧ c = .zoomBounded p (n + 1)
    | .zoomOmega => fun P c =>
        ∃ p : ZoomPath,
          Kernel.Axioms.omegaRule (fun n => .zoomBounded p n) (.zoomConverges p) P c

/-- **Theorem 5a (Soundness of `infinityRuleSystem`):**
    Every derivable judgment holds mathematically: every outward step has a strictly
    larger successor, every finite zoom bracket is exact, and every derived zoom limit
    is a genuine Cauchy point in `[0, 1]`. -/
theorem infinityRuleSystem_sound {j : InfinityJudgment}
    (hd : Kernel.Axioms.Derives infinityRuleSystem j) :
    match j with
    | .stepReached n => ∃ m : Nat, n < m
    | .zoomBounded p n =>
        0 ≤ zoomLo p n ∧ zoomLo p n ≤ zoomHi p n ∧ zoomHi p n ≤ 1 ∧
        zoomHi p n - zoomLo p n = ratPow ((1 : Rat) / 2) n
    | .zoomConverges p =>
        IsCauchy (zoomLo p) ∧ CauchyEq (zoomLo p) (zoomHi p) := by
  induction hd with
  | step i h _ ih =>
      cases i with
      | stepZero =>
          rcases h with ⟨_, rfl⟩
          exact no_largest_nat 0
      | stepSucc =>
          rcases h with ⟨n, _, rfl⟩
          exact no_largest_nat (n + 1)
      | zoomInit =>
          rcases h with ⟨_, p, rfl⟩
          have hu := zoom_in_unit p 0
          exact ⟨hu.1, hu.2.1, hu.2.2, zoom_width p 0⟩
      | zoomRefine =>
          rcases h with ⟨p, n, _, rfl⟩
          have hu := zoom_in_unit p (n + 1)
          exact ⟨hu.1, hu.2.1, hu.2.2, zoom_width p (n + 1)⟩
      | zoomOmega =>
          rcases h with ⟨p, _, rfl⟩
          exact ⟨zoomLo_cauchy p, zoomLo_eq_zoomHi p⟩

theorem infinityRuleSystem_stepReached (n : Nat) :
    Kernel.Axioms.Derives infinityRuleSystem (.stepReached n) := by
  induction n with
  | zero =>
      exact Kernel.Axioms.Derives.step (S := infinityRuleSystem) .stepZero ⟨rfl, rfl⟩
        (fun _ hp => False.elim hp)
  | succ n ih =>
      refine Kernel.Axioms.Derives.step (S := infinityRuleSystem) .stepSucc ⟨n, rfl, rfl⟩ ?_
      rintro q rfl
      exact ih

theorem infinityRuleSystem_zoomBounded (p : ZoomPath) (n : Nat) :
    Kernel.Axioms.Derives infinityRuleSystem (.zoomBounded p n) := by
  induction n with
  | zero =>
      exact Kernel.Axioms.Derives.step (S := infinityRuleSystem) .zoomInit ⟨rfl, p, rfl⟩
        (fun _ hp => False.elim hp)
  | succ n ih =>
      refine Kernel.Axioms.Derives.step (S := infinityRuleSystem) .zoomRefine ⟨p, n, rfl, rfl⟩ ?_
      rintro q rfl
      exact ih

/-- **Theorem 5b (Universal Derivability of All Zoom-Path Cauchy Limits):** -/
theorem infinityRuleSystem_zoomConverges (p : ZoomPath) :
    Kernel.Axioms.Derives infinityRuleSystem (.zoomConverges p) := by
  refine Kernel.Axioms.Derives.step (S := infinityRuleSystem) .zoomOmega ⟨p, rfl, rfl⟩ ?_
  rintro q ⟨n, rfl⟩
  exact infinityRuleSystem_zoomBounded p n

/-- **Theorem 5c (Strict Independence of the Infinitary Zoom Convergence Rule):**
    Finite bracket refinement alone NEVER derives `.zoomConverges p`; closing endless
    inward zoom into a Cauchy real strictly requires Step 1's `omegaRule`! -/
theorem infinityRuleSystem_zoom_independent :
    Kernel.Axioms.Independent infinityRuleSystem .zoomOmega := by
  refine ⟨.zoomConverges pathHalfRight, infinityRuleSystem_zoomConverges pathHalfRight, ?_⟩
  intro hd
  cases hd with
  | step j hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hj : j.val with
      | stepZero =>
          rw [hj] at hstep; rcases hstep with ⟨_, heq⟩; cases heq
      | stepSucc =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, heq⟩; cases heq
      | zoomInit =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, heq⟩; cases heq
      | zoomRefine =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | zoomOmega =>
          exact j.property hj

/-- **Theorem 5d (Strict Independence of Outward Stepping):** -/
theorem infinityRuleSystem_stepSucc_independent :
    Kernel.Axioms.Independent infinityRuleSystem .stepSucc := by
  refine ⟨.stepReached 1, infinityRuleSystem_stepReached 1, ?_⟩
  intro hd
  cases hd with
  | step j hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hj : j.val with
      | stepZero =>
          rw [hj] at hstep; rcases hstep with ⟨_, heq⟩; cases heq
      | stepSucc =>
          exact j.property hj
      | zoomInit =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, heq⟩; cases heq
      | zoomRefine =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | zoomOmega =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, heq⟩; cases heq

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms no_largest_nat
#print axioms no_largest_rat
#print axioms archimedean_nat
#print axioms archimedean_inv
#print axioms bijection_option_nat
#print axioms bijection_sum_nat
#print axioms bijection_pair_nat
#print axioms bijection_int_nat
#print axioms rat_countable
#print axioms rat_enumerable
#print axioms quatQ_countable
#print axioms quatQ_enumerable
#print axioms list_nat_countable
#print axioms list_int_countable
#print axioms zoom_in_unit
#print axioms zoom_width
#print axioms zoom_nested
#print axioms zoomLo_cauchy
#print axioms zoomLo_eq_zoomHi
#print axioms pathHalf_distinct
#print axioms zoom_dyadic_glue
#print axioms terZoom_width
#print axioms terZoomLo_cauchy
#print axioms terZoom_injective_mod_cauchy
#print axioms zoomPath_uncountable
#print axioms cauchy_unit_interval_uncountable
#print axioms cantor_higher_tower
#print axioms isContinuousCauchy_respects_eq
#print axioms continuous_determined_by_rat
#print axioms isQContinuousCauchy_respects_eq
#print axioms qContinuous_determined_by_quatQ
#print axioms zoomPath_seq_bijection
#print axioms encodeNatSeq_injective
#print axioms cauchy_seq_injects_into_zoomPath
#print axioms rat_to_cauchy_injects_into_zoomPath
#print axioms encodeContFn_eq_iff
#print axioms continuous_collapse_to_continuum
#print axioms continuum_embeds_into_continuous
#print axioms qContinuous_collapse_to_continuum
#print axioms recip_outward_to_inward
#print axioms recip_strict_anti
#print axioms recip_involution
#print axioms stereo_denom_pos
#print axioms stereo_unit_circle
#print axioms stereo_injective
#print axioms stereo_never_neg_one
#print axioms stereo_recip_reflect
#print axioms stereo_dist_to_horizon
#print axioms stereo_approaches_horizon
#print axioms infinityRuleSystem_sound
#print axioms infinityRuleSystem_zoomConverges
#print axioms infinityRuleSystem_zoom_independent
#print axioms infinityRuleSystem_stepSucc_independent

end Kernel.Infinity
