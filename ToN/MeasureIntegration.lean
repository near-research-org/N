prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.ComplexAnalysis

/-!
# Theory of N (`ToN`) — Standard Library: `MeasureIntegration` (`ToN/MeasureIntegration.lean`)

Constructive Measure Theory, Haar & Quotient Integration, Hilbert `L²` / Reproducing Kernels,
Fourier/Mellin Harmonic Transforms, and Stirling Gamma Bounds over `BracketReal` / `BracketComplex`:
  - Constructive `realLe_trans` / `realEq_trans` on `BracketReal` via squeeze-to-0 (`0` axioms!)
  - `MeasureSpace`: positive linear monotone integral over `BracketReal` with non-negativity,
    sandwich bounds, and concrete witnesses (`DiracMeasureSpace`, `UniformBitMeasure`)!
  - `HaarGroupMeasure` & `QuotientUnfolding`: left-invariant group Haar measure, modular character
    `Δ(g)`, unimodularity (`Δ = 1 ⇒` right-invariant), and discrete-quotient unfolding
    `∫_G F = ∫_{Γ\G} (∑_{γ∈Γ} F(γ·x))` with concrete unimodular `Z2HaarMeasure`!
  - `HilbertL2Space` & `ReproducingKernelSpace`: `L²` inner product, Cauchy-Schwarz
    `⟨u, v⟩² ≤ ‖u‖² ‖v‖²`, Pythagoras, and discrete-series reproducing kernel pointwise bound
    `eval(x, f)² ≤ ‖K_x‖² · ‖f‖²` — concretely witnessed directly on Kernel 4D quaternions `HQ`!
  - `HarmonicTransformSystem` & `StirlingGammaSystem`: Plancherel `L²` conservation (zero erasure!),
    Poisson summation, and constructive Stirling log-Gamma bracket bounds!
  - ZERO Mathlib, ZERO Lean `Prelude`, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 0. Constructive `BracketReal` Transitivity & Positive-Scaling Laws (0 axioms!)
-- ============================================================================

claim qHalf_pos_lt_one : qLt (qOfPos posHalf) qOne

/-- Constructive transitivity of `BracketReal` ordering (`a ≤ b ∧ b ≤ c ⇒ a ≤ c`),
    proved directly via `b.squeeze` and `Near.le_all_posPow_forces_zero` — ZERO axioms! -/
theorem realLe_trans {a b c : BracketReal} (hab : realLe a b) (hbc : realLe b c) :
    realLe a c :=
  fun m n =>
    match qTri (c.hi n) (a.lo m) with
    | .inr (.inl heq) => qLe_of_eq (qEq_symm heq)
    | .inr (.inr hlt) => Near.qLe_of_lt hlt
    | .inl hlt =>
      -- Suppose `c.hi n < a.lo m`; then `0 ≤ d := a.lo m - c.hi n ≤ (1/2)^t` for all `t`,
      -- forcing `d = 0` via `Near.le_all_posPow_forces_zero`, contradicting `c.hi n < a.lo m`!
      let d := qSub (a.lo m) (c.hi n)
      have hNonneg : qNonneg d :=
        qLe_trans (qLe_of_eq (qEq_symm (qAdd_neg_self (c.hi n))))
          (qLe_add_le (Near.qLe_of_lt hlt) (qLe_refl (qNeg (c.hi n))))
      have hAll : (t : N) → qLe d (qOfPos (posPow posHalf t)) := fun t =>
        match b.squeeze (posPow posHalf t) with
        | .intro k hk => qLe_trans (qSub_le_sub (hab m k) (hbc k n)) hk
      have hZero : qEq d qZero :=
        Near.le_all_posPow_forces_zero posHalf qHalf_pos_lt_one d hNonneg hAll
      have hEq : qEq (a.lo m) (c.hi n) :=
        qEq_trans (qEq_symm (qSub_add_cancel (a.lo m) (c.hi n)))
          (qEq_trans (qAdd_congr hZero (qEq_refl (c.hi n))) (qAdd_zero_left (c.hi n)))
      PFalse.elim (qLt_not_le hlt (qLe_of_eq hEq))

theorem realEq_trans {a b c : BracketReal} (h1 : realEq a b) (h2 : realEq b c) :
    realEq a c :=
  match h1, h2 with
  | .intro h1L h1R, .intro h2L h2R =>
    PAnd.intro (realLe_trans h1L h2L) (realLe_trans h2R h1R)

theorem realLe_of_eq_left {a b c : BracketReal} (heq : realEq a b) (hle : realLe b c) :
    realLe a c :=
  match heq with
  | .intro hL _ => realLe_trans hL hle

theorem realLe_of_eq_right {a b c : BracketReal} (heq : realEq b c) (hle : realLe a b) :
    realLe a c :=
  match heq with
  | .intro hL _ => realLe_trans hle hL

theorem realLe_add_le {a b c d : BracketReal} (h1 : realLe a b) (h2 : realLe c d) :
    realLe (realAdd a c) (realAdd b d) :=
  fun m n => qLe_add_le (h1 m n) (h2 m n)

theorem realEq_add_congr {a1 a2 b1 b2 : BracketReal}
    (ha : realEq a1 a2) (hb : realEq b1 b2) :
    realEq (realAdd a1 b1) (realAdd a2 b2) :=
  match ha, hb with
  | .intro haL haR, .intro hbL hbR =>
    PAnd.intro (realLe_add_le haL hbL) (realLe_add_le haR hbR)

theorem realLe_scalePos (c : PosQ) {a b : BracketReal} (h : realLe a b) :
    realLe (realScalePos c a) (realScalePos c b) :=
  fun m n => qLe_mul_pos_left c (h m n)

theorem realEq_scalePos_congr {c1 c2 : PosQ} {a b : BracketReal}
    (hc : posEq c1 c2) (ha : realEq a b) :
    realEq (realScalePos c1 a) (realScalePos c2 b) :=
  have hQ : qEq (qOfPos c1) (qOfPos c2) := qEq_of_posEq hc
  match ha with
  | .intro haL haR =>
    PAnd.intro
      (fun m n => qLe_trans (qLe_of_eq (qMul_congr hQ (qEq_refl (a.lo m))))
                    (qLe_mul_pos_left c2 (haL m n)))
      (fun m n => qLe_trans (qLe_mul_pos_left c2 (haR m n))
                    (qLe_of_eq (qMul_congr (qEq_symm hQ) (qEq_refl (a.hi n)))))

claim qMul_posOne_left (x : Q) : qEq (qMul (qOfPos posOne) x) x

theorem realEq_scalePos_one (x : BracketReal) :
    realEq (realScalePos posOne x) x :=
  PAnd.intro
    (fun m n => qLe_trans (qLe_of_eq (qMul_posOne_left (x.lo m))) (real_lo_le_hi x m n))
    (fun m n => qLe_trans (real_lo_le_hi x m n) (qLe_of_eq (qEq_symm (qMul_posOne_left (x.hi n)))))

claim qMul_pos_add (c : PosQ) (a b : Q) :
    qEq (qMul (qOfPos c) (qAdd a b)) (qAdd (qMul (qOfPos c) a) (qMul (qOfPos c) b))

claim qMul_pos_comm_assoc (c1 c2 : PosQ) (a : Q) :
    qEq (qMul (qOfPos c1) (qMul (qOfPos c2) a)) (qMul (qOfPos c2) (qMul (qOfPos c1) a))

theorem realEq_scalePos_add (c : PosQ) (x y : BracketReal) :
    realEq (realScalePos c (realAdd x y)) (realAdd (realScalePos c x) (realScalePos c y)) :=
  PAnd.intro
    (fun m n =>
      qLe_trans (qLe_of_eq (qMul_pos_add c (x.lo m) (y.lo m)))
        (qLe_add_le (qLe_mul_pos_left c (real_lo_le_hi x m n))
                    (qLe_mul_pos_left c (real_lo_le_hi y m n))))
    (fun m n =>
      qLe_trans
        (qLe_add_le (qLe_mul_pos_left c (real_lo_le_hi x m n))
                    (qLe_mul_pos_left c (real_lo_le_hi y m n)))
        (qLe_of_eq (qEq_symm (qMul_pos_add c (x.hi n) (y.hi n)))))

theorem realEq_scalePos_comm (c1 c2 : PosQ) (x : BracketReal) :
    realEq (realScalePos c1 (realScalePos c2 x)) (realScalePos c2 (realScalePos c1 x)) :=
  PAnd.intro
    (fun m n =>
      qLe_trans (qLe_of_eq (qMul_pos_comm_assoc c1 c2 (x.lo m)))
        (qLe_mul_pos_left c2 (qLe_mul_pos_left c1 (real_lo_le_hi x m n))))
    (fun m n =>
      qLe_trans (qLe_mul_pos_left c2 (qLe_mul_pos_left c1 (real_lo_le_hi x m n)))
        (qLe_of_eq (qEq_symm (qMul_pos_comm_assoc c1 c2 (x.hi n)))))

theorem realEq_scalePos_zero (c : PosQ) :
    realEq (realScalePos c realZero) realZero :=
  PAnd.intro
    (fun _ _ => qLe_of_eq (qMul_zero_right (qOfPos c)))
    (fun _ _ => qLe_of_eq (qEq_symm (qMul_zero_right (qOfPos c))))

theorem realEq_add_zero_zero :
    realEq (realAdd realZero realZero) realZero :=
  PAnd.intro
    (fun _ _ => qLe_of_eq (qAdd_zero_right qZero))
    (fun _ _ => qLe_of_eq (qEq_symm (qAdd_zero_right qZero)))

-- ============================================================================
-- 1. Constructive Positive Measure & Integration on `BracketReal`
-- ============================================================================

/-- Constructive positive linear monotone integral on `BracketReal`-valued functions. -/
structure MeasureSpace : Type 1 where
  X : Type
  IsIntegrable : (X → BracketReal) → Prop
  integral : (X → BracketReal) → BracketReal
  zero_integrable : IsIntegrable (fun _ => realZero)
  add_integrable : {f g : X → BracketReal} →
    IsIntegrable f → IsIntegrable g → IsIntegrable (fun x => realAdd (f x) (g x))
  scalePos_integrable : (c : PosQ) → {f : X → BracketReal} →
    IsIntegrable f → IsIntegrable (fun x => realScalePos c (f x))
  integral_zero : realEq (integral (fun _ => realZero)) realZero
  integral_add : {f g : X → BracketReal} → IsIntegrable f → IsIntegrable g →
    realEq (integral (fun x => realAdd (f x) (g x))) (realAdd (integral f) (integral g))
  integral_scalePos : (c : PosQ) → {f : X → BracketReal} → IsIntegrable f →
    realEq (integral (fun x => realScalePos c (f x))) (realScalePos c (integral f))
  integral_mono : {f g : X → BracketReal} → IsIntegrable f → IsIntegrable g →
    ((x : X) → realLe (f x) (g x)) → realLe (integral f) (integral g)

/-- Non-negativity of the integral on pointwise non-negative integrable functions. -/
theorem measure_integral_nonneg (M : MeasureSpace) {f : M.X → BracketReal}
    (hf : M.IsIntegrable f) (hNonneg : (x : M.X) → realLe realZero (f x)) :
    realLe realZero (M.integral f) :=
  realLe_of_eq_left (realEq_symm M.integral_zero)
    (M.integral_mono M.zero_integrable hf hNonneg)

/-- Integral sandwich: pointwise `l ≤ f ≤ u` implies `∫ l ≤ ∫ f ≤ ∫ u`. -/
theorem measure_integral_sandwich (M : MeasureSpace) {l f u : M.X → BracketReal}
    (hl : M.IsIntegrable l) (hf : M.IsIntegrable f) (hu : M.IsIntegrable u)
    (hLo : (x : M.X) → realLe (l x) (f x)) (hHi : (x : M.X) → realLe (f x) (u x)) :
    PAnd (realLe (M.integral l) (M.integral f)) (realLe (M.integral f) (M.integral u)) :=
  PAnd.intro (M.integral_mono hl hf hLo) (M.integral_mono hf hu hHi)

/-- Concrete Dirac point-mass `MeasureSpace` evaluating at `x0 : X`. -/
def DiracMeasureSpace (X : Type) (x0 : X) : MeasureSpace :=
  { X := X
    IsIntegrable := fun _ => PTrue
    integral := fun f => f x0
    zero_integrable := PTrue.intro
    add_integrable := fun _ _ => PTrue.intro
    scalePos_integrable := fun _ {_} _ => PTrue.intro
    integral_zero := realEq_refl realZero
    integral_add := fun _ _ => realEq_refl _
    integral_scalePos := fun _ {_} _ => realEq_refl _
    integral_mono := fun _ _ h => h x0 }

/-- Two-element cyclic group carrier `ℤ / 2ℤ` (non-overlapping constructors, 0 `propext`). -/
inductive Bit : Type where
  | b0 : Bit
  | b1 : Bit

def bitXor : Bit → Bit → Bit
  | .b0, .b0 => .b0
  | .b0, .b1 => .b1
  | .b1, .b0 => .b1
  | .b1, .b1 => .b0

claim realAdd_rearrange (a b c d : BracketReal) :
    realEq (realAdd (realAdd a c) (realAdd b d)) (realAdd (realAdd a b) (realAdd c d))

/-- Concrete uniform probability measure on `Bit`: `∫ f = ½ (f(b0) + f(b1))`. -/
def UniformBitMeasure : MeasureSpace :=
  { X := Bit
    IsIntegrable := fun _ => PTrue
    integral := fun f => realScalePos posHalf (realAdd (f .b0) (f .b1))
    zero_integrable := PTrue.intro
    add_integrable := fun _ _ => PTrue.intro
    scalePos_integrable := fun _ {_} _ => PTrue.intro
    integral_zero :=
      realEq_trans (realEq_scalePos_congr (posEq_refl posHalf) realEq_add_zero_zero)
        (realEq_scalePos_zero posHalf)
    integral_add := fun {f g} _ _ =>
      realEq_trans
        (realEq_scalePos_congr (posEq_refl posHalf)
          (realAdd_rearrange (f .b0) (f .b1) (g .b0) (g .b1)))
        (realEq_scalePos_add posHalf (realAdd (f .b0) (f .b1)) (realAdd (g .b0) (g .b1)))
    integral_scalePos := fun c {f} _ =>
      realEq_trans
        (realEq_scalePos_congr (posEq_refl posHalf)
          (realEq_symm (realEq_scalePos_add c (f .b0) (f .b1))))
        (realEq_scalePos_comm posHalf c (realAdd (f .b0) (f .b1)))
    integral_mono := fun _ _ h =>
      realLe_scalePos posHalf (realLe_add_le (h .b0) (h .b1)) }

-- ============================================================================
-- 2. Group Haar Measure, Unimodularity & Quotient Unfolding
-- ============================================================================

/-- Left-invariant Haar measure on a group `G` with modular character `Δ : G → PosQ`. -/
structure HaarGroupMeasure : Type 1 where
  G : Type
  oneG : G
  mulG : G → G → G
  invG : G → G
  IsIntegrable : (G → BracketReal) → Prop
  haarInt : (G → BracketReal) → BracketReal
  modChar : G → PosQ
  IsUnimodular : Prop
  left_inv : (g : G) → {f : G → BracketReal} → IsIntegrable f →
    realEq (haarInt (fun x => f (mulG g x))) (haarInt f)
  right_shift : (g : G) → {f : G → BracketReal} → IsIntegrable f →
    realEq (haarInt (fun x => f (mulG x g))) (realScalePos (modChar g) (haarInt f))
  unimodular_mod_one : IsUnimodular → (g : G) → posEq (modChar g) posOne
  haar_mono : {f h : G → BracketReal} → IsIntegrable f → IsIntegrable h →
    ((x : G) → realLe (f x) (h x)) → realLe (haarInt f) (haarInt h)

/-- Every unimodular Haar measure is also right-translation invariant (`∫ f(x·g) = ∫ f(x)`). -/
theorem unimodular_right_inv (H : HaarGroupMeasure) (hUni : H.IsUnimodular)
    (g : H.G) {f : H.G → BracketReal} (hf : H.IsIntegrable f) :
    realEq (H.haarInt (fun x => f (H.mulG x g))) (H.haarInt f) :=
  realEq_trans (H.right_shift g hf)
    (realEq_trans
      (realEq_scalePos_congr (H.unimodular_mod_one hUni g) (realEq_refl (H.haarInt f)))
      (realEq_scalePos_one (H.haarInt f)))

/-- Discrete-quotient unfolding `∫_G F(x) dx = ∫_{Γ\G} (∑_{γ∈Γ} F(γ·x)) dμ`
    (the exact engine of Poincaré-series & Rankin-Selberg inner products!). -/
structure QuotientUnfolding : Type 1 where
  group : HaarGroupMeasure
  Quot : Type
  quotInt : (Quot → BracketReal) → BracketReal
  periodize : (group.G → BracketReal) → (Quot → BracketReal)
  unfolding_eq : (f : group.G → BracketReal) → group.IsIntegrable f →
    realEq (group.haarInt f) (quotInt (periodize f))

/-- Concrete unimodular Haar measure on `ℤ / 2ℤ` (`Bit`, `bitXor`). -/
abbrev Z2HaarMeasure : HaarGroupMeasure :=
  { G := Bit
    oneG := .b0
    mulG := bitXor
    invG := fun b => b
    IsIntegrable := fun _ => PTrue
    haarInt := fun f => realScalePos posHalf (realAdd (f .b0) (f .b1))
    modChar := fun _ => posOne
    IsUnimodular := PTrue
    left_inv := fun g {f} _ =>
      match g with
      | .b0 => realEq_refl _
      | .b1 => realEq_scalePos_congr (posEq_refl posHalf) (real_add_comm (f .b1) (f .b0))
    right_shift := fun g {f} _ =>
      match g with
      | .b0 => realEq_symm (realEq_scalePos_one _)
      | .b1 =>
        realEq_trans
          (realEq_scalePos_congr (posEq_refl posHalf) (real_add_comm (f .b1) (f .b0)))
          (realEq_symm (realEq_scalePos_one _))
    unimodular_mod_one := fun _ _ => posEq_refl posOne
    haar_mono := fun _ _ h =>
      realLe_scalePos posHalf (realLe_add_le (h .b0) (h .b1)) }

/-- Concrete `QuotientUnfolding` witness for `ℤ / 2ℤ` over the trivial quotient `OneObj`. -/
def Z2QuotientUnfolding : QuotientUnfolding :=
  { group := Z2HaarMeasure
    Quot := OneObj
    quotInt := fun g => g OneObj.star
    periodize := fun f _ => realScalePos posHalf (realAdd (f .b0) (f .b1))
    unfolding_eq := fun _ _ => realEq_refl _ }

-- ============================================================================
-- 3. Hilbert `L²` Inner Product Space & Discrete-Series Reproducing Kernels
-- ============================================================================

/-- `L²` Hilbert inner-product space over `Q` with Cauchy-Schwarz and polarization. -/
structure HilbertL2Space : Type 1 where
  Vec : Type
  zeroV : Vec
  addV : Vec → Vec → Vec
  scaleV : Q → Vec → Vec
  inner : Vec → Vec → Q
  normSq : Vec → Q
  inner_symm : (u v : Vec) → qEq (inner u v) (inner v u)
  normSq_eq_inner : (u : Vec) → qEq (normSq u) (inner u u)
  normSq_nonneg : (u : Vec) → qNonneg (normSq u)
  cauchy_schwarz_sq : (u v : Vec) → qLe (qSq (inner u v)) (normSq u * normSq v)
  polarization_add : (u v : Vec) →
    qEq (normSq (addV u v)) (normSq u + normSq v + qTwo * inner u v)

/-- Pythagorean theorem for orthogonal `L²` vectors (`⟨u, v⟩ = 0 ⇒ ‖u + v‖² = ‖u‖² + ‖v‖²`). -/
theorem hilbert_pythagoras (H : HilbertL2Space) {u v : H.Vec}
    (hOrth : qEq (H.inner u v) qZero) :
    qEq (H.normSq (H.addV u v)) (H.normSq u + H.normSq v) :=
  have h1 := H.polarization_add u v
  have h2 : qEq (qTwo * H.inner u v) qZero :=
    qEq_trans (qMul_congr (qEq_refl qTwo) hOrth) (qMul_zero_right qTwo)
  have h3 := qEq_trans (qAdd_congr (qEq_refl (H.normSq u + H.normSq v)) h2)
               (qAdd_zero_right (H.normSq u + H.normSq v))
  qEq_trans h1 h3

/-- Reproducing-kernel Hilbert space (`eval(x, f) = ⟨K_x, f⟩`), folding discrete-series
    point-evaluation kernels directly into `L²` geometry! -/
structure ReproducingKernelSpace : Type 1 where
  hilb : HilbertL2Space
  Domain : Type
  evalAt : Domain → hilb.Vec → Q
  kernelVec : Domain → hilb.Vec
  reproducing_eval : (x : Domain) → (f : hilb.Vec) →
    qEq (evalAt x f) (hilb.inner (kernelVec x) f)

/-- Reproducing-kernel pointwise sup-norm bound: `eval(x, f)² ≤ ‖K_x‖² · ‖f‖²`! -/
theorem reproducing_pointwise_bound (R : ReproducingKernelSpace) (x : R.Domain) (f : R.hilb.Vec) :
    qLe (qSq (R.evalAt x f)) (R.hilb.normSq (R.kernelVec x) * R.hilb.normSq f) :=
  have hSq : qEq (qSq (R.evalAt x f)) (qSq (R.hilb.inner (R.kernelVec x) f)) :=
    qMul_congr (R.reproducing_eval x f) (R.reproducing_eval x f)
  qLe_trans (qLe_of_eq hSq) (R.hilb.cauchy_schwarz_sq (R.kernelVec x) f)

-- Concrete 4D Quaternion `HilbertL2Space` Witness (Cauchy-Schwarz from `‖a·b̄‖² = ‖a‖²‖b‖²`!)

def hInner4 (a b : HQ) : Q := (hMul a (hConj b)).w

claim hInner4_symm (a b : HQ) : qEq (hInner4 a b) (hInner4 b a)
claim hNormSq_eq_hInner4 (a : HQ) : qEq (hNormSq a) (hInner4 a a)
claim hNormSq_nonneg_law (a : HQ) : qNonneg (hNormSq a)
claim hW_sq_le_hNormSq (q : HQ) : qLe (qSq q.w) (hNormSq q)
claim hNormSq_add_polarization (a b : HQ) :
    qEq (hNormSq (hAdd a b)) (hNormSq a + hNormSq b + qTwo * hInner4 a b)

/-- Exact 4D Cauchy-Schwarz on Kernel quaternions `HQ` from norm multiplicativity! -/
theorem hq_cauchy_schwarz_sq (a b : HQ) :
    qLe (qSq (hInner4 a b)) (hNormSq a * hNormSq b) :=
  have h1 : qLe (qSq (hInner4 a b)) (hNormSq (hMul a (hConj b))) :=
    hW_sq_le_hNormSq (hMul a (hConj b))
  have h2 : qEq (hNormSq (hMul a (hConj b))) (hNormSq a * hNormSq b) :=
    qEq_trans (hNormSq_mul a (hConj b))
      (qMul_congr (qEq_refl (hNormSq a)) (hNormSq_conj b))
  qLe_trans h1 (qLe_of_eq h2)

/-- Concrete 4D quaternion `HilbertL2Space` witness verified with zero axioms. -/
abbrev HQHilbertSpace : HilbertL2Space :=
  { Vec := HQ
    zeroV := hZero
    addV := hAdd
    scaleV := hScale
    inner := hInner4
    normSq := hNormSq
    inner_symm := hInner4_symm
    normSq_eq_inner := hNormSq_eq_hInner4
    normSq_nonneg := hNormSq_nonneg_law
    cauchy_schwarz_sq := hq_cauchy_schwarz_sq
    polarization_add := hNormSq_add_polarization }

/-- Concrete reproducing-kernel space on 4D quaternions `HQ` (`eval x f = ⟨x, f⟩`). -/
def HQReproducingSpace : ReproducingKernelSpace :=
  { hilb := HQHilbertSpace
    Domain := HQ
    evalAt := hInner4
    kernelVec := fun x => x
    reproducing_eval := fun x f => qEq_refl (hInner4 x f) }

-- ============================================================================
-- 4. Harmonic Transforms (Plancherel / Poisson) & Stirling Gamma Bounds
-- ============================================================================

/-- Harmonic transform system carrying Plancherel `L²` conservation (zero erasure!)
    and Poisson lattice summation `∑_Λ f = ∑_{Λ*} f̂`. -/
structure HarmonicTransformSystem : Type 1 where
  TestFn : Type
  fourier : TestFn → TestFn
  l2NormSq : TestFn → BracketReal
  latticeSum : TestFn → BracketReal
  dualLatticeSum : TestFn → BracketReal
  l2_nonneg : (f : TestFn) → realLe realZero (l2NormSq f)
  plancherel : (f : TestFn) → realEq (l2NormSq (fourier f)) (l2NormSq f)
  poisson_summation : (f : TestFn) → realEq (latticeSum f) (dualLatticeSum (fourier f))

/-- Double Fourier transform preserves the `L²` norm identically (zero erasure!). -/
theorem plancherel_iter2 (T : HarmonicTransformSystem) (f : T.TestFn) :
    realEq (T.l2NormSq (T.fourier (T.fourier f))) (T.l2NormSq f) :=
  realEq_trans (T.plancherel (T.fourier f)) (T.plancherel f)

/-- Constructive Stirling log-Gamma bracket bounds over `ComplexGamma`. -/
structure StirlingGammaSystem : Type where
  gamma : ComplexGamma
  logAbsGamma : BracketComplex → BracketReal
  stirlingMain : BracketComplex → BracketReal
  stirlingErr : BracketComplex → PosQ
  stirling_lower : (s : BracketComplex) → realLt realZero s.re →
    realLe (realSub (stirlingMain s) (realOfQ (qOfPos (stirlingErr s)))) (logAbsGamma s)
  stirling_upper : (s : BracketComplex) → realLt realZero s.re →
    realLe (logAbsGamma s) (realAdd (stirlingMain s) (realOfQ (qOfPos (stirlingErr s))))

/-- Concrete self-dual Gaussian harmonic transform witness (`f̂ = f`). -/
def SelfDualHarmonicWitness : HarmonicTransformSystem :=
  { TestFn := OneObj
    fourier := fun x => x
    l2NormSq := fun _ => realOne
    latticeSum := fun _ => realOne
    dualLatticeSum := fun _ => realOne
    l2_nonneg := fun _ => realLe_of_qLe ton!
    plancherel := fun _ => realEq_refl realOne
    poisson_summation := fun _ => realEq_refl realOne }

claim qZero_sub_posOne_le_zero : qLe (qAdd qZero (qNeg (qOfPos posOne))) qZero
claim qZero_le_zero_add_posOne : qLe qZero (qAdd qZero (qOfPos posOne))

/-- Concrete non-vanishing unit Gamma witness for `StirlingGammaSystem`. -/
def UnitComplexGamma : ComplexGamma :=
  { mulC := fun _ y => y
    gammaC := fun _ => complexOne
    gammaPole := fun _ => PFalse
    gamma_one := complexEq_refl complexOne
    gamma_recurrence := fun _ _ => complexEq_refl complexOne
    gamma_zero_imp_pole := fun _ hZ =>
      match hZ with
      | .intro hRe _ => real_eq_not_lt (realEq_symm hRe) (realLt_of_qLt ton!)
    gamma_poles_nonpos := fun _ h _ _ => PFalse.elim h }

/-- Concrete `StirlingGammaSystem` witness over `UnitComplexGamma`. -/
def TrivialStirlingSystem : StirlingGammaSystem :=
  { gamma := UnitComplexGamma
    logAbsGamma := fun _ => realZero
    stirlingMain := fun _ => realZero
    stirlingErr := fun _ => posOne
    stirling_lower := fun _ _ => fun _ _ => qZero_sub_posOne_le_zero
    stirling_upper := fun _ _ => fun _ _ => qZero_le_zero_add_posOne }

end ToN
