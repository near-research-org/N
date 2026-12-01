import Kernel
import GRH.Scales
import GRH.Background

/-! Three estimates on the same family of rows. File references below are relative to
`grh-compact/src/`. The scalar field of inequalities and the coefficient field of
forms are independent. An embedding above ℓ carries its own nonarchimedean norm. -/
set_option autoImplicit false
namespace GRH
open Lean.Grind Std
universe u
attribute [local instance] Semiring.natCast Ring.intCast
section Geometry
variable {F : Type u} [Scalar F] {K : Type} [Field K]

/-- Absolute value at an archimedean conjugate or a finite embedding. -/
structure PlaceNorm (F : Type u) (K : Type) [Scalar F] [Field K] where
  norm : K → F
  nonneg : ∀ z, 0 ≤ norm z
  one : norm 1 = 1
  mul : ∀ x y, norm (x*y) = norm x * norm y

private def primeSumBelow (test : Nat → Bool) (e : Nat → F) (M : Nat) :=
  (((List.range M).filter test).map e).sum

private theorem sum_add (xs : List Nat) (e f : Nat → F) :
    (xs.map (fun p => e p + f p)).sum = (xs.map e).sum + (xs.map f).sum := by
  induction xs <;> simp_all [List.sum_cons, AddCommMonoid.zero_add] <;> grind

/-- `New/Heights/Heights.lean`, `PrimePadicIso`, `log_product_formula` and the
norm-to-ℚ comparison inside `HeightLe.nonneg`. The auxiliary field norm is nonzero.
At each cutoff its logarithmic height, divided by its degree, is bounded by the
witness's local exponents. A prime indicator avoids counting composite indices. -/
structure HeightPlaces (F : Type u) (K : Type) [Scalar F] [Field K] where
  (Aut Iso : Type)
  primeOf : Iso → Nat
  isPrime : Nat → Bool
  primeOf_prime : ∀ i, isPrime (primeOf i) = true
  prime_spec : ∀ p, isPrime p = true ↔ NatPrime p
  arch : Aut → PlaceNorm F K
  padic : Iso → PlaceNorm F K
  exp : F → F
  exp_zero : exp 0 = 1
  exp_add : ∀ a b, exp (a+b) = exp a * exp b
  exp_nonneg : ∀ a, 0 ≤ exp a
  ratArchLog : Rat → F
  ratPadicLog : Rat → Nat → F
  log_product_formula : ∀ q : Rat, q ≠ 0 → ∀ M, max q.num.natAbs q.den < M →
    ratArchLog q + primeSumBelow isPrime (ratPadicLog q) M = 0
  norm_comparison : ∀ H : K, H ≠ 0 → ∀ (α : F) (e : Nat → F),
    (∀ σ, (arch σ).norm H ≤ exp α) → (∀ i, (padic i).norm H ≤ exp (e (primeOf i))) →
    ∃ q : Rat, q ≠ 0 ∧ ∃ degree : Nat, 0 < degree ∧ ∀ M,
      (ratArchLog q + primeSumBelow isPrime (ratPadicLog q) M) /
        (degree : F) ≤ α + primeSumBelow isPrime e M

/-- `New/Heights/Heights.lean`, `HeightLe`. All embeddings use the *same* H,
and all sufficiently large prime cutoffs must satisfy the total bound. -/
def HeightLe (w : HeightPlaces F K) (c : F) (y : w.Iso → K) : Prop :=
  ∃ H : K, ∃ α : F, ∃ e : Nat → F, H ≠ 0 ∧
    (∀ σ, (w.arch σ).norm H ≤ w.exp α) ∧
    (∀ i, (w.padic i).norm (H * y i) ≤ w.exp (e (w.primeOf i))) ∧
    ∃ M, ∀ s, M ≤ s → α + primeSumBelow w.isPrime e s ≤ c

namespace HeightLe
variable {w : HeightPlaces F K} {c d : F} {y z : w.Iso → K}

theorem mono (h : HeightLe w c y) (bound : c ≤ d)
    (localBound : ∀ i, (w.padic i).norm (z i) ≤ (w.padic i).norm (y i)) : HeightLe w d z := by
  obtain ⟨H, α, e, hn, ha, hp, M, hm⟩ := h
  refine ⟨H, α, e, hn, ha, fun i => ?_, M, fun s hs => Std.le_trans (hm s hs) bound⟩
  have hloc := OrderedRing.mul_le_mul_of_nonneg_left (localBound i) ((w.padic i).nonneg H)
  simpa only [← (w.padic i).mul] using Std.le_trans hloc (by simpa [(w.padic i).mul] using hp i)

private theorem mulBounds {a b u v : F} (ha : a ≤ u) (hb : b ≤ v) (b0 : 0 ≤ b)
    (u0 : 0 ≤ u) : a*b ≤ u*v :=
  Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ha b0)
    (OrderedRing.mul_le_mul_of_nonneg_left hb u0)

theorem mul (h : HeightLe w c y) (k : HeightLe w d z) :
    HeightLe w (c+d) (fun i => y i * z i) := by
  obtain ⟨H, α, e, hn, ha, hp, M, hm⟩ := h
  obtain ⟨J, β, f, jn, ja, jp, N, jm⟩ := k
  refine ⟨H*J, α+β, fun p => e p + f p, fun he => (Field.of_mul_eq_zero he).elim hn jn, ?_, ?_,
    max M N, ?_⟩
  · intro σ
    rw [(w.arch σ).mul, w.exp_add]
    exact mulBounds (ha σ) (ja σ) ((w.arch σ).nonneg J) (w.exp_nonneg _)
  · intro i
    rw [show H*J*(y i*z i) = (H*y i)*(J*z i) by grind, (w.padic i).mul, w.exp_add]
    exact mulBounds (hp i) (jp i) ((w.padic i).nonneg _) (w.exp_nonneg _)
  · intro s hs
    simp only [primeSumBelow, sum_add] at hm jm ⊢
    have := hm s (by omega)
    have := jm s (by omega)
    grind

/-- `New/Heights/Heights.lean`, `HeightLe.of_le`. Local bounds give a
global height using H = 1. Apply the finite-set budget at each prime cutoff. -/
theorem of_le {e : Nat → F}
    (hs : ∀ U : List Nat, U.Nodup → (∀ l ∈ U, w.isPrime l = true) → (U.map e).sum ≤ c)
    (hp : ∀ i, (w.padic i).norm (y i) ≤ w.exp (e (w.primeOf i))) : HeightLe w c y := by
  refine ⟨1, 0, e, Ne.symm Field.zero_ne_one, ?_, by simpa [Semiring.one_mul] using hp, 0, ?_⟩
  · intro σ; rw [(w.arch σ).one, w.exp_zero]; exact Std.le_refl _
  · intro M _
    rw [AddCommMonoid.zero_add]
    exact hs _ (List.nodup_range.filter _) (fun _ h => (List.mem_filter.mp h).2)

theorem one (w : HeightPlaces F K) : HeightLe w 0 (fun _ => 1) := by
  apply of_le (e := fun _ => 0)
  · intro U _ _
    induction U <;> simp_all [List.sum_cons, AddCommMonoid.zero_add]
  · intro i; rw [(w.padic i).one, w.exp_zero]; exact Std.le_refl _

theorem pow (h : HeightLe w c y) (n : Nat) : HeightLe w ((n:F)*c) (fun i => y i ^ n) := by
  induction n with
  | zero => simpa [Semiring.natCast_zero, Semiring.zero_mul, Semiring.pow_zero] using one w
  | succ n ih =>
    simpa [Semiring.natCast_succ, Semiring.pow_succ, Semiring.right_distrib, Semiring.one_mul]
      using ih.mul h

/-- Rational product formula applied to the norm of the witness H. -/
theorem nonneg (h : HeightLe w c (fun _ => 1)) : 0 ≤ c := by
  obtain ⟨H, α, e, hn, ha, hp, M, hm⟩ := h
  obtain ⟨q, hq, degree, _, bound⟩ := w.norm_comparison H hn α e ha (by simpa [Semiring.mul_one] using hp)
  let s := max M (max q.num.natAbs q.den + 1)
  have hlog := w.log_product_formula q hq s (by dsimp [s]; omega)
  have lower := bound s
  rw [hlog, Field.div_eq_mul_inv, Semiring.zero_mul] at lower
  exact Std.le_trans lower (hm s (by dsimp [s]; omega))

end HeightLe

/-- `New/Seesaw/GradingsOfY.lean`, `Data.liftY`, `Data.liftChainY` and
`Data.iotaAtLevel`. Each arrow has its own source and target form space. -/
structure ThetaTower (m : Nat) where
  (Twist Principal Lifted : Type)
  one : Twist
  levelNorm : Twist → Nat
  FormY : Nat → Type
  restrict : Principal → FormY 0
  liftY : Twist → (j : Nat) → FormY j → FormY (j+1)
  atLevel : (v : Twist) → FormY m → Lifted

def ThetaTower.liftChainY {m : Nat} (T : ThetaTower m) (v : T.Twist) (y : T.Principal) :
    (j : Nat) → T.FormY j
  | 0 => T.restrict y
  | j+1 => T.liftY v j (T.liftChainY v y j)

def ThetaTower.iotaAtLevel {m : Nat} (T : ThetaTower m) (v : T.Twist) (y : T.Principal) : T.Lifted :=
  T.atLevel v (T.liftChainY v y m)

/-- `New/Endgame/ShortAndEnough.lean`, `Data.projectedPoincare`, `Data.integralRamified`,
`Data.IndexLe`; `New/Rows/RowVolume.lean`, `Data.Θ`. Row lengths and covolumes
use logarithmic thresholds, including all conjugates. The linear algebra operations
carry the same row space and same untwisted lift throughout A, B and C. -/
structure Forms (F : Type u) [Scalar F] {P : Parameters} (D : ScaleData F P) where
  (Column Row Group Conjugate : Type)
  tower : ThetaTower D.m
  includeRow : Row → tower.Principal
  scaledPoincare : Column → tower.Principal
  projectedPoincare : Group → Column → Row
  scaleRow : Rat → Row → Row
  scaleColumn : Rat → Column → Column
  Datum : Type
  goodDatum : tower.Twist → Datum → Prop
  Bmu : tower.Twist → Datum → Column → tower.Lifted
  (PointX PointY : Type)
  columnNormSq : Column → Conjugate → PointX → F
  pointNormSq : tower.Lifted → Conjugate → PointY → F
  logRat : Rat → F
  nonsplitPrimes : List Nat
  gain : Nat → F
  integralRamified : Column → Prop
  spansColumns : (Column → Prop) → Prop
  columnDim : Nat
  spanDim : List Group → Nat
  RowSubspace : Type
  subspaceDim : RowSubspace → Nat
  (preimageDim momentPreimageDim : Group → RowSubspace → Nat)
  BesselSystem : Fin D.f → Type
  formalDegree : ∀ {v}, BesselSystem v → F
  weylDegree : Fin D.f → F
  equivSchur : ∀ {v}, BesselSystem v → Prop
  (BesselPoint BesselValue : Type)
  (fullValue convolveDiscreteSeries : ∀ {v}, BesselSystem v → BesselPoint → BesselValue)
  ramifiedImageDim : List Group → Nat
  Independent : {n : Nat} → (Fin n → Row) → Prop
  PadicPlace : Nat → Type
  IntegralMatrix : (l : Nat) → PadicPlace l → Nat → Type
  detNorm : ∀ {l i n}, IntegralMatrix l i n → F
  recombine : ∀ {l i n}, IntegralMatrix l i n → (Fin n → Row) → Fin n → Row
  integralForm : ∀ {l}, PadicPlace l → tower.Lifted → Prop
  normSqAt : tower.Lifted → Conjugate → F
  covolumeSq : {n : Nat} → (Fin n → tower.Lifted) → Conjugate → F
  independent_le : ∀ {n} {y : Fin n → Row}, Independent y → (n:F) ≤ (D.rowDim:F)
  /-- Finite-dimensional basis selection in the proof of `Data.exists_family_covolumeSq_le`,
  `exists_fun_fin_finrank_span_eq` applied to the images of a spanning set. -/
  imageBasis : ∀ q : Rat, 0 < q → ∀ S, spansColumns S → ∀ t : List Group, ∃ y : Fin (spanDim t) → Row,
    Independent y ∧ ∀ i, ∃ s ∈ t, ∃ φ, S φ ∧ scaleRow q (projectedPoincare s φ) = y i
  /-- `Lib/Adelic/CuspForms/LevelForms.lean`, `covolumeSq_le` (Hadamard on the Gram matrix). -/
  hadamard : ∀ {n} {z : Fin n → tower.Lifted} {h : F} {σ},
    (∀ i, normSqAt (z i) σ ≤ D.ops.exp h) → covolumeSq z σ ≤ D.ops.exp ((n:F)*h)

variable {P : Parameters} {D : ScaleData F P}
def Forms.theta (A : Forms F D) (v : A.tower.Twist) (row : A.Row) :=
  A.tower.iotaAtLevel v (A.includeRow row)
abbrev Forms.thetaOne (A : Forms F D) := A.theta A.tower.one
def Forms.gainSum (A : Forms F D) : F := (A.nonsplitPrimes.map (fun l => A.gain l * D.ops.log l)).sum

/-- `New/Endgame/ShortAndEnough.lean`, `Data.IndexLe`. A single list of exponents
bounds determinants for every integral recombination, prime, embedding and coprime twist. -/
def Forms.IndexLe (A : Forms F D) {n : Nat} (y : Fin n → A.Row) (δ : F) :=
  ∃ e : Nat → F, (∀ U : List Nat, U.Nodup → (U.map e).sum ≤ δ) ∧
    ∀ l, NatPrime l → ∀ (i : A.PadicPlace l) v, Nat.Coprime l (A.tower.levelNorm v) →
      ∃ M : A.IntegralMatrix l i n, D.ops.exp (-e l) ≤ A.detNorm M ∧
        ∀ j, A.integralForm i (A.theta v (A.recombine M y j))

/- New/DiscreteSeries/BesselExistence.lean, Filling.IsBessel. -/
def Forms.IsBessel (A : Forms F D) {v : Fin D.f} (B : A.BesselSystem v) :=
  A.formalDegree B = A.weylDegree v ∧ A.equivSchur B ∧ ∀ y, A.convolveDiscreteSeries B y = A.fullValue B y

/-- `New/Heights/OneDeterminant.lean`, `IsSpread` for the maps from the full
column space through the ramifying operator to translated rows. `Column` above
is the ramified subspace on which projectedPoincare acts; columnDim is ambient. -/
def Forms.IsSpread (A : Forms F D) (η : F) :=
  ∀ U, ∃ s, (A.preimageDim s U:F) ≤ ((1 + (A.subspaceDim U:F)/(D.rowDim:F))/2 + η)*(A.columnDim:F)

def Forms.CovolumeLe (A : Forms F D) {n : Nat} (y : Fin n → A.Row) (V : F) :=
  ∀ σ, A.covolumeSq (fun i => A.thetaOne (y i)) σ ≤ D.ops.exp V

/-- A, B from `New/Endgame/ShortAndEnough.lean`. A uses the scaled inclusion from
`New/Seesaw/SeesawTheorem.lean`, `seesaw`, and local divisibility from Columns.
B uses spread of translates from Filling and `exists_few_translates`.
The input to A exposes the level-prime estimate used in its archimedean calculation. -/
structure ShortAndEnough (D : ScaleData F P) (A : Forms F D) : Prop where
  level : Scales.LevelLedger D
  /-- `New/Seesaw/SeesawTheorem.lean`, `seesaw`, with the witness c
  included in scaledPoincare. The two chains agree for all ramified columns. -/
  seesaw : ∀ v, ∃ Ψ, A.goodDatum v Ψ ∧ ∀ φ,
    A.tower.iotaAtLevel v (A.scaledPoincare φ) = A.Bmu v Ψ φ
  /-- `New/Columns/LocalStatement.lean`, `Data.weylNormSq_Bmu_le`. -/
  weylNormSq_Bmu_le : ∀ Ψ, A.goodDatum A.tower.one Ψ → ∀ φ σ B,
    (∀ g, A.columnNormSq φ σ g ≤ D.ops.exp B) → ∀ h,
      A.pointNormSq (A.Bmu A.tower.one Ψ φ) σ h ≤ D.ops.exp (B+D.heightPerRow+2*A.gainSum+D.budget)
  /-- `New/Rows/MonomialCoefficientVector.lean`, `Data.normSqAt_goodProjTranslate_le`,
  specialized using linearity of the translated scaled Poincaré series. -/
  project : ∀ q φ s σ B,
    (∀ h, A.pointNormSq (A.tower.iotaAtLevel A.tower.one (A.scaledPoincare (A.scaleColumn q φ)))
      σ h ≤ D.ops.exp B) →
    A.normSqAt (A.thetaOne (A.scaleRow q (A.projectedPoincare s φ))) σ ≤ D.ops.exp (D.x^99+B)
  exp_mono : ∀ {a b}, a ≤ b → D.ops.exp a ≤ D.ops.exp b
  error : D.x^99 + 5*D.budget ≤ D.unitErrL
  /-- Floor-normalization, spanning and local index in the proof of
  `Data.short_forms`, using `exists_rat_log_eq_and_padic_norm_eq`,
  `Data.span_short_ramifiedColumns` (Columns/ChainValuation), `Data.exists_indexDvd_Bmu_divisible`
  (Columns/LocalStatement) and `Data.sum_allowedLoss_mul_log_le` (Columns/SizeEstimates). -/
  normalized_columns : ∃ q : Rat, 0 < q ∧ 2*A.logRat q + 2*A.gainSum ≤ 2*D.budget ∧
    ∃ S : A.Column → Prop, (∀ φ, S φ → A.integralRamified φ) ∧ A.spansColumns S ∧
      (∀ φ, S φ → ∀ σ g, A.columnNormSq (A.scaleColumn q φ) σ g ≤ D.ops.exp (2*A.logRat q+D.budget)) ∧
      ∀ (t : List A.Group), t.Nodup → ∀ {n} (y : Fin n → A.Row),
        (∀ i, ∃ s ∈ t, ∃ φ, A.integralRamified φ ∧ A.scaleRow q (A.projectedPoincare s φ) = y i) →
        A.IndexLe y ((t.length:F)*(A.columnDim:F)*D.budget)
  /-- `New/Filling/FillingTheorem.lean`, `Data.ramifiedColumns_fill_rows` and
  `Data.finrank_rows_ne_zero`. Finite group translates have spread η = b⁻². -/
  dim_positive : 0 < A.columnDim ∧ 0 < (D.rowDim:F)
  b_positive : 0 < D.b
  /-- `New/Filling/FillingData.lean`, `Data.exists_besselSystem` at each infinite
  place, using `exists_isBesselFunction` (DiscreteSeries/BesselExistence) and
  `hasBandLimits_of_isCutBessel` (RealPlace/BandLimits). -/
  exists_besselSystem : ∀ v : Fin D.f, ∃ B : A.BesselSystem v, A.IsBessel B
  /-- `New/Filling/Moments.lean`, `Fits.exists_translate_finrank_comap_le` on
  the chosen representation and Poincaré map, before the ramifying operator. -/
  moment : (∀ v : Fin D.f, ∃ B : A.BesselSystem v, A.IsBessel B) →
    ∀ U, ∃ s, (A.momentPreimageDim s U:F) ≤
      ((1+(A.subspaceDim U:F)/(D.rowDim:F))/2 + 19/2*(D.b^4)⁻¹)*(A.columnDim:F)
  ramification : ∀ s U, (A.preimageDim s U:F) ≤ (A.momentPreimageDim s U:F) +
    (D.f:F)*((D.N:F)-1)⁻¹*(A.columnDim:F)
  spread_budget : 19/2*(D.b^4)⁻¹ + (D.f:F)*((D.N:F)-1)⁻¹ ≤ (D.b^2)⁻¹
  /-- `New/Heights/OneDeterminant.lean`, `exists_few_translates`. -/
  exists_few_translates : ∀ η : F, 0 < η → 0 < A.columnDim → A.IsSpread η →
    ∃ t : List A.Group, t.Nodup ∧ (t.length:F)*(A.columnDim:F) ≤ 5*(D.rowDim:F)*D.ops.log (1+η⁻¹) ∧
      (1-4*η)*(D.rowDim:F) ≤ (A.ramifiedImageDim t:F)
  range_le : ∀ t, (A.ramifiedImageDim t:F) ≤ (A.spanDim t:F)

/-- `New/Filling/FillingTheorem.lean`, `Data.ramifiedColumns_fill_rows`.
The preimage loss is the first half of Columns/ChainValuation's
`ramifyingOp_finrank_comap_and_short`; Columns/ColumnDefs gives #π-places = f. -/
theorem ShortAndEnough.ramifiedColumns_fill_rows {A : Forms F D} (p : ShortAndEnough D A) :
    A.IsSpread (D.b^2)⁻¹ := by
  intro U
  obtain ⟨s, h⟩ := p.moment p.exists_besselSystem U
  refine ⟨s, ?_⟩
  have := p.ramification s U
  have := OrderedRing.mul_le_mul_of_nonneg_right p.spread_budget (OrderedRing.natCast_nonneg (a := A.columnDim))
  grind

theorem ShortAndEnough.enough_forms {A : Forms F D} (p : ShortAndEnough D A) :
    0 < A.columnDim ∧ 0 < (D.rowDim:F) ∧ ∃ t : List A.Group, t.Nodup ∧
      (t.length:F)*(A.columnDim:F) ≤ 5*(D.rowDim:F)*D.log1pb2 ∧
      (1-4/D.b^2)*(D.rowDim:F) ≤ (A.spanDim t:F) := by
  have pos : 0 < (D.b^2)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr
    (by rw [Semiring.pow_two]; exact OrderedRing.mul_pos p.b_positive p.b_positive)
  obtain ⟨t, nd, small, big⟩ := p.exists_few_translates _ pos p.dim_positive.1 p.ramifiedColumns_fill_rows
  refine ⟨p.dim_positive.1, p.dim_positive.2, t, nd, ?_, ?_⟩
  · simpa [Field.inv_inv, ScaleData.log1pb2] using small
  · simpa [Field.div_eq_mul_inv] using Std.le_trans big (p.range_le t)

theorem pillarA_heightPerRow_le {A : Forms F D} (p : ShortAndEnough D A) :
    D.heightPerRow ≤ D.mainHeight - (D.m:F)*D.remainder + D.budget :=
  Scales.heightPerRow_cancel D p.level

theorem ShortAndEnough.short_forms {A : Forms F D} (p : ShortAndEnough D A) :
    ∃ q : Rat, 0 < q ∧ ∃ S : A.Column → Prop, (∀ φ, S φ → A.integralRamified φ) ∧ A.spansColumns S ∧
      (∀ φ, S φ → ∀ s σ, A.normSqAt (A.thetaOne (A.scaleRow q (A.projectedPoincare s φ))) σ ≤
        D.ops.exp (D.mainHeight-(D.m:F)*D.remainder+D.unitErrL)) ∧
      ∀ (t : List A.Group), t.Nodup → ∀ {n} (y : Fin n → A.Row),
        (∀ i, ∃ s ∈ t, ∃ φ, A.integralRamified φ ∧ A.scaleRow q (A.projectedPoincare s φ) = y i) →
        A.IndexLe y ((t.length:F)*(A.columnDim:F)*D.budget) := by
  obtain ⟨q, hq, normalization, S, integral, span, length, idx⟩ := p.normalized_columns
  obtain ⟨Ψ, good, seesaw⟩ := p.seesaw A.tower.one
  refine ⟨q, hq, S, integral, span, ?_, idx⟩
  intro φ hφ s σ
  have defBound := p.weylNormSq_Bmu_le Ψ good _ σ _ (length φ hφ σ)
  have translated := p.project q φ s σ _ (by simpa only [seesaw] using defBound)
  apply Std.le_trans translated (p.exp_mono ?_)
  have := pillarA_heightPerRow_le p
  have := p.error
  grind

private def stageProd (z : Nat → K) : Nat → K
  | 0 => 1
  | j+1 => stageProd z j * z (j+1)

private theorem prodHeight {w : HeightPlaces F K} (z : Nat → w.Iso → K) (c : F) (m : Nat)
    (hs : ∀ j, 1 ≤ j → j ≤ m → HeightLe w c (z j)) :
    HeightLe w ((m:F)*c) (fun i => stageProd (fun j => z j i) m) := by
  induction m with
  | zero => simpa [stageProd, Semiring.natCast_zero, Semiring.zero_mul] using HeightLe.one w
  | succ m ih =>
    have prev := ih (fun j hj hm => hs j hj (by omega))
    simpa [stageProd, Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul]
      using prev.mul (hs (m+1) (by omega) (by omega))

private theorem divProduct (a b : Nat → K) (n : Nat) :
    stageProd (fun j => a j / b j) n = stageProd a n / stageProd b n := by
  induction n with
  | zero => simp [stageProd, Field.div_eq_mul_inv, Field.inv_one, Semiring.one_mul]
  | succ n ih => simp only [stageProd, Field.div_eq_mul_inv, Field.inv_mul]; grind

private theorem divPow (a b : K) (n : Nat) : (a/b)^n = a^n / b^n := by
  induction n with
  | zero => simp [Semiring.pow_zero, Field.div_eq_mul_inv, Field.inv_one, Semiring.one_mul]
  | succ n ih => simp only [Semiring.pow_succ, Field.div_eq_mul_inv, Field.inv_mul]; grind

/-- Weighted constraints in `New/Selmer/FitTwists.lean`, `Data.IsFitFamily`.
The prime-to-ℓ conductor, lift range and rank-one denominators, and ramified
pair ratios use one twist θ(i), with θ(i)^j at stage j. -/
structure TwistGeometry (D : ScaleData F P) (w : HeightPlaces F K) where
  Twist : Type
  one : Twist
  levelNorm : Twist → Nat
  /-- Tame part ψ_w on each ramified residue unit group, `Data.MFoldTwist.pow_ne_one`. -/
  RamifiedPlace : Twist → Type
  ResidueUnit : {t : Twist} → RamifiedPlace t → Type
  tamePart : {t : Twist} → (v : RamifiedPlace t) → ResidueUnit v → K
  pow_ne_one : ∀ t j, 1 ≤ j → j ≤ D.m → ∀ v : RamifiedPlace t, ∃ u, (tamePart v u)^j ≠ 1
  (Pair Label : Type)
  rankOne : Pair → Nat → Prop
  ramified : Pair → Prop
  rangeDenominatorLe : w.Iso → Twist → Nat → F → Prop
  lineDenominatorLe : w.Iso → Twist → Nat → Pair → F → Prop
  ratio : Pair → Twist → Nat → Label → K
  volume : Twist → K
  liftVolume : Twist → Nat → K

def baseBudget (D : ScaleData F P) : F := D.budget / ((D.m:F)*(D.k:F))

structure IsFitFamily {w : HeightPlaces F K} (T : TwistGeometry D w) (θ : w.Iso → T.Twist) : Prop where
  coprime : ∀ i, Nat.Coprime (w.primeOf i) (T.levelNorm (θ i))
  denominator_le : ∀ j, 1 ≤ j → j ≤ D.m → ∃ γ : Nat → F,
    (∀ U : List Nat, U.Nodup → (∀ l ∈ U, w.isPrime l = true) → (U.map γ).sum ≤ baseBudget D) ∧
    ∀ i, T.rangeDenominatorLe i (θ i) j (γ (w.primeOf i)) ∧
      ∀ p, T.rankOne p j → T.lineDenominatorLe i (θ i) j p (γ (w.primeOf i))
  height_le : ∀ j, 1 ≤ j → j ≤ D.m → ∀ p s, T.ramified p →
    HeightLe w (D.x^999) (fun i => (T.ratio p (θ i) j s)⁻¹)

/-- The row tests of `New/Selmer/FitTwistsExist.lean` are the finite eigenparts of the
auxiliary pairs and the rank-one lines. `New/Selmer/RowsExist.lean` supplies their rows.
`New/Trace/LabelRigidity.lean`, `Data.hasRigidLabels_spaceW`, obtains uniqueness of
the primitive label at each chosen place via `New/GaloisRep/LabelUniqueness.lean`,
`Data.occurringLabels_subsingleton`. -/
structure SelmerInputs {w : HeightPlaces F K} (T : TwistGeometry D w) where
  (rowBudget crudeUnit : Nat → F)
  precision : Nat → Nat
  floor_spec : ∀ l, w.isPrime l = true → ((precision l-1 : Nat):F) ≤ (D.r:F)*rowBudget l ∧
    (D.r:F)*rowBudget l < (precision l:F)
  (Eigensystem ChosenPlace PrimitiveLabel : Type)
  occurs : Nat → Eigensystem → ChosenPlace → PrimitiveLabel → Prop
  rigid : ∀ j, 1 ≤ j → j ≤ D.m → ∀ q x a b, occurs j q x a → occurs j q x b → a = b
  TestRow : w.Iso → Nat → Type
  rank : ∀ {i j}, TestRow i j → Nat
  Auxiliary : w.Iso → T.Twist → Nat → Prop
  auxiliary_coprime : ∀ i v, Auxiliary i v 1 → Nat.Coprime (w.primeOf i) (T.levelNorm v)
  /-- `New/Selmer/AptTupleDefs.lean`, `SelmerLengthLe`. A witness packages the
  scalar element γ and the lattice data for the constrained cocycles mod ℓ^M. -/
  (ScalarElement CoeffRing : w.Iso → Type)
  extendsRing : ∀ {i}, CoeffRing i → CoeffRing i → Prop
  LatticeWitness : ∀ {i j}, TestRow i j → T.Twist → Nat → ScalarElement i → CoeffRing i → Type
  normLength : ∀ {i j r v M γ O}, @LatticeWitness i j r v M γ O → F
  /-- `New/Selmer/TwistForRows.lean`, `exists_mFoldTwist_selmerLengthLe` at M.
  One anticyclotomic twist works simultaneously for the eigenparts and rank-one
  tests at all j. Local crystalline/tame defects use `New/Lift/ExponentTheorems.lean`,
  `KummerChart.few_low_jumps` and `tame_types_exponent`, via CrystallineBound and OnePlaceDefect. -/
  exists_mFoldTwist_selmerLengthLe : ∀ i, ∃ v, ∀ j, 1 ≤ j → j ≤ D.m →
    Auxiliary i v j ∧ (∀ r : TestRow i j, ∃ γ O₀, ∀ O, extendsRing O₀ O →
      ∃ a : LatticeWitness r v (precision (w.primeOf i)) γ O, normLength a ≤ (10*(D.f:F)*(rank r:F)+1)*crudeUnit (w.primeOf i)) ∧
    ∀ p s, T.ramified p → (w.padic i).norm (T.ratio p v j s)⁻¹ ≤
      w.exp (9*crudeUnit (w.primeOf i)*D.ops.log (w.primeOf i))
  /-- `New/Selmer/DenominatorBound.lean`, `denominatorLe_rowBudget`, specialized
  to the two spans in `exists_isFitFamily`. `New/Patching/OnePrimeTie.lean`,
  `BaseLevel.exists_diagOp_mem_ellIntegralForms`, constructs the integral diagonal
  operator from a root string and Ribet element controlling its valuation. -/
  denominatorLe_rowBudget : ∀ i v j, 1 ≤ j → j ≤ D.m → Auxiliary i v j →
    (∀ q x a b, occurs j q x a → occurs j q x b → a = b) →
    (∀ r : TestRow i j, ∃ γ O₀, ∀ O, extendsRing O₀ O →
      ∃ a : LatticeWitness r v (precision (w.primeOf i)) γ O, normLength a ≤ (10*(D.f:F)*(rank r:F)+1)*crudeUnit (w.primeOf i)) →
    let b := rowBudget (w.primeOf i)*D.ops.log (w.primeOf i)
    T.rangeDenominatorLe i v j b ∧ ∀ p, T.rankOne p j → T.lineDenominatorLe i v j p b
  budgets : ∀ U : List Nat, U.Nodup → (∀ l ∈ U, w.isPrime l = true) →
    (U.map (fun l => rowBudget l*D.ops.log l)).sum ≤ baseBudget D ∧
    (U.map (fun l => 9*crudeUnit l*D.ops.log l)).sum ≤ D.x^999

/-- `New/Selmer/FitTwistsExist.lean`, `exists_isFitFamily`.
Choose one simultaneous solution at each embedding, apply the patched
denominator estimate at each stage, and sum the local ramified-pair costs. -/
theorem SelmerInputs.exists_isFitFamily {w : HeightPlaces F K} {T : TwistGeometry D w}
    (S : SelmerInputs T) (hm : 1 ≤ D.m) : ∃ θ, IsFitFamily T θ := by
  let θ := fun i => Classical.choose (S.exists_mFoldTwist_selmerLengthLe i)
  have stages i := Classical.choose_spec (S.exists_mFoldTwist_selmerLengthLe i)
  refine ⟨θ, fun i => S.auxiliary_coprime i _ (stages i 1 (by decide) hm).1, ?_, ?_⟩
  · intro j hj h
    exact ⟨fun l => S.rowBudget l*D.ops.log l, fun U u v => (S.budgets U u v).1, fun i =>
      S.denominatorLe_rowBudget i (θ i) j hj h (stages i j hj h).1 (S.rigid j hj h) (stages i j hj h).2.1⟩
  · intro j hj h p s hp
    exact HeightLe.of_le (fun U u v => (S.budgets U u v).2) (fun i => (stages i j hj h).2.2 p s hp)

/-- `New/Exchange/CostOfSquares.lean`, `CostsSquares`. The coordinate c here
is the (real, hence complex) absolute value of the source's constant. -/
def CostsSquares {w : HeightPlaces F K} (T : TwistGeometry D w) (n : Nat) (c : T.Twist → K) :=
  ∀ θ, IsFitFamily T θ → HeightLe w ((n:F)*(2*(D.t:F)*D.x^999))
    (fun i => (c T.one / c (θ i))^2)

private def crudeCost (D : ScaleData F P) : F := D.x^99 + D.x₁^2 * D.b^2
private def squareCost (D : ScaleData F P) : F := ((2*D.m*D.m : Nat):F)*(2*(D.t:F)*D.x^999)

/-- `New/Endgame/LongForms.lean`, basis completion in `Data.heightLe_volume_rows`
using `New/Exchange/CrudeRows.lean`, `Data.crude_rows`, and
`New/Heights/OneDeterminant.lean`, `exists_extend_basis_of_span_eq_top`.
The missing k basis vectors are projected crude rows. Their norm costs include
the x^99 projection loss in `New/Rows/MonomialCoefficientVector.lean`. -/
structure CrudeCompletion (A : Forms F D) {w : HeightPlaces F K} (T : TwistGeometry D w)
    (θ : w.Iso → T.Twist) {n : Nat} (y : Fin n → A.Row)
    (locallyIntegral : (T.Twist → K) → A.Row → w.Iso → Prop) where
  k : Nat
  z : Fin k → A.Row
  dim : n+k = D.rowDim
  basis : A.Independent (Fin.addCases y z)
  gamma : T.Twist → K
  gamma_ne : ∀ t, gamma t ≠ 0
  cost : CostsSquares T (2*D.m*D.m) gamma
  integral : ∀ j i, locallyIntegral gamma (z j) i
  short : ∀ j σ, A.normSqAt (A.thetaOne (z j)) σ ≤ D.ops.exp (crudeCost D)

structure LongForms (A : Forms F D) (w : HeightPlaces F K) (T : TwistGeometry D w) where
  /-- `New/Exchange/LValueRatio.lean`, `Data.MFoldTwist`, and `New/Rows/RowVolume.lean`,
  `Data.𝔷`. Multi-twists forget to the tower's tame twists. The volume is the
  squared norm-determinant of that very chain restricted to rows. -/
  forgetTwist : T.Twist → A.tower.Twist
  forget_one : forgetTwist T.one = A.tower.one
  forget_conductor : ∀ t, T.levelNorm t = A.tower.levelNorm (forgetTwist t)
  normDetSq : (A.Row → A.tower.Lifted) → K
  volume_def : ∀ t, T.volume t = normDetSq (A.theta (forgetTwist t))
  /-- `New/Selmer/FitTwistsExist.lean`, `exists_isFitFamily`. -/
  selmer : SelmerInputs T
  /-- `New/Rows/RowVolume.lean`, `Data.volume_iota_eq_prod_liftVolume`. -/
  volume_iota_eq_prod_liftVolume : ∃ c, CostsSquares T (D.m*D.m) c ∧ ∀ t,
    T.volume t ≠ 0 ∧ T.volume t = (c t)^D.rowDim * stageProd (T.liftVolume t) D.m
  /-- `New/Rows/LiftVolumeHeight.lean`, `heightLe_liftVolume_ratio`. -/
  heightLe_liftVolume_ratio : ∀ θ, IsFitFamily T θ → ∀ j, 1 ≤ j → j ≤ D.m →
    HeightLe w ((D.rowDim:F)*((D.k:F)*(D.logB*baseBudget D - D.dirCost)))
      (fun i => T.liftVolume T.one j / T.liftVolume (θ i) j)
  /-- Local integrality of γ(θ)/γ(1) times the θ-lift of an auxiliary row. -/
  locallyIntegral : (w.Iso → T.Twist) → (T.Twist → K) → A.Row → w.Iso → Prop
  crude_rows : ∀ {n} {y : Fin n → A.Row}, A.Independent y → ∀ θ, IsFitFamily T θ →
    Nonempty (CrudeCompletion A T θ y (locallyIntegral θ))
  /-- `New/Heights/OneDeterminant.lean`, `one_determinant` at the block matrix
  of `Data.heightLe_volume_rows`. The exponent is α + 2δ + k g, with
  α = V + k·crudeCost. The fit twist and the index bound ensure local integrality. -/
  one_determinant : ∀ {n} {y : Fin n → A.Row} {δ V θ}, IsFitFamily T θ → A.IndexLe y δ →
    A.CovolumeLe y V → ∀ C : CrudeCompletion A T θ y (locallyIntegral θ),
      HeightLe w (V + (C.k:F)*crudeCost D + 2*δ + (C.k:F)*squareCost D)
        (fun i => T.volume (θ i) / T.volume T.one)
  /-- Scalar `Data.le_of_hasLogBound` specializations in `New/Endgame/LongForms.lean`. -/
  mk_ne : (D.m:F)*(D.k:F) ≠ 0
  constant_cost : ((D.m*D.m : Nat):F)*(2*(D.t:F)*D.x^999) ≤ 2*D.unitErrL
  crude_cost : crudeCost D + squareCost D ≤ D.b^3/4
  b_pos : 0 < D.b
  b_le_L : (D.rowDim:F)*D.b ≤ (D.rowDim:F)*D.unitErrL

/-- All A/B/C source witnesses refer to the same scale data and row family. -/
structure PillarInputs (D : ScaleData F P) where
  forms : Forms F D
  ab : ShortAndEnough D forms
  budget_nonneg : 0 ≤ D.budget
  Coeff : Type
  [field : Field Coeff]
  places : HeightPlaces F Coeff
  sameExp : places.exp = D.ops.exp
  twist : TwistGeometry D places
  long : LongForms forms places twist

abbrev PillarInputs.dim_pos (p : PillarInputs D) : 0 < (D.rowDim:F) := p.ab.enough_forms.2.1

/-- `New/Endgame/LongForms.lean`, `Data.exists_family_covolumeSq_le`. Select a
basis inside translates of A's spanning short set using B's translates. Apply
A's index estimate to that family and Hadamard to its individual lengths. -/
theorem exists_family_covolumeSq_le (p : PillarInputs D) :
    ∃ n, ∃ y : Fin n → p.forms.Row, ∃ δ : F, p.forms.Independent y ∧ (n:F) ≤ (D.rowDim:F) ∧
      (1-4/D.b^2)*(D.rowDim:F) ≤ (n:F) ∧ δ ≤ 5*(D.rowDim:F)*D.log1pb2*D.budget ∧
      p.forms.IndexLe y δ ∧ p.forms.CovolumeLe y ((n:F)*(D.mainHeight-(D.m:F)*D.remainder+D.unitErrL)) := by
  obtain ⟨q, hq, S, integral, span, size, index⟩ := p.ab.short_forms
  obtain ⟨_, _, t, distinct, small, large⟩ := p.ab.enough_forms
  obtain ⟨y, indep, mem⟩ := p.forms.imageBasis q hq S span t
  refine ⟨_, y, _, indep, p.forms.independent_le indep, large,
    OrderedRing.mul_le_mul_of_nonneg_right small p.budget_nonneg, index t distinct y ?_, ?_⟩
  · intro i
    obtain ⟨s, hs, φ, hφ, eq⟩ := mem i
    exact ⟨s, hs, φ, integral φ hφ, eq⟩
  · intro σ
    apply p.forms.hadamard
    intro i
    obtain ⟨s, _, φ, hφ, eq⟩ := mem i
    simpa [← eq] using size φ hφ s σ

private theorem sqRatioFactor (a b x y : K) (d : Nat) :
    (x/y)^2 * ((a/b)^2)^d = (a^d*x)^2/(b^d*y)^2 := by
  rw [show ((a/b)^2)^d = ((a/b)^d)^2 by simp [Semiring.pow_two, CommSemiring.mul_pow], divPow a b d,
      divPow (a^d) (b^d) 2, divPow x y 2]
  simp only [CommSemiring.mul_pow, Field.div_eq_mul_inv, Field.inv_mul]
  grind

/-- `New/Endgame/LongForms.lean`, `Data.heightLe_volume_ratio_sq`. Multiply
the m individual bounds; square their product and multiply by the D-th
power of the constant-ratio bound. -/
theorem heightLe_volume_ratio_sq {A : Forms F D} {w : HeightPlaces F K} {T : TwistGeometry D w}
    (l : LongForms A w T) {θ : w.Iso → T.Twist} (fit : IsFitFamily T θ) :
    HeightLe w (2*(D.rowDim:F)*(2*D.unitErrL - D.mainHeight))
      (fun i => (T.volume T.one)^2 / (T.volume (θ i))^2) := by
  obtain ⟨c, hc, vol⟩ := l.volume_iota_eq_prod_liftVolume
  have stages := prodHeight _ _ D.m (l.heightLe_liftVolume_ratio θ fit)
  have base := Field.div_mul_cancel (x := D.budget) l.mk_ne
  have eq : (D.m:F)*((D.rowDim:F)*((D.k:F)*(D.logB*baseBudget D - D.dirCost))) =
      (D.rowDim:F)*(D.unitErrL - D.mainHeight) := by
    unfold baseBudget ScaleData.unitErrL ScaleData.mainHeight
    grind
  rw [eq] at stages
  have consts := (hc θ fit).mono l.constant_cost (fun _ => Std.le_refl _)
  apply ((stages.pow 2).mul (consts.pow D.rowDim)).mono (by grind)
  intro i
  rw [(vol T.one).2, (vol (θ i)).2, divProduct, sqRatioFactor]
  exact Std.le_refl _

/-- `New/Endgame/LongForms.lean`, `Data.heightLe_volume_rows`. The missing
directions each cost at most b³/4, and k ≤ 4D/b². -/
theorem heightLe_volume_rows {A : Forms F D} {w : HeightPlaces F K} {T : TwistGeometry D w}
    (l : LongForms A w T) {n : Nat} {y : Fin n → A.Row} {δ V : F} {θ : w.Iso → T.Twist}
    (fit : IsFitFamily T θ) (i : A.Independent y) (big : (1-4/D.b^2)*(D.rowDim:F) ≤ (n:F))
    (idx : A.IndexLe y δ) (cov : A.CovolumeLe y V) :
    HeightLe w (V+2*δ+(D.rowDim:F)*D.b) (fun j => T.volume (θ j) / T.volume T.one) := by
  obtain ⟨C⟩ := l.crude_rows i θ fit
  apply (l.one_determinant fit idx cov C).mono _ (fun _ => Std.le_refl _)
  have hd := congrArg (fun v : Nat => (v:F)) C.dim
  simp only [Semiring.natCast_add] at hd
  have k0 : 0 ≤ (C.k:F) := OrderedRing.natCast_nonneg
  have kb : (C.k:F) ≤ 4/D.b^2*(D.rowDim:F) := by grind
  have b0 := l.b_pos
  have b3 := OrderedRing.mul_pos (OrderedRing.mul_pos b0 b0) b0
  have cube : 0 ≤ D.b^3/4 := by
    rw [Semiring.pow_succ, Semiring.pow_two, Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (Preorder.le_of_lt b3) (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
  have bound := OrderedRing.mul_le_mul_of_nonneg_left l.crude_cost k0
  have missing := OrderedRing.mul_le_mul_of_nonneg_right kb cube
  have cancel : 4/D.b^2*(D.rowDim:F)*(D.b^3/4) = (D.rowDim:F)*D.b := by
    have b2 : D.b^2 ≠ 0 := fun h => (show D.b ≠ 0 by grind) (Field.of_pow_eq_zero _ _ h)
    have := Field.mul_inv_cancel b2
    rw [Semiring.pow_succ D.b 2]
    grind
  grind

/-- `New/Endgame/LongForms.lean`, `Data.integral_forms_long`. The forward
ratio squared times the inverse squared ratio is 1 at each embedding. Its
nonnegative height forces the lower bound for the original family's covolume. -/
theorem integral_forms_long (p : PillarInputs D) {n : Nat} {y : Fin n → p.forms.Row} {δ V : F}
    (i : p.forms.Independent y) (big : (1-4/D.b^2)*(D.rowDim:F) ≤ (n:F))
    (idx : p.forms.IndexLe y δ) (cov : p.forms.CovolumeLe y V) :
    (D.rowDim:F)*(D.mainHeight-3*D.unitErrL) ≤ V+2*δ := by
  letI := p.field
  have hm := Nat.pos_of_ne_zero (fun e : D.m = 0 => p.long.mk_ne (by simp [e, Semiring.natCast_zero, Semiring.zero_mul]))
  obtain ⟨θ, fit⟩ := p.long.selmer.exists_isFitFamily hm
  obtain ⟨_, _, vol⟩ := p.long.volume_iota_eq_prod_liftVolume
  have h := ((heightLe_volume_rows p.long fit i big idx cov).pow 2).mul (heightLe_volume_ratio_sq p.long fit)
  have unitHeight : HeightLe p.places _ (fun _ => 1) := h.mono (Std.le_refl _) (fun j => by
    apply Std.le_of_eq
    congr 1
    rw [divPow]
    have cancel t := Field.mul_inv_cancel (fun he => (vol t).1 (Field.of_pow_eq_zero _ 2 he))
    grind)
  exact Scales.product_formula_lower_bound p.dim_pos (by have := unitHeight.nonneg; grind) p.long.b_le_L

#print axioms HeightLe.mono
#print axioms HeightLe.mul
#print axioms HeightLe.of_le
#print axioms SelmerInputs.exists_isFitFamily
#print axioms HeightLe.pow
#print axioms HeightLe.nonneg
#print axioms ShortAndEnough.ramifiedColumns_fill_rows
#print axioms ShortAndEnough.enough_forms
#print axioms ShortAndEnough.short_forms
#print axioms pillarA_heightPerRow_le
#print axioms exists_family_covolumeSq_le
#print axioms heightLe_volume_ratio_sq
#print axioms heightLe_volume_rows
#print axioms integral_forms_long
end Geometry
open Background
attribute [local instance] Classical.propDecidable
variable {F : Type} [Scalar F] {A : AnalyticModel F} {P : Parameters}

/-- New/Endgame/ShortAndEnough.lean, abs_mainHeight_add_remainder_le, and the
HasLogBound comparisons in New/Main.lean. The latter compare only scalar monomials. -/
structure ScaleEstimates (D : ScaleData F P) : Prop where
  pos : 0 < D.b ∧ 0 < D.x ∧ 0 < (D.m:F) ∧ 0 < (D.a:F) ∧ 0 < D.logB ∧ 0 ≤ D.unitErrL
  crude : (if D.mainHeight < 0 then -D.mainHeight else D.mainHeight) +
    (D.m:F)*(if D.remainder < 0 then -D.remainder else D.remainder) ≤ D.b^2*D.x^99
  dominance : 4*D.unitErrL + 4*D.x^99 + 10*D.log1pb2*D.budget ≤ D.logB^2*D.budget

/-- An admissible geometric witness with its scale-dependent estimates. Its prime weights,
logs and all three pillars refer to the same data. Sources are New/Data/DataExist.lean,
New/Endgame/ShortAndEnough.lean and New/Endgame/LongForms.lean. -/
structure ProofData (A : AnalyticModel F) (P : Parameters) where
  D : ScaleData F P
  admissible : D.Admissible
  ops_eq : D.ops = A.ops
  weights_eq : D.lambdaOne = A.lambdaClass P.d 1
  chowla_eq : A.logDerivMeanOne P.d 1 = -1 - D.chowlaSelbergConst
  scales : ScaleEstimates D
  pillars : PillarInputs D
  primeLedger : Scales.PrimeSumLedger D (A.primeError P.d P.N₀ D.x)
    (A.primeError P.d P.N₀ D.x₁) (A.primeError P.d 1 D.x₁)

/-- Upstream updates only logX₁ in Data. The selected prime N and row space in its
numerical projection can change. The chosen x, b and the two place counts persist. -/
structure Shifted (old new : ProofData A P) (u : F) : Prop where
  logX : new.D.logX = old.D.logX
  logB : new.D.logB = old.D.logB
  logX₁ : new.D.logX₁ = u
  m : new.D.m = old.D.m
  tops : new.D.tops = old.D.tops
  thick : new.D.thick = old.D.thick

/-- New/Data/DataExist.lean, exists_data, and the change of scale and monomial
comparisons inside New/Main.lean, eventually_primeError_le_rpow. -/
structure DataExistence (A : AnalyticModel F) where
  /-- The carrier interprets upstream Data P. DataExist constructs elements of this
  carrier before any height, covolume or prime-error estimate is used. -/
  Data : Parameters → Type
  view : ∀ {P}, Data P → ScaleData F P
  estimates : ∀ {P} (w : Data P), ∃ Z : ProofData A P, Z.D = view w
  exists_data : ∀ P ε, 0 < ε/6 → ε < 1/100 → Eventually fun x =>
    ∃ w : Data P, let D := view w
    D.x = x ∧ A.ops.log D.x₁ = A.rpow x (ε/6) ∧ (10^6*A.ops.log x)^2 ≤ A.ops.log D.x₁ ∧
    A.ops.log (A.ops.log D.b) = ε*A.ops.log x ∧ (towerDeg D.s:F)/A.ops.log D.b ≤ D.thick
  log_exp : ∀ v, A.ops.log (A.ops.exp v) = v
  exp_pos : ∀ v, 0 < A.ops.exp v
  log_cofinal : ∀ T, Eventually fun x => T ≤ 10^6*A.ops.log x
  window_weight : ∀ {P} (Z : ProofData A P), (Z.D.tops:F)/Z.D.logB ≤ Z.D.thick →
    0 < (Z.D.thick:F) ∧ (Z.D.tops:F)/Z.D.thick ≤ A.ops.exp (10^6*Z.D.logX)
  shift : ∀ {P} (Z : ProofData A P) u, 10^6*Z.D.logX ≤ u → u ≤ Z.D.logX₁ →
    ∃ Z' : ProofData A P, Shifted Z Z' u
  /-- Last HasLogBound comparison, after removing a, the place ratio and m. -/
  exponent_bound : ∀ {P} (Z : ProofData A P) ε, 0 < ε/6 → ε < 1/100 →
    A.ops.log Z.D.logB = ε*Z.D.logX →
    (totient P.N₀:F)*Z.D.logB^6/A.ops.exp (Z.D.logX/2) +
      A.ops.exp (-(10^6*Z.D.logX)) ≤ A.rpow Z.D.x (8*ε-1/2)

/-- Primitive analytic operations in the public statements and their source properties.
Mathlib/NumberTheory/LSeries/DirichletContinuation.lean, LFunction_changeLevel and
LFunction_modOne_eq, invoked by New/Main.lean. ZeroSymmetry works for imprimitive χ. -/
structure Continuations (A : AnalyticModel F) where
  changeLevel : ∀ {q M : Nat}, q ∣ M → A.Character q → A.Character M
  cpow : Point F → Point F → Point F
  changeLevel_eq_one_iff : ∀ {q M} (h : q ∣ M) (χ : A.Character q),
    changeLevel h χ = A.principal M ↔ χ = A.principal q
  LFunction_changeLevel : ∀ {q M} (h : q ∣ M) (χ : A.Character q) s,
    q ≠ 0 → M ≠ 0 → (χ ≠ A.principal q ∨ s ≠ (1,0)) →
    A.LFunction (changeLevel h χ) s = cmul (A.LFunction χ s)
      ((((List.range (M+1)).filter (fun p => decide (NatPrime p ∧ p ∣ M))).map
        (fun p => csub (1,0) (cmul (A.charValue χ p) (cpow (p,0) (-s.1,-s.2))))).foldr cmul (1,0))
  levelOne : ∀ s, A.LFunction (A.principal 1) s = A.zeta s
  (completed gammaR : Point F → Point F)
  /-- Mathlib/NumberTheory/LSeries/RiemannZeta.lean, riemannZeta_zero,
  riemannZeta_def_of_ne_zero and completedRiemannZeta_one_sub. -/
  zeta_zero : A.zeta (0,0) = (-1/2,0)
  zeta_quotient : ∀ s, s ≠ (0,0) → A.zeta s = cdiv (completed s) (gammaR s)
  completed_one_sub : ∀ s, completed (reflect s) = completed s
  /-- Mathlib/Analysis/SpecialFunctions/Gamma/Deligne.lean, Gammaℝ_eq_zero_iff. -/
  gamma_zero_iff : ∀ s, gammaR s = (0,0) ↔ ∃ n : Nat, s = (-2*(n:F),0)



/-- Real.tendsto_exp_atTop and Real.exp_mul as used in New/Endgame/OneSidedCriterion.lean. -/
structure ExponentialLaws (A : AnalyticModel F) : Prop where
  exp_atTop : ∀ x, Eventually (fun v => x ≤ A.ops.exp v)
  rpow_exp : ∀ v e, A.rpow (A.ops.exp v) e = A.ops.exp (e*v)

private theorem totient_pos {M : Nat} (hm : M ≠ 0) : 0 < totient M := by
  have hmem : 1 % M ∈ (List.range M).filter (fun i => decide (i.Coprime M)) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    by_cases h : M = 1
    · subst h; decide
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp
  exact List.length_pos_of_mem hmem

private theorem fold_order_bound (xs : List F) (acc : F) (h : ∀ y ∈ xs, 0 ≤ y) :
    acc ≤ xs.foldl (·+·) acc ∧ ∀ y ∈ xs, acc+y ≤ xs.foldl (·+·) acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons b xs ih =>
    have hb := h b (by simp)
    have ⟨hle, hall⟩ := ih (acc+b) (fun y hy => h y (by simp [hy]))
    refine ⟨by simp only [List.foldl_cons]; grind only, ?_⟩
    intro y hy
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hle
    · have := hall y hy; grind only

private theorem fold_orders_zero (xs : List F) (h : ∀ y ∈ xs, y = 0) :
    xs.foldl (·+·) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.foldl_cons, h b (by simp), Semiring.add_zero]
    exact ih fun y hy => h y (by simp [hy])

private theorem re_factor_pos (s : Point F) (hs : 0 < s.1) (h1 : s.1 < 1) :
    0 < (cmul s (reflect s)).1 := by
  have := OrderedRing.mul_pos hs (show 0 < 1-s.1 by grind only)
  have := OrderedRing.sq_nonneg (a := s.2)
  unfold cmul reflect; grind only

private theorem div_real_part {z : F} {w : Point F} (hw : 0 < w.1) :
    ∃ c : F, 0 < c ∧ (cdiv (z,0) w).1 = z*c := by
  have h₁ := OrderedRing.mul_pos hw hw
  have h₂ := OrderedRing.sq_nonneg (a := w.2)
  have hn : 0 < w.1^2 + w.2^2 := by grind only
  refine ⟨w.1 * (w.1^2+w.2^2)⁻¹, OrderedRing.mul_pos hw (Field.IsOrdered.inv_pos_iff.mpr hn), ?_⟩
  unfold cdiv cmul; grind only [Field.div_eq_mul_inv]

/-- New/Endgame/OneSidedCriterion.lean, entireL_ne_zero_of_primeError_le.
    Select a quadratic twist zero-free in a box including both the real axis and ρ.
    Landau kills its residue at ρ. A zero of χ contributes strictly positive order. -/
theorem entireL_ne_zero_of_primeError_le {A : AnalyticModel F} (H : Analytic A) (laws : ExponentialLaws A)
    {M a : Nat} {β : F} (hM : M ≠ 0) (hβ : 1/2 < β) (unit : UnitClass a M)
    (classes : ∀ d, NatPrime d → d%M = a%M → (d%8 = 7 ∧ M.Coprime d) ∧
      Eventually (fun x => A.primeError d M x ≤ A.rpow x (β-1)))
    (ρ : Point F) (hρ : β < ρ.1) (χ : A.Character M) : A.entireL χ ρ ≠ (0,0) := by
  by_cases right : 1 ≤ ρ.1
  · exact H.entireL_ne_zero χ ρ hM right
  let y := if 0 ≤ ρ.2 then ρ.2 else -ρ.2
  have box : 0 ≤ y ∧ -y ≤ ρ.2 ∧ ρ.2 ≤ y := by unfold y; split <;> grind only
  obtain ⟨d,hp,hclass,twist⟩ := H.exists_entireL_quadTwist_ne_zero y hM hβ unit
    (fun d hd e => (classes d hd e).1)
  obtain ⟨⟨seven,coprime⟩, T, bound⟩ := classes d hp hclass
  have hMd : M*d ≠ 0 := by have := hp.1; simp [Nat.mul_eq_zero]; omega
  let terms (s : Point F) := (A.characters M).map fun ξ => (A.analyticOrder (A.entireL ξ) s : F)
    - (A.analyticOrder (A.entireL (A.quadTwist ξ d)) s : F)
  have ht (s : Point F) (hs : β ≤ s.1) (hi : -y ≤ s.2 ∧ s.2 ≤ y) (ξ : A.Character M) :
      A.analyticOrder (A.entireL (A.quadTwist ξ d)) s = 0 :=
    (H.order_zero_iff _ s hMd).mpr (twist ξ s hs hi.1 hi.2)
  have hn (s : Point F) (hs : β ≤ s.1) (hi : -y ≤ s.2 ∧ s.2 ≤ y) :
      ∀ z ∈ terms s, 0 ≤ z := by
    intro z hz
    obtain ⟨ξ, _, rfl⟩ := List.mem_map.mp hz
    rw [ht s hs hi ξ, Semiring.natCast_zero]
    have := OrderedRing.natCast_nonneg (R := F) (a := A.analyticOrder (A.entireL ξ) s)
    grind only
  have hφ := OrderedRing.pos_natCast_of_pos (R := F) _ (totient_pos hM)
  have hφi := Field.IsOrdered.inv_pos_iff.mpr hφ
  have sign (x : F) (hx : β < x) : 0 ≤ (A.residue d M (x,0)).1 := by
    have box₀ : -y ≤ (0:F) ∧ 0 ≤ y := by grind only
    change 0 ≤ (cdiv ((terms (x,0)).foldl (·+·) 0 / (totient M : F),0) (cmul (x,0) (reflect (x,0)))).1
    by_cases ex : 1 ≤ x
    · have hz : ∀ z ∈ terms (x,0), z = 0 := by
        intro z hz
        obtain ⟨ξ, _, rfl⟩ := List.mem_map.mp hz
        rw [(H.order_zero_iff ξ (x,0) hM).mpr (H.entireL_ne_zero ξ _ hM ex),
          ht (x,0) (le_of_lt hx) box₀ ξ]
        grind only
      rw [fold_orders_zero _ hz]
      unfold cdiv cmul; grind only [Field.div_eq_mul_inv]
    · obtain ⟨c,hc,e⟩ := div_real_part (z := (terms (x,0)).foldl (·+·) 0 / (totient M : F))
          (re_factor_pos (x,0) (by change 0 < x; grind only) (by change x < 1; grind only))
      rw [e, Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
        (fold_order_bound _ 0 (hn (x,0) (le_of_lt hx) box₀)).1 (le_of_lt hφi)) (le_of_lt hc)
  obtain ⟨v₀,hv⟩ := laws.exp_atTop T
  have polar := H.isPolar_primeError d M hp hM seven coprime
  have vanish := H.landau polar (show 0 < β by grind only) sign
    ⟨v₀, fun v hv' => by
      change A.primeError d M (A.ops.exp v) ≤ A.ops.exp ((β-1)*v)
      rw [← laws.rpow_exp]
      exact bound _ (hv v hv')⟩ ρ hρ
  intro zero
  have ordPos : 0 < A.analyticOrder (A.entireL χ) ρ := by
    have := H.order_zero_iff χ ρ hM
    grind only
  have present : (A.analyticOrder (A.entireL χ) ρ : F) ∈ terms ρ := by
    apply List.mem_map.mpr
    refine ⟨χ, A.enumerates χ, ?_⟩
    rw [ht ρ (le_of_lt hρ) box.2 χ, Semiring.natCast_zero]
    grind only
  have totalBound := (fold_order_bound _ 0 (hn ρ (le_of_lt hρ) box.2)).2 _ present
  have totalPos : 0 < (terms ρ).foldl (·+·) 0 := by
    have := OrderedRing.pos_natCast_of_pos (R := F) _ ordPos
    grind only
  have quotientPos := OrderedRing.mul_pos totalPos hφi
  obtain ⟨c,hc,e⟩ := div_real_part (z := (terms ρ).foldl (·+·) 0 / (totient M : F))
    (re_factor_pos ρ (by grind only) (by grind only))
  have impossible := congrArg Prod.fst vanish
  change (cdiv ((terms ρ).foldl (·+·) 0 / (totient M : F),0) (cmul ρ (reflect ρ))).1 = 0 at impossible
  rw [e, Field.div_eq_mul_inv] at impossible
  have := OrderedRing.mul_pos quotientPos hc
  grind only

#print axioms entireL_ne_zero_of_primeError_le

end GRH
