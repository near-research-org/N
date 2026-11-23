import SixRingResonance

set_option autoImplicit false

namespace FTM.ResonanceBound

open scoped BigOperators
open FTM.SixRingResonance

variable {ι : Type*} [DecidableEq ι]

/-- A prime-once column with any weight on its inverse part (sharp, smooth or shifted cutoff). -/
def column (f : Finset ι → ℂ) (s : Finset ι) : ℂ :=
  ∑ T ∈ s.powerset, (-1 : ℂ) ^ T.card * f T

/-- N: the native toggle of one prime between the inverse and plain parts. -/
theorem column_toggle (f : Finset ι → ℂ) (q : ι) (t : Finset ι) (hq : q ∉ t) :
    column f (insert q t) = column f t - column (fun T => f (insert q T)) t := by
  unfold column
  rw [FTM.SixRingResonance.cube_toggle f q t hq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  ring

/-- N: toggling every prime of `B` once; each sub-cube `B'` shifts the inverse cutoff. -/
theorem fiber_cube (B : Finset ι) :
    ∀ (f : Finset ι → ℂ) (t : Finset ι), Disjoint B t →
      column f (B ∪ t) =
        ∑ B' ∈ B.powerset, (-1 : ℂ) ^ B'.card * column (fun T => f (B' ∪ T)) t := by
  induction B using Finset.induction_on with
  | empty =>
    intro f t _
    simp [column]
  | insert q B hq ih =>
    intro f t h
    have hqt : q ∉ t := Finset.disjoint_left.mp h (Finset.mem_insert_self q B)
    have hBt : Disjoint B t := Finset.disjoint_of_subset_left (Finset.subset_insert q B) h
    have hqBt : q ∉ B ∪ t := by
      rw [Finset.mem_union]
      exact fun hh => hh.elim hq hqt
    rw [Finset.insert_union, column_toggle f q (B ∪ t) hqBt, ih f t hBt,
      ih (fun T => f (insert q T)) t hBt, Finset.sum_powerset_insert hq, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro B' hB'
    have hqB' : q ∉ B' := fun hh => hq (Finset.mem_powerset.mp hB' hh)
    rw [Finset.card_insert_of_notMem hqB', pow_succ]
    simp only [Finset.insert_union]
    ring

/-- Plain: a cube on `B ∪ t` is the product of the two cubes. -/
theorem powerset_union_sum {β : Type*} [AddCommMonoid β] (B : Finset ι) :
    ∀ (F : Finset ι → β) (t : Finset ι), Disjoint B t →
      ∑ K ∈ (B ∪ t).powerset, F K = ∑ B' ∈ B.powerset, ∑ T ∈ t.powerset, F (B' ∪ T) := by
  induction B using Finset.induction_on with
  | empty =>
    intro F t _
    simp
  | insert q B hq ih =>
    intro F t h
    have hqt : q ∉ t := Finset.disjoint_left.mp h (Finset.mem_insert_self q B)
    have hBt : Disjoint B t := Finset.disjoint_of_subset_left (Finset.subset_insert q B) h
    have hqBt : q ∉ B ∪ t := by
      rw [Finset.mem_union]
      exact fun hh => hh.elim hq hqt
    rw [Finset.insert_union, Finset.sum_powerset_insert hqBt, ih F t hBt,
      ih (fun K => F (insert q K)) t hBt, Finset.sum_powerset_insert hq]
    simp only [Finset.insert_union]

/-- Plain: the columns containing `I` are `I ∪ J` with `J` away from `I`. -/
theorem superset_sum {β : Type*} [AddCommMonoid β] (G : Finset ι → β) (I R : Finset ι)
    (hI : I ⊆ R) :
    ∑ t ∈ R.powerset.filter (fun t => I ⊆ t), G t = ∑ J ∈ (R \ I).powerset, G (I ∪ J) := by
  apply Finset.sum_nbij' (fun t => t \ I) (fun J => I ∪ J)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht ⊢
    exact Finset.sdiff_subset_sdiff ht.1 (le_refl I)
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
    exact ⟨Finset.union_subset hI (hJ.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht
    exact Finset.union_sdiff_of_subset ht.2
  · intro J hJ
    simp only [Finset.mem_powerset] at hJ
    exact Finset.union_sdiff_cancel_left
      (Finset.disjoint_of_subset_right hJ Finset.disjoint_sdiff)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht
    rw [Finset.union_sdiff_of_subset ht.2]

/-- Plain: spin the inverse ring first and complete the plain ring `J` second. -/
theorem plain_ring_exchange (g f : Finset ι → ℂ) (R : Finset ι) :
    ∑ t ∈ R.powerset, g t * column f t =
      ∑ I ∈ R.powerset, (-1 : ℂ) ^ I.card * f I * ∑ J ∈ (R \ I).powerset, g (I ∪ J) := by
  have hstep (t : Finset ι) (ht : t ∈ R.powerset) :
      g t * column f t =
        ∑ I ∈ R.powerset, if I ⊆ t then g t * ((-1 : ℂ) ^ I.card * f I) else 0 := by
    have hR : t ⊆ R := Finset.mem_powerset.mp ht
    have hset : t.powerset = R.powerset.filter (fun I => I ⊆ t) := by
      ext I
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans hR, h⟩, fun h => h.2⟩
    unfold column
    rw [Finset.mul_sum, hset, Finset.sum_filter]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hI
  rw [← Finset.sum_filter, superset_sum _ I R (Finset.mem_powerset.mp hI), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  ring

/-- The resonant column sum over the columns divisible by `B`. -/
def fiberSum (U : Finset ι) (V g : Finset ι → ℂ) (B : Finset ι) : ℂ :=
  ∑ s ∈ U.powerset.filter (fun s => B ⊆ s), g s * column V s

/-- The plain ring completed next to `K`: every plain part `J` away from `K`. -/
def plainRing (U : Finset ι) (g : Finset ι → ℂ) (K : Finset ι) : ℂ :=
  ∑ J ∈ (U \ K).powerset, g (K ∪ J)

/-- What the completed plain ring leaves beyond its density `δ ∏ u`. -/
def plainDefect (U : Finset ι) (u : ι → ℂ) (g : Finset ι → ℂ) (δ : ℂ) (K : Finset ι) : ℂ :=
  plainRing U g K - δ * ∏ P ∈ K, u P

/-- The completed mollifier seen from `B`: primes of `B` keep weight one, the others `u`. -/
def mollifierFiber (U : Finset ι) (u : ι → ℂ) (V : Finset ι → ℂ) (B : Finset ι) : ℂ :=
  ∑ K ∈ U.powerset, (-1 : ℂ) ^ K.card * V K * ∏ P ∈ K \ B, u P

/-- The plain-ring defects carried through the fiber cube of `B`. -/
def residual (U : Finset ι) (u : ι → ℂ) (V g : Finset ι → ℂ) (δ : ℂ) (B : Finset ι) : ℂ :=
  ∑ B' ∈ B.powerset, ∑ I ∈ (U \ B).powerset,
    (-1 : ℂ) ^ B'.card * ((-1 : ℂ) ^ I.card * V (B' ∪ I)) * plainDefect U u g δ (B ∪ I)

/-- Plain: split the mollifier cube into its `B` part and its part away from `B`. -/
theorem mollifierFiber_split (U : Finset ι) (u : ι → ℂ) (V : Finset ι → ℂ) (B : Finset ι)
    (hB : B ⊆ U) :
    mollifierFiber U u V B = ∑ B' ∈ B.powerset, ∑ I ∈ (U \ B).powerset,
      (-1 : ℂ) ^ B'.card * ((-1 : ℂ) ^ I.card * V (B' ∪ I)) * ∏ P ∈ I, u P := by
  unfold mollifierFiber
  conv_lhs => rw [← Finset.union_sdiff_of_subset hB]
  rw [powerset_union_sum B _ (U \ B) Finset.disjoint_sdiff]
  apply Finset.sum_congr rfl
  intro B' hB'
  apply Finset.sum_congr rfl
  intro I hI
  have hB'B : B' ⊆ B := Finset.mem_powerset.mp hB'
  have hIB : Disjoint B I :=
    Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hI) Finset.disjoint_sdiff
  have hdis : Disjoint B' I := Finset.disjoint_of_subset_left hB'B hIB
  have hdiff : (B' ∪ I) \ B = I := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd (hB'B h) hx
      · exact h
    · intro h
      exact ⟨Or.inr h, fun hx => Finset.disjoint_left.mp hIB hx h⟩
  rw [Finset.card_union_of_disjoint hdis, pow_add, hdiff]
  ring

/-- The resonant fiber sum is the completed main part plus the plain-ring residual. -/
theorem fiberSum_split (U : Finset ι) (u : ι → ℂ) (V g : Finset ι → ℂ) (δ : ℂ)
    (B : Finset ι) (hB : B ⊆ U) :
    fiberSum U V g B =
      δ * (∏ P ∈ B, u P) * mollifierFiber U u V B + residual U u V g δ B := by
  have h1 : fiberSum U V g B =
      ∑ t ∈ (U \ B).powerset, g (B ∪ t) * column V (B ∪ t) := by
    unfold fiberSum
    exact superset_sum (fun s => g s * column V s) B U hB
  have h2 : ∀ t ∈ (U \ B).powerset, g (B ∪ t) * column V (B ∪ t) =
      ∑ B' ∈ B.powerset, (-1 : ℂ) ^ B'.card * (g (B ∪ t) * column (fun T => V (B' ∪ T)) t) := by
    intro t ht
    rw [fiber_cube B V t (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp ht)
      Finset.disjoint_sdiff), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B' _
    ring
  have h3 : ∀ B' ∈ B.powerset,
      ∑ t ∈ (U \ B).powerset, g (B ∪ t) * column (fun T => V (B' ∪ T)) t =
        ∑ I ∈ (U \ B).powerset, (-1 : ℂ) ^ I.card * V (B' ∪ I) * plainRing U g (B ∪ I) := by
    intro B' _
    rw [plain_ring_exchange (fun t => g (B ∪ t)) (fun T => V (B' ∪ T)) (U \ B)]
    apply Finset.sum_congr rfl
    intro I _
    unfold plainRing
    have hsd : (U \ B) \ I = U \ (B ∪ I) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hsd]
    simp only [Finset.union_assoc]
  have hprod : ∀ I ∈ (U \ B).powerset, ∏ P ∈ B ∪ I, u P = (∏ P ∈ B, u P) * ∏ P ∈ I, u P := by
    intro I hI
    exact Finset.prod_union
      (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hI) Finset.disjoint_sdiff)
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun B' hB' => by rw [h3 B' hB']),
    mollifierFiber_split U u V B hB]
  unfold residual
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B' _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I hI
  have hdef : plainRing U g (B ∪ I) =
      δ * ∏ P ∈ B ∪ I, u P + plainDefect U u g δ (B ∪ I) := by
    unfold plainDefect
    ring
  rw [hdef, hprod I hI]
  ring

/-- N: at a prime common to both mollifier columns the coupling toggle is the native
two-spin with equal amplitudes. -/
theorem common_prime_toggle (x : ℂ) :
    (1 : ℂ) * (x * x) + -((1 : ℂ) * x ^ 2) = 0 := by
  rw [FTM.DivisorSpin.native_pair_difference]
  ring

/-- The coupling cube factors prime by prime. -/
theorem local_cube (U : Finset ι) (u : ι → ℂ) (K₁ K₂ : Finset ι) (h₁ : K₁ ⊆ U) (h₂ : K₂ ⊆ U) :
    ∑ B ∈ U.powerset, (-1 : ℂ) ^ B.card *
        ((∏ P ∈ B, u P) ^ 2 * ((∏ P ∈ K₁ \ B, u P) * ∏ P ∈ K₂ \ B, u P)) =
      ∏ P ∈ U, ((if P ∈ K₁ then u P else 1) * (if P ∈ K₂ then u P else 1) - u P ^ 2) := by
  have hsplit : ∀ P, ((if P ∈ K₁ then u P else 1) * (if P ∈ K₂ then u P else 1) - u P ^ 2) =
      (-(u P ^ 2)) + (if P ∈ K₁ then u P else 1) * (if P ∈ K₂ then u P else 1) := by
    intro P
    ring
  rw [Finset.prod_congr rfl (fun P _ => hsplit P), Finset.prod_add]
  apply Finset.sum_congr rfl
  intro B _
  have hK (K : Finset ι) (hK : K ⊆ U) : (U \ B) ∩ K = K \ B := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨_, hx⟩, hk⟩
      exact ⟨hk, hx⟩
    · rintro ⟨hk, hx⟩
      exact ⟨⟨hK hk, hx⟩, hk⟩
  rw [Finset.prod_neg, Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_ite_mem,
    Finset.prod_ite_mem, hK K₁ h₁, hK K₂ h₂]
  ring

/-- The coupling cube of the completed mollifier lives only on coprime mollifier pairs. -/
theorem coupled_collapse (U : Finset ι) (u : ι → ℂ) (φ : Finset ι → ℂ) :
    ∑ B ∈ U.powerset, (-1 : ℂ) ^ B.card *
        ((∏ P ∈ B, u P) * ∑ K ∈ U.powerset, φ K * ∏ P ∈ K \ B, u P) ^ 2 =
      ∑ K₁ ∈ U.powerset, ∑ K₂ ∈ U.powerset, (if Disjoint K₁ K₂ then (1 : ℂ) else 0) *
        (φ K₁ * φ K₂) *
          ((∏ P ∈ K₁ ∪ K₂, u P * (1 - u P)) * ∏ P ∈ U \ (K₁ ∪ K₂), (1 - u P ^ 2)) := by
  have hexp : ∀ B ∈ U.powerset, (-1 : ℂ) ^ B.card *
        ((∏ P ∈ B, u P) * ∑ K ∈ U.powerset, φ K * ∏ P ∈ K \ B, u P) ^ 2 =
      ∑ K₁ ∈ U.powerset, ∑ K₂ ∈ U.powerset, (φ K₁ * φ K₂) * ((-1 : ℂ) ^ B.card *
        ((∏ P ∈ B, u P) ^ 2 * ((∏ P ∈ K₁ \ B, u P) * ∏ P ∈ K₂ \ B, u P))) := by
    intro B _
    rw [mul_pow, sq (∑ K ∈ U.powerset, φ K * ∏ P ∈ K \ B, u P), Finset.sum_mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K₁ _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K₂ _
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K₁ hK₁
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K₂ hK₂
  have h₁ : K₁ ⊆ U := Finset.mem_powerset.mp hK₁
  have h₂ : K₂ ⊆ U := Finset.mem_powerset.mp hK₂
  rw [← Finset.mul_sum, local_cube U u K₁ K₂ h₁ h₂]
  by_cases hd : Disjoint K₁ K₂
  · simp only [hd, ↓reduceIte, one_mul]
    congr 1
    rw [← Finset.prod_sdiff (Finset.union_subset h₁ h₂), mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro P hP
      rcases Finset.mem_union.mp hP with h | h
      · have h' : P ∉ K₂ := Finset.disjoint_left.mp hd h
        simp only [h, h', ↓reduceIte]
        ring
      · have h' : P ∉ K₁ := fun h1 => Finset.disjoint_left.mp hd h1 h
        simp only [h, h', ↓reduceIte]
        ring
    · apply Finset.prod_congr rfl
      intro P hP
      have hP' := Finset.mem_sdiff.mp hP
      have n1 : P ∉ K₁ := fun h => hP'.2 (Finset.mem_union_left _ h)
      have n2 : P ∉ K₂ := fun h => hP'.2 (Finset.mem_union_right _ h)
      simp only [n1, n2, ↓reduceIte]
      ring
  · simp only [hd, ↓reduceIte, zero_mul]
    obtain ⟨P, hP1, hP2⟩ := Finset.not_disjoint_iff.mp hd
    rw [Finset.prod_eq_zero (h₁ hP1)]
    · ring
    · simp only [hP1, hP2, ↓reduceIte]
      linear_combination common_prime_toggle (u P)

/-- The coupled resonant sum through the coupling projector and the fiber split. -/
theorem coupled_split (U : Finset ι) (u : ι → ℂ) (V g : Finset ι → ℂ) (δ : ℂ) :
    ∑ s₁ ∈ U.powerset, ∑ s₂ ∈ U.powerset, (if Disjoint s₁ s₂ then (1 : ℂ) else 0) *
        ((g s₁ * column V s₁) * (g s₂ * column V s₂)) =
      ∑ B ∈ U.powerset, (-1 : ℂ) ^ B.card *
        (δ * (∏ P ∈ B, u P) * mollifierFiber U u V B + residual U u V g δ B) ^ 2 := by
  have h := FTM.SixRingResonance.coupled_resonant_sum U U.powerset (fun s hs => Finset.mem_powerset.mp hs)
    (fun s => g s * column V s)
  rw [h]
  apply Finset.sum_congr rfl
  intro B hB
  rw [← fiberSum_split U u V g δ B (Finset.mem_powerset.mp hB)]
  rfl

/-- The main part of the coupled sum is `δ²` times the coprime Gram form. -/
theorem completed_main (U : Finset ι) (u : ι → ℂ) (V : Finset ι → ℂ) (δ : ℂ) :
    ∑ B ∈ U.powerset, (-1 : ℂ) ^ B.card * (δ * (∏ P ∈ B, u P) * mollifierFiber U u V B) ^ 2 =
      δ ^ 2 * ∑ K₁ ∈ U.powerset, ∑ K₂ ∈ U.powerset, (if Disjoint K₁ K₂ then (1 : ℂ) else 0) *
        (((-1 : ℂ) ^ K₁.card * V K₁) * ((-1 : ℂ) ^ K₂.card * V K₂)) *
          ((∏ P ∈ K₁ ∪ K₂, u P * (1 - u P)) * ∏ P ∈ U \ (K₁ ∪ K₂), (1 - u P ^ 2)) := by
  rw [← coupled_collapse U u (fun K => (-1 : ℂ) ^ K.card * V K), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  unfold mollifierFiber
  ring

/-- Plain: moving a square by `R`. -/
theorem square_shift (s M R : ℂ) (hs : ‖s‖ = 1) :
    ‖s * (M + R) ^ 2 - s * M ^ 2‖ ≤ 2 * ‖M‖ * ‖R‖ + ‖R‖ ^ 2 := by
  have h : s * (M + R) ^ 2 - s * M ^ 2 = s * (2 * M * R + R ^ 2) := by ring
  rw [h, norm_mul, hs, one_mul]
  calc ‖2 * M * R + R ^ 2‖ ≤ ‖2 * M * R‖ + ‖R ^ 2‖ := norm_add_le _ _
    _ = 2 * ‖M‖ * ‖R‖ + ‖R‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow]
      norm_num

/-- The coupled resonant sum minus its main part. -/
theorem coupled_main_error (U : Finset ι) (u : ι → ℂ) (V g : Finset ι → ℂ) (δ : ℂ) :
    ‖∑ s₁ ∈ U.powerset, ∑ s₂ ∈ U.powerset, (if Disjoint s₁ s₂ then (1 : ℂ) else 0) *
          ((g s₁ * column V s₁) * (g s₂ * column V s₂)) -
        δ ^ 2 * ∑ K₁ ∈ U.powerset, ∑ K₂ ∈ U.powerset, (if Disjoint K₁ K₂ then (1 : ℂ) else 0) *
          (((-1 : ℂ) ^ K₁.card * V K₁) * ((-1 : ℂ) ^ K₂.card * V K₂)) *
            ((∏ P ∈ K₁ ∪ K₂, u P * (1 - u P)) * ∏ P ∈ U \ (K₁ ∪ K₂), (1 - u P ^ 2))‖ ≤
      ∑ B ∈ U.powerset, (2 * ‖δ * (∏ P ∈ B, u P) * mollifierFiber U u V B‖ *
        ‖residual U u V g δ B‖ + ‖residual U u V g δ B‖ ^ 2) := by
  rw [coupled_split U u V g δ, ← completed_main U u V δ, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
  exact square_shift _ _ _ (by simp)

/-- Plain: the residual is at most the plain-ring defects it carries. -/
theorem residual_norm_le (U : Finset ι) (u : ι → ℂ) (V g : Finset ι → ℂ) (δ : ℂ)
    (B : Finset ι) :
    ‖residual U u V g δ B‖ ≤ ∑ B' ∈ B.powerset, ∑ I ∈ (U \ B).powerset,
      ‖V (B' ∪ I)‖ * ‖plainDefect U u g δ (B ∪ I)‖ := by
  unfold residual
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B' _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  rw [norm_mul, norm_mul, norm_mul]
  simp

/-- The coupled resonant sum is `δ²` times the coprime Gram form of the mollifier, up to an
error made only of plain-ring defects and the completed fibers. -/
theorem coupled_resonant_bound (U : Finset ι) (u : ι → ℂ) (V g : Finset ι → ℂ) (δ : ℂ) :
    ‖∑ s₁ ∈ U.powerset, ∑ s₂ ∈ U.powerset, (if Disjoint s₁ s₂ then (1 : ℂ) else 0) *
          ((g s₁ * column V s₁) * (g s₂ * column V s₂)) -
        δ ^ 2 * ∑ K₁ ∈ U.powerset, ∑ K₂ ∈ U.powerset, (if Disjoint K₁ K₂ then (1 : ℂ) else 0) *
          (((-1 : ℂ) ^ K₁.card * V K₁) * ((-1 : ℂ) ^ K₂.card * V K₂)) *
            ((∏ P ∈ K₁ ∪ K₂, u P * (1 - u P)) * ∏ P ∈ U \ (K₁ ∪ K₂), (1 - u P ^ 2))‖ ≤
      ∑ B ∈ U.powerset,
        (2 * ‖δ * (∏ P ∈ B, u P) * mollifierFiber U u V B‖ *
            (∑ B' ∈ B.powerset, ∑ I ∈ (U \ B).powerset,
              ‖V (B' ∪ I)‖ * ‖plainDefect U u g δ (B ∪ I)‖) +
          (∑ B' ∈ B.powerset, ∑ I ∈ (U \ B).powerset,
              ‖V (B' ∪ I)‖ * ‖plainDefect U u g δ (B ∪ I)‖) ^ 2) := by
  refine (coupled_main_error U u V g δ).trans (Finset.sum_le_sum fun B _ => ?_)
  have hR := residual_norm_le U u V g δ B
  have h0 : 0 ≤ ‖residual U u V g δ B‖ := norm_nonneg _
  have hM : 0 ≤ ‖δ * (∏ P ∈ B, u P) * mollifierFiber U u V B‖ := norm_nonneg _
  gcongr

/-- The completed plain-ring weight `1 / (N P + 1)`. -/
noncomputable def completed (w : ι → ℕ) (P : ι) : ℂ := 1 / ((w P : ℂ) + 1)

omit [DecidableEq ι] in
/-- Completing twice adds one notch: `u (1 - u) = (1 - u²) / (N P + 2)` for `u = 1/(N P + 1)`. -/
theorem completed_weight (w : ι → ℕ) (P : ι) :
    completed w P * (1 - completed w P) =
      (1 - completed w P ^ 2) * (1 / ((w P : ℂ) + 2)) := by
  unfold completed
  have h1 : ((w P : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (w P))
  have h2 : ((w P : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : w P + 2 ≠ 0)
  field_simp
  ring

/-- The coupled main term in closed form: the factor `∏ (1 - u²)` times the coprime Gram
form with weight `1/(N P + 2)` at each prime of the pair. -/
theorem gram_psi2 (U : Finset ι) (w : ι → ℕ) (φ : Finset ι → ℂ) :
    ∑ K₁ ∈ U.powerset, ∑ K₂ ∈ U.powerset, (if Disjoint K₁ K₂ then (1 : ℂ) else 0) *
        (φ K₁ * φ K₂) *
          ((∏ P ∈ K₁ ∪ K₂, completed w P * (1 - completed w P)) *
            ∏ P ∈ U \ (K₁ ∪ K₂), (1 - completed w P ^ 2)) =
      (∏ P ∈ U, (1 - completed w P ^ 2)) *
        ∑ K₁ ∈ U.powerset, ∑ K₂ ∈ U.powerset, (if Disjoint K₁ K₂ then (1 : ℂ) else 0) *
          (φ K₁ * φ K₂) * ∏ P ∈ K₁ ∪ K₂, (1 / ((w P : ℂ) + 2)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K₁ hK₁
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K₂ hK₂
  have hU : K₁ ∪ K₂ ⊆ U :=
    Finset.union_subset (Finset.mem_powerset.mp hK₁) (Finset.mem_powerset.mp hK₂)
  rw [Finset.prod_congr rfl (fun P _ => completed_weight w P), Finset.prod_mul_distrib,
    ← Finset.prod_sdiff hU]
  ring

/-- The prime-once mollifier of the inverse ring away from `B`: each inverse prime carries
the completed toggle weight `u`. -/
def mollifier (U : Finset ι) (u : ι → ℂ) (V : Finset ι → ℂ) (B : Finset ι) : ℂ :=
  ∑ I ∈ (U \ B).powerset, (-1 : ℂ) ^ I.card * V I * ∏ P ∈ I, u P

/-- The `B`-fiber of the completed mollifier is the cube of toggles of `B` acting on the
mollifier away from `B`: one shifted cutoff per sub-cube `B'`. -/
theorem fiber_residual_form (U : Finset ι) (u : ι → ℂ) (V : Finset ι → ℂ) (B : Finset ι)
    (hB : B ⊆ U) :
    mollifierFiber U u V B =
      ∑ B' ∈ B.powerset, (-1 : ℂ) ^ B'.card * mollifier U u (fun I => V (B' ∪ I)) B := by
  rw [mollifierFiber_split U u V B hB]
  apply Finset.sum_congr rfl
  intro B' _
  unfold mollifier
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  ring

/-- One prime: the fiber is the mollifier at the cutoff minus the mollifier at the
cutoff divided by the toggled prime. -/
theorem one_prime_fiber (U : Finset ι) (u : ι → ℂ) (V : Finset ι → ℂ) (q : ι) (hq : q ∈ U) :
    mollifierFiber U u V {q} =
      mollifier U u V {q} - mollifier U u (fun I => V (insert q I)) {q} := by
  rw [fiber_residual_form U u V {q} (Finset.singleton_subset_iff.mpr hq)]
  have hpow : ∀ F : Finset ι → ℂ, ∑ B' ∈ ({q} : Finset ι).powerset, F B' = F ∅ + F {q} := by
    intro F
    have h := Finset.sum_powerset_insert (Finset.notMem_empty q) F
    simpa using h
  rw [hpow]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.empty_union, Finset.card_singleton,
    pow_one, Finset.singleton_union]
  ring

/-- The sharp inverse cutoff `N I ≤ D`. -/
def sharpCut (w : ι → ℕ) (D : ℕ) (T : Finset ι) : ℂ := if ∏ i ∈ T, w i ≤ D then 1 else 0

/-- The sharp window `L < N H ≤ 2 L`. -/
def sharpWindow (w : ι → ℕ) (L : ℕ) (s : Finset ι) : ℂ :=
  if L < ∏ i ∈ s, w i ∧ ∏ i ∈ s, w i ≤ 2 * L then 1 else 0

/-- A smooth inverse cutoff `V (N I / D)`. -/
noncomputable def smoothCut (Vs : ℝ → ℝ) (w : ι → ℕ) (D : ℝ) (T : Finset ι) : ℂ :=
  (Vs ((∏ i ∈ T, (w i : ℝ)) / D) : ℂ)

/-- A smooth window `h (N H / L)`. -/
noncomputable def smoothWindow (hs : ℝ → ℝ) (w : ι → ℕ) (L : ℝ) (s : Finset ι) : ℂ :=
  (hs ((∏ i ∈ s, (w i : ℝ)) / L) : ℂ)

omit [DecidableEq ι] in
theorem cubeCoefficient_eq_column (w : ι → ℕ) (D : ℕ) (s : Finset ι) :
    cubeCoefficient w D s = column (sharpCut w D) s := rfl

/-- The sharp cutoff after moving `q` into the inverse part is the cutoff `D / N q`. -/
theorem sharpCut_insert (w : ι → ℕ) (D : ℕ) (q : ι) (I : Finset ι) (hq : q ∉ I)
    (hw : 0 < w q) : sharpCut w D (insert q I) = sharpCut w (D / w q) I := by
  unfold sharpCut
  rw [Finset.prod_insert hq]
  have hiff : (w q * ∏ i ∈ I, w i ≤ D) ↔ (∏ i ∈ I, w i ≤ D / w q) := by
    rw [Nat.le_div_iff_mul_le hw, mul_comm]
  simp only [hiff]

/-- Sharp windows: the coupled resonant sum of the squarefree detector's C = 1 columns is
`δ²` times the coprime Gram form of the mollifier with weight `1/(N P + 2)`, up to the
fiber/plain-ring error. -/
theorem sharp_resonant_bound (w : ι → ℕ) (U : Finset ι) (D L : ℕ) (δ : ℂ) :
    ‖∑ s₁ ∈ U.powerset, ∑ s₂ ∈ U.powerset, (if Disjoint s₁ s₂ then (1 : ℂ) else 0) *
          ((sharpWindow w L s₁ * cubeCoefficient w D s₁) *
            (sharpWindow w L s₂ * cubeCoefficient w D s₂)) -
        δ ^ 2 * ((∏ P ∈ U, (1 - completed w P ^ 2)) *
          ∑ K₁ ∈ U.powerset, ∑ K₂ ∈ U.powerset, (if Disjoint K₁ K₂ then (1 : ℂ) else 0) *
            (((-1 : ℂ) ^ K₁.card * sharpCut w D K₁) * ((-1 : ℂ) ^ K₂.card * sharpCut w D K₂)) *
              ∏ P ∈ K₁ ∪ K₂, (1 / ((w P : ℂ) + 2)))‖ ≤
      ∑ B ∈ U.powerset,
        (2 * ‖δ * (∏ P ∈ B, completed w P) * mollifierFiber U (completed w) (sharpCut w D) B‖ *
            (∑ B' ∈ B.powerset, ∑ I ∈ (U \ B).powerset,
              ‖sharpCut w D (B' ∪ I)‖ *
                ‖plainDefect U (completed w) (sharpWindow w L) δ (B ∪ I)‖) +
          (∑ B' ∈ B.powerset, ∑ I ∈ (U \ B).powerset,
              ‖sharpCut w D (B' ∪ I)‖ *
                ‖plainDefect U (completed w) (sharpWindow w L) δ (B ∪ I)‖) ^ 2) := by
  have h := coupled_resonant_bound U (completed w) (sharpCut w D) (sharpWindow w L) δ
  rw [gram_psi2 U w] at h
  exact h

/-- Smooth windows: the same bound for any inverse profile `V (N I / D)` and window
profile `h (N H / L)`. -/
theorem smooth_resonant_bound (Vs hs : ℝ → ℝ) (w : ι → ℕ) (U : Finset ι) (D L : ℝ) (δ : ℂ) :
    ‖∑ s₁ ∈ U.powerset, ∑ s₂ ∈ U.powerset, (if Disjoint s₁ s₂ then (1 : ℂ) else 0) *
          ((smoothWindow hs w L s₁ * column (smoothCut Vs w D) s₁) *
            (smoothWindow hs w L s₂ * column (smoothCut Vs w D) s₂)) -
        δ ^ 2 * ((∏ P ∈ U, (1 - completed w P ^ 2)) *
          ∑ K₁ ∈ U.powerset, ∑ K₂ ∈ U.powerset, (if Disjoint K₁ K₂ then (1 : ℂ) else 0) *
            (((-1 : ℂ) ^ K₁.card * smoothCut Vs w D K₁) *
              ((-1 : ℂ) ^ K₂.card * smoothCut Vs w D K₂)) *
              ∏ P ∈ K₁ ∪ K₂, (1 / ((w P : ℂ) + 2)))‖ ≤
      ∑ B ∈ U.powerset,
        (2 * ‖δ * (∏ P ∈ B, completed w P) *
              mollifierFiber U (completed w) (smoothCut Vs w D) B‖ *
            (∑ B' ∈ B.powerset, ∑ I ∈ (U \ B).powerset,
              ‖smoothCut Vs w D (B' ∪ I)‖ *
                ‖plainDefect U (completed w) (smoothWindow hs w L) δ (B ∪ I)‖) +
          (∑ B' ∈ B.powerset, ∑ I ∈ (U \ B).powerset,
              ‖smoothCut Vs w D (B' ∪ I)‖ *
                ‖plainDefect U (completed w) (smoothWindow hs w L) δ (B ∪ I)‖) ^ 2) := by
  have h := coupled_resonant_bound U (completed w) (smoothCut Vs w D) (smoothWindow hs w L) δ
  rw [gram_psi2 U w] at h
  exact h

#print axioms column_toggle
#print axioms fiber_cube
#print axioms powerset_union_sum
#print axioms superset_sum
#print axioms plain_ring_exchange
#print axioms mollifierFiber_split
#print axioms fiberSum_split
#print axioms common_prime_toggle
#print axioms local_cube
#print axioms coupled_collapse
#print axioms coupled_split
#print axioms completed_main
#print axioms square_shift
#print axioms coupled_main_error
#print axioms residual_norm_le
#print axioms coupled_resonant_bound
#print axioms completed_weight
#print axioms gram_psi2
#print axioms fiber_residual_form
#print axioms one_prime_fiber
#print axioms sharpCut_insert
#print axioms sharp_resonant_bound
#print axioms smooth_resonant_bound

end FTM.ResonanceBound
