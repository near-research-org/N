import Kernel.Ledger.Quaternion

/-! Integral Hamilton quaternions, local splitting, and Hurwitz descent for the four-square theorem. -/

namespace Kernel.Ledger

open Near

/-- Integral quaternions use the same Hamilton operations as the general spin algebra. -/
abbrev QuatZ := Near.Quat Int

@[ton_law] theorem quat_no_collapse_inf (q : Kernel.Algebra.QuatQ) :
    Kernel.Algebra.qNorm2 q = 0 ↔ q = Kernel.Algebra.qZero :=
  Kernel.Algebra.qNorm2_eq_zero_iff q

private theorem norm_nonneg (q : QuatZ) : 0 ≤ qNorm2 q :=
  Rat.intCast_nonneg.mp (integralSpin_norm q ▸ Kernel.Algebra.qNorm2_nonneg (integralSpin q))

private theorem norm_zero {q : QuatZ} (h : qNorm2 q = 0) :
    q = ⟨0, 0, 0, 0⟩ := by
  have hq := (quat_no_collapse_inf (integralSpin q)).mp (by rw [integralSpin_norm, h]; rfl)
  cases q
  simpa [integralSpin, Kernel.Algebra.qZero, Kernel.Algebra.QuatQ.mk.injEq, Quat.mk.injEq] using hq

private theorem square_mod_eight (a : Int) :
    (a * a) % 8 = 0 ∨ (a * a) % 8 = 4 ∨ (a * a) % 8 = 1 := by
  rw [Int.mul_emod]
  have h : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
           a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- A primitive integral vector cannot have norm divisible by eight. -/
@[ton_law] theorem quat_no_collapse_mod_8 (q : QuatZ) (h : qNorm2 q % 8 = 0) :
    q.w % 2 = 0 ∧ q.x % 2 = 0 ∧ q.y % 2 = 0 ∧ q.z % 2 = 0 := by
  unfold qNorm2 qDot at h
  have even {a : Int} (hne : (a * a) % 8 ≠ 1) : a % 2 = 0 := by
    have hs := square_mod_eight a
    have hp := Int.mul_emod a a 2
    have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hr with he | ho
    · exact he
    · rw [ho] at hp; omega
  have hw := square_mod_eight q.w
  have hx := square_mod_eight q.x
  have hy := square_mod_eight q.y
  have hz := square_mod_eight q.z
  exact ⟨even (by omega), even (by omega), even (by omega), even (by omega)⟩

/-- Pigeonhole on `Fin (m + 1) → Fin m`: two distinct inputs collide. -/
theorem fin_pigeonhole : ∀ {m : Nat} (f : Fin (m + 1) → Fin m),
    ∃ i j : Fin (m + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f => by
    let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    by_cases hex : ∃ i : Fin (m + 1), f i.castSucc = f last
    · rcases hex with ⟨i, hi⟩
      exact ⟨i.castSucc, last, Fin.ne_of_lt i.isLt, hi⟩
    · have hne : ∀ i : Fin (m + 1), f i.castSucc ≠ f last := fun i hi => hex ⟨i, hi⟩
      let g : Fin (m + 1) → Fin m := fun i =>
        let v := f i.castSucc
        let c := f last
        if hlt : v.val < c.val then ⟨v.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ c.isLt)⟩
        else ⟨v.val - 1, by
          have hveq : v.val ≠ c.val := fun heq => hne i (Fin.ext heq)
          have hlt2 : v.val < m + 1 := v.isLt
          omega⟩
      rcases fin_pigeonhole g with ⟨i, j, hij, hge⟩
      refine ⟨i.castSucc, j.castSucc, fun h => hij (Fin.castSucc_inj.mp h), ?_⟩
      have hne_i : (f i.castSucc).val ≠ (f last).val := fun h => hne i (Fin.ext h)
      have hne_j : (f j.castSucc).val ≠ (f last).val := fun h => hne j (Fin.ext h)
      have hval : (g i).val = (g j).val := congrArg Fin.val hge
      apply Fin.ext
      by_cases hi : (f i.castSucc).val < (f last).val <;>
      by_cases hj : (f j.castSucc).val < (f last).val
      · simp only [g, hi, hj, ↓reduceDIte] at hval; exact hval
      · simp only [g, hi, hj, ↓reduceDIte] at hval; omega
      · simp only [g, hi, hj, ↓reduceDIte] at hval; omega
      · simp only [g, hi, hj, ↓reduceDIte] at hval; omega

/-- Every odd prime has a primitive isotropic vector over its residue field.
The bounded coordinates give the initial multiplier for Hurwitz descent. -/
@[ton_law] theorem quat_collapse_every_odd_prime (p : Nat) (hp : Near.IsPrime p) (hodd : p % 2 = 1) :
    ∃ x y : Nat, x ≤ p / 2 ∧ y ≤ p / 2 ∧ (1 + x * x + y * y) % p = 0 := by
  have hp0 : 0 < p := by have := hp.1; omega
  let h := p / 2
  have h2 : 2 * h + 1 = p := by omega
  let f : Fin (p + 1) → Fin p := fun i =>
    if i.val ≤ h then
      ⟨(i.val * i.val) % p, Nat.mod_lt _ hp0⟩
    else
      let y := i.val - (h + 1)
      ⟨(p + p - 1 - (y * y) % p) % p, Nat.mod_lt _ hp0⟩
  rcases fin_pigeonhole f with ⟨i, j, hij, hfeq⟩
  have hval := congrArg Fin.val hfeq
  have mod_add_cancel : ∀ u r : Nat, r < p → u < p → (u + r) % p = r → u = 0 := by
    intro u r hr hu heq
    by_cases hlt : u + r < p
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · have hsub : u + r = (u + r - p) + p := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq
      omega
  have sq_inj : ∀ a b : Nat, a ≤ h → b ≤ h → (a * a) % p = (b * b) % p → a = b := by
    intro a b ha hb hsq
    by_cases hab : a = b
    · exact hab
    · exfalso
      have hdiff_dvd : p ∣ (a + b) * (if a ≤ b then b - a else a - b) := by
        split
        · rename_i hle
          have hid : (a + b) * (b - a) + a * a = b * b := by
            have : a * a ≤ b * b := Nat.mul_le_mul hle hle
            have : (a + b) * (b - a) = b * b - a * a := by
              rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul, Nat.mul_comm a b]; omega
            omega
          rw [Nat.dvd_iff_mod_eq_zero]
          have hm : (((a + b) * (b - a)) % p + (a * a) % p) % p = (a * a) % p := by
            rw [← Nat.add_mod, hid, hsq]
          exact mod_add_cancel _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hm
        · rename_i hgt
          have hle : b ≤ a := by omega
          have hid : (a + b) * (a - b) + b * b = a * a := by
            have : b * b ≤ a * a := Nat.mul_le_mul hle hle
            have : (a + b) * (a - b) = a * a - b * b := by
              rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul, Nat.mul_comm a b]; omega
            omega
          rw [Nat.dvd_iff_mod_eq_zero]
          have hm : (((a + b) * (a - b)) % p + (b * b) % p) % p = (b * b) % p := by
            rw [← Nat.add_mod, hid, ← hsq]
          exact mod_add_cancel _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hm
      rcases Near.prime_dvd_mul hp hdiff_dvd with hsum | hsub
      · have hpos : 0 < a + b := by omega
        have hle_p : p ≤ a + b := Nat.le_of_dvd hpos hsum
        omega
      · split at hsub
        · have hpos : 0 < b - a := by omega
          have hle_p : p ≤ b - a := Nat.le_of_dvd hpos hsub
          omega
        · have hpos : 0 < a - b := by omega
          have hle_p : p ≤ a - b := Nat.le_of_dvd hpos hsub
          omega
  -- Helper: `(p + p - 1 - r) % p = (p - 1 - r)` when `r < p`
  have sub_mod : ∀ r, r < p → (p + p - 1 - r) % p = p - 1 - r := by
    intro r hr
    have heq : p + p - 1 - r = (p - 1 - r) + p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  dsimp [f] at hval
  by_cases hi : i.val ≤ h <;> by_cases hj : j.val ≤ h
  · simp only [hi, hj, ↓reduceIte] at hval
    exact absurd (Fin.ext (sq_inj i.val j.val hi hj hval)) hij
  · simp only [hi, hj, ↓reduceIte] at hval
    let y := j.val - (h + 1)
    have hr : (y * y) % p < p := Nat.mod_lt _ hp0
    rw [sub_mod _ hr] at hval
    refine ⟨i.val, y, hi, by dsimp [y]; omega, ?_⟩
    rw [Nat.add_mod, Nat.add_mod 1]
    have h1m : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
    rw [h1m, hval]
    by_cases hr0 : y * y % p = 0
    · rw [hr0, Nat.sub_zero]
      have hp1 : 1 + (p - 1) = p := by omega
      rw [hp1, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have hlt : 1 + (p - 1 - y * y % p) < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsum : 1 + (p - 1 - y * y % p) + y * y % p = p := by omega
      rw [hsum, Nat.mod_self]
  · simp only [hi, hj, ↓reduceIte] at hval
    let y := i.val - (h + 1)
    have hr : (y * y) % p < p := Nat.mod_lt _ hp0
    rw [sub_mod _ hr] at hval
    refine ⟨j.val, y, hj, by dsimp [y]; omega, ?_⟩
    rw [Nat.add_mod, Nat.add_mod 1]
    have h1m : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
    rw [h1m, ← hval]
    by_cases hr0 : y * y % p = 0
    · rw [hr0, Nat.sub_zero]
      have hp1 : 1 + (p - 1) = p := by omega
      rw [hp1, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have hlt : 1 + (p - 1 - y * y % p) < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsum : 1 + (p - 1 - y * y % p) + y * y % p = p := by omega
      rw [hsum, Nat.mod_self]
  · simp only [hi, hj, ↓reduceIte] at hval
    let yi := i.val - (h + 1)
    let yj := j.val - (h + 1)
    have hri : (yi * yi) % p < p := Nat.mod_lt _ hp0
    have hrj : (yj * yj) % p < p := Nat.mod_lt _ hp0
    rw [sub_mod _ hri, sub_mod _ hrj] at hval
    have hsq : (yi * yi) % p = (yj * yj) % p := by omega
    have heq := sq_inj yi yj (by omega) (by omega) hsq
    exact absurd (Fin.ext (by omega : i.val = j.val)) hij

/-- Divisibility by the odd common norm restricts the dot product to −p, 0 or p. -/
@[ton_law] theorem prime_spin_angle_lock (p : Int) (hp : 2 < p) (hodd : p % 2 = 1)
    (q₁ q₂ : QuatZ) (h1 : qNorm2 q₁ = p) (h2 : qNorm2 q₂ = p)
    (hcoll : p ∣ qNorm2 (qAdd q₁ q₂)) :
    q₁ = q₂ ∨ q₁ = qScale (-1) q₂ ∨ (qDot q₁ q₂ = 0 ∧ qNorm2 (qAdd q₁ q₂) = 2 * p) := by
  have hadd := Near.norm2_add q₁ q₂
  have hsub := Near.norm2_sub q₁ q₂
  rw [h1, h2] at hadd hsub
  have hsplit : qNorm2 (qAdd q₁ q₂) = 2 * p + 2 * qDot q₁ q₂ := by omega
  have hbound : -p ≤ qDot q₁ q₂ ∧ qDot q₁ q₂ ≤ p := by
    have := norm_nonneg (qAdd q₁ q₂)
    have := norm_nonneg (qSub q₁ q₂)
    omega
  have hdvd2 : p ∣ 2 * qDot q₁ q₂ := by
    rw [hsplit] at hcoll
    rcases hcoll with ⟨k, hk⟩
    exact ⟨k - 2, by grind⟩
  have hdvd : p ∣ qDot q₁ q₂ := by
    rcases hdvd2 with ⟨k, hk⟩
    have hkeven : k % 2 = 0 := by
      have hm : (p * k) % 2 = 0 := by omega
      rw [Int.mul_emod, hodd] at hm
      omega
    refine ⟨k / 2, ?_⟩
    have hk2 : 2 * (k / 2) = k := by omega
    have h2eq : 2 * qDot q₁ q₂ = 2 * (p * (k / 2)) := by grind
    omega
  rcases hdvd with ⟨m, hm⟩
  have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by
    have hlo : p * (-1) ≤ p * m := by
      have hp1 : p * (-1) = -p := by grind
      rw [hp1, ← hm]; exact hbound.1
    have hhi : p * m ≤ p * 1 := by
      have hp1 : p * 1 = p := by grind
      rw [hp1, ← hm]; exact hbound.2
    have hm_ge : -1 ≤ m := Int.le_of_mul_le_mul_left hlo (by omega)
    have hm_le : m ≤ 1 := Int.le_of_mul_le_mul_left hhi (by omega)
    omega
  rcases hm_cases with rfl | rfl | rfl
  · right; left
    have hzero : qNorm2 (qAdd q₁ q₂) = 0 := by rw [hsplit, hm]; omega
    have hq0 := norm_zero hzero
    cases q₁; cases q₂; simp only [qAdd, qScale, Quat.mk.injEq] at hq0 ⊢
    omega
  · right; right
    have hd0 : qDot q₁ q₂ = 0 := by rw [hm]; omega
    exact ⟨hd0, by rw [hsplit, hd0]; omega⟩
  · left
    have hzero : qNorm2 (qSub q₁ q₂) = 0 := by grind only
    have hq0 := norm_zero hzero
    cases q₁; cases q₂; simp only [qSub, Quat.mk.injEq] at hq0 ⊢
    omega

/-- Doubled Hurwitz coordinates are integral and have a common parity. -/
def IsHurwitz (h : QuatZ) : Prop :=
  h.w % 2 = h.x % 2 ∧ h.x % 2 = h.y % 2 ∧ h.y % 2 = h.z % 2

/-- A doubled lattice point, interpreted in the native rational spin algebra. -/
def hurwitzSpin (h : QuatZ) : Kernel.Algebra.QuatQ :=
  Kernel.Algebra.qScale (1/2) (integralSpin h)

@[ton_law] theorem hurwitz_generator :
    IsHurwitz ⟨1, 1, 1, 1⟩ ∧ hurwitzSpin ⟨1, 1, 1, 1⟩ = Kernel.Dynamics.hurwitzT := by
  exact ⟨by unfold IsHurwitz; decide, by ext <;> simp [hurwitzSpin, Kernel.Algebra.qScale, integralSpin, Kernel.Dynamics.hurwitzT]⟩

private theorem sq_mod_4_eq_parity (v : Int) : (v * v) % 4 = v % 2 := by
  have hm : (v * v) % 4 = ((v % 4) * (v % 4)) % 4 := Int.mul_emod v v 4
  rw [hm]
  have hcases : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases hcases with c | c | c | c <;> (rw [c]; omega)

@[ton_law] theorem hurwitz_norm_div_4 (h : QuatZ) (hh : IsHurwitz h) : 4 ∣ qNorm2 h := by
  unfold IsHurwitz at hh
  unfold qNorm2 qDot
  have h1 := sq_mod_4_eq_parity h.w
  have h2 := sq_mod_4_eq_parity h.x
  have h3 := sq_mod_4_eq_parity h.y
  have h4 := sq_mod_4_eq_parity h.z
  have hmod : (h.w*h.w + h.x*h.x + h.y*h.y + h.z*h.z) % 4 = 0 := by omega
  exact Int.dvd_of_emod_eq_zero hmod

/-- Rounding in the two parity cosets gives squared covering radius at most 1/2. -/
@[ton_law] theorem hurwitz_covering_radius (u : QuatZ) (D : Int) (hD : 0 < D) :
    ∃ h : QuatZ, IsHurwitz h ∧ qNorm2 (qSub (qScale 2 u) (qScale D h)) ≤ 2 * D * D := by
  have near1 : ∀ a : Int, ∃ e o : Int,
      e % 2 = 0 ∧ o % 2 = 1 ∧
      (2 * a - D * e) * (2 * a - D * e) + (2 * a - D * o) * (2 * a - D * o) ≤ D * D := by
    intro a
    let k := a / D
    let r := a % D
    have hdiv : D * k + r = a := Int.mul_ediv_add_emod a D
    have hr0 : 0 ≤ r := Int.emod_nonneg a (by omega)
    have hrD : r < D := Int.emod_lt_of_pos a hD
    by_cases hhalf : 2 * r ≤ D
    · refine ⟨2 * k, 2 * k + 1, by omega, by omega, ?_⟩
      have h1 : 2 * a - D * (2 * k) = 2 * r := by grind
      have h2 : 2 * a - D * (2 * k + 1) = 2 * r - D := by grind
      rw [h1, h2]
      have hnn : 0 ≤ 4 * r * (D - 2 * r) := Int.mul_nonneg (by omega) (by omega)
      have hid : D * D - ((2 * r) * (2 * r) + (2 * r - D) * (2 * r - D)) = 4 * r * (D - 2 * r) := by grind
      omega
    · refine ⟨2 * k + 2, 2 * k + 1, by omega, by omega, ?_⟩
      have h1 : 2 * a - D * (2 * k + 2) = 2 * r - 2 * D := by grind
      have h2 : 2 * a - D * (2 * k + 1) = 2 * r - D := by grind
      rw [h1, h2]
      have hnn : 0 ≤ 4 * (D - r) * (2 * r - D) := Int.mul_nonneg (by omega) (by omega)
      have hid : D * D - ((2 * r - 2 * D) * (2 * r - 2 * D) + (2 * r - D) * (2 * r - D))
                 = 4 * (D - r) * (2 * r - D) := by grind
      omega
  rcases near1 u.w with ⟨ew, ow, hew, how, hbw⟩
  rcases near1 u.x with ⟨ex, ox, hex, hox, hbx⟩
  rcases near1 u.y with ⟨ey, oy, hey, hoy, hby⟩
  rcases near1 u.z with ⟨ez, oz, hez, hoz, hbz⟩
  let hE : QuatZ := ⟨ew, ex, ey, ez⟩
  let hO : QuatZ := ⟨ow, ox, oy, oz⟩
  have hsum : qNorm2 (qSub (qScale 2 u) (qScale D hE)) +
              qNorm2 (qSub (qScale 2 u) (qScale D hO)) ≤ 4 * (D * D) := by
    unfold qNorm2 qDot qSub qScale hE hO
    dsimp; omega
  have h2DD : 2 * D * D = 2 * (D * D) := by grind
  by_cases hle : qNorm2 (qSub (qScale 2 u) (qScale D hE)) ≤ 2 * D * D
  · exact ⟨hE, ⟨by dsimp [hE]; omega, by dsimp [hE]; omega, by dsimp [hE]; omega⟩, hle⟩
  · exact ⟨hO, ⟨by dsimp [hO]; omega, by dsimp [hO]; omega, by dsimp [hO]; omega⟩, by omega⟩

/-- Scaled Euclidean division follows by right multiplication by the conjugate. -/
@[ton_law] theorem hurwitz_euclidean_step (a b : QuatZ) (hb : 0 < qNorm2 b) :
    ∃ h : QuatZ, IsHurwitz h ∧
      qNorm2 (qSub (qScale 2 a) (qMul h b)) ≤ 2 * qNorm2 b := by
  let D := qNorm2 b
  let u := qMul a (qConj b)
  rcases hurwitz_covering_radius u D hb with ⟨h, hh, hcov⟩
  refine ⟨h, hh, ?_⟩
  have hid : qMul (qSub (qScale 2 a) (qMul h b)) (qConj b) =
             qSub (qScale 2 u) (qScale D h) := by
    cases a; cases b; cases h
    simp only [u, D, qMul, qSub, qScale, qConj, qNorm2, qDot, Quat.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind⟩
  have hmul : D * qNorm2 (qSub (qScale 2 a) (qMul h b)) ≤ D * (2 * D) := by
    have h1 := Near.norm2_mul (qSub (qScale 2 a) (qMul h b)) (qConj b)
    have hconj : qNorm2 (qConj b) = D := by unfold D qNorm2 qDot qConj; grind
    rw [hid, hconj] at h1
    have hcomm : D * qNorm2 (qSub (qScale 2 a) (qMul h b)) =
                 qNorm2 (qSub (qScale 2 a) (qMul h b)) * D := by grind
    have h2 : D * (2 * D) = 2 * D * D := by grind
    omega
  exact Int.le_of_mul_le_mul_left hmul hb

/-- Rotation by a Hurwitz unit preserves the norm and gives integral coordinates. -/
@[ton_law] theorem hurwitz_to_int_same_norm (q2 : QuatZ) (hh : IsHurwitz q2) :
    ∃ a' : QuatZ, 4 * qNorm2 a' = qNorm2 q2 := by
  unfold IsHurwitz at hh
  by_cases heven : q2.w % 2 = 0
  · have hx : q2.x % 2 = 0 := by omega
    have hy : q2.y % 2 = 0 := by omega
    have hz : q2.z % 2 = 0 := by omega
    refine ⟨⟨q2.w / 2, q2.x / 2, q2.y / 2, q2.z / 2⟩, ?_⟩
    unfold qNorm2 qDot
    have hw2 : 2 * (q2.w / 2) = q2.w := by omega
    have hx2 : 2 * (q2.x / 2) = q2.x := by omega
    have hy2 : 2 * (q2.y / 2) = q2.y := by omega
    have hz2 : 2 * (q2.z / 2) = q2.z := by omega
    grind
  · let s (v : Int) : Int := if v % 4 = 1 then 1 else -1
    have hs_sq : ∀ v : Int, s v * s v = 1 := by intro v; dsimp [s]; split <;> decide
    have hs_mod : ∀ v : Int, v % 2 = 1 → (v - s v) % 4 = 0 := by intro v hv; dsimp [s]; split <;> omega
    have hwo : q2.w % 2 = 1 := by omega
    have hxo : q2.x % 2 = 1 := by omega
    have hyo : q2.y % 2 = 1 := by omega
    have hzo : q2.z % 2 = 1 := by omega
    let sw := s q2.w; let sx := s q2.x; let sy := s q2.y; let sz := s q2.z
    have hsw : sw * sw = 1 := hs_sq q2.w
    have hsx : sx * sx = 1 := hs_sq q2.x
    have hsy : sy * sy = 1 := hs_sq q2.y
    have hsz : sz * sz = 1 := hs_sq q2.z
    let u : QuatZ := ⟨sw, sx, sy, sz⟩
    let prod := qMul q2 (qConj u)
    have hconj_norm : qNorm2 (qConj u) = 4 := by
      simp only [u, qNorm2, qDot, qConj]; grind
    have hprod_norm : qNorm2 prod = 4 * qNorm2 q2 := by
      have h := Near.norm2_mul q2 (qConj u)
      rw [hconj_norm] at h; unfold prod; omega
    obtain ⟨tw, htw⟩ : ∃ t, q2.w = sw + 4 * t := ⟨(q2.w - sw) / 4, by have := hs_mod q2.w hwo; omega⟩
    obtain ⟨tx, htx⟩ : ∃ t, q2.x = sx + 4 * t := ⟨(q2.x - sx) / 4, by have := hs_mod q2.x hxo; omega⟩
    obtain ⟨ty, hty⟩ : ∃ t, q2.y = sy + 4 * t := ⟨(q2.y - sy) / 4, by have := hs_mod q2.y hyo; omega⟩
    obtain ⟨tz, htz⟩ : ∃ t, q2.z = sz + 4 * t := ⟨(q2.z - sz) / 4, by have := hs_mod q2.z hzo; omega⟩
    have hpw : 4 ∣ prod.w := by
      refine ⟨1 + tw * sw + tx * sx + ty * sy + tz * sz, ?_⟩
      change q2.w * sw - q2.x * (-sx) - q2.y * (-sy) - q2.z * (-sz) = _
      rw [htw, htx, hty, htz]; grind
    have hpx : 4 ∣ prod.x := by
      refine ⟨-tw * sx + tx * sw - ty * sz + tz * sy, ?_⟩
      change q2.w * (-sx) + q2.x * sw + q2.y * (-sz) - q2.z * (-sy) = _
      rw [htw, htx, hty, htz]; grind
    have hpy : 4 ∣ prod.y := by
      refine ⟨-tw * sy + tx * sz + ty * sw - tz * sx, ?_⟩
      change q2.w * (-sy) - q2.x * (-sz) + q2.y * sw + q2.z * (-sx) = _
      rw [htw, htx, hty, htz]; grind
    have hpz : 4 ∣ prod.z := by
      refine ⟨-tw * sz - tx * sy + ty * sx + tz * sw, ?_⟩
      change q2.w * (-sz) + q2.x * (-sy) - q2.y * (-sx) + q2.z * sw = _
      rw [htw, htx, hty, htz]; grind
    rcases hpw with ⟨aw, haw⟩
    rcases hpx with ⟨ax, hax⟩
    rcases hpy with ⟨ay, hay⟩
    rcases hpz with ⟨az, haz⟩
    refine ⟨⟨aw, ax, ay, az⟩, ?_⟩
    have h16 : 16 * qNorm2 ⟨aw, ax, ay, az⟩ = qNorm2 prod := by
      unfold qNorm2 qDot; rw [haw, hax, hay, haz]; grind
    omega

/-- A nearest Hurwitz point gives a smaller positive multiplier of the same prime. -/
@[ton_law] theorem hurwitz_descent_multiplier (p m : Int) (_hp : 0 < p) (hm : 1 < m) (hndvd_p : ¬ (m ∣ p))
    (a : QuatZ) (ha : qNorm2 a = m * p) :
    ∃ a' : QuatZ, ∃ m' : Int, 0 < m' ∧ m' < m ∧ qNorm2 a' = m' * p := by
  have hm0 : 0 < m := by omega
  rcases hurwitz_covering_radius a m hm0 with ⟨h, hh, hcov⟩
  rcases hurwitz_norm_div_4 h hh with ⟨H, hH⟩
  let r2 := qSub (qScale 2 a) (qScale m h)
  let m' := p - qDot a h + m * H
  have hr2_norm : qNorm2 r2 = 4 * m * m' := by
    have hsub : qNorm2 r2 = 4 * qNorm2 a - 4 * m * qDot a h + m * m * qNorm2 h := by
      unfold r2 qNorm2 qDot qSub qScale; grind
    rw [hsub, ha, hH]; unfold m'; grind
  have hm'_le : 2 * m' ≤ m := by
    have h1 : (2 * m) * (2 * m') ≤ (2 * m) * m := by
      have hl : (2 * m) * (2 * m') = 4 * m * m' := by grind
      have hr : (2 * m) * m = 2 * m * m := by grind
      rw [hl, hr, ← hr2_norm]; exact hcov
    exact Int.le_of_mul_le_mul_left h1 (by omega)
  have hm'_lt : m' < m := by omega
  have hm'_pos : 0 < m' :=
    Classical.byContradiction fun hle => by
      have h0 : m' ≤ 0 := by omega
      have hr0 : qNorm2 r2 ≤ 0 := by
        rw [hr2_norm]
        have : 0 ≤ (4 * m) * (-m') := Int.mul_nonneg (by omega) (by omega)
        have : (4 * m) * (-m') = -(4 * m * m') := by grind
        omega
      have hrnn := norm_nonneg r2
      have hrz : qNorm2 r2 = 0 := by omega
      have hrq0 := norm_zero hrz
      cases a with | mk aw ax ay az =>
      cases h with | mk hw hx hy hz =>
      simp only [r2, qSub, qScale, Quat.mk.injEq] at hrq0
      have h4a : 4 * qNorm2 ⟨aw, ax, ay, az⟩ = m * m * qNorm2 ⟨hw, hx, hy, hz⟩ := by
        unfold qNorm2 qDot; grind
      rw [ha, hH] at h4a
      have hpm : (4 * m) * p = (4 * m) * (m * H) := by grind
      have hpeq : p = m * H := Int.eq_of_mul_eq_mul_left (by omega) hpm
      exact hndvd_p ⟨H, hpeq⟩
  let q2 := qSub (qScale (2 * p) qOne) (qMul h (qConj a))
  have hmul_eq : qMul r2 (qConj a) = qScale m q2 := by
    cases a; cases h
    simp only [r2, q2, qMul, qSub, qScale, qConj, qOne, Quat.mk.injEq]
    unfold qNorm2 qDot at ha
    refine ⟨by grind, by grind, by grind, by grind⟩
  have hq2_norm : qNorm2 q2 = 4 * m' * p := by
    have h1 := Near.norm2_mul r2 (qConj a)
    have hconj : qNorm2 (qConj a) = m * p := by
      have hce : qNorm2 (qConj a) = qNorm2 a := by unfold qNorm2 qDot qConj; grind
      rw [hce, ha]
    have hscale : qNorm2 (qScale m q2) = m * m * qNorm2 q2 := by unfold qNorm2 qDot qScale; grind
    rw [hmul_eq, hscale, hr2_norm, hconj] at h1
    have h2 : (m * m) * qNorm2 q2 = (m * m) * (4 * m' * p) := by grind
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos hm0 hm0)) h2
  have hq2_hurwitz : IsHurwitz q2 := by
    unfold IsHurwitz at hh ⊢
    unfold q2 qSub qScale qOne qMul qConj; dsimp
    let r := h.w % 2
    obtain ⟨kw, hkw⟩ : ∃ k, h.w = 2 * k + r := ⟨h.w / 2, by omega⟩
    obtain ⟨kx, hkx⟩ : ∃ k, h.x = 2 * k + r := ⟨h.x / 2, by omega⟩
    obtain ⟨ky, hky⟩ : ∃ k, h.y = 2 * k + r := ⟨h.y / 2, by omega⟩
    obtain ⟨kz, hkz⟩ : ∃ k, h.z = 2 * k + r := ⟨h.z / 2, by omega⟩
    let S := r * (a.w + a.x + a.y + a.z)
    have ew : 2 * p * 1 - (h.w * a.w - h.x * -a.x - h.y * -a.y - h.z * -a.z)
            = -S + 2 * (p - kw * a.w - kx * a.x - ky * a.y - kz * a.z) := by
      rw [hkw, hkx, hky, hkz]; unfold S; grind
    have ex : 2 * p * 0 - (h.w * -a.x + h.x * a.w + h.y * -a.z - h.z * -a.y)
            = -S + 2 * (r * a.x + r * a.z + kw * a.x - kx * a.w + ky * a.z - kz * a.y) := by
      rw [hkw, hkx, hky, hkz]; unfold S; grind
    have ey : 2 * p * 0 - (h.w * -a.y - h.x * -a.z + h.y * a.w + h.z * -a.x)
            = -S + 2 * (r * a.x + r * a.y + kw * a.y - kx * a.z - ky * a.w + kz * a.x) := by
      rw [hkw, hkx, hky, hkz]; unfold S; grind
    have ez : 2 * p * 0 - (h.w * -a.z + h.x * -a.y - h.y * -a.x + h.z * a.w)
            = -S + 2 * (r * a.y + r * a.z + kw * a.z + kx * a.y - ky * a.x - kz * a.w) := by
      rw [hkw, hkx, hky, hkz]; unfold S; grind
    rw [ew, ex, ey, ez]
    exact ⟨by omega, by omega, by omega⟩
  rcases hurwitz_to_int_same_norm q2 hq2_hurwitz with ⟨a', ha'⟩
  have h4eq : 4 * qNorm2 a' = 4 * (m' * p) := by grind
  exact ⟨a', m', hm'_pos, hm'_lt, Int.eq_of_mul_eq_mul_left (by decide) h4eq⟩

/-- Descend from a bounded residue-field witness to an integral quaternion of norm p. -/
theorem descend_four_squares (p : Nat) (hp : 2 ≤ p)
    (hprime : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (x y : Nat) (hx : x ≤ p / 2) (hy : y ≤ p / 2) (hdiv : p ∣ 1 + x * x + y * y) :
    ∃ q : QuatZ, qNorm2 q = (p : Int) := by
  rcases hdiv with ⟨m, hm⟩
  have hm_pos : 0 < m := by
    cases m with
    | zero => simp at hm
    | succ _ => exact Nat.succ_pos _
  have hm_lt : m < p := by
    have hbound : 1 + x * x + y * y < p * p := by
      have hx2 : x * x ≤ (p / 2) * (p / 2) := Nat.mul_le_mul hx hx
      have hy2 : y * y ≤ (p / 2) * (p / 2) := Nat.mul_le_mul hy hy
      have h4 : 4 * ((p / 2) * (p / 2)) ≤ p * p := by
        have h2 : 2 * (p / 2) ≤ p := by omega
        have hm2 := Nat.mul_le_mul h2 h2
        have heq : (2 * (p / 2)) * (2 * (p / 2)) = 4 * ((p / 2) * (p / 2)) := by grind
        omega
      have hp2 : 4 ≤ p * p := Nat.mul_le_mul hp hp
      omega
    have hmp : m * p < p * p := by rw [Nat.mul_comm, ← hm]; exact hbound
    exact Nat.lt_of_mul_lt_mul_right hmp
  suffices h : ∀ k : Nat, 0 < k → k < p → (∃ a : QuatZ, qNorm2 a = (k : Int) * (p : Int)) →
      ∃ q : QuatZ, qNorm2 q = (p : Int) by
    apply h m hm_pos hm_lt
    refine ⟨⟨1, (x : Int), (y : Int), 0⟩, ?_⟩
    unfold qNorm2 qDot; dsimp
    have : ((1 + x * x + y * y : Nat) : Int) = ((p * m : Nat) : Int) := congrArg Int.ofNat hm
    simp only [Int.natCast_add, Int.natCast_mul] at this
    grind
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkpos hklt ⟨a, ha⟩
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨a, ?_⟩
      simpa using ha
    · have hk_gt1 : (1 : Int) < (k : Int) := by omega
      have hndvd : ¬ ((k : Int) ∣ (p : Int)) := by
        rintro ⟨t, ht⟩
        have ht_nn : 0 ≤ t := Classical.byContradiction fun hneg => by
          have : (k : Int) * t < 0 := by
            have := Int.mul_pos (show (0 : Int) < k by omega) (show 0 < -t by omega)
            have : (k : Int) * (-t) = -((k : Int) * t) := by grind
            omega
          omega
        let tn := t.toNat
        have htn : (tn : Int) = t := Int.toNat_of_nonneg ht_nn
        have hdvd_nat : k ∣ p := ⟨tn, by
          have : ((p : Nat) : Int) = ((k * tn : Nat) : Int) := by rw [Int.natCast_mul, htn]; exact ht
          exact Int.ofNat.inj this⟩
        rcases hprime k hdvd_nat with h1 | heq <;> omega
      rcases hurwitz_descent_multiplier (p : Int) (k : Int) (by omega) hk_gt1 hndvd a ha with
        ⟨a', m', hm'pos, hm'lt, ha'⟩
      let m'n := m'.toNat
      have hm'n : (m'n : Int) = m' := Int.toNat_of_nonneg (by omega)
      exact ih m'n (by omega) (by omega) (by omega) ⟨a', by rw [hm'n]; exact ha'⟩

/-- Every prime, including two, is the norm of an integral quaternion. -/
@[ton_law] theorem lagrange_prime_from_collapse (p : Nat) (hp : Near.IsPrime p) :
    ∃ q : QuatZ, qNorm2 q = (p : Int) := by
  by_cases htwo : p = 2
  · subst p; exact ⟨⟨1, 1, 0, 0⟩, rfl⟩
  · have hodd : p % 2 = 1 := by
      apply Classical.byContradiction
      intro hn
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.2 2 hd with h | h <;> omega
    obtain ⟨x, y, hx, hy, h⟩ := quat_collapse_every_odd_prime p hp hodd
    exact descend_four_squares p hp.1 hp.2 x y hx hy (Nat.dvd_of_mod_eq_zero h)

/-- Multiplicativity of the Hamilton norm extends the prime theorem to every natural number. -/
@[ton_law] theorem lagrange_four_squares (n : Nat) : ∃ q : QuatZ, qNorm2 q = (n : Int) := by
  have represent : ∀ {k : Nat}, Near.Derives Near.IsPrime k → ∃ q : QuatZ, qNorm2 q = (k : Int) := by
    intro k h
    induction h with
    | one => exact ⟨qOne, rfl⟩
    | step hp _ ih =>
      obtain ⟨a, ha⟩ := lagrange_prime_from_collapse _ hp
      obtain ⟨b, hb⟩ := ih
      exact ⟨qMul a b, by rw [Near.norm2_mul, ha, hb, Int.natCast_mul]⟩
  cases n with
  | zero => exact ⟨⟨0, 0, 0, 0⟩, rfl⟩
  | succ k => exact represent (Near.primes_complete.mpr (Nat.succ_pos k))

/-- The odd-prime solution lifts compatibly to every prime power: the
coordinates form a primitive zero in the inverse limit of the residue rings. -/
@[ton_law] theorem quat_collapse_odd_prime_tower (p : Nat) (hp : Near.IsPrime p) (hodd : p % 2 = 1) :
    ∃ (x y : Int) (w : Nat → Int), w 0 = 1 ∧ ∀ n,
      (p : Int) ∣ w n - 1 ∧
      (p : Int)^(n+1) ∣ w n*w n + x*x + y*y ∧
      (p : Int)^(n+1) ∣ w (n+1) - w n := by
  obtain ⟨x, y, _hx, _hy, hxy⟩ := quat_collapse_every_odd_prime p hp hodd
  let P : Int := p
  let a : Int := x
  let b : Int := y
  have div0 : P ∣ 1+a*a+b*b := by
    obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero hxy
    exact ⟨(z: Int), by simpa only [P, a, b, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
                            using congrArg (fun n : Nat => (n:Int)) hz⟩
  have hk : 2*((P+1)/2) = P+1 := by
    have hi : P % 2 = 1 := by dsimp only [P]; omega
    omega
  let adjust (w M : Int) := -(((w*w+a*a+b*b)/M)*((P+1)/2))
  let w : Nat → Int := fun n => Nat.rec (motive := fun _ => Int) 1
    (fun n z => z+P^(n+1)*adjust z (P^(n+1))) n
  refine ⟨a, b, w, rfl, ?_⟩
  have step (n) : w (n+1) = w n + P^(n+1) * adjust (w n) (P^(n+1)) := rfl
  have nz : P ≠ 0 := by have := hp.1; dsimp [P]; omega
  have invariant (n : Nat) : P ∣ w n - 1 ∧ P^(n+1) ∣ w n*w n+a*a+b*b := by
    induction n with
    | zero =>
      change P ∣ (1:Int)-1 ∧ P^1 ∣ 1*1+a*a+b*b
      simpa only [Int.sub_self, Int.mul_one, Int.pow_one] using And.intro (Int.dvd_zero P) div0
    | succ n ih =>
      obtain ⟨⟨h, hh⟩, ⟨q, hq⟩⟩ := ih
      let M := P^(n+1)
      have HM : M = P * P^n := by dsimp [M]; rw [Int.pow_succ, Int.mul_comm]
      have hq' : (w n*w n+a*a+b*b) / M = q := by
        rw [hq]; exact Int.mul_ediv_cancel_left _ (Int.pow_ne_zero nz)
      let t := adjust (w n) M
      have ht : t = -(q*((P+1)/2)) := by dsimp only [t, adjust]; rw [hq']
      have ws : w (n+1) = w n+M*t := step n
      constructor
      · refine ⟨h+P^n*t, ?_⟩
        rw [ws, HM]
        grind only
      · refine ⟨-(1+h+P*h)*q + P^n*(t*t), ?_⟩
        change w (n+1)*w (n+1)+a*a+b*b = P^((n+1)+1) * _
        rw [Int.pow_succ, ws]
        change (w n+M*t)*(w n+M*t)+a*a+b*b = (M*P)*_
        calc
          _ = (w n*w n+a*a+b*b) + M*(2*(w n)*t+M*(t*t)) := by grind only
          _ = M*(q+2*(w n)*t+M*(t*t)) := by rw [hq]; change M*q+_ = _; grind only
          _ = (M*P)*(-(1+h+P*h)*q + P^n*(t*t)) := by
            have he : 2*(w n)*t = -(w n*(P+1))*q := by rw [ht]; grind only
            rw [he, HM]
            grind only
  intro n
  obtain ⟨h1, h2⟩ := invariant n
  exact ⟨h1, h2, ⟨adjust (w n) (P^(n+1)), by rw [step]; grind only⟩⟩

/-- The infinite place and the finite places of the rational Hamilton algebra. -/
inductive RationalPlace where
  | infinity
  | finite (p : Nat) (hp : Near.IsPrime p)

/-- Coordinatewise divisibility on the integral quaternion lattice. -/
def dividesCoordinates (m : Int) (q : QuatZ) : Prop :=
  m ∣ q.w ∧ m ∣ q.x ∧ m ∣ q.y ∧ m ∣ q.z

/-- A finite-place zero consists of compatible primitive solutions at every
prime power. At infinity the Hamilton form is tested over ordered scalar fields. -/
def HamiltonIsotropic : RationalPlace → Prop
  | .infinity => ∃ (F : Type) (_ : Kernel.Scalar F) (q : Near.Quat F), q ≠ ⟨0, 0, 0, 0⟩ ∧ Near.qNorm2 q = 0
  | .finite p _ => ∃ q : Nat → QuatZ, ∀ n,
      ¬ dividesCoordinates p (q n) ∧
      (p : Int) ^ (n + 1) ∣ Near.qNorm2 (q n) ∧
      dividesCoordinates ((p : Int) ^ (n + 1)) (Near.qSub (q (n + 1)) (q n))

/-- The Hamilton local sign is positive precisely where the norm is isotropic. -/
noncomputable def hamiltonSymbol (v : RationalPlace) : Int :=
  open Classical in if HamiltonIsotropic v then 1 else -1

@[ton_fold] theorem hamiltonSymbol_infinity : hamiltonSymbol .infinity = -1 := by
  apply ite_eq_right
  intro ⟨F, s, ⟨w, x, y, z⟩, hne, hz⟩
  change w*w + x*x + y*y + z*z = 0 at hz
  have hw := Lean.Grind.OrderedRing.sq_nonneg (a := w)
  have hx := Lean.Grind.OrderedRing.sq_nonneg (a := x)
  have hy := Lean.Grind.OrderedRing.sq_nonneg (a := y)
  have hz' := Lean.Grind.OrderedRing.sq_nonneg (a := z)
  apply hne
  congr <;> apply Lean.Grind.Field.of_pow_eq_zero _ 2 <;> grind only

@[ton_fold] theorem hamiltonSymbol_two (hp : Near.IsPrime 2) :
    hamiltonSymbol (.finite 2 hp) = -1 := by
  apply ite_eq_right
  intro ⟨q, h⟩
  obtain ⟨prim, zero, _⟩ := h 2
  change (8 : Int) ∣ Near.qNorm2 (q 2) at zero
  obtain ⟨hw, hx, hy, hz⟩ := quat_no_collapse_mod_8 (q 2) (Int.emod_eq_zero_of_dvd zero)
  exact prim ⟨Int.dvd_of_emod_eq_zero hw, Int.dvd_of_emod_eq_zero hx,
    Int.dvd_of_emod_eq_zero hy, Int.dvd_of_emod_eq_zero hz⟩

@[ton_fold] theorem hamiltonSymbol_odd (p : Nat) (hp : Near.IsPrime p) (hodd : p % 2 = 1) :
    hamiltonSymbol (.finite p hp) = 1 := by
  apply ite_eq_left
  obtain ⟨x, y, w, _, hw⟩ := quat_collapse_odd_prime_tower p hp hodd
  refine ⟨fun n => ⟨w n, x, y, 0⟩, fun n => ?_⟩
  obtain ⟨h1, hn, hstep⟩ := hw n
  constructor
  · intro hd
    have hdw := hd.1
    change (p : Int) ∣ w n at hdw
    have hd1 : (p : Int) ∣ 1 := by
      have := Int.dvd_sub hdw h1
      rwa [show w n - (w n - 1) = 1 by omega] at this
    have := Int.le_of_dvd (by decide : (0 : Int) < 1) hd1
    have := hp.1
    omega
  · simpa only [Near.qNorm2, Near.qDot, Near.qSub, dividesCoordinates, Int.zero_mul,
      Int.add_zero, Int.sub_self, Int.dvd_zero, and_true] using And.intro hn hstep

/-- Finite-support Hilbert reciprocity for the Hamilton algebra. Any finite
collection of odd places has trivial product, while infinity and two
each contribute minus one. -/
@[ton_law] theorem hamilton_hilbert_reciprocity (two : Near.IsPrime 2)
    (places : List {p : Nat // Near.IsPrime p ∧ p % 2 = 1}) :
    hamiltonSymbol .infinity * hamiltonSymbol (.finite 2 two) *
      (places.map (fun p => hamiltonSymbol (.finite p.val p.property.1))).prod = 1 := by
  rw [hamiltonSymbol_infinity, hamiltonSymbol_two]
  induction places with
  | nil => rfl
  | cons p ps ih =>
      simpa only [List.map_cons, List.prod_cons, hamiltonSymbol_odd p.val p.property.1 p.property.2,
        Int.one_mul] using ih


end Kernel.Ledger

namespace Kernel.Ledger

open Kernel.Algebra

/-- Every Hurwitz point belongs to the integral lattice or its translate by the native generator. -/
theorem hurwitz_generator_cosets (h : QuatZ) (hh : IsHurwitz h) :
    ∃ z : QuatZ, hurwitzSpin h = integralSpin z ∨
      hurwitzSpin h = qAdd (integralSpin z) Kernel.Dynamics.hurwitzT := by
  let z : QuatZ := ⟨h.w / 2, h.x / 2, h.y / 2, h.z / 2⟩
  have coord (a : Int) (ha : a % 2 = h.w % 2) :
      (1/2 : Rat) * a = ((a / 2 : Int) : Rat) + (1/2 : Rat) * ((h.w % 2 : Int) : Rat) := by
    have he : 2 * (a / 2) + h.w % 2 = a := by omega
    have hr := congrArg (fun n : Int => (n : Rat)) he
    push_cast at hr
    grind only
  obtain ⟨hw, hx, hy⟩ := hh
  have h₁ := coord h.w rfl
  have h₂ := coord h.x hw.symm
  have h₃ := coord h.y (hw.trans hx).symm
  have h₄ := coord h.z ((hw.trans hx).trans hy).symm
  have parity : h.w % 2 = 0 ∨ h.w % 2 = 1 := by omega
  refine ⟨z, ?_⟩
  rcases parity with even | odd
  · left
    ext <;> simp only [hurwitzSpin, qScale, integralSpin, z, even] at * <;> grind only
  · right
    ext <;> simp only [hurwitzSpin, qScale, integralSpin, z, qAdd, Kernel.Dynamics.hurwitzT, odd] at * <;> grind only

/-- Each rational quaternion is an integral quaternion divided by a common positive denominator. -/
theorem integralSpin_clear_denominators (u : QuatQ) :
    ∃ D : Nat, 0 < D ∧ ∃ a : QuatZ, integralSpin a = qScale D u := by
  let D := u.w.den * u.x.den * u.y.den * u.z.den
  refine ⟨D, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos u.w.den_pos u.x.den_pos) u.y.den_pos) u.z.den_pos, ?_⟩
  have clearCoord (r : Rat) (hr : r.den ∣ D) : ∃ n : Int, (n : Rat) = D * r := by
    obtain ⟨k, hk⟩ := hr
    refine ⟨r.num * k, ?_⟩
    have hrq := r.num_divInt_den
    rw [Rat.divInt_eq_div, Rat.intCast_natCast] at hrq
    have hden : (r.den : Rat) ≠ 0 := by exact_mod_cast r.den_nz
    have hn : r * r.den = (r.num : Rat) :=
      (congrArg (fun t : Rat => t * r.den) hrq.symm).trans (Rat.div_mul_cancel hden)
    rw [hk, Rat.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast, ← hn]
    grind only
  obtain ⟨w, hw⟩ := clearCoord u.w ⟨u.x.den * u.y.den * u.z.den, by dsimp [D]; grind only⟩
  obtain ⟨x, hx⟩ := clearCoord u.x ⟨u.w.den * u.y.den * u.z.den, by dsimp [D]; grind only⟩
  obtain ⟨y, hy⟩ := clearCoord u.y ⟨u.w.den * u.x.den * u.z.den, by dsimp [D]; grind only⟩
  obtain ⟨z, hz⟩ := clearCoord u.z ⟨u.w.den * u.x.den * u.y.den, by dsimp [D]; grind only⟩
  exact ⟨⟨w,x,y,z⟩, QuatQ.ext hw hx hy hz⟩

/-- The squared covering radius of the Hurwitz lattice is at most one half in rational coordinates. -/
@[ton_law] theorem hurwitz_covering_radius_rat (u : QuatQ) :
    ∃ h : QuatZ, IsHurwitz h ∧ qNorm2 (qSub u (hurwitzSpin h)) ≤ 1 / 2 := by
  obtain ⟨D, hD, a, ha⟩ := integralSpin_clear_denominators u
  obtain ⟨h, hh, hc⟩ := hurwitz_covering_radius a D (Int.natCast_pos.mpr hD)
  refine ⟨h, hh, ?_⟩
  let e := Near.qSub (Near.qScale 2 a) (Near.qScale (D : Int) h)
  have he : integralSpin e = qScale (2 * D) (qSub u (hurwitzSpin h)) := by
    have this : integralSpin e = qSub (qScale 2 (integralSpin a)) (qScale D (integralSpin h)) := by
      ext <;> simp [e, integralSpin, Near.qSub, Near.qScale, qScale, qSub, Rat.intCast_natCast]
    rw [this, ha]
    ext <;> simp only [qScale, qSub, hurwitzSpin] <;> grind only
  have hb := Rat.intCast_le_intCast.mpr hc
  change ((Near.qNorm2 e : Int) : Rat) ≤ ((2 * (D : Int) * D : Int) : Rat) at hb
  rw [← integralSpin_norm, he, qNorm2_scale] at hb
  have hr : (0 : Rat) < D := by exact_mod_cast hD
  have h2 : 0 < 2 * (D : Rat) := Rat.mul_pos (by decide) hr
  apply Rat.le_of_mul_le_mul_left (c := (2 * D : Rat) * (2 * D))
  · push_cast at hb
    grind only
  · exact Rat.mul_pos h2 h2

/-- Right Euclidean division by a nonzero quaternion has a Hurwitz quotient and halves the squared norm. -/
@[ton_law] theorem hurwitz_euclidean_step_rat (a b : QuatQ) (hb : b ≠ qZero) :
    ∃ h : QuatZ, IsHurwitz h ∧ qNorm2 (qSub a (qMul (hurwitzSpin h) b)) ≤ qNorm2 b / 2 := by
  let u := qMul a (qScale (1 / qNorm2 b) (qConj b))
  have hu : qMul u b = a := by
    have hn : qNorm2 b ≠ 0 := fun hn => hb ((qNorm2_eq_zero_iff b).mp hn)
    rw [show u = qMul a (qScale (1 / qNorm2 b) (qConj b)) from rfl,
      qMul_assoc, qMul_scale_left, qConj_mul_self_eq_norm2, ← qScale_mul,
      Rat.div_mul_cancel hn, qScale_one, qMul_one_right]
  obtain ⟨h, hh, hc⟩ := hurwitz_covering_radius_rat u
  refine ⟨h, hh, ?_⟩
  have he : qMul (qSub u (hurwitzSpin h)) b = qSub a (qMul (hurwitzSpin h) b) := by
    rw [← hu]; ext <;> simp only [qMul, qSub] <;> grind only
  rw [← he, qNorm2_mul]
  have bound := Rat.mul_le_mul_of_nonneg_right hc (qNorm2_nonneg b)
  grind only

end Kernel.Ledger
