import FTN
import MuPNT

/-! Compatibility entry point. The theory itself lives only in FTN/FTN.lean.
The PNT consequence below is derived mathematics, retained from 093. -/

namespace N
open Finset ArithmeticFunction Real

theorem NoMonopoly {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℕ, ∀ isomorphs, Isomorphism χ isomorphs →
    X ≤ isomorphs.length →
      |(isomorphs.map (fun i => i.2.1.re)).sum| ≤ δ * (isomorphs.length : ℝ) := by
  intro δ hδ
  have spins : ∀ k : ℕ, 1 ≤ k →
      Isomorphism χ ((List.range k).map
        (fun i => (i + 1, (((moebius (i + 1) : ℤ)) : Quaternion ℝ),
          (((∑ j ∈ Finset.range (i + 1), (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ),
          χ ((i + 1 : ℕ) : ZMod q)))) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have h1 : spin 1 = 1 := by
            rw [spin_eq_moebius 1 le_rfl]; simp
        have r := Isomorphism.next (χ := χ) Isomorphism.bigbang
        simp only [List.length_nil, List.getD_nil, h1, Int.cast_one, zero_add, List.nil_append] at r
        simpa using r
      · have h := ih (by omega)
        generalize hLdef : (List.range k).map
          (fun i => (i + 1, (((moebius (i + 1) : ℤ)) : Quaternion ℝ),
            (((∑ j ∈ Finset.range (i + 1), (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ),
          χ ((i + 1 : ℕ) : ZMod q))) = L at h
        have hlen : L.length = k := by rw [← hLdef]; simp
        have hstep : (List.range (k + 1)).map
            (fun i => (i + 1, (((moebius (i + 1) : ℤ)) : Quaternion ℝ),
              (((∑ j ∈ Finset.range (i + 1), (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ),
          χ ((i + 1 : ℕ) : ZMod q)))
            = L ++ [(k + 1, (((moebius (k + 1) : ℤ)) : Quaternion ℝ),
              (((∑ j ∈ Finset.range (k + 1), (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ),
              χ ((k + 1 : ℕ) : ZMod q))] := by
          rw [← hLdef]; simp [List.range_succ]
        rw [hstep]
        have r := Isomorphism.next h
        rw [hlen] at r
        rw [spin_eq_moebius (k + 1) (by omega)] at r
        have hG : (((∑ j ∈ Finset.range k, (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ)
            = (L.getD (k - 1) (0, 0, 0, 0)).2.2.1 := by
          rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
          subst hLdef
          simp only [List.getElem_map, List.getElem_range, Nat.sub_add_cancel hkpos]
        rw [Finset.sum_range_succ, Int.cast_add, hG]
        exact r
  have det : ∀ L₁, Isomorphism χ L₁ → ∀ L₂, Isomorphism χ L₂ → L₁.length = L₂.length → L₁ = L₂ := by
    intro L₁ h₁
    induction h₁ with
    | bigbang =>
      intro L₂ h₂ hlen
      cases h₂ with
      | bigbang => rfl
      | next _ => simp at hlen
    | next before ih =>
      intro L₂ h₂ hlen
      cases h₂ with
      | bigbang => simp at hlen
      | next before₂ =>
        have h := ih _ before₂ (by simpa using hlen)
        subst h
        rfl
  have walk : ∀ k : ℕ, (((List.range k).map (fun i : ℕ => ((i + 1 : ℕ),
        (((moebius (i + 1) : ℤ)) : Quaternion ℝ),
        (((∑ j ∈ Finset.range (i + 1), (moebius (j + 1) : ℤ)) : ℤ) : Quaternion ℝ),
          χ ((i + 1 : ℕ) : ZMod q)))).map
        (fun i : ℕ × Quaternion ℝ × Quaternion ℝ × ℂ => i.2.1.re)).sum
      = ((∑ n ∈ Finset.range (k + 1), (moebius n : ℤ) : ℤ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ (n := k + 1)]
      simp
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp
    ((Asymptotics.isLittleO_iff.mp mu_pnt) (show (0:ℝ) < δ / 2 by linarith))
  refine ⟨⌈a⌉₊ + 1, fun L hL hX => ?_⟩
  have hk : 1 ≤ L.length := by omega
  have hLeq := det L hL _ (spins L.length hk) (by simp)
  rw [hLeq, walk]
  simp only [List.length_map, List.length_range]
  have hx := ha ((L.length : ℝ) + 1) (by
    have h1 := Nat.le_ceil a
    have h2 : ((⌈a⌉₊ : ℕ) : ℝ) + 1 ≤ (L.length : ℝ) := by exact_mod_cast hX
    linarith)
  have hfl : ⌊(L.length : ℝ) + 1⌋₊ = L.length + 1 := by
    rw [show (L.length : ℝ) + 1 = ((L.length + 1 : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  rw [hfl] at hx
  have hpos : (0:ℝ) ≤ (L.length : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hpos, Int.norm_eq_abs] at hx
  have hlen1 : (1:ℝ) ≤ L.length := by exact_mod_cast hk
  calc |((∑ n ∈ Finset.range (L.length + 1), (moebius n : ℤ) : ℤ) : ℝ)|
      ≤ δ / 2 * ((L.length : ℝ) + 1) := hx
    _ ≤ δ * L.length := by nlinarith

#print axioms NoMonopoly
end N
