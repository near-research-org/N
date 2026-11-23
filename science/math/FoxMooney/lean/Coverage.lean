import CoverCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace PrimeSquare.General

abbrev CoverSegment := ℕ × ℕ × Option ℕ

def tiles (start finish : ℕ) : List CoverSegment → Bool
  | [] => start == finish
  | s :: ss => (s.1 == start) && (s.1 ≤ s.2.1) && tiles (s.2.1 + 1) finish ss

theorem mem_segment_of_tiles {ss : List CoverSegment} {start finish p : ℕ}
    (ht : tiles start finish ss = true) (hlo : start ≤ p) (hhi : p < finish) :
    ∃ s ∈ ss, s.1 ≤ p ∧ p ≤ s.2.1 := by
  induction ss generalizing start with
  | nil => simp [tiles] at ht; omega
  | cons s ss ih =>
    simp only [tiles, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    by_cases hp : p ≤ s.2.1
    · exact ⟨s, by simp, by omega, hp⟩
    · obtain ⟨t, hmem, htlo, hthi⟩ := ih ht.2 (by omega)
      exact ⟨t, List.mem_cons_of_mem _ hmem, htlo, hthi⟩

def segmentValid (rows : ℕ → CoverInterval) (rowCount : ℕ) (exceptions : Finset (ℕ × ℕ))
    (q : ℕ) (s : CoverSegment) : Prop :=
  match s.2.2 with
  | none => ∀ p ∈ Finset.Icc s.1 s.2.1, p.Prime → (p, q) ∈ exceptions
  | some i =>
    if i < rowCount then
      (rows i).q = q ∧ (rows i).lower ≤ s.1 ∧ s.2.1 ≤ (rows i).upper
    else False

private def sqrtPrimeDecidable (n : ℕ) : Decidable n.Prime := by
  have he : n.Prime ↔ 2 ≤ n ∧ ∀ m ≤ Nat.sqrt n, 2 ≤ m → ¬m ∣ n := by
    constructor
    · intro h
      obtain ⟨hn, hm⟩ := Nat.prime_def_le_sqrt.mp h
      exact ⟨hn, fun m hle hm2 => hm m hm2 hle⟩
    · rintro ⟨hn, hm⟩
      apply Nat.prime_def_le_sqrt.mpr
      exact ⟨hn, fun m hm2 hle => hm m hle hm2⟩
  exact decidable_of_iff' _ he

instance (rows : ℕ → CoverInterval) (rowCount : ℕ) (exceptions : Finset (ℕ × ℕ))
    (q : ℕ) (s : CoverSegment) : Decidable (segmentValid rows rowCount exceptions q s) := by
  letI : DecidablePred Nat.Prime := sqrtPrimeDecidable
  unfold segmentValid
  split <;> infer_instance

theorem hasLabeling_of_segment {pool : ℕ → ℕ} {poolSize : ℕ}
    {rows : ℕ → CoverInterval} {rowCount : ℕ}
    {exceptions : Finset (ℕ × ℕ)} {p q : ℕ} {s : CoverSegment}
    (hprime : ∀ i : Fin poolSize, Nat.Prime (pool i.val))
    (hstrict : StrictMono (fun i : Fin poolSize => pool i.val))
    (hrows : ∀ i : Fin rowCount, (rows i.val).Valid pool poolSize)
    (hexceptions : ∀ a b, (a, b) ∈ exceptions → HasLabeling a b)
    (hvalid : segmentValid rows rowCount exceptions q s)
    (hp : p.Prime) (hlo : s.1 ≤ p) (hhi : p ≤ s.2.1) : HasLabeling p q := by
  unfold segmentValid at hvalid
  split at hvalid
  · exact hexceptions p q (hvalid p (Finset.mem_Icc.mpr ⟨hlo, hhi⟩) hp)
  · rename_i i he
    split at hvalid
    · rename_i hi
      have hc := CoverInterval.hasLabeling hprime hstrict (hrows ⟨i, hi⟩)
        (hvalid.2.1.trans hlo) (hhi.trans hvalid.2.2)
      simpa only [hvalid.1] using hc
    · exact False.elim hvalid

theorem hasLabeling_of_tiling {pool : ℕ → ℕ} {poolSize : ℕ}
    {rows : ℕ → CoverInterval} {rowCount : ℕ}
    {exceptions : Finset (ℕ × ℕ)} {p q start finish : ℕ} {ss : List CoverSegment}
    (hprime : ∀ i : Fin poolSize, Nat.Prime (pool i.val))
    (hstrict : StrictMono (fun i : Fin poolSize => pool i.val))
    (hrows : ∀ i : Fin rowCount, (rows i.val).Valid pool poolSize)
    (hexceptions : ∀ a b, (a, b) ∈ exceptions → HasLabeling a b)
    (ht : tiles start finish ss = true)
    (hs : ∀ s ∈ ss, segmentValid rows rowCount exceptions q s)
    (hp : p.Prime) (hlo : start ≤ p) (hhi : p < finish) : HasLabeling p q := by
  obtain ⟨s, hmem, hslo, hshi⟩ := mem_segment_of_tiles ht hlo hhi
  exact hasLabeling_of_segment hprime hstrict hrows hexceptions (hs s hmem) hp hslo hshi

#print axioms hasLabeling_of_tiling

end PrimeSquare.General
