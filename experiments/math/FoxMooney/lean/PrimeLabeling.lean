import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Lean.Elab.Tactic.Omega
import LabelingData

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace PrimeLabeling

theorem coprime_of_disjoint_factor_support {ι : Type*}
    (A B : Finset ι) (a b : Nat) (coordinate : Nat → ι)
    (ha : ∀ p, p.Prime → p ∣ a → coordinate p ∈ A)
    (hb : ∀ p, p.Prime → p ∣ b → coordinate p ∈ B)
    (hd : Disjoint A B) : a.Coprime b := by
  by_contra h
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact Finset.disjoint_left.mp hd (ha p hp hpa) (hb p hp hpb)

#print axioms coprime_of_disjoint_factor_support

abbrev Mask := Fin 254
abbrev Vertex := {s : Finset (Fin 8) // s.Nonempty ∧ s ≠ Finset.univ}

def decode (a : Mask) : Finset (Fin 8) :=
  Finset.univ.filter fun i => (a.val + 1).testBit i.val

theorem decode_valid : ∀ a : Mask, (decode a).Nonempty ∧ decode a ≠ Finset.univ := by
  decide +kernel

def vertex (a : Mask) : Vertex := ⟨decode a, decode_valid a⟩

theorem decode_injective : Function.Injective decode := by
  intro a b h
  have hab : a.val + 1 = b.val + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have hm := Finset.ext_iff.mp h ⟨i, hi⟩
      apply Bool.eq_iff_iff.mpr
      simpa only [decode, Finset.mem_filter, Finset.mem_univ, true_and] using hm
    · have hp : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega : 8 ≤ i)
      have ha : a.val + 1 < 2 ^ i := by omega
      have hb : b.val + 1 < 2 ^ i := by omega
      rw [Nat.testBit_eq_false_of_lt ha, Nat.testBit_eq_false_of_lt hb]
  apply Fin.ext
  omega

theorem vertex_bijective : Function.Bijective vertex := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro a b h
    exact decode_injective (congrArg Subtype.val h)
  · decide +kernel

noncomputable def vertexEquiv : Mask ≃ Vertex := Equiv.ofBijective vertex vertex_bijective

theorem disjoint_iff (a b : Mask) :
    Disjoint (decode a) (decode b) ↔ (a.val + 1) &&& (b.val + 1) = 0 := by
  constructor
  · intro hd
    apply Nat.zero_of_testBit_eq_false
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i < 8
    · have h : (⟨i, hi⟩ : Fin 8) ∈ decode a → (⟨i, hi⟩ : Fin 8) ∉ decode b :=
        fun hm => Finset.disjoint_left.mp hd hm
      apply Bool.and_eq_false_iff.mpr
      by_cases ha : (a.val + 1).testBit i = true
      · right
        apply Bool.eq_false_iff.mpr
        intro hb
        exact h (by simp [decode, ha]) (by simp [decode, hb])
      · exact Or.inl (Bool.eq_false_iff.mpr ha)
    · have hp : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega : 8 ≤ i)
      have ha : a.val + 1 < 2 ^ i := by omega
      simp [Nat.testBit_eq_false_of_lt ha]
  · intro h
    apply Finset.disjoint_left.mpr
    intro i ha hb
    have hbit := congrArg (fun k => Nat.testBit k i.val) h
    simp [decode] at ha hb
    simp [ha, hb] at hbit

def label (a : Mask) : Fin 254 :=
  ⟨(primeLabels[a.val]! - 1) % 254, Nat.mod_lt _ (by decide)⟩

theorem table_bounds : ∀ a : Mask, 1 ≤ primeLabels[a.val]! ∧ primeLabels[a.val]! ≤ 254 := by
  decide +kernel

theorem label_injective : Function.Injective label := by
  decide +kernel

theorem label_bijective : Function.Bijective label := by
  exact (Fintype.bijective_iff_injective_and_card label).mpr ⟨label_injective, rfl⟩

theorem label_coprime : ∀ a b : Mask,
    (a.val + 1) &&& (b.val + 1) = 0 → Nat.Coprime ((label a).val + 1) ((label b).val + 1) := by
  decide +kernel

noncomputable def subsetLabel (s : Vertex) : Fin 254 := label (vertexEquiv.symm s)

theorem prime_labeling_eight :
    ∃ f : Vertex → Fin 254, Function.Bijective f ∧
      ∀ a b : Vertex, Disjoint a.val b.val → Nat.Coprime ((f a).val + 1) ((f b).val + 1) := by
  refine ⟨subsetLabel, label_bijective.comp vertexEquiv.symm.bijective, ?_⟩
  intro a b hd
  have hda : decode (vertexEquiv.symm a) = a.val :=
    congrArg Subtype.val (vertexEquiv.apply_symm_apply a)
  have hdb : decode (vertexEquiv.symm b) = b.val :=
    congrArg Subtype.val (vertexEquiv.apply_symm_apply b)
  exact label_coprime _ _ ((disjoint_iff _ _).mp (by rwa [hda, hdb]))

#print axioms prime_labeling_eight

end PrimeLabeling
