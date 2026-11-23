import Birth
import Examples

open N1

namespace N.BirthLine

noncomputable def value : Flower → ℕ
  | .center children => (children.map (fun child => Nat.nth Nat.Prime (value child - 1))).prod

theorem value_pos (f : Flower) : 0 < value f := by
  cases f with
  | center children =>
    rw [value]
    apply List.prod_pos
    intro p hp
    obtain ⟨f, _, rfl⟩ := List.mem_map.1 hp
    exact (Nat.prime_nth_prime _).pos

theorem value_placement {a b : Flower} (h : Placement a b) : value a = value b := by
  induction h with
  | refl a => rfl
  | symm h ih => exact ih.symm
  | trans h k ih ik => exact ih.trans ik
  | swap before a b after =>
    simp only [value, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    ring
  | inside before after h ih =>
    simp only [value, List.map_append, List.map_cons, List.prod_append, List.prod_cons, ih]

noncomputable def birthLine : Shape → ℕ :=
  Quotient.lift value (fun _ _ h => value_placement h)

@[simp] theorem birthLine_shape (f : Flower) : birthLine (shape f) = value f := rfl

theorem nth_rank {p : ℕ} (hp : p.Prime) :
    Nat.nth Nat.Prime (Nat.primeCounting p - 1) = p := by
  have hcount : Nat.primeCounting p = Nat.primeCounting' p + 1 := by
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp]
  rw [hcount, Nat.add_sub_cancel]
  exact Nat.nth_count hp

theorem value_matula {n : ℕ} (hn : 0 < n) : value (N.Birth.matulaFlower n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [N.Birth.matulaFlower,
      List.attach_map_val (f := fun p => N.Birth.matulaFlower (Nat.primeCounting p)), value,
      List.map_map]
    simp only [Function.comp_def]
    have hmap :
        (N.Birth.factorList n).map
          (fun p => Nat.nth Nat.Prime (value (N.Birth.matulaFlower (Nat.primeCounting p)) - 1)) =
        N.Birth.factorList n := by
      conv_rhs => rw [← List.map_id' (N.Birth.factorList n)]
      apply List.map_congr_left
      intro p hp
      have hmem : p ∈ n.primeFactorsList := by
        simpa only [N.Birth.factorList, Multiset.mem_sort, Multiset.mem_coe] using hp
      have hprime := Nat.prime_of_mem_primeFactorsList hmem
      have hpositive : 0 < Nat.primeCounting p := by
        have hnot : ¬ p ≤ 1 := by have := hprime.two_le; omega
        exact Nat.pos_of_ne_zero (fun heq => hnot (Nat.primeCounting_eq_zero_iff.1 heq))
      rw [ih _ (N.Birth.factor_child_lt hp) hpositive]
      exact nth_rank hprime
    rw [hmap]
    have hprod : (N.Birth.factorList n).prod = n.primeFactorsList.prod := by
      have hperm : (N.Birth.factorList n).Perm n.primeFactorsList := by
        rw [← Multiset.coe_eq_coe]
        simp [N.Birth.factorList]
        exact List.mergeSort_perm _ _
      exact hperm.prod_eq
    rw [hprod]
    exact Nat.prod_primeFactorsList hn.ne'

theorem value_birth {n : ℕ} (hn : 0 < n) : value (N.Birth.birthFlower n) = n := by
  rw [N.Birth.birthFlower_eq_matulaFlower]
  exact value_matula hn

theorem birthLine_birth {n : ℕ} (hn : 0 < n) :
    birthLine (shape (N.Birth.birthFlower n)) = n := value_birth hn

theorem generated_injective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : shape (N.Birth.birthFlower m) = shape (N.Birth.birthFlower n)) : m = n := by
  have hv := congrArg birthLine h
  simpa only [birthLine_birth hm, birthLine_birth hn] using hv

theorem generated_next {n : ℕ} (hn : 0 < n) :
    Claim.holds birthLine (.next (N.Birth.birthFlower n) (N.Birth.birthFlower (n + 1))) := by
  simp only [Claim.holds, birthLine_birth hn, birthLine_birth (Nat.succ_pos n)]

#print axioms value_placement
#print axioms birthLine_birth
#print axioms generated_injective
#print axioms generated_next

end N.BirthLine
