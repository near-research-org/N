import grh.JetDivisibility

/-! Word lengths and occupied coordinates in the full signed Leibniz
expansion of a product of minor differential operators. -/
set_option autoImplicit false
namespace RH.GRH.JetDivisibility
open Kernel.Ledger

/-- Number of differentiated entries, with one chosen in each minor row. -/
def boxCount (minors : List (List Nat × List Nat)) := (minors.map fun m => m.1.length).sum

/-- Removing repeated coordinates leaves a support without multiplicity. -/
theorem support_nodup (L : List Nat) : L.eraseDups.Nodup := by
  cases L with
  | nil => exact List.nodup_nil
  | cons a L =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨fun h => by have hh := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2; simp at hh,
      support_nodup (L.filter fun b => !b == a)⟩
termination_by L.length
decreasing_by have := List.length_filter_le (fun b => !b == a) L; simp; omega

private theorem count_insert (a : Nat) (w keys : List Nat) :
    (keys.map fun i => (a::w).count i).sum = (keys.map w.count).sum + keys.count a := by
  induction keys with
  | nil => simp
  | cons i ks ih =>
    by_cases h : a=i
    · subst i; simp [ih]; omega
    · simp [List.count_cons_of_ne h,List.count_cons_of_ne (Ne.symm h),ih]; omega

private theorem counts_sum (w keys : List Nat) (nd : keys.Nodup) (included : w ⊆ keys) :
    (keys.map w.count).sum=w.length := by
  induction w with
  | nil =>
    simp only [List.count_nil,List.length_nil]; clear included nd
    induction keys with
    | nil => rfl
    | cons a keys ih => simpa using ih
  | cons a w ih =>
    rw [count_insert,ih (fun _ h => included (.tail _ h)),
      List.nodup_iff_count_of_mem.mp nd a (included (.head _))]
    rfl

theorem orders_degree (w : Word) : ((orders w).map Prod.snd).sum = w.length := by
  have cover : w ⊆ w.mergeSort.eraseDups :=
    fun _ h => List.mem_eraseDups.mpr ((List.mergeSort_perm w _).mem_iff.mpr h)
  simpa [orders,List.map_map,Function.comp_def] using
    counts_sum w w.mergeSort.eraseDups (support_nodup _) cover

private theorem minor_shape (entry : Nat → Nat → Nat) (rows cols : List Nat) (V : Nat)
    (bound : ∀ i∈rows, ∀ j∈cols, entry i j<V) (t : Int × Word) (member : t∈minorTerms entry rows cols) :
    t.2.length=rows.length ∧ ∀ i∈t.2, i<V := by
  induction rows generalizing cols t with
  | nil =>
    cases cols <;> simp [minorTerms] at member
    subst t; simp
  | cons i rows ih =>
    obtain ⟨⟨j,k⟩,jk,sub⟩ := List.mem_flatMap.mp member
    obtain ⟨⟨c,w⟩,child,rfl⟩ := List.mem_map.mp sub
    obtain ⟨deg,bounded⟩ := ih (cols.eraseIdx k)
      (fun a ha b hb => bound a (.tail _ ha) b (List.mem_of_mem_eraseIdx hb)) (c,w) child
    refine ⟨by simpa using deg,?_⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl|tail
    · exact bound i (.head _) j (List.fst_mem_of_mem_zipIdx jk)
    · exact bounded n tail

private theorem word_shape (entry : Nat → Nat → Nat) (minors : List (List Nat × List Nat)) (V : Nat)
    (bound : ∀ m∈minors, ∀ i∈m.1, ∀ j∈m.2, entry i j<V)
    (t : Int × Word) (member : t∈schurOperator entry minors) :
    t.2.length=boxCount minors ∧ ∀ i∈t.2, i<V := by
  induction minors generalizing t with
  | nil => change t∈[(1,[])] at member; obtain rfl := List.mem_singleton.mp member; simp [boxCount]
  | cons m ms ih =>
    change t∈compose (minorTerms entry m.1 m.2) (schurOperator entry ms) at member
    obtain ⟨⟨a,u⟩,hu,rest⟩ := List.mem_flatMap.mp member
    obtain ⟨⟨b,v⟩,hv,rfl⟩ := List.mem_map.mp rest
    obtain ⟨ud,ub⟩ := minor_shape entry m.1 m.2 V (bound m (.head _)) _ hu
    obtain ⟨vd,vb⟩ := ih (fun s hs => bound s (.tail _ hs)) _ hv
    refine ⟨?_,fun n h => (List.mem_append.mp h).elim (ub n) (vb n)⟩
    change (u++v).length = m.1.length+boxCount ms
    rw [List.length_append]; change u.length=m.1.length at ud; change v.length=boxCount ms at vd
    rw [ud,vd]

/-- The sum of all orders is the box count. Every word uses at most V
different coordinates, and every individual order is at most the box count. -/
theorem schur_shape (entry : Nat → Nat → Nat) (minors : List (List Nat × List Nat)) (V : Nat)
    (bounded : ∀ m∈minors, ∀ i∈m.1, ∀ j∈m.2, entry i j<V)
    (t : Int × Word) (ht : t∈schurOperator entry minors) :
    ((orders t.2).map Prod.snd).sum=boxCount minors ∧ (orders t.2).length≤V ∧
      ∀ j∈orders t.2, j.2≤boxCount minors := by
  obtain ⟨degree,bound⟩ := word_shape entry minors V bounded t ht
  refine ⟨(orders_degree _).trans degree,?_,?_⟩
  · rw [orders,List.length_map]
    have sub : t.2.mergeSort.eraseDups ⊆ List.range V :=
      fun i h => List.mem_range.mpr (bound i ((List.mergeSort_perm t.2 _).mem_iff.mp (List.mem_eraseDups.mp h)))
    simpa only [List.length_range] using (support_nodup _).length_le_of_subset sub
  · intro j hj; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact degree ▸ (List.count_le_length (a:=i) (l:=t.2))

/-- Unconditional shape estimate for the Schur jet of an integral series.
A finite bound only on the entries actually appearing in the minors suffices. -/
theorem norm_schurJet_of_boxes (p s V : Nat) (hp : Near.IsPrime p) (entry : Nat → Nat → Nat)
    (minors : List (List Nat × List Nat)) (series : List (Nat × Nat) → Int)
    (bounded : ∀ m∈minors, ∀ i∈m.1, ∀ j∈m.2, entry i j<V) (size : boxCount minors<p^s) :
    primeNorm p ((jet (schurOperator entry minors) series : Int) : Rat) ≤
      ((p:Rat)^(boxCount minors/(p-1)-V*s))⁻¹ := by
  apply norm_schurJet_of_degree p s _ V hp
  intro t ht
  obtain ⟨d,v,h⟩ := schur_shape entry minors V bounded t ht
  exact ⟨d,v,fun j hj => Nat.lt_of_le_of_lt (h j hj) size⟩

#print axioms norm_schurJet_of_boxes
end RH.GRH.JetDivisibility
