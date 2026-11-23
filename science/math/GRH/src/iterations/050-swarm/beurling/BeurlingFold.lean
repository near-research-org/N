import Mathlib

/-!
# The fold in every Beurling system (050-swarm/beurling)

Glyph N1 words, with composition only: a word is a finitely supported glyph count
`w : α →₀ ℕ` (the free commutative monoid on the glyphs `α`; composition is `+`).
Nothing here mentions the chain 𝒩, sizes, or the integers.

* `fold_free`: Σ_{d ≤ w} (-1)^{level d} = [w is see-through]. This is 041's
  `directions_pair_off` for an arbitrary free commutative monoid.
* `folded_walk_free`: for any finite set S of words, the folded walk over S counts
  the see-through words in S.

With sizes (a Beurling system: each glyph gets a real size ≥ 1, a word's size is the
product), the cutoff sets S_x = {size ≤ x} give:

* `seeThrough_count`: #see-through words of size ≤ x = #words of size ≤ √x.
  So the folded walk up to x is N_B(√x) in every Beurling system.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Beurling

variable {α : Type*} [DecidableEq α]

/-- Level: the number of glyphs in a word. -/
def level (w : α →₀ ℕ) : ℕ := w.sum fun _ n => n

/-- Direction: the parity of the level, as ±1. -/
def dir (w : α →₀ ℕ) : ℤ := (-1) ^ level w

/-- See-through word: every glyph count is even (w = U U). -/
def SeeThrough (w : α →₀ ℕ) : Prop := ∀ a, Even (w a)

instance (w : α →₀ ℕ) : Decidable (SeeThrough w) := by
  unfold SeeThrough
  exact decidable_of_iff (∀ a ∈ w.support, Even (w a))
    ⟨fun h a => by
        by_cases ha : a ∈ w.support
        · exact h a ha
        · rw [Finsupp.notMem_support_iff.mp ha]; exact ⟨0, rfl⟩,
     fun h a _ => h a⟩

lemma alt_sum (n : ℕ) :
    ∑ j ∈ Icc 0 n, ((-1 : ℤ)) ^ j = if Even n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih]
    rcases Nat.even_or_odd n with h | h
    · have h' : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr (Even.add_one h)
      simp [h, h', pow_succ, h.neg_one_pow]
    · have h' : Even (n + 1) := Odd.add_one h
      have h'' : ¬ Even n := Nat.not_even_iff_odd.mpr h
      simp [h', h'', pow_succ, h.neg_one_pow]

/-- Sum over a finitely supported product of finsets of a product = product of sums. -/
lemma sum_finsupp_prod {ι : Type*} (s : Finset ι) (t : ι → Finset ℕ)
    (g : ι → ℕ → ℤ) :
    ∑ d ∈ s.finsupp t, ∏ i ∈ s, g i (d i) = ∏ i ∈ s, ∑ j ∈ t i, g i j := by
  classical
  rw [Finset.prod_sum]
  unfold Finset.finsupp
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [← Finset.prod_attach s]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finsupp.indicator_of_mem x.2]

lemma Iic_eq_finsupp (w : α →₀ ℕ) :
    Iic w = w.support.finsupp (fun i => Icc 0 (w i)) := by
  ext d
  rw [Finset.mem_Iic, Finset.mem_finsupp_iff, Finsupp.le_def]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i _ => Finset.mem_Icc.mpr ⟨Nat.zero_le _, h i⟩⟩
    rw [Finsupp.mem_support_iff] at hi ⊢
    have := h i; omega
  · rintro ⟨hs, hd⟩ i
    by_cases hi : i ∈ w.support
    · exact (Finset.mem_Icc.mp (hd i hi)).2
    · have : i ∉ d.support := fun h => hi (hs h)
      rw [Finsupp.notMem_support_iff.mp this]; exact Nat.zero_le _

lemma dir_eq_prod (w d : α →₀ ℕ) (hd : d.support ⊆ w.support) :
    dir d = ∏ i ∈ w.support, ((-1 : ℤ)) ^ (d i) := by
  unfold dir level
  rw [Finsupp.sum_of_support_subset d hd (fun _ n => n) (fun _ _ => rfl),
    Finset.prod_pow_eq_pow_sum]

/-- **The fold, in every free commutative monoid.** Directions over the sub-words of w
pair off; only a see-through word leaves one unpaired. -/
theorem fold_free (w : α →₀ ℕ) :
    ∑ d ∈ Iic w, dir d = if SeeThrough w then 1 else 0 := by
  rw [Iic_eq_finsupp]
  have : ∀ d ∈ w.support.finsupp (fun i => Icc 0 (w i)),
      dir d = ∏ i ∈ w.support, ((-1 : ℤ)) ^ (d i) := fun d hd =>
    dir_eq_prod w d (Finset.mem_finsupp_iff.mp hd).1
  rw [Finset.sum_congr rfl this, sum_finsupp_prod w.support (fun i => Icc 0 (w i))
    (fun _ j => ((-1 : ℤ)) ^ j)]
  simp only [alt_sum]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h a
    by_cases ha : a ∈ w.support
    · exact h a ha
    · rw [Finsupp.notMem_support_iff.mp ha]; exact ⟨0, rfl⟩
  · intro h a _; exact h a

/-- The folded walk over any finite set of words counts its see-through words. -/
theorem folded_walk_free (S : Finset (α →₀ ℕ)) :
    ∑ w ∈ S, ∑ d ∈ Iic w, dir d = #(S.filter SeeThrough) := by
  simp only [fold_free]
  rw [Finset.sum_boole]

/-! ## With sizes: a Beurling system -/

/-- Size of a word in a Beurling system: the product of its glyph sizes. -/
noncomputable def size (sz : α → ℝ) (w : α →₀ ℕ) : ℝ := w.prod fun a n => sz a ^ n

lemma size_nonneg (sz : α → ℝ) (hsz : ∀ a, 0 ≤ sz a) (w : α →₀ ℕ) : 0 ≤ size sz w :=
  Finset.prod_nonneg fun a _ => pow_nonneg (hsz a) _

lemma one_le_size (sz : α → ℝ) (hsz : ∀ a, 1 ≤ sz a) (w : α →₀ ℕ) : 1 ≤ size sz w := by
  unfold size Finsupp.prod
  exact Finset.prod_induction _ (fun x => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    (fun a _ => one_le_pow₀ (hsz a))

lemma size_add (sz : α → ℝ) (u v : α →₀ ℕ) : size sz (u + v) = size sz u * size sz v := by
  unfold size
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma size_two_smul (sz : α → ℝ) (U : α →₀ ℕ) : size sz (2 • U) = size sz U ^ 2 := by
  rw [two_smul, size_add, sq]

/-- Half of a see-through word. -/
noncomputable def half (w : α →₀ ℕ) : α →₀ ℕ := w.mapRange (· / 2) (by simp)

/-- **The square scale in every Beurling system.** If `S x` is the (finite) set of words
of size ≤ x, the see-through words of size ≤ x correspond to the words of size ≤ √x. -/
theorem seeThrough_count (sz : α → ℝ) (hsz : ∀ a, 1 ≤ sz a)
    (S : ℝ → Finset (α →₀ ℕ)) (hS : ∀ x w, w ∈ S x ↔ size sz w ≤ x) (x : ℝ) :
    #((S x).filter SeeThrough) = #(S (Real.sqrt x)) := by
  symm
  refine Finset.card_nbij' (fun U => 2 • U) half ?_ ?_ ?_ ?_
  · intro U hU
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, hS] at hU ⊢
    refine ⟨?_, fun a => ⟨U a, by simp [two_mul]⟩⟩
    rw [size_two_smul]
    have h1 := one_le_size sz hsz U
    have hpos : 0 < Real.sqrt x := lt_of_lt_of_le one_pos (h1.trans hU)
    have hx : 0 ≤ x := le_of_lt (Real.sqrt_pos.mp hpos)
    calc size sz U ^ 2 ≤ Real.sqrt x ^ 2 := pow_le_pow_left₀ (by linarith) hU 2
      _ = x := Real.sq_sqrt hx
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, hS] at hw ⊢
    obtain ⟨hw, hsq⟩ := hw
    have hw2 : 2 • half w = w := by
      ext a; simp only [half, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (hsq a))
    rw [← hw2, size_two_smul] at hw
    exact Real.le_sqrt_of_sq_le hw
  · intro U _
    ext a; simp [half, Finsupp.smul_apply]
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw
    ext a; simp only [half, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (hw.2 a))

/-! ## The stacking, in every Beurling system -/

/-- Class-only (squarefree) word: no glyph repeated. -/
def ClassOnly (w : α →₀ ℕ) : Prop := ∀ a, w a ≤ 1

instance (w : α →₀ ℕ) : Decidable (ClassOnly w) := by
  unfold ClassOnly
  exact decidable_of_iff (∀ a ∈ w.support, w a ≤ 1)
    ⟨fun h a => by
        by_cases ha : a ∈ w.support
        · exact h a ha
        · rw [Finsupp.notMem_support_iff.mp ha]; exact zero_le_one,
     fun h a _ => h a⟩

/-- The class of a word: erase every paired glyph. -/
noncomputable def cls (w : α →₀ ℕ) : α →₀ ℕ := w.mapRange (· % 2) (by simp)

lemma level_add (u v : α →₀ ℕ) : level (u + v) = level u + level v := by
  unfold level; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma level_two_smul (U : α →₀ ℕ) : level (2 • U) = 2 * level U := by
  rw [two_smul, level_add, two_mul]

lemma dir_add_square (c U : α →₀ ℕ) : dir (c + 2 • U) = dir c := by
  unfold dir; rw [level_add, level_two_smul, pow_add, pow_mul]; simp


lemma cls_add_half (w : α →₀ ℕ) : cls w + 2 • half w = w := by
  ext a; simp only [cls, half, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.mapRange_apply, smul_eq_mul]; omega

/-- The direction walk and the class walk up to x. -/
def walkL (S : ℝ → Finset (α →₀ ℕ)) (x : ℝ) : ℤ := ∑ w ∈ S x, dir w
def walkM (S : ℝ → Finset (α →₀ ℕ)) (x : ℝ) : ℤ :=
  ∑ w ∈ S x, if ClassOnly w then dir w else 0

/-- **Stacking in every Beurling system**: L(x) = Σ_{|U|² ≤ x} M(x / |U|²).
(046's `walk_stacks_class_walks`, with ℕ replaced by any free commutative monoid
with real sizes ≥ 1.) -/
theorem stacking (sz : α → ℝ) (hsz : ∀ a, 1 ≤ sz a)
    (S : ℝ → Finset (α →₀ ℕ)) (hS : ∀ x w, w ∈ S x ↔ size sz w ≤ x) (x : ℝ) :
    walkL S x = ∑ U ∈ S (Real.sqrt x), walkM S (x / size sz U ^ 2) := by
  unfold walkL walkM
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun p _ => p.2 + 2 • p.1) (fun w _ => ⟨half w, cls w⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, hS] at hp ⊢
    obtain ⟨hU, hc, -⟩ := hp
    have h1 := one_le_size sz hsz U
    have hU2 : 0 < size sz U ^ 2 := by positivity
    rw [size_add, size_two_smul]
    rwa [le_div_iff₀ hU2] at hc
  · intro w hw
    simp only [Finset.mem_sigma, Finset.mem_filter, hS] at hw ⊢
    have hw' := hw
    rw [← cls_add_half w, size_add, size_two_smul] at hw'
    have hc1 := one_le_size sz hsz (cls w)
    have hh1 := one_le_size sz hsz (half w)
    have hU2 : 0 < size sz (half w) ^ 2 := by positivity
    refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), ?_, ?_⟩
    · rw [le_div_iff₀ hU2]; exact hw'
    · intro a; simp only [cls, Finsupp.mapRange_apply]; omega
  · rintro ⟨U, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    have hc := hp.2.2
    simp only [Sigma.mk.injEq]
    constructor
    · ext a; simp only [half, Finsupp.mapRange_apply, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul]; have := hc a; omega
    · apply heq_of_eq
      ext a; simp only [cls, Finsupp.mapRange_apply, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul]; have := hc a; omega
  · intro w _
    exact cls_add_half w
  · rintro ⟨U, c⟩ _
    exact (dir_add_square c U).symm

end Beurling

#print axioms Beurling.fold_free
#print axioms Beurling.folded_walk_free
#print axioms Beurling.seeThrough_count
#print axioms Beurling.stacking
