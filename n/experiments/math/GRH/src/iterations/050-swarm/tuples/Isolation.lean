import Mathlib

/-!
# Large glyphs isolate: involutions that only add or remove glyphs leave many tuples fixed

A *divisibility move* takes a word to a word it divides or that divides it: it adds
or removes glyphs and never substitutes one glyph for another. Every such move with
an odd change of level reverses direction, so these are the natural "glyph toggles".

* `prime_moves_to_one`: a glyph P with N < 2P can move (inside 1..N) only to the blank.
* `single_isolation`: any involution of 1..N made of divisibility moves fixes all but at
  most one glyph P in (N/2, N].
* `tuple_isolation`: any involution of m-tuples of words in 1..N, each of whose moves
  changes one coordinate by a divisibility move, fixes at least a^m − m·a^(m−1) tuples,
  where a = #glyphs in (N/2, N].

With a ≍ N / log N (prime number theorem, not formalized here) and m = 2k, the fixed
count a^(2k) − 2k·a^(2k−1) is far above D·N^(k+1) for every k ≥ 2. So no involution of
this kind can certify the RH power form `L(N)^(2k) ≤ D·N^(k+1)`.
-/

open Finset

/-- The glyphs (primes) P with N/2 < P ≤ N. -/
def bigGlyphs (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun P => P.Prime ∧ N < 2 * P)

theorem prime_moves_to_one {N P x : ℕ} (hP : P.Prime) (hN : N < 2 * P)
    (hx : x ∈ Icc 1 N) (hne : x ≠ P) (hmove : x ∣ P ∨ P ∣ x) : x = 1 := by
  rcases mem_Icc.mp hx with ⟨hx1, hxN⟩
  rcases hmove with h | h
  · rcases (Nat.Prime.eq_one_or_self_of_dvd hP x h) with h1 | h1
    · exact h1
    · exact absurd h1 hne
  · obtain ⟨c, rfl⟩ := h
    have hc : c ≠ 0 := by rintro rfl; simp at hx1
    have hc1 : c ≠ 1 := by rintro rfl; simp at hne
    have : 2 ≤ c := by omega
    have : P * 2 ≤ P * c := Nat.mul_le_mul_left P this
    omega

theorem single_isolation (N : ℕ) (σ : ℕ → ℕ)
    (hmaps : ∀ n ∈ Icc 1 N, σ n ∈ Icc 1 N)
    (hinv : ∀ n ∈ Icc 1 N, σ (σ n) = n)
    (hmove : ∀ n ∈ Icc 1 N, σ n ≠ n → σ n ∣ n ∨ n ∣ σ n) :
    (bigGlyphs N).card ≤ ((Icc 1 N).filter (fun n => σ n = n)).card + 1 := by
  classical
  set A := bigGlyphs N
  have hsplit : A ⊆ ((Icc 1 N).filter (fun n => σ n = n)) ∪ A.filter (fun P => σ P = 1) := by
    intro P hPA
    have hPA' := hPA
    simp only [A, bigGlyphs, mem_filter] at hPA'
    obtain ⟨hPI, hPp, hN⟩ := hPA'
    by_cases hfix : σ P = P
    · exact mem_union_left _ (mem_filter.mpr ⟨hPI, hfix⟩)
    · apply mem_union_right
      exact mem_filter.mpr ⟨hPA, prime_moves_to_one hPp hN (hmaps P hPI) hfix (hmove P hPI hfix)⟩
  have hone : (A.filter (fun P => σ P = 1)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro P hP Q hQ
    simp only [A, bigGlyphs, mem_filter] at hP hQ
    calc P = σ (σ P) := (hinv P hP.1.1).symm
      _ = σ (σ Q) := by rw [hP.2, hQ.2]
      _ = Q := hinv Q hQ.1.1
  calc A.card ≤ (((Icc 1 N).filter (fun n => σ n = n)) ∪ A.filter (fun P => σ P = 1)).card :=
        card_le_card hsplit
    _ ≤ ((Icc 1 N).filter (fun n => σ n = n)).card + (A.filter (fun P => σ P = 1)).card :=
        card_union_le _ _
    _ ≤ _ := by omega

/-- Tuples with coordinate i blank and every other coordinate a big glyph. -/
def oneBlank (N m : ℕ) (i : Fin m) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun j => if j = i then ({1} : Finset ℕ) else bigGlyphs N)

theorem card_oneBlank (N m : ℕ) (i : Fin m) :
    (oneBlank N m i).card = (bigGlyphs N).card ^ (m - 1) := by
  classical
  unfold oneBlank
  rw [Fintype.card_piFinset]
  have : (fun j : Fin m => (if j = i then ({1} : Finset ℕ) else bigGlyphs N).card)
      = fun j => if j = i then 1 else (bigGlyphs N).card := by
    funext j; split_ifs <;> simp
  rw [this, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_ne' univ i, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

theorem tuple_isolation (N m : ℕ) (σ : (Fin m → ℕ) → (Fin m → ℕ))
    (hmaps : ∀ t ∈ Fintype.piFinset (fun _ => Icc 1 N),
      σ t ∈ Fintype.piFinset (fun _ => Icc 1 N))
    (hinv : ∀ t ∈ Fintype.piFinset (fun _ => Icc 1 N), σ (σ t) = t)
    (hmove : ∀ t ∈ Fintype.piFinset (fun _ => Icc 1 N), σ t ≠ t →
      ∃ i, (∀ j, j ≠ i → σ t j = t j) ∧ (σ t i ∣ t i ∨ t i ∣ σ t i)) :
    (bigGlyphs N).card ^ m ≤
      ((Fintype.piFinset (fun _ => Icc 1 N)).filter (fun t => σ t = t)).card
        + m * (bigGlyphs N).card ^ (m - 1) := by
  classical
  set B := Fintype.piFinset (fun _ : Fin m => Icc 1 N)
  set X := Fintype.piFinset (fun _ : Fin m => bigGlyphs N)
  have hXB : X ⊆ B := by
    intro t ht
    simp only [X, B, Fintype.mem_piFinset] at ht ⊢
    intro j
    exact (mem_filter.mp (ht j)).1
  set Y := (univ : Finset (Fin m)).biUnion (oneBlank N m)
  have hY : Y.card ≤ m * (bigGlyphs N).card ^ (m - 1) := by
    calc Y.card ≤ ∑ i, (oneBlank N m i).card := card_biUnion_le
      _ = m * (bigGlyphs N).card ^ (m - 1) := by
        simp [card_oneBlank]
  -- non-fixed tuples of X land in Y
  have hland : ∀ t ∈ X.filter (fun t => σ t ≠ t), σ t ∈ Y := by
    intro t ht
    obtain ⟨htX, hne⟩ := mem_filter.mp ht
    have htB := hXB htX
    obtain ⟨i, hrest, hdiv⟩ := hmove t htB hne
    have hti : t i ∈ bigGlyphs N := (Fintype.mem_piFinset.mp htX) i
    obtain ⟨-, hPp, hN⟩ := mem_filter.mp hti
    have hσB := hmaps t htB
    have hneq : σ t i ≠ t i := by
      intro h; apply hne; funext j
      by_cases hj : j = i
      · subst hj; exact h
      · exact hrest j hj
    have h1 : σ t i = 1 :=
      prime_moves_to_one hPp hN ((Fintype.mem_piFinset.mp hσB) i) hneq hdiv
    simp only [Y, mem_biUnion, mem_univ, true_and]
    refine ⟨i, ?_⟩
    simp only [oneBlank, Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst hj; simp [h1]
    · simp only [hj, ite_false]; rw [hrest j hj]; exact (Fintype.mem_piFinset.mp htX) j
  have hinj : Set.InjOn σ ↑(X.filter (fun t => σ t ≠ t)) := by
    intro t ht u hu h
    have htB := hXB (mem_filter.mp ht).1
    have huB := hXB (mem_filter.mp hu).1
    calc t = σ (σ t) := (hinv t htB).symm
      _ = σ (σ u) := by rw [h]
      _ = u := hinv u huB
  have hmoved : (X.filter (fun t => σ t ≠ t)).card ≤ Y.card :=
    card_le_card_of_injOn σ (fun t ht => hland t ht) hinj
  have hfixed : (X.filter (fun t => σ t = t)).card ≤ (B.filter (fun t => σ t = t)).card :=
    card_le_card (filter_subset_filter _ hXB)
  have hXcard : X.card = (bigGlyphs N).card ^ m := by
    simp [X, Fintype.card_piFinset]
  have hsplit := card_filter_add_card_filter_not (s := X) (fun t => σ t = t)
  simp only [ne_eq] at hmoved
  omega

#print axioms single_isolation
#print axioms tuple_isolation
