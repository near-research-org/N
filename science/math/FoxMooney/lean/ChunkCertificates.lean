import PrimeCertificates
import Mathlib.Data.List.Pairwise

namespace PrimeSquare.Certificate

/-- The two checks traverse the list directly, without repeated indexed lookup. -/
def checkList (xs : List ℕ) : Bool :=
  xs.all primeCheck && decide (xs.IsChain (· < ·))

theorem checkList_all (xs : List ℕ) (h : checkList xs = true) :
    xs.all primeCheck = true := by
  simp only [checkList, Bool.and_eq_true] at h
  exact h.1

theorem checkList_isChain (xs : List ℕ) (h : checkList xs = true) :
    xs.IsChain (· < ·) := by
  simp only [checkList, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem checkList_primeCheck_mem (xs : List ℕ) (h : checkList xs = true)
    (n : ℕ) (hn : n ∈ xs) : primeCheck n = true :=
  List.all_eq_true.mp (checkList_all xs h) n hn

theorem checkList_prime_mem (xs : List ℕ) (h : checkList xs = true)
    (n : ℕ) (hn : n ∈ xs) : n.Prime :=
  primeCheck_sound n (checkList_primeCheck_mem xs h n hn)

theorem checkList_primeCheck_getElem (xs : List ℕ) (h : checkList xs = true)
    (i : ℕ) (hi : i < xs.length) : primeCheck xs[i] = true :=
  checkList_primeCheck_mem xs h xs[i] (List.getElem_mem hi)

theorem checkList_primeCheck_getElem! (xs : List ℕ) (h : checkList xs = true)
    (i : ℕ) (hi : i < xs.length) : primeCheck xs[i]! = true := by
  rw [getElem!_pos xs i hi]
  exact checkList_primeCheck_getElem xs h i hi

theorem checkList_prime_getElem! (xs : List ℕ) (h : checkList xs = true)
    (i : ℕ) (hi : i < xs.length) : Nat.Prime xs[i]! :=
  primeCheck_sound _ (checkList_primeCheck_getElem! xs h i hi)

theorem checkList_primes (xs : List ℕ) (h : checkList xs = true) :
    ∀ i : Fin xs.length, Nat.Prime xs[i.val] := by
  intro i
  exact primeCheck_sound _ (checkList_primeCheck_getElem xs h i.val i.isLt)

theorem checkList_strictMono (xs : List ℕ) (h : checkList xs = true) :
    StrictMono (fun i : Fin xs.length => xs[i.val]) := by
  have hp := List.pairwise_iff_getElem.mp
    (List.isChain_iff_pairwise.mp (checkList_isChain xs h))
  intro i j hij
  exact hp i.val j.val i.isLt j.isLt hij

theorem checkList_lt_getElem! (xs : List ℕ) (h : checkList xs = true)
    (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length) (hij : i < j) :
    xs[i]! < xs[j]! := by
  rw [getElem!_pos xs i hi, getElem!_pos xs j hj]
  exact checkList_strictMono xs h (show (⟨i, hi⟩ : Fin xs.length) < ⟨j, hj⟩ from hij)

theorem checkList_lt_previous (xs : List ℕ) (h : checkList xs = true)
    (i : ℕ) (hi : i < xs.length) (hpos : 0 < i) :
    xs[i - 1]! < xs[i]! :=
  checkList_lt_getElem! xs h (i - 1) i (by omega) hi (by omega)

theorem checkList_indexCheck (xs : List ℕ) (h : checkList xs = true)
    (i : ℕ) (hi : i < xs.length) :
    indexCheck (fun j => xs[j]!) i = true := by
  simp only [indexCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  refine ⟨checkList_primeCheck_getElem! xs h i hi, ?_⟩
  by_cases hi0 : i = 0
  · exact Or.inl hi0
  · exact Or.inr (checkList_lt_previous xs h i hi (by omega))

/-- Transfer a checked chunk to a function, using one separate boundary inequality. -/
theorem checkList_indexCheck_at (xs : List ℕ) (h : checkList xs = true)
    (pool : ℕ → ℕ) (offset : ℕ)
    (hlookup : ∀ j, j < xs.length → pool (offset + j) = xs[j]!)
    (hboundary : offset = 0 ∨ pool (offset - 1) < xs[0]!)
    (j : ℕ) (hj : j < xs.length) : indexCheck pool (offset + j) = true := by
  simp only [indexCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rw [hlookup j hj]
    exact checkList_primeCheck_getElem! xs h j hj
  · by_cases hj0 : j = 0
    · subst j
      have hzero : pool offset = xs[0]! := by
        simpa only [Nat.add_zero] using hlookup 0 hj
      simpa only [Nat.add_zero, hzero] using hboundary
    · right
      have hjprev : j - 1 < xs.length := by omega
      rw [show offset + j - 1 = offset + (j - 1) by omega,
        hlookup (j - 1) hjprev, hlookup j hj]
      exact checkList_lt_previous xs h j hj (by omega)

/-- Assemble the existing interval checker proposition from a sequential list certificate. -/
theorem checkChunk_of_list (pool : ℕ → ℕ) (lo : ℕ) (xs : List ℕ)
    (hlookup : ∀ j, j < xs.length → pool (lo + j) = xs[j]!)
    (hcheck : checkList xs = true)
    (hboundary : lo = 0 ∨ pool (lo - 1) < pool lo) :
    checkChunk pool lo (lo + xs.length) = true := by
  unfold checkChunk
  apply List.all_eq_true.mpr
  intro j hj
  have hjlt : j < xs.length := by
    have := List.mem_range.mp hj
    omega
  apply checkList_indexCheck_at xs hcheck pool lo hlookup ?_ j hjlt
  rcases hboundary with hlo | hb
  · exact Or.inl hlo
  · right
    have hzero : pool lo = xs[0]! := by
      simpa only [Nat.add_zero] using hlookup 0 (by omega)
    simpa only [hzero] using hb

end PrimeSquare.Certificate
