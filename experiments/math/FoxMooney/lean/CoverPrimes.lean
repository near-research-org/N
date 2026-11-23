import CoverData
import ChunkCertificates
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace PrimeSquare.General

open PrimeSquare.Certificate

theorem primePool_size : primePoolSize = 60792 := by rfl

private theorem chunk_0 : checkList (primeChunk 0) = true := by
  decide +kernel

private theorem chunk_1 : checkList (primeChunk 1) = true := by
  decide +kernel

private theorem chunk_2 : checkList (primeChunk 2) = true := by
  decide +kernel

private theorem chunk_3 : checkList (primeChunk 3) = true := by
  decide +kernel

private theorem chunk_4 : checkList (primeChunk 4) = true := by
  decide +kernel

private theorem chunk_5 : checkList (primeChunk 5) = true := by
  decide +kernel

private theorem chunk_6 : checkList (primeChunk 6) = true := by
  decide +kernel

private theorem chunk_7 : checkList (primeChunk 7) = true := by
  decide +kernel

private theorem chunk_8 : checkList (primeChunk 8) = true := by
  decide +kernel

private theorem chunk_9 : checkList (primeChunk 9) = true := by
  decide +kernel

private theorem chunk_10 : checkList (primeChunk 10) = true := by
  decide +kernel

private theorem chunk_11 : checkList (primeChunk 11) = true := by
  decide +kernel

private theorem chunk_12 : checkList (primeChunk 12) = true := by
  decide +kernel

private theorem chunk_13 : checkList (primeChunk 13) = true := by
  decide +kernel

private theorem chunk_14 : checkList (primeChunk 14) = true := by
  decide +kernel

private theorem chunk_15 : checkList (primeChunk 15) = true := by
  decide +kernel

private theorem chunk_16 : checkList (primeChunk 16) = true := by
  decide +kernel

private theorem chunk_17 : checkList (primeChunk 17) = true := by
  decide +kernel

private theorem chunk_18 : checkList (primeChunk 18) = true := by
  decide +kernel

private theorem chunk_19 : checkList (primeChunk 19) = true := by
  decide +kernel

private theorem chunk_20 : checkList (primeChunk 20) = true := by
  decide +kernel

private theorem chunk_21 : checkList (primeChunk 21) = true := by
  decide +kernel

private theorem chunk_22 : checkList (primeChunk 22) = true := by
  decide +kernel

private theorem chunk_23 : checkList (primeChunk 23) = true := by
  decide +kernel

private theorem chunk_24 : checkList (primeChunk 24) = true := by
  decide +kernel

private theorem chunk_25 : checkList (primeChunk 25) = true := by
  decide +kernel

private theorem chunk_26 : checkList (primeChunk 26) = true := by
  decide +kernel

private theorem chunk_27 : checkList (primeChunk 27) = true := by
  decide +kernel

private theorem chunk_28 : checkList (primeChunk 28) = true := by
  decide +kernel

private theorem chunk_29 : checkList (primeChunk 29) = true := by
  decide +kernel

private theorem chunk_30 : checkList (primeChunk 30) = true := by
  decide +kernel

private theorem chunk_31 : checkList (primeChunk 31) = true := by
  decide +kernel

private theorem chunk_32 : checkList (primeChunk 32) = true := by
  decide +kernel

private theorem chunk_33 : checkList (primeChunk 33) = true := by
  decide +kernel

private theorem chunk_34 : checkList (primeChunk 34) = true := by
  decide +kernel

private theorem chunk_35 : checkList (primeChunk 35) = true := by
  decide +kernel

private theorem chunk_36 : checkList (primeChunk 36) = true := by
  decide +kernel

private theorem chunk_37 : checkList (primeChunk 37) = true := by
  decide +kernel

private theorem chunk_38 : checkList (primeChunk 38) = true := by
  decide +kernel

private theorem chunk_39 : checkList (primeChunk 39) = true := by
  decide +kernel

private theorem chunk_40 : checkList (primeChunk 40) = true := by
  decide +kernel

private theorem chunk_41 : checkList (primeChunk 41) = true := by
  decide +kernel

private theorem chunk_42 : checkList (primeChunk 42) = true := by
  decide +kernel

private theorem chunk_43 : checkList (primeChunk 43) = true := by
  decide +kernel

private theorem chunk_44 : checkList (primeChunk 44) = true := by
  decide +kernel

private theorem chunk_45 : checkList (primeChunk 45) = true := by
  decide +kernel

private theorem chunk_46 : checkList (primeChunk 46) = true := by
  decide +kernel

private theorem chunk_47 : checkList (primeChunk 47) = true := by
  decide +kernel

private theorem chunk_48 : checkList (primeChunk 48) = true := by
  decide +kernel

private theorem chunk_49 : checkList (primeChunk 49) = true := by
  decide +kernel

private theorem chunk_50 : checkList (primeChunk 50) = true := by
  decide +kernel

private theorem chunk_51 : checkList (primeChunk 51) = true := by
  decide +kernel

private theorem chunk_52 : checkList (primeChunk 52) = true := by
  decide +kernel

private theorem chunk_53 : checkList (primeChunk 53) = true := by
  decide +kernel

private theorem chunk_54 : checkList (primeChunk 54) = true := by
  decide +kernel

private theorem chunk_55 : checkList (primeChunk 55) = true := by
  decide +kernel

private theorem chunk_56 : checkList (primeChunk 56) = true := by
  decide +kernel

private theorem chunk_57 : checkList (primeChunk 57) = true := by
  decide +kernel

private theorem chunk_58 : checkList (primeChunk 58) = true := by
  decide +kernel

private theorem chunk_59 : checkList (primeChunk 59) = true := by
  decide +kernel

private theorem chunk_60 : checkList (primeChunk 60) = true := by
  decide +kernel

private theorem chunks_good (c : Fin 61) : checkList (primeChunk c.val) = true := by
  obtain ⟨c, hc⟩ := c
  interval_cases c
  · exact chunk_0
  · exact chunk_1
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28
  · exact chunk_29
  · exact chunk_30
  · exact chunk_31
  · exact chunk_32
  · exact chunk_33
  · exact chunk_34
  · exact chunk_35
  · exact chunk_36
  · exact chunk_37
  · exact chunk_38
  · exact chunk_39
  · exact chunk_40
  · exact chunk_41
  · exact chunk_42
  · exact chunk_43
  · exact chunk_44
  · exact chunk_45
  · exact chunk_46
  · exact chunk_47
  · exact chunk_48
  · exact chunk_49
  · exact chunk_50
  · exact chunk_51
  · exact chunk_52
  · exact chunk_53
  · exact chunk_54
  · exact chunk_55
  · exact chunk_56
  · exact chunk_57
  · exact chunk_58
  · exact chunk_59
  · exact chunk_60

private theorem chunk_lengths : ∀ c : Fin 61,
    (primeChunk c.val).length = min 1000 (60792 - c.val * 1000) := by
  decide +kernel

private theorem chunk_boundaries : ∀ c : Fin 61,
    c.val = 0 ∨ primePool (c.val * 1000 - 1) < primePool (c.val * 1000) := by
  decide +kernel

private theorem chunks_checked (c : Fin 61) :
    checkChunk primePool (c.val * 1000) (min ((c.val + 1) * 1000) 60792) = true := by
  have hlen := chunk_lengths c
  have hc := c.isLt
  have hsmall : (primeChunk c.val).length ≤ 1000 := by omega
  have hfinish : c.val * 1000 + (primeChunk c.val).length =
      min ((c.val + 1) * 1000) 60792 := by omega
  rw [← hfinish]
  apply checkChunk_of_list primePool (c.val * 1000) (primeChunk c.val)
  · intro j hj
    have hd : (c.val * 1000 + j) / 1000 = c.val := by omega
    have hm : (c.val * 1000 + j) % 1000 = j := by omega
    simp only [primePool, hd, hm]
  · exact chunks_good c
  · rcases chunk_boundaries c with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h

private theorem pool_checked (i : Fin primePoolSize) : indexCheck primePool i.val = true := by
  have hi : i.val < 60792 := by simpa only [primePool_size] using i.isLt
  let c : Fin 61 := ⟨i.val / 1000, by omega⟩
  exact checkChunk_index primePool (c.val * 1000) (min ((c.val + 1) * 1000) 60792)
    i.val (chunks_checked c) (by dsimp [c]; omega) (by dsimp [c]; omega)

theorem primePool_all : ∀ i : Fin primePoolSize, Nat.Prime (primePool i.val) :=
  pool_primes_of_check primePool primePoolSize pool_checked

theorem primePool_strictMono : StrictMono (fun i : Fin primePoolSize => (primePool i.val)) :=
  pool_strictMono_of_check primePool primePoolSize pool_checked

#print axioms primePool_all
#print axioms primePool_strictMono

end PrimeSquare.General
