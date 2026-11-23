import CoverData
import IntervalCertificates
import Coverage
import GeneralExceptions
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace PrimeSquare.General

private theorem segments_valid_2_0 : (segments_2_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_1 : (segments_2_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_2 : (segments_2_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_3 : (segments_2_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_4 : (segments_2_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_5 : (segments_2_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_6 : (segments_2_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_7 : (segments_2_7).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_8 : (segments_2_8).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_9 : (segments_2_9).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_10 : (segments_2_10).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_11 : (segments_2_11).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_12 : (segments_2_12).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_13 : (segments_2_13).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_14 : (segments_2_14).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem segments_valid_2_15 : (segments_2_15).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
  decide +kernel

private theorem coverage_2 :
    tiles 2 (finiteBound 2) (coverSegments 2) = true ∧
    ∀ s ∈ coverSegments 2, segmentValid coverRow coverRowCount exceptionalPairs 2 s := by
  have ht : tiles 2 (finiteBound 2) (coverSegments 2) = true := by decide +kernel
  have hs : (coverSegments 2).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 2 s)) = true := by
    simp only [coverSegments, segments_2, List.all_append, segments_valid_2_0, segments_valid_2_1, segments_valid_2_2, segments_valid_2_3, segments_valid_2_4, segments_valid_2_5, segments_valid_2_6, segments_valid_2_7, segments_valid_2_8, segments_valid_2_9, segments_valid_2_10, segments_valid_2_11, segments_valid_2_12, segments_valid_2_13, segments_valid_2_14, segments_valid_2_15, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_3_0 : (segments_3_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_1 : (segments_3_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_2 : (segments_3_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_3 : (segments_3_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_4 : (segments_3_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_5 : (segments_3_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_6 : (segments_3_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_7 : (segments_3_7).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_8 : (segments_3_8).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_9 : (segments_3_9).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_10 : (segments_3_10).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_11 : (segments_3_11).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_12 : (segments_3_12).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem segments_valid_3_13 : (segments_3_13).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
  decide +kernel

private theorem coverage_3 :
    tiles 2 (finiteBound 3) (coverSegments 3) = true ∧
    ∀ s ∈ coverSegments 3, segmentValid coverRow coverRowCount exceptionalPairs 3 s := by
  have ht : tiles 2 (finiteBound 3) (coverSegments 3) = true := by decide +kernel
  have hs : (coverSegments 3).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 3 s)) = true := by
    simp only [coverSegments, segments_3, List.all_append, segments_valid_3_0, segments_valid_3_1, segments_valid_3_2, segments_valid_3_3, segments_valid_3_4, segments_valid_3_5, segments_valid_3_6, segments_valid_3_7, segments_valid_3_8, segments_valid_3_9, segments_valid_3_10, segments_valid_3_11, segments_valid_3_12, segments_valid_3_13, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_5_0 : (segments_5_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_1 : (segments_5_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_2 : (segments_5_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_3 : (segments_5_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_4 : (segments_5_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_5 : (segments_5_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_6 : (segments_5_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_7 : (segments_5_7).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_8 : (segments_5_8).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_9 : (segments_5_9).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_10 : (segments_5_10).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem segments_valid_5_11 : (segments_5_11).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
  decide +kernel

private theorem coverage_5 :
    tiles 2 (finiteBound 5) (coverSegments 5) = true ∧
    ∀ s ∈ coverSegments 5, segmentValid coverRow coverRowCount exceptionalPairs 5 s := by
  have ht : tiles 2 (finiteBound 5) (coverSegments 5) = true := by decide +kernel
  have hs : (coverSegments 5).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 5 s)) = true := by
    simp only [coverSegments, segments_5, List.all_append, segments_valid_5_0, segments_valid_5_1, segments_valid_5_2, segments_valid_5_3, segments_valid_5_4, segments_valid_5_5, segments_valid_5_6, segments_valid_5_7, segments_valid_5_8, segments_valid_5_9, segments_valid_5_10, segments_valid_5_11, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_7_0 : (segments_7_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
  decide +kernel

private theorem segments_valid_7_1 : (segments_7_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
  decide +kernel

private theorem segments_valid_7_2 : (segments_7_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
  decide +kernel

private theorem segments_valid_7_3 : (segments_7_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
  decide +kernel

private theorem segments_valid_7_4 : (segments_7_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
  decide +kernel

private theorem segments_valid_7_5 : (segments_7_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
  decide +kernel

private theorem segments_valid_7_6 : (segments_7_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
  decide +kernel

private theorem segments_valid_7_7 : (segments_7_7).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
  decide +kernel

private theorem segments_valid_7_8 : (segments_7_8).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
  decide +kernel

private theorem segments_valid_7_9 : (segments_7_9).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
  decide +kernel

private theorem coverage_7 :
    tiles 2 (finiteBound 7) (coverSegments 7) = true ∧
    ∀ s ∈ coverSegments 7, segmentValid coverRow coverRowCount exceptionalPairs 7 s := by
  have ht : tiles 2 (finiteBound 7) (coverSegments 7) = true := by decide +kernel
  have hs : (coverSegments 7).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 7 s)) = true := by
    simp only [coverSegments, segments_7, List.all_append, segments_valid_7_0, segments_valid_7_1, segments_valid_7_2, segments_valid_7_3, segments_valid_7_4, segments_valid_7_5, segments_valid_7_6, segments_valid_7_7, segments_valid_7_8, segments_valid_7_9, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_11_0 : (segments_11_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 11 s)) = true := by
  decide +kernel

private theorem segments_valid_11_1 : (segments_11_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 11 s)) = true := by
  decide +kernel

private theorem segments_valid_11_2 : (segments_11_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 11 s)) = true := by
  decide +kernel

private theorem segments_valid_11_3 : (segments_11_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 11 s)) = true := by
  decide +kernel

private theorem segments_valid_11_4 : (segments_11_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 11 s)) = true := by
  decide +kernel

private theorem segments_valid_11_5 : (segments_11_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 11 s)) = true := by
  decide +kernel

private theorem segments_valid_11_6 : (segments_11_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 11 s)) = true := by
  decide +kernel

private theorem segments_valid_11_7 : (segments_11_7).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 11 s)) = true := by
  decide +kernel

private theorem coverage_11 :
    tiles 2 (finiteBound 11) (coverSegments 11) = true ∧
    ∀ s ∈ coverSegments 11, segmentValid coverRow coverRowCount exceptionalPairs 11 s := by
  have ht : tiles 2 (finiteBound 11) (coverSegments 11) = true := by decide +kernel
  have hs : (coverSegments 11).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 11 s)) = true := by
    simp only [coverSegments, segments_11, List.all_append, segments_valid_11_0, segments_valid_11_1, segments_valid_11_2, segments_valid_11_3, segments_valid_11_4, segments_valid_11_5, segments_valid_11_6, segments_valid_11_7, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_13_0 : (segments_13_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 13 s)) = true := by
  decide +kernel

private theorem segments_valid_13_1 : (segments_13_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 13 s)) = true := by
  decide +kernel

private theorem segments_valid_13_2 : (segments_13_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 13 s)) = true := by
  decide +kernel

private theorem segments_valid_13_3 : (segments_13_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 13 s)) = true := by
  decide +kernel

private theorem segments_valid_13_4 : (segments_13_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 13 s)) = true := by
  decide +kernel

private theorem segments_valid_13_5 : (segments_13_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 13 s)) = true := by
  decide +kernel

private theorem segments_valid_13_6 : (segments_13_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 13 s)) = true := by
  decide +kernel

private theorem segments_valid_13_7 : (segments_13_7).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 13 s)) = true := by
  decide +kernel

private theorem coverage_13 :
    tiles 2 (finiteBound 13) (coverSegments 13) = true ∧
    ∀ s ∈ coverSegments 13, segmentValid coverRow coverRowCount exceptionalPairs 13 s := by
  have ht : tiles 2 (finiteBound 13) (coverSegments 13) = true := by decide +kernel
  have hs : (coverSegments 13).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 13 s)) = true := by
    simp only [coverSegments, segments_13, List.all_append, segments_valid_13_0, segments_valid_13_1, segments_valid_13_2, segments_valid_13_3, segments_valid_13_4, segments_valid_13_5, segments_valid_13_6, segments_valid_13_7, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_17_0 : (segments_17_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
  decide +kernel

private theorem segments_valid_17_1 : (segments_17_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
  decide +kernel

private theorem segments_valid_17_2 : (segments_17_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
  decide +kernel

private theorem segments_valid_17_3 : (segments_17_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
  decide +kernel

private theorem segments_valid_17_4 : (segments_17_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
  decide +kernel

private theorem segments_valid_17_5 : (segments_17_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
  decide +kernel

private theorem segments_valid_17_6 : (segments_17_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
  decide +kernel

private theorem segments_valid_17_7 : (segments_17_7).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
  decide +kernel

private theorem segments_valid_17_8 : (segments_17_8).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
  decide +kernel

private theorem segments_valid_17_9 : (segments_17_9).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
  decide +kernel

private theorem coverage_17 :
    tiles 2 (finiteBound 17) (coverSegments 17) = true ∧
    ∀ s ∈ coverSegments 17, segmentValid coverRow coverRowCount exceptionalPairs 17 s := by
  have ht : tiles 2 (finiteBound 17) (coverSegments 17) = true := by decide +kernel
  have hs : (coverSegments 17).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 17 s)) = true := by
    simp only [coverSegments, segments_17, List.all_append, segments_valid_17_0, segments_valid_17_1, segments_valid_17_2, segments_valid_17_3, segments_valid_17_4, segments_valid_17_5, segments_valid_17_6, segments_valid_17_7, segments_valid_17_8, segments_valid_17_9, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_19_0 : (segments_19_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 19 s)) = true := by
  decide +kernel

private theorem segments_valid_19_1 : (segments_19_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 19 s)) = true := by
  decide +kernel

private theorem segments_valid_19_2 : (segments_19_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 19 s)) = true := by
  decide +kernel

private theorem segments_valid_19_3 : (segments_19_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 19 s)) = true := by
  decide +kernel

private theorem segments_valid_19_4 : (segments_19_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 19 s)) = true := by
  decide +kernel

private theorem segments_valid_19_5 : (segments_19_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 19 s)) = true := by
  decide +kernel

private theorem segments_valid_19_6 : (segments_19_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 19 s)) = true := by
  decide +kernel

private theorem segments_valid_19_7 : (segments_19_7).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 19 s)) = true := by
  decide +kernel

private theorem coverage_19 :
    tiles 2 (finiteBound 19) (coverSegments 19) = true ∧
    ∀ s ∈ coverSegments 19, segmentValid coverRow coverRowCount exceptionalPairs 19 s := by
  have ht : tiles 2 (finiteBound 19) (coverSegments 19) = true := by decide +kernel
  have hs : (coverSegments 19).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 19 s)) = true := by
    simp only [coverSegments, segments_19, List.all_append, segments_valid_19_0, segments_valid_19_1, segments_valid_19_2, segments_valid_19_3, segments_valid_19_4, segments_valid_19_5, segments_valid_19_6, segments_valid_19_7, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_23_0 : (segments_23_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 23 s)) = true := by
  decide +kernel

private theorem segments_valid_23_1 : (segments_23_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 23 s)) = true := by
  decide +kernel

private theorem segments_valid_23_2 : (segments_23_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 23 s)) = true := by
  decide +kernel

private theorem segments_valid_23_3 : (segments_23_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 23 s)) = true := by
  decide +kernel

private theorem segments_valid_23_4 : (segments_23_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 23 s)) = true := by
  decide +kernel

private theorem segments_valid_23_5 : (segments_23_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 23 s)) = true := by
  decide +kernel

private theorem segments_valid_23_6 : (segments_23_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 23 s)) = true := by
  decide +kernel

private theorem segments_valid_23_7 : (segments_23_7).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 23 s)) = true := by
  decide +kernel

private theorem coverage_23 :
    tiles 2 (finiteBound 23) (coverSegments 23) = true ∧
    ∀ s ∈ coverSegments 23, segmentValid coverRow coverRowCount exceptionalPairs 23 s := by
  have ht : tiles 2 (finiteBound 23) (coverSegments 23) = true := by decide +kernel
  have hs : (coverSegments 23).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 23 s)) = true := by
    simp only [coverSegments, segments_23, List.all_append, segments_valid_23_0, segments_valid_23_1, segments_valid_23_2, segments_valid_23_3, segments_valid_23_4, segments_valid_23_5, segments_valid_23_6, segments_valid_23_7, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_29_0 : (segments_29_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 29 s)) = true := by
  decide +kernel

private theorem segments_valid_29_1 : (segments_29_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 29 s)) = true := by
  decide +kernel

private theorem segments_valid_29_2 : (segments_29_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 29 s)) = true := by
  decide +kernel

private theorem segments_valid_29_3 : (segments_29_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 29 s)) = true := by
  decide +kernel

private theorem segments_valid_29_4 : (segments_29_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 29 s)) = true := by
  decide +kernel

private theorem segments_valid_29_5 : (segments_29_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 29 s)) = true := by
  decide +kernel

private theorem segments_valid_29_6 : (segments_29_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 29 s)) = true := by
  decide +kernel

private theorem segments_valid_29_7 : (segments_29_7).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 29 s)) = true := by
  decide +kernel

private theorem coverage_29 :
    tiles 2 (finiteBound 29) (coverSegments 29) = true ∧
    ∀ s ∈ coverSegments 29, segmentValid coverRow coverRowCount exceptionalPairs 29 s := by
  have ht : tiles 2 (finiteBound 29) (coverSegments 29) = true := by decide +kernel
  have hs : (coverSegments 29).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 29 s)) = true := by
    simp only [coverSegments, segments_29, List.all_append, segments_valid_29_0, segments_valid_29_1, segments_valid_29_2, segments_valid_29_3, segments_valid_29_4, segments_valid_29_5, segments_valid_29_6, segments_valid_29_7, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_31_0 : (segments_31_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 31 s)) = true := by
  decide +kernel

private theorem segments_valid_31_1 : (segments_31_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 31 s)) = true := by
  decide +kernel

private theorem segments_valid_31_2 : (segments_31_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 31 s)) = true := by
  decide +kernel

private theorem segments_valid_31_3 : (segments_31_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 31 s)) = true := by
  decide +kernel

private theorem segments_valid_31_4 : (segments_31_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 31 s)) = true := by
  decide +kernel

private theorem segments_valid_31_5 : (segments_31_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 31 s)) = true := by
  decide +kernel

private theorem segments_valid_31_6 : (segments_31_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 31 s)) = true := by
  decide +kernel

private theorem coverage_31 :
    tiles 2 (finiteBound 31) (coverSegments 31) = true ∧
    ∀ s ∈ coverSegments 31, segmentValid coverRow coverRowCount exceptionalPairs 31 s := by
  have ht : tiles 2 (finiteBound 31) (coverSegments 31) = true := by decide +kernel
  have hs : (coverSegments 31).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 31 s)) = true := by
    simp only [coverSegments, segments_31, List.all_append, segments_valid_31_0, segments_valid_31_1, segments_valid_31_2, segments_valid_31_3, segments_valid_31_4, segments_valid_31_5, segments_valid_31_6, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_37_0 : (segments_37_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 37 s)) = true := by
  decide +kernel

private theorem segments_valid_37_1 : (segments_37_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 37 s)) = true := by
  decide +kernel

private theorem segments_valid_37_2 : (segments_37_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 37 s)) = true := by
  decide +kernel

private theorem segments_valid_37_3 : (segments_37_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 37 s)) = true := by
  decide +kernel

private theorem segments_valid_37_4 : (segments_37_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 37 s)) = true := by
  decide +kernel

private theorem segments_valid_37_5 : (segments_37_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 37 s)) = true := by
  decide +kernel

private theorem segments_valid_37_6 : (segments_37_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 37 s)) = true := by
  decide +kernel

private theorem coverage_37 :
    tiles 2 (finiteBound 37) (coverSegments 37) = true ∧
    ∀ s ∈ coverSegments 37, segmentValid coverRow coverRowCount exceptionalPairs 37 s := by
  have ht : tiles 2 (finiteBound 37) (coverSegments 37) = true := by decide +kernel
  have hs : (coverSegments 37).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 37 s)) = true := by
    simp only [coverSegments, segments_37, List.all_append, segments_valid_37_0, segments_valid_37_1, segments_valid_37_2, segments_valid_37_3, segments_valid_37_4, segments_valid_37_5, segments_valid_37_6, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_41_0 : (segments_41_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 41 s)) = true := by
  decide +kernel

private theorem segments_valid_41_1 : (segments_41_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 41 s)) = true := by
  decide +kernel

private theorem segments_valid_41_2 : (segments_41_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 41 s)) = true := by
  decide +kernel

private theorem segments_valid_41_3 : (segments_41_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 41 s)) = true := by
  decide +kernel

private theorem segments_valid_41_4 : (segments_41_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 41 s)) = true := by
  decide +kernel

private theorem segments_valid_41_5 : (segments_41_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 41 s)) = true := by
  decide +kernel

private theorem segments_valid_41_6 : (segments_41_6).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 41 s)) = true := by
  decide +kernel

private theorem coverage_41 :
    tiles 2 (finiteBound 41) (coverSegments 41) = true ∧
    ∀ s ∈ coverSegments 41, segmentValid coverRow coverRowCount exceptionalPairs 41 s := by
  have ht : tiles 2 (finiteBound 41) (coverSegments 41) = true := by decide +kernel
  have hs : (coverSegments 41).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 41 s)) = true := by
    simp only [coverSegments, segments_41, List.all_append, segments_valid_41_0, segments_valid_41_1, segments_valid_41_2, segments_valid_41_3, segments_valid_41_4, segments_valid_41_5, segments_valid_41_6, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_43_0 : (segments_43_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 43 s)) = true := by
  decide +kernel

private theorem segments_valid_43_1 : (segments_43_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 43 s)) = true := by
  decide +kernel

private theorem segments_valid_43_2 : (segments_43_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 43 s)) = true := by
  decide +kernel

private theorem segments_valid_43_3 : (segments_43_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 43 s)) = true := by
  decide +kernel

private theorem segments_valid_43_4 : (segments_43_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 43 s)) = true := by
  decide +kernel

private theorem segments_valid_43_5 : (segments_43_5).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 43 s)) = true := by
  decide +kernel

private theorem coverage_43 :
    tiles 2 (finiteBound 43) (coverSegments 43) = true ∧
    ∀ s ∈ coverSegments 43, segmentValid coverRow coverRowCount exceptionalPairs 43 s := by
  have ht : tiles 2 (finiteBound 43) (coverSegments 43) = true := by decide +kernel
  have hs : (coverSegments 43).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 43 s)) = true := by
    simp only [coverSegments, segments_43, List.all_append, segments_valid_43_0, segments_valid_43_1, segments_valid_43_2, segments_valid_43_3, segments_valid_43_4, segments_valid_43_5, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_47_0 : (segments_47_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 47 s)) = true := by
  decide +kernel

private theorem segments_valid_47_1 : (segments_47_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 47 s)) = true := by
  decide +kernel

private theorem segments_valid_47_2 : (segments_47_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 47 s)) = true := by
  decide +kernel

private theorem segments_valid_47_3 : (segments_47_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 47 s)) = true := by
  decide +kernel

private theorem segments_valid_47_4 : (segments_47_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 47 s)) = true := by
  decide +kernel

private theorem coverage_47 :
    tiles 2 (finiteBound 47) (coverSegments 47) = true ∧
    ∀ s ∈ coverSegments 47, segmentValid coverRow coverRowCount exceptionalPairs 47 s := by
  have ht : tiles 2 (finiteBound 47) (coverSegments 47) = true := by decide +kernel
  have hs : (coverSegments 47).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 47 s)) = true := by
    simp only [coverSegments, segments_47, List.all_append, segments_valid_47_0, segments_valid_47_1, segments_valid_47_2, segments_valid_47_3, segments_valid_47_4, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_53_0 : (segments_53_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 53 s)) = true := by
  decide +kernel

private theorem segments_valid_53_1 : (segments_53_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 53 s)) = true := by
  decide +kernel

private theorem segments_valid_53_2 : (segments_53_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 53 s)) = true := by
  decide +kernel

private theorem segments_valid_53_3 : (segments_53_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 53 s)) = true := by
  decide +kernel

private theorem segments_valid_53_4 : (segments_53_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 53 s)) = true := by
  decide +kernel

private theorem coverage_53 :
    tiles 2 (finiteBound 53) (coverSegments 53) = true ∧
    ∀ s ∈ coverSegments 53, segmentValid coverRow coverRowCount exceptionalPairs 53 s := by
  have ht : tiles 2 (finiteBound 53) (coverSegments 53) = true := by decide +kernel
  have hs : (coverSegments 53).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 53 s)) = true := by
    simp only [coverSegments, segments_53, List.all_append, segments_valid_53_0, segments_valid_53_1, segments_valid_53_2, segments_valid_53_3, segments_valid_53_4, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_59_0 : (segments_59_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 59 s)) = true := by
  decide +kernel

private theorem segments_valid_59_1 : (segments_59_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 59 s)) = true := by
  decide +kernel

private theorem segments_valid_59_2 : (segments_59_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 59 s)) = true := by
  decide +kernel

private theorem segments_valid_59_3 : (segments_59_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 59 s)) = true := by
  decide +kernel

private theorem segments_valid_59_4 : (segments_59_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 59 s)) = true := by
  decide +kernel

private theorem coverage_59 :
    tiles 2 (finiteBound 59) (coverSegments 59) = true ∧
    ∀ s ∈ coverSegments 59, segmentValid coverRow coverRowCount exceptionalPairs 59 s := by
  have ht : tiles 2 (finiteBound 59) (coverSegments 59) = true := by decide +kernel
  have hs : (coverSegments 59).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 59 s)) = true := by
    simp only [coverSegments, segments_59, List.all_append, segments_valid_59_0, segments_valid_59_1, segments_valid_59_2, segments_valid_59_3, segments_valid_59_4, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_61_0 : (segments_61_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 61 s)) = true := by
  decide +kernel

private theorem segments_valid_61_1 : (segments_61_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 61 s)) = true := by
  decide +kernel

private theorem segments_valid_61_2 : (segments_61_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 61 s)) = true := by
  decide +kernel

private theorem segments_valid_61_3 : (segments_61_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 61 s)) = true := by
  decide +kernel

private theorem segments_valid_61_4 : (segments_61_4).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 61 s)) = true := by
  decide +kernel

private theorem coverage_61 :
    tiles 2 (finiteBound 61) (coverSegments 61) = true ∧
    ∀ s ∈ coverSegments 61, segmentValid coverRow coverRowCount exceptionalPairs 61 s := by
  have ht : tiles 2 (finiteBound 61) (coverSegments 61) = true := by decide +kernel
  have hs : (coverSegments 61).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 61 s)) = true := by
    simp only [coverSegments, segments_61, List.all_append, segments_valid_61_0, segments_valid_61_1, segments_valid_61_2, segments_valid_61_3, segments_valid_61_4, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_67_0 : (segments_67_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 67 s)) = true := by
  decide +kernel

private theorem segments_valid_67_1 : (segments_67_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 67 s)) = true := by
  decide +kernel

private theorem segments_valid_67_2 : (segments_67_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 67 s)) = true := by
  decide +kernel

private theorem segments_valid_67_3 : (segments_67_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 67 s)) = true := by
  decide +kernel

private theorem coverage_67 :
    tiles 2 (finiteBound 67) (coverSegments 67) = true ∧
    ∀ s ∈ coverSegments 67, segmentValid coverRow coverRowCount exceptionalPairs 67 s := by
  have ht : tiles 2 (finiteBound 67) (coverSegments 67) = true := by decide +kernel
  have hs : (coverSegments 67).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 67 s)) = true := by
    simp only [coverSegments, segments_67, List.all_append, segments_valid_67_0, segments_valid_67_1, segments_valid_67_2, segments_valid_67_3, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_71_0 : (segments_71_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 71 s)) = true := by
  decide +kernel

private theorem segments_valid_71_1 : (segments_71_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 71 s)) = true := by
  decide +kernel

private theorem segments_valid_71_2 : (segments_71_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 71 s)) = true := by
  decide +kernel

private theorem segments_valid_71_3 : (segments_71_3).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 71 s)) = true := by
  decide +kernel

private theorem coverage_71 :
    tiles 2 (finiteBound 71) (coverSegments 71) = true ∧
    ∀ s ∈ coverSegments 71, segmentValid coverRow coverRowCount exceptionalPairs 71 s := by
  have ht : tiles 2 (finiteBound 71) (coverSegments 71) = true := by decide +kernel
  have hs : (coverSegments 71).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 71 s)) = true := by
    simp only [coverSegments, segments_71, List.all_append, segments_valid_71_0, segments_valid_71_1, segments_valid_71_2, segments_valid_71_3, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_73_0 : (segments_73_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 73 s)) = true := by
  decide +kernel

private theorem segments_valid_73_1 : (segments_73_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 73 s)) = true := by
  decide +kernel

private theorem segments_valid_73_2 : (segments_73_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 73 s)) = true := by
  decide +kernel

private theorem coverage_73 :
    tiles 2 (finiteBound 73) (coverSegments 73) = true ∧
    ∀ s ∈ coverSegments 73, segmentValid coverRow coverRowCount exceptionalPairs 73 s := by
  have ht : tiles 2 (finiteBound 73) (coverSegments 73) = true := by decide +kernel
  have hs : (coverSegments 73).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 73 s)) = true := by
    simp only [coverSegments, segments_73, List.all_append, segments_valid_73_0, segments_valid_73_1, segments_valid_73_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_79_0 : (segments_79_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 79 s)) = true := by
  decide +kernel

private theorem segments_valid_79_1 : (segments_79_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 79 s)) = true := by
  decide +kernel

private theorem segments_valid_79_2 : (segments_79_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 79 s)) = true := by
  decide +kernel

private theorem coverage_79 :
    tiles 2 (finiteBound 79) (coverSegments 79) = true ∧
    ∀ s ∈ coverSegments 79, segmentValid coverRow coverRowCount exceptionalPairs 79 s := by
  have ht : tiles 2 (finiteBound 79) (coverSegments 79) = true := by decide +kernel
  have hs : (coverSegments 79).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 79 s)) = true := by
    simp only [coverSegments, segments_79, List.all_append, segments_valid_79_0, segments_valid_79_1, segments_valid_79_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_83_0 : (segments_83_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 83 s)) = true := by
  decide +kernel

private theorem segments_valid_83_1 : (segments_83_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 83 s)) = true := by
  decide +kernel

private theorem segments_valid_83_2 : (segments_83_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 83 s)) = true := by
  decide +kernel

private theorem coverage_83 :
    tiles 2 (finiteBound 83) (coverSegments 83) = true ∧
    ∀ s ∈ coverSegments 83, segmentValid coverRow coverRowCount exceptionalPairs 83 s := by
  have ht : tiles 2 (finiteBound 83) (coverSegments 83) = true := by decide +kernel
  have hs : (coverSegments 83).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 83 s)) = true := by
    simp only [coverSegments, segments_83, List.all_append, segments_valid_83_0, segments_valid_83_1, segments_valid_83_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_89_0 : (segments_89_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 89 s)) = true := by
  decide +kernel

private theorem segments_valid_89_1 : (segments_89_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 89 s)) = true := by
  decide +kernel

private theorem segments_valid_89_2 : (segments_89_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 89 s)) = true := by
  decide +kernel

private theorem coverage_89 :
    tiles 2 (finiteBound 89) (coverSegments 89) = true ∧
    ∀ s ∈ coverSegments 89, segmentValid coverRow coverRowCount exceptionalPairs 89 s := by
  have ht : tiles 2 (finiteBound 89) (coverSegments 89) = true := by decide +kernel
  have hs : (coverSegments 89).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 89 s)) = true := by
    simp only [coverSegments, segments_89, List.all_append, segments_valid_89_0, segments_valid_89_1, segments_valid_89_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_97_0 : (segments_97_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 97 s)) = true := by
  decide +kernel

private theorem segments_valid_97_1 : (segments_97_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 97 s)) = true := by
  decide +kernel

private theorem segments_valid_97_2 : (segments_97_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 97 s)) = true := by
  decide +kernel

private theorem coverage_97 :
    tiles 2 (finiteBound 97) (coverSegments 97) = true ∧
    ∀ s ∈ coverSegments 97, segmentValid coverRow coverRowCount exceptionalPairs 97 s := by
  have ht : tiles 2 (finiteBound 97) (coverSegments 97) = true := by decide +kernel
  have hs : (coverSegments 97).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 97 s)) = true := by
    simp only [coverSegments, segments_97, List.all_append, segments_valid_97_0, segments_valid_97_1, segments_valid_97_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_101_0 : (segments_101_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 101 s)) = true := by
  decide +kernel

private theorem segments_valid_101_1 : (segments_101_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 101 s)) = true := by
  decide +kernel

private theorem segments_valid_101_2 : (segments_101_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 101 s)) = true := by
  decide +kernel

private theorem coverage_101 :
    tiles 2 (finiteBound 101) (coverSegments 101) = true ∧
    ∀ s ∈ coverSegments 101, segmentValid coverRow coverRowCount exceptionalPairs 101 s := by
  have ht : tiles 2 (finiteBound 101) (coverSegments 101) = true := by decide +kernel
  have hs : (coverSegments 101).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 101 s)) = true := by
    simp only [coverSegments, segments_101, List.all_append, segments_valid_101_0, segments_valid_101_1, segments_valid_101_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_103_0 : (segments_103_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 103 s)) = true := by
  decide +kernel

private theorem segments_valid_103_1 : (segments_103_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 103 s)) = true := by
  decide +kernel

private theorem segments_valid_103_2 : (segments_103_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 103 s)) = true := by
  decide +kernel

private theorem coverage_103 :
    tiles 2 (finiteBound 103) (coverSegments 103) = true ∧
    ∀ s ∈ coverSegments 103, segmentValid coverRow coverRowCount exceptionalPairs 103 s := by
  have ht : tiles 2 (finiteBound 103) (coverSegments 103) = true := by decide +kernel
  have hs : (coverSegments 103).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 103 s)) = true := by
    simp only [coverSegments, segments_103, List.all_append, segments_valid_103_0, segments_valid_103_1, segments_valid_103_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_107_0 : (segments_107_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 107 s)) = true := by
  decide +kernel

private theorem segments_valid_107_1 : (segments_107_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 107 s)) = true := by
  decide +kernel

private theorem segments_valid_107_2 : (segments_107_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 107 s)) = true := by
  decide +kernel

private theorem coverage_107 :
    tiles 2 (finiteBound 107) (coverSegments 107) = true ∧
    ∀ s ∈ coverSegments 107, segmentValid coverRow coverRowCount exceptionalPairs 107 s := by
  have ht : tiles 2 (finiteBound 107) (coverSegments 107) = true := by decide +kernel
  have hs : (coverSegments 107).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 107 s)) = true := by
    simp only [coverSegments, segments_107, List.all_append, segments_valid_107_0, segments_valid_107_1, segments_valid_107_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_109_0 : (segments_109_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 109 s)) = true := by
  decide +kernel

private theorem segments_valid_109_1 : (segments_109_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 109 s)) = true := by
  decide +kernel

private theorem segments_valid_109_2 : (segments_109_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 109 s)) = true := by
  decide +kernel

private theorem coverage_109 :
    tiles 2 (finiteBound 109) (coverSegments 109) = true ∧
    ∀ s ∈ coverSegments 109, segmentValid coverRow coverRowCount exceptionalPairs 109 s := by
  have ht : tiles 2 (finiteBound 109) (coverSegments 109) = true := by decide +kernel
  have hs : (coverSegments 109).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 109 s)) = true := by
    simp only [coverSegments, segments_109, List.all_append, segments_valid_109_0, segments_valid_109_1, segments_valid_109_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_113_0 : (segments_113_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 113 s)) = true := by
  decide +kernel

private theorem segments_valid_113_1 : (segments_113_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 113 s)) = true := by
  decide +kernel

private theorem segments_valid_113_2 : (segments_113_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 113 s)) = true := by
  decide +kernel

private theorem coverage_113 :
    tiles 2 (finiteBound 113) (coverSegments 113) = true ∧
    ∀ s ∈ coverSegments 113, segmentValid coverRow coverRowCount exceptionalPairs 113 s := by
  have ht : tiles 2 (finiteBound 113) (coverSegments 113) = true := by decide +kernel
  have hs : (coverSegments 113).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 113 s)) = true := by
    simp only [coverSegments, segments_113, List.all_append, segments_valid_113_0, segments_valid_113_1, segments_valid_113_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

private theorem segments_valid_127_0 : (segments_127_0).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 127 s)) = true := by
  decide +kernel

private theorem segments_valid_127_1 : (segments_127_1).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 127 s)) = true := by
  decide +kernel

private theorem segments_valid_127_2 : (segments_127_2).all
    (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 127 s)) = true := by
  decide +kernel

private theorem coverage_127 :
    tiles 2 (finiteBound 127) (coverSegments 127) = true ∧
    ∀ s ∈ coverSegments 127, segmentValid coverRow coverRowCount exceptionalPairs 127 s := by
  have ht : tiles 2 (finiteBound 127) (coverSegments 127) = true := by decide +kernel
  have hs : (coverSegments 127).all
      (fun s => decide (segmentValid coverRow coverRowCount exceptionalPairs 127 s)) = true := by
    simp only [coverSegments, segments_127, List.all_append, segments_valid_127_0, segments_valid_127_1, segments_valid_127_2, Bool.and_true]
  refine ⟨ht, ?_⟩
  intro s hm
  exact of_decide_eq_true (List.all_eq_true.mp hs s hm)

theorem finite_coverage : ∀ q : Fin 128, q.val.Prime →
    tiles 2 (finiteBound q.val) (coverSegments q.val) = true ∧
    ∀ s ∈ coverSegments q.val, segmentValid coverRow coverRowCount exceptionalPairs q.val s := by
  intro ⟨q, hq⟩ hp
  interval_cases q <;> norm_num at hp
  · exact coverage_2
  · exact coverage_3
  · exact coverage_5
  · exact coverage_7
  · exact coverage_11
  · exact coverage_13
  · exact coverage_17
  · exact coverage_19
  · exact coverage_23
  · exact coverage_29
  · exact coverage_31
  · exact coverage_37
  · exact coverage_41
  · exact coverage_43
  · exact coverage_47
  · exact coverage_53
  · exact coverage_59
  · exact coverage_61
  · exact coverage_67
  · exact coverage_71
  · exact coverage_73
  · exact coverage_79
  · exact coverage_83
  · exact coverage_89
  · exact coverage_97
  · exact coverage_101
  · exact coverage_103
  · exact coverage_107
  · exact coverage_109
  · exact coverage_113
  · exact coverage_127

theorem hasLabeling_finite
    (hprime : ∀ i : Fin primePoolSize, Nat.Prime (primePool i.val))
    (hstrict : StrictMono (fun i : Fin primePoolSize => (primePool i.val)))
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hsmall : q < 128) (hbound : p < finiteBound q) : HasLabeling p q := by
  obtain ⟨ht, hs⟩ := finite_coverage ⟨q, hsmall⟩ hq
  exact hasLabeling_of_tiling hprime hstrict coverRows_valid
    hasLabeling_exceptional ht hs hp hp.two_le hbound

#print axioms coverRows_valid
#print axioms finite_coverage
#print axioms hasLabeling_finite

end PrimeSquare.General
