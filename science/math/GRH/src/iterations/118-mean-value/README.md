# 118: spins pointing every way — the mean-value law

## Statement

D(t) = Σ_{n∈S} a_n e^{−it log n}: each n is a spin turning at speed log n (S ⊆ ℕ≥1).

    mean_value  : (1/T) ∫₀^T |D(t)|² dt → Σ_{n∈S} |a_n|²   as T → ∞
    births_mean : for a_n = μ(n)/√n, n ≤ N, the limit is Σ_{n≤N} μ(n)²/n ≤ 1 + log N

Axioms `propext`, `Classical.choice`, `Quot.sound` only. No RH used.

## Proof (Lean, `MeanValue.lean`)

|D|² is a double sum of turning terms a_n ā_m e^{i(log m − log n)t}. Diagonal terms integrate to
T·|a_n|². Distinct births turn at distinct speeds (log is injective), so each cross term's
integral is bounded by 2/|log m − log n| whatever T is: alignments average away.

## In N's terms

"Aligned spins add in step; spins pointing every way cancel down to √N": on average over turning
time, the births' arrows up to N carry energy about log N, not the ~N they would carry aligned.

## What it does not give

This is the average over turning time. The open inequality (Weil positivity, `RH_iff_weil`) must
hold for every curve, including curves aimed at the rare heights where the births line up.
Mean-value laws yield zero-density results (where most zeros lie), not RH.

## Status

Lean-checked: the mean-value law and the births' average energy, unconditionally. RH is not proved here.
