# 121: prime clocks return near home with positive frequency (Kronecker density)

## Statement

Each prime p is a clock turning at speed log p; its hand at time τ is e^{−iτ log p}.
For a finite set P of primes, every η > 0 and every target phase vector θ:

    prime_clocks_return : ∃ c > 0, ∀ᶠ T, c·T ≤ vol{τ ∈ [0,T] : ∀ p ∈ P, |e^{−iτ log p} − 1| < η}
    prime_clocks_reach  : ∃ c > 0, ∀ᶠ T, c·T ≤ vol{τ ∈ [0,T] : ∀ p ∈ P, |e^{−iτ log p} − e^{iθ_p}| < η}

Both follow from the general form for any speeds that are independent over ℕ:

    kronecker : (∀ m m' : ι → ℕ, Σ m_i ω_i = Σ m'_i ω_i → m = m') →
                ∃ c > 0, ∀ᶠ T, c·T ≤ vol{τ ∈ [0,T] : ∀ i, |e^{−iτω_i} − e^{iθ_i}| < η}

Lean statements in `Kronecker.lean` (namespace `N.Kronecker`). `prime_clocks_return` is
exactly the requested statement. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## Proof (Lean, `Kronecker.lean`)

1. **Independent speeds** (`log_primes_indep`). Σ m_p log p = log Π p^{m_p}, and unique
   factorization (`Nat.factorization`) recovers m from Π p^{m_p}.
2. **Kernel.** D(τ) = Π_p ((1 + e^{−iθ_p} e^{−iτ log p})/2)^N. On the unit circle
   |(1+z)/2|² = 1 − |z−1|²/4 (parallelogram law), so |D|² ≤ 1 everywhere, and
   |D|² ≤ (1 − η²/4)^N whenever some clock is η-far from its target. No sines and no reduction
   mod 2π are needed.
3. **Mean value.** By the binomial theorem, D is an exponential sum over m ∈ {0..N}^P with
   speeds Σ m_p log p, and these speeds are distinct by step 1. The mean-value law of 118,
   generalized here to any distinct speeds (`mean_value_gen`), gives
   (1/T)∫₀^T |D|² → (Σ_k (C(N,k)/2^N)²)^{|P|} ≥ (N+1)^{−|P|} (Cauchy–Schwarz).
4. **Comparison.** Choose N with (1−η²/4)^N (N+1)^{|P|} < 1/2. Since |D|² ≤ 1_G + (1−η²/4)^N,
   for large T we get vol(G ∩ [0,T]) ≥ (M/4)·T, where M is the limit in step 3.

The suggested Fejér product kernel does not work as stated. When one clock is far from its
target its factor is small (≈ 1/N), but the other factors can each be as large as N+1, so the
product is not small off G once |P| ≥ 3. The normalized binomial kernel avoids this because
every factor is at most 1.

## In N's terms

The speeds log p are independent because factorization into primes is unique. Independent
clocks do not lock to each other: over turning time they line up near any chosen configuration
for a positive fraction of the time. The fraction found here is c = M/4, which is exponentially
small in |P| and in 1/η.

## Status

Lean-checked, unconditional, no `sorry`: `prime_clocks_return`, the stretch goal
`prime_clocks_reach`, the general `kronecker`, `log_primes_indep` and `mean_value_gen`.
Build with `./build.sh Kronecker.lean -o olean/Kronecker.olean`. The file is self-contained
(`import Mathlib`). Its `cross_bound` and mean-value argument are copied from
118 and generalized. This is not an N1 kernel proof: it is a Lean result for reuse in the library.
