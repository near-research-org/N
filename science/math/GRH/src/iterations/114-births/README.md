# 114: each birth is a step symmetry; RH as an induction over births

## Part 1: one birth (`Births.lean`, Lean, standard axioms only)

With x = p^(-1/2) and θ = t·log p, birth p's terms in Weil's weight are x^k cos(kθ), k ≥ 1. Proved:

- `birth_hasSum`, `birth_kernel`: they sum to P_p(θ) − 1 with
  P_p(θ) = (1 − x²)/(1 − 2x cos θ + x²) = (1 − 1/p)/|1 − p^(−½−it)|², the Euler factor's kernel;
- `birth_period`: P_p repeats every 2π in θ, i.e. every 2π/log p in t: the birth's rhythm;
- `birth_bounds`: (1 − x)/(1 + x) ≤ P_p ≤ (1 + x)/(1 − x), so |P_p − 1| ≤ 2x/(1 − x);
- `birth_mean_zero`: at every finite reach the birth's terms average to zero over one rhythm.

In N terms: each birth is a discrete growing symmetry (growing by p), and its term only moves energy
within its own rhythm; on average it adds none (quasi-energy).

## Part 2: RH as an induction over reach

`WindowPos L`: Weil positivity for pole-free curves supported in [−L/2, L/2]; they see exactly the
births n < e^L.

    RH_of_induction : WindowPos (log 2) →
      (∀ n ≥ 2, WindowPos (log n) → WindowPos (log (n+1))) → RiemannHypothesis

- **Base** (reach log 2, no birth seen): Connes–Consani, "Weil positivity and trace formula, the
  archimedean place" (2021). Not in Lean.
- **First step** (the birth 2, reach log 3): 106, by an interval-arithmetic certificate. Not in Lean.
- **The step in general: open, equivalent to RH.**

## What the step needs

For f at reach log(n+1), the new birth n+1 = p^k enters through the autocorrelation
g = f ⋆ f̃ at log(n+1), the very edge of g's support: it enters with almost no weight. So the
danger in the step is not the new birth but the reach growing: every birth already in play is read
at new autocorrelation values. The rung data (106, 111) shows the margin shrinking fast, so the
step needs a uniform mechanism that the slowing always outweighs the births' combined modulation
on curves of the larger reach. That mechanism is the open content.

## The Big Bang is balanced by home and mirror (`HomeBalance.lean`, Lean)

At home (turning time t = 0) every birth is aligned and their swing at reach N is Σ_{n<N} Λ(n)/√n;
the fibres' pole term there is 2√N. Proved from the prime number theorem (`WeakPNT`):

    home_balance : (Σ_{n<N} Λ(n)/√n) / √N → 2

(summation by parts with Σ_{n<N} Λ(n) ~ N, and 2√N − 2 ≤ Σ_{n<N} 1/√n ≤ 2√N). Axioms `propext`,
`Classical.choice`, `Quot.sound` only.

## "Restarts never come early": the exact statement

1. **Not pointwise.** The slowed clock runs backward at low turning even with no births: θ′(0) =
   ½ψ(¼) − ½ log π ≈ −2.69, and θ′ < 0 until t ≈ 6.29; ν_X(0) < 0 at reach 0.5, where no birth is in
   reach (112's table). So a pointwise "births never overturn the slowing" is false, and the
   backward running there is not caused by births. The curve's resolution (its sweep |F|², of
   reach L) is essential; that is how Connes–Consani's base case works.
2. **At the curve's resolution.** If some never-reversing clock σ ≥ 0 (a nonnegative measure in
   turning time) cannot be told apart from the real one by curves of reach L (its transform agrees
   with Weil's distribution on (−L, L)), then WindowPos L: Weil's form is ∫ |F|² dσ ≥ 0, since |F|²
   sees only (−L, L). Conversely, a Krein-type extension theorem should give such σ from WindowPos L
   (its distributional form for Weil's distribution is to be checked). Under RH, σ = Σ_γ δ_γ, the
   locked rhythms themselves, works at every reach.
3. **So the step is:** a never-reversing clock consistent with every birth seen at reach log n
   extends to one consistent at reach log(n+1). Births beyond reach are invisible, so they may be
   placed freely in σ: that is the exact sense of "restarts never come early".
4. **What Baker-type bounds give.** Lower bounds on |Σ k_p log p| limit how well the births can
   align at a given height: a pointwise statement at large t. They do not touch (1), the backward
   running at low turning, which home, mirror and the curve's resolution must absorb, and they do
   not supply the extension in (3). So they cannot close the step on their own.

## The recursive clock, ring by ring (tried)

Setup. At reach L a clock is a measure σ_L ≥ 0 in turning time whose transform equals Weil's
distribution D on (−L, L); outside (−L, L) it is free (births beyond reach are invisible).

**Step L → L′.** The new birth p^k enters at ±k·log p ∈ [L, L′). Write σ_{L′} = σ_L + η. Then η's
transform must vanish on (−L, L) (nothing already seen may change), must equal D − σ̂_L on
[L, L′) (the new ring, plus space's smooth part there), and is free beyond L′; and σ_L + η ≥ 0.

**What decides the step: the free part chosen earlier.** On [L, L′) the required η̂ is
D − σ̂_L, and σ̂_L there is exactly the part placed freely at reach L. So whether the ring can be
added without reversing depends on where the invisible births were placed before they came into view.

- **Placed at the real future births** (σ̂_L = D everywhere): then η = 0 at every step and σ_L is the
  same clock at every reach: the locked rhythms, σ = Σ_γ δ_γ (explicit formula). It never reverses
  exactly when every γ is real: RH.
- **Placed anywhere else:** the error D − σ̂_L on [L, L′) must be absorbed by an η invisible below L;
  a greedy placement can block a later step even though the true clock exists.

**Result.** The ring-by-ring construction does not remove the content: it shows the clock at each
budget must already place the not-yet-seen births where they will be. The canonical recursive clock
is the locked rhythms, and "adding a ring never reverses it" is RH, unchanged. In N's terms: the
recursion works when each budget's play already carries the next births, i.e. the births are
determined, and then the clock is the zeros.

## Status

Lean-checked, standard axioms only: Part 1 (per-birth law), the Big Bang balance (from the prime
number theorem), and RH ⇐ base ∧ step. The base is a
published theorem (not in Lean); the step is open and equivalent to RH. RH is not proved here.
