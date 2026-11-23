# 065 — The arrow wave: narrowing RH to one homecoming

064 left one empty quadrant: a positivity that turns all gears together and sees the arrow.
This note tries squares over clicked pairs with arrows, and follows RH down until it is stuck.

**Provisional notation, used here only in prose:** *click speed α*. Each click turns a full
gear by α of a turn. N1 has no symbol for a fractional turn yet (see "Stuck" below).

## 1. The arrow wave and its energy

- **Definitions.** A word's arrow is ↻ (even number of gears) or ↺ (odd), as in 027 rule 5.
  The **arrow wave** at speed α adds the first N words' arrows, each turned by its click count
  times α. At speed 0 nothing turns, so the wave is the walk.
- **Energy law (N proof).** Over all speeds, the wave's energy is exactly N.
  - An arrow met twice is two flips, which is no flip: ↻ (rule 5). So each word contributes 1.
  - Two different words have different click counts, so their turns differ at almost every
    speed and average out over a full turn.
  - Laws used: rule 5 and the chain (distinct click counts).
- **Record (`wave.py`).** At N = 2¹⁷ the mean energy is 131072.000000. At speed 0 the energy is
  L(N)² = 212², which is 0.34·N.

**RH in this language:** the energy at the homecoming speed 0 never exceeds the average energy N
by more than N^ε.

## 2. Homecoming speeds are the gears

- **N statement.** At speed a/q, every q clicks bring ring q home. The wave reads the walk split
  over the q positions of ring q.
- **N proof.** Period law: the k-th word sits at position k on ring q.
- **Record.** Checked for rings 2, 3, 6 at N = 2¹⁷ (for example W(1/3) = 361 + 516.2i both ways).

## 3. Squares over arrowed pairs

- **N statement.** Arrows multiply when words are juxtaposed (each gear flips once, rule 5). So
  the wave over pairs m·n with m ≤ M, n ≤ K is a sum over m of n-waves. The square of the whole
  is at most M times the number of pairs n, n′ whose difference comes home at speed m·α,
  weighted by how close.
- **N proof.** Square the sum over m (Cauchy–Schwarz is the square of a sum over pairs). The
  m-sum of turns is a full geometric run of clicks. It is small unless the difference n − n′
  comes home.
- **This is the 064 quadrant.** It turns the gears together (clicks) and sees the arrows
  (juxtaposition). But it is **blind exactly at the homecomings**: at speed 0 every pair comes
  home, and the bound is the trivial M²K².
- **Record (M = K = 300):**

  | speed | \|B\|² | pair-square bound | trivial |
  | --- | --- | --- | --- |
  | 0 (home) | 65,536 | 8.1·10⁹ | 8.1·10⁹ |
  | 1/3 (ring 3 home) | 660,400 | 2.7·10⁹ | 8.1·10⁹ |
  | 0.618… (golden) | 13,982 | 1.8·10⁸ | 8.1·10⁹ |
  | 10⁻⁴ (near home) | 457,519 | 2.6·10⁹ | 8.1·10⁹ |

  Away from homecomings, pair squares win. At homecomings they say nothing.
- **What about 030 and 033?** 030's Pell pairs fix arrows only on thin sets, so they carry no
  energy at speed 0. 033's medium gears are exactly these pairs, while the huge gears are a sieve
  and blind by 044. At speed 0 both collapse.

## 4. What is left at the homecoming

- **N statement.** Unfolding (046) puts the walk at every scale at once:

    L(N) = Σ_{k ≤ N} (class arrow of k) · (see-through words up to N/k).

  Split each see-through count √(N/k) into its whole part and its fractional position:
  - **smooth part:** √N · Σ_{k ≤ N} μ(k)/√k;
  - **sawtooth part:** Σ_{k ≤ N} μ(k)·{√(N/k)}.
- **N proof.** The fold λ * 1 = see-through words, then unfold with μ (046 `unfold_eq_liouville`).
  Count the see-through words below each scale N/k.
- **Record (`homecoming.py`).** The identity is exact at N = 10³…10⁶. The smooth part dominates:

  | N | walk | smooth | sawtooth |
  | --- | --- | --- | --- |
  | 10⁴ | −94 | −89.4 | 4.6 |
  | 10⁶ | −530 | −477.3 | 52.7 |

- **So RH at the homecoming reads:** the class walk, with each class word k weighted by one
  over its own square root, stays within N^ε of home. This is a known RH equivalent
  (Σ_{k≤x} μ(k)/√k = O(x^ε)).

## Stuck

Every step above is an N proof or an exact record. The last statement cannot be written in N1:

1. **Weighting a word by one over its square root** is half a spin backwards, ↺½τk. 027 open
   item 2 already says a root is a spin ("√2 is half a spin of τ2"), but fractional spin counts
   have no syntax and no rule.
2. **Turning by any fraction** (the click speed α, the position {√(N/k)}) has no symbol.
3. **"Stays within N^ε of home"** needs a running total and "at most" (027 open item 1).
4. **Energy, a square that is never negative,** has no record form. Records only have verdicts.

The narrowing: RH is entirely the arrow energy at the one homecoming where every word is home
at once. With half-spin weights, that is the class walk turned back by half a spin. Every
coherent positivity we have is blind exactly there. The notation must say half a spin before
the next N proof can be written.

## Status

All N proofs here are short derivations from rule 5, the period law and the fold; the
underlying facts are classical (Parseval, the circle method's Type II bound, Möbius inversion).
The records are finite numerical checks. Nothing here is new mathematics or a proof of RH; it
locates the next notation step.
