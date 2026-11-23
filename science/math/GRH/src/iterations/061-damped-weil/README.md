# 061 — The damped Weil family: criticality lives only at the endpoint

Damp Weil's kernel by the chain kernel. For a ≥ 0, with h = f * f:

  Q_a(f) = Weil(h · e^(−a|u|)).

On glyph words the damping is (min(m,n)/max(m,n))^a, the shared-chain-prefix kernel
(060 `chain_glyph_nonneg`). It shrinks every glyph word's weight from n^(−1/2) to
n^(−1/2−a) and moves the chain side from Re ψ(1/4 + it/2) to Re ψ(1/4 + a/2 + it/2).
Q_0 is Weil's form.

## Exact facts

1. **Spectral form.** Q_a(f) = Σ_ρ (ĥ * P_a)(γ_ρ), with P_a the Poisson kernel of width a.
   The explicit formula applies because h·e^(−a|u|) has compact support.
2. **Monotone in a.** If Q_a ≥ 0 then Q_a′ ≥ 0 for every a′ > a: e^(−(a′−a)|u|) is a
   positive kernel, and a Schur product of positive kernels is positive.
3. **Unconditional for a ≥ 1/2.** A zero at β = 1/2 + δ contributes 2 Re ∫ ĥ(τ) P_a(γ − τ − iδ) dτ,
   and Re P_a(x − iδ) > 0 whenever a > |δ|. All zeros have |δ| < 1/2.
4. **Dial.** If every zero has β < 1/2 + a, then Q_a ≥ 0. So a ∈ (0, 1/2) is the zero-free
   half-plane dial, and **RH ⇔ Q_a ≥ 0 for every a > 0** (let a → 0 to get Weil).

## Numerics (`damped.py`, `scan.py`, `far.py`; double precision suffices for a > 0)

Check: at a = 0 the u-space pole term matches 2F(i/2)² to 1.6·10⁻¹⁴ and λ_min matches 055.

**The margin does not collapse.** Under RH, λ_min → 2π·inf_t Σ_ρ P_a(t − γ) = 4a Σ_{γ>0} 1/(a² + γ²) ≈ 0.0924·a.

| a | S = 1.0 | 1.6 | 2.0 | 3.0 | 3.5 | RH prediction |
| --- | --- | --- | --- | --- | --- | --- |
| 0.02 | 2.05e-3 | 1.90e-3 | 1.88e-3 | | | 1.85e-3 |
| 0.10 | 1.01e-2 | 9.47e-3 | 9.38e-3 | 9.30e-3 | 9.28e-3 | 9.24e-3 |
| 0.25 | 2.50e-2 | 2.37e-2 | 2.34e-2 | | | 2.31e-2 |
| **0 (Weil, 055)** | 1.1e-6 | 2.3e-17 | 1.2e-29 | | | → 0 |

The values are stable in the basis size (J = 16, 24, 32).

**Glyph-resize windows stay open.** Resizing ◆ to 2(1+δ) at a = 0.1:

| S | 1.0 | 1.6 | 2.0 | 2.5 | 3.0 | 3.5 |
| --- | --- | --- | --- | --- | --- | --- |
| δ window | [−1.6e-2, +2.6e-2] | [−5.6e-3, +4.4e-3] | [−4.4e-3, +2.6e-3] | [−2.6e-3, +1.9e-3] | [−1.8e-3, +1.4e-3] | [−1.5e-3, +1.1e-3] |

The windows shrink more slowly at each step, by factors of 0.59, 0.68 and 0.83 per half unit of
support. At a = 0 they shrink tenfold per 0.1 (055: 4·10⁻²² at S = 1.8).

## What this says

Under RH, the zero-margin interpretation in 059 is the **atomicity of Weil's
spectrum**. At a = 0 the spectral
measure is a sum of point masses at the zeros, and Re ξ′/ξ(1/2 + it) = 0 between them.
Any glyph resize adds a smooth spectral term of size O(δ), which goes negative between the
zeros. For every a > 0 the point masses are smeared into a density bounded below by
≈ 0.0924·a/(2π), and resizes up to that size are harmless.

So 059's "no robust proof" is sharp only at the endpoint. Each Q_a with a > 0 is a robust
statement. The argument here does not establish positivity for every a > 0;
the sharp half-plane estimates needed for that conclusion remain open.
The imported 7/8 and Liu bounds already give weaker zero-free half-planes.
A proof along this dial would
prove robust positivity for each a > 0, with a margin that degrades linearly in a. Its
constant is set by Σ 1/γ², the same number as Li's first coefficient.

## Honest status

- Facts 1–4 are short classical arguments, not yet in Lean. The chain-prefix kernel itself
  is in Lean (060 `shared_nonneg`, `chain_glyph_nonneg`).
- The numerics are double precision and exploratory, not certified. They agree with the
  RH prediction to 0.5% at S = 3.5 and are converging.
