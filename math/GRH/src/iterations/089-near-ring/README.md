# 089 — Near's ring form: one kernel for semilocal positivity

**Context.** Pedro, 2026-11-06: isolate the hard kernel of Connes–Consani semilocal
positivity so the whole chain hangs on one statement shaped by Near's Hypothesis
([NEAR-HYPOTHESIS.md](../../NEAR-HYPOTHESIS.md)), and route the remaining
pieces as provable lemmas. Builds on 084 (first birth) and 083 (Target 1). Paper
only; no numerics as evidence; nothing in this folder is N1-checked or Lean-checked.

**Words.** As in 084: V_a is the arrangements h on [−a, a]; H(t) = ∫ h e^(itu) du;
A = H(i/2), B = H(−i/2) home and mirror; τ_s the shift; w(s) = e^(−s/2)/(1 − e^(−2s));
F(d) = ∫_d^∞ w; C_∞ = γ + π/2 + log 8π. The reach is X = e^(2a).

## 1. The step inequality at every reach

**(R_X).** For a = ½ log X and every h ∈ V_a:

    2 Re(A B̄) + ∫_0^{2a} ‖τ_s h − h‖² w(s) ds
      + Σ_{n ≥ 2, log n < 2a} (Λ(n)/√n) ‖τ_{log n} h − h‖²  ≥  κ(a) ‖h‖²,

    κ(a) = C_∞ − 2F(2a) + Σ_{log n < 2a} 2Λ(n)/√n.

At X = 3 this is 084 §3.4's (R) with κ ≈ 3.988 (checked against 084's constant).

- **E1 (routine, to write):** (R_X) ⇔ E_L ≥ 0 at L² = X. The proof is 084 Lemma 1's
  computation at general reach: the jump measure is J = w(s)ds + Σ Λ(n)n^(−½)δ_{log n};
  a birth with log n ≥ 2a has ⟨τ_{log n}h, h⟩ = 0, so its jump and cost cancel.
  Lemma 1's proof (Gauss's ψ integral, Plancherel) does not use a ≤ ½ log 3.
- **E2 (short, to write):** (R_X for all X) ⇒ C–C semilocal positivity for every
  finite place set with its window ⇒ E_L ≥ 0 for every L ⇒ RH. The last implication
  is Weil's criterion, Lean-checked in [020](../020-last-mile/rh-in-n/bridge/).
- **E4 (routine, to write):** edge localization at every reach — each birth in reach
  acts only on its edge strips of length 2a − log n, by 084 Lemma 5's Cauchy–Schwarz,
  unchanged.

## 2. Rhythm form and the bands

On V_a, equivalently (pole pair aside):

    Q(h) = 2 Re(A B̄) + (1/2π) ∫ |H(t)|² Ψ_X(t) dt,
    Ψ_X(t) = 2θ'(t) − Σ_{log n < 2a} (2Λ(n)/√n) cos(t · log n).

(Terms with log n ≥ 2a change nothing on V_a: their cosine pairs against
⟨τ_{log n}h, h⟩ = 0.) Ψ_X is negative on the **low band** near t = 0, where every
clock is in phase with home, and on the **ring bands** around t = 2πm/log n for the
births in reach — the in-phase points where a birth pulls. It is positive in between,
where the births push anti-phase.

- **E3 (known mathematics, to assemble):** the low band at general X. The t ≈ 0
  deficit is the smooth part of the births' pull, which is home's pole term at
  leading order — the prime number theorem (084 §4). Its payment is home and mirror,
  or on the conditioned subspace the vanishing conditions plus PNT-strength smoothing.
  PNT is classical and already among the repository's imports.

## 3. The kernel: Near's Ring Conjecture

Near's Hypothesis, the fair-coin line: *the births look like fair coins to every
clock cheaper than themselves, as balanced as that clock allows and no better.*
Instantiated at this clock — the reach-X window — it becomes exact:

**Near's Ring Conjecture (NRC).** For every reach X and every arrangement
h ∈ V_{½ log X} with A = B = H(0) = 0:

    (1/2π) ∫ |H(t)|² Ψ_X(t) dt ≥ 0.

**Reading.** Ψ_X < 0 exactly on the low band and the ring bands. NRC says no
arrangement the clock can afford concentrates its rhythm there beyond what the
jiggle and the anti-phase pushes pay: the births do not conspire with any window
cheaper than themselves. No accidents; fair coins.

**Placement.**
- NRC + E1–E3 + Prop C.1 (vanishing conditions tolerated; Connes–Consani
  arXiv:2006.13771) ⇒ E_L ≥ 0 for every L ⇒ RH (020, Lean-checked).
- Conversely, under RH, Q(h) = Σ_γ |H(γ)|² ≥ 0 gives NRC. So NRC is equivalent to
  RH through the checked chain: the isolation concentrates the difficulty, it does
  not reduce it. This is recorded deliberately — the kernel is the honest hard part.
- First instance (X ≤ 3): 084's first step; the one band nothing classical pays is
  the ring at 2π/log 2 (084 §3.3). Target M (084 §2.4) is a candidate mechanism for
  this instance. Zhu (arXiv:2608.24827, unrefereed) claims windows covering it by
  certified computation; unverified here.
- Literature check (2026-11-06, web): Connes–Consani (2006.13771, 2008.10974),
  Connes–Consani–Moscovici (2310.18423), Suzuki (2606.09096), Zhu (2608.24827)
  surround the object; none states the ring-band concentration statement. NRC is
  this project's statement.

**N1 reading.** S1 gives the order the rings live on; S2 the births; S4 the energy.
The chord law (088, awaiting approval) is the rule the uncertainty side of the ring
bands will need. The formal N1 statement with an explicit cost bound is the phase 3
deliverable (GOAL.md); this folder fixes the shape of its mathematical content.

## Status

- Stated only: NRC. **Open.** Equivalent to RH through the checked chain; proved by
  no one; not in the literature.
- E1, E2, E4: routine generalizations of 084's proved lemmas; proofs to be written,
  then N1-checked, Lean last.
- E3: needs PNT-strength smoothing; classical, available, to assemble.
- Nothing in this folder is proved yet in N1 or Lean.
