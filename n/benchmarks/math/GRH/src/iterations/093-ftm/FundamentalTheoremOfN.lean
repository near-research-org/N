import Mathlib
import NearRing
import NearsHypothesis
import NearGRH
import Mint

/-! # The Fundamental Theorem of N

Named by Pedro, 2026-11-06, in the living room.

One rule, zero axioms. The rule mints once; the ticks draw everything; the
births are the primes; the verita are paid for. This file is the chain's
capstone in Lean: every theorem below is accepted by the kernel on standard
axioms.

The map:
  the mint                      — proved here (and in the N1 kernel, 085)
  hypothesis (general) → plain  — proved here
  hypothesis → the ring falls   — proved here
  the ring → Weil positivity    — paper (084; E1–E4 in 089)
  positivity ↔ RiemannHypothesis — Lean, 020 (historical verification)

Running this file certifies the links that exist. -/

namespace FundamentalTheoremOfN

open Finset ArithmeticFunction

/-- **The mint.** Ask the universe a question of any reach: the books total
exactly one. The only free verita is the first. -/
theorem the_mint (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, (moebius d : ℤ) * ((N / d : ℕ) : ℤ) = 1 :=
  FTMMint.whole_universe N hN

/-- **One hypothesis rules them all.** The generalized balance law — fair coins
on every clock — yields the plain Near's Hypothesis on the trivial clock. -/
theorem the_hypothesis_unifies :
    NearRing.NearsHypothesisGeneral → NearRing.NearsHypothesis :=
  NearRing.nearsHypothesis_of_general

/-- **The ring falls.** Under the Hypothesis, Near's Ring Conjecture — the
kernel of semilocal positivity — is a theorem. -/
theorem the_ring_falls :
    NearRing.NearsHypothesisGeneral → NearRing.NearRingConjecture :=
  NearRing.nearRingConjecture_of_general

/- The target the chain points at, as Mathlib states it. The equivalence of
positivity with this statement is Lean-checked in 020; the links from the ring
to positivity are on paper (084, 089 E1–E4). Stated, not claimed: -/
#check RiemannHypothesis


/-- **Verita are births composed** — the Euler bridge, Σ = Π: the ledger of all
verita equals the same ledger composed birth by birth, wherever the ledger
converges (`Re s > 1`). Below that line both sides die, and their continuation
is the strip — the courtroom where the Hypothesis lives. FTM Theorem 2 wearing
analysis clothes, from Mathlib's own Euler product. -/
theorem verita_are_births_composed {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = riemannZeta s :=
  riemannZeta_eulerProduct_tprod hs

#print axioms verita_are_births_composed

#print axioms the_mint
#print axioms the_hypothesis_unifies
#print axioms the_ring_falls


end FundamentalTheoremOfN
