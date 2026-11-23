# 050 — Swarm brief (shared by every agent)

Goal: progress toward the Riemann hypothesis, using "N", a prior-free notation for
arithmetic, plus Lean 4 / Mathlib. Every result counts if it is checked: a Lean
proof, a clean numerical finding, or a sharply located obstruction.

## The language (glyph N1)
- Glyphs (◆ ● ▲ …) are primes, as atoms with no names or sizes. Juxtaposition is
  composition (multiplication). The blank is 1. ≅ means the same word (commutative
  rearrangement). 𝒩 means next on the chain (successor). Addition is derived from
  these (Julia Robinson).
- Level = number of glyphs (Ω). Direction = parity of the level (Liouville λ).
  Class = the squarefree part. See-through words are squares (UU).
- The walk: L(N) = Σ_{n≤N} λ(n) (direction walk). Class walk: M(N) = Σ μ(n).

## What is already proved in Lean (standard axioms only)
Folders under ~/Developer/Near/GRH/src/iterations/:
- 041 SquaresUnmatched.lean: Σ_{d|n} λ(d) = [n square]; folded walk Σ_{n≤N} Σ_{d|n} λ(d) = ⌊√N⌋.
- 046 Stacking.lean: λ = (squares) * μ; L(N) = Σ_{UU≤N} M(N/UU).
- 047 InverseStacking/ClassBound/NoZerosRight/Reflect/WalkToRH/Unconditional.lean:
  M(N) = Σ_U μ(U)L(N/UU); walk exponent θ ⇒ zeros in 1−θ ≤ Re s ≤ θ; unconditional
  zeros in [1/8, 7/8] (OpenAI 7/8); shift_law |Σ λ(n)λ(n+1)| ≤ C N/(log N)^c.
- 045 NoPriors.lean, 048 Littlewood (Codex): RH ⇔ "the even/odd leftover L(N) fits
  under C·⌊√N⌋·⌊N^(1/k)⌋ for every k" ⇔ leftover^(2k) ≤ D·N^(k+1); unconditional glyph
  walk bound at exponent 7/8.
- 049 record-levers (numerics): Liu's record 0.874957 (arXiv 2610.12234) is
  B = 11/12 − ℓ/4 under a count exponent R = (1 − δ) + loss at a critical zero class
  δ ≈ 0.389 (Re ρ ≈ 0.694); 1 − δ is the density hypothesis for a sextic character
  family; removing 1% of the loss beats the record; the method's floor is 13/15.
  The loss comes from a "worst split" where a Möbius-weighted detector Σμ(n)ψ(n)n^-s
  and an unweighted detector Σψ(n)n^-s on the same character are equally weak.
- 032/037/044: the walls: cutoff (a full turn of all gears does not fit below N),
  parity (sieves see direction only through the walk itself), single orbits.
  Beurling generalized integers show RH can fail without additive structure.

## Tools
- Lean: see ~/Developer/Near/GRH/src/iterations/047-walk-to-rh/build.sh for LEAN_PATH
  (Mathlib slice + OpenAI library). Toolchain ~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean.
  Check `#print axioms` shows only propext, Classical.choice, Quot.sound. No sorry.
- Python: `uv run -q --with numpy --with scipy python -B script.py` (system python has no numpy).

## Rules
- Work only inside your own folder 050-swarm/<your-name>/. Do not edit other folders.
  Read anything.
- No git commands, no messages to Codex or other sessions, nothing sent to the web
  except reading pages.
- Be honest: separate "proved in Lean", "checked numerically", "heuristic". Do not
  claim progress on RH that is not there. A clean negative result is valuable.
- Finish with README.md in your folder: what you tried, what holds, where it stops,
  and the single most promising next step.
