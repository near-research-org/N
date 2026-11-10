# Cook–Levin and P versus NP

Both independent Lean targets import `../../FTN.lean`:

- `CookLevin.lean`: SAT is NP-complete under polynomial-time many-one reductions.
  This is a known theorem whose proof in this repository is unfinished.
- `PvsNP.lean`: an unconditional proof attempt for P ≠ NP. It does not assume Cook–Levin or any
  other unfinished theorem here.

```sh
bash check.sh
```

`Definitions.lean` uses the pinned Mathlib's step-counted Turing machines.
Every stack alphabet is finite, the program is fixed across inputs, and
time and certificate length are polynomial in the explicit input encoding.
`SAT.lean` uses a binary prefix encoding of formulas, with unary variable
indices; the formula and all indices count toward the input size.

SAT membership in NP is proved using an explicit finite-alphabet verifier,
including malformed inputs and an actual linear transition bound. The
reduction now constructs a concrete formula with proved soundness and
completeness: it is satisfiable exactly when the original verifier accepts
an allowed certificate. The remaining Cook–Levin obligation is an actual
uniform polynomial-time TM2 program producing that serialized formula;
polynomial output size does not establish this running-time result.
For P ≠ NP, the proof now uses the verified SAT language in NP. Assuming
equal classes for contradiction supplies an actual finite-alphabet
polynomial-time SAT decider; the failed goal is a lower bound contradicting
that decider. The current FTN clock has no proved interpretation of
programs, inputs and computational cost. The import is a shared foundation,
not a claim that this interpretation already exists.

The problem statement follows [Cook's official description](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf).
Neither a hardcoded time label nor an arbitrary Boolean predicate is used
as evidence of efficient computation.

Exit 1 means open proof obligations, not success. Exit 2 means a build/setup
problem. The `.n` and Nix entries preserve the former empty module.

Status: definitions checked; both unconditional proof attempts open.
