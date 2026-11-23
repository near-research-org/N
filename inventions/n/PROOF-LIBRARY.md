# Bootstrapping N’s proof library

The long-term aim is to seed N from every formal proof language and ecosystem. The initial targets are Lean, Rocq (Coq), Metamath, Isabelle/HOL, Mizar, and HOL Light. A partial, one-way import into N is enough to start.

A seed gives N a checked statement it can search, its domains and hypotheses, the definitions needed to interpret it, and a reference to the proof in a specific source revision. Keep separate proofs of the same statement discoverable. One may use an identity or a construction that makes another proof shorter. A search match is a candidate for reuse. To use it in a new proof, establish how its definitions correspond, discharge its hypotheses, and check the resulting application in the destination prover.

## How a proof guides the next import

1. **Pick a target.** Identify the exact theorem or step we want to prove or shorten. For compression, keep the original statement and checked proof as the baseline.
2. **Search what N already knows.** Work backward from the goal. Look for other proofs of the same claim and for lemmas that would discharge an intermediate step.
3. **Decide what is missing.** Seed another ecosystem when its library offers relevant mathematics or an independent argument. Extend an existing importer when the useful result is already there but N cannot yet represent a construction it uses. Where libraries share a checked export format, one reader can serve several ecosystems.
4. **Retry the same goal.** Check whether the import made the proof reusable, exposed a new connection, or shortened the checked argument. Include any new helper proofs in the comparison. Keep the import available for other goals and let the next concrete gap guide further work.

When a new construction unlocks a whole family of results, index the other checked statements that use it too. The target guides the implementation, and the wider seed gives later searches a chance to turn up connections nobody thought to request.

## Example from Fermat’s Last Theorem

For exponent four, the descent starts from a hypothetical solution of a⁴ + b⁴ = c² with nonzero a and b. Changing signs or swapping a and b preserves |c|. The step worth searching for constructs another solution with **strictly smaller |c|**. Mathlib’s proof uses the classification of Pythagorean triples twice. If a second library has a different descent argument, seed that argument. If N can already find the classification but cannot carry its coprimality hypothesis through the application, extend that construction and rerun the descent step. Success on this example is measured against the original exponent-four lemma. [Mathlib’s descent proof at the benchmark revision](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/FLT/Four.lean#L154-L255)

In the published full FLT proof, a small seed already supports a checked reuse experiment. N matches a local discriminant goal to an independent Frey-curve theorem and Lean checks the application with the original proof withheld. [Frey discriminant experiment](../../experiments/math/canonical/fermat-frey/README.md)

Delahaye and Mayero’s Coq proof reaches the exponent-four conclusion through Diophantus’s twentieth problem. Compare the two routes at the shared fourth-power equation. Mathlib’s descent establishes the stronger intermediate statement with a square on the right. On the pinned mathlib, N imports `PythagoreanTriple.coprime_classification` and `Int.sq_of_gcd_eq_one`. The specialized `PythagoreanTriple.coprime_classification'`, which returns the parity and sign information used twice in the descent, is a concrete remaining import target. [Rocq proof](https://github.com/rocq-archive/fermat4/blob/9c7417c11f0c2468fe068d56e450a6b05ecd363a/Fermat4.v) · [Specialized mathlib lemma](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/PythagoreanTriples.lean#L553-L559)
