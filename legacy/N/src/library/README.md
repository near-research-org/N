# N1 library

The [catalog](catalog.json) separates checked imports from cited statements.
The current focus is the [Collatz-like core](near-core.md): simulation, reachability and termination.

| Source package | Contents |
| --- | --- |
| [Computability](sources/computability/source.json) | Halting, Rice, incompleteness, Tarski, MRDP, prime polynomials, Busy Beaver, machine reductions, Life, Cantor and Banach–Tarski |
| [Arithmetic](sources/arithmetic/source.json) | RH, Dirichlet GRH, Goldbach, Artin/Hooley, Collatz, Euclid and factorization |
| [Millennium](sources/millennium/source.json) | P/NP, Hodge, BSD, Yang–Mills and Poincaré |
| [Fluids](sources/fluids/source.json) | Clay Navier–Stokes alternatives, cited NS/Euler results, fluid computation and Ricci-flow extinction |

Each source package contains N1 targets, their mathematical vocabulary, and citations with
versions. `source-theorem` means the cited source presents a theorem; it does not mean N1
has checked its proof. Syntax checking introduces no axioms or rules. The package manifests
record this distinction, and `n sources check DIRECTORY` checks their integrity and syntax.

The native bundle exposes these records with `sources PACKAGE` or `sources TARGET`.
Verified prover imports use the separate package registry and retain their exact assumptions,
proof data and checking receipts. Their build status is recorded in the catalog.

The simplified `.n` projection is not lossless. It is therefore exposed as an uncertified target,
never as an inference rule. Use the exact package and its receipt for the verified theorem.

Status: infrastructure. Source packages are cited statements only, with no N1 or Lean proof.
The halting, Gödel and classical-Mathlib imports have Lean-checked packages recorded in the
catalog; their `.n` views are targets. The logic-foundations import timed out and is not
admitted; dynamics and Collatz-prefix verification is pending. No open problem is proved here.
