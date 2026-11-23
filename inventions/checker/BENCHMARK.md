# Active benchmark contract

The executable registry is now [`inventions/checker/benchmarks/math.json`](benchmarks/math.json).
Run `nix run .#check` from the repository root. The current scope and meanings
of its statuses are documented in [the overview](../n/OVERVIEW.md).

The seven Millennium families are included. The stronger selected variants are
Dirichlet GRH, unforced three-dimensional Navier–Stokes global smoothness without
surgery, and smooth four-dimensional Poincaré. BSD includes existence of the
analytic continuation. Hodge uses a dedicated formal statement library.
Yang–Mills remains explicitly statement-incomplete; no stand-in predicate is
reported as its full statement.

Additional independent targets are binary Goldbach, twin primes, Legendre and
Collatz. Cook–Levin is a known-theorem formalization control. None is an assumed
premise for another target. Other problems in the former prose catalogue
(PPAD, mechanism design, Smale's eighth problem, Hilbert's sixth problem) remain
future scope, not implemented benchmarks.

The earlier symbolic `.n` source catalogue and claimed conditional chains are
historical material. They do not establish these Lean targets. An open Lean
proof is not proof that FTN is inconsistent or that its transition rule must
change. The report distinguishes a mathematical goal from a build failure,
a missing statement, and a missing empirical interpretation.
