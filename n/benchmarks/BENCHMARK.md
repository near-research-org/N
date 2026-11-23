# Math benchmark

Every hard open problem in mathematics, stated in Lean. N passes a target when Lean's kernel accepts a proof of the unchanged statement.

## Rules

- **Statements are frozen.** Each target's statement is hashed in [math.json](math.json) (`statement_sha256`). If the statement text changes, the target fails.
- **No shortcuts.** No `sorry`, no `admit`, and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). The checker audits every proof.
- **Lean's kernel is the judge.**
- **Solved problems count only in a stronger form.** Poincaré is benchmarked as smooth Poincaré in dimension four.

## Targets

| Target | Lean declaration | Statement |
| --- | --- | --- |
| rh | `riemann_hypothesis` | formalized |
| grh | `generalized_riemann_hypothesis` | formalized |
| cook-levin | `cook_levin` | formalized |
| pvsnp | `p_ne_np` | formalized |
| navier-stokes-r3 | `Benchmarks.navier_stokes_R3` | formalized |
| navier-stokes-torus | `Benchmarks.navier_stokes_torus` | formalized |
| poincare-4 | `Benchmarks.smooth_poincare_four` | formalized |
| bsd | `Benchmarks.birch_swinnerton_dyer` | formalized |
| goldbach | `Benchmarks.goldbach` | formalized |
| twin-primes | `Benchmarks.twin_primes` | formalized |
| legendre | `Benchmarks.legendre` | formalized |
| collatz | `Benchmarks.collatz` | formalized |
| hodge | `Benchmarks.hodge` | formalized |
| yang-mills | `—` | incomplete |

## Run

```sh
nix develop
(cd n/lean && lake exe cache get)
python3 n/checker/check.py --math-only
```

Exit code 0 means every target is proved, 1 means some are open, and 2 means a build or setup error. CI runs this on every push to `main` and on every pull request ([workflow](../../.github/workflows/benchmark.yml)); the run summary lists each target's status.

## Not yet enforced

- The definitions a statement uses (for example `Complexity.P`) are not hashed, only the statement text.
- Proofs are not yet required to go through N's core.
- Several targets still import the earlier time-based model (`FTN.lean`).
