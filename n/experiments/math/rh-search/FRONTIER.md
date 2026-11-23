# RH search — frontier brief (read this first)

Worktree: `Near/FTN/.claude/worktrees/rh-brute-force-search`, branch
`claude/rh-brute-force-search`. Everything this search writes lives under
`n/experiments/math/rh-search/`. The main checkout `Near/FTN` is being edited by another
agent system at the same time: **never write, build, or run git there.**

## 1. The open goal, exactly

`n/experiments/math/GRH/RH.lean` ends with

```lean
theorem riemann_hypothesis : RiemannHypothesis := by
  apply rh_of_ftn_spin_horizon_convergence
  intro q
  unfold J f
  done        -- open goal
```

Open goal (call it **G**), for every prime `q : FTN.PrimeBase`:

```lean
∃ y₁ y₂ : FTN.ForwardAmount,
  Tendsto (J q) atTop (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount))
```

with

```lean
f u   = (FTN.ruleDistance ⌊(ε↑(u·τ)).grown⌋₊).epsilonAmount
J q U = ∫ u in (0:ℝ)..U, f u * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown
```

### Dictionary (all kernel-checked in `FTN.lean` / `RHCore.lean`)

| FTN object | classical meaning | lemma |
| --- | --- | --- |
| `N.spin n` | Möbius `μ(n)` | `N.spin_eq_moebius` |
| `N.walk n`, `(FTN.ruleDistance n).epsilonAmount` | Mertens `M(n) = Σ_{k≤n} μ(k)` | `N.walk_eq_moebius`, `FTN.ruleDistance_eq_walk` |
| `N.classArrow S n` | `∏_{p∈S}` (1 if `p∤n`, −1 if `p‖n`, 0 if `p²∣n`); Dirichlet series `ζ(s)·∏_{p∈S}(1−p^{-s})²` | `N.localArrow`, `N.classArrow_bornBy` |
| `N.birth_update` | `tally(S∪{p},N) = tally(S,N) − 2·tally(S,⌊N/p⌋) + tally(S,⌊N/p²⌋)` | — |
| `x.grown` | `exp(x.epsilonAmount)` | `FTN.Expression.grown` |
| `f u` | `M(⌊e^u⌋)` | `RHBridgeProof.f_eq_walk_exp` |
| `σ_q q` | `1/2 + 1/q` | `RHBridgeProof.σ_q` |
| `J q U` | `∫_0^U M(⌊e^u⌋) e^{−σ_q u} du = ∫_1^{e^U} M(x) x^{−σ_q−1} dx` | `RHBridgeProof.decay_grown_eq_exp` |
| the `∃ y₁ y₂` wrapper | every real number is such an amount, so it adds nothing | `exists_forward_spin_amount` |

So **G says: for every prime `q`, `∫_1^X M(x) x^{−(1/2+1/q)−1} dx` converges as `X → ∞`.**

## 2. What is already kernel-checked (importable: `import RHCore`)

`n/experiments/math/rh-search/lean/RHCore.lean` is `n/experiments/math/GRH/RH.lean` without the open theorem
(see `lean/RHCore.PROVENANCE.md`). It compiles CLEAN; all audits are standard axioms.

- `rh_of_ftn_spin_horizon_convergence : G → RiemannHypothesis`. Its proof only uses the
  hypothesis at primes `q ≥ 3` with `1/q < Re s − 1/2`, i.e. for arbitrarily large `q`.
- `RHBridgeProof.zeta_ne_zero_of_prime_bound` : for `q ≥ 3`, if `J q` converges then
  `ζ(s) ≠ 0` for every `s ≠ 1` with `Re s > σ_q`. **One single instance `q ≥ 3` of G
  already yields a zero-free half-plane `Re s > 1/2 + 1/q`.**
- `zeta_sigma_mul_J_limit_eq_one` : if `J q → L` (`q ≥ 3`) then `ζ(σ_q)·σ_q·L = 1`;
  `J_two_limit_eq_zero` : if `J 2 → L` then `L = 0`. The limit is never free.
- `ftn_spin_horizon_convergence_of_spin_bound` : `(∀ δ>0, ∃ C, ∀ n, |M(n)| ≤ C·n^{1/2+δ}) → G`.
- `FTNDynamics.J_eq_spin_sum_sub_boundary` :
  `σ_q·J q U = Σ_{n ≤ e^U} μ(n) n^{−σ_q} − M(⌊e^U⌋) e^{−σ_q U}` (`U ≥ 0`).
- `FTNDynamics.sum_f_shift_eq_one` : `Σ_{m ≤ e^U} f(u − log m) = 1` for `0 ≤ u ≤ U`
  (this is `Σ_{m≤x} M(x/m) = 1`).
- `FTNDynamics.sum_decay_mul_J_shift`, `tendsto_sum_decay_mul_J_shift` :
  `Σ_{m ≤ e^U} m^{−σ_q} J q (U − log m) = (1 − e^{−σ_q U})/σ_q → 1/σ_q`.
- `FTNDynamics.J_eq_tallyHorizon_bornBy`, `tallyHorizon_insert_eq_shift`,
  `tallyHorizon_insert_eq_damped_add_tail` : the prime-birth (truncated Euler product)
  form of `J`, with factor `(1 − p^{−σ_q})²` per newly born prime plus boundary tails.
- `FTNDynamics.J_two_eq_harmonic_spin_sub_boundary` : `J 2 U = Σ_{n≤e^U} μ(n)/n − M(⌊e^U⌋)e^{−U}`.

### Prebuilt libraries on the search `LEAN_PATH`

- **Prime Number Theorem** (`import PrimeNumberTheoremAnd.Erdos970.Consequences`, namespace
  `Erdos970`), audited standard axioms: `Erdos970.mu_pnt` (`Σ_{n<⌊x⌋} μ(n) = o(x)`),
  `Erdos970.mu_pnt_alt` (`Σ_{n<⌊x⌋} μ(n)/n = o(1)`), `Erdos970.M_isLittleO`.
- **`OAI` library** (`import OAI.NumberTheory.DirichletL.Nonvanishing`):
  `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re : 7/8 < s.re → riemannZeta s ≠ 0`
  (also `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re` for every
  Dirichlet L-function). Axiom audit of the compiled library: standard axioms only; source
  scan: no `sorry`/`axiom`/`native_decide`. Its closure is 2,943 modules / 493k lines and
  an independent kernel replay is running (`ledger/replay-OAI.NumberTheory.DirichletL.Nonvanishing.jsonl`).
  Treat it as the strongest available unconditional input, and say so whenever a result
  depends on it.
- **Repo iterations 041–048** (rebuilt by `tools/build_chain.py`; `import Results`,
  namespace `LittlewoodResults`; definitions in `ClassBound`, `NoPriors`, `ClassRH`):
  `NoPriors.M N = Σ_{n≤N} μ(n)`, `ThetaBound θ f := ∀ ε>0, ∃ C, ∀ N≥1, |f N| ≤ C·N^{θ+ε}`,
  `zeroFreeAbove_iff_classBound θ : ZeroFreeAbove θ ↔ ThetaBound θ M` (`1/2 ≤ θ < 1`),
  `mertens_seven_eighths : ThetaBound (7/8) M`, `RH_iff_classBound : RiemannHypothesis ↔ EpsilonBound M`.

## 3. Where the frontier actually is

- **G ⟺ RH.** `G → RH` is the bridge above. `RH → G` follows from Littlewood's theorem
  (`RH_iff_classBound`) and `ftn_spin_horizon_convergence_of_spin_bound`. There is no slack:
  G is RH in another notation, not a weaker statement.
- **G is a ladder of zero-free half-planes.** Instance `q` is (up to endpoint effects)
  "no zeros with `Re s > 1/2 + 1/q`":

  | q | 2 | 3 | 5 | 7 | 11 | 13 | → ∞ |
  | --- | --- | --- | --- | --- | --- | --- | --- |
  | `σ_q = 1/2+1/q` | 1 | 0.8333 | 0.7 | 0.6429 | 0.5909 | 0.5769 | 1/2 |

- **Current unconditional abscissa in this workspace: 7/8 = 0.875** (the `OAI` theorem),
  giving `M(x) = O(x^{7/8+ε})`. That closes rung `q = 2` only (as does PNT). Rung `q = 3`
  needs a zero-free half-plane `Re s > θ` for some `θ < 5/6`. Nothing in this workspace,
  and nothing I know in the literature, gives that.
- Known hard limits: `M(x) = Ω±(√x)` and Mertens' conjecture `|M(x)| ≤ √x` is false
  (Odlyzko–te Riele). Any argument proving more than `M(x) = O(x^{1/2+ε})`, or convergence
  at an abscissa `≤ 1/2`, is wrong.
- Numerics (`numerics/common.py`, to 10^7): for q = 2,3,5,7,11,101,1009 the curve
  `J q (log x)` sits at the forced value `1/(σ_q ζ(σ_q))` with shrinking oscillation.
  Consistent with RH; evidence, not proof.

## 4. Rules (repo `AGENTS.md` plus this search)

1. No `sorry`, `admit`, `axiom`, `native_decide`, or assumed open conjecture. A lemma counts
   as proved only when `python3 n/experiments/math/rh-search/tools/leancheck.py FILE` prints `CLEAN`
   and its `#print axioms` lines show only `propext, Classical.choice, Quot.sound`.
   End every Lean file with `#print axioms` for each headline declaration.
2. Do not weaken, restate, or re-parametrize G and call it closed. Do not register new
   targets in `n/checker/benchmarks/math.json`. Unfinished proofs stay visibly unfinished.
3. Say "proved" only for CLEAN Lean; "classical theorem" with a precise citation;
   "numerically consistent up to N" for numerics; otherwise "unproved". Never upgrade.
4. A route that would prove G, or any single rung `q ≥ 3`, proves a zero-free half-plane.
   Hold it to that standard: assume it is wrong until every step is CLEAN in Lean.
5. Write only under `n/experiments/math/rh-search/`. Scratch Lean goes in
   `docs/rh-search/lean/scratch/<your-label>/`.
6. Shell: this session only accepts **simple commands run from the worktree root**
   (no `cd`, no loops, no heredocs, no `&&` chains). Create files with the Write tool and
   run them, e.g. `docs/rh-search/.venv/bin/python docs/rh-search/numerics/x.py`.
7. Machine is shared (10 cores, 24 GB). Numerics: stay ≤ 10^7 unless essential, < 2 GB RAM,
   < 5 minutes. Lean: always through `leancheck.py` (it queues compilations).
8. Web search is allowed for literature; never put the user's name, repository name, or
   file contents into a query.

## 5. Tools

- `python3 n/experiments/math/rh-search/tools/leancheck.py FILE.lean [--keep] [--info]`
  compile + audit one file. `--keep` stores the `.olean` so others can `import <Stem>`.
- `docs/rh-search/.venv/bin/python` has numpy, scipy, mpmath, sympy.
  `numerics/common.py`: `tables(n)` → `(mu, M, primes)`, `J_curve(q, mu, M)`,
  `J_limit_if_convergent(q)`, `tally(S, n_max)`. Add `sys.path.insert(0, "n/experiments/math/rh-search/numerics")`.
- Lean idioms: `open FTN Filter Topology MeasureTheory Set` and `open scoped FTN.Syntax`
  give the `ε↑(t·τ)` notation; `RHBridgeProof.decay_grown_eq_exp` and
  `RHBridgeProof.f_eq_walk_exp` turn FTN expressions into `Real.exp` / `N.walk`.

## 6. Refutation battery (apply to every candidate argument)

- **T1 zero-free test.** If the argument closes a rung `q ≥ 3`, name the exact place where
  it does something no existing method does. "Nowhere in particular" means it is wrong.
- **T2 deleted-births test.** Replace the births (all primes) by all primes except a set `T`
  with `Σ_{p∈T} 1/p = ∞` (e.g. `p ≡ 1 mod 4`). Then `Σ classArrow·n^{-s} =
  ζ(s)^{-1}·∏_{p∈T}(1−p^{-s})^{-2}` has a pole at `s = 1` and the walk grows linearly. If the
  argument never uses that *every* prime is born, it proves a false statement.
- **T3 convolution test.** `Σ_{m≤x} M(x/m) = 1` and its relatives encode `ζ·ζ^{-1} = 1`; they
  hold whatever the zeros are. An argument resting only on such identities cannot see zeros.
- **T4 parity test.** Sieve weights cannot separate even from odd numbers of prime factors.
- **T5 Ω test.** Does the conclusion contradict `M(x) = Ω±(√x)` or the forced limit
  `1/(σ_q ζ(σ_q))`?
- **T6 numerics.** Every intermediate inequality or identity checked on the tables.
- **T7 circularity.** Is any assumed bound already equivalent to (or stronger than) the rung?
