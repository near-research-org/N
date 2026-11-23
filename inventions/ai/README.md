# Research AI: Continual Learner Architecture & Foundations

This directory houses the formal specification, priorless binary N3D implementation, efficiency foundations, and research loop artifacts migrated from sibling repository `N1` (`../N1`).

---

## 1. Priorless Binary N3D Continual Learner (`learner.n`, `Learner.lean`, `LearnerModel.lean`)

Active FTN theory is strictly expressed in priorless binary `N3D` v1 format. The continual learner specification and floor proofs from N1 have been encoded into `inventions/ai/learner.n`:

- **Binary Source of Truth**: `inventions/ai/learner.n` (162 bytes, magic `\x89N3D\x01`).
- **Historical Bend 2 Verification**: Checked by `bend inventions/n/bend/main.bend legacy-check inventions/ai/learner.n` (8/8 runs hold cleanly).
- **Historical Lean 4 Transpilation**: Transpiled by `bend inventions/n/bend/main.bend legacy-transpile inventions/ai/learner.n inventions/ai/Learner.lean`.
- **Lean 4 Compilation**: Verified with zero `sorry` and zero custom axioms in `Learner.lean` and `LearnerModel.lean`.

### Learner Runs Formalized
1. `run_1`: Unit budget existence ($B = 1$).
2. `run_2`: Budget $B = 2$ existence.
3. `run_3`: Arbitrary parameterized budget mint $B$ existence.
4. `run_4` (`floor_learner_burns`): A learner with budget 1 can burn down to empty budget 0.
5. `run_5` (`floor_learner_lives`): A learner with budget 2 burning 1 tick remains alive with budget 1.
6. `run_6` (`lstep_burn`): Parameterized budget dissipation ($B+1 \vdash B$).
7. `run_7` (`lstep_buy`): Receipt acquisition through external kernel settlement ($B+1, X \vdash B, L \cdot X$).
8. `run_8` (`zero_drift_sovereignty`): Architectural invariant: **"The door is not in the building."** Receipts have no internal constructor; hallucination is unbankable.

---

## 2. Theoretical Foundations (`foundations/`)

Migrated from `N1/foundations/`:

1. **`094-search/`**:
   - `Search.lean`: Formal statement of Near's Search Conjecture (NSC) over Mathlib's polynomial-time Turing computability. Integrated into `experiments/math/PvsNP/Search.lean`.
   - `README.md`: Analysis of the computational clock hierarchy, classical bridge connecting NSC to $P \neq NP$ via factorization certificates in $\text{NP} \cap \text{coNP}$, and refutation of naive GRH $\implies P \neq NP$ links.
2. **`096-learner/`**:
   - The Six Efficiency Foundations:
     - **$F_A$ (Blum Speedup)**: Dominance up to constants and tight against the wall.
     - **$F_B$ (Levin Search Baseline)**: Proof search as Levin search re-weighted by settlement history.
     - **$F_C$ (Wall-Tight Regret)**: Regret decomposition into unlearned structure and irreducible fair residue.
     - **$F_D$ (Submodular Greedy Choice)**: Nemhauser-Wolsey-Fisher $(1 - 1/e)$-optimality of greedy lemma choice.
     - **$F_E$ (Frontier Theorem)**: Curriculum is a soundness constraint forced by prerequisites.
     - **$F_F$ (Wealth Identity / MDL)**: Prediction is compression; log-loss equals ledger codelength.
3. **`097-market/`**:
   - Empirical laws of proof search and endogenous pricing:
     - Multiplicative compounding of pricing $\times$ banking (41/41 targets cleared).
     - Lowest-bidder scheduling killing birth-order variance (SD 9.6 $\to$ SD 1.15).
     - Stranded budget recovery via commons pool (+7 wealth).
     - Bureaucracy curve: harmless below $J \approx 200$, bends at $J \ge 1000$; citation burn restores the $J=0$ baseline.
     - In-model economic laws: carrying cost of wealth, sequencing law (ancestor over leaf), value as citation count, strip as growth rate, efficient mint hypothesis.
4. **`continual-learning.md`**:
   - Expressibility and algebra notes on proof prime-factorization.

---

## 3. Autonomous Prover Loop & Cradle (`loop/`)

Migrated from `N1/loop/`:

- **Labeller**: `loop/check.py` — loads candidate modules, invokes the prover kernel, checks small-tick counterexamples, writes `LABELS.md`.
- **Extraction & Chaining**: `loop/library.py`, `loop/connect.py`, `loop/connect_imp.py`, `loop/bridge_nat.py`.
- **REPL & Cradle**: `loop/cradle/` — unsupervised player (`baby.py`) and goal provers across Metamath and N.
- **Market Simulation**: `loop/market/` — multi-agent proof market simulations with lowest-bid scheduling and budget pooling.
- **Corpus Metadata**: `loop/BIRTHS.md`, `loop/LIBRARY.md`, `loop/README.md`.

---

## 4. Banked Theorems Census (`banked_theorems/`)

All 56 verified theorem files across the 25 research rounds have been preserved:
- `000-demo/` (2): `loop.one.plus.one.n`, `loop.tick.three.n`
- `018-qreel-first/` (6): `arrows.at.home.n`, `qreel.start.two.n`, `roll.start.n`, `rot.pair.bal.n`, `tbal.single.pair.n`, `tpull.start.bal.n`
- `019-learner-floor/` (2): `floor.learner.burns.n`, `floor.learner.lives.n`
- `020-frontier/` (18): `f1.qreel.q2.n`, `f1b.qreel.q3..q6.n`, `f2.tick.3..8.n`, `f3.plus.1..5.n`, `f4.reel.zero.n`, `f4.tmert.zero.n`
- `021-learning-curve/` (28): `t.plus.1..10.n`, `t.qreel.q2..10.n`, `t.tick.3..11.n`
