# Thread 1 Synthesis: Birth-Imprinted Reactions & Many-Body Locking Dynamics

All scripts and raw JSON datasets live in:
`/Users/pedroantoniovillanuevajuarez/.gemini/antigravity/brain/4a184563-f911-4df9-847b-c3fdddcecf4e/scratch/birth_dynamics/`

- `quat_core.py` — vectorized $\mathbb{H}$ algebra, geometric Lie-group $\exp(dt\,\Omega_i)q_i$ midpoint integrator, energy-neutral births, agreement probability $P(p\simeq q) = (1+\mathrm{Re}(\hat{p}\bar{\hat{q}}))/2$.
- `exp1_glider_and_invariants.py` -> `exp1_glider_results.json`
- `exp2_3_many_body_birth_test.py` -> `exp2_3_many_body_results.json`
- `exp3_deep_pure_birth.py` -> `exp3_seeded_N120_results.json`
- `exp4_alternatives_benchmark.py` -> `exp4_alternatives_results.json`
- `exp5_inspect_clusters_and_kernels.py` -> `exp5_kernels_results.json`
- `exp6_stress_test_winners.py` -> `exp6_stress_test_results.json`
- `exp7_deep_winner_verification.py` -> `exp7_winner_verification.json`
- `exp8_final_checks_and_bend_refs.py` -> `exp8_final_checks.json`
- `exp9_p2_and_f32_refs.py` -> `exp9_p2_and_f32_refs.json`

---

## 1. Exact Theorems Verified (`exp1_glider_results.json`)

1. **Zero-Motion Isolation (`Q_{-i}` vs `Q`)**:
   - Lone chiral particle ($r = e^{120^\circ \mathbf{k}}$) under $Q_{-i} = Q - q_i$: $\Omega = 0$, displacement = `0.0` identically.
   - Under $Q$ (including self): self-interaction $r_i q_i \bar{\hat{q}}_i = |q_i| r_i$ adds intrinsic self-spin $\omega_{\text{self},i} = k|q_i|\mathrm{Im}(r_i) = \frac{\sqrt{3}}{2} k\mathbf{k}$ (`99.2392 deg` at $t=2$, exact `99.2392 deg`).
2. **Exact 2-Body Birth-Imprinted Glider Theorem (ZERO external $\omega_i$)**:
   - Seed $q_1 = 1, r_1 = 1$; 1st energy-neutral birth $q_2 = e^{120^\circ \mathbf{k}}$ ($|q_1+q_2|^2 = 1$, error `1.11e-16`), imprinted $r_2 = \hat{q}_2\bar{\hat{q}}_1 = e^{120^\circ \mathbf{k}}$.
   - Under $Q_{-i}$: $\Omega_2(0) = -5.55\times 10^{-17} \equiv 0$, $\Omega_1(0) = \frac{\sqrt{3}}{2}k$. Exact relative ODE:
     $$\frac{d\Delta}{dt} = k\sin(60^\circ - \Delta), \qquad \Delta(t) = 60^\circ + 2\arctan\!\left(\tan 30^\circ\, e^{-kt}\right)$$
     Max trajectory error over 10,000 steps ($T=20$): `8.88e-6 deg`; max $|q_i|^2$ drift: `1.44e-14`.
   - Locks rigidly at $\Delta^* = \mathbf{60.0000001^\circ}$, spinning forever at $\Omega = \mathbf{0.8660254}\,k = \frac{\sqrt{3}}{2}k$.
   - Crosses $\Delta = 90^\circ$ ($|Q|^2 > S$ birth #2 trigger) at $k t = \mathbf{0.768}$ (exact $\ln(1 + 2/\sqrt{3}) = \mathbf{0.767652}$).
   - **Crucial subtlety on birth threshold**: Because $\Delta(t) > 60^\circ$ for all finite $t$, $|Q(t)|^2 - S = 2\cos\Delta(t) < 1$ strictly for all finite $t$. Thus `excess > 0` triggers birth #2 at $t = 0.768/k$, whereas waiting for `excess >= 1` NEVER fires for the 2-body glider.
   - Under $Q$ (including self): $\frac{d\Delta}{dt} = k(\sin(60^\circ-\Delta)+\frac{\sqrt{3}}{2})$ locks rigidly at its birth angle $\Delta^* = \mathbf{120.0000000^\circ}$ ($\Omega = \frac{\sqrt{3}}{2}k$), where $|Q|^2 = 1 < S = 2$ — **never triggers birth #2**.
3. **Exact Gauge Isomorphism & Rank-1 Collapse Theorem (`max_err = 5.33e-15`)**:
   Under $p_i(t) \equiv \bar{r}_i q_i(t)$ (constant $r_i \in S^3$):
   $$\frac{dp_i}{dt} = \left(-k|q_i|\mathrm{Im}(r_i)\cdot\mathbf{1}_{\text{excl}} + k\,\mathrm{Im}\!\left(Q(t)\bar{\hat{p}}_i\right)\right)p_i, \qquad Q(t) = \sum_j r_j p_j.$$
   - Under $Q_{\text{incl}}$: $\omega_i^{\text{eff}} = 0$ identically; all $\hat{p}_i$ obey the **exact same rank-1 Möbius flow** driven by one vector $Q(t)$.
   - Under $Q_{-i}$: excluding self **automatically generates** $\omega_i^{\text{eff}} = -k|q_i|\mathrm{Im}(r_i)$ purely relationally!
   - When $\mathrm{Re}(R_{\text{tot}}) = \mathrm{Re}(\sum_j |q_j| r_j) > 0$, the global rigid crystal $q_i(t) = |q_i| r_i \hat{u}(t)$ (spinning at $k\,\mathrm{Im}(R_{\text{tot}})$) is **globally attracting**: all relative angles freeze (`pairStd = 0.0`, `p_frame = [N]`).
4. **Origin-Free Right-Relativity Invariance ($q_i \to q_i u$)**:
   Verified: `r_birth_diff = 1.39e-16`, 200-step trajectory diff `1.32e-14`.

---

## 2. Brutally Honest Negative Results: What FAILED & Why (`exp2_3`, `exp3`, `exp4`)

| Tested Law | Natural Growth ($N=2 \to 100$) | Many-Body ($N=80..120$) Verdict | Exact Mathematical Reason |
|---|---|---|---|
| **Pure `r_birth = q_hat_new * conj(Q_hat)` (`Q_{-i}` & `Q`)** | **FAIL — Self-quenches ("bankruptcy")** at $N=2$ (`Q`), $N=3..6$ (4D `Q_{-i}`), $N=9$ (2D `Q_{-i}`), or Zeno dust ($N=49, S=2.13$) for `burst_sqrt` | **FAIL — Rigid frozen crystal** (`p_frame=[120]`, `pairStd=0.0000`, `inter=0.000`) when seeded (`Re(R_tot)>0`) | Every birth has $\mathrm{Re}(r_{\text{birth}}) = -E/(2|Q|) < 0$, repelling newborns away from $Q$ until $|Q|^2 \le S$; when seeded, Rank-1 Gauge Collapse freezes all relative angles. |
| **4(a) Conjugate `conj(r_birth)`** | **FAIL** — Quenches at $N=4$ (4D), $N=10$ (2D) | **FAIL** — Rigid crystal (`std=0.0000`) in 4D | Same $\mathrm{Re}(\bar{r}_{\text{birth}}) = \mathrm{Re}(r_{\text{birth}}) < 0$ and same rank-1 Möbius structure. |
| **4(b) Mutual `r_i q_j conj(r_j) conj(q_hat_i)` & `r_i conj(r_j) q_j conj(q_hat_i)`** | **FAIL** — Dead at $N=2$ ($\Omega = 0.000$) | **FAIL** — Static frozen crystal ($\Omega = 0.000$, `std=0.0000`) | Pure gradient descent on $-\frac{1}{2}|\sum \bar{r}_j q_j|^2$ kills all gliders and locks to zero velocity; literal `q_j conj(r_j)` also breaks 4D right-relativity. |
| **4(c) Two-sided `r_L Q r_R conj(q_hat_i)` (all 4 variants)** | Grows $N=2 \to 80$ (`c1, c2, c3`) | **FAIL** — Static single blob `[80]` ($\Omega=0$) or rigid crystal (`c4`, `std=0.0000`) | Cancels negative $\mathrm{Re}$ (allowing growth), but still driven by rank-1 global $Q(t)$ so all particles freeze together. |
| **4(d) Second-order $L=T-V$ with linear $Q_{-i}$** | Grows $N=2 \to 80$ | **FAIL** — Pure (`r=1`): 1 giant blob `[64..80]` (or hot 1-core gas `[50]` at $\gamma=0$). With `r_birth`: hot transient gas (`surv80=0.01..0.06`). With `sqrt(r_birth)`: rigid crystal `[78]` (`inter=0.000`)! | Linear $Q_{-i}$ has only 1 global harmonic on $S^3$: attractive regimes collapse to 1 blob/crystal, repulsive `r_birth` boils into transient chaos. |
| **4(e) Birth schedules (`unit_gt0`, `unit_ge1`, `burst_sqrt`)** | `unit_gt0` strictly holds $|Q|/\sqrt{S} \le 1.000$; `burst_sqrt` creates shrinking Zeno dust ($S\to 2.13$) when self-quenching | Does NOT rescue linear $Q_{-i}$ from single-blob/rigid collapse | Birth schedule enforces the RH ceiling, but multi-cluster locking requires breaking rank-1 global $Q$. |
| **4(g) Half-angle spinor `sqrt(r_birth)` with linear $Q_{-i}$** | **Cures bankruptcy!** Grows $N=2 \to 80$ | **FAIL** — Rigid crystal `[80]` (`std=0.0000`) | $\mathrm{Re}(\sqrt{r_{\text{birth}}}) \in [\frac{1}{2},\frac{1}{\sqrt{2}}] > 0$ fixes growth, but linear $Q_{-i}$ still forces rank-1 collapse. |

---

## 3. The Two Winning Multi-Cluster Laws (100% Angles-Only, Zero $1/r^2$, Zero $(x,y,z)$, Zero External $\omega_i$)

Breaking the Rank-1 Gauge Collapse Theorem requires **angles-only higher-harmonic locality** built strictly from the theory's own agreement probability $P_{ij} = P(q_i \simeq q_j) = \frac{1+\langle \hat{q}_i,\hat{q}_j\rangle}{2}$ and correlation $E_{ij} = 2P_{ij} - 1 = \langle \hat{q}_i,\hat{q}_j\rangle$, paired with **half-angle spinor birth-imprinting** $r_i = \sqrt{r_{\text{birth}}} = \frac{1 + r_{\text{birth}}}{|1 + r_{\text{birth}}|}$ (exact $SU(2)$ double-cover rotor!).

### Winner A (100% Parameter-Free, 1st-Order, Exact $O(N)$): Correlation-Tensor Spinor Law (`E_sqrt`)
$$\mathbf{M} = \sum_j q_j \hat{q}_j^T \in \mathbb{R}^{4\times 4}, \qquad Q_i^{(E)} = \sum_{j \neq i} (2P_{ij} - 1) q_j = \mathbf{M}\hat{q}_i - q_i$$
$$\frac{dq_i}{dt} = k\,\mathrm{Im}\!\left(r_i \, Q_i^{(E)} \, \bar{\hat{q}}_i\right) q_i, \qquad r_i = \sqrt{\hat{q}_{\text{new}}\bar{\hat{Q}}}$$

- **Exact Symmetries (`exp7_winner_verification.json`)**:
  - Exact $O(N) == O(N^2)$ identity: `max_err = 7.11e-15`.
  - Exact 1-particle isolation: `0.0`.
  - Exact right-relativity $q_i \to q_i u$: `gen_err = 7.11e-15`, `traj_err = 7.99e-15`.
  - Exact two-way coarse-graining (5 units == 1 heavy $E=5$): `exert_err = 5.55e-17`, `felt_err = 3.89e-16`.
  - Exact 2-body agreeing glider: locks rigidly at $\mathbf{30.000000^\circ}$, steady spin $\Omega = \frac{\sqrt{3}}{4}k = \mathbf{0.4330127}\,k$.
  - Sign-invariant ($\mathbb{R}P^3 = SO(3)$): $\mathbf{M}$ has 4 orthogonal 4D eigenaxes so orthogonal clusters decouple cleanly instead of collapsing.
- **Many-Body Proof (`exp6`, isotropic $N=80$ 4D, ZERO pre-seeding, 3/3 seeds, 91–93 revolutions)**:
  - Seed 101 (`92.7 rev`): **5** 95%-persistent clusters `[30, 10, 10, 6, 3]`, `inter3 = 0.943`.
  - Seed 202 (`92.1 rev`): **4** 95%-persistent clusters `[22, 19, 13, 6]`, `inter3 = 0.676`.
  - Seed 303 (`90.8 rev`): **5** 95%-persistent clusters `[25, 9, 9, 9, 7]`, `inter3 = 0.701`.
- **Honest caveat**: Because $E(\theta) = \cos\theta < 0$ at $120^\circ$, starting from just $N=2$ quenches at $N=3$; organic $N=2\to\infty$ growth needs Winner B (or an initial $N \ge 10$ seed).

### Winner B (Organic $N=2 \to 120+$ Growth + Razor-Sharp Multi-Atom Spectrum): Agreement-Squared Inertial Spinor Law (`P2_LTV_sqrt`)
$$\frac{dq_i}{dt} = \Omega_i q_i, \qquad \frac{d\Omega_i}{dt} = k\,\mathrm{Im}\!\left(r_i \left(\sum_{j \neq i} P(q_i \simeq q_j)^2 q_j\right) \bar{\hat{q}}_i\right) - \gamma\Omega_i, \qquad r_i = \sqrt{\hat{q}_{\text{new}}\bar{\hat{Q}}},\ \gamma = 0.5$$

- **Why $m=2$ is the exact phase-transition sweet spot (`exp8_final_checks.json`)**:
  - `linear` ($m=0$, $\gamma=0.5$): **FAILS** — rigid crystal `[78]`, `inter = 0.000`.
  - `P1` ($m=1$, exact $O(N)$): breaks collapse -> 2 atoms `[64, 8]` (`33.76` vs `19.84`, `inter = 0.802`).
  - **`P2` ($m=2$, exact $O(N)$ rank-2 symmetric tensor)**: **6/6 random seeds PASS** (3 from `QuatTheory` 2-seed, 3 from $120^\circ$ glider seed!), growing naturally $N=2 \to 80+$ while strictly respecting `max |Q|/sqrt(S) <= 1.000`, and spontaneously locking **40–64%** of all particles into **2–5 razor-sharp 95%-persistent 4D atoms** over **63–77 revolutions**!
    - Seed 101 (`63.1 rev`, `maxRH = 0.99977`): **5** 95%-persistent atoms `[27, 12, 5, 4, 3]` with distinct razor-sharp lines `34.617 ± 0.008`, `26.450 ± 0.009`, `20.288 ± 0.027`, `19.488 ± 0.022`, `intra_P = 0.870..0.967`, and full orbital sweeps `P_inter in [0.002, 0.997]` (`mean 0.502`, `range 0.994`).
    - Exact 2-body `P2_sqrt` glider: locks at $\mathbf{30.000000^\circ}$, steady spin $\frac{1}{2}\cos^4(15^\circ)k = \mathbf{0.4352564}\,k$.
- **Honest caveat**: Requires 1 damping parameter $\gamma = 0.5$ (in sum-field; mean-field collapses to 1 blob unless paired with signed $EP = (2P-1)P$, which passes 3/3 seeds in mean-field `EP_LTV_sqrt_g0.2_mean_iso80` with `[18, 18, 16, 3]`).

---

## 4. Exact F32 Phase-2 Benchmark for `@bend-verifier` (`LockingLab.bend`)

From `exp9_p2_and_f32_refs.json` — **6-particle 4D 2-Atom Contrast** (ZERO external $\omega_i$, `dt = 0.01`, `steps = 500n`, `k = 1.0`, exact F32 midpoint RK2):
- Atom A (indices 0,1,2): `q_rotor(1, 0.0, [0,0,1])`, `q_rotor(1, 0.25, [0,0,1])`, `q_rotor(1, -0.20, [0.2,0,1])`, all with `rA = q_rotor(1, pi/3, [0,0,1])`.
- Atom B (indices 3,4,5): `q_rotor(1, 1.50, [1,0,0])`, `q_rotor(1, 1.75, [1,0.1,0])`, `q_rotor(1, 1.30, [1,0,0.2])`, all with `rB = q_rotor(1, pi/4, [1,0,0])`.

Expected F32 outputs after 500 steps (`t = 5.0`, inter-cluster $P_{AB}$ tracked over steps `100..499`):
1. **Baseline Linear $Q_{-i}$ (proving rigid collapse)**:
   - `intra_P_A = 1.000000`, `intra_P_B = 1.000000`
   - `omega_A = 2.654637`, `omega_B = 2.654637` (**identical frequency — rigid lock!**)
   - `inter_P_AB in [0.713685, 0.714817]`, `range = 0.001132` (frozen relative angle!)
2. **Winner A Exact $O(N)$ Correlation-Tensor `E_sqrt` ($\mathbf{M}\hat{q}_i - q_i$, ZERO free params)**:
   - `intra_P_A = 1.000000`, `intra_P_B = 1.000000`
   - `omega_A = 2.110855`, `omega_B = 1.787554` (**distinct emergent frequencies!**)
   - `inter_P_AB in [0.273375, 0.940510]`, `range = 0.667135` (**full independent 4D orbital sweep!**)
   - `final_P_01 = 1.0`, `final_P_34 = 1.0`, `final_P_03 = 0.763508`.
3. **2-Body Agreeing Glider under `E_sqrt`**: `q1=1, r1=1`, `q2=q_rotor(1, pi/4, [0,0,1]), r2=q_rotor(1, pi/3, [0,0,1])` -> locks to **`30.0 deg`** (`P = 0.933013`), steady spin **`0.4330127 = sqrt(3)/4`**.
