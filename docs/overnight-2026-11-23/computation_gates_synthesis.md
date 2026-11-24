# Thread 2 Synthesis: Computation, Game-of-Life Dynamics & True Arithmetic from Locked Quaternions

All scripts and JSON datasets live in:
`/Users/pedroantoniovillanuevajuarez/.gemini/antigravity/brain/4a184563-f911-4df9-847b-c3fdddcecf4e/scratch/computation_gates/`
- `quat_core.py` — 64-bit quaternion algebra & exact Lie-group midpoint integrators (Variant A `A_excl`/`A_incl`, Variant B1 `B1_gauge`, Variant B2 `B2_rconj`).
- `exp1_monotone_and_gates.py` / `exp1_monotone_and_gates.json` — Monotone Impossibility, single gates, composability, crosstalk, frequency bands, 4-NAND XOR, and Gauge-Reducibility No-Go Theorem.
- `exp2_arithmetic.py` / `exp2_arithmetic.json` — Genuine dynamical addition ($2+3=5$, $3-2=1$) and multiplication ($2\times 3=6$, full 16-row 2-bit $\times$ 2-bit binary multiplier).
- `exp3_glider_collisions.py` / `exp3_glider_collisions.json` — 2-glider collision phase diagram in 2D and full 4D.
- `exp4_glider_extras.py` / `exp4_glider_extras.json` — Live birth catalysis, anti-aligner glider eater, mismatched chiralities.
- `exp5_unclamped_xor_and_bend_specs.py` / `exp5_unclamped_and_bend_specs.json` — Unclamped symmetric-bond stress test & exact Bend 2.0.29 F32 reference specs.

Zero repo files modified; zero $(x,y,z)$ coordinates; zero $1/r^2$; zero bolted-on $\omega_i$; zero Python post-processing arithmetic tricks.

---

## 1. Two Exact No-Go Theorems & Minimal Turing-Complete Reaction Set

### Theorem 1 (Monotone Impossibility of Pure Aligners $r_i \equiv +1$)
For **any** two distinct unit states $q_0 \neq q_1 \in S^3$, **any** 4D bias $Q_{\text{bias}} \in \mathbb{H}$, and **any** positive input masses $E_a > 0$, a pure-aligner output ($r_{\text{out}} = +1$) settles to $\hat{q}_{\text{out}}^* = \widehat{Q_{\text{ext}}(x)}$ where $Q_{\text{ext}}(x) = Q_0 + (\sum_a E_a x_a) v$ ($v = q_1 - q_0$).
1. **NOT Impossibility:** Let $D(q) = P(q \simeq q_1) - P(q \simeq q_0) = \frac{1}{2}\hat{q}\cdot v$. By Cauchy-Schwarz:
   $$\frac{\partial D}{\partial s} = \frac{1}{2}\frac{\|v\|^2 \|Q_{\text{ext}}\|^2 - (Q_{\text{ext}}\cdot v)^2}{\|Q_{\text{ext}}\|^3} \ge 0 \quad \text{identically!}$$
   Thus $D(1) \ge D(0)$ ALWAYS. Numerically across 300 random 4D trials: $\min(D(1)-D(0)) = +0.004733$, **0/300 NOT**.
2. **XOR Impossibility:** Since $Q(0,0) + Q(1,1) = Q(0,1) + Q(1,0)$, for **any** readout axis $u \in S^3$:
   $(Q(0,0)\cdot u) + (Q(1,1)\cdot u) = (Q(0,1)\cdot u) + (Q(1,0)\cdot u)$.
   Hence $P(0,1) > 0.5 \land P(1,0) > 0.5$ and $P(0,0) < 0.5 \land P(1,1) < 0.5$ is mathematically impossible (**0/300 XOR**; best antipodal margin $= -0.050419$).
3. By Post's Functional Completeness Theorem, wiring arbitrarily many pure-aligner gates only produces monotone functions (COPY, MAJORITY, AND, OR) — **NOT Turing-complete**.

### Theorem 2 (Gauge-Reducibility No-Go Theorem for Variant B1 & 4D Relativity Failure of Variant B2)
Compare the three reaction laws:
- **Variant A (asymmetric / chiral birth law):** $\Omega_i = k\,\operatorname{Im}(r_i (\sum_j W_{ij} q_j)\bar{\hat{q}}_i)$ (`A_excl` / `A_incl`)
  - 4D origin-free relativity ($q_i \to q_i u$): **EXACT** (`diff = 9.81e-16` for chiral 4D $r_i$).
  - Supports self-spinning gliders, 2-stage global composition, AND full composable 4-NAND = XOR.
- **Variant B1 (4D gauge-covariant):** $\Omega_i = k\,\operatorname{Im}(r_i (\sum_j W_{ij} \bar{r}_j q_j)\bar{\hat{q}}_i)$
  - 4D origin-free relativity: **EXACT** (`diff = 9.65e-16`).
  - **CRITICAL NO-GO:** Under the local gauge map $\tilde{q}_i := \bar{r}_i q_i$, the dynamics reduces **IDENTICALLY** to pure ferromagnetic alignment $d\tilde{q}_i/dt = k\,\operatorname{Im}((\sum_j W_{ij}\tilde{q}_j)\bar{\hat{\tilde{q}}}_i)\tilde{q}_i$!
  - Consequently, Variant B1: (i) kills self-spinning gliders ($\Omega \equiv 0$, static $120^\circ$ equilibrium), (ii) fails 2-stage global `NAND -> NOT = AND`, and (iii) **collapses the entire 4-NAND XOR circuit to monotone-inverted NAND (`P = [1.0, 1.0, 1.0, 0.0]`)** regardless of whether $W_{ij}$ is symmetric or directed!
- **Variant B2 (literal right-conj `r_i * q_j * conj(r_j) * conj(q_hat_i)`):**
  - Identical to B1 for real $r_j \in \{+1, -1\}$ or 2D $\mathbb{C}$, but **BREAKS 4D origin-free relativity** for chiral 4D $r_j$ (`diff = 1.7457` under $q_i \to q_i u$ because $u \bar{r}_j \bar{u} \neq \bar{r}_j$)!

**Minimal Turing-Complete Reaction Set:** $\{r = +1\text{ (aligner)},\ r = -1\text{ (anti-aligner / }180^\circ\text{ inverter)}\}$ under **Variant A** (`A_excl`)!

---

## 2. Continuous-to-Discrete Logic Gates, Composability & Crosstalk Truth Tables

Encoding: antipodal reference $u \in S^3$ (`q_true = +u`, `q_false = -u`), generic tilted 4D initial output ($P_{\text{init}} \approx 0.5$).

### Single Gates in 100% Global All-to-All $Q_{-i}$ (`A_excl` and `B1_gauge` both pass)
| Gate | Reaction $r_{\text{out}}$ | Bias | `(0,0)` / `0` | `(0,1)` / `1` | `(1,0)` | `(1,1)` | Relativity diff |
|---|---|---|---|---|---|---|---|
| **NOT** (pinned) | $-1$ | none | `1.000000` (1) | `0.000000` (0) | — | — | `<1e-15` |
| **NOT** (unclamped $M=10$) | $-1$ | none | `0.994107` (1) | `0.009513` (0) | — | — | `P(out~=in)=0.000000` |
| **AND** | $+1$ | $-u$ | `0.000000` (0) | `0.000000` (0) | `0.000000` (0) | `1.000000` (1) | `1.50e-15` |
| **OR** | $+1$ | $+u$ | `0.000000` (0) | `1.000000` (1) | `1.000000` (1) | `1.000000` (1) | `8.92e-16` |
| **NAND** | $-1$ | $-u$ | `1.000000` (1) | `1.000000` (1) | `1.000000` (1) | `0.000000` (0) | `5.42e-16` |
| **NOR** | $-1$ | $+u$ | `1.000000` (1) | `0.000000` (0) | `0.000000` (0) | `0.000000` (0) | `1.26e-15` |

### Composability & Brutal Crosstalk Audit
1. **2-Stage Serial Composition (`NAND -> NOT = AND`) in 100% Global All-to-All $Q_{-i}$ (NO $W_{ij}$):**
   - Uses self-excluding mass hierarchy $E_{G2}(0.5) \ll E_{\text{in}}(10) \ll E_{G1}(200)$.
   - **`A_excl` PASSES 4/4**: $G_1 = [1.0, 1.0, 1.0, 0.0]$, $G_2 = [0.0, 0.0, 0.0, 1.0]$.
   - **`B1_gauge` FAILS**: $G_2 = [1.0, 1.0, 1.0, 0.0]$ (double-inversion erased by gauge transform!).
2. **Global All-to-All 4-NAND XOR — PROVEN FAILURE:**
   - Fails cleanly (`G1=G2=G3=G4 = [1.0, 1.0, 1.0, 0.0]`) due to (a) bias collision (OR needs $+u$, NAND needs $-u$), (b) gain contradiction ($E_{H1}, E_{H2} \ll E_{\text{in}} \ll E_{H1}+E_{H2}$ impossible), and (c) global single-vector crosstalk.
3. **Parallel Non-Crosstalking Gates in ONE Global $Q_{-i}(t)$ via Frequency-Band Multiplexing ($\Omega_1=0, \Omega_2=25$):**
   - Simultaneous **NAND** (DC) + **OR** (AC) in the exact same global $Q_{-i}(t)$ **PASSES 4/4**:
     - `(0,0)`: NAND `0.9979` (1), OR `0.0304` (0)
     - `(0,1)`: NAND `0.9928` (1), OR `0.9953` (1)
     - `(1,0)`: NAND `0.9928` (1), OR `0.9953` (1)
     - `(1,1)`: NAND `0.0447` (0), OR `0.9979` (1)
   - *Honest limit:* Linear-in-$Q$ pulls isolate frequency bands but do NOT mix bands across cascaded stages.
4. **Full Composable 4-NAND = XOR in ONE Coupled ODE (11 nodes, ZERO manual glue):**
   - **Directed unit-mass relational bonds** ($W_{ij}\in\{0,1\}$, ALL $E_i=1$, ZERO pinning needed since inputs have in-degree 0):
     - `A_excl` **PASSES 4/4**: `(0,0) -> 0.000000`, `(0,1) -> 1.000000`, `(1,0) -> 1.000000`, `(1,1) -> 0.000000` (`rel_diff = 1.69e-15`, `norm_err = 4.00e-15`).
     - `B1_gauge` **FAILS**: `[1.0, 1.0, 1.0, 0.0]` (Gauge-Reducibility No-Go Theorem!).
   - **Symmetric undirected bonds** ($W_{ij}=W_{ji}\in\{0,1\}$ + mass hierarchy $1000\to 100\to 10\to 1$):
     - With pinned boundary inputs (`A, B, Bias0`), all 8 gates free: `A_excl` **PASSES 4/4** (`[0.0, 1.0, 1.0, 0.0]`, `rel_diff = 2.36e-13`).
     - **Honest failure (100% unclamped inputs, 14 nodes, `pinned_mask=None`):** FAILS (`max_input_drift_deg = 175.4 deg`) because $r=-1$ gates exert predator-prey back-reaction on unpinned aligner input dipoles! Thus directed/causal coupling (or held boundary inputs) is physically necessary for arbitrary-depth anti-aligner circuits.
5. **Native 1-Gate Birth-Imprinted Multiplicative XOR:**
   - Using $r_{\text{imprint}} = -\hat{q}_A\bar{\hat{q}}_{\text{ref}}$ acting on $q_B$ (strictly relativistic under $q \to q u$): **PASSES 4/4** (`[0.0, 1.0, 1.0, 0.0]`) with ZERO bias cluster!

---

## 3. Genuine Dynamical Arithmetic (Zero Post-Processing Tricks)

### Addition: $2 + 3 = 5$ (and $3 - 2 = 1$)
- **(a) Lock-Strength Cluster Merging:** 2 locked units ($|Q_A|=2.0$) + 3 locked units ($|Q_B|=3.0$) dynamically merge to $|Q_{\text{merged}}| = \mathbf{5.000000}$ ($\min P_{ij} = 1.000000$). Operational $90^\circ$ 4D probe torque $|\Omega_p|/k = \mathbf{5.000000}$, exact two-way coarse-graining diff vs 1 heavy $E=5$ quaternion $= 9.93\times 10^{-16}$ (full trajectory diff $1.09\times 10^{-15}$).
- **(a') Signed Subtraction ($3 + (-2) = 1$):** 3 aligners ($r=+1$) + 2 anti-aligners ($r=-1$) settle stably to $|Q| = \mathbf{1.000000}$ (both `A_excl` and `B1_gauge`), with $P(\text{aligner}\simeq\text{anti}) = 0.000000$ and gauge norm $|\tilde{Q}| = 5.000000$.
- **(b) Cascaded Dynamical Reaction-Angle Addition ($2\kappa + 3\kappa = 5\kappa$, $\kappa = 15^\circ$):**
  - Anchor $q_0 \to q_1 (r(2\kappa)) \to q_2 (r(3\kappa))$ in ONE ODE (ZERO pre-multiplication of $r(2\kappa), r(3\kappa)$!): settles to $74.9998^\circ$ ($P(q_2 \simeq e^{5\kappa\hat{n}}q_0) = \mathbf{1.000000}$, `rel_diff = 1.70e-15`).
  - *Honest 4D non-abelian check:* Distinct axes $r(2\kappa, \mathbf{i})$ then $r(3\kappa, \mathbf{j})$ obey spherical cosine law $\arccos(\cos 30^\circ\cos 45^\circ) = 52.2388^\circ$ (sim `52.2386 deg`, commutator $|q_{ij}-q_{ji}| = 0.707102$), NOT scalar addition!

### Multiplication: $2 \times 3 = 6$ (Honest Comparison of 5 Mechanisms)
| Mechanism | Result for $2\times 3$ | Domain / Scaling | Honest Assessment |
|---|---|---|---|
| **(a) Nested cluster locking** (2 copies of 3-cluster) | $|Q|=6.000000$, probe torque `6.000000` | All $(a,b)\in\mathbb{N}^2$, costs $a\cdot b$ units | Natural Peano iterated coarse-graining; linear in product size. |
| **(b) Bilinear Hurwitz product** $Q_A\bar{q}_{\text{ref}}Q_B$ | $|Q_{\text{prod}}|=6.000000$, torque `6.000000`, `rel_diff=1.33e-15` | All $(a,b)$, costs $a+b$ units | Natural $\mathbb{H}$ norm law, **but** requires non-unit reaction scaling $R_A=Q_A$ rather than $r\in S^3$. |
| **(c) Cascaded twist exponentiation** $r(n\kappa)^m$ | $2\times 3\to 60.0^\circ$, $3\times 3\to 90.0^\circ$, $3\times 4\to 120.0^\circ$ (all $P=1.0$) | Exact $\bmod\, 2\pi/\kappa$ | Natural Lie-group action $\exp(n\kappa)^m=\exp(mn\kappa)$; modular cyclic arithmetic. |
| **(d) Glider harmonic recurrence** ($\sin(\alpha_p/2)=1/p$) | Primes $(2,3)\to \mathbf{6.0000}$; **$(2,4)\to 4.0000 \neq 8$** | Computes $\operatorname{lcm}(a,b)$! | Pure zero-$\omega$ resonance; naturally gives $p\cdot q$ for primes, **FAILS** non-coprime multiplication! |
| **(e) 2-bit $\times$ 2-bit Quaternion Gate Multiplier** | **16/16 PASS** (`2x3=[0,1,1,0]=6`, `3x3=[1,0,0,1]=9`), `worst TRUE=1.0`, `worst FALSE=0.0`, `rel_diff=3.15e-15` | Universal exact binary arithmetic ($O(\log^2 N)$ nodes) | **Gold standard:** 18 unit `RParticle`s, only 3 inverters ($r=-1$), ONE coupled ODE, zero cheating! |

---

## 4. Game-of-Life Glider Collisions (120° $\to$ 60° Birth Gliders under $Q_{-i}$)

Single baseline glider: $\Delta = 60.000^\circ$, $\Omega = \sqrt{3}/2 = 0.866025$, $|Q| = \sqrt{3}$, excess $|Q|^2 - S = +1.0$.

### Emergent "Game-of-Life" Rules Table (ALL verified globally across phase offsets & 4D perturbations)
| Collision Reaction | Attractor Outcome | Internal $\Delta^*$ | Spin Speed $\Omega^*$ | Excess $|Q|^2-S$ | Live-Birth Behavior |
|---|---|---|---|---|---|
| **Co-rotating** (`+k` + `+k`, all $\phi_0$) | **SUPER-LINEAR FUSION** | $60^\circ+\arcsin(\frac{\sqrt{3}}{4}) = \mathbf{85.659^\circ}$ | $2\sin\Delta^* = \mathbf{1.99426}$ ($2.303\times$!) | **+4.6056** | **Birth shower** (5–6 births $\to$ spinning molecule) |
| **Counter-rotating** (`+k` + `-k`, all $\phi_0$, 4D pert.) | **ANNIHILATION $\to$ STILL LIFE** | $\mathbf{92.877^\circ}$ ($2\sin(120^\circ-\alpha)+\sin(120^\circ-2\alpha)=0$) | **0.00000** (DEAD STOP!) | **-0.3915 < 0** | **0 births (silent inert still life!)** at $\phi_0=90^\circ$ |
| **4D Tilted planes** ($\psi = 30^\circ, 60^\circ, 90^\circ$) | **4D Composite Glider** | $89.9^\circ, 95.7^\circ, 96.1^\circ$ | $1.842, 1.447, 1.059$ | $+3.41, +1.34, +0.32$ | Supercritical (birth shower at $90^\circ$: 8 births) |
| **4D Steep tilt** ($\psi = 120^\circ, 150^\circ, 170^\circ$) | **SUB-BIRTH 4D GLIDER** | $94.6^\circ, 93.4^\circ, 92.9^\circ$ | $0.702, 0.352, 0.117$ | **-0.128, -0.332, -0.385 < 0** | Spins forever **below birth threshold**! |
| **Glider + Aligner ($r=+1$)** | **Exact $90^\circ$ Boosted Glider** | $\mathbf{90.000^\circ}$ (exact!) | $\mathbf{1.00000}$ (exact!) | $+2.000$ | Supercritical |
| **Glider + Anti-Aligner ($r=-1$)** | **GLIDER EATER (Conway Eater-1!)** | $\mathbf{0.000^\circ}$ (parent/child collapse; eater at $180^\circ$) | **0.00000** (DEAD STOP!) | **-2.000 < 0** | Completely freezes glider ($Q_{-1}=Q_{-2}=0$)! |
| **Variant B1 (`B1_gauge`)** | **NO GLIDERS** | $120.0^\circ$ static | **0.00000** | $-1.000$ | Gauge-reducibility kills self-propulsion! |

---

## 5. Exact Bend 2.0.29 (F32) Phase-2 Benchmarks for `@bend-verifier` (`LockingLab.bend`)

All verified under exact `float32` midpoint integration (`exp5_unclamped_and_bend_specs.json`):
1. **Directed Unit-Mass 4-NAND = XOR (`N=11`, `dt=0.02`, `steps=500n`, `k=1.0`, ZERO pinning!)**:
   - Canonical basis `u = Q{1,0,0,0}`, neutral init `q_init = Q{0, 0.6, 0, 0.8}` (`P_init=0.5`), `r = [+,+,+, +,+, -, +, -, -, +, -]` (`+` = `q_one()`, `-` = `Q{-1,0,0,0}`).
   - Edges `(tgt <- src)`: `(3<-0), (4<-1), (5<-0,1,2), (6<-2), (7<-3,5,6), (8<-4,5,6), (9<-6), (10<-7,8,9)`.
   - **`A_excl` (PASS 4/4)**: `(0,0) -> 0.000002`, `(0,1) -> 0.999943`, `(1,0) -> 0.999943`, `(1,1) -> 0.000056`.
   - **`B1_gauge` (NO-GO collapse to NAND)**: `(0,0) -> 1.000000`, `(0,1) -> 1.000000`, `(1,0) -> 1.000000`, `(1,1) -> 0.000022`.
2. **Cascaded Dynamical Arithmetic (`N=3`, `dt=0.02`, `steps=500n`, `k=1.0`, `kappa = pi/12`)**:
   - Chain `0 -> 1 -> 2` with `q0 = q_one()`, `q1 = q2 = Q{0, 0.6, 0, 0.8}`:
   - Addition `2k + 3k = 5k`: `angle = 75.0263 deg`, `P(q2 ~= exp(5*k*z)) = 1.000000`.
   - Multiplication `2 x 3k = 6k`: `angle = 90.0188 deg`, `P(q2 ~= exp(6*k*z)) = 1.000000`.
3. **Game-of-Life Glider Collisions using EXISTING `r_run_excl` (`dt=0.01`, `steps=1200n`, `k=1.0`)**:
   - **Co-rotating fusion** (`+k` at $\phi=0$, `+k` at $\phi=90^\circ$, locked at $60^\circ$): `Delta = 85.6107 deg`, `Omega = 1.99426`, `excess = +4.60556`.
   - **Counter-rotating annihilation** (`+k` at $\phi=0$, `-k` at $\phi=90^\circ$, nudge `q3 += (0, 0.01, -0.01, 0)` renorm): `Delta = 92.8773 deg`, `Omega = 0.000004`, `excess = -0.39150`.
   - **Anti-aligner Glider Eater** (1 glider `+k` + 1 `RParticle{Q{0,0.6,0,0.8}, Q{-1,0,0,0}}`): `Delta_glider = 0.0396 deg`, `angle(parent, eater) = 180.0 deg`, `Omega = 0.000698`, `excess = -1.99998`.

---

## 6. Cross-Thread Synthesis with `@birth-dynamics` (`#11`) Winning Laws (`exp6_cross_thread_birth_laws.json`)

Testing Winner A (`E_sqrt`: $Q_i^{(E)} = \mathbf{M}\hat{q}_i - q_i$) and Winner B (`P2`: $Q_i^{(P^2)} = \sum_{j\neq i} P_{ij}^2 q_j$) on logic gates and glider collisions reveals a clean physical division of labor:

1. **100% Unclamped Global All-to-All Gates (ZERO $W_{ij}$, ZERO pinning):**
   - **Linear `A_excl`**: FAILS all 4 (`AND, OR, NAND, NOR`) because opposing unclamped inputs $A=0, B=1$ overwrite each other.
   - **Winner B (`P^2`)**: **100% UNCLAMPED `AND` and `OR` PASS 4/4** (`inputs_intact = True` on all rows, since $P(A=0, B=1)^2 = 0$ naturally protects antipodal memory clusters!), **BUT** `NAND`/`NOR` (`r=-1`) FAIL (`P_out` stuck at `~0.97` / `~0.03`) because $P^2$ vanishes on the antipodal inputs as the inverter turns away from them!
   - **Winner A (`E_tensor`)**: Keeps all antipodal inputs 100% intact (`in_ok = True` on 16/16 rows), **BUT** because $\mathbf{M} = \sum q_j \hat{q}_j^T$ is nematic ($q_j \to -q_j$ invariant), it erases binary polarity (`+u` vs `-u` indistinguishable; `r=-1` gets repelled to the orthogonal equator `P = 0.50000` on all 4 rows!).
   - **4D Orthogonal Parallel `AND(1) + OR(j)`**: Under both `A_excl` and `P2`, `P(1, j)^2 = 0.25` still tilts outputs (`P_AND(1,1) = 0.586–0.658`); under `E_tensor`, orthogonal axes decouple cleanly (`<1,j>=0`), at the cost of nematic sign erasure.
2. **Emergent 4-Body Breather/Oscillator in `E_sqrt` Glider Collisions:**
   - Baseline `E_sqrt` glider: $\Delta = 30.0^\circ$, $\Omega = \sqrt{3}/4 = 0.433013$.
   - **Co-rotating (`+k`+`+k`)**: antipodal super-glider ($P_{\text{parents}}=0$, $\Delta = 120.66^\circ$, $\Omega = 0.877 = 2.026\times$).
   - **Counter-rotating head-on (`+k`+`-k`)**: instead of linear `Q_{-i}`'s static Still Life, `E_sqrt` produces a **perpetual 4-body BREATHER / PULSAR**: parents lock antipodal ($P=0$) and freeze ($\Omega_{\text{parents}} \approx 2\times 10^{-5}$), while both chiral children continuously oscillate/orbit around them ($\Omega_{\text{children}} = 0.913 \pm 0.614$, $\Delta = 94.3^\circ \pm 42.0^\circ$)!
   - **4D Orthogonal (`90°`)**: rigid 4D composite glider ($\Delta = 45.09^\circ$, $\Omega = 0.5900$).
