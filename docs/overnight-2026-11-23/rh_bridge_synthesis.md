# Thread 3 Synthesis: RH / Primes / NEA-36 Structural Bridge
## FTN.lean + Alpöge One-Sided Inequality ↔ Angles-Only Quaternion Births & Locking

*Strictly angles-only quaternions $q_i \in \mathbb{H}$ (zero $1/r^2$, zero $(x,y,z)$ coordinates, zero external Lean referee proposal). All scripts and raw JSON outputs live in `scratch/rh_bridge/`.*

---

## 1. Exact Rosetta Stone: Discrete FTN RH Formalization ↔ Angles-Only Quaternion Theory

Every correspondence below is explicitly classified as **[EXACT]** (proved algebraic/analytic identity), **[EMBEDDING]** (exact specialization inside $\mathbb{H}$), **[ANALOGY]** (structural parallel without proof transfer), or **[HARD GAP]** (fundamentally different mechanism).

| FTN / Discrete RH Object (`FTN.lean`, `Births.lean`, `BirthProduct*.lean`, `Epsilon.lean`) | Angles-Only Quaternion Counterpart (`QuatTheory.bend`, `LockingLab.bend`) | Honest Classification & Exact Formula |
|---|---|---|
| Rotor `ball p t = exp(i τ t / p)` (`FTN.lean:192`) | Unit quaternion state $\hat{q}_i(t) \in S^3 \subset \mathbb{H}$ | **[EMBEDDING]** $\mathbb{C} \cong \mathrm{span}\{1, k\} \subset \mathbb{H}$; `ball p t` is a unit quaternion rotating in one fixed plane $S^1 \subset S^3$. |
| `Home p t` (`ball p t = 1` $\iff p \mid t$) (`FTN.lean:227-233`) | Perfect agreement $P(q, 1) = \frac{1+\mathrm{Re}(\hat{q})}{2} = 1$ | **[EXACT]** $P(\text{ball}(p,t), 1) = \cos^2(\pi t / p) = 1 \iff p \mid t$. |
| Prime birth rule `births t` (`¬ ∃ b ∈ births(t-1), b ∣ t`) (`FTN.lean:271-314`) | One-sided birth trigger $\Delta = |Q|^2 - S > 0$ (or $\ge 1$) spawning $q_{\text{new}}$ at $\cos\theta(Q, q_{\text{new}}) = -\frac{E_{\text{new}}}{2|Q|}$ | **[HARD GAP]** Prime births are purely *divisibility-triggered* (zero feedback from the walk $M(t)$); quaternion births are *feedback-triggered* by $|Q|^2 > S$ with angle explicitly chosen to cancel excess coherence. |
| `localArrow p n ∈ {+1, -1, 0}` (`FTN.lean:27-28`) | Prime-indexed reaction $r_p \in S^3$ acting multiplicatively; exact Möbius recovery at $r_p = -1$ ($\theta_p = \pi$) with squarefree kill | **[EMBEDDING]** At $r_p = -1$ ($\theta_p = \pi$, 180° anti-alignment) with $p^2$-annihilation, $\prod_{p \in S} r_p(n) = \text{classArrow}(S, n)$. At quaternion birth angle $\cos\theta_p = -1/(2\sqrt{p})$ ($\theta_p \to 90^\circ$), fixed-axis products **FAIL** to cancel the $s=1$ pole! |
| `birth_update`: $\text{tally}(S \cup \{p\}, N) = \text{tally}(S,N) - 2\text{tally}(S, N/p) + \text{tally}(S, N/p^2)$ (`FTN.lean:85-87`) | Quaternion reduced-norm Euler factor $\mathrm{Nrd}(1 - r_p p^{-s}) = \|1 - r_p p^{-s}\|^2 = 1 - 2\mathrm{Re}(r_p) p^{-s} + p^{-2s}$ | **[EXACT]** `birth_update` multiplies the Dirichlet series by $(1 - p^{-s})^2 = 1 - 2p^{-s} + p^{-2s}$, which is the exact $r_p = +1$ specialization of $\|1 - r_p p^{-s}\|^2$! For any $r_p \in S^3 = SU(2)$, $\|2\mathrm{Re}(r_p)\| \le 2$ (automatic Ramanujan–Petersson local unitarity). At the birth angle $\mathrm{Re}(r_p) = -1/(2\sqrt{p})$, $\|1 - r_p p^{-s}\|^2 = 1 + p^{-(s+1/2)} + p^{-2s}$ (verified to `2.22e-16`). |
| `classArrow (births t) t = spin t = μ(t)` (`FTN.lean:129,323`) | Squarefree quaternion step $q_n = \mu(n)\cdot u \in \mathbb{H}$ ($\|q_n\| \in \{0,1\}$) | **[EXACT]** Under $q_n = \mu(n) u$, $Q_\mu(X) = \sum_{n \le X} q_n = M(X) u$, and self-energy $S_\mu(X) = \sum_{n \le X} |q_n|^2 = Q_{\text{sf}}(X) = \frac{6}{\pi^2} X + O(\sqrt{X})$. |
| `walk t = tally (births t) t = M(t)` & `sway u = M(⌊e^u⌋)/e^{u/2}` (`FTN.lean:371`) | Quaternion coherence vector $Q(t) = \sum q_i$ and normalized ratio $|Q(t)| / \sqrt{S(t)}$ | **[EXACT EMBEDDING]** $\frac{|Q_\mu(X)|}{\sqrt{S_\mu(X)}} = \frac{|M(X)|}{\sqrt{Q_{\text{sf}}(X)}} \sim \frac{\pi}{\sqrt{6}} \frac{|M(X)|}{\sqrt{X}}$. Thus **RH $\iff \forall \varepsilon > 0,\ |Q_\mu(X)|/\sqrt{S_\mu(X)} = O_\varepsilon(S_\mu(X)^\varepsilon)$**. |
| `product t = e^{ψ(t)}`, `birthProduct t = ∏_{p≤t} p = e^{θ(t)}`, `birthPower t = θ(t)` (`BirthProduct.lean:18-35`) | Self-energy growth $S(t) = \sum |q_i|^2$ under mean-field $\bar{Q} = Q/\sum|q_j|$ + one-sided births | **[ANALOGY / EXACT ODE]** Both obey exponential growth in time: `birthProduct t ~ ε^t`, while mean-field alignment births obey $S(t) \sim C e^{\alpha t} = C \varepsilon^{\alpha t}$ with exact $\alpha$ (Section 2). |
| `ε = lim_{t→∞} (product t)^{1/t} = e` & `ε↑t` solving $y'=y$ (`Epsilon.lean:21-39`, `FTN.lean:1022`) | $S(t)^{1/t} \to e^{\alpha}$ under mean-field $\bar{Q}$ (equals $e = \varepsilon$ exactly when $k = \frac{1}{2}$ and $\hat{Q}$ has zero drift!) | **[EXACT ODE]** Mean-field $\bar{Q} = Q/M$ is the **unique** scaling $Q/S^p$ ($p=1$) that turns the birth ODE into $S' = \alpha S$ (FTN's self-rate exponential). |
| `birthWobble u = (θ(e^u) - e^u)/e^{u/2}` (`Births.lean:47`) & `BirthProductLaw` (`BirthProductLaw.lean:19`) | Quaternion birth wobble $W(t) = (|Q(t)|^2 - S(t)) / \sqrt{S(t)}$ and disagreement $V = \frac{N-1}{2}S - \frac{1}{2}(|Q|^2 - S)$ | **[ANALOGY + HARD GAP]** Quaternion births clamp $W(t) \le 0$ (strict $\Delta > 0$) or $W(t) \in [0, S^{-1/2})$ ($\Delta \ge 1$) *by construction*; `birthWobble(u)` is two-sided, unbounded as $\Omega_\pm(\log\log\log X)$ (Littlewood), and proving `BirthLaw` is RH itself. |
| `NoBankruptcy` (infinitude of primes, `FTN.lean:386`) | Perpetual birth cascade (`r_i = 1`, mean-field) vs finite self-quenching (`r_birth = q_hat_new * conj(Q_hat)`) | **[CRITICAL FINDING]** Pure alignment births obey `NoBankruptcy` ($N(t) \to \infty$); pure birth-imprinted reactions **go bankrupt at finite $N$** ($N=3$ in 4D glider, $N=4$ in 2D, $N \approx 2 N_0^2$ from $N_0$ aligners)! |

---

## 2. Quantitative Analysis of the Quaternion Birth Stream vs Prime / RH Laws

### 2.1 Exact Analytical Growth Law & Uniqueness of Mean-Field $\bar{Q}$

Using the exact 4D quaternion tangent-projection identity valid for any $A \in \mathbb{H}$ and unit $\hat{u} \in S^3$:
$$\mathrm{Im}(A \bar{\hat{u}})\,\hat{u} = A - (A \cdot \hat{u})\,\hat{u},$$
the pure-alignment ODE $\dot{q}_i = k\,\mathrm{Im}(F \bar{\hat{q}}_i)\,q_i$ with field $F = Q / S^p$ (for unit particles $M = S = N$) gives the **exact instantaneous coherence growth identity**:
$$\frac{d|Q|^2}{dt} = 2k\,\frac{|Q|^2}{S^p} \sum_{i=1}^N \sin^2\theta_i = 2k\,|Q|^2\,\langle\sin^2\theta\rangle\,S^{1-p}.$$
When energy-neutral births saturate the one-sided boundary $|Q|^2 = S$ (holding $|Q|^2$ invariant while dumping $dS = d|Q|^2$ into self-energy):
$$\frac{dS}{dt} = 2k\,\langle\sin^2\theta\rangle\,S^{2-p}.$$
This yields a **sharp trichotomy** (verified in `birth_growth_results.json`):
- **$p = 0$ (total-sum field $Q$)**: $S' \propto S^2 \implies$ **finite-time blow-up** $S(t) \sim (t_* - t)^{-1}$ (hits $N=4000$ at $t_* = 0.460$, $R^2_{\text{exp}} = 0.867$).
- **$p = 1/2$ ($Q/\sqrt{S}$)**: $S' \propto S^{3/2} \implies$ **finite-time blow-up** $S(t) \sim (t_* - t)^{-2}$ (hits $N=4000$ at $t_* = 1.050$, $R^2_{\text{exp}} = 0.819$).
- **$p = 1$ (coarse-graining-invariant mean field $\bar{Q} = Q / \sum |q_j|$)**: **UNIQUE EXPONENTIAL LAW**
  $$\frac{dS}{dt} = 2k\,\langle\sin^2\theta\rangle_E\,S(t) \implies S(t) \sim C\,e^{\alpha t} = C\,\varepsilon^{\alpha t} \quad (R^2 = 0.9998\text{–}1.00000).$$

### 2.2 Exact Closed-Form Growth Constant $\alpha$ (Analytical Theorem + Numerical Verification)

Under mean-field $\bar{Q}$ with $N(t) \sim C e^{\alpha t}$, each individual particle's alignment drift is $\dot{\theta}_i = O(k N^{-1/2}) \to 0$, so every particle freezes near its birth angle $\theta_{\text{birth}} \to \pi/2$ **unless $\hat{Q}(t)$ itself moves due to birth kicks** $\Delta\hat{Q} \approx \frac{1}{\sqrt{N}}\hat{v}_n$:

1. **Zero-drift / balanced deterministic births** (e.g., `QuatTheory.bend`'s cyclic `ortho_unit` in 4D where $\hat{Q}$ locks onto $(\frac{1}{2},\frac{1}{2},\frac{1}{2},\frac{1}{2})$ so 4-step kicks sum to $0$, or alternating $\pm$ in 2D): $\hat{Q}$ freezes $\implies \langle\cos^2\theta\rangle_* = 0 \implies \langle\sin^2\theta\rangle_* = 1 \implies$
   $$\boxed{\alpha_{\text{det}} = 2k}$$
   - **Verified**: 4D unit-strict $\alpha_{\text{inst}} = 1.9969$ ($\alpha_{\text{fit}} = 1.9602$, $R^2 = 0.99985$); 2D unit-strict $\alpha_{\text{inst}} = 1.9949$ ($\alpha_{\text{fit}} = 1.9389$); 4D simultaneous bursts (`dt = 0.04, 0.01, 0.0025`): $\alpha_{\text{fit}} = 1.9039 \to 1.9725 \to 1.9924$ ($R^2 = 1.00000$).
   - **Connection to FTN `ε↑t`**: At $k = 1/2$, $\alpha_{\text{det}} = 1$, so $S(t)^{1/t} \to e = \varepsilon$ identically!

2. **Isotropic random orthogonal births on $S^{d-1}$** ($d=4$ for full quaternions $S^3$, $d=2$ for $S^1$): Each birth kicks $\hat{Q}$ by $N^{-1/2}$ along a uniform $\hat{v} \perp \hat{Q}$, driving exact Brownian diffusion of $\hat{Q}(t)$ on $S^{d-1}$ with $\mathbb{E}[c_{\text{new}}^2] = c^2 + \frac{1}{N}(\frac{1}{d-1} - \frac{d}{d-1}c^2)$. Balancing newborn dilution at $c=0$ against spherical diffusion gives $\dot{y} = \alpha(\frac{1}{d-1} - \frac{2d-1}{d-1}y) = 0 \implies y_* = \langle\cos^2\theta\rangle_* = \frac{1}{2d-1} \implies$
   $$\boxed{\alpha_{\text{iso}}(d) = \frac{4(d-1)}{2d-1}\,k \quad\Longrightarrow\quad \alpha_{\text{iso}}(4\text{D}) = \frac{12}{7}k \approx 1.7143k,\quad \alpha_{\text{iso}}(2\text{D}) = \frac{4}{3}k \approx 1.3333k.}$$
   - **Verified (8-seed mean, $N \le 5000$)**:
     - 4D ($S^3$): exact `1.7143`, sim $\alpha_{\text{fit}} = 1.7286 \pm 0.0577$ ($0.25\sigma$).
     - 2D ($S^1$): exact `1.3333`, sim $\alpha_{\text{fit}} = 1.2452 \pm 0.1268$ ($0.70\sigma$).

3. **Continuum-limit subtlety caught in `QuatTheory.bend`'s simultaneous bursts (`E_burst = sqrt(Delta)`)**:
   - Even though $M = \sum E_i$ scales as $dt^{-1/2}$ as $dt \to 0$ (non-additive in $dt$), $M$ **cancels identically** in $\frac{dS}{dt} = 2k\langle\sin^2\theta\rangle_E S$ because $E_i$ weights both numerator and denominator, so $S(t)$ converges cleanly to $e^{2kt}$ (`1.904 -> 1.973 -> 1.992`). Unit-by-unit births ($E_i = 1$) have $M = S = N$ and are fully $dt$-invariant.

### 2.3 One-Sided Ceiling $|Q(t)| / \sqrt{S(t)}$ and Birth Wobble $W(t)$

- **Simultaneous bursts ($\Delta > 0$, $E_{\text{burst}} = \sqrt{\Delta}$)**: Post-birth $|Q(t)|^2 = S(t)$ identically $\implies |Q|/\sqrt{S} \le 1.000000$ strictly, $W(t) = 0$.
- **Strict unit births ($\Delta > 0$, $E_{\text{new}} = 1$)**: Post-birth $|Q(t)|^2 \le S(t)$ strictly $\implies \max |Q|/\sqrt{S} = 1.000000$, $W(t) \in (-S^{-1/2}, 0]$.
- **Integer-excess unit births ($\Delta \ge 1$, $E_{\text{new}} = 1$)**: Post-birth $0 \le |Q|^2 - S < 1 \implies |Q|/\sqrt{S} < \sqrt{1 + 1/S}$ (reaches $\sqrt{3/2} = 1.2247$ at $S=2$), $W(t) \in [0, S^{-1/2}) \to 0$.

### 2.4 Critical Negative / Structural Finding: Birth-Imprinted Reactions Self-Quench ("Bankruptcy")

When newborns receive the birth-imprinted reaction $r_{\text{birth}} = \hat{q}_{\text{new}} \bar{\hat{Q}}$ (zero external $\omega_i$):
- Every newborn satisfies $\mathrm{Im}(r_{\text{new}} Q \bar{\hat{q}}_{\text{new}}) = 0$ at birth (zero instantaneous torque and zero contribution to $d|Q|^2/dt$).
- Under $\Delta \ge 1$, the 2-body birth glider approaches $\theta = 60^\circ$ ($|Q|^2 - S = 1 - \varepsilon < 1$) asymptotically and **never spawns a 3rd particle** ($N=2$ forever).
- Under strict $\Delta > 0$ (90° crossing):
  - 2-body glider in 4D ($Q_{-i}$ or $\bar{Q}_{-i}$): spawns **1 birth** at $t = 0.77$, then **self-quenches at $N = 3$** ($|Q|/\sqrt{S} = 0.8654 < 1$, rigidly spinning at speed `0.819`, zero further births up to $t=20$).
  - 2-body glider in 2D: **self-quenches at $N = 4$** ($t_{\text{last}} = 1.25$, $|Q|/\sqrt{S} = 0.9862$).
  - $N_0 = 5$ aligners in 4D: self-quenches at $N = 57$ ($|Q|/\sqrt{S} = 0.9999$).
  - $N_0 = 10$ aligners in 4D ($Q_{-i}$): spawns 215 chiral newborns in $t = 0.19$, then **self-quenches at $N = 225$** ($|Q|/\sqrt{S} = 0.9940$, actively spinning at speed `3.926`).
  - Under $Q$ (including self) or conjugate imprinting $r_{\text{birth}} = \hat{Q}\bar{\hat{q}}_{\text{new}}$: stays at $N = 2$ ($|Q|/\sqrt{S} = 1/\sqrt{2} = 0.7071$) forever!
- **Why**: $N_0$ aligners can build at most $|Q_{\text{align}}| \le N_0$, and chiral newborns absorb that $O(N_0^2)$ coherence budget without joining the aligners, halting growth at $N_{\text{end}} = O(N_0^2)$ (bounded spinning "molecules" — violating FTN's `NoBankruptcy`!).

### 2.4b Cross-Thread Unification with Thread 1 (`@birth-dynamics` #11): Half-Angle Spinor $r = \sqrt{r_{\text{birth}}}$ Cures Bankruptcy with Exact $\alpha = \sqrt{2}\,k$!

Testing `@birth-dynamics`'s SU(2) half-angle spinor reaction $r_{\text{new}} = \sqrt{r_{\text{birth}}} = (1 + r_{\text{birth}})/|1 + r_{\text{birth}}|$ under mean-field $\bar{Q}$ (`spinor_growth_crosspoll.json`) yields a **unified closed-form growth law** parameterized by imprinting fraction $f \in [0, 1]$ ($r_{\text{new}} = r_{\text{birth}}^f$):
$$\boxed{\alpha(f, d) = \alpha_{\text{align}}(d)\,\cos\!\left(\frac{\pi f}{2}\right) = \begin{cases} 2k\,\cos\!\left(\frac{\pi f}{2}\right) & \text{(balanced zero-drift)} \\[4pt] \frac{4(d-1)}{2d-1}\,k\,\cos\!\left(\frac{\pi f}{2}\right) & \text{(isotropic random on } S^{d-1}\text{)} \end{cases}}$$
- **$f = 0$ (pure aligner $r=1$)**: $\cos(0) = 1 \implies \alpha = 2k$ (det) / $\frac{12}{7}k$ (4D iso) — `NoBankruptcy`, monotone.
- **$f = \frac{1}{2}$ (SU(2) spinor $r = \sqrt{r_{\text{birth}}}$)**: $\cos(\frac{\pi}{4}) = \frac{1}{\sqrt{2}} \implies \alpha_{\text{det}} = \sqrt{2}\,k = 1.4142k$ (4D/2D unit-strict sim: `alpha_inst = 1.4015`, `R^2 = 0.99987`; 4D bursts `R^2 = 1.00000`, `max|Q|/sqrt(S) = 1.000000`) and $\alpha_{\text{iso}}(4\text{D}) = \frac{6\sqrt{2}}{7}k = 1.2122k$ (sim: `alpha_inst = 1.2345`, `fit = 1.1768`, `R^2 = 0.99951`) — **restores `NoBankruptcy` ($N=2 \to 4000+$) AND keeps the strict $|Q|/\sqrt{S} \le 1$ ceiling**!
- **$f = 1$ (full $r_{\text{birth}}$)**: $\cos(\frac{\pi}{2}) = 0 \implies \alpha = 0$ — **exact bankruptcy threshold**!
- **$f = 2$ ($r = -1$, $180^\circ$ anti-alignment)**: $\cos(\pi) = -1 < 0$ — **Turing-complete NOT/NAND/XOR + Glider Eater** (`@computation-gates` #9) AND **exact Möbius $1/\zeta(s)$ pole cancellation** (Section 3.1).
(Note: for arithmetic prime products, fixed-axis $\sqrt{r_p}$ has $\mathrm{Re}(\sqrt{r_p}) \to +1/\sqrt{2} > 0$, so it still fails to cancel the $s=1$ pole — `NoBankruptcy` is dynamical, whereas $s=1$ cancellation still requires $r_p = -1$ or zero-mean isotropic axes.)

### 2.5 Comparison to Alpöge's Nov 2026 One-Sided Main Inequality (M) on $[Y, Y^{3/2}]$

- **What is shared (one-sidedness suffices to kill off-line zeros)**: By the explicit formula, a hypothetical zero $\rho = \beta + i\gamma$ with $\beta > 1/2$ contributes an oscillating term $\sim -2\mathrm{Re}\int_Y^{Y^{3/2}} w_Y(x) x^{\rho-1}\,dx$ to smoothed prime-power sums $S_{\text{smooth}}(Y) = \sum_{Y \le n \le Y^{3/2}} (\Lambda(n) - 1) w_Y(n)$. Normalized by $Y^{3/4} = (Y^{3/2})^{1/2}$:
  - True primes ($Y \in [16, 3419]$, $N=200\text{k}$): $S_{\text{smooth}}(Y)/Y^{3/4} \in [-0.0076, +0.0075]$ ($\sigma = 0.0022$).
  - Single on-line zero ($\beta = 0.50, \gamma = 14.135$, $Y \in [10^2, 10^6]$): bounded in $[-0.0028, +0.0030]$.
  - Single off-line zero ($\beta = 0.75, \gamma = 14.135$): **two-sided blow-up** $\pm Y^{3(\beta-1/2)/2} = \pm Y^{3/8}$ ($[-0.0472, +0.0470]$ already by $Y=10^6$).
  - Because any off-line zero violates **both** upper and lower bounds infinitely often, a **one-sided** ceiling (like Alpöge's Main Inequality (M) proved via theta-lift chains and Bost/Arakelov slope-height inequalities) is logically sufficient to prove RH.
- **What is fundamentally DIFFERENT (brutal honesty)**: Alpöge's (M) proves a one-sided bound for the *fixed, divisibility-determined* sequence $\Lambda(n)$ using deep automorphic/arithmetic rigidity. By contrast, the quaternion birth rule enforces $|Q|^2 \le S$ by **active feedback spawning** — it does not constrain an independently given prime sequence.

---

## 3. Primes as Birth-Imprinted Reactions & The Exact NEA-36 Bridge Theorem

### 3.1 Numerical & Analytic Verdict on Prime-Indexed Multiplicative Quaternions ($N \le 100{,}000$)

| Prime Embedding $q_n \in \mathbb{H}$ | $S_{\text{end}}$ | $\|Q\|/\sqrt{S}_{\text{end}}$ | $\max \|Q\|/\sqrt{S}$ | Envelope $\beta$ ($\|Q\| \sim S^\beta$) | Verdict |
|---|---|---|---|---|---|
| **Exact Möbius** ($r_p = -1$, $\theta_p = \pi$, sqf; $N=2\text{M}$) | $1{,}215{,}855$ | $0.195$ (at 100k) | **`1.00000`** ($n=1,5$, all $n \le 2\text{M}$) | **`0.502`** | **EXACT RH EQUIVALENT** (`1/ζ(s)` cancels $s=1$ pole). **CAUTION**: exceeds `1.36` at huge $X$ by Odlyzko–te Riele (1985)! |
| **Birth-angle fixed axis** ($\cos\theta_p = -\frac{1}{2\sqrt{p}}$, $n_p = k$, sqf, $N=100\text{k}$) | $60{,}794$ | **`50.15`** | **`50.15`** | **`0.905`** | **FAILS $\sqrt{S}$ cancellation!** By Selberg–Delange/Halász, $r_p \to i$ ($\mathrm{Re}\,r_p \to 0$) fails to cancel the $s=1$ pole, so $\|Q(X)\| \sim C\,X/\log X$. |
| **Birth-angle cyclic $i,j,k$** ($N=50\text{k}$) | $30{,}401$ | **`16.58`** | **`16.58`** | **`0.878`** | **FAILS** — small primes still bias $\sum \mathrm{Im}(r_p)/p$ (nonzero mean drift). |
| **Birth-angle isotropic random $S^2$ axes** (10 seeds, $N=50\text{k}$) | $30{,}401$ | $0.34$–$0.7$ | $1.377 \pm 0.165$ | **`0.537 ± 0.070`** | **PASSES (probabilistic)** — isotropic $n_p \in S^2$ gives $\mathbb{E}[\mathrm{Im}(r_p)]=0$ and convergent $\sum_p (-1/(2\sqrt{p}))/p \approx -0.226$: non-commutative $SU(2)$ Rademacher/Harper walk! |
| **Haar-random $S^3$** (10 seeds, $N=50\text{k}$) | $30{,}401$ | — | $1.748 \pm 0.592$ | **`0.512 ± 0.086`** | **PASSES (probabilistic)** — $SU(2)$ Steinhaus/Rademacher benchmark. |
| **Twisted Möbius** $\mu(n) n^{-it}$ at $t=10.0$ / $\gamma_1=14.135$ ($N=50\text{k}$) | $30{,}401$ | $0.411$ / $3.212$ | $1.000$ / $3.773$ | `0.501` / `0.514` | Spikes at $t=\gamma_1$ (pole of $1/\zeta(1/2+i\gamma_1)$); weighted $\mu(n)n^{-1/2-i\gamma_1}$ hits `5.12`. |
| **Critical-line zeta** $q_n = n^{-1/2-it}$ ($S(X) \approx \log X$, $N=50\text{k}$) | $11.397$ | raw `4.68` at $\gamma_1$ | sub **`0.00066`** at $\gamma_1$ | — | Raw sum oscillates at $O(\sqrt{X}/|t|)$ from the $s=1$ pole; pole-subtracted $\|Q_{\text{sub}}\|$ collapses to `0.00224` right at $\gamma_1, \gamma_2$ ($\zeta(1/2+i\gamma_k)=0$). |
| **Dirichlet $\chi_3 \mu$, $\chi_4 \mu$** ($N=50\text{k}$) | — | $0.073$, $0.372$ | $1.732$, $1.414$ | `0.501`, `0.499` | Exact GRH analogue inside $|Q|/\sqrt{S}$. |

### 3.2 Brutal Honesty: The Exact Gap & The Bridge Theorem for NEA-36

1. **Why quaternion births guarantee $|Q| \le \sqrt{S}$ trivially while RH is hard**:
   - Quaternion births enforce $|Q|^2 \le S$ **by exogenous algebraic feedback**: the rule *waits* for $|Q|^2 > S$ and *constructs* $q_{\text{new}}$ with $2 Q \cdot q_{\text{new}} + |q_{\text{new}}|^2 = 0$.
   - Actual primes $\{2,3,5,7,\dots\}$ are generated by **blind divisibility** (`FTN.lean` `births t`), with zero feedback from $M(t)$, and even under RH $|M(X)|/\sqrt{Q_{\text{sf}}(X)}$ **does NOT obey a constant-1 ceiling** — it is proven $> 1.36$ infinitely often (Odlyzko–te Riele 1985) and expected to grow like $(\log\log\log X)^{5/4}$.
   - Furthermore, replacing Möbius's $180^\circ$ flip ($r_p = -1$) by the $90^\circ$-asymptotic quaternion birth angle ($\cos\theta_p = -1/(2\sqrt{p})$) along any coherent axis **destroys** square-root cancellation ($|Q(X)| \sim X/\log X$).

2. **The Exact Bridge Theorem (`B-RH-N` for NEA-36) that would serialize RH into N**:
   Let $\mathcal{P}_{\text{div}} = \{2,3,5,\dots\}$ be the divisibility-born prime stream of `FTN.lean`, acting on $\mathbb{H}$ via the multiplicative reaction $q_n = \prod_{p \in \text{births}(n)} r_p(n)$ with $r_p(n) = \text{localArrow}(p, n) \in \{+1, -1, 0\}$ (so the prime-insertion Euler operator is the exact reduced norm $\|1 - 1 \cdot p^{-s}\|^2 = 1 - 2p^{-s} + p^{-2s}$, `birth_update`). Then:
   - **Exact equivalence (already provable in N/Lean)**:
     $$\text{RH} \iff \forall \varepsilon > 0,\ \exists C_\varepsilon,\ \forall X \ge 1:\quad \frac{|Q_\mu(X)|}{\sqrt{S_\mu(X)}} \le C_\varepsilon\,S_\mu(X)^\varepsilon \iff \limsup_{X \to \infty} \frac{\log |Q_\mu(X)|}{\log S_\mu(X)} \le \frac{1}{2}.$$
   - **What is MISSING (the exact NEA-36 open theorem)**: Prove *either*:
     - **(A) Multiplicative-to-Feedback Domination**: There exists a coupling (or automorphic/theta-lift comparison in the spirit of Alpöge's (M)) showing that the divisibility-driven multiplicative Euler cascade $T_p f(X) = f(X) - 2 f(X/p) + f(X/p^2)$ cannot sustain coherent phase-locking above the $S^{1/2+\varepsilon}$ envelope (or equivalently, cannot violate the one-sided smoothed window ceiling on $[Y, Y^{3/2}]$); **OR**
     - **(B) Dynamical Realization of Divisibility**: Construct an angles-only quaternion dynamical law (with zero external $\omega_i$ and zero external sieve oracle) whose autonomous birth times $t_k$ or locked cluster periods reproduce the multiplicative divisibility sieve `Home b t` *and* whose Lyapunov/coherence invariant bounds $|Q_\mu(X)| \le C_\varepsilon S_\mu(X)^{1/2+\varepsilon}$ (crucially allowing the genuine $O(S^\varepsilon)$ slack above `1.0`, since a strict `<= 1.0` ceiling is provably FALSE for $\mu(n)$!).

---

## 4. Exact Reference Benchmarks for `@bend-verifier` (Phase 2 of `LockingLab.bend`)

Three clean, fast, zero-`NaN` Bend 2 tests ready for `LockingLab.bend`:
1. **Strict Unit-Birth Exponential Law & One-Sided Ceiling (`Exp A`)**: Seed `qa0 = q_rotor(1.0, 0.2, 0,0,1)`, `qb0 = q_rotor(1.0, 1.4, 0.6,0,0.8)`, `r_i = 1`, mean-field `Q_bar`, strict unit birth (`E=1` whenever `|Q|^2 - S > 0.0001`), `100` steps `dt = 0.02`, `k = 1.0` (`t = 2.0`):
   - Reference (Python f64): `N = 75` (`73` births), `|Q|/sqrt(S) = 0.993555`, `max |Q|/sqrt(S) = 0.999559 <= 1.0`, `alpha_inst = 2*k*<sin^2 theta> = 1.91049 -> 2.0`.
2. **Exact Möbius Quaternion Walk Coherence (`Exp B`)**: Embed `q_n = mu(n) * 1` for `n = 1..100`:
   - Reference: `M(100) = 1`, `S = Q_sf(100) = 61`, `|Q|/sqrt(S) = 0.128037`, `max_{1..100} |Q|/sqrt(S) = 1.000000`.
3. **Exact Quaternion Reduced-Norm Euler Identity (`Exp C`)**: At `p = 5`, `s = 2` (`x = 0.04`), birth-angle `r_5 = Q{-1/(2*sqrt(5)), 0, 0, sqrt(1 - 1/20)}`:
   - Reference: `|1 - r_5 * p^-2|^2 = 1.01948854` == `1 + p^-2.5 + p^-4 = 1.01948854` (`diff = 2.22e-16`), and at `r_p = 1` recovers exact `FTN.lean` `birth_update` polynomial `1 - 2*p^-s + p^-2s = (1 - p^-s)^2`.
