# E (`ToN/math/E.lean`)

> **Core claim:** Calling $e \approx 2.71828\dots$ "unit compound growth" is a 1D real-axis lens distortion. Fundamentally, **$e$ is `1` in logarithmic coordinates** — the canonical **unit-rate continuous motion operator** $\exp(\Omega) = \sum_{k=0}^\infty \Omega^k / k!$ on the full quaternion algebra $\mathbb{H}$. Along the real axis it scales; along any imaginary axis $\hat{\omega} \in S^2$ it traces a **pure unit circle of constant norm `1`** — zero explosion, zero collapse.

---

## Why $e$ Feels Unintuitive (and How Switching to Logarithmic Coordinates Dissolves It)

When you look at additive motion through a multiplicative decimal lens, the natural unit `1` looks like the ugly number `2.718281828...`.

Switch to **logarithmic (generator) coordinates** — the additive space $\mathbb{H} = \mathbb{R} \oplus \operatorname{Im}\mathbb{H}$ *before* applying $\exp$:
* **Neutral state:** $0 \mapsto \exp(0) = 1$ (zero motion).
* **Composition of commuting motions:** $A + B \mapsto \exp(A) \cdot \exp(B)$ (addition becomes multiplication).
* **Unit step along the real axis:** $1 \mapsto \exp(1) = e$, so **$\ln(e) = 1$** — literally the unit `1`.
* **Any other base $b = e^c$:** just rescales the logarithmic ruler by $c$ ($b^t = e^{ct}$), giving velocity $c$ at $t = 0$. Setting that conversion factor to `1` pins $b = e$ uniquely.
* **Dynamic self-ratio (the motion analogue of $1/1 = 1$):** dividing velocity by state gives
  $$\dot{q}(t) \cdot q(t)^{-1} = \Omega.$$
  For $e^t$ ($\Omega = 1$), the self-ratio is literally **`1`**; iterating unit motion $n$ times ($(e^t)^n = e^{nt}$) recovers every number $n$ as its exact logarithmic velocity.
* **Zero explosion on imaginary axes:** along any pure imaginary unit axis $\hat{\omega} \in S^2 \subset \operatorname{Im}\mathbb{H}$ ($\hat{\omega}^2 = -1$), the **exact same** operator $\exp(t\hat{\omega})$ equals $\cos(t) + \hat{\omega}\sin(t)$ with **constant norm $\|\exp(t\hat{\omega})\|^2 = 1$** — pure rotation on the unit circle.

---

## What `ToN/math/E.lean` Proves

Built directly on `import Kernel.Rules` and `import ToN.Math.Halting` (`namespace ToN.Math.E`, zero proof placeholders, zero external libraries):

1. **One Unified Unit-Motion Operator on All of $\mathbb{H}$:**
   * `qExp Ω N = ∑_{k=0}^N Ω^k / k!` with universal Cauchy convergence (`qExp_cauchy`).
   * **Real-axis lens (`qExp_real`):** restricting `qExp` to $\Omega = x \cdot 1$ recovers `expSeries x`.
   * **Imaginary-axis lens / Euler's formula on $S^2$ (`qExp_pureUnitIm`):** restricting the exact same `qExp` to $\Omega = t \cdot \hat{\omega}$ (`IsPureUnitIm ω`) recovers `cosSeries t · 1 + sinSeries t · ω` identically.
2. **Logarithmic Additivity & Zero-Explosion Circle Law:**
   * `qExp_mul_comm`: for any commuting generators $AB = BA$, $\exp(A)\exp(B) = \exp(A + B)$ (with real specialization `expSeries_mul_add`).
   * `qExp_scale_turn_split`: $\exp(\alpha + \vec{\omega}) = e^\alpha \cdot \exp(\vec{\omega})$ — real scaling and imaginary turning cleanly decouple.
   * `qExp_mul_neg_eq_one`: universal invertibility $\exp(\Omega)\exp(-\Omega) = 1$.
   * `qExp_pureIm_unit_norm` & `cos_sq_add_sin_sq_eq_one`: for **every** pure imaginary generator $\vec{\omega}$ ($\vec{\omega}.w = 0$), $\|\exp(\vec{\omega})\|^2 = 1$ identically — pure circular motion, zero explosion!
   * `cos_sin_add`: exact angle addition formulas directly from commuting imaginary motion.
3. **Why $e$ Literally IS `1` in Logarithmic Coordinates:**
   * `qExp_unit_velocity`: instantaneous velocity of $t \mapsto \exp(t\Omega)$ at $t = 0$ is $\Omega$ itself (zero conversion factor).
   * `expSeries_rescaled_velocity`: any rescaled rate $c$ yields initial velocity $c$, so $c = 1$ ($e$) is the unique slope-1 base.
   * `qExp_log_deriv_recovers_generator`: dynamic self-ratio $\dot{q}(t) \cdot q(t)^{-1} = \Omega$ recovers `1` for $e^t$ and every generator $\Omega$ in general.
   * `expSeries_pos_tail` & `expSeries_strict_mono`: real unit motion is strictly positive and strictly increasing (single-valued $\ln : \mathbb{R}_{>0} \to \mathbb{R}$ with $\ln e = 1$).
   * `expSeries_one_in_open_2_3` (constructive non-vacuous open pinch $2 < \text{expSeries}\ 1\ N < 3$ for every $N \ge 2$ directly on `Kernel.Analysis.expSeries`) & `no_rat_valued_natural_exp` (Fourier's proof that no `Rat → Rat` function satisfies `IsExpLaw f 1`, i.e. $e \notin \mathbb{Q}$).
4. **Immediate Structural Edge Cases Proved on `qExp`:**
   * **Edge Case 1 — The Zero Horizon (`qExp_never_zero`):** Because $\exp(\Omega)\exp(-\Omega) = 1$, no finite generator $\Omega \in \mathbb{H}$ can ever reach `0`. Reaching `0` requires $-\infty$ in log-space.
   * **Edge Case 2 — 3D Non-Commutativity (`qExp_bch_quadratic_defect`, `qComm_i_j_nonzero`):** Naive log-space additivity ($\exp(A)\exp(B) = \exp(A+B)$) holds on commuting slices and fails at order $t^2$ by the exact commutator $\frac{1}{2}[A, B] = \frac{1}{2}(AB - BA)$ across distinct 3D axes like $i$ and $j$ ($[i, j] = 2k \neq 0$).
5. **Unified with `Kernel.Rules`:**
   * `eRuleSystem` embeds quaternion unit-motion convergence into `Kernel.Rules.RuleSystem`, proving soundness (`eRuleSystem_sound`), derivability of `qExp Ω` for every $\Omega \in \mathbb{H}$ (`eRuleSystem_qExp_cauchy`), and strict independence of the infinitary continuum rule (`eRuleSystem_cauchy_independent`).

---

## What Remains Deliberately Open (Next Decisions)

`E.lean` isolates **what $e$ fundamentally is** (unit `1` in logarithmic coordinates / unit motion on $\mathbb{H}$). The next layers — ready to pursue one at a time on top of `ToN.Math.E` — are:
* **Periodicity & $\tau = 2\pi$:** constructing the $90^\circ$ crossing $\tau/4$, antipodal 2-sphere collapse $\exp(\hat{\omega}\pi) = -1$, spinor period $\exp(\hat{\omega}\tau) = 1$, and spinor double cover ($\pi$ vs. $\tau$).
* **Fundamental Discrete Counting Bases (Primes):** unique prime log-basis $\{\ln p\}$ for $\mathbb{Q}_{>0}$ and incommensurability with continuous unit `1` ($e^q \notin \mathbb{Q}$).
* **Full Transcendence:** moving beyond degree-1 irrationality to full transcendence of $e$ and $\tau$ once the underlying number and prime foundations are settled.
