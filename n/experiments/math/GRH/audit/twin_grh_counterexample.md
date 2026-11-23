# Mathematical Audit Guard: Twin GRH All-Shell Bound Refutation

**Provenance**: Sibling repository `N1` milestone round `001-breakthrough` (`N1/loop/rounds/001-breakthrough/RESULT.md`).  
**Integration Status**: Permanently banked in FTN under `n/experiments/math/GRH/audit/` as an architectural audit guard.  
**Machine-Checked Lean Guard**: `n/experiments/math/GRH/audit/TwinGRHCounterexample.lean` (`GRHAudit.twin_grh_naive_bound_refuted`).

---

## 1. Statement of the Refuted Inequality

In preliminary twin GRH explorations, the following all-shell bound was proposed:

\[
\left|\sum_{\substack{f\text{ monic}\\\deg f=N}}\chi(f)\mu(f)\right|^2 \le N^{2D}q^N.
\]

where $q$ is the prime power order of the base field $\mathbb{F}_q$, $D = \deg M$ is the modulus degree, and $N$ is the shell degree.

---

## 2. Exact Symbolic Algebraic Counterexample

Take parameters:
- Base field: $q = 3$ ($\mathbb{F}_3$).
- Modulus polynomial: $M(t) = t^3 - t + 1$.
- Modulus degree: $D = 3$.
- Shell degree: $N = 1$.

### 2.1 Irreducibility and Field Extension
For every $a \in \mathbb{F}_3 = \{0, 1, 2\}$:
- $M(0) = 0 - 0 + 1 = 1 \neq 0$
- $M(1) = 1 - 1 + 1 = 1 \neq 0$
- $M(2) = 8 - 2 + 1 = 7 \equiv 1 \neq 0 \pmod 3$

Thus $M(t)$ has no root in $\mathbb{F}_3$, and since $\deg M = 3$, it is irreducible.  
Write $K = \mathbb{F}_3[\alpha] = \mathbb{F}_3[t]/(M)$, so $|K| = 3^3 = 27$ and $\alpha^3 = \alpha - 1$.

### 2.2 Quadratic Dirichlet Character
Define the quadratic character modulo $M$ by:
- $\chi(f) = 0$ when $M \mid f$.
- $\chi(f) = f(\alpha)^{13}$ for $M \nmid f$, interpreted as $\pm 1 \in \mathbb{C}$.

The multiplicative group $K^\times$ has order $|K| - 1 = 26$. For any nonzero element $z \in K^\times$, $(z^{13})^2 = z^{26} = 1$, so $z^{13} \in \{-1, +1\}$.  
Since $\chi(-1) = (-1)^{13} = -1 \neq 1$, $\chi$ is nonprincipal and multiplicative. Because $M$ is irreducible, $\chi$ is primitive.

### 2.3 Evaluation on Linear Monic Polynomials ($N = 1$)
Every monic linear polynomial in $\mathbb{F}_3[t]$ is of the form $f(t) = t - a$ for $a \in \mathbb{F}_3$.  
Set $\beta = \alpha - a \in K^\times$. In characteristic 3:
\[
\beta^3 = (\alpha - a)^3 = \alpha^3 - a^3 = (\alpha - 1) - a = (\alpha - a) - 1 = \beta - 1.
\]
Then:
\[
\beta^9 = (\beta^3)^3 = (\beta - 1)^3 = \beta^3 - 1 = (\beta - 1) - 1 = \beta - 2 = \beta + 1.
\]
Multiplying together:
\[
\beta^{13} = \beta^9 \cdot \beta^3 \cdot \beta = (\beta + 1)(\beta - 1)\beta = (\beta^2 - 1)\beta = \beta^3 - \beta = (\beta - 1) - \beta = -1.
\]
Consequently, for every $a \in \mathbb{F}_3$:
\[
\chi(t - a) = (t - a)(\alpha)^{13} = (\alpha - a)^{13} = \beta^{13} = -1.
\]

### 2.4 Twisted Shell Sum Calculation
For degree 1 polynomials, the Möbius function evaluates to $\mu(t - a) = (-1)^1 = -1$.  
The product for each linear term is:
\[
\chi(t - a)\mu(t - a) = (-1) \cdot (-1) = 1.
\]
Summing over all 3 monic linear polynomials $a \in \mathbb{F}_3$:
\[
\sum_{a \in \mathbb{F}_3} \chi(t - a)\mu(t - a) = 1 + 1 + 1 = 3.
\]
The squared absolute value is:
\[
\left|\sum_{\substack{f\text{ monic}\\\deg f=1}}\chi(f)\mu(f)\right|^2 = 3^2 = 9.
\]

### 2.5 Contradiction to the Proposed Bound
Evaluating the proposed bound at $q = 3, D = 3, N = 1$:
\[
N^{2D} q^N = 1^{2 \cdot 3} \cdot 3^1 = 1^6 \cdot 3 = 3.
\]
The inequality requires:
\[
9 \le 3,
\]
which is **strictly false**.

---

## 3. Mathematical Consequences for FTN Architecture

1. **No Naive $N^{2D}$ Bound**: Any formalization in FTN or downstream modules must **not** assume $|\sum \chi \mu|^2 \le N^{2D} q^N$.
2. **Weak-Composition Bound**: If $L(u, \chi) = \prod_{j=1}^d (1 - \alpha_j u)$ with $1 \le d \le D - 1$ and $|\alpha_j| \le \sqrt{q}$, expanding the inverse geometric series yields weak compositions of $N$ into $d$ parts:
   \[
   \left|[u^N]\frac{1}{L(u, \chi)}\right|^2 \le \binom{N+d-1}{d-1}^2 q^N \le \binom{N+D-2}{D-2}^2 q^N.
   \]
   At $N = 1, d = 3$, the factor $\binom{1+3-1}{3-1} = \binom{3}{2} = 3$, giving $3^2 \cdot 3 = 27 \ge 9$.
3. **Simpler Uniform Bound**: Alternatively, $(N + 1)^{2D} q^N$ gives $(1+1)^6 \cdot 3 = 64 \cdot 3 = 192 \ge 9$.
4. **Permanent Audit Role**: This counterexample is preserved to ensure that future automated proof agents do not adopt unverified all-shell bounds.
