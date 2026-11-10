# 055 — Which laws does Weil positivity need?

Weil's form on even test functions supported in [−L, L] (support S = 2L), in Zhu's
normalization:

  Q(f) = 2F(i/2)² + (1/π) ∫₀^∞ F(t)² Ψ(t) dt,
  Ψ(t) = Re ψ(1/4 + it/2) − log π − Σ_{glyph words n, log n < S} 2Λ(n) n^(−1/2) cos(t log n).

RH ⇔ Q ≥ 0 at every support. Glyph words can be resized one at a time, so each law of
N can be broken separately and positivity re-measured.

## Method ([weilform.py](weilform.py))

- **Basis:** the orthonormal Gegenbauer basis (1 − x²)⁴·C_j^(8.5)(x), even j. The Gram
  matrix is exactly the identity. The first Legendre basis was ill-conditioned and
  produced spurious negatives at 24+ modes; that artifact is gone.
- **Numerics:** F by 768-point Gauss–Legendre, and the t-integral by 16-point panels to
  t = 400/L. Double precision.
- **Checks:**
  - The chain side alone is positive at S = log 2 (λ = 1.8·10⁻³) and negative after it,
    as Connes–Consani report.
  - At S = 1, λ_min = 1.1·10⁻⁶ and decreasing in J, consistent with Zhu's certified upper
    bound λ* ≤ 1.05·10⁻⁶.
  - At S = log 3, λ_min goes from 1.7·10⁻⁷ to 6.7·10⁻⁸ as J goes from 12 to 32, consistent
    with Connes–Consani's "< 6·10⁻⁸".

## Results ([perturb.py](perturb.py), [edges.py](edges.py), [seethrough.py](seethrough.py)), J = 32

**1. Resizing ◆ to 2(1+δ).** This breaks ◆'s periodicity; its powers move with it.

| S | λ_min at the integers | admissible δ |
| --- | --- | --- |
| 1.0 | 1.1·10⁻⁶ | [−5.9·10⁻⁶, +2.9·10⁻³] |
| 1.1 (log 3) | 6.7·10⁻⁸ | [−2.9·10⁻⁷, +2.4·10⁻⁴] |
| 1.2 | 2.1·10⁻⁹ | [−7.8·10⁻⁹, +2.0·10⁻⁵] |
| 1.3 | 5.5·10⁻¹¹ | [−1.8·10⁻¹⁰, +7.7·10⁻⁷] |
| 1.44 | 4.2·10⁻¹⁴ | [−1.3·10⁻¹³, +3.7·10⁻⁹] (near double-precision limit) |

- **The window shrinks about 10× per +0.1 of support.** Positivity pins ◆ ever more
  tightly to 2.
- **2 sits on the lower edge.** The lower edge is only 3–5 λ_min below 2, a
  doubly-exponentially small distance. Making ◆ smaller kills positivity at once;
  making it slightly larger is briefly allowed.
- This reproduces and sharpens Connes–Consani §2.3 (negative at 1.9999 and at 2.0005).

**2. Resizing ● (3).** The same pattern, one step behind: [−2.9·10⁻⁵, +1.8·10⁻³] at
S = 1.2, and [−1.8·10⁻⁷, +3.1·10⁻⁵] at 1.3.

**3. The see-through word ◆◆ = 4.** This keeps ◆ = 2 and breaks composition only.

- At S = 1.44, dropping the ◆◆ term makes Q negative (−2.9·10⁻¹¹). The see-through
  word is needed.
- Moving only ◆◆ is admissible on [−2.8·10⁻⁵, +2.5·10⁻³], about 10⁶ times looser than
  moving ◆. Its presence matters; its exact position much less.

## The N reading

- Positivity forbids every glyph from sitting *earlier* on the chain than it does, and
  the allowed slack shrinks to nothing as the support grows. In N, ◆ = 𝒩(blank) is the
  first word after the blank. Each next glyph is the first word not reached by
  composing earlier ones (the sieve). The integers are the configuration in which every
  glyph is as early as the chain allows, and positivity sits exactly on that edge.
- The periodicity law (fixed size, the ring τp) carries most of the weight. The
  composition of see-through words matters less sharply.

## Honest status

- **These are numerics, not proofs.** Double precision limits trustworthy λ to about
  10⁻¹³; supports above 1.44 need mpmath (Zhu used 50 digits).
- **The edge-at-the-integers effect has a mundane explanation.** λ_min(δ) has slope of
  order 0.2–0.3 at δ = 0 while λ_min is tiny, so the lower edge is about λ_min/slope away.
  What N contributes is the sign: the slope is positive, so shrinking any glyph breaks
  positivity first.
- **Candidate statement, not proved and possibly known in another form:** among
  Beurling-type resizings of finitely many glyphs, the Weil-positive region at support
  S is a neighbourhood whose lower corner approaches the integers as S → ∞. A proof of a
  strong version ("positivity at every S forces the integers") would not by itself give
  RH, because the integers' own positivity is RH.
