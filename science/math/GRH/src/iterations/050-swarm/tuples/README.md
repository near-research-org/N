# tuples — can a sign-reversing involution on 2k-tuples certify RH?

Codex's idea. RH ⇔ for every k ≥ 1 some D has L(N)^(2k) ≤ D·N^(k+1) (048,
`RH_iff_powerForm`). Expand L(N)^(2k) as the signed count of 2k-tuples of words
≤ N, each tuple signed by the direction of its total word. A sign-reversing
involution with few unmatched (fixed) tuples would then prove the bound. The fold
(041) is the model: inside one word, sub-word ↔ complement pairs off divisors
except at see-through words.

**Verdict.** Every *natural* involution we built leaves a constant fraction of
tuples (or at least (N/log N)^(2k)) unmatched, so it is nowhere near N^(k+1). An
involution that reaches the floor does exist once size-aware moves are allowed, but
we can only find it by global matching, and showing it is small is RH again. Tuples
never beat singletons. The obstruction is located precisely and **proved in Lean**
(`Isolation.lean`): moves that only add or remove glyphs cannot match the large
glyphs.

## 0. Three reductions (elementary, stated so nobody repeats them)

1. **k = 1 is vacuous.** L(N)² ≤ N² always, so for pairs the target D·N² equals
   the trivial count. The identity involution already works. The first real case is
   k = 2 (L⁴ ≤ D·N³, i.e. exponent 3/4), which is beyond the unconditional 7/8.
2. **Abstract involutions are free.** If P and Q are the positive and negative
   tuples, pairing any min(|P|,|Q|) of them gives an involution with exactly
   |L(N)|^(2k) fixed tuples. So "an involution exists" means nothing. All the content
   is in what moves are allowed and whether the fixed set can be *counted without
   computing L*.
3. **Tuples never beat singletons.** Say the moves on tuples act one coordinate at a
   time (a Cartesian product of move graphs). Then
   def(G□H) ≤ def(G)·def(H): use the G-matching on the first coordinate, and the
   H-matching on the second whenever the first is unmatched. Also
   def ≥ |signed count| = |L|². So if singletons reach the floor |L(N)|, tuples reach
   |L|^(2k), and if singletons leave cN, tuples leave about (cN)^(2k). This is
   checked numerically below: the pair deficiency is 0.93–1.00 × the singleton
   deficiency squared.

## 1. What any sign-reversing move must do (task 2)

λ is completely multiplicative, so the direction of a tuple depends only on the
total number of glyphs in it. Therefore **every composition-only rearrangement
preserves direction**: swapping a glyph between coordinates, moving a square factor,
divisor ↔ complement inside a product, (a,b) ↔ (b,a). None of them can be
sign-reversing. The 041 fold works because its sum is weighted by λ(d) for the
divisor alone, not by the direction of the whole word. A sign-reversing move must
change the total level by an odd amount. The minimal moves of that kind are:

- **add or remove glyphs** (n ↔ n·p, n ↔ n·p^odd). This uses composition only;
- **substitute**, e.g. one glyph for two (m·P ↔ m·q·r). This needs sizes, because
  the result must stay ≤ N;
- **chain steps** n ↔ n + j (𝒩 iterated j times).

### Theorem (Lean, `Isolation.lean`, axioms propext/Classical.choice/Quot.sound only)

A *divisibility move* takes a word to a divisor or a multiple of it, so it adds or
removes glyphs and never substitutes.

- `prime_moves_to_one`: inside 1..N, a glyph P with N < 2P can move only to the blank.
- `single_isolation`: any involution of 1..N made of divisibility moves fixes all
  but at most one of the glyphs in (N/2, N].
- `tuple_isolation`: any involution of m-tuples in [1,N]^m, each of whose moves
  changes one coordinate by a divisibility move, fixes at least
  a^m − m·a^(m−1) tuples, where a = #glyphs in (N/2, N].

With a ≍ N/(2 log N) (prime number theorem, not formalized) and m = 2k, the fixed
count is ≫ (N/log N)^(2k), far above N^(k+1) for every k ≥ 2. So **no involution
built from glyph toggles alone can certify the power form**. This holds whether the
toggles are greedy, optimal, or anything else.

### How bad it really is: maximum matching (checked numerically)

`matching.py` and `isolation.py` use Hopcroft–Karp on the graph with edges n — n·p
inside 1..N. The best possible single-glyph involution leaves

| N | \|L(N)\| | best single-glyph | / N | copy bound | walk bound | primes in (N/2,N] − 1 |
|---|---|---|---|---|---|---|
| 10³ | 14 | 130 | 0.130 | 105 | 97 | 72 |
| 10⁴ | 94 | 1368 | 0.137 | 1206 | 998 | 559 |
| 10⁵ | 288 | 13440 | 0.134 | 12009 | 9093 | 4458 |
| 10⁶ | 530 | 135090 | 0.135 | 117379 | 79461 | 36959 |

So about 0.135·N words stay unmatched. Allowing n ↔ n·p^odd gives exactly the
same numbers. Restricting the moves to glyphs ≤ y: y = 2 leaves N/3, y = 3 leaves
0.227N, y = 100 leaves 0.139N. The large glyphs matter, and they are the ones that
cannot move.

**Why (proof sketch; the Lean file proves the simplest case).** For a glyph
P > √N, the words m·P with m ≤ N/P form an exact copy of the graph on 1..N/P
(multiplying by P preserves edges). The only edges leaving the copy are m·P → m,
and they land in [1, √N). Hence

  def(N) ≥ Σ_{√N<P≤N} def(⌊N/P⌋) − ⌊√N⌋  (copy bound)  ≥ Σ_{√N<P≤N} |L(N/P)| − ⌊√N⌋.

Since L(x) ≡ x (mod 2), the walk bound is ≫ N/log N unconditionally. The copy
bound already accounts for 87% of the true deficiency. Of the unmatched words,
85–97% have a glyph > √N.

## 2. Natural rule-based involutions on tuples (task 1)

`greedy.py` uses the **fiber rule**. Take glyphs in increasing size. For glyph p,
group the surviving tuples by their p-free parts. Inside a group, pair tuples whose
total p-count has opposite parity (move: add or remove an odd number of p's,
distributed over the coordinates in any way). Keep the surplus with the fewest p's.
Each matched pair differs by an odd number of copies of one glyph, so the result is
an honest involution. The signed count of the fixed set was asserted to equal
L(N)^d in every run.

Singletons (d = 1): fixed words / N

| N | 10² | 10³ | 10⁴ | 10⁵ | 10⁶ | 10⁷ |
|---|---|---|---|---|---|---|
| \|L\| | 2 | 14 | 94 | 288 | 530 | 842 |
| fiber rule, keep low | 18 | 186 | 1852 | 18544 | 185418 | 1854266 |
| ratio | 0.18 | 0.186 | 0.1852 | 0.1854 | 0.1854 | 0.1854 |

Keeping the surplus with the *most* p's gives exactly N/3: everything sticks above
N/2 after ◆. Taking glyphs in decreasing order gives 0.26N.

Pairs (d = 2, k = 1), explicit on [1,N]²:

| N | L² | fiber rule F₂ | F₁² | F₂/F₁² | F₂/N² |
|---|---|---|---|---|---|
| 100 | 4 | 324 | 324 | 1.000 | 0.032 |
| 1000 | 196 | 34596 | 34596 | 1.000 | 0.0346 |
| 3000 | 1936 | 309234 | 309136 | 1.0003 | 0.0344 |

4-tuples (d = 4, k = 2), explicit on [1,N]⁴ for N ≤ 50: F₄ = F₁⁴ exactly at every
N tested (e.g. N = 50: 4096 fixed, against L⁴ = 1296 and N³ = 125000). The
asymptotic growth is ≈ (0.185N)⁴, exponent 4, against the target exponent 3.

Best possible single-glyph matching on pairs (`pairs_matching.py`, N ≤ 1000):
deficiency 15732 at N = 1000, against (130)² = 16900 for the singleton squared.
Mixing coordinates saves 7%, not a power of N.

**So lifting to tuples gives no saving.** The joint "total exponent of p" fibers,
which are the only genuinely new freedom in the tuple picture, behave like the
product.

## 3. The minimal extra move, and the involution that reaches the floor

`extra_moves.py`, `hmin.py` and `split_local.py` add moves to the glyph toggles and
recompute the maximum matching:

| N | \|L\| | glyph G | chain only, h=16 | G + chain h=1 | h=2 | h=3 | h=4 | h=5 |
|---|---|---|---|---|---|---|---|---|
| 10⁴ | 94 | 1368 | 580 | 220 | **94** | | | |
| 10⁵ | 288 | 13440 | 4862 | 2050 | 338 | **288** | | |
| 10⁶ | 530 | 135090 | 48486 | 21076 | 4166 | 784 | **530** | |
| 3·10⁶ | 942 | | | 63514 | 12782 | 2718 | **942** | |
| 10⁷ | 842 | | | 212602 | 40868 | 10982 | 2302 | **842** |

- **Glyph toggles + chain steps of length ≤ h reach the floor |L(N)| exactly.** The
  h needed grows slowly: 2 up to 10⁴, 3 at 10⁵, 4 up to 3·10⁶, 5 at 10⁷. The excess
  over the floor drops by a factor of about 5 for each extra unit of h, which
  suggests h_min ≈ ln N / (2 ln 5) (heuristic fit).
- **Glyph toggles + "split a glyph into two of comparable size"**
  (m·P ↔ m·q·r with P the largest glyph and qr within a factor c of P) also reach
  the floor exactly, for c = 2 and c = 1.1, at every N ≤ 10⁵ tested. A single
  substitution per glyph is not enough: "halve a glyph" (P ↔ ◆·r with r among the
  K glyphs nearest P/2) only cuts 0.134N to about 0.06N: at N = 10⁵, 6270, 5874
  and 5814 for K = 1, 2, 4 (`split_local.txt`). The N = 10⁶ split and halving
  matchings did not finish in 20 minutes and were dropped.
- Chain steps alone (no glyph moves) are far worse: h = 16 still leaves 0.05N.

So the minimal extra move is **size-aware**: a short chain step, or a substitution
that keeps the size. Composition alone is not enough (Lean theorem above). With
either move, the matching graph has no Hall obstruction except the global one, and
on tuples the product gives exactly L^(2k).

**Where it stops.** That floor-reaching involution comes from Hopcroft–Karp, a
global augmenting-path search, not from a rule. By König's theorem its fixed count is
max over one-direction sets X of (|X| − |Γ(X)|), and the set X = "all words of the
majority direction" already gives |L(N)|. So "the involution has ≤ N^(1/2+ε) fixed
points" is the Hall condition, and the Hall condition contains RH as its largest
case. No local rule we tried gets anywhere close (§2 and part (B) of
`split_local.txt`).

**Local rule with chain steps (checked).** First apply the fiber rule. Then scan
the survivors in chain order with a stack, cancelling the top against the next
survivor when their directions differ and they are at most h apart on the chain.
Fixed words left:

| N | \|L\| | fiber only | h=2 | h=16 | h=64 | h=256 | h=∞ |
|---|---|---|---|---|---|---|---|
| 10⁵ | 288 | 18544 | 8392 | 3288 | 1558 | 736 | 288 |
| 10⁶ | 530 | 185418 | 83444 | 33538 | 16204 | 7548 | 530 |

The leftover falls like about N/√h, the same decay as a random-sign walk, so a
local rule reaches the √N scale only once h ≈ N. That is the plain walk again:
h = ∞ is bracket cancellation, and it leaves |L(N)| by definition. With no glyph
moves at all, the same scan leaves about twice as much (26008 at N = 10⁶, h = 256).
The glyph moves buy a constant factor, not an exponent.

## 4. Exact involutions for modified walks (task 3)

- **Pointwise exact involutions are Euler-product identities, and they carry no
  zero information.** Suppose an involution acts inside the fiber over each word n
  (as the fold does) on a weighted family, with weight g multiplicative. Then it
  proves λ * g = h with h ≥ 0 the fixed-point count. In Dirichlet series,
  ζ(2s)G(s)/ζ(s) = H(s). If ΣH ≤ N^(1/2+ε), then H is analytic for Re s > 1/2, so
  G = H·ζ/ζ(2s) vanishes at every zero of ζ in Re s > 1/2. Transferring the bound
  from λ*g back to λ means inverting G, and G is zero-free there exactly when RH
  holds. The fold is the case g = 1, G = ζ: exact, unconditional, and silent.
  Unweighting it is L(N) = Σ_m μ(m)⌊√(N/m)⌋, which needs the class walk M (046
  stacking), and that is circular.
- **Smoothed walks** Σλ(n)φ(n/N) are RH-equivalent, but their weights are not
  counts, so there is no involution to be exact.
- **Beurling (heuristic, not tested here).** The fiber rule, the glyph toggles and
  even "next in size" chain steps are all defined in a Beurling generalized-integer
  system, using composition plus norm order. Any involution has ≥ |L_B(N)| fixed
  points, and in systems where RH fails that is ≫ N^(1/2+δ). So a proof that some
  involution of these kinds has few fixed points must use a property of the
  integers beyond composition and order, i.e. the additive chain proper. (The
  `beurling/` folder has systems that could test this.)
- The only known exact "involution" that carries zero information is theta
  inversion on see-through words (Poisson, t ↔ 1/t), i.e. the functional equation.
  It is additive, and it is not enough by itself (Davenport–Heilbronn functions
  have it and violate RH).

No modified walk with an exact involution whose bound implies RH was found. The
argument above shows that pointwise ones cannot exist without circularity.

## Status

- **Proved in Lean:** `Isolation.lean` (`prime_moves_to_one`, `single_isolation`,
  `tuple_isolation`), standard axioms only, no sorry. Build: `./build.sh`.
- **Checked numerically:** the deficiency tables (max matching, exact), the
  fiber-rule fixed counts with the signed-sum assertion, h_min(N) up to 10⁷, and
  product behaviour on pairs and 4-tuples.
- **Heuristic:** def ≈ 0.135N with a limiting constant; h_min ≈ ln N/(2 ln 5); the
  Beurling transfer argument in §4.

## Most promising next step

Look for a **local** rule (computed from n and a bounded neighbourhood, with
glyph toggles plus chain steps of length O(log N)) whose fixed set is
*describable*, as the fold's fixed set is the squares, and whose excess over |L(N)|
can be counted. The data show the moves are sufficient: the max matching reaches
|L| with h ≤ 5 up to 10⁷. What is missing is a rule plus a counting argument, and
§4 says that argument must use the additive chain itself, not only composition
and order.

## Files

`common.py` (sieve), `matching.py`, `isolation.py`, `extra_moves.py`,
`big_chain.py`, `hmin.py` / `hmin.txt`, `pairs_matching.py`, `greedy.py`,
`split_local.py` / `split_local.txt`, `Isolation.lean`, `build.sh`.
Run with `uv run -q --with numpy --with scipy --with numba python -B <script>`.

## Status

Historical Lean isolation obstruction and finite matching experiments.
A universal matching with the required small leftover remains unproved.
