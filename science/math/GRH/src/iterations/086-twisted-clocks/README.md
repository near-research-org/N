# 086: GRH as clock readings, and why the twin's characters already need positivity

Read with 083 (structure map) and 085 (what N1's kernel proves).

## 1. The untwisted and twisted whole-universe identities

N1 proves the whole-universe balance (085, statement 3): up to tick N, all divisor arrows leave only
home,

    Σ_{d≤N} μ(d)·⌊N/d⌋ = 1.                                                   (U)

Here ⌊N/d⌋ is clock d's homecoming count at tick N. For a Dirichlet character χ mod q (an allowed
arrow field, 082: it composes, S3, and lives on the level-q clock, S1), χ is completely multiplicative.
So Σ_{d|n} μ(d)χ(d)χ(n/d) = χ(n)·Σ_{d|n} μ(d) = [n = 1]: every tick's twisted divisor arrows balance,
because they all carry the same turn χ(n) (§3 checks this in N1). Summing over n ≤ N,

    Σ_{d≤N} μ(d)χ(d)·S_χ(⌊N/d⌋) = 1,    S_χ(y) = Σ_{k≤y} χ(k).                 (U_χ)

For χ non-principal, a full turn of the level-q clock sums to 0 (Σ_{a mod q} χ(a) = 0). So S_χ(y)
depends only on where y stands on the level-q clock, and |S_χ| ≤ φ(q).

**Reading (U) and (U_χ) side by side:**
- **RH:** in (U) the weight is clock d's homecoming count ⌊N/d⌋ = N/d − {N/d}. RH ⇔ the
  clock-position sum Σ μ(d){N/d} = O(N^(½+ε)) (083 §1.1, 085).
- **GRH for χ:** in (U_χ) the weight is the level-q clock's reading of clock d's homecoming count. The
  weights are bounded and periodic, with no N/d main term. GRH for χ ⇔
  M_χ(N) = Σ_{n≤N} μ(n)χ(n) = O(N^(½+ε)), the same kind of statement as RH.

Both are "births' arrows weighted by clock readings, within the equal split". RH reads clock d at tick
N; GRH reads the level-q clock at clock d's count.

## 2. The twin: counting gives ζ for free, but not the characters

Over F_q[t] (085, statement 4), regrouping by quotient gives the shell recursion
Σ_{k=0}^{n} q^(n−k) M_q(k) = 0 for n ≥ 1, which solves to M_q(n) = 0 for n ≥ 2. Exact counting
alone gives the twin's ζ_q(u) = 1/(1 − q u), with no zeros at all.

For a character χ mod m of F_q[t], the same regrouping gives
Σ_{deg d ≤ n} μ(d)χ(d)·Σ_{deg k = n − deg d} χ(k) = [n = 0]. The inner sum over a whole shell vanishes
once the shell is at least deg m (whole turns of the level-m clock). So the recursion has finitely many
terms, and L(u, χ) is a **polynomial** of degree < deg m: finite genus. But where its zeros lie
(|u| = q^(−½), the equal split) does **not** follow from counting. It is Weil's theorem (1948), which
needs positivity (Hodge index on C × C) or Stepanov's auxiliary polynomials (083 §1.2–1.3).

**So, even in the twin, the untwisted arrows balance by counting, while twisted arrows need
positivity.**

## 3. What this suggests for the integers

The integers' ζ behaves like the twin's *twisted* L-functions, not like the twin's ζ. It has
infinitely many zeros, and its balance is not exact. The extra in the integers is the archimedean
ruler (space, 083 §1.1), which enters (U) exactly as a twist enters (U_χ): through a clock reading
in place of an exact count. If this reading is right:
- **Space acts like a character.** The real ruler twists the integers' births the way χ twists the
  twin's.
- **The integers' RH is therefore a "twisted" RH.** It needs positivity, not counting, as Weil's
  needs for the twin's characters. That matches 083's ranking: Target 1, positivity across births.
- **The twin's characters are the natural testing ground.** Weil's positivity proof is complete there.
  Writing it in N1 (C × C as pairs of placements, Frobenius as the tick on points, the Hodge index as an
  energy record) is the precise model for what Target 1 must find for the integers.

This is a reading, not a theorem. The analogy "the archimedean place behaves like a character" has
precedents (Weil's adelic view, Deninger's and Connes' archimedean cohomology), and the N1 form here is
new only in wording.

## 4. Checked in N1

`N/src/lang/lib/twisted.n` defines turned arrows (an arrow with a turn) and the rotation of a multiset.
It proves `tick.twisted.balance`: every tick but home has balanced twisted divisor arrows, all
carrying the tick's own turn. It is derived from `arrows.tick.balance` by induction on `balanced`.

## Status

§1's identities are classical (Dirichlet convolution), written in N1's words. §2's facts are classical
(rationality of L(u, χ) over F_q[t]; Weil 1948). §3 is a reading. §4 is kernel-checked in N1.
