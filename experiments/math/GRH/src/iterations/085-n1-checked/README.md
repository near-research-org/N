# 085: what N1's own kernel now proves, and the one law that separates the twin from the integers

All statements below are checked by N1's kernel (`N/src/lang`, no other prover). Each one rests only on
the listed rules of space (S1–S6, 082), placement, logic and library definitions. Run
`python3 -B N/src/lang/n1.py check universe twin`.

## The checked statements

**1. `arrows.tick.balance`: every tick but home has balanced divisor arrows.**

    |- or(eq(Z, ()), balanced(dsg(Z)))

- **Classically:** Σ_{d|n} μ(d) = [n = 1].
- **Proof:** petal induction. A new birth doubles the divisors and flips the new half (S3). A repeated
  birth comes home twice deep, so its new divisors have no arrow (S1).

**2. `universe.drawn.balance`: the same for every state the birth rule reaches.**

    st(T, F, Cs, K) |- or(eq(T, ()), balanced(dsg(F)))

- **The states:** `st` is generated exactly by S1.start, S1.home and S2.birth (`inductive st`), and
  `st.induct` is generated from that.
- **Uses `birthrule.never.empty`:** after the first tick the drawn flower is never the lone center.

**3. `universe.whole.universe`: up to every tick, the divisor arrows of all drawn flowers leave exactly
one pos, home.**

    acc(T, A) |- balanced((A* neg))

- **Classically:** Σ_d μ(d)·⌊N/d⌋ = 1 for every N. Each center d is counted once per homecoming.
- **Proof:** three generated inductions (`st`, `balanced`, `acc`) and `bal.union`.

**4. `twin.twin.exact`: over F_q[t], every shell past the first balances exactly.**

    |- balanced(sh(((N))))

- **Classically:** M_q(N) = Σ_{deg f = N} μ(f) = 0 for N ≥ 2.
- **What it rests on:**
  - the twin's counting law, `twin.count` (layer space):

        dv((N)) = (cp(q, dv(N))* sh((N))*);

    that is, the multiples of d in shell N are exactly q^(N − deg d) positions;
  - per-position balance (statement 1) and its sum over a shell (`shell.balance`);
  - multiset cancellation, proved by induction on `balanced` (`bal.drop`, `bal.cancel`).

## The one law

- **Both universes use the same rules,** S1, S2 and S3, and statements 1–3 hold in both.
- **The twin has one more law:** an exact count of multiples per shell, because its ruler (degree)
  is ultrametric. With it, statement 3's exact balance passes from the divisor arrows to the arrows
  themselves: statement 4.
- **The integers' count has a floor in it:** the multiples of d up to N number ⌊N/d⌋ =
  N/d − {N/d}. So statement 3 gives

      N·Σ_{d≤N} μ(d)/d = 1 + Σ_{d≤N} μ(d)·{N/d},

  and RH ⇔ the clock-position sum Σ_{d≤N} μ(d){N/d} = O(N^(½+ε)) (083 §1.1; a known equivalent via
  Σ μ(d)/d).
- **N1's reading:**
  - a center's position {N/d} is where its clock stands at tick N, an S1 reading;
  - the arrows are S3;
  - the ruler that cuts the clocks at N is space.

  RH is the statement that space cutting time's clocks costs at most the equal split.

## The two recursions, side by side

Regroup statement 3, the whole-universe balance, by the quotient k = n/d:
- **In the twin.** Shells are exact. Regrouping gives Σ_{k=0}^{N} q^(N−k)·M_q(k) = 0 for N ≥ 1, which
  is `twin.count`. Solving it shell by shell gives M_q(N) = 0 for N ≥ 2 exactly: statement 4.
- **In the integers.** Regrouping gives Mertens' identity, Σ_{k≤N} M(⌊N/k⌋) = 1. This is also an
  exact, deterministic recursion: M(N) = 1 − Σ_{k≥2} M(⌊N/k⌋). But it runs through the floored
  reaches ⌊N/k⌋ (S4's reach, cut by the ruler), and its solution wobbles.
- **RH, in N1 terms:** the solution of Mertens' recursion stays within N^(½+ε). That is the integers'
  counterpart of statement 4, with the floors in place of exact counts.

## Next in N1

- **The integer count law, stated next to `twin.count`.** The floor is a homecoming count at the
  reach (S1), and the clock positions are named N1 objects. Then 083's Target 3 (the pair floor) can
  be written over them.
- **The universal birth certificate,** that drawn flowers are the numerals, in N1, by `st.induct`
  with an invariant on the clocks. Then `acc` and `arrowsto` read as functions of the tick.
- **Target 1's induction over births** (084) needs an energy record and analysis. These come in as
  imported named facts first (K5), then as N1 packages.

## Status

Statements 1–4 are kernel-checked in N1, and each records the rules it rests on. The library
definitions (dsg, mu, the twin's shell structure) are axioms of the library layer, as written in
`N/src/lang/lib`. RH and GRH are **not** proved. This iteration records the checked facts and the exact
law the integers lack.
