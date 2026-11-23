# 027 — Variables in N

Historical notation snapshot; see [N/src/docs/N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md) for the current language.

## Locked rules (2026-11-03, revision 2)

**Symbols**

| symbol | meaning |
| --- | --- |
| `p`, `N` | any prime, any natural |
| `τp`, `τ2` | a prime gear. Only primes; `τ1` is not allowed. |
| `τN` | N's word: its chain of gears. It exists because of the FTM. |
| `→` `←` | clicks: counting, adding, subtracting |
| `↻` `↺` | spins: clockwise and counter-clockwise turns of a whole train |
| `≅` | the same, as a one-to-one match |

**Rules**

1. **Gears written side by side lock into a train, and multiply.** `τ2τ3` is 6.
   A bare word is the whole number it builds.
2. **Clicks alone are a number.** Clicks in a row add: `→N→1` is N + 1, and
   `←` subtracts.
3. **Clicks in front of a train land somewhere on it** (a position).
   - `→2τ3` is notch 2 of ring 3.
   - A full spin is home: as a position, `↻τp` is home on ring p.
   - `→Nτ2 ≅ ↻τ2` tests whether N clicks land home. Its verdict is "depends":
     true for even N, false for odd N.
4. **A spin is one full turn of the whole train,** until every gear is home at
   once. The turn glyph in front gives the direction and the number of spins:
   bare means one, and a count gives that many.
   - Spins multiply: `↻2τ2τ3` is 36, and `↻pτN` is N^p.
   - `↺` divides: `↺1τ2` is 1/2.
   - Spin counts in a row add: `↻2↺1τN` is N.
   - Each train has its own spin glyph: `↻τN↺1τ2` is N/2.
   - The full cycle is a spin: `↻τ2τ3` is 6 (it takes 6 clicks).
5. **A bare turn glyph after the train is the direction the turn comes out.**
   Meshed gears alternate, so each gear flips the turn once per spin. That
   direction is how N says even or odd:
   - `↻τp↺`: any single gear flips the turn;
   - `↻τN↻`: any N whose word is even;
   - `↻2τN↻`: squares are see-through, for every N.
6. **`≅` is a one-to-one match, both ways.** The same letter means the same
   value on both sides.
7. **Records are for any `p`, `N`.** Each gets a verdict:
   - **holds:** true for every value;
   - **depends:** true for some values only;
   - **never:** true for none.

   Size uses a leftover: `→3→N ≅ →5` depends (N = 2), so 3 fits into 5.

**Derived laws**
- Squares are see-through (030).
- N and N + 1 share no gear (027).

**RH in N.** One step per number from 1 to N: `→` if its word comes out `↻`,
`←` if it comes out `↺`. RH says the walk stays within about √N of home.

**Open**
1. **A leftover for comparing two sizes that both change with N.** RH needs one:
   the walk up to N fits within √N. The gap between them is not N itself.
2. **A train variable whose gears can turn either way** (spins, not clicks).
   A root is a spin: √2 is half a spin of `τ2`. "√2 is irrational" reads: no
   train, spun twice, gives `τ2`. Spinning twice doubles every gear count, so
   every count comes out even, and `τ2` has an odd count (1). This needs one
   variable, "any train", whose gears may turn backwards (`↺`), which covers
   fractions. No second natural and no clicks are needed. The whole-number
   version already works: `↻2τN ≅ τ2` is never. (Clicks on a train are also
   fractions of a turn, but roots belong to spins.)
3. **A spin acting on a ring.** Decided: steps happen in sequence on one ring.
   A click adds (moves the position), and a spin by a train multiplies the
   position. Nothing composes. Fermat then reads: on ring p, spinning by N
   p times lands where spinning by N once lands. Still open: how to write "a
   spin acting on ring p" so that its train does not merge into ring p's train.
4. **The code catching up.** The checker (`nplay.py`) and the Bend sources lag
   behind these rules, and `N.bend` still accepts `τ1`.

---

Earlier versions follow, for reference.

## Current rules (no τ1, full cycle). Checker: `nplay.py`

- `p` is any prime and `N` is any natural. The same letter means the same value
  in a record.
- Rings take only primes: `τ2`, `τp`. `τ1` is a syntax error.
- `τN` is the word of N: the chain of prime rings that makes N. It is a word,
  not a ring.
- A bare word is the whole number it builds: `τ2τ3` is 6.
- Arrows in a row add: `→N→1` is N + 1. `←` subtracts.
- `→kW` is the full cycle. Step k clicks at a time on ring W until you are home;
  the record is the total distance (the lcm of k and |W|). A bare `→` steps one
  full ring.

| record | verdict | meaning |
| --- | --- | --- |
| `→2τ3 ≅ τ2τ3` | holds | stepping 2 on ring 3 travels 6 |
| `→τp ≅ τp` | holds | a full spin is the ring itself |
| `→N ≅ τN` | holds | the FTM: count N ≅ word of N |
| `→Nτp ≅ τpτN` | depends | N generates ring p (p does not divide N) |
| `→Nτp ≅ →N` | depends | p divides N |
| `→Nτpτp ≅ →N` | depends | p² divides N, the case where μ(N) = 0 |
| `→2τN ≅ τ2τN` | depends | N is odd |

Every ingredient of μ(N) is now a record: whether p divides N, and whether p²
divides N.

**The word of N + 1 needs no new syntax.** Read it ring by ring with gears:
`→N→1τp ≅ →N→1` holds exactly when `τp` is in the word of N + 1. This matched
the prime factors for every N < 2000.

**N and N + 1 share no ring.** If `τp` were in both words, the gears would close
on the difference `→N→1←N`, which is `→1`. `→1τp ≅ →1` never holds: a one-tooth
step goes all the way round any prime gear. The control `→N→2←Nτ2 ≅ →N→2←N`
holds, because N and N + 2 can share `τ2`.

**Still missing for RH:** a running total (adding the sign of every number up
to N), "even or odd number of rings" for the sign, and size ("at most").

--- | --- | --- |
| `→2→2 ≅ →4` | holds | 2 + 2 = 4 |
| `→N→1 ≅ →N` | never | N + 1 is a new number |
| `→Nτp ≅ τp` | depends | p divides N |
| `→Nτpτp ≅ τpτp` | depends | p² divides N |
| `→N→1τp ≅ τp` | depends | p divides N + 1 |
| `→Nτ2 ≅ →N→1τ2` | never | consecutive numbers differ on ring 2 |
| `→τp ≅ τp` | holds | a full spin is home |

**Missing: multiplying two naturals.** N can only add, because it cannot be a
ring. p can do both (`→p` and `τp`). So N·N, N³ and Fermat's N^p cannot be
written.

---

Earlier versions follow, for reference.


**Current rules (no marks).** Use `nodial.py`.

- `p` is any prime and `N` is any natural, the same p or N everywhere in a
  record. Nothing else is a variable.
- Rings take only primes: `τ2`, `τp`. A word `τaτb…` is one ring of size a·b….
- Arrows take a number, `N` or `p`: `→3`, `→N`, `→p`. A bare `→` is one full
  spin of the ring that follows.
- Repeated arrows multiply: `→a→b` is a·b clicks.
- A side is a position on the circle, clicks ÷ ring size, with full turns
  counted as home. `≅` compares positions, and it also means "there is".

| record | verdict | meaning |
| --- | --- | --- |
| `→τp ≅ τp` | holds | a full spin is home |
| `→N→pτp ≅ τp` | holds | any multiple of p brings ring p home |
| `→Nτp ≅ τp` | depends | home exactly when p divides N |
| `→pτpτp ≅ τpτp` | never (tested) | p clicks never bring ring p² home |
| `→Nτ2τ3 ≅ →Nτ3τ2` | holds | carry composition commutes |
| `→N→N→Nτ3 ≅ →Nτ3` | holds (tested) | Fermat's little theorem for p = 3 |

Fermat's little theorem appears with no extra rule, for each fixed prime.

**Full stack (tried, then rejected: `→→` is a syntax error in N).** The trial
read a bare `→` in front of an arrow as stacking that arrow one full spin: on `τp`, `→→N` is `→N` stacked p times, which is N^p. A stacking count
that is a product of primes is stacking by each prime in turn, so nothing else
is needed.

| record | verdict | meaning |
| --- | --- | --- |
| `→→Nτp ≅ →Nτp` | holds | Fermat for every prime p. Lean: [FullStack.lean](FullStack.lean), `full_stack`, standard axioms only |
| `→→2τp ≅ →2τp` | holds (tested) | the same law with base 2 |
| `→→Nτpτp ≅ →Nτpτp` | depends | fails on ring p² |
| `→→Nτ3τ5τ7 ≅ →Nτ3τ5τ7` | depends | fails on ring 105 |
| `→→Nτ3τ11τ17 ≅ →Nτ3τ11τ17` | holds (tested) | holds on ring 561, a Carmichael number |

The full-stack law holds on prime rings and on Carmichael rings, and fails
everywhere else. Here, 561 is the ring the law cannot tell apart from a prime.

The checks and the Lean proof are valid. The spelling `→→` is not. Stacking
still needs a valid N spelling.

---

The earlier version with marks (`p′`, `N′`) is kept below for reference.


A prototype of N with more than one variable. It is not yet in the N syntax
files.

## Proposed rules

- `τp, τp′, τp″, …`: any prime ring. The same mark means the same ring.
- `→N, →N′, →p, …`: spin any natural number of times. A prime is a natural, so
  `→p` is allowed.
- Rings take only primes, and arrows take naturals. There is no `τN`.
- `→N` repeats whatever follows it, so `→a→bτ1` is a·b turns.

A variable means "any", and nothing else: no limits, no infinity, nothing to
solve for. A record is checked for every choice and gets one of three verdicts:

| verdict | meaning |
| --- | --- |
| `holds` | true for every choice |
| `never` | false for every choice |
| `depends` | true for some choices and false for others, with examples |

`python3 -B nvars.py '<record>' …`

## Results

| record | verdict | meaning |
| --- | --- | --- |
| `τpτp′ ≅ τp′τp` | holds | any two rings compose in either order |
| `τpτp′ ≅ τpτp` | depends | true only when p′ = p |
| `→N→N′τ1 ≅ →N′→Nτ1` | holds | any two counts multiply in either order |
| `→N→Nτ1 ≅ →2→N′→N′τ1` | never | N·N = 2·N′·N′ has no solution, so √2 is irrational |
| `→N→Nτ1 ≅ →p→N′→N′τ1` | never | √p is irrational, for any prime p |
| `→τ2 ≅ →Nτ1` | never | √2 is not a whole number |
| `→N→Nτ1 ≅ →4→N′→N′τ1` | depends | √4 = 2/1 (control) |

**The N proof.** By the FTM, each count is a word of prime rings. Count the
ring `τp` on both sides. `→N→N` contributes it an even number of times, and
`→p→N′→N′` contributes an odd number, so the two sides never match.
[RootParity.lean](RootParity.lean) is that proof in Lean. `root_prime_never` uses
only `propext`, `Classical.choice` and `Quot.sound`.

With one variable, this statement could not be written down at all.

## Artin's conjecture

Artin's conjecture says 2 generates ring p for infinitely many p. In N:

- **Doubling is native.** `→2` repeats a spin twice, so doubling a notch on
  `τp` is `→2` applied to that notch's spin.
- **"There is" is `≅`.** An isomorphism means one exists. Lean's `Generates`
  is `Nonempty (Isomorphism …)`. So "2 generates τp" says: doubling on `τp`,
  away from home, ≅ one step on the ring of size p − 1.
- **"Infinitely many" means isomorphic to the naturals.** The primes where 2
  generates, taken together, ≅ `→N`.
- **Open:** how to refer to a collection such as "the primes where 2 generates",
  and whether "at most" should read "≅ a part of".

## √2 on prime rings (current rules)

`→N→Nτp ≅ →2τp` asks whether some N squares to 2 on ring p. Tested on primes
up to 97: it has a solution exactly when p is 1 or 7 mod 8. For τ73, the root
is 32, which is above the search range.

[RootTwoRings.lean](RootTwoRings.lean), `root_two_on_ring`, proves this for
every odd prime, with standard axioms only. The proof is Mathlib's
(`ZMod.exists_sq_eq_two_iff`, Gauss), not one derived in N. N cannot yet write
"exactly when" or "or".

## Status

Historical syntax experiments, finite checks and selected Lean root-parity,
Fermat and quadratic-residue results. The successive checker dialects are
retained snapshots, not the current N1 grammar. None proves RH or Artin.
