# Categories in N

A category is written as a sequence of **ticks**. Each tick is one step
in time. The points in space available at each tick are its **memory**.

## Reading a category

```text
111

112
```

Each symbol gives the order of one point. Write the symbols of a tick
side by side with no spaces. A blank line advances time by one tick.
The first tick has three points of order `1`. The second has two of order
`1` and one of order `2`.

Read each tick on its own. A point has no identity across ticks.
Write `0` for null space. It counts as one symbol, so ticks of the same
width can have different numbers of nonzero orders.

## Order and repetition

- **Monotonicity.** Order may stay the same or increase in memory and
  in time. For example, `112` is monotonic. In `121`, the order drops
  from `2` to `1`.
- **Anti-periodicity in time.** A shorter sequence of ticks cannot repeat
  to give the whole category. Two identical ticks followed by a different
  tick are allowed. Two identical ticks alone repeat a single tick.

## Primes

A prime is an **irreducible identity category**. Irreducibility alone
does not imply primality.

In the example above, one prime specifies the extent of memory and
the other specifies the extent of time.

The [memory prime 3](../Standard%20Library/Primes/Memory/3.lean) spans
three points in one tick.

```text
123
```

The [time prime 2](../Standard%20Library/Primes/Time/2.lean) spans
two ticks with one point each.

```text
1

2
```

## Composites

A **composite** is a category built by combining other categories.
The same primes can give different composites depending on how their
orders interact.

For example, combine memory prime `3` and time prime `2` by taking the
greater order wherever the two meet.

```lean
prelude
import Primes.Memory.«3»
import Primes.Time.«2»

123

223
```

At the first tick, compare `1` with each order in `123`. All three memory
orders are at least `1`, so the result is `123`. At the second tick,
compare `2` with the same three orders. Only `1` falls below `2`, giving `223`.

## Why a staircase appears

Read **across** each tick for memory and **down** each column for time.
In the composite above, the rows read `123` and `223`. The columns read
`12`, `22`, and `33`. None decreases.

Once an order is reached, everything to its right and below must be at
least that large. With each tick, the first place that reaches that
order can only stay put or move left. Tracing that boundary gives a
staircase.

Monotonicity alone allows either `223` or `233` after `123`. Taking the
greater of the two prime orders is what selects `223` in this example.

The staircase is easiest to see at `0`, the least order.

```text
001

012

123
```

Every symbol above or to the left of a zero must also be zero. So zeros
can only begin a tick, and the number of leading zeros can only stay
the same or decrease. Here it goes from two to one to none.

Writing `12` followed by `02` would put the zero first in its tick,
but the first column would drop from `1` to `0`. The order in time
rules that out.
