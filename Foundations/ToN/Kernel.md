# Categories in N

A category has at least one **tick**. Each tick is one step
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
The symbol `0` has the least order and counts as one point. The tick
`12` has two points. Writing `0012` would give it four.

Write `""` for a tick with no points. The quotes delimit an empty row
and contribute no symbols. The [empty category](../../Langlands/SetTheory/∅.lean)
needs only the time prime `1`.

```lean
prelude
import Langlands.Primes.Time.«1»

""
```

This is the only cycle of width zero. Two or more empty ticks would
repeat the first. An empty tick can also occur in a longer cycle with
occupied ticks. For example, `"" → 1` takes two ticks and has width one.

The current alphabet, in order, is `0123i5ζ7`. The order of a symbol
and the size of a tick are independent. In `3i5` the last order is `5`
and the width is three. An absent point contributes nothing.

## Order and repetition

- **Monotonicity in memory.** Within a tick, orders may stay the same
  or increase from left to right. The tick `112` is allowed. In `121`
  the order drops from `2` to `1`. Each new tick starts its own order.
- **Anti-periodicity in time.** Write one complete cycle. A tick can
  recur within it, but a shorter sequence of ticks cannot repeat to
  give the whole cycle. For example, `12 → 3 → 12 → 3` repeats the
  two-tick cycle `12 → 3`.

## Primes

A prime is an **irreducible identity category**. Irreducibility alone
does not imply primality.

In the opening example, one prime specifies the extent of memory and
the other specifies the extent of time.

The [memory prime 3](../../Langlands/Primes/Memory/3.lean) spans
three points in one tick.

```text
123
```

The [time prime 2](../../Langlands/Primes/Time/2.lean) spans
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
import Langlands.Primes.Memory.«3»
import Langlands.Primes.Time.«2»

123

223
```

At the first tick, compare `1` with each order in `123`. All three memory
orders are at least `1`, so the result is `123`. At the second tick,
compare `2` with the same three orders. Only `1` falls below `2`, giving `223`.

## Phase, orientation and period

The **period** counts the ticks in one cycle. Import the time prime
of that period. If the widest tick contains any points, import the
memory prime of that width. A shorter tick ends after its last symbol.

```lean
prelude
import Langlands.Primes.Memory.i
import Langlands.Primes.Time.i

123i

12

123i

123
```

This category has period four. Its ticks have widths four, two, four
and three. The two occurrences of `123i` are different **phases**.
One leads to `12`, the other to `123`. Returning to the same symbols
does not necessarily complete a cycle.

Choose a starting phase and an **orientation**. Starting at the first
occurrence of `123i` gives these two traversals.

| Orientation | Start | Next | Next | Next | Return |
| --- | --- | --- | --- | --- | --- |
| Forward | `123i` | `12` | `123i` | `123` | `123i` |
| Backward | `123i` | `123` | `123i` | `12` | `123i` |

To write a traversal, begin with the chosen tick and follow the chosen
direction for one cycle. Keep the symbols of each tick in their original
order. The return to the starting phase is implicit.

A traversal yields one **whole tick** at a time. In the example the
forward widths are `4 → 2 → 4 → 3`. The return to the first tick takes
four advances even though its row recurs after two. To change the
entry phase, move whole ticks from the front to the back. To reverse
orientation at that phase, keep the first tick and reverse the remaining
ticks. One direction applies throughout a traversal.

The written period counts these advances. An occurrence of `i` inside
a row occupies one point. Traversing the time prime `i` takes four
ticks. The kernel does not silently replace one with the other.

The kernel compares the cycle with each of its other starting phases.
If the entire sequence matches, the period is shorter than written.
The same comparison covers both directions. Going back one tick in a
four-tick cycle reaches the same phase as going forward three.

## Transposition

Read each column from top to bottom as a new tick. This exchanges period
and memory width. It preserves every symbol, including every `0`.

An empty tick contributes no point to any column. Transposing would
erase that tick, so a reversible transpose requires every tick to be
occupied. Line up the beginnings of the ticks
and check three things in the chosen phase and orientation.

1. **Widths never increase.** A missing symbol must come at the end of
   its column. Otherwise closing the gap loses where it was.
2. **Columns never decrease.** Each column must be a valid memory order.
3. **The columns form one primitive cycle.** For example, `11 → 22`
   would become `12 → 12`, which repeats a single tick.

Under these conditions a second transpose restores the original.
Compare `13 → 22`. Reading down gives `12` and `32`. Starting at `22`
instead gives `21` and `23`. Neither phase works. This rules out a
direct transpose, but leaves other ways of trading time for memory open.
