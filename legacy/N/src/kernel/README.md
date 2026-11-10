> Historical implementation. The active shared theory is now
> `../../../FTN/FTN.lean` (in the sibling FTN repository). Its Lean gate is
> `python3 ../FTN/check.py` from the N repository. The Bend source below is
> preserved, including work in progress; it is no longer the authoritative rule.

# N's kernel, in Bend 2

The canonical N. One law, the isomorphism; everything else is a theorem. Bend 2 is only the
medium it is written and checked in.

## The law (`N.bend`)

The run starts at the big bang, and each tick appends one isomorph. This is `Isomorphism` from
`GRH/src/iterations/093-ftm/N.lean`, written so that nothing is assumed: no primes, no numbers
beyond the tick, no axioms.

- **time:** the tick.
- **births:** a tick where no earlier birth comes home. The first is tick 2.
- **balls:** ball 1, and one ball per birth so far. Ball 1 points along the first axis, and each
  birth turns a quarter turn from the one before (`Run.lean`'s directions). A ball's arrow at a tick
  is `Up` away, `Down` home once, `Still` home twice deep.
- **spin:** the sign the balls carry: the product of their arrows.
- **force:** the running sum of the spins.
- **`Iso(r)`:** the run `r` is the big bang, or a valid run followed by exactly the next isomorph.

## Writing N

An N file is claims, one per line. Nothing else: no comments, no keywords, no header; the file's
name is its name.

| write | means |
| --- | --- |
| `12` or `((())())` | a time, as a numeral or as its flower (`()` is 1, `(())` is 2) |
| `a→b` | the run from time a to time b |
| `→b` | the run from the big bang to time b |
| `↑ ↓ ·` | spins: away, home once, home twice deep |
| `a→↓↓` | run from time a to those spins: the time they end |
| `-2` | a force |
| `x ≅ y` | x and y are the same (`≇`: they are not) |

A run is the same as its spins (`→12 ≅ ↑↓↓·↓↑↓··↑↓·`), as its force (`→12 ≅ -2`), and as another
run with the same spins. A run to spins is the same as the time where they first end
(`1→··· ≅ 50`). Two times are the same when they are one time (`6 ≅ ((())())`).

Checking reads the law's own run (`Run.at`), which the theorems below show is the only one.

    ~/.bend/bin/bend main.bend FILE.n

prints `✓` for a claim that holds, `✗` for one that does not, `?` for a line it cannot read, and
exits 1 unless every claim holds. A run to spins searches 256 ticks; past that it reports `✗`.

## Theorems (`LAWS.bend` states, `PROOF.bend` proves)

| law | says |
| --- | --- |
| `Iso.exists` | the run exists at every time |
| `Iso.is_run` | anything the law accepts is the run up to its length |
| `Iso.unique` | two runs of the same length are the same: one universe |
| `Iso.not_everything` | the law rejects a wrong first tick: not everything is a run |
| `Dir.whole_turn` | four quarter turns are a whole turn |
| `Dir.second_reversed` | every second birth points the opposite way |
| `Dir.right_angle`, `Dir.not_reversed` | each birth is at right angles to the one before |
| `Spin.is_balls` | the spin is exactly the sign the balls carry |

## Files

- `N.bend`: the law. Definitions only.
- `LAWS.bend`, `PROOF.bend`: the theorems and their proofs.
- `Read.bend`: the compiler: reads N text and checks each claim against the run.
- `main.bend`: the command line (reads the file).
- `test/`: `holds.n` (every claim holds), `fails.n` and `unread.n` (every line rejected).
- `check.sh`: the gate.

## The gate

`./check.sh` passes only when Bend prints "All terms check." and: every law has a proof; no
`@unsafe` or `def f?(`, which skip Bend's termination check, anywhere, including the compiler; no
claims outside `LAWS.bend`; nothing from the parts of Base that rest on open laws (`F32`, files,
sockets, windows, audio, channels) outside `main.bend`; the compiler accepts `test/holds.n` and
rejects every line of `test/fails.n` and `test/unread.n`. Checked: removing a proof fails the gate,
and so does a false law.

## Not yet

- **Claims about every time.** The syntax checks claims about given times by running. Laws of every
  time (like `Iso.unique`) are proved here in Bend; writing them, and their proofs, in N is next.
- **FTN as the global scope**, once that syntax exists.
- **NoBankruptcy** (a birth always comes) and **NoMonopoly** (the spins average out), the two
  theorems of `N.lean`.
- **One N.** Once this kernel covers them, the other versions retire: the Python kernel and the
  legacy `.n` format (`src/lang`), the stage-1 Bend checker for that format (`src/checker`), the
  Swift re-checker, and the notations that are already history (027 gears, 040/041 glyphs, FTM.md's
  rings). Nothing is deleted before then; Lean stays as the optional cross-check.

## Honest status

The cross-discipline runner in [`../observations`](../observations/README.md)
reads this kernel directly, compares its finite arithmetic run with GRH, and
runs the physics/economics baselines with explicit native-coverage reporting.
Passing an empirical baseline is not treated as a prediction derived from N.

Infrastructure. The law and its theorems are checked by Bend 2.0.29 with no axioms and no
`@unsafe`, and N files of claims about given times compile and check. Not yet the authority: claims
about every time cannot be written in N yet, and the two theorems of `N.lean` are not restated here.
