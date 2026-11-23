# Playing with N1

Run everything from `src/lang`. The kernel checks every result, and nothing calls another prover.

## N1's own world

```sh
python3 -B n1.py run 12                          # the birth rule to tick 12, every step checked
python3 -B n1.py print 12 --as brackets          # the flower of 12: (()()(()))
python3 -B n1.py check twin                      # a module and what it uses: 51 theorems
python3 -B n1.py show twin.exact                 # a theorem and the rules it rests on
python3 -B n1.py prove nat_thm double 'eq(times(2, Z), plus(Z, Z))' --hyp 'tick(Z)'
                                                 # finds the induction itself; prints checked .n
```

```sh
python3 -B n1.py play 30                         # press play: the universe for 30 ticks, every frame checked;
                                                 # counting and multiplication read off the frames
python3 -B n1.py play 200 --roll                 # with rolling arrows: the pulls the frames carry (RH's, and chi_4's)
```

Write your own module in `lib/NAME.n` and run `python3 -B n1.py check NAME`. `lib/tutorial.n`
and the README's "Writing N1" section show the syntax.

## All of mathematics (set.mm)

Download set.mm once, at the commit the receipt names:

```sh
curl -LO https://raw.githubusercontent.com/metamath/set.mm/bb40d1b2c3884d73ff5e430da613fd8cd2bec584/set.mm
```

Then:

```sh
python3 -B n1.py metamath set.mm                 # N1's kernel checks all 48,188 theorems (~3 min)
python3 -B n1.py mm-prove set.mm '|- ( ( A e. RR /\ B e. RR ) -> ( A + B ) e. RR )'
                                                 # search over the library; prints the checked proof
python3 -B n1.py mm-lines set.mm musum           # every line inside the proof of musum
python3 -B n1.py mm-extract set.mm vmadivsum \
  '|- ( x e. RR+ -> ( log ` ( ! ` ( |_ ` x ) ) ) = sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( |_ ` ( x / n ) ) ) )' \
  mm.chebyshev.identity                          # one of those lines as a theorem of its own
python3 -B tactics/mm_mine.py set.mm             # mine the proofs around PNT and Dirichlet
```

- Statements use Metamath's ASCII: `( ph -> ps )`, `A. x ph`, `sum_ n e. A B`, and a backtick for
  applying a function: ``( F ` A )``. So the floor is ``( |_ ` x )``, μ is ``( mmu ` n )`` and Λ is
  ``( Lam ` n )``.
- The first `mm-prove` takes about 45 s, because it builds a cache next to set.mm. After that each
  one takes a few seconds.

## RH and GRH

```sh
python3 -B n1.py check mm_rh                     # RH (ζ, Mertens, clock forms), the middle rung, GRH
python3 -B n1.py show rh.littlewood              # RH in N1's own vocabulary
```

They are targets: stated and well-formed, never rules, and none of them is proved. The map of
what is proved around them is in `GRH/src/iterations/087-set-mm`.

## Two kernels

```sh
python3 -B test_kernel.py                        # 38 tests
swift/check.sh                                   # the Swift kernel re-checks every exported theorem
```
