# Births

The variety comes from context. Instances of one model share their priors, so each birth agent
gets a different angle and a different pack of sources. A verifier can remove variance but not bias:
the labels can mark bad births, but they cannot create the good one nobody proposed.

## Effort

Births want breadth, not depth: on a biased prior, longer thinking means deeper circling. So rounds mix
efforts across the angles: about half the agents at medium effort, half at high, none at max (max is
for Codex on the picked task). A round can add more agents instead of more effort per agent.

## What agents read

`loop/LIBRARY.md` (from `python3 -B loop/library.py`): every library module's names and statements on
one index, instead of the sources. Then the round's `TARGET.md`, `docs/N1.md` for the syntax, and only
the modules their angle needs.

## The angles

1. **Smallest case first.** The target on the smallest clock or the first frames: what is the first
   instance that is not trivial?
2. **The movie.** An invariant that holds at `play.start` and survives one tick (`frame.induct`).
3. **Clocks and turns.** Restate the target through clocks, walks and the law of turning (`turns`,
   `parseval`, `signal`, `sieve`).
4. **Restate.** A stronger form, a weaker one, or a generalization that is easier to induct on.
5. **The nearest classical theorem, translated.** Name its source. The translation into N1 is the
   birth, not the citation.
6. **Physics.** What conserved quantity or symmetry would make the target true?
7. **Economics.** What is scarce, what is its price, and what is being economized?
8. **Adversary.** Try to break the target: find the obstruction or the smallest counterexample. A
   birth may be "this is false as stated, and here is the repair".

## The prompt

Each agent receives this, with `{round}`, `{angle}`, `{target}` and `{context}` filled in:

> You are a birth agent in Near's research loop, round {round}, angle: {angle}.
>
> Target, as Pedro stated it: {target}
>
> Context (sources, earlier rounds, ruled-out routes): {context}
>
> Propose 3 to 10 new targets that would move the main target forward from your angle: lemmas,
> invariants, restatements, or new definitions. Write them as one N1 module:
>
> - `module loop_{round}_{angle}`, with `uses` naming existing library modules only;
> - each new `mark`, `function` or `rule` commented `-- NEW (library definition)`, or
>   `-- NEW RULE OF SPACE (needs Pedro)`;
> - each candidate as `target name: |- statement`, with conditions written as `imp(A, B)`;
> - a comment above each target saying in one or two sentences why it helps.
>
> Use only N1's vocabulary (`docs/N1.md`, `n/lang/lib/`). Do not prove anything, and do not use
> numerics as evidence. Prefer the surprising birth to the safe one; every birth reaches Pedro, labelled by the kernel. Return the module text and nothing else.

## Writing the files

The session running the round saves each module as `candidates/loop_{round}_{angle}.n` and runs
`check.py`. A module the kernel rejects is fixed only if the fix is mechanical (a missing `uses`, a
typo); otherwise it stays REJECTED, with the kernel's message in `LABELS.md`.
