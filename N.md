# N

## The idea

Models make using knowledge cheap. Creating knowledge is the work that is left.

You can use knowledge to make an invention, and it works, but an invention is
less interesting than a science. A science is less interesting than a
foundational science: one that sits under every other scientific idea and
method.

N is an attempt at that foundation. The rest follows from it: experiments that
test it, and inventions that come out of it or help test it.

## What N says

N describes mathematics through effects. Its basic terms:

- `ε`, or a named base such as `A`, is what an effect acts on.
- `↑` and `↓` are the forward and reverse directions of an effect.
- `τ` is one full turn.
- `≅` says two compositions of effects are the same.

For example, `ε↑τ ≅ ε↑π ε↑π` says one full turn is two half-turns, which reads
in ordinary mathematics as `τ = π + π`.

The rules are in [NOTATION.md](inventions/n/NOTATION.md), a one-page guide is in
[GIST.md](inventions/n/GIST.md), and [EXAMPLES.md](inventions/n/EXAMPLES.md)
works from arithmetic to partial differential equations.

## Claims and experiments

A claim belongs here only if an experiment can come out against it.

| Claim | Experiment | Status |
| --- | --- | --- |
| Ordinary mathematics, from arithmetic to PDEs, can be written in N with an exact ordinary-math reading. | [EXAMPLES.md](inventions/n/EXAMPLES.md), run with `n examples` | Runs on every change |
| N proves open mathematical targets (RH, GRH, P vs NP, the Millennium problems). | [experiments/math](experiments/math) | Open. No target is proved. Most targets are still stated against the earlier time-based model. |
| N predicts measured physics (Standard Model, GR, cosmology). | [experiments/physics](experiments/physics) | Open. The current numbers are prior model calculations, not yet derived from N. |
| N describes economic behavior. | [experiments/economics](experiments/economics) | Draft. |

## Inventions

- [n](inventions/n): the language, its compiler, and its standard library.
- [checker](inventions/checker): runs the experiments and reports pass, fail, or open (`nix run .#check`).
- [program](inventions/program): compiles N programs and apps.
- [ai](inventions/ai): a learner built on the earlier model.
- [legacy-checker](inventions/legacy-checker): the earlier model's kernel, kept while its experiments remain.
