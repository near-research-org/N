# 091 — Weil's proof on the birth universe: steps 1, 4, 5 ⇒ the birth-universe inequality

## N1 statement

`weil.steps` (`weil_steps.n1`): from the three missing laws, Frob (step 1), Square (step 4) and
Hodge (step 5), and the four arrows of Weil's proof, the birth-universe inequality follows.

## N proof

| arrow | step in Weil (083 §1.2) | law | status |
| --- | --- | --- | --- |
| `sq.quad` | W5–W6 | Square, Hodge ⇒ the quadratic form in (r, s) is ≥ 0 | algebra on the square; checkable once Square exists |
| `w7` | W7 | quadratic ≥ 0 for all reals ⇒ discriminant ≤ 0 | **checked:** set.mm `discr`, N1 kernel, 3,333 theorems, 0 failed (`discr-receipt.json`) |
| `frob.bd` | W7 | Frob + discriminant ⇒ \|ψ(X) − X − 1\| ≤ 2g√X | arithmetic |
| `w8` | W8 | the bound for every X, with g(X) = O(X^ε) ⇒ the inequality | ψ form ⇔ Mertens form is classical; the Mertens form ⇔ RH is 048 (Lean) |

`weil.steps` chains them; the N1 kernel checks the chain (logic only: mp).

```sh
N1_PATH=src/iterations/091-weil-steps python3 N/src/lang/n1.py check weil_steps
cd N/src/lang && python3 -B tactics/import_mm.py PATH/TO/set.mm --only discr
```

## Status

Conditional on three named holes: Frob (step 1), Square (step 4), Hodge (step 5). Frob as a count is now
established in [092](../092-step1-frobenius/README.md); its reading as the intersection G_X · Diag waits on
Square. Of the arrows,
W7 is kernel-checked through set.mm; `sq.quad` and `frob.bd` are algebra to be checked once the
square exists; `w8` needs the square's frequency weight to satisfy g(X) = O(X^ε), which is part of
what Square must deliver. RH is not proved here.
