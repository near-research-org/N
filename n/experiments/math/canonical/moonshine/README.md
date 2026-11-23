# Recovering Monster characters

The four comparisons in `Decompositions.n` describe the first four positive coefficients of a McKay–Thompson series. P, Q, R and S stand for those coefficients. I is the trivial character, whose value is one. A, B, C and F denote irreducible characters of the Monster. In the real reading each base represents the exponential of a character value, so reverse unit turns subtract even when a trace is negative.

Give the experimental Bend program a scope, a target character, a known character and a maximum number of terms. It derives candidate expressions from the right sides of the comparisons and the known character, allows either sign and repeated terms, and uses N's existing backward search to check matching candidates. The first successful length is minimal within that vocabulary.

Run these commands from the repository root.

```sh
case_dir=n/experiments/math/canonical/moonshine
bend "$case_dir/FindCharacter.bend" -o /tmp/n-find-character
/tmp/n-find-character "$case_dir/Decompositions.n" C I 4
/tmp/n-find-character "$case_dir/Decompositions.n" F I 4
python3 "$case_dir/moonshine.py"
```

The searches recover R − Q − P for C and S − R − Q + I for F. To check an answer in Lean, append its emitted comparison to a copy of the input ending in `.conjecture.n` and run `python3 n.py lean` on that copy. The separate exact arithmetic experiment computes the modular coefficients, reconstructs the four representations using the Monster character table, and checks predictions on class 3A. The mathematical decompositions are recorded in Table 1a of [Conway and Norton's paper](https://doi.org/10.1112/blms/11.3.308).
