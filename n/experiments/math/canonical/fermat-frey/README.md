# Reusing a discriminant proof in Fermat’s Last Theorem

Anthropic's formalization computes the discriminant of the Frey curve in a standalone solution. The same statement has a second proof inside a module about the 2-adic valuation of the integral discriminant. The two declarations have different names and proof bodies. [Independent proof](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FreyPackage_freyCurve_discriminant.lean) · [Repeated proof](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FreyPackage_padicValInt_two_freyCurveInt_discr.lean#L48-L56)

`search.py` imports the goal's type and runs N's existing Bend typed search. It first makes two other mathlib statements available. Adding the independent discriminant theorem supplies a matching proof. The verification environment loads the independent proof and the Frey-package definitions. It withholds the module containing the original goal proof. Lean checks the application N selects.

Five solution files in the release contain the same 134-line helper block. `compact.py` checks that all five blocks match, retains one copy, replaces its discriminant proof with the application found by N, and emits aliases for the original helper names in the other four files. The public solution statements and their callers use the original names. The text comparison identifies the repeated blocks. N establishes reuse between the two differently written proofs of the discriminant formula.

## Reproduce

Use an FLT checkout at `6e837e75355538c7f80bab5b956861e86c4eacc2` and N's configured Bend, Lean and built mathlib. From the N repository root, set `flt_checkout` to the path of that checkout and run

```sh
python3 n/experiments/math/canonical/fermat-frey/search.py "$flt_checkout"
case_output=$(mktemp -d)
python3 n/experiments/math/canonical/fermat-frey/compact.py "$flt_checkout" "$case_output"
```

The output directory contains five replacement modules at their original relative paths. The sixth module is the existing independent proof. Counting physical lines across those six files, including imports, aliases, comments and blank lines, gives 808 in the release and 310 in the compact version. Reusing the independent theorem saves six net lines in the retained module. Sharing the helper block saves 123 net lines in each of four modules. All six solution modules are reachable by imports from the release’s FinalCheck entry point. The mathematical argument still follows the same route through the Frey curve.

With the FLT checkout’s mathlib dependencies built on Lean 4.33.1, run the baseline and edited modules on its pinned Lean toolchain. The check uses independent build directories and inspects the axioms of each of the six resulting solution theorems.

```sh
python3 n/experiments/math/canonical/fermat-frey/check.py "$flt_checkout"
```

## Finding the next candidate

`duplicates.py` scans the `P2M/Sol` directory of a release tarball for named theorem or lemma spans of at least 20 nonblank lines. It hashes their text up to the next recognized top-level declaration or directive and reports matches beyond the first occurrence. For this revision it found 12,326 repeated texts and 1,021,417 nonblank lines in the additional occurrences. The 246-line modular-curve helper `boxSum_eq_head_add_doubleSum` occurs 14 times. Before counting a saving, check the surrounding definitions, try the candidate in N, and recompile its callers. [One occurrence in the release](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_coeff_slotSubst_tateUnivX.lean#L1131)

```sh
python3 n/experiments/math/canonical/fermat-frey/duplicates.py "$flt_release_tar_gz"
```
