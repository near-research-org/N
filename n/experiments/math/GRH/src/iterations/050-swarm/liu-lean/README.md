# 050 / liu-lean: what it takes to bring Liu's record into our Lean chain

Historical audit and build proposal. The later [liu-import](../liu-import/README.md)
records the completed alternate import; the old approval plan below is not current.

Status: read-only research. Nothing was cloned, downloaded, built or run. Every fact
about the external repository below comes from reading GitHub and arXiv web pages
(raw file views and the GitHub REST API pages). Local facts come from reading files
on disk and hashing them. `LiuWalk.lean` is a draft that has **not** been compiled.

## 1. The short answer

* Repository: <https://github.com/liubaiying101/Slightly-improved-zero-free-half-planes-for-the-quasi-Riemann-hypothesis>,
  branch `main`, head `7d10420de90efa2f082a06a342fc7accbd57ab37` (2026-10-08 16:43 UTC,
  11 commits titled "Add files via upload"). A second branch, `Formalization` (`ae723d8`),
  holds only a README and the PDF. The URL comes from the paper's Acknowledgments,
  which cite [Liu26].
* Toolchain `leanprover/lean4:v4.34.1`. Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
  **Both are identical to our openai-slice.** The other pins are also identical:
  PNT+ `c39a7511`, rellich-kondrachov `70f85d4c`, PrimeCert `0803c2f6`, leancert `7f91b6eb`.
  The two compatibility patches (`upstream/PrimeNumberTheoremAnd-lean4341.patch`, 1993197 B,
  blob `924c5f6e…`; `upstream/rellich-kondrachov-lean4341.patch`, 147331 B, blob `43600843…`)
  are byte-identical to ours in `openai-slice/patches/`.
* It depends on the OpenAI library. `lakefile.lean` has `lean_lib OAI` with
  `srcDir := "vendor"`, which is a vendored copy of openai/math `lean/OAI` at commit
  `adc7f1241b42e322a6451854ab7e4b4c146bf78a` (openai/math's initial commit, 2026-10-06).
  The closure has 35 roots and is listed in `upstream/closure_manifest.json`. **The
  `vendor/` directory itself was never uploaded.**
* Our slice is openai/math `4eaee875…`. The GitHub API shows exactly one commit touching
  `lean/OAI/NumberTheory/DirichletL` up to `4eaee875`, the initial commit `adc7f124`.
  Liu's whole OAI closure lives in that directory. I checked that DirichletL imports
  nothing else from OAI. So Liu's vendored sources match our slice's sources. I confirmed
  8 manifest hashes by hand (sha256 and git blob): `Continuation`, `Hecke.Dirichlet`,
  `Hecke.CommonProbe`, `Hecke.PrimitiveSupremum`, `Hecke.SignalIdentity`,
  `Hecke.DetectorRowCountOptimization`, `Detector.FinalAssemblyUnconditional` and
  `Hecke.ZeroSupremum`, the last checked as built and present. 34 of the 35 roots
  already exist as built oleans in our slice. **Our slice lacks only two modules:**
  `OAI.NumberTheory.DirichletL.Hecke.ConditionalNonvanishing` (sha256 `b628ed95…0804`,
  imports only `Detector.FinalAssemblyCertifiedBands`, which we have) and
  `OAI.NumberTheory.DirichletL.Hecke.Nonvanishing` (sha256 `9e120752…47d5`).
* **The exponent caveat.** The repository formalizes
  `B_alg = (1507 − 2√921)/1653 = 0.874957069799168…`. Liu's Lean code calls it
  `CombinedPaper.B_new`. The repository's README also gives "0.874957069799". The
  paper's v2 headline (arXiv v2, 2026-10-12) is `B_new = (18ξ+7)/(18ξ+9) = 0.874957019420098…`
  with `1188ξ³ − 2160ξ² + 171ξ + 190 = 0`, which is 5.04·10⁻⁸ smaller. v2's
  Acknowledgments say B_r, B_alg and B_new all have Lean formalizations. But no file in
  the public tree (186 files plus top level, listed from the git-trees API) contains the
  cubic, and the last commit predates v2. **What we can import today is B_alg, not the
  paper's B_new.** Both beat 7/8 by about 4.3·10⁻⁵.

## 2. The main theorem, verbatim

The statements below are quoted from `CombinedPaperVerification.lean`
(namespace `CombinedPaper`, imports `RHZeroFreeExtension`,
`RHZeroFreeExtension.V2FullVerification`, `geometry.V2Optimization`,
`geometry.LowGeometry`). The fetch tool transcribed them, so whitespace may differ.
Identifiers were cross-checked against two other files.

```lean
def B_r : ℝ := 34999 / 40000
def B_new : ℝ := (1507 - 2 * Real.sqrt 921) / 1653

theorem algebraic_parameters : b_new = RHV2.b ∧
    ell_new = RHV2.ell ∧ B_new = RHV2.boundary := by

theorem boundary_order : B_new < B_r ∧ B_r < (7 / 8 : ℝ) := by

theorem algebraic_family_bound : HeckeZeroSupremum.beta ≤ B_new :=

theorem algebraic_dirichlet_nonzero (q : ℕ) (hq : q ≠ 0)
    (chi : DirichletCharacter ℂ q) (s : ℂ)
    (hs : B_new < s.re) (hpole : ¬ (chi = 1 ∧ s = 1)) :
    letI : NeZero q := ⟨hq⟩
    DirichletCharacter.LFunction chi s ≠ 0 :=

theorem algebraic_zeta_nonzero (s : ℂ) (hs : B_new < s.re) (hpole : s ≠ 1) :
    riemannZeta s ≠ 0 :=
```

The same result appears at the analytic level in `V2FullVerification.lean` (namespace `RHV2`,
where `geometry/V2Optimization.lean` defines `boundary : ℝ := (1507-2*s)/1653` with
`s = √921`):

```lean
theorem zeta_nonzero (z : ℂ) (hz : boundary<z.re) (hpole : z≠1) : riemannZeta z≠0
```

The rational step `B_r = 0.874975` is
`RHZeroFreeExtension.zeta_nonzero (s : ℂ) (hs : (34999/40000 : ℝ) < s.re) (_hpole : s ≠ 1)`.
`riemannZeta` is Mathlib's: OAI does not shadow it, and our 048 file already mixes the two.

**Axioms.** The `RHZeroFreeExtension.lean` header says the public conclusions use only
`propext`, `Classical.choice` and `Quot.sound`, with no extra analytic hypothesis. `verify.py`
replays `CombinedPaperVerification.lean` with `lean --trust=0`. It rejects any run whose log
contains `sorryAx` or `error:`, or any axiom outside those three, for 22 `CombinedPaper.*`
declarations, `algebraic_zeta_nonzero` among them. The sampled files contain no
`native_decide`, `axiom` or `sorry`. **We have not checked these claims ourselves.**

## 3. Why the published repository does not build as uploaded

1. `vendor/` is missing (see §1). `verify.py` also hashes `vendor/LICENSE`.
2. The directory layout was flattened, probably by GitHub's 100-file web-upload limit.
   Imports name `RHZeroFreeExtension.analytic_high.V2FinalMomentInput`,
   `RHZeroFreeExtension.moment_adapters.…` and `RHZeroFreeExtension.ActualOriginalBoundary`,
   and `verify.py` replays `RHZeroFreeExtension/CombinedPaperVerification.lean`. The tree
   instead has top-level `analytic_high/` (66 Perturbed* files), `analytic_high_v2/`
   (69 V2* files, which belong in the same `analytic_high` module directory),
   `moment_adapters/`, and the `Actual*`/`V2*`/`CombinedPaperVerification` files at the
   root. `geometry.*` and `analytic_low.*` are separate root libraries and are already
   in the right place.

The reconstruction is mechanical:

```
RHZeroFreeExtension.lean                      (stays at root)
geometry/*, analytic_low/*                    (stay)
RHZeroFreeExtension/analytic_high/   <- analytic_high/* + analytic_high_v2/*
RHZeroFreeExtension/moment_adapters/ <- moment_adapters/*
RHZeroFreeExtension/                 <- Actual*.lean, V2Conditional.lean, V2FullVerification.lean,
                                        V2SourceAnalytic.lean, CombinedPaperVerification.lean
vendor/OAI/...                       <- openai/math@adc7f124 lean/OAI closure (manifest)
```

A script should check that every `import RHZeroFreeExtension.*|geometry.*|analytic_low.*`
resolves to exactly one file afterwards.

## 4. Plan: get `glyph_Balg` into our chain

**Recommended route (B): reuse the slice, compile only new sources with plain `lean`,
in the same style as 048's `build.sh`.** This runs no lakefile, no `lake update` and no
`verify.py`. Only Lean source is elaborated. Mathlib, PNT and OAI's 7/8 closure are
already built, and so is 048 (`~/Developer/Near/N/build/littlewood-048/*.olean`).

1. Fetch the sources: Liu's tree at `7d10420`, and the two OAI files
   `lean/OAI/NumberTheory/DirichletL/Hecke/{ConditionalNonvanishing,Nonvanishing}.lean`
   from openai/math `adc7f124`. Put them in a new empty directory such as
   `050-swarm/liu-lean/external/`. Check their sha256 values against the manifest.
2. Rearrange the files as in §3. Leave the slice untouched.
3. Audit before compiling. Lean elaboration can run code, through `#eval`, `run_cmd`,
   `initialize`, or macros and elaborators doing IO. Grep for
   `#eval|run_cmd|run_tac|initialize|IO\.|unsafe|@\[extern|implemented_by|native_decide|^axiom|sorry|opaque`
   and read every hit.
4. Compile in import order with
   `~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean -DautoImplicit=false --root=<dir> -o $B/<Module/Path>.olean <file>`.
   Use `LEAN_PATH=$B:$SLICE/.lake/build/lib/lean:$SLICE/.lake/packages/*/.lake/build/lib/lean`
   with `B=~/Developer/Near/N/build/liu-050`. The two OAI files go first, with root
   `external/vendor`. About 205 modules follow, most with `maxHeartbeats 0`, so the time
   is unknown; budget hours. A topological sort over the `import` lines does the ordering;
   that script is ours, not theirs.
5. Compile `CombinedPaperVerification.lean`. Check that `#print axioms` reports only the
   three standard axioms for `algebraic_zeta_nonzero`, the gate this plan depends on.
6. Add `~/Developer/Near/N/build/littlewood-048` to LEAN_PATH and compile `LiuWalk.lean`.
   It needs no rebuild of 041–048, because everything links against the same slice oleans.

**Alternative route (A): Liu's own pipeline.** Rebuild the repository in the expected
layout. Populate `vendor/` from openai/math `adc7f124` with `vendor/LICENSE`, and fill
`.lake/packages` (copy our slice's pinned packages or run `lake update`). Then run
`python3 verify.py`, which builds with `lake build RHZeroFreeExtension.CombinedPaperVerification`.
This executes Liu's `lakefile.lean` (a `post_update` hook applies patches) and `verify.py`,
which runs `git rev-parse` and lake. It gives an independent replay against Liu's own
checks, but runs more external code. It also risks a Mathlib rebuild or download if lake
traces disagree.

Possible snags:
- Name clashes when one file imports both 048 and Liu. Sampled Liu files are all
  namespaced (`RHV2`, `RHGeometry`, `RHLowGeometry`, `CombinedPaper`,
  `RHZeroFreeExtension.*`, `OAI.SevenEighths.Perturbed*`). Our chain has root-level `M`
  and `ThetaBound`. Lean would report any clash at import time.
- Elaboration differences from not using lake. Pass `-DautoImplicit=false`, as Liu's
  package and `verify.py` do.

## 5. The final step (draft, `LiuWalk.lean`)

`LiuWalk.lean` imports `Results` (048) and `RHZeroFreeExtension.CombinedPaperVerification`:

- `Balg := CombinedPaper.B_new`. The facts `1/2 ≤ Balg < 1` come from
  `30.346 < √921 < 31`; `Balg < 7/8` comes from Liu's `boundary_order`.
- `zeroFreeAbove_Balg := CombinedPaper.algebraic_zeta_nonzero`. This is exactly our
  `ZeroFreeAbove` shape, `∀ s, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0`.
- `liouville_Balg : ThetaBound Balg L` comes from `zeroFreeAbove_iff_walkBound`.
  `mertens_Balg` and `zerosInStrip_Balg` follow the same way.
- `glyph_Balg`: `∀ k ≥ 1, ∃ D, ∀ N, leftover N ^ (12500k) ≤ D · N ^ (10937k+1)`.
  `B_alg` is irrational, so the power form uses the rational `10937/12500 = 0.87496`,
  which lies in `(B_alg, 7/8)`. The step goes through a new monotonicity lemma
  `thetaBound_mono` and 048's `rational_epsilon_iff_power`. Compare `glyph_seven_eighths`
  (`8k`, `7k+1`).

Lemma names were checked against the local Mathlib source: `Real.lt_sqrt`,
`Real.sqrt_lt'`, `le_div_iff₀`, `div_le_iff₀`, `div_lt_one`, `Real.rpow_nonneg`,
`Real.rpow_le_rpow_of_exponent_le`. The file is still uncompiled, so small tactic fixes
may be needed.

## 6. What holds and where it stops

- Checked from web pages and local hashes: repository URL, pins, patch identity,
  OAI-closure identity (8 sampled hashes plus the path history), the missing modules,
  the Lean theorem statements, and the B_alg versus B_new discrepancy. Values were
  computed with 40-digit Decimal.
- Not checked: that Liu's code compiles, and that it uses only the three axioms. That
  requires building it.
- Not RH progress. The gain over 7/8 is 4.29·10⁻⁵ in the walk exponent. Wiring it in is
  bookkeeping, and the analytic content is Liu's.

## 7. What the user must approve

1. **Downloading external code**: Liu's repository at `7d10420` (about 205 `.lean` files,
   2 PDFs, `verify.py`, the manifest and patches), plus two `.lean` files from openai/math
   `adc7f124`.
2. **Compiling external Lean code** (route B: plain `lean`, about 205 modules plus 2 OAI
   modules, possibly hours of CPU). Elaboration can execute code, so step 3's audit comes first.
3. Optional, only for route A: **running Liu's `lakefile.lean` and `verify.py`**, which
   invoke lake and git.

Next step: approve route B and run steps 1–6. The gate is
`#print axioms CombinedPaper.algebraic_zeta_nonzero` reporting only the three standard
axioms. If the paper's cubic B_new is wanted, ask the author whether a post-v2 commit
exists. The public tree does not contain one.

## Status

Historical source audit and an uncompiled `LiuWalk.lean` draft. The old
clone/build/approval plan above is superseded operationally by
[liu-import](../liu-import/README.md); it is not a pending instruction to run.
No independent successful build is claimed for this draft.
