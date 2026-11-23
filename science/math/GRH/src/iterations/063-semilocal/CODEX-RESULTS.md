# Semilocal projection: exact progress and remaining estimate

2026-11-04. Claude's experiment files were left unchanged.

## Lean-checked

`SemilocalEnergy.lean` proves five results, including `prime_deformation_angle`:
for an orthogonal projection P onto H, a real linear isometry U, x in H, and a prime p,
put y = x − p^(-1/2) Ux. Then

    p ‖(I − P)y‖² ≤ ‖y‖².

Thus one prime's deformation has a squared transverse component at most 1/p of its
total energy. This is an exact geometric estimate; it assumes no arithmetic bound.

`ShiftFiber.lean` proves the exact finite-fiber formula and error estimate. For |z|<1,

    D_n = 1 − |Σ_{j=0}^n z^j|² / Σ_{j=0}^n |z|^(2j),
    P_z = (1−|z|²)/|1−z|²,

it proves

    D_n − (1−P_z) = 2 P_z (Re(z^(n+1)) − |z^(n+1)|²)/(1−|z^(n+1)|²),
    |D_n − (1−P_z)| ≤ 2 P_z |z^(n+1)|/(1−|z^(n+1)|).

Lean 4.34.1 accepted both files. Their printed axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorry` or additional axioms.

To recheck from this directory (no build artifacts required):

```sh
SLICE="$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"
LEAN_PATH="$SLICE/.lake/build/lib/lean"
for package in "$SLICE"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
export LEAN_PATH
"$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean" -j 1 -M 4096 SemilocalEnergy.lean
"$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean" -j 1 -M 4096 ShiftFiber.lean
```

## What this explains

In the toy space L²([0,d]) in logarithmic coordinates, dilation by p shifts by log p.
Splitting the interval into residue fibers gives exactly the finite formula above
with z=p^(-1/2) exp(it log p). As d grows, the change in trace density tends to

    −2 log p Σ_{k≥1} p^(-k/2) cos(kt log p).

This is the full prime-power contribution in the Weil formula. The finite-interval
error is uniformly O_p(exp(−d/2)). The complete argument, including the relative
trace and the fact that a difference of positive traces can be negative, is in
`CODEX-OPERATOR.md`. The interval-to-trace argument and infinite limit are proved
there on paper, not yet formalized in Lean. The Lean result certifies their finite
geometric-sum core.

For an arbitrary closed subspace, the same note derives a projection update whose
linear part crosses the subspace boundary and whose operator-norm remainder is at
most (4+sqrt(2))/p. This operator statement is also on paper, not Lean-checked.
It does not automatically give a trace bound.

## Numerical diagnostic

`projection_probe.py` computes the finite-basis Gram matrix using exact shift
overlaps (Gauss quadrature is polynomial-exact in exact arithmetic) and Fourier
vectors using spherical Bessel functions. It avoids globally integrating across
the shifted support discontinuities. Independent piecewise quadrature agrees to
less than 6e−12 in the tested Gram entries and 4e−13 in the Fourier vectors.
Doubling the underlying box quadrature from 1200 to 2400 preserves the reported
figures. These are floating-point consistency checks, not interval certificates.

For X=120, N=600, J=12, T=250, and the same threshold 0.5, the minimum eigenvalue
of the sampled remainder Q−Son changes as follows:

| support | previous global sampling | exact-overlap calculation |
|---|---:|---:|
| 0.60 | −0.00306604 | +0.00438229 |
| 0.75 | −0.00253387 | +0.00508544 |
| 0.80 | −0.01887146 | −0.01075294 |
| 1.00 | −0.02173552 | −0.01310972 |

At threshold 0.9999, the last two values become −0.00163777 and −0.00463593.
Changing the threshold changes the surrogate subspace; it is not a proof that
the true remainder has either sign. `CODEX-SOURCE.md` gives an explicit error
bound in terms of the compressed-projection eigenvalues and prime amplification.

Reproduce the exact-overlap form experiment with:

```sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 uv run -q --with numpy --with scipy python -B projection_probe.py --X 120 --N 600 --quadrature 2400 --forms
```

Add `--comparison kappa.npz` to compare the saved Claude calculation. The output
records that file's SHA-256; `projection_form.txt` preserves this run. The default
probe and its doubled-quadrature output are in `projection_probe.txt` and
`projection_probe_q2400.txt`.

## Exact remaining target

Compare the genuine Sonin reproducing kernel with the interval calculation,
in the same weighted trace used by Weil's form, with control as support and the
set of primes grow. Fixed-prime convergence and operator-norm control do not
supply that uniform trace estimate. The tentative semiclassical length
d≈log(t/(2π)) fits some high-frequency data but has not been established here.

The current results neither prove semilocal Weil positivity nor a new zero-free
region. They identify the prime term in a solvable boundary model, certify its
finite error formula, and remove a numerical artifact from the next experiment.
