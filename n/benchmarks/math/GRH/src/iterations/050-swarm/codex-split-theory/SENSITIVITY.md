# Independent sensitivity audit

This audit is numerical/symbolic analysis of the supplied comparison system, not
an analytic improvement to it and not a Lean certificate of a new zero-free region.
The original files under `049-record-levers/` were read only.

## Critical saddle

At an interior optimum in b,

    ∂E/∂b = R/2 − 1/3 = 0.

Consequently R = 2/3. At x = 1/2 the equality E = 0 becomes

    −5/12 + 3ℓ/4 + δ/2 + 3ℓδ/2 = 0,
    ℓ = (5 − 6δ)/(9 + 18δ),
    B = (18δ + 7)/(18δ + 9),  κ = 2B − 1.

On this diagonal,

    R − 2/3 = −(1188δ³ − 2160δ² + 171δ + 190)
                / (6(288δ² − 318δ − 95)).

The critical numbers (60-digit arithmetic) are:

- δ = 0.38858335426603466679742799106489282
- B = 0.87495701942009894612860385056145298
- ℓ = 0.16683858898627088215225126442085474
- b = 0.12340568541954100205997345611141775
- κ = 0.74991403884019789225720770112290596

For constant R saving η, the equation becomes R(diagonal) = 2/3 + η.
For constant E saving z, ℓ = (5 + 12z − 6δ)/(9 + 18δ).
For a saving η in the coefficient of δ, ℓ = (5 − 6δ + 12ηδ)/(9 + 18δ).
Together with R = 2/3, these give implicit derivatives without the class grid.

## Payoffs

| Input saving | Infinitesimal dB/dη | B at η = 0.001 |
|---|---:|---:|
| Count R | −0.152473729215359 | 0.874804316250987 |
| Constant E | −0.187784611123955 | 0.874769234341515 |
| δ coefficient | −0.072969974070089 | 0.874884049489650 |
| α | −0.004706066277903 | 0.874952306319674 |

The quoted −0.153 is an accurate rounded **finite-step secant**, not the exact
infinitesimal derivative. At η = 0.001 its continuous value is −0.152703169112159.
For B = 0.8748 specifically, the system requires an R saving approximately
0.00102822196714747, or an E saving 0.000836165926253707.

The original 400 × 81 grid returns B = 0.8749570150493232, which is too optimistic
by 4.37e−9. Its R-saving endpoint is 0.8748042764087426, too optimistic by 3.98e−8.
Those errors do not change the stated rough payoff ordering, but cannot certify a
record. The α payoff also shifts slightly: grid secant −0.00473748 versus continuous
secant −0.00471310.

Unconditional κ = 13/18 gives B = 0.874940010733607886, agreeing with the summary.

## Locality

Using the same saved rectangle as sweep.py, |δ − 0.3886| < w and x > 1/2 − w,
and η = 0.001:

| w | Continuous optimum B | Finite secant |
|---|---:|---:|
| 0.2 | 0.87480431625099 | −0.15270317 |
| 0.1 | 0.87480431625099 | −0.15270317 |
| 0.05 | 0.87486640235458 | −0.09061707 |
| 0.02 | 0.87494238311496 | −0.01463631 |

The unchanged sides of the open saved rectangle are included. For w = 0.05,
an active unchanged class is δ ≈ 0.370780686, x = 0.45. For w = 0.02, the unchanged
boundary δ = 0.4086, x = 0.5 is active. Thus x locality matters too, not just δ.

For any **fixed open neighborhood** of the unique critical class, the infinitesimal
payoff is the full derivative; the smaller-window losses above are finite-η effects.
A compact complement has a strict baseline margin, so it cannot become binding
under an arbitrarily small perturbation. The baseline critical class being unique
is the necessary premise for that argument.

Continuous verification used concavity in δ (E''δ = −h α² D P²/J³ < 0) to maximize
over each δ interval, numerical outer maximization in x including boundary points,
and an exchange algorithm for local-window minimax constraints. These calculations
are reproducible by `sensitivity.py`; they are not interval-certified global bounds.

## Count and density follow-up

The added `count.py` and `density.py` were audited read-only. To avoid confusing
the loss parameter with the Liouville function, write q for the **share of the loss
kept**, and ρ = 1 − q for the share removed.

| q | Continuous comparison endpoint B |
|---|---:|
| 1 | 0.8749570194200989461 |
| 0.99 | 0.8748727782099166435 |
| 0.95 | 0.8745358393333455228 |
| 0.90 | 0.8741147900471607637 |
| 0.75 | 0.8728534916260155586 |
| 0.50 | 0.8707634371894382568 |
| 0 | 13/15 = 0.8666666666666666667 |

These reproduce the supplied rounded values. The nonzero-q cases retained the
critical x = 1/2 and passed numerical continuous maximization; q = 0 is an exact
linear endpoint, with ℓ = 1/5, b = 0, κ = 11/15.

**Scope of the floor.** At ideal count R = 1 − δ, setting δ = 1/3 and x = 1/2
gives E = (5ℓ − 1)/4, independently of b and κ. Hence E ≤ 0 forces ℓ ≤ 1/5 and
B ≥ 13/15. This is the floor of the interpolation with q ≥ 0, or the endpoint
obtained from the density-hypothesis upper bound. It is not an unconditional
barrier to every better count: no lower bound R ≥ 1 − δ on the actual number
of exceptional characters is proved here. A bound stronger than the density
hypothesis could, in principle, move this same comparison system further.

### Moment length changes

At the original critical class, extending the inverse-moment prime length by
10% lowers R by 0.00328387234818304. Extending the fourth-moment prime length by
10% lowers R by 0.000295526975481168.

Reoptimizing the full comparison system gives:

| Hypothetical input change | B | Improvement |
|---|---:|---:|
| Inverse-moment prime length ×1.10 | 0.8744547280189665036 | 0.000502291401132443 |
| Fourth-moment prime length ×1.10 | 0.8749119338728418011 | 0.000045085547257145 |

The first case moves the active amplitude into the interior:
δ = 0.385482431746443175, x = 0.494743569834441318,
b = 0.123156583042376241. Fixing x = 1/2 would incorrectly return the slightly
optimistic B = 0.874454395324509229. The final values above include continuous
maximization in both δ and x. The README's rough 0.0005 and 0.00004 gains survive.

### Exact cost of a raw mixed-moment saving

Set

    u = 1 − x,    v = 2 − cx,
    D = u + v,   P = uv,   J = (α − δ)D + δP.

The two short-count branches are

    eI(r) = 1 − δ(ur + 1 − u),
    eS(m) = 1 − δ(vm + 1 − v/2),   r + m = t.

A raw improvement eI → eI − η first changes the optimized short count by

    γη,   γ = v/D.

Rebalancing the cutoff against the amplified branch changes the final count by

    βγη,  β = (α − δ)D/J,
    βγ = v(α − δ)/J.

At the original critical class:

- γ = 0.756750727960672815;
- β = 0.751545706427830940;
- βγ = 0.568732760434979166.

Using β alone misses the first optimization and overstates the gain.

Since `loss = (α − δ)δuv/(2J)`, there is an exact cancellation:

    βγ · [ρδ(1 − x)/2] = ρ · loss.

Therefore removing 1% of the count loss requires the concrete raw saving

    η = δ(1 − x)/200,

or η = δ/400 at x = 1/2. This is 0.000971458385665087 at the old saddle,
and 0.000969962801090437 at the reoptimized 1%-loss saddle. The identity is
independent of α and κ, although the analytic hypothesis supplying η is not.

There is also a direct admissible-length interpolation. For the original balanced
lengths t₀, r₀, m₀, define

    tρ = 1 + (1 − ρ)(t₀ − 1),
    rρ = (1 − ρ)r₀ + ρ/2,
    mρ = (1 − ρ)m₀ + ρ/2.

Then rρ + mρ = tρ. With η = ρδu/2, all three branches (inverse, unweighted,
and amplified) equal `1 − δ + (1 − ρ)loss` at these lengths. For 0 ≤ ρ ≤ 1,
these are convex combinations with r = m = 1/2, t = 1, so the basic detector-length
constraints are preserved. All five rational identities were checked by exact
symbolic simplification. This algebra supplies no mixed-moment saving by itself.

## Reproduction

These scripts resolve sibling files relative to their own directory, independently
of the current working directory. For example:

```sh
uv run --with numpy --with scipy --with sympy --with mpmath python -B /absolute/path/to/sensitivity.py
uv run --with numpy --with scipy --with sympy --with mpmath python -B /absolute/path/to/implicit.py
uv run --with numpy --with scipy --with mpmath python -B /absolute/path/to/count_density.py
uv run --with numpy --with scipy --with mpmath python -B /absolute/path/to/count_global_check.py
uv run --with numpy --with scipy --with mpmath python -B /absolute/path/to/moment_interior.py
```

The scripts only print results; they do not write outputs or change the source
comparison system. Their continuous maximizations are floating-point checks, not
interval certificates or proofs of any new analytic estimate.
