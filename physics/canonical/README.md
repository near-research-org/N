# Canonical N through the physics suite

Each domain folder here writes formulas of the prior physics model
(`../ToE/src`) as canonical N scopes. `run.py` computes their values through
the N compiler, hands them to the scorer in `../scorer`, and collects, row by
row, which formulas could not be written and which idea was missing.

## What this shows, and what it does not

Writing a prior-model formula in N shows that N can express it. It is not a
derivation from FTN, and no value here is a new prediction of FTN. Fitted or
supplied numbers stay labelled as inputs. A row computed here scores as the
prior model's row scored, because it is the same formula with the same inputs.

The syntax is the one in [NOTATION.md](../../research/NOTATION.md) and
[EXAMPLES.md](../../research/EXAMPLES.md). The `.n` files contain nothing else:
no numerals, coefficient expressions, repetition counts, ellipses or comments.
Physical constants and measured values enter only as bindings in the manifest,
each with its provenance.

## Commands

From the repository root. Bend 2 and SymPy are needed
([compiler guide](../../src/canonical/README.md)).

To evaluate the full-reach spin-force candidate with one common constituent
rest-energy unit against the observation catalogue, run

```sh
uv run --quiet --with sympy==1.14.0 python physics/canonical/rule_suite.py
```

`.build/physics-rule/report.json` gives each row's calculation, source, and
any additional physical assumptions. `gaps.txt` lists the remaining steps.
The accompanying `comparisons.json` evaluates relations between catalogue
measurements after deriving their coefficients. These include hadron energy
differences, nuclear binding differences and a two-sided helium ionization
bound in Rydbergs. Each comparison records the physical approximation it uses.
The catalogue's measured values enter at scoring time. A compatible lower
bound on an infinite lifetime is reported separately from finite predictions.

To check the existing Standard Model, gravity and cosmology equations against
the full observation catalogue with no fitted or measured parameters, run

```sh
uv run --quiet --with sympy==1.14.0 python physics/canonical/deduced.py
```

The report at `.build/physics-deduced/report.json` lists blank rows first. Every
row records the equations or model limits used to decide it. A numerical
result requires an exact parameter-free consequence of an existing equation,
with its model assumptions recorded. The observed numbers enter only when
scoring. The strict FTN gate separately requires a derivation of the physical
readout.

Existing canonical manifests are also replayed with physical bindings replaced
by symbols. That replay records the remaining free inputs and any unresolved
scopes. An exact result in a translation still requires a physical audit before
scoring. For example, encoding three species as three copies of one supplies
the species count.

To replay the prior model's translated formulas, run

```sh
uv run --quiet --with sympy==1.14.0 python physics/canonical/run.py
uv run --quiet --with sympy==1.14.0 python physics/canonical/run.py --domain gravity
uv run --quiet --with sympy==1.14.0 python -m unittest tests.test_canonical_physics
```

The run prints a short summary and writes three files under
`.build/canonical-physics/`, which Git ignores:

- `predictions.json`: the scorer's prediction contract, holding the rows
  computed through N and the prior model's inputs passed through unchanged;
- `report.json`: every manifest row with its value, the prior value, their
  difference, each step as N text with its bindings, and the scorer's verdict
  and pull for both the N-computed file and the prior predictions;
- `coverage.json`: counts per domain and per catalogue area, and the missing
  ideas with the rows each one blocks.

Exit status: 0 when every expressed row reproduces; 1 when a row fails or a
manifest breaks the contract; 2 when the run cannot start (no Bend, no SymPy,
no manifest). Nothing is written outside the output folder. The scorer, the
strict gate and `../ToE/src/predictions.json` are only read.

`--tolerance` sets the relative tolerance (default 1e-9). `--strict-status`
accepts only steps the backend itself reports as solved. `--help` lists the rest.

## The manifest contract

A domain folder holds its `.n` files and one `manifest.json`:

```text
{
  "domain": "<domain key>",
  "rows": [
    {
      "id": "<exact catalogue id>",
      "area": "<catalogue area>",
      "prior_status": "derived" | "input" | "none",
      "status": "expressed" | "resisted" | "input" | "no-prior-formula",
      "units": "<catalogue units>",
      "formula": "<the ordinary-math formula of the prior model, or null>",
      "formula_source": "<repo path[:line] where the prior model computes it, or null>",
      "steps": [   only for status expressed: one or more scopes evaluated in order
        { "source": "<file>.n", "scope": 1, "interpretation": "real",
          "bindings": { "<letter>": {
              "value": "<exact decimal or fraction string, or e, or pi, or @<output letter of an earlier step>>",
              "what": "<plain description>",
              "provenance": "catalogue:<id> | prior-model-fitted | prior-model-chosen | measured-not-in-catalogue | mathematical-constant | row-parameter | chained",
              "input_id": "<catalogue id or null>" } },
          "domains": { "<letter>": ["positive"] },
          "output": "<letter whose solved value this step produces>" }
      ],
      "value": <number computed through N, or null>,
      "prior_value": <number from physics/ToE/src/predictions.json, or null>,
      "parity_relative_error": <|value - prior_value| / max(|prior_value|, tiny), or null>,
      "missing": null | { "idea": "<the missing idea in plain words>", "why": "<precise reason>",
                          "smallest_change": "<what would unlock it>",
                          "kind": "backend-or-metadata" | "new-reading" | "new-syntax" | "impossible-in-principle" }
    }
  ]
}
```

- `expressed`: the formula is written in N and its value agrees with the
  prior value to about 1e-9 relative, or the difference is explained and
  recorded.
- `resisted`: the prior model has a formula that could not be written.
  `missing` says which idea is absent.
- `input`: a prior-model input. There is nothing to express, and no steps.
- `no-prior-formula`: a catalogue row the prior model does not predict.

Domains are positive, nonnegative, negative, nonpositive and nonzero. They
are ordinary-mathematics metadata, as are the bindings; neither is N text.

## How a row is computed

Each step names a scope of a `.n` file. The file is parsed by Bend
(`src.canonical.compiler.compile_file`) and the scope is solved by the
ordinary-mathematics backend (`src.canonical.math.solve_scope`) with the
step's bindings and domains. Binding values are read as exact numbers and are
never evaluated as code. `@x` takes the exact output `x` of an earlier step of
the same row. The last step's output, as a float, is the row's value.

The declared domains select the branch. If two branches with different
outputs remain, the row fails and asks for a domain; the runner does not pick
one. When the backend returns an assignment but cannot itself confirm an
equation or a domain condition, the runner checks it numerically to 30 digits
and marks the step `"verification": "numeric"`.

## What the runner checks

- Every manifest against the contract above, and against the catalogue and
  the prior predictions: ids, areas, units, prior status and prior value.
  A catalogue row may be claimed by one manifest only.
- Every expressed row: the value computed here must match the manifest's
  `value`, and must match the prior value. A larger difference from the prior
  value is accepted only when the manifest records that difference in
  `parity_relative_error`; the summary then prints the row's own explanation
  (a `note`, or else the formula text) so that a person can judge it.
- Only rows that pass are sent to the scorer. A row that fails stays open
  there and is listed under problems.

In `predictions.json` an expressed row keeps the uncertainty and status of
the prior prediction, takes its `input_ids` from the bindings, and has a note
that begins "Prior-model formula written in canonical N (expressibility
check; not an FTN derivation)". Resisted and no-prior-formula rows are left
out, so the scorer treats them as open.

Status: a hookup and a record of gaps. No link from these formulas to FTN is
claimed.
