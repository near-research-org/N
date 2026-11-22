# FTN in a cloud checkout

Start from `main` in `near-research-org/N`. [NOTATION.md](research/NOTATION.md) specifies the current N language. [n.py](n.py) runs its Bend frontend and symbolic backend. The root `check.py` runs the retained N3D benchmarks.

## Run the canonical examples on Linux

Install Nix with flakes enabled. The root flake supplies the pinned Bend 2.0.29 release, clang, and Python with SymPy. From the repository root:

```sh
nix develop
"$FTN_BEND" src/bend/main.bend --check-only
python3 n.py examples
```

The examples command checks 32 documented scopes. For the physics comparison, run `python3 physics/canonical/run.py`. The [recorded comparison](benchmarks/canonical-physics-2026-11-17.json) includes the previous results and input provenance.

## Check the meson proof

Install [elan](https://github.com/leanprover/elan) and make `lake` available on PATH. The repository pins the Lean toolchain and the Mathlib revision. Run these commands from the root.

```sh
lake update
lake exe cache get
lake env lean physics/spin-force/MesonCentroid.lean
```

[MesonCentroid.lean](physics/spin-force/MesonCentroid.lean) contains both structures generated from [meson.n](physics/spin-force/meson.n), proofs of the spin-weighted identity, and exact arithmetic on the eight catalogue masses.

## Earlier experimental work

- [Spin-force clocks](https://github.com/near-research-org/FTN/tree/9582406a6336bdb783c741571a3ca52b25e9e51f) includes the experimental changes to the older kernel. Use that revision to reproduce [the clock experiment](experiments/spin-force).
- [RH search](https://github.com/near-research-org/FTN/tree/25fc847c83c4283574ebee270a5248cfa6fd7031) preserves the exact working revision for [the search frontier](research/rh-search/FRONTIER.md).
- [Continuous projection](https://github.com/near-research-org/FTN/tree/177b3b3da0999c66b5d149a98e9fe8496ac52150) preserves the working revision for [the projection study](research/direct/continuous-projection/README.md).

Project-local research handoffs, scratch proofs, numerical tables, and previous run records are in the [cloud handoff release](https://github.com/near-research-org/FTN/releases/tag/ftn-cloud-handoff-2026-11-17). Its archive includes a file-by-file checksum manifest.
