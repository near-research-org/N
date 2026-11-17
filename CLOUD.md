# FTN in a cloud checkout

Start from `main` in `near-research-org/FTN`. [NOTATION.md](research/NOTATION.md) specifies the current N language. [n.py](n.py) runs its Bend frontend and symbolic backend. The root `check.py` runs the retained N3D benchmarks.

## Run the canonical examples on Linux

Use a fresh runner with Git, curl, clang, and Python with venv support. From the repository root, install the same Bend release used to check this snapshot. The two checksums come from the [Bend 2.0.29 release](https://github.com/bendlang/bend/releases/tag/v2.0.29).

```sh
set -eu
case "$(uname -m)" in
  x86_64) ftn_arch=x64; ftn_sha=e0ff4fa44581b42f6024d2a1128e7e518219a502cb726030c714a5c23d61726e ;;
  aarch64|arm64) ftn_arch=arm64; ftn_sha=74b79cefca579b694da626c4de326b77063a3f913eb46abb7edfdb8b8de257e4 ;;
  *) echo "Bend 2.0.29 provides Linux builds for x86_64 and arm64." >&2; exit 1 ;;
esac
mkdir -p .build "$HOME/.bend"
curl -fL --retry 2 -o .build/bend.tar.gz \
  "https://github.com/bendlang/bend/releases/download/v2.0.29/bend-2.0.29-linux-$ftn_arch.tar.gz"
printf '%s  %s\n' "$ftn_sha" .build/bend.tar.gz | sha256sum -c -
tar -xzf .build/bend.tar.gz --strip-components=1 -C "$HOME/.bend"
"$HOME/.bend/bin/bend" src/bend/main.bend --check-only
python3 -m venv .build/venv
.build/venv/bin/python -m pip install -r requirements-canonical.txt
.build/venv/bin/python n.py examples
```

The examples command checks 32 documented scopes. For the physics comparison, run `.build/venv/bin/python physics/canonical/run.py`. The [recorded comparison](benchmarks/canonical-physics-2026-11-17.json) includes the previous results and input provenance.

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
