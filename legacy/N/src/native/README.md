# Native N1 modules

`modules.json` registers `n1.flowers@1` and `n1.placement@1`. Both retain N's core
𝒩. Their rooted-tree rule, placement rules, library interpretation, and named
line assumptions are recorded separately. These are native modules alongside
imported prover libraries; they do not change the core or certify Lean imports.

`loader.py` imports the existing implementations from iterations 066 and 067.
It checks the recorded SHA256 before loading and does not copy their algorithms.
Each source has its last Git commit recorded in the catalog. The flower module
runs its original small demonstration on import; its output is captured so it
does not corrupt a CLI response. It requires SymPy from the science environment.

From the repository root, use the pinned Nix tools and the science dependencies:

```sh
nix develop path:./src/nix
uv sync --project n1 --locked --extra science
uv run --project n1 --locked --extra science python -B src/native/loader.py list
uv run --project n1 --locked --extra science python -B src/native/loader.py check
uv run --project n1 --locked --extra science python -B src/native/loader.py flower 6
uv run --project n1 --locked --extra science python -B src/native/loader.py number '((())())'
uv run --project n1 --locked --extra science python -B src/native/loader.py merge '((())())' '(((()))())'
uv run --project n1 --locked --extra science python -B src/native/loader.py emit --records src/native/067-n1-checker/records.json
uv run --project n1 --locked --extra science python -B src/native/test_modules.py
```

The Python API exposes `list_modules`, `describe`, `verify_sources`, `check_records`,
`emit_records`, `from_number`, `to_number`, `normalize`, `merge`, and `wrap`.
`check_records` accepts the existing JSON document (`{"records": [...]}`), or
defaults to 067's saved records. Its report retains every hole and binds the input,
module sources and generated Lean certificate by hash. `emit_records` returns that
certificate; it never writes into the old iterations.

## Status

The saved nine records produce six unconditional placement checks and three
conditional line records. The emitted certificate is byte-identical to retained
`Examples.lean`. Wrapper checks reject changed source hashes, malformed flowers,
invalid counts, and unequal shapes. These are Python checks, not a fresh Lean
receipt: every report explicitly says `lean.status = "not-run"`.

The retained Lean sources include `Proof.sound` and the agreeing-line uniqueness
results. They have not been rebuilt by this module. The old `build.sh` scripts
default to an external Codex checkout and are not invoked here; independent verification
against the N-owned environment remains phase 2 work. Neither a shape verdict nor
a finite flower/count round trip proves the named line holes, the full Matula
bijection, or RH.
