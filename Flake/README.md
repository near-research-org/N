# N in Docker

Use Nix with flakes enabled and a running Docker daemon. Run these commands
from the repository root. Apple Silicon and ARM64 Linux build a Linux ARM64
image. x86-64 Linux builds a Linux AMD64 image. No emulation is needed.

```sh
nix flake check ./Flake --all-systems --no-build
nix build ./Flake#image --no-link --print-out-paths
nix run ./Flake#docker -- bash -ec 'lean --version && lake build && lake lint && lake test'
```

The launcher stages the current Lean sources and `.n` programs, loads the image if needed,
and runs it offline. It creates a disposable Lake workspace with the pinned
axiom auditor. Run related commands in one invocation to reuse build outputs.
For an interactive session, run `nix run ./Flake#docker -- bash`.

The default build produces the N library and CLI. Inside the staged workspace,
run `lake exe n --run Math/Primitives.n`. The zero-axiom audit in `lake test` targets
the import-free verifier. See the [CLI guide](../N/README.md) for the six commands.

The separate `nix run ./Flake#verify` target runs Lake's paranoid checks,
lint, and tests. It requires Docker support for the nested namespaces and
mounts used by Bubblewrap.

When the builder and the Docker client have separate filesystems, copy the
image archive and the generated `bin/n-docker` script to the client. Set
`N_LEAN_ARCHIVE` to the absolute path of the archive and run the script
with Bash from the checkout. Use the launcher and archive from the same build.
