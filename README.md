# N

The bootstrap emitter reads N declarations from stdin and writes the selected
symbol as little-endian ARM64 instructions to stdout. It runs on Apple Silicon
with macOS 13 or later.

## Install a release

Use the GitHub CLI signed in to an account with access to this repository.
Run from the repository root.

```sh
make -C bootstrap install VERSION=n-v0.1.0
emit RET < bootstrap/ARM64.n | xxd -p
```

The result is `c0035fd6`. The installer checks the release checksum and code
signature. It keeps each version under `~/.local/share/near-n/` and points
`~/.local/bin/emit` at the selected version. Omit `VERSION` for the latest
emitter release or specify an older tag to switch back.

## Rebuild

With Xcode Command Line Tools installed, choose either seed.

```sh
# Use the installed release.
make -C bootstrap check SEED="$HOME/.local/bin/emit"

# Start from the Bend 2.0.41 source emitter.
make -C bootstrap check
```

Both paths combine [ARM64.n](bootstrap/ARM64.n), [macOS.n](bootstrap/macOS.n)
and [Emit.n](bootstrap/Emit.n). The seed emits the first machine code body.
Apple's tools link it with three libSystem calls. Each new emitter builds the
next from the same N source. The check compares all three instruction streams
and the last two linked executables byte for byte. Output goes to
`~/Library/Caches/near-n/bootstrap/` unless you set `OUT`.

The native emitter implements the same bootstrap fragment as
[Emit.bend](bootstrap/Emit.bend). Each line binds a name to one prefix
expression. Use `⊤`, `⊥`, `∥`, `∘`, `†`, `⊙` and previously bound names.
Comments start with `#`. Only whole instructions and their compositions can
be emitted. Exit codes are 1 for syntax, 2 for unknown names, 3 for invalid
instruction shapes, 64 for usage and 74 for I/O or allocation failure.

Pushes to `main` run the bootstrap check. A new `n-vX.Y.Z` tag runs it again
and publishes the checked executable and `SHA256SUMS` to GitHub Releases.
