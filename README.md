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

With the Xcode Command Line Tools and an N release installed, run either
command from the repository root.

```sh
make -C bootstrap check

# Use an older installed release without switching the active version.
make -C bootstrap check SEED="$HOME/.local/share/near-n/n-v0.1.0/emit-macos-arm64"
```

The installed emitter reads [ARM64.n](bootstrap/ARM64.n) and emits the
machine code for `Emit`. Clang assembles a short entry point and three
branches to `read`, `write` and `mmap` in libSystem. Apple's linker builds
the Mach-O executable and adds an ad hoc signature.

Each new emitter builds the next from the same file. The check compares all
three instruction streams and the last two executables byte for byte. Output
goes to `~/Library/Caches/near-n/bootstrap/` unless you set `OUT`. CI uses
the pinned SHA-256 of the `n-v0.1.0` release to verify its starting emitter.

## Source format

Each line binds a name to one prefix expression. Use `⊤`, `⊥`, `∥`, `∘`, `†`,
`⊙` and previously bound names. Comments start with `#`.
Only whole instructions and their compositions can
be emitted. Exit codes are 1 for syntax, 2 for unknown names, 3 for invalid
instruction shapes, 64 for usage and 74 for I/O or allocation failure.

## Releases

Pushes to `main` run the bootstrap check. A new `n-vX.Y.Z` tag runs it again
and publishes the checked executable and `SHA256SUMS` to GitHub Releases.
