# N

The bootstrap emitter reads N declarations from stdin. It can show the
unfolded form of a symbol or write its little-endian ARM64 instructions.
It runs on Apple Silicon with macOS 13 or later.

## Install a release

Use the GitHub CLI signed in to an account with access to this repository.
Run from the repository root.

```sh
make -C bootstrap install VERSION=n-v0.2.0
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

## The Unfolder

Each line mints a name for one prefix expression. Names refer to earlier
mints. Comments start with `#`. The Unfolder resolves the names and applies
the three functors until only the six structural forms remain.

The `--unfold` option is available starting with `n-v0.2.0`.

```sh
printf 's ∘ ↑ ⊤ → ⊤\nresult ⊙ s ⊥\n' | emit --unfold result
# ↑ → ⊥
```

Here `s` applies the right action first, giving `→ ⊥`. The left action
then wraps that result in `↑`.

| Functor | Rule |
| --- | --- |
| `† X` polarity | Exchange `⊤` and `⊥` at the leaves. Reverse the two children of each `∘`. |
| `τ X` evolution | Put one `→` around each leaf. Preserve the existing structure. |
| `⊙ X Y` superposition | `⊤` returns `Y` and `⊥` returns `† Y`. Recurse under `↑` and `→`, apply both sides of `∥` to `Y`, and apply `∘` right to left. |

Both output paths check every declaration before writing. `--unfold NAME`
prints one expression you can mint again. `emit NAME` also requires a whole
instruction or a composition of whole instructions. A valid expression can
still use the wrong symbol for the intended operation.

Exit codes are 1 for syntax, 2 for unknown names, 3 for invalid instruction
shapes, 64 for usage and 74 for I/O or allocation failure.

## Releases

Pushes to `main` run the bootstrap check. A new `n-vX.Y.Z` tag runs it again
and publishes the checked executable and `SHA256SUMS` to GitHub Releases.
