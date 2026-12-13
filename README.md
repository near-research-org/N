# N

N is a self-hosted language for constructing and inspecting mathematical
expressions. Its compiler can unfold a definition into a tree or emit
ARM64 machine code. The compiler and the [Theory of N](foundation/ToN.n) share a
[standard library](stdlib).

## Install

On Apple Silicon with macOS 13 or later, use the GitHub CLI with access
to this repository. Set `tag` to the [release](https://github.com/near-research-org/N/releases)
you want to install.

```sh
tag=n-v0.7.0
dir="$HOME/.local/share/near-n/$tag"
mkdir -p "$dir" "$HOME/.local/bin"
gh release download "$tag" -R near-research-org/N -D "$dir" --skip-existing \
  -p emit-macos-arm64 -p SHA256SUMS
(cd "$dir" && shasum -a 256 -c SHA256SUMS && codesign --verify --strict emit-macos-arm64) &&
  chmod 755 "$dir/emit-macos-arm64" &&
  ln -sfn "$dir/emit-macos-arm64" "$HOME/.local/bin/emit"
export PATH="$HOME/.local/bin:$PATH"
```

Each version stays in its own directory. Rerun with another tag to
switch the active `emit` symlink.

## Try N

A definition is called a *mint*. A bare name defines a closed expression.
`𝒩` leaves parameters open. This example gives the same input to both
branches of a parallel pair.

```sh
printf '𝒩 pair near ∥ near near\nexample pair ⊥\n' | emit --unfold example
# ∥ ⊥ ⊥
```

For a project, run from its root. The compiler discovers visible `.n` files
recursively. The file you select supplies the entry point.

```sh
emit --explain stdlib/Natural.n +           # + l/0 m/0 = ⊙ l m
emit --unfold stdlib/Core.n keep            # ⊙ ⊥ ⊥
emit compiler/Instructions.n RET | xxd -p  # c0035fd6
```

N emits its own macOS executable from [compiler/MacOS.n](compiler/MacOS.n).
See [AGENTS.md](AGENTS.md) for [rebuilding](AGENTS.md#rebuild),
[verification](AGENTS.md#verify-changes) and the
[research checklist](AGENTS.md#working-checklist).
