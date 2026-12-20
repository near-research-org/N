#!/usr/bin/env bash
set -euo pipefail

# Build/refresh the local patched tree-sitter grammar repo referenced by
# `Kernel/Zed/extension.toml` under `[grammars.lean_n]`.
#
# This keeps the 47 MB generated `src/parser.c` and compiled `.wasm` out of
# N's repository while giving Zed a reproducible local git origin to build.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
EXT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
UPSTREAM_REPO="https://github.com/Julian/tree-sitter-lean"
UPSTREAM_REV="916c44f4d89c970f66dd34a49e7ce848f4d29e72"
CACHE_DIR="${XDG_CACHE_HOME:-$HOME/.cache}/n-zed"
GRAMMAR_REPO="$CACHE_DIR/tree-sitter-lean-n"
BRANCH="n-sugar"

mkdir -p "$CACHE_DIR"

if [[ ! -d "$GRAMMAR_REPO/.git" ]]; then
  echo "Cloning $UPSTREAM_REPO into $GRAMMAR_REPO..."
  git clone --filter=blob:none --no-checkout "$UPSTREAM_REPO" "$GRAMMAR_REPO"
fi

echo "Checking out pinned upstream revision $UPSTREAM_REV..."
git -C "$GRAMMAR_REPO" fetch --depth 1 origin "$UPSTREAM_REV" >/dev/null 2>&1 || true
git -C "$GRAMMAR_REPO" checkout --force -B "$BRANCH" "$UPSTREAM_REV"
git -C "$GRAMMAR_REPO" clean -fd

echo "Applying N sugar grammar patch..."
python3 "$EXT_DIR/grammar/patch_grammar.py" "$GRAMMAR_REPO"

echo "Generating Tree-sitter parser (this takes ~1-2 minutes)..."
(cd "$GRAMMAR_REPO" && npx --yes tree-sitter-cli@0.27.3 generate)

echo "Committing patched grammar on local branch '$BRANCH'..."
git -C "$GRAMMAR_REPO" config user.name "N Zed Grammar Builder"
git -C "$GRAMMAR_REPO" config user.email "zed-grammar@local"
git -C "$GRAMMAR_REPO" config uploadpack.allowReachableSHA1InWant true
git -C "$GRAMMAR_REPO" add grammar.js src/scanner.c src/parser.c src/grammar.json src/node-types.json src/tree_sitter
git -C "$GRAMMAR_REPO" commit -m "Apply N Kernel/ToN/Sugar.lean grammar extensions"

# Update `extension.toml` if $HOME differs across machines.
EXPECTED_URL="file://$GRAMMAR_REPO"
if ! grep -Fq "repository = \"$EXPECTED_URL\"" "$EXT_DIR/extension.toml"; then
  echo "Note: update repository in $EXT_DIR/extension.toml to: $EXPECTED_URL"
fi

# Leave the installed grammar intact while rebuilding. Use the same WASI
# compiler and flags as Zed 1.33 when the dev extension is already installed.
SDK="${WASI_SDK_PATH:-$HOME/Library/Application Support/Zed/extensions/build/wasi-sdk}"
if [[ -x "$SDK/bin/clang" && -d "$EXT_DIR/grammars" ]]; then
  wasm="$EXT_DIR/grammars/lean_n.wasm"
  src="$GRAMMAR_REPO/src"
  "$SDK/bin/clang" -fPIC -shared -Os -Wl,--export=tree_sitter_lean_n \
    -Wl,--max-memory=4294967296 -o "$wasm.new" -I "$src" "$src/parser.c" "$src/scanner.c"
  mv "$wasm.new" "$wasm"
  echo "Built $wasm. Run 'zed: reload extensions' in Zed."
else
  echo "Next in Zed: Command Palette -> 'zed: install dev extension' -> $EXT_DIR"
fi
