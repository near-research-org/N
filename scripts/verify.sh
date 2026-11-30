#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

# Resolve toolchains
if [[ -n "${N_LEAN_BIN:-}" ]]; then
  LEAN_BIN="$N_LEAN_BIN"
elif command -v lean >/dev/null 2>&1; then
  LEAN_BIN="$(command -v lean)"
elif [[ -x "$HOME/.elan/bin/lean" ]]; then
  LEAN_BIN="$HOME/.elan/bin/lean"
else
  echo "ERROR: Lean 4 executable not found (checked N_LEAN_BIN, PATH, \$HOME/.elan/bin/lean)." >&2
  exit 1
fi

if [[ -n "${N_BEND_BIN:-}" ]]; then
  BEND_BIN="$N_BEND_BIN"
elif command -v bend >/dev/null 2>&1; then
  BEND_BIN="$(command -v bend)"
elif [[ -x "$HOME/.bend/bin/bend" ]]; then
  BEND_BIN="$HOME/.bend/bin/bend"
else
  echo "ERROR: Bend 2 executable not found (checked N_BEND_BIN, PATH, \$HOME/.bend/bin/bend)." >&2
  exit 1
fi

PYTHON_BIN="$(command -v python3 || true)"
if [[ -z "$PYTHON_BIN" ]]; then
  echo "ERROR: python3 not found on PATH." >&2
  exit 1
fi

# Resolve .olean output directory (NEVER inside the git repository)
TMP_OLEAN_DIR=""
if [[ -n "${N_OLEAN_DIR:-}" ]]; then
  OLEAN_DIR="$N_OLEAN_DIR"
else
  TMP_OLEAN_DIR="$(mktemp -d "${TMPDIR:-/tmp}/n_verify_olean.XXXXXX")"
  OLEAN_DIR="$TMP_OLEAN_DIR"
fi

cleanup() {
  if [[ -n "$TMP_OLEAN_DIR" && -d "$TMP_OLEAN_DIR" ]]; then
    rm -rf "$TMP_OLEAN_DIR"
  fi
}
trap cleanup EXIT

mkdir -p "$OLEAN_DIR/Kernel" "$OLEAN_DIR/FAQ/Math" "$OLEAN_DIR/FAQ/Physics"
OLEAN_REAL="$(cd "$OLEAN_DIR" && pwd -P)"
REPO_REAL="$(cd "$REPO_ROOT" && pwd -P)"
if [[ "$OLEAN_REAL" == "$REPO_REAL" || "$OLEAN_REAL" == "$REPO_REAL/"* ]]; then
  echo "ERROR: OLEAN_DIR ($OLEAN_REAL) must NOT be inside the repository ($REPO_REAL)." >&2
  exit 1
fi

echo "========================================================================"
echo "N — Full End-to-End Verification (Distilled Kernel + 21 FAQs + Congruence + Python + Bend 2)"
echo "========================================================================"
echo "Repo:      $REPO_ROOT"
echo "Lean:      $("$LEAN_BIN" --version | head -n 1)"
echo "Python:    $("$PYTHON_BIN" --version)"
echo "Bend:      $BEND_BIN"
echo "OLEAN_DIR: $OLEAN_REAL"
echo ""

# ------------------------------------------------------------------------
# 1. Strict DAG, Zero-Sorry, Zero-Custom-Axiom Static Gate
# ------------------------------------------------------------------------
echo "[1/5] Checking strict DAG boundary, zero sorry, and zero custom axioms..."
"$PYTHON_BIN" - <<'PYEOF'
import glob, re, sys

KERNEL_ORDER = ["Rules", "Algebra", "Analysis", "Conservation", "Kernel"]
KERNEL_RANK = {name: i for i, name in enumerate(KERNEL_ORDER)}

def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i:i+2] == '/-':
                depth += 1
                i += 2
            elif src[i:i+2] == '-/':
                depth -= 1
                i += 2
            elif src[i] == '\n':
                out.append('\n')
                i += 1
            else:
                i += 1
        elif in_str:
            if src[i] == '\\' and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                out.append('""')
                i += 1
            elif src[i] == '\n':
                out.append('\n')
                i += 1
            else:
                i += 1
        else:
            if src[i:i+2] == '/-':
                depth = 1
                i += 2
            elif src[i:i+2] == '--':
                while i < n and src[i] != '\n':
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)

errors = []

kernel_files = sorted(glob.glob("kernel/*.lean"))
math_faq_files = sorted(glob.glob("tests/faq/math/*.lean"))
phys_faq_files = sorted(glob.glob("tests/faq/physics/*.lean"))
congruence_files = ["tests/faq/Congruence.lean"]
ncore_files = ["src/NCore.lean"]

expected_kernel = sorted(f"kernel/{m}.lean" for m in KERNEL_ORDER)
if kernel_files != expected_kernel:
    errors.append(f"kernel/*.lean mismatch: found {kernel_files}, expected {expected_kernel}")

all_files = kernel_files + math_faq_files + phys_faq_files + congruence_files + ncore_files
for path in all_files:
    with open(path, encoding="utf-8") as f:
        code = strip_lean_comments_and_strings(f.read())
    for ln, line in enumerate(code.splitlines(), 1):
        if re.search(r'\bsorry\b', line):
            errors.append(f"{path}:{ln}: forbidden 'sorry' in code: {line.strip()}")
        if re.search(r'\badmit\b', line):
            errors.append(f"{path}:{ln}: forbidden 'admit' in code: {line.strip()}")
        if re.search(r'^\s*(?:(?:private|protected|noncomputable)\s+)*axiom\b', line):
            errors.append(f"{path}:{ln}: forbidden custom 'axiom' declaration: {line.strip()}")
        m = re.match(r'^\s*import\s+([A-Za-z0-9_.]+)', line)
        if m:
            imp = m.group(1)
            if path.startswith("kernel/"):
                mod = path[len("kernel/"):-len(".lean")]
                if imp.startswith("FAQ") or imp.startswith("NCore") or imp.startswith("Mathlib") or not imp.startswith("Kernel."):
                    errors.append(f"{path}:{ln}: forbidden import '{imp}' in kernel/")
                else:
                    target = imp[len("Kernel."):]
                    if target not in KERNEL_RANK or KERNEL_RANK[target] >= KERNEL_RANK[mod]:
                        errors.append(f"{path}:{ln}: DAG violation: {mod} cannot import {imp}")
            elif path.startswith("tests/faq/"):
                if not (imp == "Kernel" or imp.startswith("Kernel.") or imp.startswith("FAQ.")):
                    errors.append(f"{path}:{ln}: forbidden import '{imp}' in tests/faq/")
            elif path == "src/NCore.lean":
                if not (imp == "Kernel" or imp.startswith("Kernel.")):
                    errors.append(f"{path}:{ln}: forbidden import '{imp}' in src/NCore.lean")

if errors:
    for e in errors:
        print(f"ERROR: {e}", file=sys.stderr)
    sys.exit(1)

print(f"  ✓ Strict DAG verified across {len(kernel_files)} kernel/, {len(math_faq_files)} math FAQs, {len(phys_faq_files)} physics FAQs, 1 Congruence.lean, and 1 src/NCore.lean (0 sorry, 0 custom axioms).")
PYEOF
echo ""

# ------------------------------------------------------------------------
# 2. Build & Audit All 28 Lean 4 Modules
# ------------------------------------------------------------------------
echo "[2/5] Building & auditing all 28 Lean 4 modules..."

KERNEL_MODULES=(Rules Algebra Analysis Conservation)
MATH_FAQ_MODULES=(Godel Halting E Numbers Infinity Limits Calculus)
PHYS_FAQ_MODULES=(Spin Space Spooky Redshift Slit Gravity Angle Waves C Mass Antimatter SpinHalf ColorCharge DarkMatter)

TOTAL_AUDITED=0
KERNEL_AUDITED=0
MATH_FAQ_AUDITED=0
PHYS_FAQ_AUDITED=0
CONG_AUDITED=0
NCORE_AUDITED=0

audit_lean_module() {
  local label="$1"
  local src="$2"
  local out_olean="$3"
  local bucket="$4"

  local out_file
  out_file="$(mktemp "${TMPDIR:-/tmp}/n_lean_audit.XXXXXX")"
  if ! LEAN_PATH="$OLEAN_DIR" "$LEAN_BIN" -o "$out_olean" "$src" >"$out_file" 2>&1; then
    echo "  ✗ FAILED $label ($src):" >&2
    cat "$out_file" >&2
    rm -f "$out_file"
    exit 1
  fi

  local count
  count="$("$PYTHON_BIN" - "$label" "$src" "$out_file" <<'PYEOF'
import re, sys

label, src, out_file = sys.argv[1], sys.argv[2], sys.argv[3]
allowed = {"propext", "Classical.choice", "Quot.sound"}

with open(out_file, encoding="utf-8") as f:
    raw_lines = f.read().splitlines()

with open(src, encoding="utf-8") as f:
    expected_prints = sum(1 for l in f if re.match(r'^\s*#print\s+axioms\b', l))

# Join Lean 4 wrapped `#print axioms` entries (long theorem names wrap `[a,\n b,\n c]`)
entries = []
buf = None
for raw in raw_lines:
    line = raw.strip()
    if not line:
        continue
    if buf is not None:
        buf += " " + line
        if "]" in line:
            entries.append(buf)
            buf = None
    elif line.startswith("'") and "depends on axioms: [" in line and not line.endswith("]"):
        buf = line
    else:
        entries.append(line)
if buf is not None:
    entries.append(buf)

audited = 0
errors = []

for line in entries:
    if "warning:" in line.lower() or "error:" in line.lower() or "sorryAx" in line:
        errors.append(f"disallowed diagnostic: {line}")
        continue
    m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
    m2 = re.match(r"^'([^']+)' does not depend on any axioms$", line)
    if m1:
        thm = m1.group(1)
        axioms = [a.strip() for a in m1.group(2).split(",") if a.strip()]
        bad = [a for a in axioms if a not in allowed]
        if bad:
            errors.append(f"{thm} uses disallowed axioms: {bad}")
        audited += 1
    elif m2:
        audited += 1
    else:
        errors.append(f"unexpected Lean output: {line}")

if audited != expected_prints:
    errors.append(f"audited count mismatch: got {audited}, expected {expected_prints} '#print axioms' lines in {src}")

if errors:
    print(f"AUDIT FAILED for {label} ({src}):", file=sys.stderr)
    for e in errors:
        print(f"  {e}", file=sys.stderr)
    sys.exit(1)

print(audited)
PYEOF
)"
  rm -f "$out_file"

  TOTAL_AUDITED=$((TOTAL_AUDITED + count))
  case "$bucket" in
    kernel)   KERNEL_AUDITED=$((KERNEL_AUDITED + count)) ;;
    math_faq) MATH_FAQ_AUDITED=$((MATH_FAQ_AUDITED + count)) ;;
    phys_faq) PHYS_FAQ_AUDITED=$((PHYS_FAQ_AUDITED + count)) ;;
    cong)     CONG_AUDITED=$((CONG_AUDITED + count)) ;;
    ncore)    NCORE_AUDITED=$((NCORE_AUDITED + count)) ;;
  esac

  printf "  ✓ %-22s (%-32s) — 0 errors, 0 warnings, %3d audited theorems\n" "$label" "$src" "$count"
}

for m in "${KERNEL_MODULES[@]}"; do
  audit_lean_module "Kernel.$m" "kernel/$m.lean" "$OLEAN_DIR/Kernel/$m.olean" "kernel"
done
audit_lean_module "Kernel" "kernel/Kernel.lean" "$OLEAN_DIR/Kernel.olean" "kernel"

for m in "${MATH_FAQ_MODULES[@]}"; do
  audit_lean_module "FAQ.Math.$m" "tests/faq/math/$m.lean" "$OLEAN_DIR/FAQ/Math/$m.olean" "math_faq"
done

for m in "${PHYS_FAQ_MODULES[@]}"; do
  audit_lean_module "FAQ.Physics.$m" "tests/faq/physics/$m.lean" "$OLEAN_DIR/FAQ/Physics/$m.olean" "phys_faq"
done

audit_lean_module "FAQ.Congruence" "tests/faq/Congruence.lean" "$OLEAN_DIR/FAQ/Congruence.olean" "cong"
audit_lean_module "NCore" "src/NCore.lean" "$OLEAN_DIR/NCore.olean" "ncore"

echo "  ✓ All 28 Lean 4 modules passed: $TOTAL_AUDITED audited #print axioms theorems ($KERNEL_AUDITED kernel + $MATH_FAQ_AUDITED math FAQs + $PHYS_FAQ_AUDITED physics FAQs + $CONG_AUDITED congruence + $NCORE_AUDITED NCore), standard core axioms only."
echo ""

# ------------------------------------------------------------------------
# 3. Run All 13 Physics FAQ Python Scoreboards
# ------------------------------------------------------------------------
echo "[3/5] Running all 13 Python empirical scoreboards..."
PY_MODS=(Space Spooky Redshift Slit Gravity Angle Waves C Mass Antimatter SpinHalf ColorCharge DarkMatter)
for m in "${PY_MODS[@]}"; do
  py_file="tests/faq/physics/$m.py"
  py_out="$("$PYTHON_BIN" "$py_file")"
  summary_line="$(printf '%s\n' "$py_out" | grep '^SUMMARY:' | tail -n 1 || true)"
  if [[ -z "$summary_line" ]]; then
    echo "  ✗ $py_file did not print a SUMMARY line" >&2
    exit 1
  fi
  printf "  ✓ %-30s — %s\n" "$py_file" "$summary_line"
done
echo ""

# ------------------------------------------------------------------------
# 4. Verify Bend 2 Compiler (`src/*.bend`) & `.n` Examples
# ------------------------------------------------------------------------
echo "[4/5] Verifying Bend 2 compiler modules & N language examples..."
BEND_FILES=(src/AST.bend src/Lexer.bend src/Parser.bend src/EmitLean.bend src/Host.bend src/main.bend)
for bf in "${BEND_FILES[@]}"; do
  b_out="$("$BEND_BIN" "$bf" --check-only 2>&1)"
  if [[ "$b_out" != *"ALL PROOFS CHECK"* ]]; then
    echo "  ✗ $bf failed --check-only:" >&2
    echo "$b_out" >&2
    exit 1
  fi
  printf "  ✓ %-24s — ALL PROOFS CHECK\n" "$bf"
done

for ex in src/examples/hello.n src/examples/spin.n src/examples/powers.n; do
  ex_out="$(LEAN_PATH="$OLEAN_DIR" N_LEAN_BIN="$LEAN_BIN" "$BEND_BIN" src/main.bend check "$ex" 2>&1)"
  if [[ "$ex_out" != *"PROVED"* ]]; then
    echo "  ✗ $ex did not print PROVED:" >&2
    echo "$ex_out" >&2
    exit 1
  fi
  proved_line="$(printf '%s\n' "$ex_out" | grep 'PROVED' | tail -n 1)"
  printf "  ✓ %-24s — %s\n" "$ex" "$proved_line"
done

set +e
fail_out="$(LEAN_PATH="$OLEAN_DIR" N_LEAN_BIN="$LEAN_BIN" "$BEND_BIN" src/main.bend check src/examples/fail.n 2>&1)"
fail_rc=$?
set -e
if [[ "$fail_rc" -eq 0 ]]; then
  echo "  ✗ src/examples/fail.n unexpectedly succeeded (expected non-zero rejection)!" >&2
  echo "$fail_out" >&2
  exit 1
fi
if [[ "$fail_out" == *"PROVED"* ]]; then
  echo "  ✗ src/examples/fail.n unexpectedly printed PROVED!" >&2
  echo "$fail_out" >&2
  exit 1
fi
printf "  ✓ %-24s — rejected as expected (exit %d)\n" "src/examples/fail.n" "$fail_rc"
echo ""

# ------------------------------------------------------------------------
# 5. Verify Zero `.olean` Leakage Inside Repository
# ------------------------------------------------------------------------
echo "[5/5] Checking repository cleanliness (zero .olean files)..."
leaked_oleans="$(find "$REPO_ROOT" -name '*.olean')"
if [[ -n "$leaked_oleans" ]]; then
  echo "  ✗ ERROR: Found .olean files inside repository:" >&2
  echo "$leaked_oleans" >&2
  exit 1
fi
echo "  ✓ Zero .olean files inside repository."
echo ""
echo "========================================================================"
echo "ALL CHECKS PASSED: 28 Lean modules ($TOTAL_AUDITED audited theorems), 13 Python suites, 6 Bend modules, 4 .n examples."
echo "========================================================================"
