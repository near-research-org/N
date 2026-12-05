#!/usr/bin/env bash
# End-to-end reproducible verification of the Mathematical Quasi-Theory of Everything (FTN):
#   1. 3-stage self-hosted compiler bootstrap fixed point (stage1.c == stage2.c == stage3.c)
#   2. Self-hosted `nc check nc/ftn/FTN.n` (302 proved, 30 probes, 0 unexpected failures)
#   3. Byte-for-byte Lean 4 export parity (`nc export-lean` == committed `nc/lean_out/FTN.lean`)
#   4. Static hygiene (`prelude`, zero imports, zero `sorry`/`sorryAx`, zero `axiom` declarations)
#   5. Standalone Lean 4.34.1 verification + exhaustive 302/302 `#print axioms` audit
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
cd "$REPO_ROOT"

EXPECTED_PROVED=302
EXPECTED_PROBES=30
FTN_SPEC="nc/ftn/FTN.n"
FTN_LEAN="nc/lean_out/FTN.lean"

TMPDIR_VERIFY="$(mktemp -d "${TMPDIR:-/tmp}/verify-ftn.XXXXXXXX")"
trap 'rm -rf "$TMPDIR_VERIFY"' EXIT

die() {
  echo "[verify_ftn] ERROR: $*" >&2
  exit 1
}

sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    die "neither sha256sum nor shasum found"
  fi
}

now_s() {
  python3 -c 'import time; print(f"{time.time():.3f}")'
}

elapsed_s() {
  python3 -c "print(f'{float(\"$2\") - float(\"$1\"):.2f}')"
}

[[ -f "$FTN_SPEC" ]] || die "Missing $FTN_SPEC"
[[ -f "$FTN_LEAN" ]] || die "Missing $FTN_LEAN"

T_ALL_START="$(now_s)"

echo "================================================================================"
echo "[Step 1/5] Self-hosted 3-stage compiler bootstrap (./nc/bootstrap.sh)"
echo "================================================================================"
T0="$(now_s)"
./nc/bootstrap.sh
cmp -s nc/build/stage1.c nc/build/stage2.c || die "stage1.c != stage2.c"
cmp -s nc/build/stage2.c nc/build/stage3.c || die "stage2.c != stage3.c"
[[ -x nc/bin/nc ]] || die "nc/bin/nc missing or not executable"
STAGE_SHA="$(sha256_of nc/build/stage1.c)"
T1="$(now_s)"
echo "[Step 1/5] PASS (${STAGE_SHA}, $(elapsed_s "$T0" "$T1")s)"

echo ""
echo "================================================================================"
echo "[Step 2/5] Self-hosted kernel check (./nc/bin/nc check ${FTN_SPEC})"
echo "================================================================================"
T0="$(now_s)"
CHECK_LOG="$TMPDIR_VERIFY/nc_check.log"
./nc/bin/nc check "$FTN_SPEC" > "$CHECK_LOG"
SUMMARY_LINE="$(grep 'KERNEL SUMMARY:' "$CHECK_LOG" || true)"
echo "$SUMMARY_LINE"
EXPECTED_SUMMARY="KERNEL SUMMARY: ${EXPECTED_PROVED} proved, ${EXPECTED_PROBES} CAD tear/saddle/Lob probes verified, 0 unexpected failures."
if [[ "$SUMMARY_LINE" != "$EXPECTED_SUMMARY" ]]; then
  tail -n 30 "$CHECK_LOG" >&2
  die "Unexpected nc check summary. Expected: '$EXPECTED_SUMMARY'"
fi
T1="$(now_s)"
echo "[Step 2/5] PASS (${EXPECTED_PROVED} proved, ${EXPECTED_PROBES} probes, 0 failures, $(elapsed_s "$T0" "$T1")s)"

echo ""
echo "================================================================================"
echo "[Step 3/5] Deterministic Lean 4 export parity (nc export-lean == ${FTN_LEAN})"
echo "================================================================================"
T0="$(now_s)"
EXPORT_TMP="$TMPDIR_VERIFY/FTN_export.lean"
./nc/bin/nc export-lean "$FTN_SPEC" -o "$EXPORT_TMP"
if ! cmp -s "$EXPORT_TMP" "$FTN_LEAN"; then
  diff -u "$FTN_LEAN" "$EXPORT_TMP" | head -n 40 >&2 || true
  die "Freshly exported Lean file differs from committed $FTN_LEAN"
fi
FTN_LEAN_SHA="$(sha256_of "$FTN_LEAN")"
FTN_LEAN_LINES="$(wc -l < "$FTN_LEAN" | awk '{print $1}')"
T1="$(now_s)"
echo "[Step 3/5] PASS (byte-for-byte identical: ${FTN_LEAN_LINES} lines, sha256=${FTN_LEAN_SHA}, $(elapsed_s "$T0" "$T1")s)"

echo ""
echo "================================================================================"
echo "[Step 4/5] Static hygiene check on ${FTN_LEAN}"
echo "================================================================================"
T0="$(now_s)"
FIRST_LINE="$(head -n 1 "$FTN_LEAN")"
[[ "$FIRST_LINE" == "prelude" ]] || die "Line 1 of $FTN_LEAN must be 'prelude', got '$FIRST_LINE'"
if grep -nE '^[[:space:]]*import([[:space:]]|$)' "$FTN_LEAN" >&2; then
  die "Found forbidden 'import' in $FTN_LEAN"
fi
if grep -nE '(^|[^[:alnum:]_])(sorry|sorryAx)([^[:alnum:]_]|$)' "$FTN_LEAN" >&2; then
  die "Found forbidden 'sorry'/'sorryAx' token in $FTN_LEAN"
fi
if grep -nE '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom([[:space:]]|$)' "$FTN_LEAN" >&2; then
  die "Found forbidden 'axiom' declaration in $FTN_LEAN"
fi
T1="$(now_s)"
echo "[Step 4/5] PASS (line 1 = 'prelude', 0 imports, 0 sorry/sorryAx, 0 axiom declarations, $(elapsed_s "$T0" "$T1")s)"

echo ""
echo "================================================================================"
echo "[Step 5/5] Standalone Lean 4.34.1 verification & 302/302 #print axioms audit"
echo "================================================================================"
LEAN_BIN=""
if command -v lean >/dev/null 2>&1; then
  LEAN_BIN="$(command -v lean)"
elif [[ -x "$HOME/.elan/bin/lean" ]]; then
  LEAN_BIN="$HOME/.elan/bin/lean"
  export PATH="$HOME/.elan/bin:$PATH"
else
  die "Lean 4 not found on PATH or at \$HOME/.elan/bin/lean (install leanprover/lean4:v4.34.1 via elan)"
fi

if command -v elan >/dev/null 2>&1 && [[ -z "${ELAN_TOOLCHAIN:-}" ]]; then
  if elan toolchain list 2>/dev/null | grep -q 'leanprover/lean4:v4\.34\.1'; then
    export ELAN_TOOLCHAIN="leanprover/lean4:v4.34.1"
  fi
fi

LEAN_VER="$("$LEAN_BIN" --version)"
echo "Using Lean: $LEAN_VER"
if [[ "${ALLOW_LEAN_VERSION_MISMATCH:-0}" != "1" ]] && [[ "$LEAN_VER" != *"version 4.34."* ]]; then
  die "Expected Lean 4.34.x (pinned v4.34.1), got: $LEAN_VER (set ALLOW_LEAN_VERSION_MISMATCH=1 to override)"
fi

T0="$(now_s)"
"$LEAN_BIN" "$FTN_LEAN"
T1="$(now_s)"
LEAN_STANDALONE_SEC="$(elapsed_s "$T0" "$T1")"
echo "Standalone check: lean ${FTN_LEAN} exited 0 in ${LEAN_STANDALONE_SEC}s"

# Extract every proved FTN theorem directly from FTN.lean (tracking nested namespaces),
# cross-check against `nc export-lean --print-axioms`, append `#print axioms` to a temp copy
# of FTN.lean, and verify all 302/302 theorems depend on zero axioms.
EXPORT_AXIOMS_TMP="$TMPDIR_VERIFY/FTN_export_axioms.lean"
AUDIT_LEAN="$TMPDIR_VERIFY/FTN_audit.lean"
AUDIT_NAMES="$TMPDIR_VERIFY/audit_names.txt"
AUDIT_OUT="$TMPDIR_VERIFY/lean_axioms.out"

./nc/bin/nc export-lean "$FTN_SPEC" -o "$EXPORT_AXIOMS_TMP" --print-axioms >/dev/null

python3 - "$FTN_LEAN" "$EXPORT_AXIOMS_TMP" "$AUDIT_LEAN" "$AUDIT_NAMES" "$EXPECTED_PROVED" <<'PY'
import re
import sys

ftn_lean, export_axioms_lean, audit_lean, audit_names_path, expected_count = (
    sys.argv[1],
    sys.argv[2],
    sys.argv[3],
    sys.argv[4],
    int(sys.argv[5]),
)

with open(ftn_lean, "r", encoding="utf-8") as f:
    src_lines = f.readlines()

# Parse nested namespaces and proved FTN declarations directly from FTN.lean.
ns_stack = []
declared_decls = set()
proved_names = []
for line in src_lines:
    s = line.strip()
    m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", s)
    if m_ns:
        ns_stack.append(m_ns.group(1))
        continue
    m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)", s)
    if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
        ns_stack.pop()
        continue
    m_decl = re.match(r"^(?:private\s+|protected\s+)?(?:theorem|def)\s+([A-Za-z0-9_]+)", s)
    if m_decl:
        full_decl = ".".join(ns_stack + [m_decl.group(1)]) if ns_stack else m_decl.group(1)
        declared_decls.add(full_decl)
        continue
    m_proved = re.match(r"^-- \[PROVED \| [^\]]+\]\s+([A-Za-z0-9_]+)", s)
    if m_proved:
        full_name = ".".join(ns_stack + [m_proved.group(1)]) if ns_stack else m_proved.group(1)
        proved_names.append(full_name)

with open(export_axioms_lean, "r", encoding="utf-8") as f:
    export_names = [
        line.split("#print axioms ", 1)[1].strip()
        for line in f
        if line.startswith("#print axioms ")
    ]

if len(proved_names) != expected_count:
    raise SystemExit(f"Expected {expected_count} proved FTN declarations in {ftn_lean}, found {len(proved_names)}")
if proved_names != export_names:
    raise SystemExit(
        f"Mismatch between FTN.lean proved declarations ({len(proved_names)}) and nc --print-axioms ({len(export_names)})"
    )
missing_decls = [name for name in proved_names if name not in declared_decls]
if missing_decls:
    raise SystemExit(f"Proved names missing theorem/def declaration in {ftn_lean}: {missing_decls[:5]}")
if "FTN_Synthesis.ftn_theorem" not in proved_names:
    raise SystemExit("Missing flagship theorem FTN_Synthesis.ftn_theorem")
if "FTN_Ceiling_Synthesis.ftn_ceiling_theorem" not in proved_names:
    raise SystemExit("Missing ceiling flagship theorem FTN_Ceiling_Synthesis.ftn_ceiling_theorem")

with open(audit_names_path, "w", encoding="utf-8") as f:
    for name in proved_names:
        f.write(name + "\n")

with open(audit_lean, "w", encoding="utf-8") as f:
    f.writelines(src_lines)
    f.write("\n/-! ## Exhaustive #print axioms Audit (302/302) -/\n")
    for name in proved_names:
        f.write(f"#print axioms {name}\n")
PY

T0="$(now_s)"
"$LEAN_BIN" "$AUDIT_LEAN" > "$AUDIT_OUT" 2>&1
T1="$(now_s)"
LEAN_AUDIT_SEC="$(elapsed_s "$T0" "$T1")"

python3 - "$AUDIT_NAMES" "$AUDIT_OUT" "$EXPECTED_PROVED" <<'PY'
import re
import sys

names_path, out_path, expected_count = sys.argv[1], sys.argv[2], int(sys.argv[3])
with open(names_path, "r", encoding="utf-8") as f:
    expected_names = [line.strip() for line in f if line.strip()]
with open(out_path, "r", encoding="utf-8") as f:
    out_text = f.read()

forbidden = ["depends on axioms", "propext", "Quot.sound", "Classical.choice", "sorryAx"]
for tok in forbidden:
    if tok in out_text:
        raise SystemExit(f"AXIOM AUDIT FAILED: forbidden token '{tok}' appeared in Lean #print axioms output!")

zero_axiom_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
verified = []
unexpected = []
for line in out_text.splitlines():
    s = line.strip()
    if not s:
        continue
    m = zero_axiom_re.match(s)
    if m:
        verified.append(m.group(1))
    else:
        unexpected.append(s)

if unexpected:
    raise SystemExit(f"Unexpected output lines during axiom audit: {unexpected[:10]}")
if len(verified) != expected_count or verified != expected_names:
    raise SystemExit(
        f"Axiom audit mismatch: expected {expected_count} zero-axiom theorems, verified {len(verified)}"
    )
PY

echo "[Step 5/5] PASS (${EXPECTED_PROVED}/${EXPECTED_PROVED} theorems print 'does not depend on any axioms', 0 forbidden axioms, ${LEAN_AUDIT_SEC}s)"

T_ALL_END="$(now_s)"
echo ""
echo "================================================================================"
echo "FTN VERIFICATION PASSED (total $(elapsed_s "$T_ALL_START" "$T_ALL_END")s)"
echo "  Bootstrap fixed point : stage1.c == stage2.c == stage3.c (${STAGE_SHA})"
echo "  Self-hosted nc check  : ${EXPECTED_PROVED} proved, ${EXPECTED_PROBES} probes, 0 unexpected failures"
echo "  Lean 4 export parity  : ${FTN_LEAN} (${FTN_LEAN_LINES} lines, sha256=${FTN_LEAN_SHA})"
echo "  Lean 4 kernel check   : ${LEAN_VER}"
echo "  Axiom audit           : ${EXPECTED_PROVED}/${EXPECTED_PROVED} zero-axiom theorems (including FTN_Synthesis.ftn_theorem & FTN_Ceiling_Synthesis.ftn_ceiling_theorem)"
echo "================================================================================"
