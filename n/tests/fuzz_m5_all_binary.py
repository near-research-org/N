"""Comprehensive Adversarial Fuzzing and Stream Tampering Challenger Suite for Milestone M5.

Fuzzes ALL 8 binary .n files in the repository:
1. FTN.n
2. n/experiments/math/GRH/GRH.n
3. n/experiments/math/Diagnostics/boundaries.n
4. n/experiments/math/Millennium/millennium.n
5. n/experiments/math/PvsNP/PvsNP.n
6. n/experiments/ai/learner.n
7. n/experiments/physics/relativity.n
8. n/experiments/physics/cl3_spin.n

Tests stream tampering:
- Corrupted magic header
- Invalid format version
- Out-of-range axis indices (ax1, ax2 > 2)
- 5-byte LEB128 overflows
- Overlong non-canonical varints
- Zero run / tick counts
- Truncations at various boundaries
- Trailing junk injection

Confirms Bend 2 strictly rejects 100% of invalid streams and strictly aborts transpilation.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

BEND = shutil.which("bend") or str(Path.home() / ".bend" / "bin" / "bend")
MAIN_BEND = "n/bend/main.bend"
N3D_MAGIC = b"\x89N3D\x01"

ROOT = Path(__file__).resolve().parents[2]

TARGET_FILES = [
    "FTN.n",
    "n/experiments/math/GRH/GRH.n",
    "n/experiments/math/Diagnostics/boundaries.n",
    "n/experiments/math/Millennium/millennium.n",
    "n/experiments/math/PvsNP/PvsNP.n",
    "n/experiments/ai/learner.n",
    "n/experiments/physics/relativity.n",
    "n/experiments/physics/cl3_spin.n",
]


def run_bend_check(n_bytes: bytes) -> tuple[int, str]:
    with tempfile.NamedTemporaryFile(suffix=".n", delete=True) as tmp:
        tmp.write(n_bytes)
        tmp.flush()
        res = subprocess.run(
            [BEND, MAIN_BEND, "legacy-check", tmp.name],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
        )
        return res.returncode, res.stdout + res.stderr


def run_bend_transpile(n_bytes: bytes) -> tuple[int, str, bool]:
    """Runs bend transpile on n_bytes. Returns (returncode, output, out_file_valid)."""
    with tempfile.TemporaryDirectory() as tmp_dir:
        in_path = Path(tmp_dir) / "in.n"
        out_path = Path(tmp_dir) / "out.lean"
        in_path.write_bytes(n_bytes)
        res = subprocess.run(
            [BEND, MAIN_BEND, "legacy-transpile", str(in_path), str(out_path)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
        )
        out_written = out_path.exists() and out_path.stat().st_size > 50
        return res.returncode, res.stdout + res.stderr, out_written


def decode_varint(buf: bytes, pos: int = 0) -> tuple[int, int]:
    val = 0
    for shift_idx in range(4):
        if pos + shift_idx >= len(buf):
            raise ValueError("truncated varint")
        b = buf[pos + shift_idx]
        val |= (b & 0x7F) << (7 * shift_idx)
        if (b & 0x80) == 0:
            if shift_idx > 0 and b == 0:
                raise ValueError("non-canonical overlong varint")
            return val, pos + shift_idx + 1
    raise ValueError(">4-byte overflow varint")


def find_step_axis_offsets(buf: bytes) -> list[tuple[int, int, int]]:
    """Returns list of (run_idx, ax1_pos, ax2_pos) byte offsets in buf."""
    if len(buf) < 5 or buf[:5] != N3D_MAGIC:
        raise ValueError("bad magic")
    num_runs, pos = decode_varint(buf, 5)
    axis_offsets = []
    for r_idx in range(num_runs):
        num_ticks, pos = decode_varint(buf, pos)
        for _ in range(num_ticks):
            for _ in range(2):
                slen, pos = decode_varint(buf, pos)
                for _ in range(slen):
                    ax1_pos = pos
                    ax2_pos = pos + 1
                    axis_offsets.append((r_idx, ax1_pos, ax2_pos))
                    pos += 2
                    _, pos = decode_varint(buf, pos)  # lhs_id
                    _, pos = decode_varint(buf, pos)  # rhs_id
    assert pos == len(buf), f"EOF mismatch: parsed {pos} != len {len(buf)}"
    return axis_offsets


def fuzz_target(rel_path: str) -> dict:
    target_path = ROOT / rel_path
    print(f"\n=======================================================")
    print(f"ADVERSARIAL STRESS TESTING: {rel_path}")
    print(f"=======================================================")
    raw = target_path.read_bytes()
    print(f"Authentic stream size: {len(raw)} bytes")

    # 0. Sanity check: authentic file must PASS check and transpile
    code, out = run_bend_check(raw)
    assert code == 0, f"Authentic check failed on {rel_path}: {out}"
    assert "hold" in out, f"Authentic check output missing 'hold' for {rel_path}: {out}"
    
    t_code, t_out, t_valid = run_bend_transpile(raw)
    assert t_code == 0, f"Authentic transpile failed on {rel_path}: {t_out}"
    assert t_valid, f"Authentic transpile did not create valid output for {rel_path}"
    print(f"[PASS] Authentic stream passes check & transpile: {out.strip().splitlines()[-1]}")

    failures = []
    stats = {
        "file": rel_path,
        "authentic_bytes": len(raw),
        "check_mutations": 0,
        "transpile_aborts_tested": 0,
        "all_rejected": False,
    }

    def assert_check_rejected(mutated: bytes, test_name: str):
        stats["check_mutations"] += 1
        rc, chk_out = run_bend_check(mutated)
        is_rejected = (rc != 0) or ("?" in chk_out) or ("rejected" in chk_out) or ("✗" in chk_out)
        if not is_rejected:
            failures.append((test_name, f"Check unexpectedly PASSED (rc={rc}): {chk_out}"))

    def assert_transpile_aborted(mutated: bytes, test_name: str):
        stats["transpile_aborts_tested"] += 1
        rc, tr_out, out_valid = run_bend_transpile(mutated)
        if rc == 0 or out_valid:
            failures.append((test_name, f"Transpile unexpectedly SUCCEEDED (rc={rc}, out_valid={out_valid}): {tr_out}"))

    def assert_fully_rejected(mutated: bytes, test_name: str, check_transpile: bool = False):
        assert_check_rejected(mutated, test_name)
        if check_transpile:
            assert_transpile_aborted(mutated, f"{test_name}_transpile")

    # 1. Header & Magic Corruptions
    print("  Testing Header, Magic & Version Tampering...")
    assert_fully_rejected(b"", "empty_file", check_transpile=True)
    assert_fully_rejected(raw[:1], "truncated_magic_1", check_transpile=True)
    assert_fully_rejected(raw[:4], "truncated_magic_4", check_transpile=True)
    assert_fully_rejected(N3D_MAGIC, "header_only_eof", check_transpile=True)
    assert_fully_rejected(b"\x00" + raw[1:], "null_magic_byte0", check_transpile=True)
    assert_fully_rejected(b"\x88" + raw[1:], "bad_magic_byte0_88", check_transpile=True)
    assert_fully_rejected(b"\xff" + raw[1:], "bad_magic_byte0_ff", check_transpile=True)
    assert_fully_rejected(raw[:1] + b"FTN" + raw[4:], "corrupted_magic_FTN", check_transpile=True)
    assert_fully_rejected(raw[:4] + b"\x00" + raw[5:], "bad_version_00", check_transpile=True)
    assert_fully_rejected(raw[:4] + b"\x02" + raw[5:], "bad_version_02", check_transpile=True)
    assert_fully_rejected(raw[:4] + b"\xff" + raw[5:], "bad_version_ff", check_transpile=True)

    # 2. Malformed LEB128 Varints
    print("  Testing Malformed LEB128 Varints (overlong, 5-byte overflow, truncated, zero)...")
    # Zero runs
    assert_fully_rejected(N3D_MAGIC + b"\x00" + raw[6:], "zero_runs", check_transpile=True)
    # Zero ticks in first run
    assert_fully_rejected(raw[:6] + b"\x00" + raw[7:], "zero_ticks", check_transpile=True)
    # Non-canonical overlong varint in run count: (e.g. 0x80 | val, 0x00)
    assert_fully_rejected(N3D_MAGIC + b"\x85\x00" + raw[6:], "overlong_run_count_85_00", check_transpile=True)
    assert_fully_rejected(raw[:5] + b"\x80\x00" + raw[6:], "overlong_zero_varint_80_00", check_transpile=True)
    # 5-byte overflow varint
    assert_fully_rejected(raw[:5] + b"\x80\x80\x80\x80\x01" + raw[6:], "overflow_5byte_varint", check_transpile=True)
    # Truncated varint at EOF
    assert_fully_rejected(raw[:5] + b"\x81", "truncated_varint_eof", check_transpile=True)

    # 3. Stream Truncations & Trailing Garbage
    print("  Testing Stream Truncations & Trailing Junk...")
    for cut in range(5, len(raw), max(1, len(raw) // 10)):
        assert_fully_rejected(raw[:cut], f"truncation_at_{cut}")
    # Also verify transpile aborts on truncation at midpoint
    mid = len(raw) // 2
    assert_transpile_aborted(raw[:mid], f"truncation_midpoint_transpile")

    # Trailing junk
    assert_fully_rejected(raw + b"\x00", "trailing_null_byte", check_transpile=True)
    assert_fully_rejected(raw + b"\xff", "trailing_ff_byte", check_transpile=True)
    assert_fully_rejected(raw + b"\xde\xad\xbe\xef", "trailing_4_bytes_junk", check_transpile=True)
    assert_fully_rejected(raw + N3D_MAGIC, "appended_second_magic_header", check_transpile=True)

    # 4. Out-of-Range Axis Indices (ax1, ax2 > 2)
    print("  Testing Out-of-Range Axis Indices (ax1, ax2 > 2)...")
    axis_entries = find_step_axis_offsets(raw)
    total_steps = len(axis_entries)
    print(f"  Total step records: {total_steps} ({total_steps * 2} axis positions)")

    # For files with <= 50 steps, test every step.
    # For large files (e.g. FTN.n with 286 steps), test every 3rd step plus all boundary steps.
    if total_steps <= 50:
        selected_steps = list(enumerate(axis_entries))
    else:
        selected_indices = set(range(0, total_steps, 3)) | {0, 1, total_steps - 2, total_steps - 1}
        selected_steps = [(i, axis_entries[i]) for i in sorted(selected_indices)]

    print(f"  Testing {len(selected_steps)} selected steps with invalid axes...")
    bad_axes = [3, 4, 10, 127, 128, 255]
    for step_idx, (r_idx, ax1_pos, ax2_pos) in selected_steps:
        for bad_ax in bad_axes:
            # Mutate ax1
            mut_ax1 = bytearray(raw)
            mut_ax1[ax1_pos] = bad_ax
            assert_check_rejected(bytes(mut_ax1), f"step_{step_idx}_ax1_bad_{bad_ax}")

            # Mutate ax2
            mut_ax2 = bytearray(raw)
            mut_ax2[ax2_pos] = bad_ax
            assert_check_rejected(bytes(mut_ax2), f"step_{step_idx}_ax2_bad_{bad_ax}")

        # Also test transpile abort on first bad axis for this step
        mut_t = bytearray(raw)
        mut_t[ax1_pos] = 3
        assert_transpile_aborted(bytes(mut_t), f"step_{step_idx}_ax1_3_transpile")

    print(f"  Check mutations tested: {stats['check_mutations']}")
    print(f"  Transpile aborts tested: {stats['transpile_aborts_tested']}")

    if failures:
        print(f"  [FAIL] {len(failures)} failures encountered:")
        for name, msg in failures[:10]:
            print(f"    - {name}: {msg}")
        stats["all_rejected"] = False
    else:
        print(f"  [PASS] 100% of invalid streams strictly rejected by Bend 2 and transpilation strictly aborted!")
        stats["all_rejected"] = True

    return stats


def main():
    start_time = time.time()
    results = []
    all_ok = True

    for rel_path in TARGET_FILES:
        stat = fuzz_target(rel_path)
        results.append(stat)
        if not stat["all_rejected"]:
            all_ok = False

    elapsed = time.time() - start_time
    print("\n=======================================================")
    print("FUZZING & STREAM TAMPERING SUMMARY ACROSS ALL 8 FILES")
    print("=======================================================")
    total_checks = sum(s["check_mutations"] for s in results)
    total_transpiles = sum(s["transpile_aborts_tested"] for s in results)
    print(f"Total check mutations tested:     {total_checks}")
    print(f"Total transpile aborts confirmed: {total_transpiles}")
    print(f"Total adversarial tests executed: {total_checks + total_transpiles}")
    print(f"Elapsed time: {elapsed:.2f}s")

    for s in results:
        status_str = "PASS (100% rejected)" if s["all_rejected"] else "FAIL"
        print(f"  {s['file']:<35} : {status_str} ({s['check_mutations']} chk, {s['transpile_aborts_tested']} trn)")

    if all_ok:
        print("\nALL 8 BINARY FILES PASSED FULL E2E ADVERSARIAL STRESS TESTING!")
        sys.exit(0)
    else:
        print("\nFAILURES OCCURRED DURING ADVERSARIAL TESTING!")
        sys.exit(1)


if __name__ == "__main__":
    main()
