"""Worker memory policy and fail-closed enforcement; no systemd, Lean, or AWS calls."""

import importlib.util
import json
from pathlib import Path
import subprocess
import sys

import pytest


SOURCE = Path(__file__).resolve().parents[2] / "src/cloud/resources.py"
SPEC = importlib.util.spec_from_file_location("infra_resources", SOURCE)
resources = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(resources)


@pytest.mark.parametrize("total_mb", [8192, 32768, 131072, 1048576])
def test_default_policy_reserves_memory_and_bounds_all_concurrent_work(total_mb):
    value = resources.policy(total_mb, {})
    assert value["reserved_memory_mb"] >= max(4096, (total_mb * 15 + 99) // 100)
    assert value["memory_budget_mb"] + value["reserved_memory_mb"] == total_mb
    assert (value["build_memory_mb"] + value["corpus_slots"] * value["package_memory_mb"]
            <= value["memory_budget_mb"])
    assert 0 < value["lean_memory_mb"] <= value["package_memory_mb"] * 9 // 10
    assert value["corpus_slots"] == 2
    assert value["zstd_threads"] == 2
    assert value["build_threads"] == 2
    assert value["build_process_concurrency_enforced"] is False


@pytest.mark.parametrize("env, message", [
    ({"N1_MEMORY_BUDGET_MB": "32768"}, "reserve"),
    ({"N1_BUILD_MEMORY_MB": "20000", "N1_PACKAGE_MEMORY_MB": "10000"}, "exceed"),
    ({"N1_CORPUS_SLOTS": "3", "N1_PACKAGE_MEMORY_MB": "10000"}, "exceed"),
    ({"N1_LEAN_MEMORY_MB": "9000"}, "Python"),
    ({"N1_CORPUS_SLOTS": "0"}, "positive"),
    ({"N1_BUILD_MEMORY_MB": "-1"}, "positive"),
    ({"N1_ZSTD_THREADS": "0"}, "positive"),
    ({"N1_ZSTD_THREADS": "9"}, "between 1 and 8"),
    ({"N1_BUILD_THREADS": "0"}, "positive"),
    ({"N1_JOBS": "2", "N1_BUILD_THREADS": "3"}, "exceeds configured"),
])
def test_policy_rejects_unsafe_overrides(env, message):
    with pytest.raises(ValueError, match=message):
        resources.policy(32768, env)


def test_machine_too_small_for_reserve_is_rejected():
    with pytest.raises(ValueError, match="positive"):
        resources.policy(4096, {})


@pytest.mark.parametrize("field, replacement", [
    ("memory_budget_mb", 32768), ("corpus_slots", 0),
    ("reserved_memory_mb", 0), ("enforcement", "advisory"),
    ("swap_max_bytes", 1024), ("oom_group", False), ("schema", 2),
])
def test_policy_record_rejects_tampering(tmp_path, field, replacement):
    path = tmp_path / "policy.json"
    value = resources.policy(32768, {})
    path.write_text(json.dumps(value))
    assert resources.load_policy(path) == value
    value[field] = replacement
    path.write_text(json.dumps(value))
    with pytest.raises(ValueError):
        resources.load_policy(path)


def test_corpus_slot_limit_is_shared_between_processes(tmp_path):
    # The child fails immediately at the wait point, so a broken lock cannot hang this test.
    script = """
import importlib.util
import sys
spec = importlib.util.spec_from_file_location("infra_resources", sys.argv[1])
resources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(resources)
class Busy(Exception):
    pass
def fail_if_waiting(_):
    raise Busy()
resources.time.sleep = fail_if_waiting
try:
    with resources.corpus_slot(sys.argv[2], 1) as index:
        print(index)
except Busy:
    raise SystemExit(23)
"""
    command = [sys.executable, "-c", script, str(SOURCE), str(tmp_path)]
    with resources.corpus_slot(tmp_path, 1):
        blocked = subprocess.run(command, capture_output=True, text=True, timeout=10)
        assert blocked.returncode == 23, blocked.stderr
        assert blocked.stdout == ""
    available = subprocess.run(command, capture_output=True, text=True, timeout=10)
    assert available.returncode == 0, available.stderr
    assert available.stdout.strip() == "0"


def test_distinct_slots_and_exception_release(tmp_path):
    with resources.corpus_slot(tmp_path, 2) as first:
        with pytest.raises(RuntimeError, match="work failed"):
            with resources.corpus_slot(tmp_path, 2) as second:
                assert second != first
                raise RuntimeError("work failed")
        with resources.corpus_slot(tmp_path, 2) as reused:
            assert reused == second


@pytest.fixture
def cgroup(tmp_path):
    proc = tmp_path / "proc-cgroup"
    proc.write_text("0::/system.slice/n1-test.scope\n")
    root = tmp_path / "cgroup"
    group = root / "system.slice/n1-test.scope"
    group.mkdir(parents=True)
    for name, value in {"memory.max": str(128 * resources.MIB),
                        "memory.swap.max": "0", "memory.oom.group": "1"}.items():
        (group / name).write_text(value + "\n")
    return proc, root, group


def test_scope_checks_the_actual_kernel_controls(cgroup):
    proc, root, group = cgroup
    assert resources.verify_scope(128, proc, root) == str(group)


@pytest.mark.parametrize("name, value", [
    ("memory.max", "max"), ("memory.max", str(256 * resources.MIB)),
    ("memory.swap.max", "max"), ("memory.oom.group", "0"),
])
def test_scope_rejects_unenforced_kernel_controls(cgroup, name, value):
    proc, root, group = cgroup
    (group / name).write_text(value)
    with pytest.raises(RuntimeError, match=name):
        resources.verify_scope(128, proc, root)


@pytest.mark.parametrize("contents", [
    "", "0::/\n", "1:memory:/system.slice/test.scope\n",
    "0::/system.slice/first.scope\n0::/system.slice/second.scope\n",
])
def test_scope_requires_one_dedicated_v2_group(cgroup, contents):
    proc, root, _ = cgroup
    proc.write_text(contents)
    with pytest.raises(RuntimeError, match="dedicated cgroup-v2"):
        resources.verify_scope(128, proc, root)


def test_scope_rejects_missing_kernel_control(cgroup):
    proc, root, group = cgroup
    (group / "memory.max").unlink()
    with pytest.raises(OSError):
        resources.verify_scope(128, proc, root)


@pytest.fixture
def systemd_available(monkeypatch):
    monkeypatch.setattr(resources.shutil, "which", lambda _: "/usr/bin/systemd-run")
    original_is_file = Path.is_file
    monkeypatch.setattr(Path, "is_file", lambda path:
                        path == Path("/sys/fs/cgroup/cgroup.controllers") or original_is_file(path))
    monkeypatch.setenv("N1_RUN_ID", "resource-test")


def test_scope_command_covers_python_and_children(systemd_available):
    workload = [sys.executable, "-c", "print('$HOME with spaces')"]
    command = resources.scoped_command(workload, 128, "package/name")
    assert "--scope" in command
    assert "--wait" not in command
    assert "--expand-environment=no" in command
    assert f"--property=MemoryMax={128 * resources.MIB}" in command
    assert "--property=MemorySwapMax=0" in command
    assert "--property=OOMPolicy=kill" in command
    assert "--property=KillMode=control-group" in command
    assert not any("MemoryOOMGroup" in part for part in command)
    assert next(part for part in command if part.startswith("--unit=")).startswith(
        "--unit=n1-resource-test-package-name-")
    assert command[command.index("--") + 1:] == [
        sys.executable, str(SOURCE), "exec-checked", "--memory-mb", "128", "--", *workload]


@pytest.mark.parametrize("missing", ["systemd", "cgroup-v2"])
def test_scope_creation_fails_without_enforcement(monkeypatch, systemd_available, missing):
    if missing == "systemd":
        monkeypatch.setattr(resources.shutil, "which", lambda _: None)
    else:
        monkeypatch.setattr(Path, "is_file", lambda _: False)
    with pytest.raises(RuntimeError, match="required to enforce"):
        resources.scoped_command(["workload"], 128, "test")


def test_workload_does_not_start_when_kernel_verification_fails(monkeypatch):
    monkeypatch.setattr(sys, "argv", [str(SOURCE), "exec-checked", "--memory-mb", "128", "--", "workload"])

    def refuse(_):
        raise RuntimeError("not enforced")

    monkeypatch.setattr(resources, "verify_scope", refuse)
    monkeypatch.setattr(resources.os, "execvp", lambda *_: pytest.fail("Unbounded workload was started"))
    with pytest.raises(RuntimeError, match="not enforced"):
        resources.main()


def test_failed_probe_does_not_publish_policy(tmp_path, monkeypatch, systemd_available):
    output = tmp_path / "output"
    monkeypatch.setattr(sys, "argv", [str(SOURCE), "plan", "--output", str(output)])
    monkeypatch.setattr(resources, "machine_memory_mb", lambda: 32768)

    def reject(command, **kwargs):
        assert kwargs["check"] is True
        raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(resources.subprocess, "run", reject)
    with pytest.raises(subprocess.CalledProcessError):
        resources.main()
    assert not (output / "resource-policy.json").exists()
