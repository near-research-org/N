#!/usr/bin/env python3
"""Small cloud-worker resource policy: shared corpus slots and checked cgroup-v2 scopes."""

import argparse
import contextlib
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import uuid

MIB = 1024 * 1024


def policy(total_mb, env=None):
    env = os.environ if env is None else env

    def number(name, default):
        value = int(env.get(name, default))
        if value <= 0:
            raise ValueError(f"{name} must be positive")
        return value

    reserve = max(4096, (total_mb * 15 + 99) // 100)
    budget = number("N1_MEMORY_BUDGET_MB", total_mb - reserve)
    slots = number("N1_CORPUS_SLOTS", 2)
    build = number("N1_BUILD_MEMORY_MB", budget // 2)
    package = number("N1_PACKAGE_MEMORY_MB", (budget - build) // slots)
    lean = number("N1_LEAN_MEMORY_MB", package * 3 // 4)
    threads = number("N1_ZSTD_THREADS", 2)
    configured_jobs = number("N1_JOBS", 2)
    build_threads = number("N1_BUILD_THREADS", min(2, configured_jobs))
    if build_threads > configured_jobs:
        raise ValueError("N1_BUILD_THREADS exceeds configured N1_JOBS")
    if budget > total_mb - reserve:
        raise ValueError("Machine memory budget leaves insufficient OS/worker reserve")
    if build + slots * package > budget:
        raise ValueError("Build plus shared corpus slots exceed the machine memory budget")
    if lean > package * 9 // 10:
        raise ValueError("Lean -M must leave at least 10% of the package limit for Python and other children")
    if threads > 8:
        raise ValueError("N1_ZSTD_THREADS must be between 1 and 8")
    return {"schema": 1, "machine_memory_mb": total_mb, "reserved_memory_mb": total_mb - budget,
            "memory_budget_mb": budget, "build_memory_mb": build, "package_memory_mb": package,
            "lean_memory_mb": lean, "corpus_slots": slots, "zstd_threads": threads,
            "configured_build_jobs": configured_jobs, "build_threads": build_threads,
            "build_process_concurrency_enforced": False,
            "build_concurrency_note": "LEAN_NUM_THREADS limits runtime threads; Lake subprocess count has only the aggregate memory cap.",
            "enforcement": "cgroup-v2-systemd-scope", "swap_max_bytes": 0, "oom_group": True}


def machine_memory_mb():
    for line in Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemTotal:"):
            return int(line.split()[1]) // 1024
    raise RuntimeError("Cannot determine machine memory")


def load_policy(path):
    value = json.loads(Path(path).read_text())
    checked = policy(value["machine_memory_mb"], {
        "N1_MEMORY_BUDGET_MB": value["memory_budget_mb"], "N1_CORPUS_SLOTS": value["corpus_slots"],
        "N1_BUILD_MEMORY_MB": value["build_memory_mb"], "N1_PACKAGE_MEMORY_MB": value["package_memory_mb"],
        "N1_LEAN_MEMORY_MB": value["lean_memory_mb"], "N1_ZSTD_THREADS": value["zstd_threads"],
        "N1_JOBS": value["configured_build_jobs"], "N1_BUILD_THREADS": value["build_threads"]})
    if value != checked:
        raise ValueError("Invalid resource policy")
    return value


@contextlib.contextmanager
def corpus_slot(directory, slots):
    """File locks are shared by the independent core and library coordinator processes."""
    if slots < 1:
        raise ValueError("Corpus slots must be positive")
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    while True:
        for index in range(slots):
            handle = (directory / f"{index}.lock").open("a")
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                handle.close()
                continue
            try:
                yield index
            finally:
                fcntl.flock(handle, fcntl.LOCK_UN)
                handle.close()
            return
        time.sleep(0.2)


def verify_scope(memory_mb, proc_cgroup=Path("/proc/self/cgroup"), cgroup_root=Path("/sys/fs/cgroup")):
    """Run *inside* the new scope, before starting any workload. No advisory fallback."""
    groups = [line[3:] for line in proc_cgroup.read_text().splitlines() if line.startswith("0::/")]
    if len(groups) != 1 or groups[0] == "/":
        raise RuntimeError("A dedicated cgroup-v2 scope is required")
    group = cgroup_root / groups[0].lstrip("/")
    expected = {"memory.max": str(memory_mb * MIB), "memory.swap.max": "0", "memory.oom.group": "1"}
    for name, value in expected.items():
        if (group / name).read_text().strip() != value:
            raise RuntimeError(f"Requested cgroup limit was not enforced: {name}")
    return str(group)


def scoped_command(command, memory_mb, label):
    if memory_mb <= 0:
        raise ValueError("Scope memory must be positive")
    if not shutil.which("systemd-run") or not Path("/sys/fs/cgroup/cgroup.controllers").is_file():
        raise RuntimeError("systemd and cgroup v2 are required to enforce the worker memory limits")
    run_id = os.environ.get("N1_RUN_ID", "manual")
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,23}", run_id):
        raise ValueError("Invalid N1_RUN_ID")
    label = re.sub(r"[^a-zA-Z0-9_-]", "-", label)
    unit = f"n1-{run_id}-{label}-{uuid.uuid4().hex[:12]}.scope"
    return ["systemd-run", "--scope", "--quiet", "--collect", "--expand-environment=no", f"--unit={unit}",
            "--property=MemoryAccounting=yes", f"--property=MemoryMax={memory_mb * MIB}",
            "--property=MemorySwapMax=0", "--property=OOMPolicy=kill", "--property=KillMode=control-group",
            "--", sys.executable, str(Path(__file__).resolve()), "exec-checked", "--memory-mb", str(memory_mb),
            "--", *command]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    plan = commands.add_parser("plan")
    plan.add_argument("--output", required=True, type=Path)
    for name in ("run", "exec-checked"):
        sub = commands.add_parser(name)
        sub.add_argument("--memory-mb", type=int, required=True)
        sub.add_argument("--label", default="build")
        sub.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.action == "plan":
        value = policy(machine_memory_mb())
        # Probe the actual kernel controls, not merely systemd's option parser.
        subprocess.run(scoped_command([sys.executable, "-c", "pass"], 128, "resource-probe"), check=True)
        args.output.mkdir(parents=True, exist_ok=True)
        (args.output / "resource-policy.json").write_text(json.dumps(value, indent=2) + "\n")
        for field in ("memory_budget_mb", "build_memory_mb", "package_memory_mb", "lean_memory_mb", "corpus_slots", "zstd_threads", "build_threads"):
            print(f"export N1_{field.upper()}={value[field]}")
    else:
        command = args.command[1:] if args.command[:1] == ["--"] else args.command
        if not command or args.memory_mb <= 0:
            parser.error("A command and positive memory limit are required")
        if args.action == "exec-checked":
            verify_scope(args.memory_mb)
            os.execvp(command[0], command)
        else:
            raise SystemExit(subprocess.run(scoped_command(command, args.memory_mb, args.label)).returncode)


if __name__ == "__main__":
    main()
