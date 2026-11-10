"""Run a TPTP prover for Lean-auto and print the input facts its refutation used.

Lean-auto (v4.34.1) sends a THF problem on standard input, calls the prover with fixed
arguments and parses the prover's output with its own TPTP parser, keeping as the unsat core
the input formulas named `fact<N>`. That parser rejects the output of E 3.2.5 (comment lines
start with `#`, and no proof is printed without `--proof-object`) and of Vampire 5.1.0 (input
formulas are renamed `f1, f2, …` and keep their names only in `file(…)` annotations).

This adapter runs the prover with its proof output on, finds the input facts the refutation
used (`file('…', factN)` annotations, or E's preserved names), and prints a success line that
Lean-auto recognizes followed by exactly those facts, copied from the query in Lean-auto's own
syntax. Nothing it prints is trusted: Duper rebuilds a proof from those premises in Lean, and
Lean's kernel checks it.

Usage (as the prover path given to Lean-auto): tptp_adapter.py e|vampire PROVER [ARGUMENTS...]
Each call is appended as one JSON line to $N1_HAMMER_LOG when it is set.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time

FACT = re.compile(r"^thf\((fact\d+)\s*,\s*(axiom|conjecture|negated_conjecture)\b")
SOURCE = re.compile(r"file\(\s*'[^']*'\s*,\s*'?(fact\d+)'?\s*\)")
E_NAMED = re.compile(r"^thf\((fact\d+)\s*,", re.M)
STATUS = re.compile(r"SZS status (\w+)")
MARKERS = {"e": "Proof found!", "vampire": "Refutation found. Thanks to Tanya!"}


def command(kind: str, prover: str, arguments: list[str]) -> list[str]:
    if kind == "e":
        limit = next((a.split("=", 1)[1] for a in arguments if a.startswith("--cpu-limit=")), "10")
        return [prover, "--tstp-format", "--proof-object", "-s", f"--cpu-limit={limit}"]
    limit = arguments[arguments.index("--time_limit") + 1] if "--time_limit" in arguments else "10"
    return [prover, "--mode", "casc", "--time_limit", limit, "--proof", "tptp"]


def used_facts(kind: str, output: str) -> list[str]:
    names = set(SOURCE.findall(output))
    if kind == "e":
        names |= set(E_NAMED.findall(output))
    return sorted(names, key=lambda name: int(name[4:]))


def main() -> int:
    if len(sys.argv) < 3 or sys.argv[1] not in MARKERS:
        print("usage: tptp_adapter.py e|vampire PROVER [ARGUMENTS...]", file=sys.stderr)
        return 2
    kind, prover, arguments = sys.argv[1], sys.argv[2], sys.argv[3:]
    query = sys.stdin.read()
    facts = {}
    for line in query.splitlines():
        match = FACT.match(line.strip())
        if match:
            facts[match.group(1)] = line.strip()
    started = time.monotonic()
    result = subprocess.run(command(kind, prover, arguments), input=query, capture_output=True, text=True)
    statuses = STATUS.findall(result.stdout)
    status = statuses[0] if statuses else "Unknown"
    proved = status in ("Unsatisfiable", "Theorem", "ContradictoryAxioms")
    used = [name for name in used_facts(kind, result.stdout) if name in facts] if proved else []
    print(f"% SZS status {status}")
    if proved:
        print(f"% {MARKERS[kind]}")
        for name in used:
            print(facts[name])
    log = os.environ.get("N1_HAMMER_LOG")
    if log:
        with open(log, "a", encoding="utf-8") as stream:
            stream.write(json.dumps({"prover": kind, "binary": prover, "status": status, "facts": len(facts),
                                     "used": used, "exit_code": result.returncode,
                                     "seconds": round(time.monotonic() - started, 3), "time": time.time()}) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
