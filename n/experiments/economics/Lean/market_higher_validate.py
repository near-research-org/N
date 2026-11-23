#!/usr/bin/env python3
"""Replay higher-premise checks in the unchanged legacy source kernel.

Optionally compare a MarketHigherOrderReplay JSON-lines output file. Counters
cover three named accepted-branch source events, not total instructions/time.
"""
import argparse
import inspect
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[4]
SOURCE = ROOT / "n/experiments/legacy-checker/N/src/lang"
sys.path[:0] = [str(SOURCE), str(SOURCE / "tactics")]
import kernel  # noqa: E402
from n import World  # noqa: E402


def source_results():
    world = World(quiet=True)
    world.load("logic")
    rules = dict(world.rules)
    p, q, r, s = [("A", x) for x in ("P", "Q", "R", "S")]
    pq = kernel.app("or", [p, q])
    imp = lambda a, b: kernel.app("imp", [a, b])

    def bank(name, hypotheses, rule_name):
        certificate = [("proved", rule_name, {"A": p, "B": q}, ["h1"])]
        dependencies = kernel.check_theorem(name, hypotheses, pq, certificate, rules)
        rules[name] = kernel.Rule(name, hypotheses, pq, "theorem",
                                  proof=certificate, uses=dependencies)

    bank("case.left", [p], "or.l")
    bank("case.right", [q], "or.r")
    bank("case.extra", [p, r], "or.l")
    bank("case.two_extra", [p, r, s], "or.l")

    def ded(name, hyps, a, b, reference):
        return name, hyps, imp(a, b), [("result", "ded", {"A": a, "B": b}, [reference])]

    cases = [
        ded("ded", [], p, pq, "case.left"),
        ded("ded_extra", [r], p, pq, ("case.extra", ["h1"])),
        ("or_elim", [pq], pq, [("result", "or.elim", {"A": p, "B": q, "C": pq},
                                  ["h1", "case.left", "case.right"])]),
        ded("missing_extra", [r], p, pq, "case.extra"),
        ded("unknown_extra", [r], p, pq, ("case.extra", ["missing"])),
        ded("wrong_hypothesis", [], p, pq, "case.right"),
        ded("wrong_conclusion", [], p, p, "case.left"),
        ded("unknown_receipt", [], p, pq, "missing"),
        ded("wrong_extra_order", [r, s], p, pq, ("case.two_extra", ["h2", "h1"])),
        ded("fresh_rule_receipt", [], p, pq, "all.intro"),
    ]
    event_text = {
        "t = rules.get(tname)": "theorem_gets",
        "extra_lines.append(lines[e])": "extra_validation_reads",
        "if t.hyps != want_h or t.concl != want_c:": "statement_pair_comparisons",
    }
    lines, first = inspect.getsourcelines(kernel.check_theorem)
    locations = {}
    for text, field in event_text.items():
        matched = [first + i for i, line in enumerate(lines) if line.strip() == text]
        if len(matched) != 1:
            raise AssertionError(f"source event must occur exactly once: {text!r}, got {matched}")
        locations[matched[0]] = field

    rows = []
    previous_trace = sys.gettrace()
    for name, hypotheses, conclusion, certificate in cases:
        counts = {field: 0 for field in event_text.values()}

        def trace(frame, event, arg):
            if (frame.f_code is kernel.check_theorem.__code__ and event == "line"
                    and frame.f_lineno in locations):
                counts[locations[frame.f_lineno]] += 1
            return trace

        try:
            sys.settrace(trace)
            kernel.check_theorem(name, hypotheses, conclusion, certificate, rules)
            accepted = True
        except kernel.Rejected:
            accepted = False
        finally:
            sys.settrace(previous_trace)
        rows.append({"id": name, "accepted": accepted,
                     **{field: value if accepted else None for field, value in counts.items()}})
    return {
        "source": "Unmodified kernel.check_theorem and actual logic.n rules; four receipts checked before use.",
        "source_event_lines": locations,
        "rows": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-jsonl", type=Path)
    args = parser.parse_args()
    result = source_results()
    if args.lean_jsonl:
        lean_rows = [json.loads(line) for line in args.lean_jsonl.read_text().splitlines()
                     if line.startswith("{")]
        if len(lean_rows) != len(result["rows"]):
            raise AssertionError(f"Expected {len(result['rows'])} Lean rows, got {len(lean_rows)}")
        comparisons = 0
        for source, lean in zip(result["rows"], lean_rows):
            for field, value in source.items():
                if lean.get(field) != value:
                    raise AssertionError(f"{source['id']} {field}: source={value!r}, Lean={lean.get(field)!r}")
                if source["accepted"] and field not in ("id", "accepted"):
                    comparisons += 1
        result["validation"] = {
            "status": "passed", "acceptance_matches": len(lean_rows),
            "accepted_source_counter_matches": comparisons,
            "freshness_control_scope": "Only freshness rejection metadata is modeled; all.intro context syntax remains unsupported.",
        }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
