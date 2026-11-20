#!/usr/bin/env python3
"""Compile N and inspect its declared ordinary mathematics."""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import re
import sys
import tempfile

from src.canonical.compiler import (
    ROOT, CompileError, CompilerUnavailable, compile_file, render_statement,
)
from src.canonical.lean import LeanUnavailable
from src.program.project import ARTIFACTS
from src.program.targets import TARGET_NAMES


def symbol_name(value: str) -> str:
    if len(value) != 1 or not value.isalpha() or value in {"ε", "τ"}:
        raise argparse.ArgumentTypeError("Use one variable letter; ε and τ are reserved.")
    return value


def parse_binding(value: str):
    """Parse ordinary numerical metadata without evaluating Python or SymPy text."""
    if value.count("=") != 1:
        raise argparse.ArgumentTypeError("A binding must have the form B=2 or h=1/2.")
    name, number = value.split("=")
    name = symbol_name(name)
    if number in {"e", "pi"}:
        return name, number
    if not re.fullmatch(r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?(?:/[+-]?\d+)?", number):
        raise argparse.ArgumentTypeError("Bindings accept exact numbers, fractions, e, or pi.")
    try:
        if "/" in number:
            numerator, denominator = number.split("/")
            parsed = Fraction(numerator) / int(denominator)
        else:
            parsed = Fraction(number)
    except (ValueError, ZeroDivisionError) as exc:
        raise argparse.ArgumentTypeError("Invalid numeric binding or zero denominator.") from exc
    return name, parsed


def parser() -> argparse.ArgumentParser:
    result = argparse.ArgumentParser(description=__doc__)
    commands = result.add_subparsers(dest="command", required=True)
    for name in ("compile", "explain", "solve", "examples", "lean", "native", "program", "build", "project", "cli"):
        command = commands.add_parser(name)
        if name not in {"examples", "cli"}:
            command.add_argument("source", type=Path)
        if name in {"compile", "explain", "solve", "lean", "examples"}:
            frontend = command.add_mutually_exclusive_group()
            frontend.add_argument("--bend", help="Bend 2 executable (or set FTN_BEND)")
            if name != "examples":
                frontend.add_argument("--compiler", type=Path, help="Use a built N compiler for syntax and IR")
        command.add_argument("-o", "--output", type=Path, required=name in {"native", "program", "build", "project", "cli"},
                             help="Publish output atomically at this path")
        if name in {"explain", "solve", "lean", "native"}:
            command.add_argument("--interpretation", choices=("real", "amount", "circle"), default="real")
            if name != "native":
                command.add_argument("--input", type=symbol_name, action="append", default=[], help="An independent symbolic input; repeat for several")
            command.add_argument("--bind", type=parse_binding, action="append", default=[], help="Assign ordinary numerical input, e.g. B=2")
            command.add_argument("--scope", type=int, help="Select a scope by its one-based index")
            for assumption in ("positive", "nonnegative", "negative", "nonpositive", "nonzero"):
                command.add_argument("--" + assumption, type=symbol_name, action="append", default=[])
        if name in {"lean", "native"}:
            command.add_argument("--natural", type=symbol_name, action="append", default=[], help="Ordinary-math domain: this symbol is a whole number")
            command.add_argument("--prime", type=symbol_name, action="append", default=[], help="Ordinary-math domain: this symbol is a prime number")
        if name in {"native", "program", "build"}:
            command.add_argument("--cc", help="C compiler for the host (defaults to CC or cc)")
            command.add_argument("--compiler", type=Path, help="Use a built N compiler instead of the bootstrap interpreter")
        if name == "build":
            command.add_argument("--target", choices=TARGET_NAMES, required=True,
                                 help="Native CPU and platform, or web")
            command.add_argument("--kind", choices=("cli", "app", "hypertui"), required=True,
                                 help="Executable kind")
        if name in {"project", "cli"}:
            command.add_argument("--cc", help="C compiler for the host (defaults to CC or cc)")
        if name == "project":
            command.add_argument("--only", action="append", choices=(*ARTIFACTS, "cloud"),
                                 help="Build selected outputs on this runner (repeatable)")
        if name == "lean":
            command.add_argument("--namespace", help="Lean namespace (default: NCanonical.<source name>)")
            command.add_argument("--check", action="store_true", help="Compile the emitted Lean with the pinned Lean and Mathlib")
    return result


def _names(scope):
    return {
        term[key]
        for statement in scope["statements"]
        for side in (statement["lhs"], statement.get("rhs") or [])
        for term in side
        for key in ("base", "amount")
        if term[key] not in {"ε", "τ"}
    }


def _metadata(args, names, sp):
    inputs = {}
    for name in args.input:
        if name in inputs:
            raise ValueError(f"Duplicate input: {name}")
        inputs[name] = None
    for name, value in args.bind:
        if name in inputs:
            raise ValueError(f"Duplicate or conflicting input: {name}")
        inputs[name] = (
            sp.E if value == "e" else sp.pi if value == "pi"
            else sp.Rational(value.numerator, value.denominator)
        )
    assumptions = {}
    for key in ("positive", "nonnegative", "negative", "nonpositive", "nonzero"):
        for name in getattr(args, key):
            assumptions.setdefault(name, {})[key] = True
    unknown = (inputs.keys() | assumptions.keys()) - names
    if unknown:
        raise ValueError("Metadata names not found in the selected scopes: " + ", ".join(sorted(unknown)))
    return inputs, assumptions


def _model_report(scope, model, bindings=None):
    for name, value in (bindings or {}).items():
        if value is None:
            continue
        symbol = model.symbols[name]
        for predicate in ("positive", "nonnegative", "negative", "nonpositive", "nonzero", "real"):
            if getattr(symbol, "is_" + predicate) is True and getattr(value, "is_" + predicate) is not True:
                raise ValueError(f"Binding {name}={value} violates its {predicate} domain.")
    substitutions = {
        model.symbols[name]: value
        for name, value in (bindings or {}).items()
        if value is not None
    }
    equations = iter(model.equations)
    observations = iter(model.observations)
    rows = []
    for statement in scope["statements"]:
        row = {"line": statement["line"], "statement": render_statement(statement)}
        if statement.get("rhs") is None:
            row["value"] = str(next(observations).subs(substitutions, simultaneous=True))
        else:
            row["residual_equals_zero"] = str(next(equations).subs(substitutions, simultaneous=True))
        rows.append(row)
    return {
        "symbols": {name: {key: val for key, val in symbol.assumptions0.items() if val is True}
                    for name, symbol in model.symbols.items()},
        "statements": rows,
    }


def _serialize(value):
    if isinstance(value, dict):
        return {str(key): _serialize(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [_serialize(item) for item in value]
    if value is None or isinstance(value, (str, int, float, bool)):
        return value
    return str(value)


def inspect_math(args, ir):
    import sympy as sp
    from src.canonical.math import solve_scope, translate_scope

    selected = list(enumerate(ir["scopes"], start=1))
    if args.scope is not None:
        if not 1 <= args.scope <= len(selected):
            raise ValueError(f"Scope index must be between 1 and {len(selected)}.")
        selected = [selected[args.scope - 1]]
    names = set().union(*(_names(scope) for _, scope in selected))
    inputs, assumptions = _metadata(args, names, sp)
    results = []
    exit_code = 0
    for number, scope in selected:
        local_names = _names(scope)
        local_inputs = {name: val for name, val in inputs.items() if name in local_names}
        local_assumptions = {name: val for name, val in assumptions.items() if name in local_names}
        if args.command == "explain":
            model = translate_scope(scope, interpretation=args.interpretation, assumptions=local_assumptions)
            report = _model_report(scope, model, local_inputs)
            report["status"] = "translated"
        else:
            solved = solve_scope(scope, inputs=local_inputs, assumptions=local_assumptions, interpretation=args.interpretation)
            report = _model_report(scope, solved.model)
            report.update({
                "status": solved.status,
                "solutions": _serialize(solved.solutions),
                "residuals": _serialize(solved.residuals),
                "conditions": _serialize(solved.conditions),
                "diagnostics": list(solved.diagnostics),
            })
            if solved.status not in {"solved", "multiple"}:
                exit_code = 1
        report["scope"] = number
        report["inputs"] = _serialize(local_inputs)
        results.append(report)
    return {
        "interpretation": args.interpretation,
        "units": {"reference_whole": 1, "radians_per_whole": "2*pi"},
        "scopes": results,
    }, exit_code


def output_metadata(args, domain_names):
    domains = {}
    for key in domain_names:
        for name in getattr(args, key):
            domains.setdefault(name, []).append(key)
    bindings = dict(args.bind)
    if len(args.bind) != len(bindings):
        raise ValueError("Duplicate binding.")
    return domains, bindings


def transpile_lean(args, ir=None):
    """Run the Bend Lean emitter and optionally check its output."""
    from src.canonical.lean import DOMAINS, check_lean, emit_lean, emit_source, namespace_for

    domains, bindings = output_metadata(args, DOMAINS)
    options = dict(reading=args.interpretation, inputs=args.input, bindings=bindings,
                   domains=domains, scope=args.scope, bend=args.bend)
    if ir is None:
        text = emit_source(args.source, namespace=args.namespace, **options)
    else:
        text = emit_lean(ir, namespace=args.namespace or namespace_for(args.source),
                         source_name=args.source.name, **options)
    write_text(text, args.output)
    if not args.check:
        return 0
    accepted, messages = check_lean(text, root=ROOT)
    if messages:
        print(messages, file=sys.stderr)
    print("Lean accepted the emitted file." if accepted else "Lean rejected the emitted file.", file=sys.stderr)
    return 0 if accepted else 1


def native_options(args):
    from src.canonical.lean import DOMAINS

    domains, bindings = output_metadata(args, DOMAINS)
    options = [args.interpretation]
    if args.scope is not None:
        options += ["--scope", str(args.scope)]
    for name, value in bindings.items():
        if not isinstance(value, str):
            try:
                number = float(value)
            except OverflowError as exc:
                raise ValueError("Fixed binding is outside the binary64 range.") from exc
            if not math.isfinite(number) or (number == 0 and value):
                raise ValueError("Fixed binding is outside the binary64 range.")
            value = number.hex()
        options += ["--bind", f"{name}={value}"]
    for name, tests in domains.items():
        for test in tests:
            options += ["--" + test, name]
    return options


def write_json(value, output: Path | None):
    write_text(json.dumps(value, indent=2, ensure_ascii=False, allow_nan=False) + "\n", output)


def write_text(text: str, output: Path | None):
    if output is None:
        sys.stdout.write(text)
        return
    output = output.resolve()
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=output.parent, prefix=".n-output-", delete=False) as handle:
            temporary = Path(handle.name)
            handle.write(text)
        os.replace(temporary, output)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def main(argv=None) -> int:
    args = parser().parse_args(argv)
    try:
        if hasattr(args, "source") and args.output is not None and args.source.resolve() == args.output.resolve():
            raise ValueError("The output path must differ from the N source path.")
        if args.command == "cli":
            from src.program.standalone import build_cli

            build_cli(args.output, cc=args.cc)
            return 0
        if args.command == "build":
            from src.program.targets import build_target

            build_target(args.source, args.output, target_name=args.target, kind=args.kind,
                         compiler=args.compiler, cc=args.cc)
            return 0
        if args.command == "project":
            from src.program.project import build_project

            build_project(args.source, args.output, only=args.only, cc=args.cc)
            return 0
        if args.command in {"native", "program"}:
            from src.program.seed import build_program

            options = native_options(args) if args.command == "native" else ()
            build_program(args.source, args.output, options=options, cc=args.cc, compiler=args.compiler)
            return 0
        if args.command == "examples":
            from src.canonical.examples import verify_examples
            report = verify_examples(ROOT, bend=args.bend)
            code = 0 if report.get("status") in {"passed", "verified"} else 1
        else:
            if args.command == "lean" and args.compiler is None:
                return transpile_lean(args)
            if args.compiler is None:
                ir = compile_file(args.source, bend=args.bend)
            else:
                from src.program.seed import compile_ir
                ir = compile_ir(args.source, compiler=args.compiler)
            if args.command == "lean":
                return transpile_lean(args, ir)
            if args.command == "compile":
                report, code = ir, 0
            else:
                report, code = inspect_math(args, ir)
        write_json(report, args.output)
        return code
    except CompileError as exc:
        print(f"N source rejected: {exc}", file=sys.stderr)
        return 1
    except CompilerUnavailable as exc:
        print(str(exc), file=sys.stderr)
        return 2
    except LeanUnavailable as exc:
        print(str(exc), file=sys.stderr)
        return 2
    except ModuleNotFoundError as exc:
        if exc.name != "sympy":
            raise
        print("The mathematics commands require SymPy: python3 -m pip install -r requirements-canonical.txt", file=sys.stderr)
        return 2
    except (ValueError, OSError) as exc:
        print(str(exc), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
