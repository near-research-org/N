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

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

from inventions.n.canonical.compiler import (
    ROOT, CompileError, CompilerUnavailable, compile_file, render_statement, proof_source,
)
from inventions.n.canonical.lean import LeanEmitError, LeanUnavailable


def symbol_name(value: str) -> str:
    is_name = (len(value) == 1 and value.isalpha()) or re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", value)
    if not is_name or value in {"ε", "τ"}:
        raise argparse.ArgumentTypeError("Use a variable letter or a word name; ε and τ are reserved.")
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
    for name in ("compile", "chat", "explain", "solve", "examples", "lean"):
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
        if name == "lean":
            command.add_argument("--then", type=symbol_name, action="append", default=[],
                                 help="A returned scope symbol; repeat for a tuple")
            command.add_argument("--shrink", type=symbol_name, action="append", default=[],
                                 help="A given input approached through shrinking positive steps")
            command.add_argument("--differentiate", type=symbol_name, action="append", default=[],
                                 help="A given input to differentiate; repeat in order for a joint derivative")
            command.add_argument("--integrate", type=symbol_name, action="append", default=[],
                                 help="A given input over which to integrate")
            command.add_argument("--ode-state", type=symbol_name, action="append", default=[],
                                 help="A given ODE state input; repeat in coordinate order")
            command.add_argument("--ode-slope", type=symbol_name, action="append", default=[],
                                 help="A given slope checked by an implicit ODE; repeat in coordinate order")
            command.add_argument("--ode-time", type=symbol_name, action="append", default=[],
                                 help="The given time input of a time-dependent ODE")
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
            command.add_argument("--save-imports", action="store_true", help="Save discovered package imports and their pins after kernel checking")
            command.add_argument("--check", action="store_true", help="Compile the emitted Lean with the pinned Lean and Mathlib")
    search = commands.add_parser("search", help="Search a marked N goal; typed searches support checkpoints")
    search.add_argument("source", type=Path)
    search.add_argument("--seconds", type=float, default=60)
    search.add_argument("--shortest", action="store_true", help="Exhaustively minimize typed N replay steps")
    bounds = search.add_mutually_exclusive_group()
    bounds.add_argument("--incumbent", type=Path, help="Checked replay steps or JSON search report to shorten")
    bounds.add_argument("--max-steps", type=int, help="Search through this length without an incumbent")
    search.add_argument("--rule", action="append", default=[], help="Enable a global rule in shortest search")
    search.add_argument("--exclude", action="append", default=[], help="Forbid a declaration and its dependents")
    search.add_argument("--occurrences", type=int, default=None, help="Enable numbered rewrites through this occurrence index")
    search.add_argument("--checkpoint", type=Path)
    search.add_argument("--project", type=Path, default=ROOT)
    search.add_argument("--module", action="append", default=[])
    search.add_argument("--bend")
    search.add_argument("--save-imports", action="store_true", help="Save discovered imports after successful replay")
    search.add_argument("-o", "--output", type=Path, help="Write the verified proof when found")
    shared = commands.add_parser("compress", help="Find a minimum shared proof for native N equality goals")
    shared.add_argument("source", type=Path)
    shared.add_argument("--seconds", type=float, default=60)
    shared.add_argument("--bend")
    shared.add_argument("-o", "--output", type=Path, help="Write the kernel-checked Lean certificate")
    importer = commands.add_parser("from-lean", help="Translate a supported Lean statement into N")
    importer.add_argument("declaration", help="Exact Lean declaration name")
    importer.add_argument("--goal", action="store_true", help="Mark the output statement for proof search with ≅?")
    importer.add_argument("--source", type=Path, help="Lean source defining the declaration (default: Mathlib)")
    importer.add_argument("--bend", help="Bend 2 executable (or set FTN_BEND)")
    importer.add_argument("-o", "--output", type=Path, help="Write the conjecture to this path")
    library = commands.add_parser("lean-library", help="Build the catalog of supported Mathlib lemmas")
    library.add_argument("-o", "--output", type=Path, required=True, help="Path to a .n-lean-catalog file")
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
    if "typed_scope" in ir:
        raise ValueError("Use lean or search to interpret a typed N statement.")
    import sympy as sp
    from inventions.n.canonical.math import solve_scope, translate_scope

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


def transpile_lean(args):
    from inventions.n.canonical.lean import DOMAINS

    domains = {}
    for key in domain_names:
        for name in getattr(args, key):
            domains.setdefault(name, []).append(key)
    bindings = dict(args.bind)
    if len(args.bind) != len(bindings):
        raise ValueError("Duplicate binding.")
    from inventions.n.canonical.packages import package_build
    source = Path(args.source).resolve()
    original = source.read_bytes()
    with package_build(source, bend=args.bend,
                       discover_proofs=proof_source(source, original)) as build:
        return checked_lean_request(args, source, original, build, bindings, domains)


def checked_lean_request(args, source, original, build, bindings, domains):
    from inventions.n.canonical.lean import LINKED_AMOUNTS_HEADER, check_lean, _emit_resolved
    from inventions.n.canonical.packages import save_imports
    text = _emit_resolved(
        build.source, reading=args.interpretation, namespace=args.namespace,
        inputs=args.input, results=args.then, bindings=bindings, domains=domains,
        shrink=args.shrink, differentiate=args.differentiate, integrate=args.integrate,
        ode_state=args.ode_state, ode_slope=args.ode_slope, ode_time=args.ode_time,
        scope=args.scope, bend=args.bend,
    )
    conjecture = proof_source(source, original)
    scoped = any(Path(str(source) + suffix).is_file() for suffix in (".scope", ".order"))
    prove = conjecture or scoped or text.startswith(LINKED_AMOUNTS_HEADER)
    if not (args.check or prove or args.save_imports):
        write_text(build.annotate(text), args.output)
        return 0
    accepted, messages = check_lean(text, root=ROOT)
    if accepted:
        if args.save_imports:
            save_imports(source, original, build, build.used(text, replay_log=messages))
        write_text(build.annotate(text, replay_log=messages), args.output)
    elif not prove and not args.save_imports:
        write_text(text, args.output)
    if not accepted and conjecture and "no checked application" in messages:
        from inventions.n.canonical.lean import typed_scope
        from inventions.n.canonical.proof_search import search
        if typed_scope(build.source):
            with tempfile.TemporaryDirectory() as directory:
                certificate = Path(directory) / "Found.lean"
                report = search(source, output=certificate, bend=args.bend, namespace=args.namespace, save=args.save_imports)
                if report["status"] == "proved":
                    write_text(certificate.read_text(), args.output)
                    return 0
                print(json.dumps(report, ensure_ascii=False), file=sys.stderr)
                return 1
    if messages:
        print(messages, file=sys.stderr)
    print("Lean accepted the emitted file." if accepted else "Lean rejected the emitted file.", file=sys.stderr)
    return 0 if accepted else 1


def native_options(args):
    from inventions.n.canonical.lean import DOMAINS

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


def write_lean_import(text, metadata, output):
    if metadata is not None:
        raise ValueError("Forbidden .scope/.order sidecar metadata; .n alone must carry the statement.")
    if output is not None and output.name.endswith(".conjecture.n"):
        raise ValueError(f"Forbidden output suffix (.conjecture.n): {output}. Use .n with ≅? instead.")
    write_text(text, output)


def main(argv=None) -> int:
    args = parser().parse_args(argv)
    try:
        source = getattr(args, "source", None)
        if source is not None and args.output is not None and source.resolve() == args.output.resolve():
            raise ValueError("The output path must differ from the source path.")
        if args.command == "chat":
            from inventions.n.canonical.chat import render_file
            write_text(render_file(source, bend=args.bend), args.output)
            return 0
        if args.command == "search":
            if args.shortest:
                from inventions.n.canonical.shortest_search import shortest_search

                if args.checkpoint is not None or args.save_imports:
                    raise ValueError("Shortest search uses fixed imports and starts without a checkpoint.")
                report = shortest_search(
                    source, seconds=args.seconds, modules=args.module, rules=args.rule,
                    exclude=args.exclude, occurrences=args.occurrences or 0,
                    incumbent=args.incumbent, max_steps=args.max_steps,
                    project=args.project, bend=args.bend, output=args.output,
                )
            else:
                from inventions.n.canonical.proof_search import search

                if (args.incumbent is not None or args.max_steps is not None or args.rule
                        or args.exclude or args.occurrences is not None):
                    raise ValueError("Incumbents, step bounds, rules, exclusions and occurrence bounds require --shortest.")
                report = search(source, seconds=args.seconds, checkpoint=args.checkpoint, project=args.project,
                                modules=args.module, bend=args.bend, output=args.output, save=args.save_imports)
            print(json.dumps(report, indent=2, ensure_ascii=False))
            return 0 if report["status"] == "proved" else 1
        if args.command == "compress":
            from inventions.n.canonical.shared_proof import compress
            report, certificate = compress(source, seconds=args.seconds, bend=args.bend)
            if certificate is not None and args.output is not None:
                write_text(certificate, args.output)
            print(json.dumps(report, indent=2, ensure_ascii=False))
            return 0 if report["status"] == "optimal" else 1
        if args.command == "from-lean":
            from inventions.n.canonical.lean import lean_to_n
            if args.output is not None and args.output.name.endswith(".conjecture.n"):
                raise ValueError(f"Forbidden output suffix (.conjecture.n): {args.output}. Use .n with --goal / ≅? instead.")
            text, reading = lean_to_n(args.declaration, source=source, bend=args.bend, conjecture=args.goal)
            write_text(text, args.output)
            print(f"N interpretation: {reading}", file=sys.stderr)
            return 0
        if args.command == "lean-library":
            from inventions.n.canonical.lean import scan_mathlib_with_origins
            from inventions.n.canonical.typed_library import build_index
            with tempfile.TemporaryDirectory(prefix="n-typed-library-") as temp:
                records = Path(temp) / "rules.tsv"
                rows, _, _, origin = scan_mathlib_with_origins(typed_records=records)
                registered = build_index(args.output, records, rows, origin)
            write_text("\n".join(rows) + "\n", args.output)
            print(f"Genuine pure-N Mathlib statements extracted (zero sidecars): {len(rows):,}/{origin.total:,} "
                  f"({len(rows) / origin.total:.6%}).", file=sys.stderr)
            return 0
        if args.command == "examples":
            from inventions.n.canonical.examples import verify_examples
            report = verify_examples(ROOT, bend=args.bend)
            code = 0 if report.get("status") in {"passed", "verified"} else 1
        else:
            if args.command == "lean":
                return transpile_lean(args)
            ir = compile_file(args.source, bend=args.bend)
            if args.command == "compile":
                report, code = ir, 0
            else:
                report, code = inspect_math(args, ir)
        write_json(report, args.output)
        return code
    except LeanEmitError as exc:
        print(str(exc), file=sys.stderr)
        return 1 if args.command in {"from-lean", "lean-library"} else 2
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
        print("The mathematics commands require SymPy. Run nix develop from the repository root.", file=sys.stderr)
        return 2
    except (ValueError, OSError) as exc:
        print(str(exc), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
