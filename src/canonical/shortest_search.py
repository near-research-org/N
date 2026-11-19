"""Shortest checked scripts in the fixed typed N replay language."""

import json
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile

from .compiler import ROOT, proof_source
from .lean import LeanEmitError, _emit_resolved, lean_environment, namespace_for, typed_scope
from .packages import package_build
from .typed_library import scope_fields


def lean_strings(values):
    # Lean supports literal Unicode and the escapes for quotes and backslashes.
    return "#[" + ", ".join(json.dumps(s, ensure_ascii=False) for s in values) + "]"


def incumbent_steps(path):
    if path is None:
        return None
    data = json.loads(Path(path).read_text())
    if isinstance(data, dict):
        data = data.get("steps")
    if not isinstance(data, list) or any(
        not isinstance(op, str) or not op.isprintable() for op in data
    ):
        raise ValueError("An incumbent must be a JSON array of N replay steps or a search report with steps.")
    return data


def shortest_search(
    source,
    *,
    seconds,
    modules=(),
    rules=(),
    exclude=(),
    occurrences=0,
    incumbent=None,
    max_steps=None,
    project=ROOT,
    bend=None,
    output=None,
    namespace=None,
):
    if not math.isfinite(seconds) or seconds <= 0:
        raise ValueError("Search time must be positive and finite.")
    if occurrences < 0 or (max_steps is not None and max_steps < 0):
        raise ValueError("Occurrence and step bounds must be nonnegative.")
    if (incumbent is None) == (max_steps is None):
        raise ValueError("Choose an incumbent or a maximum step count for shortest search.")
    if any(
        not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*", module)
        for module in modules
    ):
        raise ValueError("Invalid module name.")
    if any(not re.fullmatch(r"[\w']+(\.[\w']+)*", name) for name in (*rules, *exclude)):
        raise ValueError("Use qualified declaration names for shortest-search rules and exclusions.")

    source, project = Path(source).resolve(), Path(project).resolve()
    if output and Path(output).resolve() in {source, source.with_suffix(source.suffix + ".scope").resolve()}:
        raise ValueError("The certificate output must differ from the source and its scope metadata.")
    if incumbent and output and Path(incumbent).resolve() == Path(output).resolve():
        raise ValueError("The certificate output must differ from the incumbent.")
    steps = incumbent_steps(incumbent)
    with package_build(source, bend=bend) as build:
        entry = build.source
        if not typed_scope(entry) or not proof_source(entry):
            raise ValueError("Shortest search requires a marked typed N goal from from-lean.")
        origin = scope_fields(Path(str(entry) + ".scope"))[0]
        if not origin or not origin.isprintable():
            raise ValueError("Invalid typed goal origin.")
        ns = "NCanonical." + namespace if namespace else namespace_for(entry)
        emitted = _emit_resolved(
            entry, namespace=ns.removeprefix("NCanonical."), bend=bend,
            _search=False, _statement_only=True,
        )
        support = "\n".join(
            (ROOT / "src/lean" / name).read_text()
            for name in ("ReplaySearchSteps.lean", "ShortestSearch.lean")
        )
        # Fix all imports before inspecting any candidate. Neither package nor
        # catalog discovery participates in this search.
        base = "".join(f"import {m}\n" for m in modules) + emitted + "\n" + support
        excluded = list(dict.fromkeys((origin, *exclude)))
        invocation = f"`{ns} {lean_strings(rules)} {lean_strings(excluded)} {occurrences}"
        command = (
            "\nset_option maxHeartbeats 0\n"
            "set_option synthInstance.maxHeartbeats 0\n"
            "set_option Elab.async false\n"
            "run_cmd Lean.Elab.Command.liftTermElabM <| NSearchReplay."
        )
        start = (
            command + f"shortest {invocation} {max_steps or 0} "
            + ("none" if steps is None else f"(some {lean_strings(steps)})")
            + "\n"
        )
        lean, paths = lean_environment(project)
        paths = [*filter(None, os.environ.get("LEAN_PATH", "").split(os.pathsep)), *map(str, paths)]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
        with tempfile.TemporaryDirectory(prefix="n-shortest-replay-") as temp:
            driver = Path(temp) / "Shortest.lean"
            driver.write_text(base + start)
            log_path = Path(temp) / "replay.log"
            interruption = None
            returncode = 0
            with log_path.open("w") as replay_log:
                try:
                    returncode = subprocess.run(
                        [lean, driver], cwd=project, env=env, check=False,
                        stdout=replay_log, stderr=subprocess.STDOUT, timeout=seconds,
                    ).returncode
                except subprocess.TimeoutExpired:
                    interruption = "Shortest search timed out."
                except KeyboardInterrupt:
                    interruption = "Shortest search was interrupted."
            lines = log_path.read_text(errors="replace").replace(str(driver), "Shortest.lean").splitlines()

        interrupted = interruption is not None or returncode != 0
        events = {}
        messages = []
        for line in lines:
            if line.startswith("NSHORTEST "):
                try:
                    events.update(json.loads(line.removeprefix("NSHORTEST ")))
                except json.JSONDecodeError:
                    if not interrupted:
                        raise
            else:
                messages.append(line)
        diagnostic = interruption or "\n".join(messages).strip()[-1600:]
        if interrupted and "started" not in events and interruption is None:
            raise LeanEmitError(diagnostic or "Shortest search could not start.")
        if not interrupted and "minimal" not in events and "done" not in events:
            raise LeanEmitError("Incomplete shortest-search replay.")
        best = events.get("minimal", events.get("incumbent"))
        minimal = best is not None and not interrupted
        report = {
            "status": "proved" if best is not None else "unresolved",
            "optimality": ("minimal" if minimal else "best-known") if best is not None else "unresolved",
            "exhausted_through": events.get("exhausted"),
            "modules": list(modules),
            "imports": build.closure(build.direct),
            "rules": list(rules),
            "occurrence_limit": occurrences,
            "excluded_declarations": excluded,
        }
        if best is not None:
            report.update(steps=best, step_count=len(best))
            if output:
                from n import write_text

                certificate = (
                    base + command + f"checkShortest {invocation} {lean_strings(best)}\n"
                    f"#print axioms {ns}.Scope1.by_search\n"
                )
                write_text(build.annotate(certificate, best), output)
        if interrupted:
            report["diagnostic"] = diagnostic or "Shortest search was interrupted."
        return report
