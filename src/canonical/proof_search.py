"""Compatibility API for the native Bend proof-search command."""

import json
import subprocess

from .compiler import ROOT
from .lean import LeanEmitError


def search(
    source,
    *,
    seconds=60,
    checkpoint=None,
    project=ROOT,
    modules=(),
    bend=None,
    output=None,
    namespace=None,
    save=False,
):
    args = [str(ROOT / "n"), "search", str(source), "--seconds", str(seconds), "--project", str(project)]
    for name, value in (("--checkpoint", checkpoint), ("--bend", bend), ("--output", output), ("--namespace", namespace)):
        if value is not None:
            args.extend([name, str(value)])
    for module in modules:
        args.extend(["--module", module])
    if save:
        args.append("--save-imports")
    result = subprocess.run(args, text=True, capture_output=True, check=False)
    if result.returncode in (0, 1):
        try:
            return json.loads(result.stdout)
        except ValueError as exc:
            raise LeanEmitError(result.stderr.strip() or "Bend returned an invalid search report.") from exc
    raise LeanEmitError(result.stderr.strip() or "Unable to run the native Bend proof-search runtime.")
