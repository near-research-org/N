"""Link the C emitted by N into a host-native executable."""
from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from .compiler import CompilerUnavailable


def find_cc(cc=None):
    cc = cc or os.environ.get("CC") or "cc"
    executable = shutil.which(cc)
    if not executable:
        raise CompilerUnavailable(f"C compiler not found: {cc}. Set CC or pass --cc.")
    return executable


def build_native(text, output, *, cc=None, include=None, compiler_flags=()):
    """Build to a temporary path and replace the destination only on success."""
    executable = find_cc(cc)
    output = Path(output).absolute()
    try:
        with tempfile.TemporaryDirectory(prefix=".n-native-", dir=output.parent) as staging:
            target = Path(staging) / "program"
            command = [executable, *compiler_flags, "-std=c11", "-O2", "-Werror=incompatible-pointer-types", "-Werror=return-type"]
            if include is not None:
                command += ["-I", str(include)]
            command += ["-x", "c", "-", "-o", str(target), "-lm"]
            build = subprocess.run(
                command,
                input=text, capture_output=True, encoding="utf-8", errors="replace", timeout=120,
            )
            if build.returncode or not target.is_file():
                raise CompilerUnavailable("Native compilation failed:\n" + build.stderr.strip())
            os.replace(target, output)
    except subprocess.TimeoutExpired as exc:
        raise CompilerUnavailable("Native compilation exceeded 120 seconds.") from exc
