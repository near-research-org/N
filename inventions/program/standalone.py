"""Link the self-hosted N compiler into the standalone N command."""
from __future__ import annotations

import os
from pathlib import Path
import platform
import sys
import tempfile

from inventions.n.canonical.compiler import CompilerUnavailable
from inventions.n.canonical.native import find_cc
from inventions.program.seed import DIRECTORY, compiler_source, emit_arm64
from inventions.program.targets import run


def embedded_objects(runtime: Path, entry: Path) -> str:
    declarations = []
    for variable, path in (("n_runtime_object", runtime), ("n_entry_object", entry)):
        content = path.read_bytes()
        rows = []
        for offset in range(0, len(content), 32):
            rows.append("    " + ", ".join(str(byte) for byte in content[offset:offset + 32]) + ",")
        declarations.append(f"static const unsigned char {variable}[] = {{\n" + "\n".join(rows) + "\n};\n")
    return "\n".join(declarations)


def build_cli(output: Path, *, cc: str | None) -> None:
    if sys.platform != "darwin" or platform.machine() != "arm64":
        raise CompilerUnavailable("The standalone N command currently targets Apple Silicon macOS.")
    driver = find_cc(cc)
    output = output.absolute()
    with tempfile.TemporaryDirectory(prefix=".n-cli-", dir=output.parent) as temp:
        stage = Path(temp)
        compiler_source_code = stage / "compiler.s"
        compiler_source_code.write_text(emit_arm64(compiler_source()), encoding="utf-8")
        compiler_object = stage / "compiler.o"
        run([driver, "-c", str(compiler_source_code), "-o", str(compiler_object)], "Assemble the N compiler")
        abi = [driver, "-std=c11", "-O2", "-I", str(DIRECTORY), "-c"]
        runtime = stage / "runtime.o"
        entry = stage / "entry.o"
        cli_entry = stage / "compiler-entry.o"
        run([*abi, str(DIRECTORY / "n_arm_runtime.c"), "-o", str(runtime)], "Build the N runtime")
        run([*abi, str(DIRECTORY / "n_arm_entry.c"), "-o", str(entry)], "Build the N process entry")
        run([*abi, "-Dmain=n_compiler_main", str(DIRECTORY / "n_arm_entry.c"), "-o", str(cli_entry)],
            "Build the compiler entry")
        (stage / "n_embedded.h").write_text(embedded_objects(runtime, entry), encoding="utf-8")
        executable = stage / "N"
        run([driver, "-std=c11", "-O2", "-Werror=incompatible-pointer-types", "-Werror=return-type",
             "-I", str(stage), "-I", str(DIRECTORY), str(DIRECTORY / "n_cli.c"),
             str(compiler_object), str(runtime), str(cli_entry), "-o", str(executable)], "Standalone N link")
        os.replace(executable, output)
