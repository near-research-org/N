"""Build a versioned N project and emit its cloud worker configuration."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from inventions.n.canonical.compiler import ROOT
from inventions.n.canonical.native import build_native
from inventions.program.seed import DIRECTORY, compile_project, compiler_source, emit_program
from inventions.program.targets import DESKTOP, build_target, checked_application, hypertui_c, lean_string, publish_tree, run


ARTIFACTS = {
    "macos": ("macos", "arm64-apple-macos", "app", "macos/Workspace.app"),
    "ios": ("ios", "arm64-apple-ios", "app", "ios/Workspace.app"),
    "ios_simulator": ("iosSimulator", "arm64-apple-ios-simulator", "app", "ios-simulator/Workspace.app"),
    "hypertui": ("hypertui", "arm64-apple-macos", "hypertui", "agent/hypertui"),
    "web": ("web", "web", "app", "web/index.html"),
}
PROJECT_SCHEMA = DIRECTORY / "cloud" / "Project.lean"
PIN_KEYS = ("compilerSha256", "leanVersion", "nixpkgsRev", "nixpkgsNarHash", "awsProviderVersion")


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path: Path, data) -> None:
    path.write_text(json.dumps(data, sort_keys=True, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def project_proof(project: dict) -> str:
    try:
        targets = ", ".join("." + ARTIFACTS[target][0] for target in project["targets"])
    except KeyError as error:
        raise ValueError(f"Unknown project target: {error.args[0]}") from error

    worker = project["worker"]
    root_size = worker["rootGiB"]
    if type(root_size) is not int or root_size < 0:
        raise ValueError("The worker disk size must be a natural number of GiB.")
    pins = ", ".join(lean_string(project["pins"][key]) for key in PIN_KEYS)
    machine = ", ".join(lean_string(worker[key]) for key in ("system", "region", "instanceType"))
    return "\n".join((
        PROJECT_SCHEMA.read_text(encoding="utf-8").rstrip(),
        "",
        "def project : NProject.Project where",
        "  name := " + lean_string(project["name"]),
        "  application := " + lean_string(project["application"]),
        f"  pins := ⟨{pins}⟩",
        f"  targets := [{targets}]",
        f"  worker := ⟨{machine}, {root_size}⟩",
        "",
        "theorem project_checked : NProject.valid project = true := by decide +kernel",
        "",
    ))


def check_pins(pins: dict, source: Path) -> None:
    actual = digest(source)
    if pins["compilerSha256"] != actual:
        raise ValueError(f"N compiler pin mismatch. This checkout's compiler SHA256 is {actual}.")

    required_lean = (ROOT / "inventions/n/lean/lean-toolchain").read_text(encoding="utf-8").strip()
    if pins["leanVersion"] != required_lean:
        raise ValueError(f"Lean toolchain pin mismatch. This checkout requires {required_lean}.")
    version = run([os.environ.get("FTN_LEAN") or "lean", "--version"], "Lean version check")
    reported = re.search(r"\bversion ([^, )]+)", version)
    expected = required_lean.removeprefix("leanprover/lean4:v")
    if reported is None or reported[1] != expected:
        raise ValueError(f"The Lean executable does not match {required_lean}: {version.strip()}")


def bootstrap(stage: Path, *, cc: str | None) -> tuple[Path, Path]:
    sources = stage / "worker-source"
    sources.mkdir()
    for name in ("n_program.h", "n_blob.h", "n_letters.inc"):
        shutil.copyfile(DIRECTORY / name, sources / name)
    source = sources / "compiler.n"
    shutil.copyfile(compiler_source(), source)
    seed_c = emit_program(source)
    seed = stage / "n-seed"
    build_native(seed_c, seed, cc=cc, include=sources)
    native_c = emit_program(source, compiler=seed)
    if native_c != seed_c:
        raise ValueError("The bootstrapped N compiler did not reproduce its generated C.")
    (sources / "compiler.c").write_text(native_c, encoding="utf-8")
    compiler = stage / "n-compiler"
    build_native(native_c, compiler, cc=cc, include=sources)
    return compiler, sources


def snapshot(manifest: Path, relative: str, stage: Path) -> Path:
    project_root = manifest.resolve().parent
    candidate = (project_root / relative).resolve()
    if not candidate.is_relative_to(project_root) or not candidate.is_file():
        raise ValueError(f"Application must be a regular file under the project directory: {relative}")
    destination = stage / "Application.n"
    shutil.copyfile(candidate, destination)
    return destination


def emit_cloud(product: Path, project: dict, compiler: Path, sources: Path, table: Path) -> None:
    from inventions.program.aws_worker import emit_aws_worker
    from inventions.program.cloud_image import write_worker_image

    (sources / "hypertui.c").write_text(hypertui_c(compiler), encoding="utf-8")
    shutil.copyfile(table, sources / "model.c")
    for name in ("hypertui_host.h", "n_desktop.h"):
        shutil.copyfile(DESKTOP / name, sources / name)

    worker, pins = project["worker"], project["pins"]
    write_worker_image(product / "image", worker, pins, sources)
    aws = product / "aws"
    aws.mkdir()
    write_json(aws / "main.tf.json", emit_aws_worker(worker, pins, project["name"]))


def build_project(manifest: Path, output: Path, *, only: list[str] | None, cc: str | None) -> None:
    output = output.absolute()
    with tempfile.TemporaryDirectory(prefix=".n-project-", dir=output.parent) as temp:
        stage = Path(temp)
        product = stage / "output"
        product.mkdir()
        pinned_manifest = product / "Project.n"
        shutil.copyfile(manifest, pinned_manifest)

        compiler, compiler_sources = bootstrap(stage, cc=cc)
        project = compile_project(pinned_manifest, compiler=compiler)
        proof = product / "Project.lean"
        proof.write_text(project_proof(project), encoding="utf-8")
        check_pins(project["pins"], compiler_sources / "compiler.n")
        run([os.environ.get("FTN_LEAN") or "lean", str(proof)], "Project proof")

        declared = project["targets"] + ["cloud"]
        if only is not None and any(target not in declared for target in only):
            raise ValueError("A requested artifact is not declared in the project.")
        selected = [target for target in declared if only is None or target in only]
        application = snapshot(manifest, project["application"], stage)
        _, app_proof, table = checked_application(application, stage, compiler=compiler)
        shutil.copyfile(app_proof, product / "Application.lean")

        outputs = {}
        for name in selected:
            if name == "cloud":
                emit_cloud(product, project, compiler, compiler_sources, table)
                outputs[name] = ["image/flake.nix", "aws/main.tf.json"]
            else:
                _, target, kind, relative = ARTIFACTS[name]
                destination = product / relative
                destination.parent.mkdir(parents=True)
                build_target(application, destination, target_name=target, kind=kind, compiler=compiler, cc=cc)
                outputs[name] = relative

        write_json(product / "n-project.json", {
            "schemaVersion": 1,
            **project,
            "selection": selected,
            "outputs": outputs,
            "projectSha256": digest(pinned_manifest),
            "applicationSha256": digest(application),
            "applicationModelSha256": digest(table),
            "compilerCSha256": digest(compiler_sources / "compiler.c"),
        })

        def verify_existing(path):
            try:
                previous = json.loads((path / "n-project.json").read_text(encoding="utf-8"))
            except (OSError, ValueError) as error:
                raise ValueError(f"Cannot replace a directory without an N project receipt: {path}") from error
            if (previous.get("schemaVersion"), previous.get("name"), previous.get("selection")) != (
                1, project["name"], selected
            ):
                raise ValueError(f"Cannot replace an unrelated project or artifact selection: {path}")

        publish_tree(product, output, verify_existing)
