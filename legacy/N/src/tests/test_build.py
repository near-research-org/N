"""Source-build contracts with a tiny Python compiler stand-in; no Lean build is run."""
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from pathlib import Path

import pytest
import typer
from typer.testing import CliRunner

from n import build, goals, lean, packages
from n.jsonio import file_digest, read, write
from conftest import lean_executable


@pytest.fixture
def compiler(tmp_path):
    executable = tmp_path / "fake lean; no shell"
    executable.write_text(f"#!{sys.executable}\n" + '''
import json, os, pathlib, subprocess, sys, time
args = sys.argv[1:]
if "--version" in args:
    print("Lean (version 4.34.1, fake)")
    sys.exit(0)
if "--print-prefix" in args:
    print(pathlib.Path(__file__).parent)
    sys.exit(0)
if "--stdin" in args:
    if "--hang" in args:
        time.sleep(60)
    print(json.dumps({"severity": "information", "data": sys.stdin.read(),
                      "solver_log": os.environ.get("N1_HAMMER_LOG")}))
    sys.exit(0)
source = pathlib.Path(args[-1])
mode = source.read_text()
print(json.dumps({"severity": "information", "data": {"args": args, "cwd": os.getcwd(),
                  "LEAN_PATH": os.environ["LEAN_PATH"], "LEAN_SYSROOT": os.environ["LEAN_SYSROOT"]}}), flush=True)
if mode in ("sleep", "orphan"):
    child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"])
    source.with_suffix(".childpid").write_text(str(child.pid))
    if mode == "sleep":
        time.sleep(60)
if mode != "missing":
    olean = pathlib.Path(args[args.index("-o") + 1])
    for suffix in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"):
        olean.with_suffix(suffix).write_text(suffix)
    pathlib.Path(args[args.index("-i") + 1]).write_text(".ilean")
if mode == "mutate":
    source.write_text("changed during build")
if mode == "fail":
    print(json.dumps({"severity": "error", "data": "deliberate compile failure"}))
    print("full diagnostic " + "x" * 7000, file=sys.stderr)
    sys.exit(7)
''')
    executable.chmod(0o755)
    return lean.Environment(str(executable), "Lean (version 4.34.1, fake)", str(tmp_path), "",
                            {"lean": str(executable)}, "test fixture")


@pytest.fixture
def source(tmp_path):
    source = tmp_path / "source root" / "Pkg" / "Lemma.lean"
    source.parent.mkdir(parents=True)
    source.write_text("success")
    return source


@pytest.fixture
def native_compiler(compiler, tmp_path):
    wrapper = tmp_path / "solver lean"
    wrapper.write_bytes(Path(compiler.lean).read_bytes())
    wrapper.chmod(0o755)
    settings = {"replay_lean": compiler.lean, "replay_lean_sha256": file_digest(Path(compiler.lean)),
                "plugin_sha256": "a" * 64, "result_path": str(tmp_path / "native/result.json")}
    return replace(compiler, lean=str(wrapper), record={"lean": str(wrapper), "leanhammer": settings})


def compile_source(source, output, compiler, **options):
    return build.build_file(source, source.parent.parent, output, compiler, **options)


def test_module_layout_provenance_and_import_records(source, tmp_path, compiler):
    dependency = tmp_path / "dependency"
    dependency.mkdir()
    compiler = replace(compiler, lean_path=str(dependency))
    output = tmp_path / "build dir; $(not-a-command)"
    original = source.read_bytes()
    report = compile_source(source, output, compiler, memory_mb=512, threads=2, timeout=3, max_rss_mb=2048)
    assert report["compiled"] and not report["failures"]
    assert report["status"] == "compiled; unchecked" and report["verification"]["checked"] is False
    assert report["module"] == "Pkg.Lemma"
    assert report["source"]["sha256"] == report["source"]["sha256_after"] == file_digest(source)
    assert source.read_bytes() == original == Path(report["source"]["snapshot"]).read_bytes()
    assert set(report["artifacts"]) == {f"lib/Pkg/Lemma{suffix}" for suffix in
                                       (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".ilean")}
    for path, artifact in report["artifacts"].items():
        assert artifact["sha256"] == file_digest(output / path)
    assert read(Path(report["request_path"])) == {"modules": ["Pkg.Lemma"]}
    environment = lean.resolve_environment(Path(report["environment_path"]))
    assert environment.lean_path == os.pathsep.join([str(output / "lib"), str(dependency)])
    invocation = report["diagnostics"]["messages"][0]["data"]
    assert invocation["cwd"] == str(source.parent.parent)
    assert invocation["args"][-1] == str(source)
    assert f"--root={source.parent.parent}" in invocation["args"]
    assert invocation["LEAN_SYSROOT"] == compiler.prefix
    assert invocation["LEAN_PATH"] == environment.lean_path
    assert report["limits"] == {"memory_mb": 512, "threads": 2, "timeout_seconds": 3, "max_rss_mb": 2048}
    assert json.loads((output / "build.json").read_text()) == report


SIDECARS = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig")


def module_artifacts(root, module):
    path = root / module.replace(".", "/")
    path.parent.mkdir(parents=True, exist_ok=True)
    for suffix in SIDECARS:
        path.with_suffix(suffix).write_text(f"old {module}{suffix}")


@pytest.mark.parametrize("module", ["Pkg.Lemma", "Pkg.Sub.Lemma", "Pkg"])
def test_namespace_overlay_preserves_siblings_and_replaces_every_own_sidecar(tmp_path, compiler, module):
    dependency = tmp_path / "dependency"
    for name in ("Pkg", "Pkg.First", "Pkg.Sub.Other", module):
        module_artifacts(dependency, name)
    relative = Path(module.replace(".", "/") + ".lean")
    old_stem = dependency / relative.with_suffix("")
    old_stem.with_suffix(".future-sidecar").write_text("must not survive")
    before = {str(path): path.read_bytes() for path in dependency.rglob("*") if path.is_file()}
    root = tmp_path / "sources"
    source = root / relative
    source.parent.mkdir(parents=True)
    source.write_text("success")
    output = tmp_path / "build"
    report = build.build_file(source, root, output, replace(compiler, lean_path=str(dependency)))
    assert report["compiled"], report
    overlay = output / "overlay"
    record = report["namespace_overlay"]
    assert record["selected_root"] == str(dependency) and record["prefix"] == "Pkg"
    assert read(Path(report["environment_path"]))["LEAN_PATH"].split(os.pathsep)[0] == str(overlay)
    assert report["diagnostics"]["messages"][0]["data"]["LEAN_PATH"].split(os.pathsep)[0] == str(overlay)
    for name in ("Pkg", "Pkg.First", "Pkg.Sub.Other"):
        if name == module:
            continue
        for suffix in SIDECARS:
            path = Path(name.replace(".", "/") + suffix)
            assert (overlay / path).resolve() == dependency / path
    for suffix in SIDECARS:
        path = relative.with_suffix(suffix)
        assert (overlay / path).is_symlink() and (overlay / path).resolve() == output / "lib" / path
        assert (output / "lib" / path).is_file() and not (output / "lib" / path).is_symlink()
        assert record["own_links"][path.as_posix()] == str(output / "lib" / path)
    assert not (overlay / relative.with_suffix(".future-sidecar")).exists()
    assert before == {str(path): path.read_bytes() for path in dependency.rglob("*") if path.is_file()}


@pytest.mark.parametrize("first_kind", ["empty-directory", "aggregate-only"])
def test_namespace_overlay_keeps_first_root_precedence(source, tmp_path, compiler, first_kind):
    first, later = tmp_path / "first", tmp_path / "later"
    first.mkdir()
    if first_kind == "empty-directory":
        (first / "Pkg").mkdir()
    else:
        (first / "Pkg.olean").write_text("first namespace owner")
    module_artifacts(later, "Pkg.Missing")
    report = compile_source(source, tmp_path / "build", replace(compiler, lean_path=os.pathsep.join(map(str, [first, later]))))
    assert report["compiled"], report
    overlay = Path(report["namespace_overlay"]["path"])
    assert report["namespace_overlay"]["selected_root"] == str(first)
    assert not (overlay / "Pkg/Missing.olean").exists()
    assert (overlay / "Pkg/Lemma.olean").is_file()
    if first_kind == "aggregate-only":
        assert (overlay / "Pkg.olean").resolve() == first / "Pkg.olean"


def test_namespace_overlay_preserves_builtin_prefix(source, tmp_path, compiler):
    builtin = Path(compiler.prefix) / "lib/lean"
    module_artifacts(builtin, "Pkg.Builtin")
    report = compile_source(source, tmp_path / "build", compiler)
    assert report["compiled"], report
    assert report["namespace_overlay"]["selected_root"] == str(builtin)
    for suffix in SIDECARS:
        assert (tmp_path / "build/overlay/Pkg" / f"Builtin{suffix}").resolve() == builtin / "Pkg" / f"Builtin{suffix}"


def test_failed_namespace_overlay_is_quarantined(source, tmp_path, compiler):
    dependency = tmp_path / "dependency"
    module_artifacts(dependency, "Pkg.First")
    source.write_text("fail")
    output = tmp_path / "failed"
    report = compile_source(source, output, replace(compiler, lean_path=str(dependency)))
    assert not report["compiled"]
    assert not (output / "overlay").exists() and (output / "failed-overlay").is_dir()
    assert report["namespace_overlay"]["path"] == str(output / "failed-overlay")
    assert not (output / "environment.json").exists() and not (output / "request.json").exists()
    assert (output / "failed-overlay/Pkg/First.olean").resolve() == dependency / "Pkg/First.olean"


def test_native_build_chains_preserve_the_validated_replay_binding(source, tmp_path, native_compiler):
    settings = native_compiler.record["leanhammer"].copy()
    environment = native_compiler
    for index in range(2):
        report = compile_source(source, tmp_path / f"build{index}", environment)
        assert report["compiled"], report
        environment = lean.resolve_environment(Path(report["environment_path"]))
        assert environment.record["leanhammer"] == settings
        assert environment.lean == native_compiler.lean
        replay = lean.replay_environment(environment)
        assert replay.lean == settings["replay_lean"] and replay.lean_path == ""
        assert replay.lean != environment.lean
    assert environment.record["parent_environment"]["record"]["leanhammer"] == settings


@pytest.mark.parametrize("change", ["malformed", "missing-compiler", "wrong-hash", "same-wrapper"])
def test_build_rejects_invalid_native_replay_settings_before_compiling(source, tmp_path, native_compiler, change):
    settings = native_compiler.record["leanhammer"]
    if change == "malformed":
        native_compiler.record["leanhammer"] = []
    elif change == "missing-compiler":
        settings.pop("replay_lean")
    elif change == "wrong-hash":
        settings["replay_lean_sha256"] = "0" * 64
    else:
        settings.update(replay_lean=native_compiler.lean,
                        replay_lean_sha256=file_digest(Path(native_compiler.lean)))
    output = tmp_path / "rejected"
    with pytest.raises(lean.LeanError):
        compile_source(source, output, native_compiler)
    assert not output.exists()


def test_build_revalidates_native_compiler_before_publishing(source, tmp_path, native_compiler, monkeypatch):
    run = goals.run_lean_process

    def mutate_after_compile(*args, **kwargs):
        result = run(*args, **kwargs)
        Path(native_compiler.record["leanhammer"]["replay_lean"]).write_text("changed compiler")
        return result

    monkeypatch.setattr(goals, "run_lean_process", mutate_after_compile)
    output = tmp_path / "rejected"
    report = compile_source(source, output, native_compiler)
    assert not report["compiled"] and any(item["stage"] == "publication" for item in report["failures"])
    assert not (output / "environment.json").exists() and not (output / "request.json").exists()
    assert (output / "failed-lib").is_dir()


@pytest.mark.parametrize("mode, stage", [("fail", "compile"), ("missing", "artifacts"), ("mutate", "source")])
def test_failed_compile_keeps_diagnostics_and_quarantines_outputs(source, tmp_path, compiler, mode, stage):
    source.write_text(mode)
    output = tmp_path / "failed"
    report = compile_source(source, output, compiler)
    assert not report["compiled"] and any(item["stage"] == stage for item in report["failures"])
    assert not (output / "lib").exists() and (output / "failed-lib").is_dir()
    assert not (output / "environment.json").exists() and not (output / "request.json").exists()
    assert report["environment_path"] is None and report["request_path"] is None
    assert json.loads((output / "build.json").read_text()) == report
    if mode == "fail":
        assert report["run"]["exit_code"] == 7
        assert len(report["diagnostics"]["stderr"]) > 7000
        assert report["diagnostics"]["stderr"] == (output / "stderr.log").read_text()
        assert all(key.startswith("failed-lib/") for key in report["artifacts"])
    elif mode == "mutate":
        assert report["source"]["sha256"] != report["source"]["sha256_after"]


def test_existing_output_cannot_be_reused_even_after_failure(source, tmp_path, compiler):
    output = tmp_path / "existing"
    output.mkdir()
    (output / "old.olean").write_text("stale")
    with pytest.raises(ValueError, match="already exists"):
        compile_source(source, output, compiler)
    assert list(output.iterdir()) == [output / "old.olean"]


@pytest.mark.parametrize("options", [{"memory_mb": 0}, {"threads": 0}, {"timeout": 0},
                                     {"timeout": float("nan")}, {"timeout": float("inf")},
                                     {"max_rss_mb": -1}])
def test_invalid_resource_controls_do_not_create_output(source, tmp_path, compiler, options):
    output = tmp_path / "not created" / "child"
    with pytest.raises(ValueError):
        compile_source(source, output, compiler, **options)
    assert not output.parent.exists()


def test_path_validation_before_mutation(source, tmp_path, compiler):
    output = tmp_path / "not created" / "child"
    with pytest.raises(ValueError, match="outside"):
        build.build_file(source, tmp_path / "outside", output, compiler)
    # An actual unrelated root must also reject the source.
    (tmp_path / "outside").mkdir()
    with pytest.raises(ValueError, match="outside"):
        build.build_file(source, tmp_path / "outside", output, compiler)
    with pytest.raises(ValueError, match="existing .lean"):
        build.build_file(source.with_suffix(".txt"), source.parent, output, compiler)
    assert not output.parent.exists()


def test_dot_in_module_component_is_rejected(source, tmp_path, compiler):
    bad = source.with_name("Has.Dot.lean")
    bad.write_text("success")
    output = tmp_path / "out"
    with pytest.raises(ValueError, match="dots"):
        compile_source(bad, output, compiler)
    assert not output.exists()


def test_dangling_destination_symlink_is_rejected(source, tmp_path, compiler):
    output = tmp_path / "out"
    target = tmp_path / "missing"
    output.symlink_to(target)
    with pytest.raises(ValueError, match="already exists"):
        compile_source(source, output, compiler)
    assert not target.exists()


def test_path_separator_in_destination_or_resolved_dependency_is_rejected(source, tmp_path, compiler):
    output = tmp_path / f"out{os.pathsep}bad"
    with pytest.raises(ValueError, match="LEAN_PATH separator"):
        compile_source(source, output, compiler)
    assert not output.exists()
    dependency = tmp_path / f"dependency{os.pathsep}bad"
    dependency.mkdir()
    alias = tmp_path / "dependency-alias"
    alias.symlink_to(dependency)
    with pytest.raises(ValueError, match="Resolved dependency"):
        compile_source(source, tmp_path / "out", replace(compiler, lean_path=str(alias)))
    assert not (tmp_path / "out").exists()


def test_other_lean_version_is_rejected_before_mutation(source, tmp_path, compiler):
    output = tmp_path / "out"
    with pytest.raises(ValueError, match="4.34.1 is required"):
        compile_source(source, output, replace(compiler, version="Lean (version 4.34.10, wrong)"))
    assert not output.exists()


def test_launch_failure_is_a_retained_build_result(source, tmp_path, compiler):
    output = tmp_path / "out"
    report = compile_source(source, output, replace(compiler, lean=str(tmp_path / "missing-lean")))
    assert not report["compiled"] and report["run"]["exit_code"] is None
    assert "FileNotFoundError" in report["run"]["launch_error"]
    assert (output / "build.json").is_file()


def test_interrupt_quarantines_outputs_and_retains_failure(source, tmp_path, compiler, monkeypatch):
    def interrupt(*args, **kwargs):
        raise KeyboardInterrupt

    monkeypatch.setattr(goals, "run_lean_process", interrupt)
    output = tmp_path / "out"
    report = compile_source(source, output, compiler)
    assert not report["compiled"] and report["interrupted"]
    assert (output / "failed-lib").exists() and not (output / "lib").exists()
    assert read(output / "build.json")["interrupted"]


def test_publication_failure_removes_partial_import_records(source, tmp_path, compiler, monkeypatch):
    def fail_environment(path, value):
        if path.name == "environment.json":
            path.write_text("partial")
            raise OSError("deliberate publication failure")
        write(path, value)

    monkeypatch.setattr(build, "write", fail_environment)
    output = tmp_path / "out"
    report = compile_source(source, output, compiler)
    assert not report["compiled"] and any(item["stage"] == "publication" for item in report["failures"])
    assert not (output / "environment.json").exists() and not (output / "request.json").exists()
    assert (output / "failed-lib").exists() and not (output / "lib").exists()
    assert read(output / "build.json")["status"] == "failed"


@pytest.mark.parametrize("error", [OSError("partial write"), KeyboardInterrupt()])
def test_final_record_failure_preserves_initial_record_and_quarantines(source, tmp_path, compiler, monkeypatch, error):
    count = 0

    def fail_final_record(path, value):
        nonlocal count
        if path.name == ".build.json.tmp":
            count += 1
            if count == 2:
                path.write_text("partial")
                raise error
        write(path, value)

    monkeypatch.setattr(build, "write", fail_final_record)
    output = tmp_path / "out"
    report = compile_source(source, output, compiler)
    assert not report["compiled"] and any(item["stage"] == "publication" for item in report["failures"])
    assert not (output / "environment.json").exists() and not (output / "request.json").exists()
    assert (output / "failed-lib").exists() and not (output / "lib").exists()
    assert read(output / "build.json")["status"] == "building"
    assert not read(output / "build.json")["compiled"]
    assert report["interrupted"] == isinstance(error, KeyboardInterrupt)


def process_running(pid):
    result = subprocess.run(["ps", "-o", "stat=", "-p", str(pid)], capture_output=True, text=True)
    return bool(result.stdout.strip()) and not result.stdout.strip().startswith("Z")


@pytest.mark.parametrize("mode", ["sleep", "orphan"])
def test_timeout_and_normal_exit_clean_up_child_processes(source, tmp_path, compiler, mode):
    source.write_text(mode)
    report = compile_source(source, tmp_path / "out", compiler, timeout=0.8)
    child = int(source.with_suffix(".childpid").read_text())
    for _ in range(20):
        if not process_running(child):
            break
        time.sleep(0.05)
    assert not process_running(child)
    if mode == "sleep":
        assert not report["compiled"] and "time limit" in report["run"]["killed"]
    else:
        assert report["compiled"]


def test_rss_limit_terminates_process(source, tmp_path, compiler, monkeypatch):
    source.write_text("sleep")
    monkeypatch.setattr(goals, "_group_rss_mb", lambda pid: 1234)
    report = compile_source(source, tmp_path / "out", compiler, max_rss_mb=123)
    assert not report["compiled"] and "resident memory" in report["run"]["killed"]


def test_source_stdin_cannot_block_timeout_and_preserves_messages(compiler):
    source = "x" * (1024 * 1024)
    result = goals.run_lean_source(compiler, source, timeout=3)
    assert result["exit_code"] == 0 and result["messages"][0]["data"] == source
    result = goals.run_lean_source(compiler, source, timeout=0.2, extra_arguments=["--hang"])
    assert result["exit_code"] != 0 and "time limit" in result["killed"]
    assert result["elapsed_seconds"] < 3


def test_concurrent_child_environment_overrides_are_isolated(compiler, monkeypatch):
    monkeypatch.setenv("N1_HAMMER_LOG", "parent.log")

    def run(name):
        return goals.run_lean_source(compiler, "test", process_env={"N1_HAMMER_LOG": name})

    with ThreadPoolExecutor(max_workers=2) as pool:
        results = list(pool.map(run, ["first.log", "second.log"]))
    assert [result["exit_code"] for result in results] == [0, 0]
    assert [result["messages"][0]["solver_log"] for result in results] == ["first.log", "second.log"]
    assert os.environ["N1_HAMMER_LOG"] == "parent.log"
    assert goals.run_lean_source(compiler, "test")["messages"][0]["solver_log"] == "parent.log"


def test_cli_json_success_failure_and_validation(source, tmp_path, compiler):
    app = typer.Typer()
    # Keep this command test independent of other agents' CLI registrations.
    app.callback()(lambda: None)
    build.register(app)
    environment = tmp_path / "env.json"
    write(environment, {"lean": compiler.lean})
    runner = CliRunner()
    arguments = ["build", str(source), "--root", str(source.parent.parent), "--output", str(tmp_path / "built"),
                 "-e", str(environment), "--threads", "1", "--memory-mb", "512"]
    result = runner.invoke(app, arguments)
    assert result.exit_code == 0, result.output
    assert json.loads(result.stdout)["compiled"]
    result = runner.invoke(app, arguments)
    assert result.exit_code == 1 and json.loads(result.stdout)["status"] == "validation failed"
    source.write_text("fail")
    arguments[arguments.index("--output") + 1] = str(tmp_path / "failed")
    result = runner.invoke(app, arguments)
    assert result.exit_code == 1 and json.loads(result.stdout)["run"]["exit_code"] == 7


LEAN = lean_executable()


@pytest.mark.skipif(LEAN is None, reason="set N_LEAN to a Lean 4.34.1 executable; run on AWS")
def test_real_source_build_import_check_install(tmp_path):
    """Use the generated request unchanged; a no-import module keeps its default scope tiny."""
    from n.cli import app

    root = tmp_path / "sources"
    source = root / "SourceBuild" / "Proof.lean"
    source.parent.mkdir(parents=True)
    source.write_text('''module
prelude
public section
namespace SourceBuild
theorem identity (P : Prop) (h : P) : P := h
end SourceBuild
''')
    environment = tmp_path / "base-environment.json"
    write(environment, lean.environment_record(LEAN, []))
    runner = CliRunner()

    def invoke(*args):
        result = runner.invoke(app, [str(argument) for argument in args])
        assert result.exit_code == 0, result.output
        return json.loads(result.stdout)

    output, package, registry = tmp_path / "build", tmp_path / "package", tmp_path / "registry"
    report = invoke("build", source, "--root", root, "--output", output, "-e", environment,
                    "--memory-mb", 4096, "--threads", 1, "--timeout", 60, "--max-rss-mb", 4096)
    assert report["compiled"] and not report["verification"]["checked"]
    for suffix in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".ilean"):
        assert (output / "lib" / "SourceBuild" / f"Proof{suffix}").is_file()
    request, environment = Path(report["request_path"]), Path(report["environment_path"])
    assert read(request) == {"modules": ["SourceBuild.Proof"]}
    request_sha256 = file_digest(request)
    imported = invoke("import", "lean", request, package, "-e", environment,
                      "--memory-mb", 4096, "--threads", 1, "--timeout", 120, "--max-rss-mb", 4096)
    assert imported["assumptions"] == []
    assert imported["counts"]["declarations"] > 0
    assert "SourceBuild.identity" in {row["name"] for row in packages.declarations(package)}
    checked = invoke("check", package, "-e", environment, "--memory-mb", 4096, "--threads", 1,
                     "--timeout", 120, "--max-rss-mb", 4096)
    assert checked["complete"] and checked["theorem_axioms_unchanged"] and not checked["failures"]
    assert checked["declarations"] > 0 and file_digest(request) == request_sha256
    for name in ("audit", "replay"):
        assert ["SourceBuild.identity", []] in read(package / "checks" / f"{name}.json")["theorem_axioms"]
    assert invoke("install", package, "--registry", registry)["status"] == "installed"
    assert [entry["verified_now"] for entry in invoke("list", "--registry", registry, "--verify")] == [True]


@pytest.mark.skipif(LEAN is None, reason="set N_LEAN to a Lean 4.34.1 executable; run on AWS")
def test_real_source_build_preserves_relative_resource_compilation(tmp_path):
    root = tmp_path / "sources"
    root.mkdir()
    (root / "snippet.txt").write_text("resource relative to the original source")
    source = root / "RelativeResource.lean"
    source.write_text('module\npublic import Init\npublic def resourceText : String := include_str "snippet.txt"\n')
    env = lean.resolve_environment()
    report = build.build_file(source, root, tmp_path / "built", env, memory_mb=4096, threads=1, timeout=60)
    assert report["compiled"], report


@pytest.mark.skipif(not os.environ.get("N1_TEST_LEANHAMMER_ENVIRONMENT"),
                    reason="requires the verified native AWS environment")
def test_real_native_source_build_chain_imports_and_replays_without_plugin(tmp_path):
    from n.cli import app

    destination = Path(os.environ.get("N1_TEST_SOURCE_BUILD_RESULTS", tmp_path)) / "native-chain"
    root = destination / "sources"
    (root / "NativeBuild").mkdir(parents=True)
    first = root / "NativeBuild" / "First.lean"
    first.write_text("module\nprelude\npublic section\nnamespace NativeBuild\n"
                     "theorem seed (P : Prop) (h : P) : P := h\nend NativeBuild\n")
    second = root / "NativeBuild" / "Second.lean"
    second.write_text("module\nprelude\npublic import NativeBuild.First\npublic section\nnamespace NativeBuild\n"
                      "theorem chain (P : Prop) (h : P) : P := seed P h\nend NativeBuild\n")
    environment = Path(os.environ["N1_TEST_LEANHAMMER_ENVIRONMENT"])
    settings = read(environment)["leanhammer"]
    runner = CliRunner()

    def invoke(*args):
        result = runner.invoke(app, [str(argument) for argument in args])
        assert result.exit_code == 0, result.output
        return json.loads(result.stdout)

    for index, source in enumerate((first, second)):
        report = invoke("build", source, "--root", root, "--output", destination / f"build{index}",
                        "-e", environment, "--memory-mb", 4096, "--threads", 1, "--timeout", 60)
        assert report["compiled"], report
        environment = Path(report["environment_path"])
        assert read(environment)["leanhammer"] == settings
        replay = lean.replay_environment(lean.resolve_environment(environment))
        assert replay.lean == settings["replay_lean"] and replay.lean_path == ""
    # A separate explicit request tests the native replay boundary without importing a large environment.
    request = destination / "targeted-request.json"
    write(request, {"modules": ["NativeBuild.Second"], "roots": ["NativeBuild.chain"]})
    package, registry = destination / "package", destination / "registry"
    imported = invoke("import", "lean", request, package, "-e", environment,
                      "--memory-mb", 4096, "--threads", 1, "--timeout", 120)
    assert imported["counts"]["declarations"] >= 2
    checked = invoke("check", package, "-e", environment, "--memory-mb", 4096, "--threads", 1,
                     "--timeout", 120)
    write(destination / "check-result.json", checked)
    assert checked["complete"] and not checked["failures"]
    assert ["NativeBuild.chain", []] in read(package / "checks/replay.json")["theorem_axioms"]
    receipt = read(Path(checked["receipt"]))
    assert receipt["replay_environment"]["lean"] == settings["replay_lean"]
    assert receipt["replay_environment"]["LEAN_PATH"] == ""
    assert receipt["runs"]["replay"]["command"][0] == settings["replay_lean"]
    assert receipt["runs"]["audit"]["command"][0] == read(environment)["lean"]
    assert invoke("install", package, "--registry", registry)["status"] == "installed"
    assert [entry["verified_now"] for entry in invoke("list", "--registry", registry, "--verify")] == [True]
