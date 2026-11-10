"""Pinned build preparation only; native compilation and Lean checks run on AWS."""
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tarfile
from types import SimpleNamespace

import pytest

PATH = Path(__file__).resolve().parents[1] / "tools/hammer/build_leanhammer.py"
SPEC = importlib.util.spec_from_file_location("leanhammer_build", PATH)
build = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(build)


def tar_bytes():
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w:gz") as archive:
        info = tarfile.TarInfo("source/file.txt")
        info.size = 3
        archive.addfile(info, io.BytesIO(b"abc"))
    return stream.getvalue()


def test_download_hash_checked_before_publish(tmp_path, monkeypatch):
    monkeypatch.setattr(build.urllib.request, "urlopen", lambda *a, **k: io.BytesIO(b"wrong"))
    with pytest.raises(ValueError, match="checksum mismatch"):
        build.download({"url": "https://example.invalid/source", "sha256": "0" * 64}, tmp_path, ".zip")
    assert list(tmp_path.iterdir()) == []


def test_source_reuse_checks_exact_files(tmp_path, monkeypatch):
    content = tar_bytes()
    spec = {"url": "https://example.invalid/source", "sha256": hashlib.sha256(content).hexdigest()}
    monkeypatch.setattr(build.urllib.request, "urlopen", lambda *a, **k: io.BytesIO(content))
    source = build.restore_source(spec, tmp_path / "source", tmp_path / "downloads")
    assert (source / "file.txt").read_text() == "abc"
    assert build.restore_source(spec, source, tmp_path / "downloads") == source
    (source / "file.txt").write_text("changed")
    with pytest.raises(ValueError, match="source tree changed"):
        build.restore_source(spec, source, tmp_path / "downloads")


def test_native_patch_uses_checked_asset_only(tmp_path):
    source = tmp_path / "source"
    source.mkdir()
    (source / "lakefile.lean").write_text("begin\n    download url zipPath\nend\n")
    (source / "lean-toolchain").write_text("leanprover/lean4:v4.34.0\n")
    asset = tmp_path / "asset.zip"
    asset.write_bytes(b"checked archive")
    target = tmp_path / "staged"
    record = build.stage_native(source, target, asset)
    assert "download url" not in (target / "lakefile.lean").read_text()
    assert "download url" in (source / "lakefile.lean").read_text()
    assert (target / "lean-toolchain").read_text() == "leanprover/lean4:v4.34.1\n"
    assert record["asset_sha256"] == hashlib.sha256(asset.read_bytes()).hexdigest()
    (source / "lakefile.lean").write_text("different recipe")
    with pytest.raises(ValueError, match="recipe changed"):
        build.stage_native(source, target, asset)


def test_compiler_probe_rejects_gnu_headers_even_with_correct_clang_version(tmp_path, monkeypatch):
    compiler = tmp_path / "clang"
    compiler.write_text("pinned wrapper")
    def probe(macros):
        monkeypatch.setattr(build.subprocess, "run", lambda *a, **k: SimpleNamespace(
            returncode=0, stdout=macros, stderr=""))
        return build.libcxx_compiler(str(compiler), "clang version 19.1.7")
    assert probe("#define _LIBCPP_VERSION 190107\n")["abi"] == "libc++"
    with pytest.raises(ValueError, match="libcxxClang"):
        probe("#define _GLIBCXX_RELEASE 14\n")


def test_compiler_change_invalidates_only_copied_ffi_artifacts(tmp_path):
    directory = tmp_path / ".lake/build/ffi"
    directory.mkdir(parents=True)
    obj = directory / "ffi.o"
    trace = directory / "ffi.o.trace"
    obj.write_text("old ABI")
    trace.write_text("old trace")
    other = directory / "unrelated"
    other.write_text("preserved")
    assert len(build.prepare_native_compiler(tmp_path, {"compiler": "new"})) == 2
    assert not obj.exists() and not trace.exists() and other.read_text() == "preserved"
    obj.write_text("new ABI")
    assert build.prepare_native_compiler(tmp_path, {"compiler": "new"}) == []
    assert obj.read_text() == "new ABI"


def test_wrapper_preserves_literal_arguments(tmp_path, monkeypatch):
    executable = tmp_path / "real lean"
    output = tmp_path / "args.json"
    executable.write_text("#!/usr/bin/env python3\nimport json,sys,os\n"
                          "open(os.environ['RESULT'],'w').write(json.dumps(sys.argv[1:]))\n")
    executable.chmod(0o755)
    wrapper = tmp_path / "wrapper"
    plugin = tmp_path / "plugin with spaces.so"
    build.make_wrapper(wrapper, str(executable), plugin, "/library with spaces")
    monkeypatch.setenv("RESULT", str(output))
    subprocess.run([str(wrapper), "argument with spaces", "$(literal)", "`literal`"], check=True)
    assert json.loads(output.read_text()) == [f"--plugin={plugin}", "argument with spaces",
                                            "$(literal)", "`literal`"]


def test_heavy_build_refuses_local_execution(monkeypatch):
    monkeypatch.delenv("N1_CLOUD_BUILD", raising=False)
    with pytest.raises(ValueError, match="AWS worker"):
        build.build(SimpleNamespace())


def test_lock_pins_exact_sources_and_native_digest():
    lock = json.loads(build.LOCK.read_text())
    assert lock["lean"] == "4.34.1" and lock["upstream_lean"] == "4.34.0"
    for spec in lock["sources"].values():
        assert len(spec["commit"]) == 40 and spec["commit"] in spec["url"]
        assert len(spec["sha256"]) == 64
    assert len(lock["native"]["sha256"]) == 64


def test_smoke_disables_cloud_and_forces_smt_reconstruction():
    source = build.SMOKE.read_text()
    assert "set_library_suggestions Lean.LibrarySuggestions.empty" in source
    assert "disableAesop := true, disableDuper := true" in source
    assert "disableGrind := true" in source and "smtPremises := 0" in source
    assert "axiomsForDeclaration" in source


@pytest.mark.parametrize("module", build.SELECTOR_PATCHES)
def test_staged_selectors_remove_registered_and_fallback_cloud_paths(module):
    patches = build.SELECTOR_PATCHES[module]
    original = "module\n\n" + "\n".join(before for before, _ in patches) + "\n"
    staged = build.staged_text(module, original)
    assert all(after in staged for _, after in patches)
    assert "Cloud.premiseSelector" not in staged
    for before, after in patches:
        for changed in (original.replace(before, after), original + before + "\n"):
            with pytest.raises(ValueError, match="selector changed"):
                build.staged_text(module, changed)
    with pytest.raises(ValueError, match="Unrecognized cloud selector"):
        build.staged_text(module, original + "let unexpected := Cloud.premiseSelector\n")


def test_build_transform_binds_fallback_replacements(monkeypatch):
    before = build.build_transform_sha256()
    changed = dict(build.SELECTOR_PATCHES)
    changed["PremiseSelection.Tactic"] = (("changed source", "changed replacement"),)
    monkeypatch.setattr(build, "SELECTOR_PATCHES", changed)
    assert build.build_transform_sha256() != before


def test_completed_destination_is_rejected_without_overwriting_evidence(tmp_path, monkeypatch):
    result = tmp_path / "result.json"
    result.write_text('{"complete": true, "evidence": "preserved"}\n')
    before = result.read_bytes()
    monkeypatch.setattr(build.argparse.ArgumentParser, "parse_args", lambda self: SimpleNamespace(
        destination=tmp_path, z3_only=False, revalidate_from=None))
    monkeypatch.setattr(build, "build", lambda args: pytest.fail("must reject before building"))
    with pytest.raises(SystemExit) as error:
        build.main()
    assert error.value.code == 2 and result.read_bytes() == before


@pytest.mark.parametrize("suffix", [".olean", ".olean.private", ".olean.server", ".ir"])
def test_resume_rejects_missing_or_changed_module_sidecars(tmp_path, suffix):
    for ending in (".olean", ".olean.private", ".olean.server", ".ir"):
        (tmp_path / ("Module" + ending)).write_text(ending)
    previous = {"key": "source-key", "artifacts": build.module_artifacts(tmp_path, "Module")}
    assert build.module_current(previous, "source-key", tmp_path, "Module")
    artifact = tmp_path / ("Module" + suffix)
    artifact.write_text("changed")
    assert not build.module_current(previous, "source-key", tmp_path, "Module")
    artifact.unlink()
    assert not build.module_current(previous, "source-key", tmp_path, "Module")


def test_z3_evidence_requires_solver_selection_and_native_proof():
    prefix = "commands |valid_fact_0| |valid_fact_1| |valid_fact_2|\n"
    trace = prefix + "z3 says Unsat, unsat core:\n(|valid_fact_0| |valid_fact_2|)\nNative prover found proof ..."
    evidence = build.z3_core_evidence(trace)
    assert evidence["supplied_facts"] == 3 and evidence["selected_ids"] == [0, 2]
    with pytest.raises(ValueError, match="both Z3"):
        build.z3_core_evidence(trace.replace("Native prover found proof", "not reconstructed"))
    with pytest.raises(ValueError, match="smaller premise"):
        build.z3_core_evidence(trace.replace("(|valid_fact_0| |valid_fact_2|)",
                                            "(|valid_fact_0| |valid_fact_1| |valid_fact_2|)"))


def test_z3_source_does_not_trust_solver_claim():
    source = (build.HERE / "Z3DuperOffline.lean").read_text()
    assert 'set_option auto.smt.solver.name "z3" in' in source
    assert "set_option auto.smt.trust false in" in source
    assert source.count("set_option auto.native true in") == 1
    assert "axiomsForDeclaration" in source


@pytest.fixture
def verified_run(tmp_path, monkeypatch):
    files = {"bin/lean": "wrapper", "native/.lake/build/lib/libcvc5_cvc5.so": "plugin",
             "raw/lean": "bounded Lean, no plugin",
             "lib/Hammer.olean": "compiled", "lib/Hammer.olean.private": "private",
             "base/lib/N1Hammer.olean": "base", "base/lib/N1Hammer.olean.server": "server",
             "external/Extra.olean": "dependency",
             "package/checks/receipt.json": "receipt"}
    for name, text in files.items():
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    sha = lambda name: build.file_digest(tmp_path / name)
    environment = {"lean": str(tmp_path / "bin/lean"), "leanhammer": {
        "result_path": str(tmp_path / "result.json"), "wrapper_sha256": sha("bin/lean"),
        "replay_lean": str(tmp_path / "raw/lean"), "replay_lean_sha256": sha("raw/lean"),
        "offline_default_selector": True, "lock_sha256": build.file_digest(build.LOCK),
        "plugin_sha256": sha("native/.lake/build/lib/libcvc5_cvc5.so")}}
    build.write(tmp_path / "environment.json", environment)
    receipt = {"environment": {"record": environment}, "roots": ["n1_hammer_offline", "n1_cvc5_offline"],
               "replay_environment": {"lean": str(tmp_path / "raw/lean"), "LEAN_PATH": ""},
               "runs": {"replay": {"command": [str(tmp_path / "raw/lean"), "--run", "Replay.lean"]}},
               "axioms": ["propext", "Classical.choice", "Quot.sound"]}
    monkeypatch.setattr(build.lean, "verify_receipt", lambda package: ({}, receipt))
    monkeypatch.setattr(build.trust, "local_check", lambda *args: {"verified_locally": True})
    lock = build.read(build.LOCK)
    result = {"format": "n1.leanhammer-build.v1", "complete": True, "lock": lock,
        "lock_sha256": build.file_digest(build.LOCK), "helper_sha256": build.file_digest(PATH),
        "smoke_source_sha256": build.file_digest(build.SMOKE), "environment": str(tmp_path / "environment.json"),
        "environment_sha256": sha("environment.json"), "wrapper_sha256": sha("bin/lean"),
        "native": {"asset_sha256": lock["native"]["sha256"],
                   "compiler": {"abi": "libc++"},
                   "abi_check": {name: {"libcxx_references": 1, "libstdcxx_references": 0}
                                 for name in ("ffi", "cvc5")},
                   "plugin_sha256": sha("native/.lake/build/lib/libcvc5_cvc5.so"),
                   "artifacts": build.artifact_inventory(tmp_path / "native/.lake/build/lib")},
        "library_artifacts": build.artifact_inventory(tmp_path / "lib"),
        "base_hammer": {"complete": True, "build_spec_sha256": build.hammer._build_spec(),
                        "build_inputs": {"imports": {}},
                        "sources": {name: {"commit": lock["reused"][name]} for name in ("auto", "Duper")},
                        "tool_sha256": build.file_digest(build.hammer.TOOLS / "N1Hammer.lean"),
                        "lib": str(tmp_path / "base/lib"),
                        "module_artifacts": {"N1Hammer": build.module_artifacts(tmp_path / "base/lib", "N1Hammer")}},
        "package": str(tmp_path / "package"), "receipt_sha256": sha("package/checks/receipt.json")}
    result["compiled"] = {"lib": str(tmp_path / "lib"), "modules": 1,
        "build_transform_sha256": build.build_transform_sha256(), "build_helper_sha256": build.file_digest(PATH),
        "external_artifacts": {"Extra": {"root": str(tmp_path / "external"),
                                          "artifacts": build.module_artifacts(tmp_path / "external", "Extra")}}}
    environment["leanhammer"].update({
        "verification_helper_sha256": build.file_digest(PATH), "smoke_source_sha256": build.file_digest(build.SMOKE),
        "build_helper_sha256": result["compiled"]["build_helper_sha256"],
        "build_transform_sha256": result["compiled"]["build_transform_sha256"],
        "artifact_sha256": build.digest(build.dependency_inventory(tmp_path, result["base_hammer"], result["compiled"]))})
    build.write(tmp_path / "environment.json", environment)
    result["environment_sha256"] = sha("environment.json")
    build.write(tmp_path / "result.json", result)
    return tmp_path, result, receipt


@pytest.mark.parametrize("name", ["bin/lean", "native/.lake/build/lib/libcvc5_cvc5.so",
                                 "lib/Hammer.olean.private", "base/lib/N1Hammer.olean.server", "external/Extra.olean"])
def test_availability_requires_current_native_and_module_artifacts(verified_run, name):
    destination, result, _ = verified_run
    assert build.verified_build(destination) == result
    (destination / name).write_text("changed")
    assert build.verified_build(destination) is None


def test_availability_requires_standard_axioms_and_local_execution(verified_run, monkeypatch):
    destination, _, receipt = verified_run
    receipt["axioms"].append("sorryAx")
    assert build.verified_build(destination) is None
    receipt["axioms"].pop()
    monkeypatch.setattr(build.trust, "local_check", lambda *args: None)
    assert build.verified_build(destination) is None


def test_unsigned_inventory_edit_cannot_reuse_trusted_environment(verified_run):
    destination, result, _ = verified_run
    (destination / "lib/Hammer.olean").write_text("different tactic code")
    result["library_artifacts"] = build.artifact_inventory(destination / "lib")
    build.write(destination / "result.json", result)
    assert build.verified_build(destination) is None


def test_changed_build_transform_cannot_be_readmitted_or_revalidated(verified_run, monkeypatch):
    destination, _, _ = verified_run
    monkeypatch.setattr(build, "build_transform_sha256", lambda: "changed selector")
    assert build.verified_build(destination) is None
    assert build._verified_build(destination, build.file_digest(PATH)) is None


def test_availability_requires_plugin_free_replay(verified_run):
    destination, _, receipt = verified_run
    receipt["runs"]["replay"]["command"][0] = str(destination / "bin/lean")
    assert build.verified_build(destination) is None


def test_environment_flag_without_completed_bound_result_is_not_availability(tmp_path):
    build.write(tmp_path / "environment.json", {"leanhammer": {"smoke_offline": True}})
    assert build.verified_build(tmp_path) is None


def test_compile_cache_binds_external_artifacts_and_transitive_dependencies(tmp_path, monkeypatch):
    source, external, destination = (tmp_path / name for name in ("source", "external", "build"))
    source.mkdir()
    external.mkdir()
    (source / "Hammer.lean").write_text("import External\n")
    (external / "External.olean").write_text("module")
    sidecar = external / "External.olean.private"
    sidecar.write_text("private")
    plugin = tmp_path / "libcvc5.so"
    plugin.write_text("plugin")
    env = SimpleNamespace(lean="unused", lean_path=str(external), prefix=str(tmp_path),
                          version="4.34.1", describe=lambda: {"fixed": "environment"})
    monkeypatch.setattr(build.goals, "process_environment", lambda env: {})
    def fake_compile(argv, **kwargs):
        Path(argv[argv.index("-o") + 1]).write_text("compiled")
        return {"exit_code": 0}
    monkeypatch.setattr(build, "command", fake_compile)
    def compile(dependencies):
        return build.compile_modules(env, {"Hammer": source}, destination, plugin,
                                     jobs=1, memory_mb=512, dependencies=dependencies)["compiled_now"]
    assert compile({"base": "first"}) == 1
    assert compile({"base": "first"}) == 0
    assert compile({"base": "changed transitive module"}) == 1
    sidecar.write_text("changed direct import")
    assert compile({"base": "changed transitive module"}) == 1

    fallback = tmp_path / "fallback"
    (fallback / "Aggregate").mkdir(parents=True)
    (fallback / "Aggregate.lean").write_text("import External\n")
    (fallback / "External.lean").write_text("must reuse the existing compiled external module")
    (source / "Hammer.lean").write_text("import Aggregate\n")
    result = build.compile_modules(env, {"Hammer": source}, destination, plugin,
        jobs=1, memory_mb=512, dependencies={}, fallback_sources={"extra": fallback})
    assert result["compiled_now"] == 2
    assert result["external_modules"] == ["External"]
    assert not (destination / "staged/External.lean").exists()


def test_revalidation_copies_artifacts_without_mutating_parent(verified_run, monkeypatch):
    parent, result, _ = verified_run
    env = SimpleNamespace(lean_path="original-libraries", describe=lambda: {"base": "same"})
    result["base_hammer"]["build_inputs"]["environment_sha256"] = build.digest(env.describe())
    build.write(parent / "result.json", result)
    original = build.artifact_inventory(parent)
    destination = parent.parent / (parent.name + "-validation")
    monkeypatch.setenv("N1_CLOUD_BUILD", "1")
    monkeypatch.setattr(build.lean, "resolve_environment", lambda path: env)
    monkeypatch.setattr(build.dataclasses, "replace", lambda env, **kwargs: SimpleNamespace(**kwargs))
    def finish(args, env, target, base, native, compiled):
        (target / "lib/Hammer.olean").write_text("fresh compilation")
        return {"complete": True}
    monkeypatch.setattr(build, "finish_build", finish)
    checked = build.revalidate(SimpleNamespace(destination=destination, revalidate_from=parent,
        revalidate_helper=PATH, environment=parent / "unused.json", memory_mb=512))
    assert build.artifact_inventory(parent) == original
    assert checked["revalidation"]["native_recompiled"] is False
    assert checked["revalidation"]["parent_result_sha256"] == build.file_digest(parent / "result.json")
    assert (parent / "lib/Hammer.olean").stat().st_ino != (destination / "lib/Hammer.olean").stat().st_ino
