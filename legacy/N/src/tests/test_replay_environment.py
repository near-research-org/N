import copy
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace

import pytest

from conftest import adapter_description, reports_for
from n import lean
from n.jsonio import digest, file_digest, write


@pytest.fixture
def native_environment(tmp_path, monkeypatch):
    compiler = tmp_path / "bounded-lean"
    compiler.write_text("#!/bin/sh\nexec /pinned/bin/lean \"$@\"\n")
    compiler.chmod(0o755)
    wrapper = tmp_path / "solver-lean"
    wrapper.write_text(f"#!/bin/sh\nexec {compiler} --plugin=solver.so \"$@\"\n")
    wrapper.chmod(0o755)
    version = "Lean (version 4.34.1, test)"
    prefix = str(tmp_path / "sysroot")
    settings = {"replay_lean": str(compiler), "replay_lean_sha256": file_digest(compiler)}
    record = {"lean": str(wrapper), "LEAN_PATH": "/solver/modules", "leanhammer": settings}
    env = lean.Environment(str(wrapper), version, prefix, record["LEAN_PATH"], record, "test")
    monkeypatch.setattr(lean, "_capture", lambda cmd: version if cmd[-1] == "--version" else prefix)
    return env


def test_ordinary_environment_is_unchanged(native_environment, monkeypatch):
    env = replace(native_environment, record={})
    monkeypatch.setattr(lean, "_capture", lambda _: pytest.fail("No compiler probe is needed"))
    assert lean.replay_environment(env) is env


def derived_environment(env):
    record = {"kind": "source-build", "lean": env.lean, "lean_version": env.version,
              "LEAN_PATH": env.lean_path, "parent_environment": copy.deepcopy(env.describe())}
    if "leanhammer" in env.record:
        record["leanhammer"] = copy.deepcopy(env.record["leanhammer"])
    return replace(env, record=record, source="derived build fixture")


@pytest.mark.parametrize("depth", [1, 2])
def test_native_build_lineage_with_lost_top_level_settings_requires_rebuild(native_environment, depth):
    env = native_environment
    for _ in range(depth):
        env = derived_environment(env)
        env.record.pop("leanhammer", None)
    with pytest.raises(lean.LeanError, match="lost its replay compiler settings; rebuild"):
        lean.replay_environment(env)


@pytest.mark.parametrize("change", ["parent", "digest", "lean", "lean_version", "lean_prefix", "native-settings"])
def test_native_build_lineage_rejects_malformed_or_changed_parent(native_environment, change):
    env = derived_environment(native_environment)
    parent = env.record["parent_environment"]
    if change == "parent":
        env.record["parent_environment"] = []
    elif change == "digest":
        parent["record_sha256"] = "0" * 64
    elif change == "native-settings":
        env.record["leanhammer"]["replay_lean_sha256"] = "0" * 64
    else:
        parent[change] = "changed"
    with pytest.raises(lean.LeanError, match="parent"):
        lean.replay_environment(env)


def test_native_replay_keeps_bounded_compiler_without_plugin_or_extra_imports(native_environment):
    replay = lean.replay_environment(native_environment)
    assert replay.lean == native_environment.record["leanhammer"]["replay_lean"]
    assert replay.lean != native_environment.lean
    assert replay.prefix == native_environment.prefix
    assert replay.version == native_environment.version
    assert replay.lean_path == ""
    assert replay.record["kind"] == "kernel-replay"
    assert replay.record["lean_sha256"] == file_digest(Path(replay.lean))


def test_native_replay_records_configured_and_resolved_paths(native_environment, monkeypatch, tmp_path):
    compiler = native_environment.record["leanhammer"]["replay_lean"]
    compiler_alias = tmp_path / "compiler-alias"
    compiler_alias.symlink_to(compiler)
    native_environment.record["leanhammer"]["replay_lean"] = str(compiler_alias)
    Path(native_environment.prefix).mkdir()
    sysroot_alias = tmp_path / "sysroot-alias"
    sysroot_alias.symlink_to(native_environment.prefix, target_is_directory=True)
    monkeypatch.setattr(lean, "_capture", lambda cmd:
                        native_environment.version if cmd[-1] == "--version" else str(sysroot_alias))
    replay = lean.replay_environment(native_environment)
    assert replay.lean == compiler
    assert replay.record["configured_lean"] == str(compiler_alias)
    assert replay.prefix == native_environment.prefix


@pytest.mark.parametrize("change", ["missing", "malformed", "same-wrapper", "edited-compiler", "bad-hash"])
def test_native_replay_rejects_unbound_compiler(native_environment, change):
    settings = native_environment.record["leanhammer"]
    if change == "missing":
        settings.pop("replay_lean")
    elif change == "malformed":
        native_environment.record["leanhammer"] = []
    elif change == "same-wrapper":
        settings.update(replay_lean=native_environment.lean,
                        replay_lean_sha256=file_digest(Path(native_environment.lean)))
    elif change == "edited-compiler":
        Path(settings["replay_lean"]).write_text("changed")
    else:
        settings["replay_lean_sha256"] = "0" * 64
    with pytest.raises(lean.LeanError):
        lean.replay_environment(native_environment)


@pytest.mark.parametrize("mismatch", ["--version", "--print-prefix"])
def test_native_replay_rejects_another_toolchain(native_environment, monkeypatch, mismatch):
    def capture(command):
        if command[-1] == mismatch:
            return "different toolchain"
        return native_environment.version if command[-1] == "--version" else native_environment.prefix
    monkeypatch.setattr(lean, "_capture", capture)
    with pytest.raises(lean.LeanError, match="same Lean version and sysroot"):
        lean.replay_environment(native_environment)


def test_native_adapter_build_and_cache_use_only_bound_compiler(native_environment, monkeypatch, tmp_path):
    monkeypatch.setattr(lean, "BUILD", tmp_path / "build")
    calls = []

    def compile_adapter(command, *, env, stdout, stderr):
        calls.append(env["N_LEAN"])
        lib = Path(command[-1])
        lib.mkdir()
        for source in lean.SOURCES:
            if source.endswith(".lean"):
                (lib / Path(source).with_suffix(".olean").name).write_text("fixture artifact")
        stdout.write("PASS simulated-control\n")
        return SimpleNamespace(returncode=0)

    monkeypatch.setattr(lean.subprocess, "run", compile_adapter)
    adapter = lean.ensure_adapter(native_environment)
    compiler = native_environment.record["leanhammer"]["replay_lean"]
    assert calls == [compiler]
    assert adapter.record["lean"] == compiler
    assert adapter.describe()["kernel_compiler"] == {
        "lean": compiler, "sha256": file_digest(Path(compiler))}
    assert lean.ensure_adapter(native_environment).directory == adapter.directory
    assert calls == [compiler]
    ordinary = replace(native_environment, record={})
    ordinary_adapter = lean.ensure_adapter(ordinary)
    assert ordinary_adapter.directory != adapter.directory
    assert calls == [compiler, ordinary.lean]


@pytest.fixture
def native_receipt(native_environment, package, monkeypatch):
    calls = []
    compiler = native_environment.record["leanhammer"]["replay_lean"]
    description = adapter_description() | {
        "kernel_compiler": {"lean": compiler, "sha256": file_digest(Path(compiler))}}

    def ensure_adapter(env):
        assert env.lean == compiler and env.lean_path == ""
        return SimpleNamespace(describe=lambda: description)

    audit, replay = reports_for(package)

    def run_script(env, adapter, script, arguments, log_path, **options):
        calls.append((script, env.lean, env.lean_path))
        write(arguments[1], audit if script == "Audit.lean" else replay)
        log_path.write_text("simulated execution for routing test")
        return {"exit_code": 0, "command": [env.lean, "--run", script],
                "log_sha256": file_digest(log_path)}

    monkeypatch.setattr(lean, "ensure_adapter", ensure_adapter)
    monkeypatch.setattr(lean, "run_script", run_script)
    monkeypatch.setattr(lean.trust, "record_local_check", lambda *args: None)
    receipt = lean.check(package, native_environment)
    assert calls == [("Audit.lean", native_environment.lean, native_environment.lean_path),
                     ("Replay.lean", compiler, "")]
    return package, receipt


def test_native_check_records_separate_replay_and_compiler(native_receipt):
    package, receipt = native_receipt
    assert receipt["complete"]
    assert receipt["replay_environment"]["LEAN_PATH"] == ""
    checked = lean.verify_receipt(package)[1]
    assert checked["complete"] and checked["replay_environment"] == receipt["replay_environment"]


@pytest.mark.parametrize("change", ["plugin-command", "wrapper-command", "extra-imports",
                                    "missing-provenance", "wrong-adapter-compiler", "edited-record"])
def test_native_receipt_rejects_inconsistent_replay_provenance(native_receipt, change):
    package, receipt = native_receipt
    if change == "plugin-command":
        receipt["runs"]["replay"]["command"].insert(1, "--plugin=solver.so")
    elif change == "wrapper-command":
        receipt["runs"]["replay"]["command"][0] = receipt["environment"]["lean"]
    elif change == "extra-imports":
        receipt["replay_environment"]["LEAN_PATH"] = "/solver/modules"
    elif change == "missing-provenance":
        del receipt["replay_environment"]
    elif change == "wrong-adapter-compiler":
        receipt["adapter"]["kernel_compiler"]["lean"] = receipt["environment"]["lean"]
    else:
        receipt["replay_environment"]["record"]["lean"] = "/another/compiler"
        receipt["replay_environment"]["record_sha256"] = digest(receipt["replay_environment"]["record"])
    write(package / "checks/receipt.json", receipt)
    with pytest.raises(lean.LeanError, match="separate plugin-free kernel replay"):
        lean.verify_receipt(package)


@pytest.mark.parametrize("rebind", [False, True])
def test_native_receipt_cannot_drop_marker_and_keep_replay_provenance(native_receipt, rebind):
    package, receipt = native_receipt
    del receipt["environment"]["record"]["leanhammer"]
    if rebind:
        receipt["environment"]["record_sha256"] = digest(receipt["environment"]["record"])
    write(package / "checks/receipt.json", receipt)
    with pytest.raises(lean.LeanError, match="environment digest|without its native source environment"):
        lean.verify_receipt(package)


def test_receipt_cannot_hide_native_ancestor_as_an_ordinary_derived_environment(native_receipt):
    package, receipt = native_receipt
    source = receipt["environment"]
    source["record"] = {"kind": "source-build", "lean": source["lean"],
                        "parent_environment": copy.deepcopy(source)}
    source["record_sha256"] = digest(source["record"])
    del receipt["replay_environment"]
    write(package / "checks/receipt.json", receipt)
    with pytest.raises(lean.LeanError, match="lost its replay compiler settings; rebuild"):
        lean.verify_receipt(package)


def test_receipt_configured_alias_does_not_replace_recorded_executable(native_receipt):
    package, receipt = native_receipt
    replay = receipt["replay_environment"]
    receipt["environment"]["record"]["leanhammer"]["replay_lean"] = "configured-compiler-alias"
    receipt["environment"]["record_sha256"] = digest(receipt["environment"]["record"])
    replay["record"]["configured_lean"] = "configured-compiler-alias"
    replay["record_sha256"] = digest(replay["record"])
    write(package / "checks/receipt.json", receipt)
    assert lean.verify_receipt(package)[1]["complete"]
