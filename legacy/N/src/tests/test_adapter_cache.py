"""The adapter cache binds Lean module sidecars as well as public .olean files."""
import subprocess
from pathlib import Path

import pytest

from n import lean
from n.jsonio import read, write


@pytest.fixture
def cached_adapter(monkeypatch, tmp_path):
    source = tmp_path / "source"
    source.mkdir()
    (source / "KernelArchive.lean").write_text("module\npublic import Lean\n")
    (source / "build.sh").write_text("# mocked build; no Lean process is launched\n")
    monkeypatch.setattr(lean, "ADAPTER", source)
    monkeypatch.setattr(lean, "BUILD", tmp_path / "build")
    monkeypatch.setattr(lean, "SOURCES", ("KernelArchive.lean", "build.sh"))
    artifacts = {"KernelArchive" + suffix: suffix.encode() for suffix in
                 (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")}
    builds = []

    def build(command, *, stdout, **kwargs):
        builds.append(command)
        library = Path(command[-1])
        library.mkdir()
        for name, contents in artifacts.items():
            (library / name).write_bytes(contents)
        stdout.write("PASS mocked adapter control\n")
        return subprocess.CompletedProcess(command, 0)

    monkeypatch.setattr(lean.subprocess, "run", build)
    env = lean.Environment("unused", "test version", "unused", "", {}, "test")
    adapter = lean.ensure_adapter(env)
    return env, adapter, artifacts, builds


def test_adapter_cache_records_and_reuses_all_module_sidecars(cached_adapter):
    env, adapter, artifacts, builds = cached_adapter
    assert set(adapter.record["artifacts"]) == set(artifacts)
    assert adapter.record["format"] == lean.ADAPTER_FORMAT
    assert lean.ensure_adapter(env).record == adapter.record
    assert len(builds) == 1


@pytest.mark.parametrize("suffix", [".olean.private", ".olean.server", ".ir", ".ir.sig"])
@pytest.mark.parametrize("mutation", ["change", "remove", "unrecord"])
def test_adapter_cache_rejects_changed_missing_or_unrecorded_sidecars(cached_adapter, suffix, mutation):
    env, adapter, _, builds = cached_adapter
    name = "KernelArchive" + suffix
    path = adapter.lib / name
    if mutation == "change":
        path.write_bytes(b"changed")
    elif mutation == "remove":
        path.unlink()
    else:
        record = read(adapter.directory / "adapter.json")
        del record["artifacts"][name]
        write(adapter.directory / "adapter.json", record)
    with pytest.raises(lean.LeanError):
        lean.ensure_adapter(env)
    assert len(builds) == 1


def test_adapter_cache_rejects_unexpected_compiled_files(cached_adapter):
    env, adapter, _, _ = cached_adapter
    (adapter.lib / "Injected.olean").write_bytes(b"unexpected")
    with pytest.raises(lean.LeanError):
        lean.ensure_adapter(env)


def test_adapter_cache_rejects_unbound_legacy_format(cached_adapter):
    env, adapter, _, _ = cached_adapter
    record = read(adapter.directory / "adapter.json")
    record["format"] = "n1.lean-adapter-build.v1"
    record["oleans"] = {"KernelArchive.olean": record["artifacts"]["KernelArchive.olean"]}
    del record["artifacts"]
    write(adapter.directory / "adapter.json", record)
    with pytest.raises(lean.LeanError):
        lean.ensure_adapter(env)
