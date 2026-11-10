"""Real process concurrency over synthetic packages; no Lean executable is invoked."""
import fcntl
import multiprocessing
import os
from pathlib import Path

import pytest

from n import packages, registry

from n.jsonio import read, write

from test_registry import mocked_check, unsigned_receipt


def _install_worker(package, root, result, attempting, entered, hold_phase=None, held=None, release=None,
                    trust_receipt=True):
    original_flock, original_index, original_write = fcntl.flock, registry._index, registry.write

    def lock(descriptor, operation):
        if operation == fcntl.LOCK_EX:
            attempting.set()
        return original_flock(descriptor, operation)

    def pause(phase):
        if phase == hold_phase:
            held.set()
            if not release.wait(15):
                raise RuntimeError("test did not release installer")

    def index(path):
        value = original_index(path)
        entered.set()
        pause("index-read")
        return value

    def write(path, value):
        original_write(path, value)
        if Path(path).name.startswith(".index-"):
            pause("index-write")

    fcntl.flock, registry._index, registry.write = lock, index, write
    try:
        entry = registry.install(Path(package), Path(root), trust_receipt=trust_receipt)
        result.put({"entry": entry})
    except Exception as error:
        result.put({"error": type(error).__name__, "message": str(error)})


def _hold_lock(root, held, release):
    with registry._install_lock(Path(root)):
        held.set()
        release.wait(15)


@pytest.fixture
def processes(monkeypatch, tmp_path):
    monkeypatch.setenv("N1_LOCAL_CHECKS", str(tmp_path / "private-local-checks"))
    context = multiprocessing.get_context("spawn")
    children = []
    arguments_in_use = []

    def start(target, *arguments):
        # Spawn must rebuild each semaphore before its parent reference is collected.
        arguments_in_use.append(arguments)
        process = context.Process(target=target, args=arguments)
        process.start()
        children.append(process)
        return process

    yield context, start
    for process in children:
        if process.is_alive():
            process.terminate()
        process.join(5)


def _result(process, output):
    process.join(15)
    assert not process.is_alive(), "installer did not release/acquire the registry lock"
    assert process.exitcode == 0
    return output.get(timeout=2)


@pytest.mark.parametrize("same_package", [False, True])
@pytest.mark.parametrize("hold_phase", ["index-read", "index-write"])
def test_concurrent_installs_share_one_index_transaction(package, source, tmp_path, processes,
                                                       same_package, hold_phase):
    unsigned_receipt(package)
    second = package
    if not same_package:
        second = tmp_path / "second"
        packages.import_archive(source, second, "second")
        unsigned_receipt(second)
    context, start = processes
    root = tmp_path / "registry"
    output = context.Queue()
    held, release = context.Event(), context.Event()
    first = start(_install_worker, package, root, output, context.Event(), context.Event(),
                  hold_phase, held, release)
    assert held.wait(10), "first installer did not enter its transaction"
    second_attempting, second_entered = context.Event(), context.Event()
    competitor = start(_install_worker, second, root, output, second_attempting, second_entered)
    assert second_attempting.wait(10), "second installer did not attempt its lock"
    assert not second_entered.wait(0.15), "second installer read the index before the first committed"
    release.set()
    results = [_result(first, output), _result(competitor, output)]
    assert all("entry" in result for result in results), results
    statuses = sorted(result["entry"]["status"] for result in results)
    assert statuses == (["already installed", "installed"] if same_package else ["installed", "installed"])
    entries = registry.entries(root, verify=True)
    assert len(entries) == (1 if same_package else 2)
    assert all(entry["verified_now"] for entry in entries)
    assert {entry["name"] for entry in entries} == ({"synthetic"} if same_package else {"synthetic", "second"})
    assert (root / registry.INSTALL_LOCK).is_file()


def test_exception_releases_the_registry_lock(package, tmp_path, monkeypatch, processes):
    unsigned_receipt(package)
    root = tmp_path / "registry"

    def fail(path):
        raise RuntimeError("injected index failure")

    monkeypatch.setattr(registry, "_index", fail)
    with pytest.raises(RuntimeError, match="injected index failure"):
        registry.install(package, root, trust_receipt=True)
    inode = (root / registry.INSTALL_LOCK).stat().st_ino
    context, start = processes
    output = context.Queue()
    child = start(_install_worker, package, root, output, context.Event(), context.Event())
    result = _result(child, output)
    assert result.get("entry", {}).get("status") == "installed", result
    assert (root / registry.INSTALL_LOCK).stat().st_ino == inode


def test_process_death_releases_the_persistent_lock(package, tmp_path, processes):
    unsigned_receipt(package)
    context, start = processes
    root = tmp_path / "registry"
    held = context.Event()
    holder = start(_hold_lock, root, held, context.Event())
    assert held.wait(10)
    inode = (root / registry.INSTALL_LOCK).stat().st_ino
    holder.terminate()
    holder.join(5)
    output = context.Queue()
    child = start(_install_worker, package, root, output, context.Event(), context.Event())
    result = _result(child, output)
    assert result.get("entry", {}).get("status") == "installed", result
    assert (root / registry.INSTALL_LOCK).stat().st_ino == inode


@pytest.mark.parametrize("kind", ["symlink", "dangling", "directory", "fifo", "hardlink"])
def test_install_refuses_unsafe_lock_paths(package, tmp_path, processes, kind):
    unsigned_receipt(package)
    root = tmp_path / "registry"
    root.mkdir()
    lock = root / registry.INSTALL_LOCK
    external = tmp_path / "external"
    if kind != "dangling":
        external.write_text("unchanged")
    if kind in ("symlink", "dangling"):
        lock.symlink_to(external)
    elif kind == "directory":
        lock.mkdir()
    elif kind == "fifo":
        os.mkfifo(lock)
    else:
        os.link(external, lock)
    with pytest.raises(ValueError, match="symbolic link|regular file"):
        registry.install(package, root, trust_receipt=True)
    assert not (root / "index.json").exists() and not (root / "packages").exists()
    if kind == "dangling":
        assert not external.exists()
    else:
        assert external.read_text() == "unchanged"


def test_waiter_refuses_a_replaced_lock_inode(package, tmp_path, processes):
    unsigned_receipt(package)
    context, start = processes
    root = tmp_path / "registry"
    output, attempted, entered = context.Queue(), context.Event(), context.Event()
    with registry._install_lock(root):
        child = start(_install_worker, package, root, output, attempted, entered)
        assert attempted.wait(10)
        assert not entered.wait(0.1)
        lock = root / registry.INSTALL_LOCK
        lock.unlink()
        lock.touch(mode=0o600)
    result = _result(child, output)
    assert result.get("error") == "ValueError" and "same single-link regular file" in result["message"]
    assert not entered.is_set() and not (root / "index.json").exists()


def test_waiter_rechecks_local_admission_under_the_lock(package, tmp_path, monkeypatch, processes):
    mocked_check(package, monkeypatch)
    context, start = processes
    root = tmp_path / "registry"
    output, attempted, entered = context.Queue(), context.Event(), context.Event()
    with registry._install_lock(root):
        child = start(_install_worker, package, root, output, attempted, entered, None, None, None, False)
        assert attempted.wait(10), "installer did not finish its initial local trust preflight"
        assert not entered.wait(0.1)
        for record in (tmp_path / "private-local-checks").iterdir():
            record.unlink()
    result = _result(child, output)
    assert result.get("error") == "LeanError" and "no trusted local execution" in result["message"]
    assert not (root / "index.json").exists() and not (root / "packages").exists()


def test_waiter_rejects_a_changed_source_receipt(package, tmp_path, processes):
    unsigned_receipt(package)
    context, start = processes
    root = tmp_path / "registry"
    output, attempted, entered = context.Queue(), context.Event(), context.Event()
    with registry._install_lock(root):
        child = start(_install_worker, package, root, output, attempted, entered)
        assert attempted.wait(10)
        assert not entered.wait(0.1)
        path = package / "checks" / "receipt.json"
        receipt = read(path)
        receipt["finished"] = "2099-01-01T00:00:00Z"
        write(path, receipt)
    result = _result(child, output)
    assert result.get("error") == "LeanError" and "changed while waiting" in result["message"]
    assert not (root / "index.json").exists() and not (root / "packages").exists()
