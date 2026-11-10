"""Package admission requires consistent receipts and an explicit source of producer trust."""
from __future__ import annotations

import fcntl
import os
import re
import shutil
import stat
import tempfile
from contextlib import contextmanager
from pathlib import Path

from . import lean, packages, trust
from .jsonio import file_digest, read, write

INDEX = "index.json"
INSTALL_LOCK = ".install.lock"


def root(path: Path | None = None) -> Path:
    if path is not None:
        return path
    return Path(os.environ.get("N1_REGISTRY") or lean.BUILD / "registry")


def _index(registry: Path) -> dict:
    path = _checked_path(registry, INDEX)
    if not path.exists():
        return {"format": "n1.registry.v1", "packages": []}
    if not path.is_file():
        raise ValueError(f"Registry index is not a regular file: {path}")
    index = read(path)
    if (not isinstance(index, dict) or index.get("format") != "n1.registry.v1"
            or not isinstance(index.get("packages"), list)):
        raise ValueError(f"Unknown registry index: {path}")
    seen = set()
    for entry in index["packages"]:
        if not isinstance(entry, dict):
            raise ValueError("Malformed registry entry")
        if not isinstance(entry.get("trust", {}), dict):
            raise ValueError("Malformed registry trust decision")
        expected = _package_path(entry.get("name"), entry.get("package_sha256"))
        if entry.get("path") != expected:
            raise ValueError("Registry entry path is not its canonical package path")
        _checked_path(registry, expected)
        if (not isinstance(entry.get("receipt_sha256"), str)
                or not re.fullmatch(r"[0-9a-f]{64}", entry["receipt_sha256"])
                or not isinstance(entry.get("installed"), str)):
            raise ValueError("Malformed registry receipt digest or installation time")
        if entry["package_sha256"] in seen:
            raise ValueError("Duplicate registry package digest")
        seen.add(entry["package_sha256"])
    return index


def _package_path(name: str, package_sha256: str) -> str:
    packages.validate_name(name)
    if not isinstance(package_sha256, str) or not re.fullmatch(r"[0-9a-f]{64}", package_sha256):
        raise ValueError("Invalid registry package digest")
    return f"packages/{name}/{package_sha256}"


def _checked_path(registry: Path, relative: str) -> Path:
    """Refuse redirects in registry-owned paths, including dangling symbolic links.

    The configured registry's parent is selected by the caller; the registry itself and
    every existing component below it must be ordinary directories or regular files.
    This assumes no concurrent hostile writer with access to the registry directory.
    """
    if (Path(relative).is_absolute() or "\\" in relative
            or any(part in ("", ".", "..") for part in relative.split("/"))):
        raise ValueError("Invalid registry-relative path")
    paths = [registry]
    for part in relative.split("/"):
        paths.append(paths[-1] / part)
    for index, path in enumerate(paths):
        if path.is_symlink():
            raise ValueError(f"Registry path must not be a symbolic link: {path}")
        if path.exists():
            if index < len(paths) - 1 and not path.is_dir():
                raise ValueError(f"Registry parent is not a directory: {path}")
            if index == len(paths) - 1 and not (path.is_file() or path.is_dir()):
                raise ValueError(f"Registry path is not a regular file or directory: {path}")
    return paths[-1]


def _lock_inode(descriptor: int, path: Path):
    opened = os.fstat(descriptor)
    try:
        named = path.lstat()
    except FileNotFoundError as error:
        raise ValueError("Registry install lock disappeared while waiting") from error
    if (not stat.S_ISREG(opened.st_mode) or opened.st_nlink != 1
            or not stat.S_ISREG(named.st_mode)
            or (opened.st_dev, opened.st_ino) != (named.st_dev, named.st_ino)):
        raise ValueError("Registry install lock must remain the same single-link regular file")


@contextmanager
def _install_lock(registry: Path):
    """Serialize cooperating installers on macOS/Linux; retain the lock inode forever.

    The OS releases flock on descriptor close or process exit. Never unlink this file:
    waiters must all lock the same inode. This is advisory locking on one filesystem,
    not a crash-recovery transaction or protection against a hostile local writer.
    """
    path = _checked_path(registry, INSTALL_LOCK)
    if path.exists() and not path.is_file():
        raise ValueError(f"Registry install lock is not a regular file: {path}")
    registry.mkdir(parents=True, exist_ok=True)
    path = _checked_path(registry, INSTALL_LOCK)
    descriptor = os.open(path, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW | os.O_CLOEXEC | os.O_NONBLOCK, 0o600)
    try:
        _lock_inode(descriptor, path)
        while True:
            try:
                fcntl.flock(descriptor, fcntl.LOCK_EX)
                break
            except InterruptedError:
                continue
        try:
            _checked_path(registry, INSTALL_LOCK)
            _lock_inode(descriptor, path)
            yield
        finally:
            fcntl.flock(descriptor, fcntl.LOCK_UN)
    finally:
        os.close(descriptor)


IMMUTABLE = {*packages.ARTIFACTS, *(name + packages.COMPRESSED for name in packages.ARTIFACTS), "manifest.json"}


def _source_paths(source: Path) -> list[Path]:
    paths = sorted(source.rglob("*"))
    for path in [source, *paths]:
        mode = path.lstat().st_mode
        if not (stat.S_ISREG(mode) or stat.S_ISDIR(mode)):
            raise ValueError(f"Package tree contains a symbolic link or special file: {path}")
    return paths


def _link_tree(source: Path, destination: Path):
    """Copy a package, hard-linking its digest-checked artifacts where the file system allows
    (they are large and any change to them fails validation); copy everything else."""
    for path in _source_paths(source):
        relative = path.relative_to(source)
        if any(part.startswith(".") for part in relative.parts):
            continue
        target = destination / relative
        if path.is_dir():
            target.mkdir(parents=True, exist_ok=True)
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        if str(relative) in IMMUTABLE:
            try:
                os.link(path, target)
                continue
            except OSError:
                pass
        shutil.copy2(path, target)


def _entry(package: Path, manifest: dict, receipt: dict, registry: Path, admission: dict) -> dict:
    return {
        "name": manifest["name"], "package_sha256": manifest["package_sha256"],
        "archive_sha256": manifest["archive_sha256"], "library": manifest["library"],
        "space": manifest["space"], "modules": manifest["modules"], "roots": receipt["roots"],
        "roots_count": receipt["roots_count"], "counts": manifest["counts"],
        "declarations_checked": receipt["declarations_checked"], "theorems_checked": receipt["theorems_checked"],
        "axioms": receipt["axioms"], "contains_sorryAx": receipt["contains_sorryAx"],
        "verification": receipt["verification"], "lean_version": receipt["lean_version"],
        "trust": admission,
        "receipt_sha256": file_digest(package / "checks" / lean.RECEIPT),
        "stored_bytes": packages.stored_bytes(package), "path": str(package.relative_to(registry)),
        "installed": lean.now(),
    }


def install(package: Path, registry: Path | None = None, *, trust_receipt: bool = False) -> dict:
    """Install after a successful local check, or explicit trust in an external producer.

    The override records a trust decision; it does not authenticate the unsigned reports
    or assert that Lean executed locally. Portable receipt consistency alone is insufficient.
    """
    registry = root(registry)
    _source_paths(package)
    manifest, receipt = lean.verify_receipt(package)
    # Refuse unauthenticated input before creating a registry. Admission is checked again
    # under the lock; this preflight grants no authority to mutate shared registry state.
    receipt_sha256, _ = _admission(package, manifest, receipt, trust_receipt=trust_receipt)
    with _install_lock(registry):
        return _install_locked(package, registry, manifest, receipt, receipt_sha256,
                               trust_receipt=trust_receipt)


def _admission(package: Path, manifest: dict, receipt: dict, *, trust_receipt: bool) -> tuple[str, dict]:
    receipt_sha256 = file_digest(package / "checks" / lean.RECEIPT)
    admission = trust.local_check(package, manifest, receipt)
    if admission is None:
        if not trust_receipt:
            raise lean.LeanError("Unsigned receipt has no trusted local execution record; run `n check` "
                                 "first, or explicitly trust its producer with --trust-receipt")
        admission = {"kind": "explicit-producer-trust", "package_sha256": manifest["package_sha256"],
                     "receipt_sha256": receipt_sha256}
    return receipt_sha256, admission


def _install_locked(package: Path, registry: Path, manifest: dict, receipt: dict,
                    expected_receipt_sha256: str, *, trust_receipt: bool) -> dict:
    destination = _checked_path(registry, _package_path(manifest["name"], manifest["package_sha256"]))
    index = _index(registry)
    if file_digest(package / "checks" / lean.RECEIPT) != expected_receipt_sha256:
        raise lean.LeanError("Package receipt changed while waiting for the registry install lock")
    receipt_sha256, admission = _admission(package, manifest, receipt, trust_receipt=trust_receipt)
    status = "installed"
    for entry in index["packages"]:
        if entry["package_sha256"] == manifest["package_sha256"] and (registry / entry["path"]).is_dir():
            if entry["receipt_sha256"] == receipt_sha256 and entry.get("trust") == admission:
                installed = registry / entry["path"]
                installed_manifest, _ = lean.verify_receipt(installed)
                if (installed_manifest != manifest
                        or file_digest(installed / "checks" / lean.RECEIPT) != receipt_sha256):
                    raise lean.LeanError("Installed package differs from its registry entry")
                return {**entry, "status": "already installed"}
            status = "reinstalled with a newer receipt"
    if destination.exists() and status == "installed":
        raise ValueError(f"Unindexed registry directory exists: {destination}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".install-", dir=destination.parent) as temporary:
        stage = Path(temporary) / "package"
        _link_tree(package, stage)
        staged_manifest, _ = lean.verify_receipt(stage)
        if (staged_manifest != manifest
                or file_digest(stage / "checks" / lean.RECEIPT) != receipt_sha256):
            raise lean.LeanError("Package or receipt changed while it was copied")
        if destination.exists():
            destination.rename(Path(temporary) / "replaced")
        stage.rename(destination)
    entry = _entry(destination, manifest, receipt, registry, admission)
    index["packages"] = [e for e in index["packages"] if e["package_sha256"] != manifest["package_sha256"]]
    index["packages"].append(entry)
    index["packages"].sort(key=lambda e: (e["name"], e["installed"]))
    registry.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(prefix=".index-", suffix=".json", dir=registry,
                                     delete=False) as temporary:
        temporary_index = Path(temporary.name)
    try:
        write(temporary_index, index)
        temporary_index.replace(_checked_path(registry, INDEX))
    finally:
        temporary_index.unlink(missing_ok=True)
    return {**entry, "status": status}


def entries(registry: Path | None = None, *, verify: bool = False) -> list[dict]:
    registry = root(registry)
    result = []
    for entry in _index(registry)["packages"]:
        item = dict(entry)
        if verify:
            try:
                package = registry / entry["path"]
                manifest, receipt = lean.verify_receipt(package)
                if manifest["package_sha256"] != entry["package_sha256"]:
                    raise lean.LeanError("Installed package differs from its registry entry")
                receipt_sha256 = file_digest(package / "checks" / lean.RECEIPT)
                admission = entry.get("trust", {})
                if (entry["receipt_sha256"] != receipt_sha256
                        or admission.get("receipt_sha256") != receipt_sha256
                        or admission.get("package_sha256") != manifest["package_sha256"]):
                    raise lean.LeanError("Registry admission does not bind this receipt")
                if admission.get("kind") == "local-lean-check":
                    if trust.local_check(package, manifest, receipt) != admission:
                        raise lean.LeanError("No matching trusted local execution record")
                elif admission.get("kind") != "explicit-producer-trust":
                    raise lean.LeanError("No producer trust decision for this receipt")
                item["verified_now"] = True
            except (ValueError, OSError, lean.LeanError) as error:
                item["verified_now"] = False
                item["error"] = str(error)
        result.append(item)
    return result
