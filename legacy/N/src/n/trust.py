"""Local execution provenance, separate from portable, unsigned receipt consistency.

Only the trusted check orchestration writes these records after running Lean. Digests
bind that local observation to exact artifacts; they do not authenticate remote reports.
The current OS user and code running as that user are trusted. Imported package content
must never be copied into this private, external-to-package state directory.
"""
from __future__ import annotations

import hashlib
import os
import re
import stat
import tempfile
from pathlib import Path

from . import packages
from .jsonio import digest, dumps, file_digest, read, write


def _state(package: Path, *, create: bool = False) -> Path:
    path = Path(os.environ.get("N1_LOCAL_CHECKS") or packages.PROJECT / ".build" / "local-checks")
    if path.resolve().is_relative_to(package.resolve()):
        raise ValueError("Local execution records must be stored outside the package")
    if path.is_symlink():
        raise ValueError("Local execution state must not be a symbolic link")
    if create:
        path.mkdir(parents=True, exist_ok=True, mode=0o700)
    if path.exists():
        _private(path, directory=True)
    return path


def _private(path: Path, *, directory: bool = False):
    info = path.lstat()
    correct_kind = stat.S_ISDIR(info.st_mode) if directory else stat.S_ISREG(info.st_mode)
    if not correct_kind or info.st_uid != os.getuid() or info.st_mode & 0o077:
        raise ValueError(f"Local execution state must be private and owned by this user: {path}")


def _binding(package: Path, manifest: dict, receipt: dict) -> dict:
    package_sha256 = manifest["package_sha256"]
    if not isinstance(package_sha256, str) or not re.fullmatch(r"[0-9a-f]{64}", package_sha256):
        raise ValueError("Invalid package digest for local execution record")
    receipt_sha256 = file_digest(package / "checks" / "receipt.json")
    return {"format": "n1.local-execution.v1", "kind": "local-lean-check",
            "package_sha256": package_sha256, "receipt_sha256": receipt_sha256,
            "adapter_sha256": digest(receipt["adapter"]),
            "environment_sha256": digest(receipt["environment"])}


def _record_path(state: Path, binding: dict) -> Path:
    return state / f"{binding['package_sha256']}-{binding['receipt_sha256']}.json"


def record_local_check(package: Path, manifest: dict, receipt: dict) -> dict:
    """Record an actual successful run; caller must have executed the trusted checker.

    Receipt validation alone MUST NOT call this function. It asserts local provenance,
    which cannot be inferred from the unsigned files in an incoming package.
    """
    if receipt.get("complete") is not True:
        raise ValueError("Cannot record an unsuccessful local Lean check")
    binding = _binding(package, manifest, receipt)
    expected = hashlib.sha256((dumps(receipt) + "\n").encode()).hexdigest()
    if binding["receipt_sha256"] != expected:
        raise ValueError("Receipt changed before local execution was recorded")
    state = _state(package, create=True)
    destination = _record_path(state, binding)
    if destination.exists() or destination.is_symlink():
        _private(destination)
    with tempfile.NamedTemporaryFile(prefix=".execution-", dir=state, delete=False) as stream:
        temporary = Path(stream.name)
    try:
        write(temporary, binding)
        temporary.replace(destination)
    finally:
        temporary.unlink(missing_ok=True)
    return binding


def local_check(package: Path, manifest: dict, receipt: dict) -> dict | None:
    """Return matching trusted local provenance, or None for an unsigned external receipt."""
    binding = _binding(package, manifest, receipt)
    path = _record_path(_state(package), binding)
    if not path.exists() and not path.is_symlink():
        return None
    _private(path)
    record = read(path)
    if record != binding:
        raise ValueError("Local execution record does not match the package and receipt")
    return record
