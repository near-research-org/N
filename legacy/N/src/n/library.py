"""Content-addressed library selections over already admitted registry packages.

A snapshot pins standard-library and third-party membership, not new inference rules.
It is unsigned: its digest identifies the selection, and never grants producer trust.
Verification still requires each package's existing registry admission and receipt.
"""
from __future__ import annotations

import re
from pathlib import Path

from . import lean, packages, registry
from .jsonio import digest

FORMAT = "n1.library.v1"
PIN_FIELDS = {"kind", "name", "package_sha256", "receipt_sha256", "archive_sha256", "library", "space"}
DIGEST_FIELDS = ("package_sha256", "receipt_sha256", "archive_sha256")


def _ordered(pins: list[dict]) -> list[dict]:
    return sorted(pins, key=lambda item: (item["kind"], item["name"], item["package_sha256"]))


def _version(pins: list[dict]) -> str:
    return "sha256:" + digest({"format": FORMAT, "packages": pins})


def _pin(entry: dict, kind: str, root: Path) -> dict:
    if not entry.get("verified_now"):
        raise lean.LeanError(f"Package {entry['name']} is not currently admitted: {entry.get('error', 'unverified')}")
    manifest = packages.read_manifest(root / entry["path"])
    if manifest["name"] != entry["name"] or manifest["package_sha256"] != entry["package_sha256"]:
        raise lean.LeanError("Installed package identity differs from its registry entry")
    return {"kind": kind, "receipt_sha256": entry["receipt_sha256"],
            **{key: manifest[key] for key in PIN_FIELDS - {"kind", "receipt_sha256"}}}


def snapshot(standard: list[str], third_party: list[str], registry_dir: Path | None = None) -> dict:
    """Select exact names or full package digests; ambiguous names require a digest.

    This does not install, copy, reclassify, or silently include any other packages.
    The version includes receipt digests, so a new verification has a new snapshot.
    """
    root = registry.root(registry_dir)
    entries = registry.entries(root, verify=True)
    pins = []
    for kind, selectors in (("standard", standard), ("third-party", third_party)):
        for selector in selectors:
            matches = [entry for entry in entries if selector in (entry["name"], entry["package_sha256"])]
            if not matches:
                raise ValueError(f"Package is not installed: {selector}")
            if len(matches) != 1:
                raise ValueError(f"Ambiguous package selection {selector}; use its full package SHA256")
            pins.append(_pin(matches[0], kind, root))
    result = {"format": FORMAT, "packages": _ordered(pins)}
    result["version"] = _version(result["packages"])
    _validate(result)
    return result


def _validate(manifest: dict) -> list[dict]:
    if (not isinstance(manifest, dict) or set(manifest) != {"format", "version", "packages"}
            or manifest["format"] != FORMAT or not isinstance(manifest["packages"], list)):
        raise ValueError("Unknown library snapshot format")
    pins = manifest["packages"]
    names = set()
    for pin in pins:
        if not isinstance(pin, dict) or set(pin) != PIN_FIELDS:
            raise ValueError("Malformed library package pin")
        if pin["kind"] not in ("standard", "third-party"):
            raise ValueError("Unknown library package kind")
        packages.validate_name(pin["name"])
        if pin["name"] in names:
            raise ValueError(f"Package selected more than once: {pin['name']}")
        names.add(pin["name"])
        for field in DIGEST_FIELDS:
            if not isinstance(pin[field], str) or not re.fullmatch(r"[0-9a-f]{64}", pin[field]):
                raise ValueError(f"Invalid library {field}")
        if any(not isinstance(pin[field], str) or not pin[field] for field in ("library", "space")):
            raise ValueError("Library package pin must name its source library and space")
    if pins != _ordered(pins):
        raise ValueError("Library package pins are not in canonical order")
    if manifest["version"] != _version(pins):
        raise ValueError("Library snapshot version digest mismatch")
    return pins


def verify(manifest: dict, registry_dir: Path | None = None) -> dict:
    """Recheck the pinned packages under this machine's registry trust decisions.

    A transferred snapshot alone cannot admit packages. Install/check each package
    normally first, or explicitly trust its producer through the existing install CLI.
    """
    pins = _validate(manifest)
    root = registry.root(registry_dir)
    installed = {entry["package_sha256"]: entry for entry in registry.entries(root, verify=True)}
    checked = []
    for pin in pins:
        entry = installed.get(pin["package_sha256"])
        if entry is None:
            raise ValueError(f"Pinned package is not installed: {pin['name']}@{pin['package_sha256']}")
        if _pin(entry, pin["kind"], root) != pin:
            raise lean.LeanError(f"Installed package or receipt differs from library snapshot: {pin['name']}")
        checked.append({**pin, "trust": entry["trust"]})
    return {"version": manifest["version"], "verified": True, "packages": checked}
