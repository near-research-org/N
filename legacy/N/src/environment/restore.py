#!/usr/bin/env python3
"""Restore the locked Lean slice without consulting the old local checkout."""

import argparse
import hashlib
import json
import shutil
import subprocess
from pathlib import Path


REPO = Path(__file__).resolve().parents[2]
LOCK = REPO / "src/environment/dependency-lock.json"
OVERLAYS = REPO / "src/environment/upstream/package-overrides"
LOCAL = REPO / "src/environment/upstream/openai-slice"
MANIFEST = Path(__file__).with_name("sources.json")
OAI_MANIFEST = Path(__file__).with_name("oai-sources.json")


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(chunk)
    return value.hexdigest()


def run(*args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def verify_inputs():
    manifest = json.loads(MANIFEST.read_text())
    actual = {str(p.relative_to(REPO)) for root in (LOCAL, OVERLAYS)
              for p in root.rglob("*") if p.is_file()}
    actual.add(str(LOCK.relative_to(REPO)))
    if actual != set(manifest["files"]):
        raise ValueError("Preserved source set changed; review and regenerate sources.json")
    for name, expected in manifest["files"].items():
        if digest(REPO / name) != expected:
            raise ValueError(f"Preserved source checksum mismatch: {name}")
    lock = json.loads(LOCK.read_text())
    oai = json.loads(OAI_MANIFEST.read_text())
    if oai["upstream_commit"] != lock["openai"]["commit"] or len(oai["files"]) != lock["openai"]["source_files_checked"]:
        raise ValueError("OAI closure does not match the dependency lock")
    packages = {p["name"]: p for p in lock["packages"]}
    lake = json.loads((LOCAL / "lake-manifest.json").read_text())
    for p in lake["packages"]:
        name = p["name"].strip("«»")
        if p["rev"] != packages[name]["commit"]:
            raise ValueError(f"Lake/dependency revision mismatch: {name}")
    return lock, lake


def checkout(remote, commit, destination):
    if len(commit) != 40 or any(c not in "0123456789abcdef" for c in commit):
        raise ValueError(f"Not an exact commit: {commit}")
    if not (destination / ".git").exists():
        if destination.exists() and any(destination.iterdir()):
            raise ValueError(f"Refusing to overwrite non-Git directory: {destination}")
        destination.mkdir(parents=True, exist_ok=True)
        run("git", "init", "--quiet", str(destination))
        run("git", "remote", "add", "origin", remote, cwd=destination)
    if run("git", "remote", "get-url", "origin", cwd=destination) != remote:
        raise ValueError(f"Origin mismatch: {destination}")
    head = subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=destination,
                          capture_output=True, text=True)
    if head.returncode:
        run("git", "fetch", "--depth=1", "origin", commit, cwd=destination)
        run("git", "checkout", "--quiet", "--detach", commit, cwd=destination)
    elif head.stdout.strip() != commit:
        raise ValueError(f"Wrong checkout commit; use a fresh destination: {destination}")
    if run("git", "rev-parse", "HEAD", cwd=destination) != commit:
        raise ValueError(f"Checkout verification failed: {destination}")


def copy_tree(source, destination):
    for path in sorted(source.rglob("*")):
        if path.is_file():
            target = destination / path.relative_to(source)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, target)


def normalized_manifest(lake):
    result = json.loads(json.dumps(lake))
    for package in result["packages"]:
        package["inputRev"] = package["rev"]
    return result


def verify_restored(destination, lock, lake):
    allowed = {p.relative_to(LOCAL) for p in LOCAL.rglob("*") if p.is_file()}
    for path in destination.rglob("*.lean"):
        relative = path.relative_to(destination)
        if relative.parts[0] not in {"OAI", ".lake", ".n-sources"} and relative not in allowed:
            raise ValueError(f"Unexpected root Lean source: {relative}")
    for path in destination.glob("lakefile.*"):
        if path.relative_to(destination) not in allowed:
            raise ValueError(f"Unexpected Lake configuration: {path.name}")
    for package in lock["packages"]:
        target = destination / ".lake/packages" / package["name"]
        if run("git", "rev-parse", "HEAD", cwd=target) != package["commit"]:
            raise ValueError(f"Restored revision mismatch: {package['name']}")
        expected_changes = {p["path"] for p in package["preserved_overrides"]}
        changes = run("git", "diff", "--name-only", "HEAD", cwd=target).splitlines()
        untracked = run("git", "ls-files", "--others", "--exclude-standard", cwd=target).splitlines()
        unexpected = (set(changes) | set(untracked)) - expected_changes
        overlay = OVERLAYS / package["name"]
        unexpected -= {str(p.relative_to(overlay)) for p in overlay.rglob("*") if p.is_file()}
        if unexpected:
            raise ValueError(f"Unexpected package source changes: {package['name']}: {sorted(unexpected)}")
        for path in overlay.rglob("*"):
            if path.is_file() and digest(path) != digest(target / path.relative_to(overlay)):
                raise ValueError(f"Restored overlay mismatch: {path}")
    for path in LOCAL.rglob("*"):
        if path.is_file() and path.name != "lake-manifest.json":
            if digest(path) != digest(destination / path.relative_to(LOCAL)):
                raise ValueError(f"Restored local source mismatch: {path}")
    if json.loads((destination / "lake-manifest.json").read_text()) != normalized_manifest(lake):
        raise ValueError("Restored Lake manifest drifted")
    upstream = destination / ".n-sources/openai-math"
    if run("git", "rev-parse", "HEAD", cwd=upstream) != lock["openai"]["commit"]:
        raise ValueError("Restored OAI revision mismatch")
    if run("git", "status", "--porcelain", cwd=upstream):
        raise ValueError("OAI source checkout was modified")
    source = upstream / lock["openai"]["repository_source_prefix"]
    expected = json.loads(OAI_MANIFEST.read_text())["files"]
    actual = {str(p.relative_to(destination)) for p in (destination / "OAI").rglob("*") if p.is_file()}
    if actual != set(expected):
        raise ValueError("Restored OAI file set mismatch")
    for path, sha256 in expected.items():
        if digest(source / path) != sha256 or digest(destination / path) != sha256:
            raise ValueError(f"Restored OAI source mismatch: {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--destination", type=Path)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    lock, lake = verify_inputs()
    if args.destination is None:
        if not args.verify_only:
            parser.error("--destination is required for restoration")
        print("Preserved source hashes and all 21 package pins verified")
        return
    destination = args.destination.resolve()
    if destination == REPO or REPO in destination.parents and ".build" not in destination.parts:
        raise ValueError("Use a separate destination or an ignored .build directory")
    if not args.verify_only:
        if destination.exists() and any(destination.iterdir()) and not (destination / ".n-restoring").exists():
            raise ValueError("Refusing to overwrite an existing directory not created by this restorer")
        destination.mkdir(parents=True, exist_ok=True)
        (destination / ".n-restoring").touch()
        upstream = destination / ".n-sources/openai-math"
        checkout(lock["openai"]["remote"], lock["openai"]["commit"], upstream)
        for name, sha256 in json.loads(OAI_MANIFEST.read_text())["files"].items():
            source = upstream / lock["openai"]["repository_source_prefix"] / name
            if digest(source) != sha256:
                raise ValueError(f"Pinned upstream OAI checksum mismatch: {name}")
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, target)
        for package in lock["packages"]:
            print(f"Restoring {package['name']} {package['commit']}", flush=True)
            target = destination / ".lake/packages" / package["name"]
            checkout(package["remote"], package["commit"], target)
            copy_tree(OVERLAYS / package["name"], target)
        copy_tree(LOCAL, destination)
        (destination / "lake-manifest.json").write_text(json.dumps(normalized_manifest(lake), indent=2) + "\n")
    verify_restored(destination, lock, lake)
    report = {"schema": 1, "lean": lock["lean"], "dependency_lock_sha256": digest(LOCK),
              "preserved_sources_sha256": digest(MANIFEST), "openai_commit": lock["openai"]["commit"],
              "oai_closure_sha256": digest(OAI_MANIFEST),
              "packages": {p["name"]: p["commit"] for p in lock["packages"]},
              "source_verified": True, "build_verified": False}
    if not args.verify_only:
        (destination / "n1-restoration.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
