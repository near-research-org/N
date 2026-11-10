#!/usr/bin/env python3
"""Preserve complete or partial compiled Lean output; this never certifies an N1 round trip."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess

from check_corpus import Publisher, digest, save


def snapshot(root, paths):
    """Catch changed, added, deleted and replaced archive inputs, including directory entries."""
    entries = {}
    for path in paths:
        for item in [path, *(sorted(path.rglob("*")) if path.is_dir() and not path.is_symlink() else [])]:
            info = item.lstat()
            entries[item.relative_to(root).as_posix()] = [info.st_mode, info.st_size, info.st_mtime_ns,
                                                        info.st_ctime_ns, info.st_ino,
                                                        os.readlink(item) if stat.S_ISLNK(info.st_mode) else None]
    return entries


def build_roots(root):
    return [p for p in [root / ".lake/build", *sorted(root.glob(".lake/packages/*/.lake/build"))] if p.is_dir()]


def snapshot_digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def target_status(build, requested):
    results = build.get("results", [])
    targets = [result["target"] for result in results]
    if len(targets) != len(set(targets)) or set(targets) - set(requested):
        raise ValueError("Build report contains duplicate or unrequested targets")
    failed = [result["target"] for result in results if result.get("exit_code") != 0]
    pending = [target for target in requested if target not in targets]
    passed = (build.get("status") == "passed" and bool(requested) and not failed and not pending
              and not build.get("oai_missing_modules"))
    return {"build_status": build.get("status", "unknown"), "all_requested_targets_passed": passed,
            "requested_targets": requested, "failed_targets": failed, "unattempted_targets": pending,
            "successful_targets": [r["target"] for r in results if r.get("exit_code") == 0],
            "oai_missing_modules": build.get("oai_missing_modules", []), "build_error": build.get("error")}


def create_cache(root, output, *, source_sha256, targets_path, threads=2):
    if not re.fullmatch(r"[0-9a-f]{64}", source_sha256 or ""):
        raise ValueError("N1_SOURCE_SHA256 must identify the exact worker source archive")
    if not 1 <= threads <= 8:
        raise ValueError("Compression threads must be between 1 and 8")
    archive, manifest_path = output / "lean-cache.tar.zst", output / "lean-cache.json"
    if archive.exists() or manifest_path.exists():
        raise FileExistsError("A cache already exists; preserve it and use a fresh output directory")
    build_path = output / "build-report.json"
    metadata_bytes = {"build_report": build_path.read_bytes(), "targets": targets_path.read_bytes()}
    build = json.loads(metadata_bytes["build_report"])
    requested = json.loads(metadata_bytes["targets"])["targets"]
    if not requested or len(requested) != len(set(requested)):
        raise ValueError("Requested targets must be nonempty and unique")
    status = target_status(build, requested)
    paths = [root / name for name in ("lake-manifest.json", "lean-toolchain", "n1-restoration.json")]
    for path in paths:
        if not path.is_file():
            raise ValueError(f"Build cache input missing: {path}")
    builds = build_roots(root)
    if not builds or not any(any(p.rglob("*.olean")) for p in builds):
        raise ValueError("No compiled Lean output exists to preserve")
    paths += builds
    environment_path = output / "environment.json"
    # An OOM/interruption can precede build.py's environment record. Preserve the known
    # restoration metadata in that case; never fabricate an executable build environment.
    environment_snapshot = output / "lean-cache-environment.json"
    metadata_paths = {"build_report": build_path, "targets": targets_path,
                      **{p.name: p for p in paths if p.is_file()}}
    if environment_path.is_file():
        metadata_paths["build_environment"] = environment_path
    resource_policy_path = output / "resource-policy.json"
    if resource_policy_path.is_file():
        metadata_paths["resource_policy"] = resource_policy_path
    for name, path in metadata_paths.items():
        if name not in metadata_bytes:
            metadata_bytes[name] = path.read_bytes()
    before_hashes = {name: hashlib.sha256(data).hexdigest() for name, data in metadata_bytes.items()}
    resources = json.loads(metadata_bytes["resource_policy"]) if "resource_policy" in metadata_bytes else None
    save(environment_snapshot, {
        "schema": 1, "kind": "compiled-cache-environment-snapshot", "source_sha256": source_sha256,
        "build_environment_available": "build_environment" in metadata_bytes,
        "build_environment": json.loads(metadata_bytes["build_environment"]) if "build_environment" in metadata_bytes else None,
        "restoration": json.loads(metadata_bytes["n1-restoration.json"]),
        "input_sha256": before_hashes, "resources": resources,
    })
    before = snapshot(root, paths)
    partial = archive.with_suffix(".zst.partial")
    subprocess.run(["tar", "-I", f"zstd -T{threads} -3", "-cf", str(partial), "-C", str(root),
                    *[str(p.relative_to(root)) for p in paths]], check=True)
    archive_hash, archive_bytes = digest(partial), partial.stat().st_size
    if (builds != build_roots(root) or before != snapshot(root, paths)
            or before_hashes != {name: digest(p) for name, p in metadata_paths.items()}):
        raise RuntimeError("Cache inputs changed during archiving; unfinished archive is not published")
    # Catch a newly appearing environment record too, not just edits to existing records.
    if environment_path.is_file() != ("build_environment" in metadata_paths):
        raise RuntimeError("Build environment changed during archiving")
    partial.replace(archive)
    manifest = {"schema": 2, "kind": "compiled-lean-cache", "complete": True,
                "cache_completeness": "full" if status["all_requested_targets_passed"] else "partial",
                **status, "archive": archive.name, "sha256": archive_hash, "bytes": archive_bytes,
                "source_sha256": source_sha256, "roots": [str(p.relative_to(root)) for p in paths],
                "build_report": build_path.name, "build_report_sha256": before_hashes["build_report"],
                "environment": environment_snapshot.name, "environment_sha256": digest(environment_snapshot),
                "build_environment_sha256": before_hashes.get("build_environment"),
                "targets_sha256": before_hashes["targets"], "input_sha256": before_hashes,
                "inputs_stable": True, "input_snapshot_sha256": snapshot_digest(before),
                "input_count": len(before), "zstd_threads": threads, "resources": resources,
                "initial_olean_count": build.get("initial_olean_count"), "final_olean_count": build.get("final_olean_count"),
                "n1_roundtrip_certified": False,
                "note": "Compiled output only. Partial output includes failed or unattempted targets; no N1 round trip is certified."}
    # Local completion marker is written only after archive completion and stable-input checks.
    save(manifest_path, manifest)
    return manifest


def publish_cache(output, manifest, publish):
    prerequisites = [output / manifest["archive"], output / manifest["build_report"], output / manifest["environment"]]
    failed = publish(*prerequisites) or []
    # A manifest is the remote completion marker, so prerequisites must all upload first.
    if not failed:
        failed = publish(output / "lean-cache.json") or []
    return failed


def ready_archive(output, manifest_path):
    """Worker fallback accepts only a completed archive with its matching content hash."""
    manifest = json.loads(manifest_path.read_text())
    name = manifest.get("archive", "")
    if (manifest.get("complete") is not True or Path(name).name != name
            or not name.endswith(".tar.zst") or manifest.get("kind") not in ("compiled-lean-cache", "n1-package-archive")):
        raise ValueError("Invalid archive completion marker")
    archive = output / name
    if not archive.is_file() or archive.stat().st_size != manifest.get("bytes") or digest(archive) != manifest.get("sha256"):
        raise ValueError("Archive completion marker does not match the archive")
    dependencies = []
    if manifest["kind"] == "compiled-lean-cache":
        for key in ("environment", "build_report"):
            filename = manifest.get(key, "")
            if Path(filename).name != filename or not filename:
                raise ValueError("Invalid cache metadata path")
            path = output / filename
            if not path.is_file() or digest(path) != manifest.get(f"{key}_sha256"):
                raise ValueError("Cache metadata changed after completion")
            dependencies.append(path)
    return [*dependencies, archive, manifest_path]


def upload_ready(output):
    """Exit-trap uploader. Loose records first, then verified archives, completion markers last."""
    publish = Publisher(output, timeout=600, attempts=1)
    markers = [output / "lean-cache.json", *sorted(output.glob("n1-package-*.json"))]
    marker_set = set(markers)
    loose = [p for p in output.rglob("*") if p.is_file() and p not in marker_set
             and p.name not in ("worker-result.json", ".uploaded") and ".corpus-slots" not in p.parts
             and not p.name.endswith((".tmp", ".partial", ".tar.zst"))]
    failed = publish(*loose) or []
    for marker in markers:
        if not marker.is_file():
            continue
        try:
            paths = ready_archive(output, marker)
        except (OSError, ValueError, KeyError) as error:
            print(f"Skipping unfinished/invalid archive {marker.name}: {error}", flush=True)
            failed.append(marker.name)
            continue
        prerequisite_failures = publish(*paths[:-1]) or []
        failed.extend(prerequisite_failures)
        if not prerequisite_failures:
            failed.extend(publish(paths[-1]) or [])
    return failed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--slice", type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--upload-ready", action="store_true")
    parser.add_argument("--threads", type=int, default=int(os.environ.get("N1_ZSTD_THREADS", 2)))
    args = parser.parse_args()
    output = args.output.resolve()
    if args.upload_ready:
        raise SystemExit(1 if upload_ready(output) else 0)
    if args.slice is None:
        parser.error("--slice is required when creating a cache")
    manifest = create_cache(args.slice.resolve(), output, source_sha256=os.environ.get("N1_SOURCE_SHA256"),
                            targets_path=Path(__file__).resolve().parents[1] / "environment/targets.json",
                            threads=args.threads)
    failed = publish_cache(output, manifest, Publisher(output))
    print(json.dumps({**manifest, "upload_failed": failed}, indent=2))
    raise SystemExit(1 if failed else 0)


if __name__ == "__main__":
    main()
