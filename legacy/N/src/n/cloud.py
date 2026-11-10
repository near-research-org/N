"""`n cloud`: bounded AWS runs of N1's own infrastructure (nix/).

The source bundle a worker checks and extracts, the worker stack's variables, and a run's
results in the artifact bucket. OpenTofu plans and applies stay operator steps
(src/cloud/README.md); these commands only prepare inputs and read results."""
from __future__ import annotations

import datetime
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
from pathlib import Path
from typing import Annotated, Optional

import typer

from . import packages
from .jsonio import dumps, file_digest, read

app = typer.Typer(help="Bounded AWS runs: source bundle, worker variables, run results.", no_args_is_help=True)
REPO = packages.PROJECT.parent
INFRA = packages.PROJECT / "cloud"
REQUIRED = ("src/nix/flake.lock", "src/uv.lock", "src/environment/dependency-lock.json")
REPORTS = ("worker-result.json", "build-report.json", "corpus-bootstrap-report.json", "corpus-core-report.json",
           "corpus-libraries-report.json", "lean-cache.json")


def _emit(value) -> None:
    print(json.dumps(value, indent=2, ensure_ascii=False))


def _git(repo: Path, *args: str) -> bytes:
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True).stdout


def bundle_files(repo: Path) -> list[str]:
    """Tracked and untracked, not ignored, files of the working tree as they are now."""
    names = sorted({n for n in _git(repo, "ls-files", "-z", "--cached", "--others", "--exclude-standard")
                    .decode().split("\0") if n})
    links = [n for n in names if (repo / n).is_symlink()]
    if links:
        raise ValueError(f"The worker extracts only files and directories; symbolic links: {links[:5]}")
    return [n for n in names if (repo / n).is_file()]  # a tracked file deleted in the tree is left out


def make_bundle(repo: Path, output: Path) -> dict:
    """A reproducible .tar.gz of the working tree: sorted members, the HEAD commit time as every
    mtime, owner 0, modes 0644/0755, no gzip timestamp. Same tree, same bytes, same SHA256."""
    files = bundle_files(repo)
    missing = [name for name in REQUIRED if name not in files]
    if missing:
        raise ValueError(f"The bundle needs {missing}")
    head = _git(repo, "rev-parse", "HEAD").decode().strip()
    epoch = int(_git(repo, "log", "-1", "--format=%ct", "HEAD").decode().strip())
    listing = hashlib.sha256()
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_name(output.name + ".partial")
    with temporary.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as packed, \
            tarfile.open(fileobj=packed, mode="w", format=tarfile.PAX_FORMAT) as archive:
        for name in files:
            path = repo / name
            info = tarfile.TarInfo(name)
            info.size, info.mtime = path.stat().st_size, epoch
            info.mode = 0o755 if os.access(path, os.X_OK) else 0o644
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            with path.open("rb") as stream:
                archive.addfile(info, stream)
            listing.update(f"{name}\0{file_digest(path)}\n".encode())
    temporary.replace(output)
    changed = [line[3:] for line in _git(repo, "status", "--porcelain", "--untracked-files=all").decode().splitlines()]
    return {"bundle": str(output), "sha256": file_digest(output), "bytes": output.stat().st_size,
            "files": len(files), "listing_sha256": listing.hexdigest(), "head": head,
            "uncommitted": changed, "source_key": f"sources/{file_digest(output)}.tar.gz"}


@app.command()
def bundle(output: Annotated[Path, typer.Option("--output", "-o", dir_okay=False)] = REPO / ".n-cloud/source.tar.gz"):
    """Archive the working tree (tracked plus untracked, not ignored) for a worker. Uncommitted
    paths are listed: record them with the run, and commit exactly this tree to reproduce it."""
    record = make_bundle(REPO, output)
    output.with_suffix("").with_suffix(".json").write_text(dumps(record) + "\n", encoding="utf-8")
    _emit(record)


def deadline(hours: float, now: datetime.datetime | None = None) -> str:
    now = now or datetime.datetime.now(datetime.UTC)
    return (now + datetime.timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%M:%S")


def worker_variables(*, bucket: str, source_sha256: str, run_id: str, hours: float, instance_type: str,
                     volume_gib: int, jobs: int, max_minutes: int, availability_zone: str | None = None,
                     now: datetime.datetime | None = None) -> dict:
    """terraform.tfvars.json for nix/worker.nix, checked against the same rules plus two of
    our own: the AWS deadline is at most 12 hours away, and the worker's own budget ends first."""
    ami = read(INFRA / "ami.json")
    if not re.fullmatch(r"[a-f0-9]{64}", source_sha256):
        raise ValueError("source_sha256 must be the bundle's lowercase SHA256")
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,23}", run_id):
        raise ValueError("run_id must be 1-24 lowercase letters, digits or hyphens")
    if not 0 < hours <= 12:
        raise ValueError("The termination deadline must be more than 0 and at most 12 hours away")
    if not 10 <= max_minutes <= hours * 60 - 10:
        raise ValueError("max_minutes must be at least 10 and end 10 minutes before the AWS deadline")
    if not 1 <= jobs <= 64:
        raise ValueError("jobs must be from 1 to 64")
    if availability_zone is not None and not availability_zone.startswith(ami["region"]):
        raise ValueError(f"availability_zone must be in {ami['region']}")
    return {"region": ami["region"], "ami_id": ami["id"], "run_id": run_id, "artifact_bucket": bucket,
            "source_key": f"sources/{source_sha256}.tar.gz", "source_sha256": source_sha256,
            "instance_type": instance_type, "volume_gib": volume_gib, "jobs": jobs, "max_minutes": max_minutes,
            "availability_zone": availability_zone or "", "terminate_at_utc": deadline(hours, now)}


@app.command()
def tfvars(
    bucket: Annotated[str, typer.Option(help="The storage stack's bucket.")],
    source_sha256: Annotated[str, typer.Option(help="SHA256 of the uploaded bundle (sources/SHA256.tar.gz).")],
    run_id: Annotated[str, typer.Option(help="A fresh run ID.")],
    hours: Annotated[float, typer.Option(help="AWS termination deadline, hours from now (at most 12).")] = 12,
    instance_type: Annotated[str, typer.Option()] = "r7i.4xlarge",
    volume_gib: Annotated[int, typer.Option()] = 300,
    jobs: Annotated[int, typer.Option(help="Lean threads (LEAN_NUM_THREADS) for the build.")] = 12,
    max_minutes: Annotated[int, typer.Option(help="The worker's own time budget.")] = 700,
    availability_zone: Annotated[Optional[str], typer.Option(
        help="Worker subnet zone; one that offers the instance type (aws ec2 describe-instance-type-offerings).")] = None,
    output: Annotated[Path, typer.Option("--output", "-o", dir_okay=False)] = REPO / ".n-cloud/worker/terraform.tfvars.json",
):
    """Write the worker stack's variables with an explicit deadline; plan and apply are separate."""
    variables = worker_variables(bucket=bucket, source_sha256=source_sha256, run_id=run_id, hours=hours,
                                 instance_type=instance_type, volume_gib=volume_gib, jobs=jobs,
                                 max_minutes=max_minutes, availability_zone=availability_zone)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(variables, indent=2) + "\n", encoding="utf-8")
    _emit({"tfvars": str(output), **variables})


def _aws(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(["aws", *args], capture_output=True, text=True)


def summarize(reports: dict[str, dict]) -> dict:
    """The facts worth reading from a run's reports."""
    summary: dict = {}
    if "worker-result.json" in reports:
        summary["worker"] = reports["worker-result.json"]
    build = reports.get("build-report.json")
    if build:
        summary["build"] = {"status": build.get("status"), "platform": build.get("platform"),
                            "initial_olean_count": build.get("initial_olean_count"),
                            "final_olean_count": build.get("final_olean_count"),
                            "targets": [{key: r.get(key) for key in ("target", "exit_code", "elapsed_seconds")}
                                        for r in build.get("results", [])]}
    for phase in ("bootstrap", "core", "libraries"):
        report = reports.get(f"corpus-{phase}-report.json")
        if report:
            summary[f"corpus_{phase}"] = {"status": report.get("status"), "results": [
                {key: r.get(key) for key in ("name", "status", "module_count", "declarations_checked",
                                              "theorems_checked", "axioms", "contains_sorryAx", "elapsed_seconds",
                                              "error", "package_archive") if key in r}
                for r in report.get("results", [])]}
    if "lean-cache.json" in reports:
        cache = reports["lean-cache.json"]
        summary["lean_cache"] = {key: cache.get(key) for key in ("archive", "bytes", "sha256")}
    return summary


@app.command()
def status(
    run_id: Annotated[str, typer.Argument()],
    bucket: Annotated[str, typer.Option(envvar="N1_BUCKET")],
    save: Annotated[Optional[Path], typer.Option(file_okay=False, help="Also save the small reports here.")] = None,
):
    """Read a run's objects and reports from s3://BUCKET/runs/RUN_ID/ (requires `aws` credentials)."""
    listing = _aws("s3api", "list-objects-v2", "--bucket", bucket, "--prefix", f"runs/{run_id}/", "--output", "json")
    if listing.returncode:
        print(f"n: error: aws s3api list-objects-v2 failed: {listing.stderr.strip()}", file=sys.stderr)
        raise typer.Exit(1)
    objects = (json.loads(listing.stdout or "{}") or {}).get("Contents", [])
    sizes = {item["Key"].removeprefix(f"runs/{run_id}/"): item["Size"] for item in objects}
    reports = {}
    for name in REPORTS:
        if name in sizes:
            fetched = _aws("s3", "cp", f"s3://{bucket}/runs/{run_id}/{name}", "-", "--only-show-errors")
            if fetched.returncode == 0:
                reports[name] = json.loads(fetched.stdout)
                if save is not None:
                    save.mkdir(parents=True, exist_ok=True)
                    (save / name).write_text(fetched.stdout, encoding="utf-8")
    _emit({"run_id": run_id, "objects": len(sizes), "bytes": sum(sizes.values()),
           "largest": sorted(sizes.items(), key=lambda kv: -kv[1])[:10], **summarize(reports)})
