"""Emit the locked NixOS boot image and Linux toolchain for an N worker."""
from __future__ import annotations

import base64
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil


PROGRAM = Path(__file__).parent
TEMPLATES = PROGRAM / "cloud" / "image"
SOURCES = (
    "compiler.n",
    "compiler.c",
    "n_program.h",
    "n_blob.h",
    "n_letters.inc",
    "hypertui.c",
    "model.c",
    "hypertui_host.h",
    "n_desktop.h",
)


def write_worker_image(directory: Path, worker: dict, pins: dict, compiler_sources: Path) -> None:
    revision = pins["nixpkgsRev"]
    nar_hash = pins["nixpkgsNarHash"]
    compiler_hash = pins["compilerSha256"]
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("The Nixpkgs image input must be a full Git revision.")
    if not re.fullmatch(r"sha256-[A-Za-z0-9+/]{43}=", nar_hash):
        raise ValueError("The Nixpkgs image input must include its SHA-256 NAR hash.")
    encoded = nar_hash.removeprefix("sha256-")
    if base64.b64encode(base64.b64decode(encoded)).decode("ascii") != encoded:
        raise ValueError("The Nixpkgs NAR hash must use canonical Base64.")
    if worker["system"] != "x86_64-linux":
        raise ValueError("The EC2 worker image currently supports x86_64-linux.")
    root_gib = worker["rootGiB"]
    if type(root_gib) is not int or root_gib < 1:
        raise ValueError("The EC2 image root volume must have a positive whole GiB size.")
    sources = {name: (compiler_sources / name).read_bytes() for name in SOURCES}
    sources.update({name: (PROGRAM / name).read_bytes() for name in ("n_cli.c", "n_cli_sha256.h")})
    if sha256(sources["compiler.n"]).hexdigest() != compiler_hash:
        raise ValueError("The staged N compiler source does not match its pinned digest.")

    original = {"type": "github", "owner": "NixOS", "repo": "nixpkgs", "rev": revision}
    lock = {
        "version": 7,
        "root": "root",
        "nodes": {
            "root": {"inputs": {"nixpkgs": "nixpkgs"}},
            "nixpkgs": {"original": original, "locked": {**original, "narHash": nar_hash}},
        },
    }
    worker_config = {
        "system": worker["system"],
        "rootMiB": root_gib * 1024,
        "pins": pins,
    }

    source_dir = directory / "source"
    source_dir.mkdir(parents=True)
    for name, content in sources.items():
        (source_dir / name).write_bytes(content)
    # Carry the repository configuration into the standalone image input.
    shutil.copyfile(PROGRAM.parents[1] / "flake.nix", directory / "repository-flake.nix")
    (directory / "flake.nix").write_text(
        '{\n'
        '  description = "Pinned NixOS EC2 worker image for N";\n'
        f'  inputs.nixpkgs.url = "github:NixOS/nixpkgs/{revision}";\n'
        '  outputs = { self, nixpkgs }:\n'
        '    ((import ./repository-flake.nix).outputs { inherit self nixpkgs; })\n'
        '      .lib.mkWorkerImage nixpkgs ./.;\n'
        '}\n',
        encoding="utf-8",
    )
    for name in (
        "worker-tools.nix",
        "worker-codex.nix",
        "codex-harness.nix",
        "worker-hypertui-codex.nix",
        "hypertui-codex.swift",
        "n-hypertui-mcp.py",
    ):
        shutil.copyfile(TEMPLATES / name, directory / name)
    for name, obj in (("flake.lock", lock), ("worker.json", worker_config)):
        (directory / name).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")
