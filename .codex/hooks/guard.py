#!/usr/bin/env python3
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from format import format_lean
from lint import approved_paths, foundation, lint_config, lint_lean
from typecheck import typecheck


def git(*args):
    return subprocess.check_output(["git", *args])


def snapshot():
    names = git("ls-files", "--cached", "--others", "--exclude-standard", "-z")
    files = {}
    for name in os.fsdecode(names).split("\0"):
        if not name:
            continue
        path = Path(name)
        if path.is_symlink():
            files[name] = "symlink"
        elif path.is_file():
            files[name] = (hashlib.sha256(path.read_bytes()).hexdigest()
                           if path.suffix in (".lean", ".toml") else "file")
    return files


def check_changes(before, after):
    errors = []
    changes = {}
    for required in ("lakefile.toml", str(foundation)):
        if required in before and required not in after:
            errors.append(f"{required} must remain a regular file")
    for name, digest in after.items():
        if before.get(name) == digest:
            continue
        if name not in approved_paths:
            errors.append(f"{name}: unapproved path")
            continue
        path = Path(name)
        if path.suffix not in (".lean", ".toml"):
            continue
        if path.is_symlink() or not path.is_file():
            errors.append(f"{path}: expected a regular file")
            continue
        source = path.read_bytes().decode("utf-8")
        if path.suffix == ".toml":
            errors.extend(lint_config(path, source))
            continue
        masked = lint_lean(path, source, errors)
        if masked is None:
            continue
        errors.extend(typecheck(path, masked))
        formatted = format_lean(path, source, masked, errors)
        if formatted != source:
            changes[path] = formatted

    if errors:
        raise ValueError("\n".join(errors))
    for path, formatted in changes.items():
        path.write_bytes(formatted.encode("utf-8"))
        print(f"Formatted {path}")


def run(event):
    phase = event["hook_event_name"]
    if phase not in ("PreToolUse", "PostToolUse"):
        return
    os.chdir(Path(__file__).resolve().parents[2])
    ids = [event.get(field) for field in ("session_id", "turn_id", "tool_use_id")]
    key = hashlib.sha256(json.dumps(ids).encode()).hexdigest()
    state = Path(os.fsdecode(git("rev-parse", "--git-path", "codex-hooks")).strip()) / key
    if phase == "PreToolUse":
        state.parent.mkdir(exist_ok=True)
        state.write_text(json.dumps(snapshot()))
    elif state.exists():
        before = json.loads(state.read_text())
        state.unlink()
        after = snapshot()
        if before != after:
            check_changes(before, after)


if __name__ == "__main__":
    try:
        run(json.load(sys.stdin))
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        sys.exit(2)
