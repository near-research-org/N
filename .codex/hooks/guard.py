#!/usr/bin/env python3
import hashlib
import json
import os
import re
import shlex
from pathlib import Path
import subprocess
import sys

from format import format_lean
from lint import foundation, lint_config, lint_lean, source_roots
from typecheck import typecheck


def git(*args):
    return subprocess.check_output(["git", *args])


def is_hook(path):
    return path == Path(".codex/hooks.json") or path.is_relative_to(".codex/hooks")


def editable(path, roots):
    return is_hook(path) or (
        path.suffix == ".lean" and len(path.parts) > 1 and path.parts[0] in roots
    )


def write_paths(event):
    tool = event.get("tool_name")
    args = event.get("tool_input", {})
    if isinstance(args, str):
        args = {"input": args}
    if tool in ("Edit", "Write", "MultiEdit"):
        if args.get("file_path"):
            yield args["file_path"]
    elif tool == "apply_patch":
        patch = args.get("input") or args.get("patch") or args.get("command", "")
        yield from re.findall(r"^\*\*\* (?:Add File|Delete File|Update File|Move to): (.+)$", patch, re.M)
    elif tool in ("Bash", "exec_command"):
        script = args.get("command") or args.get("cmd", "")
        if "\n" in script:
            return
        lexer = shlex.shlex(script, posix=True, punctuation_chars=True)
        lexer.whitespace_split = True
        try:
            words = list(lexer)
        except ValueError:
            return
        for op, name in zip(words, words[1:]):
            if op in (">", ">>", ">|", "&>"):
                yield name
        if not words or any(w in (";", "&&", "||", "|") for w in words):
            return
        cmd = Path(words[0]).name
        operands = [w for w in words[1:] if w and not w.startswith("-")]
        if cmd in ("rm", "mv", "touch", "unlink", "tee", "trash"):
            yield from operands
        elif cmd in ("cp", "ln", "install") or (cmd == "sed" and any(w.startswith("-i") for w in words)):
            yield from operands[-1:]


def check_writes(event, roots):
    root = Path.cwd()
    cwd = Path(event.get("cwd") or root)
    for name in write_paths(event):
        target = (cwd / name).resolve()
        if not target.is_relative_to(root):
            continue
        path = target.relative_to(root)
        if not editable(path, roots):
            raise ValueError(f"{path}: locked by the project hook")


def snapshot():
    names = git("ls-files", "--cached", "--others", "--exclude-standard", "-z")
    paths = {Path(name) for name in os.fsdecode(names).split("\0") if name}
    paths.add(Path("lake-manifest.json"))
    files = {}
    for path in paths:
        if is_hook(path):
            continue
        if path.is_symlink():
            files[str(path)] = "symlink:" + os.readlink(path)
        elif path.is_file():
            files[str(path)] = hashlib.sha256(path.read_bytes()).hexdigest()
    return files


def check_changes(before, after, roots):
    errors = []
    changes = {}
    for name in sorted(before.keys() | after.keys()):
        if before.get(name) == after.get(name):
            continue
        path = Path(name)
        if not editable(path, roots):
            errors.append(f"{path}: locked by the project hook")
            if name == "lakefile.toml" and path.is_file() and not path.is_symlink():
                errors.extend(lint_config(path, path.read_text(encoding="utf-8")))
            continue
        if name not in after and path != foundation:
            continue
        if path.is_symlink() or not path.is_file():
            errors.append(f"{path}: expected a regular file")
            continue
        source = path.read_bytes().decode("utf-8")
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
        roots = source_roots()
        check_writes(event, roots)
        state.parent.mkdir(exist_ok=True)
        state.write_text(json.dumps([sorted(roots), snapshot()]))
    elif state.exists():
        saved = json.loads(state.read_text())
        state.unlink()
        if isinstance(saved, dict):
            return
        roots, before = saved
        after = snapshot()
        if before != after:
            check_changes(before, after, roots)


if __name__ == "__main__":
    try:
        run(json.load(sys.stdin))
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        sys.exit(2)
