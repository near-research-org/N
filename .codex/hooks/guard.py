#!/usr/bin/env python3
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
os.chdir(root)
config = root / "lakefile.toml"
checker = Path(__file__).with_name("check.py")
event = json.load(sys.stdin)
phase = event["hook_event_name"]
tool = event.get("tool_name", "")
args = event.get("tool_input", {})
command = args.get("command", "") if isinstance(args, dict) else args
protected = "Codex cannot edit, rename or delete lakefile.toml."


def block(reason):
    print(reason, file=sys.stderr)
    sys.exit(2)


def git(*args):
    return subprocess.check_output(["git", *args])


def check(*paths):
    result = subprocess.run([sys.executable, str(checker), *paths],
                            capture_output=True, text=True)
    if result.returncode:
        block((result.stdout + result.stderr).strip())


def read_only(script):
    if re.search(r"[;&|><`$\n]", script):
        return False
    try:
        words = shlex.split(script)
    except ValueError:
        return False
    if not words:
        return False
    if words[0] == "git":
        return words[1:2] in (["diff"], ["show"], ["status"], ["log"], ["ls-files"]) and not any(
            word.startswith(("--output", "--exec", "--ext-diff")) for word in words)
    return words[0] in {"cat", "head", "tail", "wc", "ls", "stat", "grep", "rg", "diff", "shasum"} and not any(
        word.startswith(("--pre", "--output")) for word in words)


def before():
    if tool in ("apply_patch", "Edit", "Write"):
        for path in re.findall(r"^\*\*\* (?:Add File|Delete File|Update File|Move to): (.+)$",
                               command, re.M):
            if Path(path.strip()).name.casefold() == config.name:
                block(protected)
        if isinstance(args, dict) and Path(args.get("file_path", "")).name.casefold() == config.name:
            block(protected)
    elif tool == "Bash":
        if config.name in command.casefold() and not read_only(command):
            block(protected)
        if re.search(r"\bgit\s+(?:(?:-C|-c)\s+\S+\s+)*commit\b", command):
            if re.search(r"[;&|\n]", command.split("commit", 1)[0]) or re.search(
                    r"\s(?:--all|--only|--include|-[a-zA-Z]*a[a-zA-Z]*|--)(?:\s|$)", command):
                block("Stage the files by name, then run git commit separately.")
            check()
    elif config.name in json.dumps(args).casefold():
        block(protected)


def snapshot():
    names = git("diff", "HEAD", "--name-only", "-z", "--", "*.lean", "*.toml")
    names += git("ls-files", "--others", "--exclude-standard", "-z", "--", "*.lean", "*.toml")
    paths = {Path(os.fsdecode(n)) for n in names.split(b"\0") if n}
    paths.add(config.relative_to(root))
    return {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in paths if not p.is_symlink() and p.is_file()}


def run():
    if phase == "PreToolUse":
        before()
    key = hashlib.sha256(json.dumps([event.get("session_id"), event.get("turn_id")]).encode()).hexdigest()
    state = Path(os.fsdecode(git("rev-parse", "--git-path", "codex-hooks")).strip()) / key
    if phase == "PreToolUse":
        state.parent.mkdir(exist_ok=True)
        if not state.exists():
            state.write_text(json.dumps(snapshot()))
        return
    if not state.exists():
        return
    if phase == "Stop" and event.get("stop_hook_active"):
        state.unlink(missing_ok=True)
        return
    original = json.loads(state.read_text())
    if config.is_symlink() or not config.is_file() or hashlib.sha256(config.read_bytes()).hexdigest() != original.get(config.name):
        block(protected)
    if phase == "Stop":
        changed = [p for p, digest in snapshot().items() if original.get(p) != digest]
        if changed:
            check(*changed)
        state.unlink(missing_ok=True)


try:
    run()
except (OSError, ValueError, subprocess.CalledProcessError) as error:
    block(str(error))
