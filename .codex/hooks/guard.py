#!/usr/bin/env python3
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from format import format_lean
from lint import lint_lean
from preview import proposed_files
from typecheck import typecheck


def validate(path, source, errors):
    masked = lint_lean(path, source, errors)
    if masked is None:
        return source
    errors.extend(typecheck(path, masked))
    return format_lean(path, source, masked, errors)


def prepare(event):
    errors = []
    formatting = {}
    for path, source in proposed_files(event).items():
        formatted = validate(path, source, errors)
        if formatted != source and not errors:
            validate(path, formatted, errors)
            formatting[str(path)] = [hashlib.sha256(source.encode()).hexdigest(), formatted]
    if errors:
        raise ValueError("\n".join(errors))
    return formatting


def apply_formatting(formatting):
    for name, (expected, formatted) in formatting.items():
        path = Path(name)
        if (not path.is_file() or path.resolve() != Path.cwd() / path
                or path.stat().st_nlink != 1
                or hashlib.sha256(path.read_bytes()).hexdigest() != expected):
            raise ValueError(f"{path}: contents differ from preview, skipping formatting")
        path.write_bytes(formatted.encode("utf-8"))
        print(f"Formatted {path}")


def run(event):
    phase = event["hook_event_name"]
    if phase not in ("PreToolUse", "PostToolUse"):
        return
    os.chdir(Path(__file__).resolve().parents[2])
    if event.get("tool_name") in ("Bash", "exec_command"):
        if phase == "PreToolUse":
            proposed_files(event)
        return
    ids = [event.get(field) for field in ("session_id", "turn_id", "tool_use_id")]
    key = hashlib.sha256(json.dumps(ids).encode()).hexdigest()
    directory = subprocess.check_output(["git", "rev-parse", "--git-path", "codex-hooks"])
    state = Path(os.fsdecode(directory).strip()) / ("format-" + key)
    if phase == "PreToolUse":
        state.unlink(missing_ok=True)
        formatting = prepare(event)
        if formatting:
            state.parent.mkdir(exist_ok=True)
            state.write_text(json.dumps(formatting))
    elif state.exists():
        formatting = json.loads(state.read_text())
        state.unlink()
        apply_formatting(formatting)


if __name__ == "__main__":
    try:
        run(json.load(sys.stdin))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print(error, file=sys.stderr)
        sys.exit(2)
