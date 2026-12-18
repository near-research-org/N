"""Prepare proposed file contents without writing to the checkout."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from lint import foundation, source_roots
from shell import check_shell


def is_hook(path):
    return path == Path(".codex/hooks.json") or path.is_relative_to(".codex/hooks")


def target(name, cwd, roots):
    if not isinstance(name, str) or not name:
        raise ValueError("Missing edit path")
    absolute = Path(os.path.abspath(cwd / name))
    if absolute.resolve() != absolute or absolute.is_symlink():
        raise ValueError(f"{name}: symlink edits are not allowed")
    path = absolute.relative_to(Path.cwd())
    if not is_hook(path) and not (
        path.suffix == ".lean" and len(path.parts) > 1 and path.parts[0] in roots
    ):
        raise ValueError(f"{path}: locked by the project hook")
    if path.exists() and (not path.is_file() or path.stat().st_nlink != 1):
        raise ValueError(f"{path}: expected a regular, unlinked file")
    return path


def edit_text(path, args, tool):
    if tool == "Write":
        if not isinstance(args.get("content"), str):
            raise ValueError("Missing write content")
        return args["content"]
    text = path.read_bytes().decode("utf-8") if path.exists() else ""
    edits = args.get("edits") if tool == "MultiEdit" else [args]
    if not edits:
        raise ValueError("Missing edits")
    for edit in edits:
        old, new = edit["old_string"], edit["new_string"]
        if not old and not text:
            text = new
        elif not old or old not in text or (not edit.get("replace_all") and text.count(old) != 1):
            raise ValueError(f"{path}: edit does not match unambiguously")
        else:
            text = text.replace(old, new, -1 if edit.get("replace_all") else 1)
    return text


HEADER = re.compile(r"(\*\*\* (?:Add File|Delete File|Update File|Move to): )(.+)")


def patch_contents(patch, cwd, roots):
    # Map every path, including move destinations, to a flat temporary filename.
    # Codex applies the hunks itself, with the same matching rules as the real edit.
    lines = patch.strip().split("\n")
    if not lines or lines[0].strip() != "*** Begin Patch" or lines[-1].strip() != "*** End Patch":
        raise ValueError("Expected an apply_patch document")
    files = {}
    for i in range(1, len(lines) - 1):
        line = lines[i].rstrip("\r")
        if not line.lstrip().startswith("***") or line == "*** End of File":
            continue
        header = HEADER.fullmatch(line)
        if not header:
            raise ValueError("Cannot preview patch header: " + line)
        path = target(header[2].strip(), cwd, roots)
        if path == foundation and ("Delete File" in header[1] or
                                   lines[i + 1].startswith("*** Move to:")):
            raise ValueError(f"{path} must remain a regular file")
        files.setdefault(path, f"file{len(files)}")
        lines[i] = header[1] + files[path]
    if not files:
        raise ValueError("Patch has no file changes")
    if all(is_hook(path) for path in files):
        return {}
    with tempfile.TemporaryDirectory(prefix="lean-preview-") as directory:
        tmp = Path(directory)
        for path, alias in files.items():
            if path.exists():
                shutil.copyfile(path, tmp / alias)
        helper = shutil.which("apply_patch")
        if not helper:
            codex = shutil.which("codex")
            if not codex:
                raise ValueError("Cannot preview the patch without Codex's apply_patch command")
            helper = tmp / "apply_patch"
            helper.symlink_to(codex)
        result = subprocess.run([helper], input="\n".join(lines) + "\n", cwd=tmp,
                                capture_output=True, text=True, timeout=30)
        if result.returncode:
            message = result.stderr or result.stdout
            for path, alias in reversed(files.items()):
                message = message.replace(alias, str(path))
            raise ValueError(message.strip() or "Could not preview patch")
        return {path: (tmp / alias).read_bytes().decode("utf-8")
                for path, alias in files.items() if not is_hook(path) and (tmp / alias).is_file()}


def proposed_files(event):
    tool = event.get("tool_name")
    args = event.get("tool_input") or {}
    if isinstance(args, str):
        args = {"input": args}
    cwd = Path(event.get("cwd") or Path.cwd()).resolve()
    if tool in ("Bash", "exec_command"):
        workdir = (cwd / (args.get("workdir") or ".")).resolve()
        check_shell(args.get("command") or args.get("cmd") or args.get("input", ""), workdir)
        return {}
    if tool == "apply_patch":
        patch = args.get("input") or args.get("patch") or args.get("command", "")
        return patch_contents(patch, cwd, source_roots())
    if tool in ("Edit", "Write", "MultiEdit"):
        path = target(args.get("file_path"), cwd, source_roots())
        return {} if is_hook(path) else {path: edit_text(path, args, tool)}
    return {}
