"""Screen shell commands before they can change project files."""
from pathlib import Path
import re
import shlex

from lint import source_roots


READ_COMMANDS = {
    "cat", "cd", "cmp", "command", "cut", "date", "diff", "du", "echo", "false",
    "file", "find", "git", "grep", "head", "ls", "nl", "od", "printf", "pwd",
    "readlink", "realpath", "rg", "shasum", "sort", "stat", "tail", "test",
    "true", "uname", "uniq", "wc", "which", "whoami",
}
GIT_COMMANDS = {
    "add", "blame", "branch", "check-ignore", "check-attr", "commit", "diff",
    "diff-tree", "fetch", "for-each-ref", "grep", "log", "ls-files", "ls-remote",
    "ls-tree", "push", "remote", "rev-list", "rev-parse", "show", "status", "version",
}
DENIED = "Use apply_patch for file changes so the project hook can validate them before writing."


def check_command(words):
    if not words:
        return
    name, args = Path(words[0]).name, words[1:]
    if name == "git":
        while args and args[0] in ("--no-pager", "--no-optional-locks"):
            args = args[1:]
        if len(args) == 3 and args[:2] == ["config", "--get"] and not args[2].startswith("-"):
            return
        if not args or args[0] not in GIT_COMMANDS or any(
            a.startswith(("--output", "--exec", "--ext-diff", "--upload-pack",
                          "--receive-pack", "--work-tree", "--open-files-in-pager"))
            for a in args
        ):
            raise ValueError(DENIED)
    elif name == "lake" and args and args[0] in ("build", "lean", "help", "--version"):
        return
    elif name == "lean" and args in (["--version"], ["--help"], ["--print-prefix"]):
        return
    elif name == "python3" and args == ["-B", "-m", "unittest", "discover", "-s", ".codex/hooks"]:
        return
    elif name == "sed" and len(args) >= 2 and args[0] == "-n" and re.fullmatch(
        r"\d+(?:,(?:\d+|\$))?p", args[1]
    ) and not any(a.startswith("-") for a in args[2:]):
        return
    elif name not in READ_COMMANDS:
        raise ValueError(DENIED)
    if name == "find" and any(a.startswith(("-exec", "-ok", "-delete", "-fprint", "-fls")) for a in args):
        raise ValueError(DENIED)
    if name == "rg" and any(a.startswith(("--pre", "--hostname-bin")) for a in args):
        raise ValueError(DENIED)
    if name == "sort" and any(a.startswith(("-o", "--output", "--compress-program")) for a in args):
        raise ValueError(DENIED)
    if name == "uniq" and len(args) > 1:
        raise ValueError(DENIED)
    if name == "command" and args[:1] not in (["-v"], ["-V"]):
        raise ValueError(DENIED)


def check_rmdir(args, cwd):
    if args[:1] == ["--"]:
        args = args[1:]
    if len(args) != 1 or args[0].startswith("-") or not re.fullmatch(r"[\w./ -]+", args[0]):
        raise ValueError("Use rmdir with one literal directory path and no flags.")
    path = cwd / args[0]
    relative = path.relative_to(Path.cwd())
    if (len(relative.parts) < 2 or relative.parts[0] not in source_roots()
            or path.resolve() != path or not path.is_dir() or any(path.iterdir())):
        raise ValueError("rmdir requires an empty, non-symlink directory below a Lean source root.")


def check_shell(script, cwd):
    if not script or re.search(r"\$(?=[\w({\[!@#$*?\-])|\x60|\\\n", script):
        raise ValueError(DENIED)
    lines = script.splitlines()
    standalone = len(lines) == 1
    for line in lines:
        lexer = shlex.shlex(line, posix=True, punctuation_chars=True)
        lexer.whitespace_split = True
        lexer.commenters = ""
        words = []
        for word in lexer:
            if word in (";", "&&", "||", "|"):
                standalone = False
                check_command(words)
                words = []
            elif word and all(c in "();<>|&" for c in word):
                raise ValueError(DENIED)
            else:
                words.append(word)
        if standalone and words[:1] == ["rmdir"]:
            check_rmdir(words[1:], cwd)
        else:
            check_command(words)
