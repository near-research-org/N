#!/usr/bin/env python3
"""Format Lean headers and lint staged Lean and Lake files. Pass paths to work on disk without staging."""
import os
import re
import subprocess
import sys
import tempfile
try:
    import tomllib
except ImportError:
    from pip._vendor import tomli as tomllib
from pathlib import Path
from string import ascii_lowercase


def git(*args):
    return subprocess.check_output(["git", *args])


# Approved repository paths. New files require an explicit edit here.
approved_paths = frozenset("""\
.agents/skills/humanizer/SKILL.md
.codex/hooks.json
.codex/hooks/check.py
.codex/hooks/guard.py
AGENTS.md
Foundations/ToN/FTN.lean
Foundations/ToN/Kernel.lean
Foundations/ToN/Kernel.md
Foundations/ToN/N.lean
Foundations/ToN/Point.lean
Foundations/ToN/Space.lean
Foundations/ToN/Category.lean
Foundations/ToN/Time.lean
Foundations/ZFC/EmptySet.lean
Foundations/ZFC/Extensionality.lean
Foundations/ZFC/Infinity.lean
Foundations/ZFC/Pairing.lean
Foundations/ZFC/PowerSet.lean
Foundations/ZFC/Replacement.lean
Foundations/ZFC/Separation.lean
Foundations/ZFC/Union.lean
Hilbert's Problems/01 - Continuum Hypothesis.lean
Hilbert's Problems/02 - Consistency of Arithmetic.lean
Hilbert's Problems/03 - Scissors Congruence of Polyhedra.lean
Hilbert's Problems/04 - Geometries with Straight Lines as Shortest Paths.lean
Hilbert's Problems/05 - Continuous Groups and Lie Groups.lean
Hilbert's Problems/06 - Axiomatization of Physics.lean
Hilbert's Problems/07 - Transcendence of Algebraic Powers.lean
Hilbert's Problems/08 - The Riemann Hypothesis and the Distribution of Primes.lean
Hilbert's Problems/09 - Reciprocity Laws in Number Fields.lean
Hilbert's Problems/10 - Decidability of Diophantine Equations.lean
Hilbert's Problems/11 - Quadratic Forms over Number Fields.lean
Hilbert's Problems/12 - Explicit Class Field Theory.lean
Hilbert's Problems/13 - Seventh-Degree Equations and Functions of Two Variables.lean
Hilbert's Problems/14 - Finite Generation of Invariant Rings.lean
Hilbert's Problems/15 - Schubert Calculus and Enumerative Geometry.lean
Hilbert's Problems/16 - Topology of Real Algebraic Curves and Limit Cycles.lean
Hilbert's Problems/17 - Sums of Squares of Rational Functions.lean
Hilbert's Problems/18 - Crystallographic Groups, Tilings and Sphere Packing.lean
Hilbert's Problems/19 - Analyticity of Variational Solutions.lean
Hilbert's Problems/20 - Existence of Solutions to Boundary Value Problems.lean
Hilbert's Problems/21 - Linear Differential Equations with Prescribed Monodromy.lean
Hilbert's Problems/22 - Uniformization by Automorphic Functions.lean
Hilbert's Problems/23 - Calculus of Variations.lean
Langlands/Cost.lean
Langlands/Information.lean
Langlands/Natural.lean
Langlands/Naturals.lean
Langlands/Primes/Memory/1.lean
Langlands/Primes/Memory/2.lean
Langlands/Primes/Memory/3.lean
Langlands/Primes/Memory/5.lean
Langlands/Primes/Memory/7.lean
Langlands/Primes/Memory/i.lean
Langlands/Primes/Memory/ζ.lean
Langlands/Primes/Time/1.lean
Langlands/Primes/Time/2.lean
Langlands/Primes/Time/3.lean
Langlands/Primes/Time/5.lean
Langlands/Primes/Time/7.lean
Langlands/Primes/Time/i.lean
Langlands/Primes/Time/ζ.lean
Langlands/SetTheory/Cardinality.lean
Langlands/SetTheory/Dependencies.lean
Langlands/SetTheory/EmptyTick.lean
Langlands/SetTheory/Hierarchy.lean
Langlands/SetTheory/Lean/Answers.lean
Langlands/SetTheory/Lean/EmptySet.lean
Langlands/SetTheory/Lean/Extensionality.lean
Langlands/SetTheory/Lean/OrderedSearch.lean
Langlands/SetTheory/Lean/Representatives.lean
Langlands/SetTheory/Ordinal.lean
Langlands/SetTheory/Set.lean
Langlands/SetTheory/Singleton.lean
Langlands/SetTheory/Support.lean
Langlands/SetTheory/Trajectories.lean
Langlands/SetTheory/Traversals.lean
Langlands/SetTheory/∅.lean
Millennium Problems/.gitkeep
lakefile.toml
lean-toolchain
""".splitlines())


def check_paths():
    indexed = {os.fsdecode(name) for name in git("ls-files", "--cached", "-z").split(b"\0") if name}
    unexpected = indexed - approved_paths
    if unexpected:
        sys.exit("Unapproved paths in the commit:\n" + "\n".join(sorted(unexpected)))


header_command = re.compile(r"module|prelude|(?:(?:public|meta|all)\s+)*import\s+.+")


def format_header(source):
    lines = source.splitlines(keepends=True)
    nl = "\r\n" if "\r\n" in source else "\n"
    header = []
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        if line and not header_command.fullmatch(line):
            break
        if line:
            header.append(line + nl)
        i += 1
    for command in (r"namespace\s+\S+", r"noncomputable section"):
        if i == len(lines) or not re.fullmatch(command, lines[i].strip()):
            continue
        if header:
            header.append(nl)
        header.append(lines[i].strip() + nl)
        i += 1
        while i < len(lines) and not lines[i].strip():
            i += 1
    if header and i < len(lines):
        header.append(nl)
    return "".join(header + lines[i:])


foundation = Path("Foundations/ToN/N.lean")
order_alphabet = ("«0»", "«1»", "«2»", "«3»", "i", "«5»", "ζ", "«7»")
level_name = r"(?<!\w)[a-z](?![\w'])"
consult = "Stop at 7. Ask the user for the next symbol before extending N's alphabet."


def universe_error(names, start=0):
    expected = ascii_lowercase[start:start + len(names)]
    if len(expected) < len(names):
        return "universe names run from a through z"
    if names != list(expected):
        return "expected " + " ".join(expected)


def lint_header(path, source):
    if path.resolve() == foundation.resolve():
        if source.partition("\n")[0].strip() != "prelude":
            yield f"{path}:1: the first line must be prelude"
        if re.search(r"\bimport\b", source):
            yield f"{path}: the foundation must have zero imports"
    lines = [(i, line.strip()) for i, line in enumerate(source.splitlines(), 1) if line.strip()]
    body = iter(lines)
    first = next((line for _, line in body if not header_command.fullmatch(line)), "")
    opening = re.fullmatch(r"namespace\s+(\S+)", first)
    in_ton = foundation.resolve().parent in path.resolve().parents
    if not opening or (in_ton and opening[1] != "N"):
        expected = "namespace N" if in_ton else "a namespace"
        yield f"{path}: expected {expected} immediately after the file header"
        return
    name = opening[1]
    sections = 0
    for number, line in body:
        if re.match(r"namespace\b", line):
            yield f"{path}:{number}: only one namespace is allowed"
            return
        if re.match(r"(?:noncomputable\s+)?section\b", line):
            sections += 1
        elif re.match(r"end\b", line):
            if sections:
                sections -= 1
            elif line.split() == ["end", name] and number == lines[-1][0]:
                return
            else:
                yield f"{path}:{number}: close namespace {name} only at the end of the file"
                return
    yield f"{path}: expected end {name} on the last line"


def lint_category_universe(path, source):
    shared = ascii_lowercase[0]
    if not re.search(rf"(?m)^[ \t]*universe[ \t]+{shared}\s*$", source):
        yield f"{path}: declare universe {shared} before Order"
    types = ("Order", "Memory", "Frame", "Category", "Transpose")
    for name in types:
        if not re.search(rf"\binductive\s+{name}\s*:\s*Type\s+{shared}\s+where\b", source):
            yield f"{path}: declare {name} in Type {shared}"

    reference = re.compile(r"\b(" + "|".join(types) + r")\b(?!\.(?!\{))")
    signatures = re.compile(
        r"\binductive\s+(\w+)[^|]*?\bwhere\b.*?(?=^[^\s|]|\Z)|\bdef\s+.*?(?=:=)", re.M | re.S
    )
    for signature in signatures.finditer(source):
        for ref in reference.finditer(signature[0]):
            if ref[1] == signature[1]:
                # Within its own constructors Lean binds the recursive type locally.
                continue
            if not signature[0].startswith(".{" + shared + "}", ref.end()):
                line = source.count("\n", 0, signature.start() + ref.start()) + 1
                yield f"{path}:{line}: write {ref[1]}.{{{shared}}} to use the shared universe"


level_token = re.compile(rf"\s*(i?max\b|{level_name}|\+\s*\d+|\d+|_|\(|\))")


def level_names(expression):
    """Read a level built from names, max/imax and numeric offsets."""
    names = set()
    depth = 0
    pos = 0
    while token := level_token.match(expression, pos):
        atom = token[1]
        if atom == "(":
            depth += 1
        elif atom == ")":
            depth -= 1
            if depth <= 0:
                break
        elif atom in ascii_lowercase:
            names.add(atom)
            if pos == 0:
                break
        elif atom.isdecimal() or atom == "_":
            return set()
        pos = token.end()
    return names


def lint_universes(path, source):
    if path.resolve() == foundation.resolve():
        yield from lint_category_universe(path, source)
        order = re.search(r"(?ms)^inductive\s+Order\b[^|]*?\bwhere\b(.*?)(?=^[^\s|]|\Z)", source)
        symbols = [part.strip() for part in order[1].split("|")[1:]] if order else []
        if len(symbols) > len(order_alphabet) or any(re.fullmatch(r"«?(?:[89]|[1-9]\d+)»?", n) for n in symbols):
            yield f"{path}: N.Order: {consult}"
        elif tuple(symbols) != order_alphabet:
            yield f"{path}: N.Order: expected {' '.join(order_alphabet)}"

    declarations = re.compile(
        r"(?<![.«])\b(?:inductive|structure|class)\s+(.+?)"
        r"(?=\b(?:where|extends)\b|:=|^\s*\||\n\S|\Z)", re.S | re.M
    )
    for declaration in declarations.finditer(source):
        signature = declaration[1].strip()
        while True:
            signature, removed = re.subn(r"\([^()]*\)|\{[^{}]*\}|\[[^\[\]]*\]", " ", signature)
            if not removed:
                break
        if not re.search(r"(?:[:→]|->)\s*(?:Prop|Type|Sort)\b[^:→]*$", signature):
            line = source.count("\n", 0, declaration.start()) + 1
            yield f"{path}:{line}: declare the result universe explicitly, for example : Type a"

    declaration_start = re.compile(
        r"(?<![.«])\b(?:def|abbrev|theorem|lemma|inductive|structure|class|instance|opaque|axiom|example|variable)\b(?!»)"
    )
    levels = re.compile(r"(?<![.«])\b(?:Sort|Type)\b(?!»)|\.\{([^}]*)\}")
    pending = {}
    scopes = [0]
    lines = source.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        i += 1
        if not line or re.fullmatch(r"@\[.*\]", line):
            continue
        if re.match(r"universes?\b", line):
            keyword, *names = line.split()
            error = universe_error(names, scopes[-1])
            if error or keyword != "universe" or len(names) != 1:
                yield f"{path}:{i}: universe names: {error or 'declare one universe at a time'}"
                return
            name = names[0]
            pending[name] = i
            scopes[-1] += 1
            continue
        if re.match(r"(?:noncomputable\s+)?(?:namespace|section)\b", line):
            scopes.append(scopes[-1])
            continue
        elif re.match(r"end\b", line) and len(scopes) > 1:
            scopes.pop()
            continue
        if header_command.fullmatch(line):
            continue
        if not scopes[-1] and declaration_start.search(line):
            yield f"{path}:{i}: declare 'universe a' before the first declaration in this scope"
            return
        start = i - 1
        indent = len(lines[start]) - len(lines[start].lstrip())
        while i < len(lines) and (not lines[i].strip() or lines[i][:indent + 1].isspace()):
            i += 1
        command = "\n".join(lines[start:i])
        used = set()
        for level in levels.finditer(command):
            number = start + 1 + command.count("\n", 0, level.start())
            args = level[1].split(",") if level[1] is not None else [command[level.end():]]
            for arg in args:
                names = level_names(arg)
                if not names or not names.issubset(ascii_lowercase[:scopes[-1]]):
                    yield f"{path}:{number}: use a declared universe level, for example 'a' or 'a + 1'"
                    return
                used.update(names)
        for name, number in pending.items():
            if name not in used:
                yield f"{path}:{number}: move universe {name} directly before its first use"
        pending.clear()
    for name, number in pending.items():
        yield f"{path}:{number}: unused universe {name}"


def format_noncomputable(path, source, masked, errors):
    if "noncomputable" not in masked:
        return source
    masked = re.sub(r"«[^»]*»", lambda m: "_" * len(m[0]), masked)
    nl = "\r\n" if "\r\n" in source else "\n"
    opening = re.search(r"(?m)^[ \t]*namespace[ \t]+\S+\s*", masked)
    closing = re.search(r"(?m)^[ \t]*end[ \t]+\S+\s*\Z", masked)
    if not opening or not closing:
        return source
    start, stop = opening.end(), closing.start()
    sections = list(re.finditer(r"(?m)^[ \t]*noncomputable[ \t]+section\b([^\n]*)", masked))
    if sections:
        end = re.search(r"(?m)^[ \t]*end\s*\Z", masked[:stop])
        if len(sections) != 1 or sections[0].start() != start or sections[0][1].strip() or not end:
            errors.append(f"{path}: use one anonymous noncomputable section directly inside the namespace")
            return source
        start, stop = sections[0].end(), end.start()

    # Work from the masked offsets so strings containing Lean code stay intact.
    declarations = r"\b(?:def|abbrev|instance|opaque|example|inductive|structure|class)\b"
    modifiers = list(re.finditer(r"\bnoncomputable\s+(?=" + declarations + ")", masked[start:stop]))
    if not sections and not modifiers:
        return source
    body = source[start:stop]
    for match in reversed(modifiers):
        body = body[:match.start()] + body[match.end():]
    body = body.strip("\r\n")
    if re.search(declarations, masked[start:stop]):
        body = "noncomputable section" + nl * 2 + body + nl * 2 + "end"
    return source[:opening.end()] + (body + nl * 2 if body else "") + source[closing.start():]


def format_lean(path, source, errors):
    tokens = re.compile(
        r'(?P<string>r(?P<hashes>#+)".*?"(?P=hashes)|"(?:\\.|[^"\\])*")|«[^»]*»'
        r'|(?P<comment>--|/-)|(?P<option>\bset_option\b)'
        r'|(?P<inline>\b(?:def|abbrev|theorem|lemma|inductive|structure|class|instance|opaque|axiom)'
        r'\s+(?:[\w.ʹ\']|«[^»]*»)+\.\{)', re.S
    )
    code = []
    start = 0
    for match in tokens.finditer(source):
        if match["string"]:
            code.extend((source[start:match.start()], re.sub(r"[^\n]", " ", match[0])))
            start = match.end()
        if match["inline"]:
            names = [name.strip() for name in source[match.end():].partition("}")[0].split(",")]
            error = universe_error(names)
            if error:
                line = source.count("\n", 0, match.start()) + 1
                errors.append(f"{path}:{line}: inline universe names: {error}")
        if match["comment"] or match["option"]:
            line = source.count("\n", 0, match.start()) + 1
            if match["comment"]:
                errors.append(f"{path}:{line}: Lean comments and docstrings are prohibited")
                return source
            errors.append(f"{path}:{line}: local Lean options are prohibited")
    code.append(source[start:])
    masked = "".join(code)
    errors.extend(lint_header(path, masked))
    errors.extend(lint_universes(path, masked))
    return format_header(format_noncomputable(path, source, masked, errors))


# Require the project policy even if a target uses a dotted or inline table.
required = {
    **dict.fromkeys("""
        warningAsError warn.sorry cbv.warning grind.warning checkBinderAnnotations
        compiler.checkMeta simp.rfl.checkTransparency structure.strictResolutionOrder
        structureDiamondWarning linter.all linter.extra
        linter.csimpNoncomputable linter.tacticCheckInstances
        linter.unusedVariables.analyzeTactics
    """.split(), True),
    **dict.fromkeys("""
        linter.missingDocs autoImplicit relaxedAutoImplicit allowUnsafeReducibility compiler.relaxedMetaCheck
    """.split(), False),
}
codegen = {"genCtorIdx": False, "genInjectivity": False,
           "backward.match.sparseCases": False}


def options(table, prefix=""):
    for key, value in table.items():
        name = prefix + key
        if isinstance(value, dict):
            yield from options(value, name + ".")
        else:
            yield name, value


def lint_config(path, source):
    try:
        config = tomllib.loads(source)
    except ValueError as exc:
        yield f"{path}: {exc}"
        return
    if path.resolve() == Path("lakefile.toml").resolve():
        if config.get("moreLeanArgs") != ["--trust=0"]:
            yield f"{path}: require --trust=0 with no additional compiler arguments"
        root = dict(options(config.get("leanOptions", {})))
        for name, expected in required.items():
            if root.get(name) is not expected:
                yield f"{path}: require {name} = {str(expected).lower()}"

    def visit(table, scope):
        for key, value in table.items():
            if key in ("leanOptions", "moreServerOptions", "lintOptions"):
                allowed = required.copy()
                if scope == "lean_lib" and table.get("name") in ("N", "FTN"):
                    allowed.update(codegen)
                if scope == "lean_lib" and table.get("name") == "FTN":
                    allowed.update(maxRecDepth=65536, maxHeartbeats=2000000)
                for name, setting in options(value):
                    if name not in allowed or setting != allowed[name] or type(setting) is not type(allowed[name]):
                        yield f"{path}: unapproved {scope} option {name} = {setting}"
            elif key in ("moreLeanArgs", "weakLeanArgs", "moreServerArgs", "moreGlobalServerArgs"):
                if table is not config or key != "moreLeanArgs" or value != ["--trust=0"]:
                    yield f"{path}: unapproved compiler arguments in {scope}.{key}"
            elif isinstance(value, dict):
                yield from visit(value, key)
            elif isinstance(value, list):
                for item in value:
                    if isinstance(item, dict):
                        yield from visit(item, key)

    yield from visit(config, "package")


staged = len(sys.argv) == 1
if staged:
    check_paths()
    names = git("diff", "--cached", "--name-only", "--diff-filter=ACMR", "-z", "--", "*.lean", "*.toml")
    if not git("ls-files", "--stage", "--", "lakefile.toml").startswith(b"100"):
        sys.exit("lakefile.toml must remain a regular tracked file")
    if not git("ls-files", "--stage", "--", str(foundation)).startswith(b"100"):
        sys.exit(f"{foundation} must remain a regular tracked file")
    paths = [Path(os.fsdecode(name)) for name in names.split(b"\0") if name]
else:
    paths = [Path(name) for name in sys.argv[1:]]

changes = []
errors = []
for path in paths:
    if path.suffix not in (".lean", ".toml"):
        continue
    if staged:
        mode = git("--literal-pathspecs", "ls-files", "-s", "--", str(path))
        if not mode.startswith(b"100"):
            continue
    elif path.is_symlink() or not path.is_file():
        sys.exit(f"{path}: expected a regular file")
    data = git("show", ":" + str(path)) if staged else path.read_bytes()
    source = data.decode("utf-8")
    if path.suffix == ".toml":
        errors.extend(lint_config(path, source))
        continue
    formatted = format_lean(path, source, errors).encode("utf-8")
    if formatted != data:
        if staged and (path.is_symlink() or not path.is_file() or path.read_bytes() != data):
            errors.append(f"{path}: needs formatting, unstaged edits preserved")
        changes.append((path, formatted))

if errors:
    sys.exit("\n".join(errors))
for path, formatted in changes:
    path.write_bytes(formatted)
    if staged:
        git("--literal-pathspecs", "add", "--", str(path))
    print(f"Formatted {path}")

if staged:
    lean_files = [str(path) for path in paths if path.suffix == ".lean"]
    if lean_files:
        # Build only the staged modules and their imports, isolated from local edits.
        with tempfile.TemporaryDirectory(prefix="lean-index-") as root:
            git("checkout-index", "--all", "--prefix=" + root + os.sep)
            result = subprocess.run(["lake", "build", *lean_files], cwd=root)
            if result.returncode:
                sys.exit(result.returncode)
