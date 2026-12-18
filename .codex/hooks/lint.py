import re
from pathlib import Path

try:
    import tomllib
except ImportError:
    from pip._vendor import tomli as tomllib


def source_roots():
    try:
        config = tomllib.loads(Path("lakefile.toml").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return set()
    libraries = config.get("lean_lib", [])
    roots = {glob[:-2] for lib in libraries for glob in lib.get("globs", [])
             if glob.endswith(".+")}
    roots.update(root.removeprefix("«").removesuffix("»")
                 for lib in libraries for root in lib.get("roots", []))
    return roots


foundations = Path("Foundations")
foundation = foundations / "ToN/N.lean"
standard_library = Path("Standard Library")
allowed_imports = {
    foundation: {"import Init.Prelude", "import «Standard Library».Async"},
    standard_library / "Async.lean": {"import «Standard Library».Result"},
    standard_library / "Result.lean": {"import Init.Prelude"},
}
header_command = re.compile(r"module|prelude|(?:(?:public|meta|all)\s+)*import\s+.+")
lean_source = (r"^[ \t]*-- https://github\.com/leanprover/lean4/blob/"
               r"(?:v[0-9]+\.[0-9]+\.[0-9]+|[0-9a-f]{40})/src/")
line_anchor = r"#L[1-9][0-9]*(?:-L[1-9][0-9]*)?[ \t]*\r?$"
bootstrap_note = re.compile(
    lean_source + r"Init/Prelude\.lean" + line_anchor +
    r"\n(?:-- [^\r\n]+\r?\n)+(?=import Init\.Prelude\r?$)", re.M
)


def lint_prelude(path, source):
    needs_prelude = path.is_relative_to(foundations) or path.is_relative_to(standard_library)
    if needs_prelude and source.partition("\n")[0].rstrip("\r") != "prelude":
        yield f"{path}:1: files under {path.parts[0]} must start with prelude"
    for number, line in enumerate(source.splitlines(), 1):
        if not re.match(r"^\s*(?:module\s+)?prelude(?:\s|$)", line):
            continue
        if not needs_prelude:
            yield f"{path}:{number}: prelude is forbidden outside Foundations and Standard Library"
        elif number != 1:
            yield f"{path}:{number}: prelude is only allowed on the first line"


def lint_header(path, source):
    yield from lint_prelude(path, source)
    lines = [(i, line.strip()) for i, line in enumerate(source.splitlines(), 1) if line.strip()]
    if path in allowed_imports:
        count = len(re.findall(r"\bimport\b", source))
        imports = {line for _, line in lines[1:1 + count]}
        if (len(imports) != count or not imports <= allowed_imports[path]
                or len(lines) <= count + 1 or lines[count + 1][1] != "namespace N"):
            yield f"{path}: the only permitted imports are {', '.join(sorted(allowed_imports[path]))}, once each"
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


def lint_lean(path, source, errors):
    if path.resolve() == foundation.resolve():
        source = bootstrap_note.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), source)
    tokens = re.compile(
        r'(?P<string>r(?P<hashes>#+)".*?"(?P=hashes)|"(?:\\.|[^"\\])*")|«[^»]*»'
        r'|(?P<url>' + lean_source + r'(?:[\w-]+/)*[\w-]+\.lean' + line_anchor + r')'
        r'|(?P<comment>--|/-)|(?P<option>\bset_option\b)', re.S | re.M
    )
    code = []
    start = 0
    for match in tokens.finditer(source):
        if match["string"] or match["url"]:
            code.extend((source[start:match.start()], re.sub(r"[^\n]", " ", match[0])))
            start = match.end()
        if match["comment"] or match["option"]:
            line = source.count("\n", 0, match.start()) + 1
            if match["comment"]:
                errors.append(f"{path}:{line}: comments require a pinned Lean 4 source link. "
                              "Only N.lean may explain the Init.Prelude import below its link.")
                return None
            errors.append(f"{path}:{line}: local Lean options are prohibited")
    code.append(source[start:])
    masked = "".join(code)

    errors.extend(lint_header(path, masked))
    return masked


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
