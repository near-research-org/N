import re
from pathlib import Path

try:
    import tomllib
except ImportError:
    from pip._vendor import tomli as tomllib


# Approved repository paths. New files require an explicit edit here.
approved_paths = frozenset("""\
.agents/skills/humanizer/SKILL.md
.codex/hooks.json
.codex/hooks/format.py
.codex/hooks/lint.py
.codex/hooks/typecheck.py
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

foundation = Path("Foundations/ToN/N.lean")
header_command = re.compile(r"module|prelude|(?:(?:public|meta|all)\s+)*import\s+.+")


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


def lint_lean(path, source, errors):
    tokens = re.compile(
        r'(?P<string>r(?P<hashes>#+)".*?"(?P=hashes)|"(?:\\.|[^"\\])*")|«[^»]*»'
        r'|(?P<comment>--|/-)|(?P<option>\bset_option\b)', re.S
    )
    code = []
    start = 0
    for match in tokens.finditer(source):
        if match["string"]:
            code.extend((source[start:match.start()], re.sub(r"[^\n]", " ", match[0])))
            start = match.end()
        if match["comment"] or match["option"]:
            line = source.count("\n", 0, match.start()) + 1
            if match["comment"]:
                errors.append(f"{path}:{line}: Lean comments and docstrings are prohibited")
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
