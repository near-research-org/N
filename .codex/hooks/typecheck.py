import re
from string import ascii_lowercase

from lint import foundation, header_command


order_alphabet = ("«0»", "«1»", "«2»", "«3»", "i", "«5»", "ζ", "«7»")
level_name = r"(?<!\w)[a-z](?![\w'])"
consult = "Stop at 7. Ask the user for the next symbol before extending N's alphabet."


def universe_error(names, start=0):
    expected = ascii_lowercase[start:start + len(names)]
    if len(expected) < len(names):
        return "universe names run from a through z"
    if names != list(expected):
        return "expected " + " ".join(expected)


def check_category_universe(path, source):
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


def typecheck(path, source):
    inline = re.compile(
        r'«[^»]*»|'
        r'(?P<inline>\b(?:def|abbrev|theorem|lemma|inductive|structure|class|instance|opaque|axiom)'
        r'\s+(?:[\w.ʹ\']|«[^»]*»)+\.\{)', re.S
    )
    for match in inline.finditer(source):
        if match["inline"]:
            names = [name.strip() for name in source[match.end():].partition("}")[0].split(",")]
            error = universe_error(names)
            if error:
                line = source.count("\n", 0, match.start()) + 1
                yield f"{path}:{line}: inline universe names: {error}"

    if path.resolve() == foundation.resolve():
        yield from check_category_universe(path, source)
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
        start = i - 1
        indent = len(lines[start]) - len(lines[start].lstrip())
        while i < len(lines) and (not lines[i].strip() or lines[i][:indent + 1].isspace()):
            i += 1
        command = "\n".join(lines[start:i])
        if not scopes[-1] and declaration_start.search(line):
            signature = command.partition(":=")[0]
            if not (re.match(r"(?:theorem|lemma)\b", line) and re.search(r"\bProp\b", signature)
                    and not levels.search(signature)):
                yield f"{path}:{start + 1}: declare 'universe a' before the first declaration in this scope"
                return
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
