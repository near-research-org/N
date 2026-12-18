import re

from lint import header_command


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


def format_lean(path, source, masked, errors):
    return format_header(format_noncomputable(path, source, masked, errors))
