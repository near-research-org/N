"""Rank repeated text spans in an archived Anthropic FLT release for proof-reuse trials."""
import argparse
import hashlib
import re
import tarfile
from collections import Counter
from pathlib import Path, PurePosixPath

# Release sources put top-level declarations at column zero. This is a text
# inventory: Lean still needs to check scopes, instances, and each replacement.
BOUNDARY = re.compile(
    rb"(?m)^(?:(?:private|noncomputable|protected|local|unsafe) +)*"
    rb"(theorem|lemma|def|instance|abbrev|example|structure|inductive|class|namespace|"
    rb"section|end|open|attribute|set_option|variable|variables|notation|scoped|macro|syntax|"
    rb"elab|#\w+|@\[)(?: +([^ :({\n]+))?"
)


def spans(data, minimum):
    matches = list(BOUNDARY.finditer(data))
    for index, declaration in enumerate(matches):
        kind, name = declaration.groups()
        if kind not in (b"theorem", b"lemma") or name in (None, b"solution"):
            continue
        end = matches[index + 1].start() if index + 1 < len(matches) else len(data)
        span = data[declaration.start():end].strip()
        size = sum(bool(line.strip()) for line in span.splitlines())
        if size >= minimum:
            yield hashlib.sha256(span).digest(), name.decode("utf-8"), size


def scan(archive, minimum):
    examples = {}
    copies = Counter()
    with tarfile.open(archive, mode="r|gz", bufsize=262144) as stream:
        for member in stream:
            path = PurePosixPath(member.name)
            if not member.isfile() or path.suffix != ".lean" or path.parent.parts[-2:] != ("P2M", "Sol"):
                continue
            for digest, name, size in spans(stream.extractfile(member).read(), minimum):
                copies[digest] += 1
                examples.setdefault(digest, (name, size, path.name))
    repeated = [key for key, count in copies.items() if count > 1]
    def extra_lines(key):
        return (copies[key] - 1) * examples[key][1]
    print(f"{len(repeated)} distinct repeated texts; {sum(copies[k]-1 for k in repeated)} additional occurrences")
    print(f"{sum(map(extra_lines, repeated))} nonblank lines in occurrences beyond the first")
    for key in sorted(repeated, key=extra_lines, reverse=True)[:10]:
        name, size, file = examples[key]
        print(f"{copies[key]} copies of {size} lines: {name} ({file})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release_tar_gz", type=Path)
    parser.add_argument("--minimum-lines", type=int, default=20)
    args = parser.parse_args()
    scan(args.release_tar_gz, args.minimum_lines)
