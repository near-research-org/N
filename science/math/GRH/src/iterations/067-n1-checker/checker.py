"""Read N1 bracket records and emit explicit certificates for Kernel.lean."""
import argparse
import json
import re
from pathlib import Path


class Rejected(ValueError):
    pass


def parse(text):
    if not isinstance(text, str):
        raise Rejected("A flower must be bracket text")
    stack, root = [], None
    for ch in text:
        if ch.isspace():
            continue
        if ch == "(":
            if root is not None:
                raise Rejected("More than one root")
            stack.append([])
        elif ch == ")" and stack:
            flower = tuple(stack.pop())
            if stack:
                stack[-1].append(flower)
            else:
                root = flower
        else:
            raise Rejected("Only balanced brackets and whitespace are flower syntax")
    if stack or root is None:
        raise Rejected("Unclosed or missing flower")
    return root


def draw(f):
    return "(" + "".join(map(draw, f)) + ")"


def canonical(f):
    return tuple(sorted(map(canonical, f)))


def lean(f):
    return "(.center " + lean_list(f) + ")"


def lean_list(xs):
    return "[" + ", ".join(map(lean, xs)) + "]"


def trans(a, b):
    return f"(Placement.trans {a} {b})"


def normalize_certificate(f):
    current = list(f)
    proof = f"(Placement.refl {lean(f)})"
    for i, child in enumerate(f):
        normal, child_proof = normalize_certificate(child)
        if normal != child:
            step = (f"(Placement.inside {lean_list(current[:i])} "
                    f"{lean_list(current[i+1:])} {child_proof})")
            proof = trans(proof, step)
            current[i] = normal
    for i in range(1, len(current)):
        j = i
        while j and current[j] < current[j - 1]:
            step = (f"(Placement.swap {lean_list(current[:j-1])} "
                    f"{lean(current[j-1])} {lean(current[j])} "
                    f"{lean_list(current[j+1:])})")
            proof = trans(proof, step)
            current[j-1], current[j] = current[j], current[j-1]
            j -= 1
    return tuple(current), proof


def same_certificate(a, b):
    if a == b:
        return f"(Placement.refl {lean(a)})"
    an, ap = normalize_certificate(a)
    bn, bp = normalize_certificate(b)
    if an != bn:
        raise Rejected(f"Different placements: {draw(a)} and {draw(b)}")
    return trans(ap, f"(Placement.symm {bp})")


def fields(obj, keys):
    if not isinstance(obj, dict) or set(obj) != set(keys):
        raise Rejected(f"Expected exactly these fields: {', '.join(keys)}")


def identifier(name):
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_.-]+", name):
        raise Rejected("Record and hole names use ASCII letters, digits, '.', '_' or '-'")
    return name


def check(document):
    fields(document, ["records"])
    if not isinstance(document["records"], list):
        raise Rejected("records must be a list")
    done, hole_registry, results = {}, {}, []
    for index, record in enumerate(document["records"]):
        fields(record, ["name", "claim", "proof"])
        name = identifier(record["name"])
        if name in done:
            raise Rejected(f"Duplicate record {name}")
        claim, proof = record["claim"], record["proof"]
        fields(claim, ["kind", "left", "right"])
        kind, a, b = claim["kind"], parse(claim["left"]), parse(claim["right"])
        if kind not in ("placement", "next"):
            raise Rejected("A claim is placement or next")
        if not isinstance(proof, dict):
            raise Rejected("proof must be an object")
        rule, holes, cert = proof.get("rule"), {}, None

        def ref(key, expected):
            other = done.get(identifier(proof.get(key)))
            if other is None or other["kind"] != expected:
                raise Rejected(f"{key} must name an earlier {expected} record")
            return other

        if rule == "hole":
            fields(proof, ["rule", "name"])
            if kind != "next":
                raise Rejected("Only agreeing-line claims may be holes")
            hid = identifier(proof["name"])
            meaning = (canonical(a), canonical(b))
            if hid in hole_registry and hole_registry[hid] != meaning:
                raise Rejected(f"Conflicting meanings for hole {hid}")
            hole_registry[hid] = meaning
            holes[hid] = (a, b)
            term = f"(.lineHole ⟨{json.dumps(hid)}, {lean(a)}, {lean(b)}⟩)"
        elif rule == "transport":
            fields(proof, ["rule", "from"])
            if kind != "next":
                raise Rejected("Transport requires a next claim")
            old = ref("from", "next")
            ca = same_certificate(old["a"], a)
            cb = same_certificate(old["b"], b)
            holes = old["holes"].copy()
            term = f"(.transport {ca} {cb} record_{old['index']})"
        else:
            if kind != "placement":
                raise Rejected("Agreeing-line claims require a named hole or its transport")
            if rule == "shape":
                fields(proof, ["rule"])
                cert = same_certificate(a, b)
            elif rule == "symm":
                fields(proof, ["rule", "from"])
                old = ref("from", "placement")
                cert = trans(same_certificate(a, old["b"]),
                    trans(f"(Placement.symm {old['cert']})", same_certificate(old["a"], b)))
            elif rule == "trans":
                fields(proof, ["rule", "first", "second"])
                x, y = ref("first", "placement"), ref("second", "placement")
                cert = trans(same_certificate(a, x["a"]), trans(x["cert"],
                    trans(same_certificate(x["b"], y["a"]),
                    trans(y["cert"], same_certificate(y["b"], b)))))
            elif rule == "wrap":
                fields(proof, ["rule", "from"])
                old = ref("from", "placement")
                cert = trans(same_certificate(a, (old["a"],)),
                    trans(f"(Placement.wrap {old['cert']})",
                    same_certificate((old["b"],), b)))
            elif rule == "merge":
                fields(proof, ["rule", "first", "second"])
                x, y = ref("first", "placement"), ref("second", "placement")
                cert = trans(same_certificate(a, x["a"] + y["a"]),
                    trans(f"(Placement.merge {x['cert']} {y['cert']})",
                    same_certificate(x["b"] + y["b"], b)))
            else:
                raise Rejected(f"Unknown rule {rule!r}")
            term = f"(.placement {cert})"
        result = dict(index=index, name=name, kind=kind, a=a, b=b, cert=cert,
                      holes=holes, term=term)
        done[name] = result
        results.append(result)
    return results


def emit(results):
    lines = ["import Kernel", "", "open N1", ""]
    for r in results:
        name = f"record_{r['index']}"
        claim = f"(.{r['kind']} {lean(r['a'])} {lean(r['b'])})"
        lines += [f"-- {r['name']}", f"def {name} : Proof {claim} :=", "  " + r["term"]]
        hs = [f"⟨{json.dumps(k)}, {lean(a)}, {lean(b)}⟩" for k, (a, b) in r["holes"].items()]
        lines += [f"example : {name}.holes = [{', '.join(hs)}] := rfl"]
        if r["holes"]:
            lines += [f"theorem {name}_conditional (line : Shape → ℕ)",
                f"    (holes : ∀ h ∈ {name}.holes, h.holds line) :",
                f"    Claim.holds line {claim} := {name}.sound line holes",
                f"#print axioms {name}_conditional", ""]
        else:
            lines += [f"theorem {name}_closed (line : Shape → ℕ) :",
                f"    Claim.holds line {claim} := {name}.closed rfl line",
                f"#print axioms {name}_closed", ""]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("records", type=Path)
    ap.add_argument("--emit", type=Path, help="write Lean certificates; compile them separately")
    args = ap.parse_args()
    try:
        results = check(json.loads(args.records.read_text()))
    except (Rejected, RecursionError, json.JSONDecodeError, OSError) as e:
        ap.exit(1, f"rejected: {e}\n")
    if args.emit:
        args.emit.write_text(emit(results))
    for r in results:
        print(json.dumps(dict(name=r["name"],
            status="conditional" if r["holes"] else "placement-checked",
            left=draw(r["a"]), right=draw(r["b"]),
            holes=[dict(name=k, before=draw(a), after=draw(b))
                   for k, (a, b) in r["holes"].items()])))


if __name__ == "__main__":
    main()
