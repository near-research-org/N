"""Decode the existing typed-scope wire format for Bend's search reader."""

from functools import lru_cache
from urllib.parse import quote


def app(*terms):
    result, *args = terms
    for arg in args:
        result = ("@", result, arg)
    return result


def program(text, nodes):
    stack = []
    for word in text.split():
        if word.startswith("#"):
            stack.append(nodes[int(word[1:])])
        elif word.startswith("s"):
            stack.append("".join(chr(int(i)) for i in word[1:].split(",") if i))
        elif word.startswith("n"):
            stack.append(int(word[1:]))
        elif word == "A":
            stack.append("")
        elif word in ("B", "C"):
            item, prefix = stack.pop(), stack.pop()
            stack.append((prefix + "." if prefix else "") + str(item))
        elif word in ("D", "I", "K", "L", "M", "N", "O", "P"):
            stack.append(word)
        elif word in ("E", "H"):
            stack[-1] = "level"
        elif word in ("F", "G", "J"):
            stack.pop()
            stack[-1] = "level"
        elif word == "Q":
            stack[-1] = ("bound", stack[-1])
        elif word == "R":
            stack[-1] = "sort"
        elif word == "S":
            stack.pop()
            stack[-1] = "c" + quote(stack[-1], safe=".")
        elif word == "T":
            arg = stack.pop()
            stack[-1] = app(stack[-1], arg)
        elif word in ("U", "i", "j", "k"):
            if word == "U":
                _, typ, x, y = stack[-4:]
                del stack[-4:]
                stack.append(app("cEq", typ, x, y))
            else:
                x, y = stack[-2:]
                del stack[-2:]
                stack.append(app({"i": "cIff", "j": "cAnd", "k": "cOr"}[word], x, y))
        elif word in ("V", "W", "l"):
            _, dom, body, _ = stack[-4:]
            del stack[-4:]
            if word == "l":
                stack.pop()
                stack.append(app("cExists", dom, ("lambda", dom, body)))
            else:
                stack.append(("pi" if word == "W" else "lambda", dom, body))
        elif word == "X":
            _, typ, value, body, _ = stack[-5:]
            del stack[-5:]
            stack.append(app(("lambda", typ, body), value))
        elif word in ("Y", "Z"):
            stack[-1] = "lit" + quote(repr(stack[-1]), safe="")
        elif word == "[":
            typ, index, arg = stack[-3:]
            del stack[-3:]
            stack.append(app("proj" + quote(typ, safe=".") + "." + str(index), arg))
        else:
            raise ValueError("Invalid typed search opcode " + word)
    return stack


def postfix(term, outer, nested=0):
    # Use an explicit stack: large imported expressions can be deeper than
    # Python's recursion limit, and repeated concatenation copies their prefix.
    work = [(term, nested)]
    tokens = []
    while work:
        node, depth = work.pop()
        if isinstance(node, str):
            tokens.append(node)
            continue
        if node[0] == "bound":
            index = node[1]
            tokens.append(
                "b" + str(index)
                if index < depth
                else "v" + str(outer - 1 - (index - depth))
            )
            continue
        tag, left, right = node
        if tag == "@":
            work.extend((("@", 0), (right, depth), (left, depth)))
        else:
            work.extend(
                (("@", 0), (right, depth + 1), ("@", 0), (left, depth), (tag, 0))
            )
    return " ".join(tokens)


@lru_cache(maxsize=256)
def projection(packed):
    nodes = []
    if packed.startswith("~"):
        *rows, packed = packed[1:].split("|")
        for row in rows:
            (term,) = program(row, nodes)
            nodes.append(term)
    _, _, term = program(packed, nodes)
    domains = []
    while isinstance(term, tuple) and term[0] == "pi":
        domains.append(postfix(term[1], len(domains)))
        term = term[2]
    return postfix(term, len(domains)), ";".join(domains)
