"""Statement fingerprints, the search index, and `n search` (Lean only for `statement`)."""
import json
import sqlite3

import pytest
from typer.testing import CliRunner

from n import lean, packages, search
from n.cli import app
from n.jsonio import write

from conftest import lean_executable


class Rows:
    """Kernel rows in the exporter's layout, built by hand."""

    def __init__(self):
        self.names, self.levels, self.expressions = [[0]], [], []
        self._names = {"": 0}

    def name(self, text: str) -> int:
        if text not in self._names:
            parent, _, last = text.rpartition(".")
            self.names.append([1, self.name(parent), last])
            self._names[text] = len(self.names) - 1
        return self._names[text]

    def _add(self, table, row):
        table.append(row)
        return len(table) - 1

    def zero(self):
        return self._add(self.levels, [0])

    def succ(self, level):
        return self._add(self.levels, [1, level])

    def param(self, name):
        return self._add(self.levels, [4, self.name(name)])

    def sort(self, level):
        return self._add(self.expressions, [3, level])

    def const(self, name, levels=()):
        return self._add(self.expressions, [4, self.name(name), list(levels)])

    def bvar(self, index):
        return self._add(self.expressions, [0, index])

    def app(self, function, *arguments):
        for argument in arguments:
            function = self._add(self.expressions, [5, function, argument])
        return function

    def pi(self, name, domain, body, info=0):
        return self._add(self.expressions, [7, self.name(name), domain, body, info])

    def mdata(self, body):
        return self._add(self.expressions, [10, [], body])

    def keys(self, root):
        canon = search.Canon(search.Terms.from_rows(self.names, self.levels, self.expressions))
        return canon.statement(root)


def nat_comm(a="a", b="b", info=0, swap=False, wrap=False):
    """∀ (a b : Nat), a + b = b + a (or, swapped, b + a = a + b)."""
    r = Rows()
    nat = r.const("Nat")
    x, y = r.bvar(1), r.bvar(0)
    if swap:
        x, y = y, x
    add = r.const("HAdd.hAdd")
    eq = r.app(r.const("Eq"), nat, r.app(add, x, y), r.app(add, y, x))
    if wrap:
        eq = r.mdata(eq)
    return r, r.pi(a, nat, r.pi(b, nat, eq, info), info)


def implication(order):
    """∀ (p q : Prop), [p, q in `order`] → p (a hypothesis telescope that can be reordered)."""
    r = Rows()
    prop = r.sort(r.zero())
    hypotheses = {"p": None, "q": None}
    # Binders p, q first; then hypotheses referring to them; conclusion p.
    depth = 2
    body_refs = []
    for i, name in enumerate(order):
        body_refs.append((name, depth + i))
    conclusion_depth = depth + len(order)
    conclusion = r.bvar(conclusion_depth - 1)  # p is binder 0
    row = conclusion
    for name, at in reversed(body_refs):
        index = at - 1 - (0 if name == "p" else 1)
        row = r.pi("h", r.bvar(index), row)
    del hypotheses
    return r, r.pi("p", prop, r.pi("q", prop, row))


def test_alpha_ignores_binder_names_annotations_and_metadata():
    base = nat_comm()[0].keys(nat_comm()[1])
    for variant in (nat_comm("n", "m"), nat_comm(info=1), nat_comm(wrap=True)):
        assert variant[0].keys(variant[1])["alpha"] == base["alpha"]
    assert base["perm_exact"] and base["binders"] == 2


def test_alpha_separates_different_statements_and_perm_joins_renamings():
    r1, t1 = nat_comm()
    r2, t2 = nat_comm(swap=True)
    k1, k2 = r1.keys(t1), r2.keys(t2)
    # ∀ a b, b + a = a + b is ∀ a b, a + b = b + a with the binders swapped.
    assert k1["alpha"] != k2["alpha"] and k1["perm"] == k2["perm"]


def test_perm_joins_reordered_hypotheses_only():
    r1, t1 = implication(["p", "q"])
    r2, t2 = implication(["q", "p"])
    r3, t3 = implication(["q", "q"])
    k1, k2, k3 = r1.keys(t1), r2.keys(t2), r3.keys(t3)
    assert k1["alpha"] != k2["alpha"] and k1["perm"] == k2["perm"]
    assert k3["perm"] != k1["perm"]
    assert k1["binders"] == 4 and k1["perm_exact"]


def symmetric(pattern):
    """∀ (a b : Nat), P a b → P b a (pattern "ab") or P a a → P b b (pattern "aa")."""
    r = Rows()
    nat, prop_p = r.const("Nat"), r.const("P")
    # Under a, b: a = bvar 1, b = bvar 0; under the hypothesis too: a = bvar 2, b = bvar 1.
    if pattern == "ab":
        hypothesis = r.app(prop_p, r.bvar(1), r.bvar(0))
        conclusion = r.app(prop_p, r.bvar(1), r.bvar(2))
    else:
        hypothesis = r.app(prop_p, r.bvar(1), r.bvar(1))
        conclusion = r.app(prop_p, r.bvar(1), r.bvar(1))
    return r, r.pi("a", nat, r.pi("b", nat, r.pi("h", hypothesis, conclusion)))


def test_perm_does_not_merge_statements_colour_refinement_cannot_tell_apart():
    (r1, t1), (r2, t2) = symmetric("ab"), symmetric("aa")
    assert r1.keys(t1)["perm"] != r2.keys(t2)["perm"]


def test_universe_parameters_are_numbered_by_first_occurrence():
    def identity(level_name):
        r = Rows()
        sort = r.sort(r.param(level_name))
        return r, r.pi("α", sort, r.pi("x", r.bvar(0), r.bvar(1), 0), 1)
    (r1, t1), (r2, t2) = identity("u"), identity("v")
    assert r1.keys(t1)["alpha"] == r2.keys(t2)["alpha"]
    assert r1.keys(t1)["universes"] == 1


def test_large_tie_classes_fall_back_to_the_colour_hash_consistently():
    def many(order):
        r = Rows()
        prop = r.sort(r.zero())
        names = [f"p{i}" for i in range(8)]
        n = len(names)
        row = r.const("True")
        for position in reversed(range(n)):
            index = order[position]
            row = r.pi(f"h{position}", r.bvar(n - 1 - index + position), row)
        for name in reversed(names):
            row = r.pi(name, prop, row)
        return r, row
    (r1, t1), (r2, t2) = many(list(range(8))), many(list(reversed(range(8))))
    k1, k2 = r1.keys(t1), r2.keys(t2)
    assert not k1["perm_exact"] and k1["perm"] == k2["perm"] and k1["alpha"] != k2["alpha"]


def test_index_of_the_synthetic_package(package, tmp_path):
    destination = tmp_path / "index.sqlite"
    report = search.build_index(package, destination)
    assert report["declarations"] == 9 and report["perm_exact"] == 9
    connection = sqlite3.connect(destination)
    rows = {name: (kind, statement, json.loads(axioms))
            for name, kind, statement, axioms in connection.execute("SELECT name, kind, statement, axioms FROM decls")}
    assert rows["useAx"][0] == "theorem" and rows["useAx"][2] == ["ax"]
    assert rows["Unit.rec"][0] == "recursor"
    uses = {name for (name,) in connection.execute(
        "SELECT d.name FROM decls d JOIN stmt_uses s ON s.decl = d.id JOIN consts c ON c.id = s.const "
        "WHERE c.name = 'Unit'")}
    assert uses == {"Unit.unit"}


def test_index_refuses_a_changed_package(package, tmp_path):
    terms = package / "terms.n"
    terms.write_text(terms.read_text().replace('"segment":"useAx"', '"segment":"useAy"'))
    with pytest.raises(ValueError, match="does not match its manifest digest"):
        search.build_index(package, tmp_path / "index.sqlite")


def cli(*arguments):
    result = CliRunner().invoke(app, [str(argument) for argument in arguments])
    return result.exit_code, result.stdout


def test_cli_name_uses_and_like(package, tmp_path):
    registry = tmp_path / "registry"
    code, output = cli("search", "index", "--package", package, "--registry", registry)
    assert code == 0, output
    assert json.loads(output)[0]["status"] == "built"
    code, output = cli("search", "index", "--package", package, "--registry", registry)
    assert json.loads(output)[0]["status"] == "current"
    code, output = cli("search", "name", "use", "--package", package, "--registry", registry)
    assert code == 0 and [item["name"] for item in json.loads(output)] == ["useAx"]
    code, output = cli("search", "uses", "Unit", "--kind", "constructor", "--package", package, "--registry", registry)
    assert code == 0 and [item["name"] for item in json.loads(output)] == ["Unit.unit"]
    code, output = cli("search", "like", "useAx", "--package", package, "--registry", registry)
    found = json.loads(output)
    assert code == 0 and found["query"]["name"] == "useAx"
    code, output = cli("search", "fingerprint", found["query"]["alpha"], "--package", package, "--registry", registry)
    assert code == 0 and "useAx" in {item["name"] for item in json.loads(output)}
    code, output = cli("search", "fingerprint", "not-hex", "--package", package, "--registry", registry)
    assert code == 1


LEAN = lean_executable()


@pytest.mark.skipif(LEAN is None, reason="set N_LEAN to a Lean 4.34.1 executable")
def test_statement_search_finds_nat_add_comm_up_to_renaming_and_reordering(tmp_path):
    environment = tmp_path / "environment.json"
    write(environment, lean.environment_record(LEAN, []))
    env = lean.resolve_environment(environment)
    request = tmp_path / "request.json"
    write(request, {"modules": ["Init"], "roots": ["Nat.add_comm", "Nat.lt_of_lt_of_le"]})
    lean.export(env, request, tmp_path / "export.json", tmp_path / "export.log", memory_mb=4096, threads=1)
    package = tmp_path / "nat"
    packages.import_archive(tmp_path / "export.json", package, "nat")
    registry = tmp_path / "registry"
    for query, match in (("∀ (x y : Nat), x + y = y + x", "alpha"), ("(b a : Nat) : a + b = b + a", "perm"),
                         ("∀ {a b c : Nat}, b ≤ c → a < b → a < c", "perm")):
        code, output = cli("search", "statement", query, "-e", environment, "--package", package,
                           "--registry", registry, "--memory-mb", 4096, "--threads", 1)
        assert code == 0, output
        found = json.loads(output)
        names = {(item["name"], item["match"]) for item in found["matches"]}
        expected = "Nat.lt_of_lt_of_le" if "≤" in query else "Nat.add_comm"
        assert (expected, match) in names, (query, names)
    code, output = cli("search", "statement", "∀ (a : Nat), a = a +", "-e", environment, "--package", package,
                       "--registry", registry)
    assert code == 1
