"""Exercise the real stdio bridge against n-dev with workspace files and temporary buffers."""

import json
import pathlib
import runpy
import subprocess
import sys
import tempfile
import unittest

from test_river import SPINS, STANDARD_IO

ZED = pathlib.Path(__file__).resolve().parents[1]
BRIDGE = ZED / "bin/lean-lsp-docker.py"
sys.path.insert(0, str(BRIDGE.parent))
bridge = runpy.run_path(str(BRIDGE))
TITLE = "Dynamize: autofill cycle until closure or halt"
SINGLE = "dynamize ℙ with ↑ and ↻:"
PAIR = "dynamize γ with ↑ and ↻, ↑ and ↻:"
OPPOSITE = "dynamize γ with ↑ and ↻, ↓ and ↺:"


def point(line, character=0):
    return {"line": line, "character": character}


class DynamizeTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir="/tmp")
        self.addCleanup(tmp.cleanup)
        self.doc = {"uri": (pathlib.Path(tmp.name) / "Cycles.lean").as_uri()}
        self.proc = subprocess.Popen(
            [sys.executable, "-B", str(BRIDGE)], cwd=ZED.parents[1],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        )
        self.addCleanup(self.proc.stdout.close)
        self.addCleanup(self.proc.stdin.close)
        self.addCleanup(self.proc.wait, timeout=10)
        self.addCleanup(self.proc.terminate)
        self.diagnostics = {}
        self.seq = 0
        self.version = 1
        caps = self.request("initialize", rootUri=ZED.parents[1].as_uri(),
                            processId=None, capabilities={})["capabilities"]
        self.assertNotIn("inlayHintProvider", caps)
        self.assertIs(caps["codeActionProvider"], True)
        self.send(method="initialized", params={})
        self.send(method="textDocument/didOpen", params={"textDocument": {
            **self.doc, "languageId": "lean4", "version": 1,
            "text": PAIR + "\n    ─ and ↻, ─ and ↻\n    ↓ ↻, ↓ ↻ as ↓ ↻\n",
        }})

    def tearDown(self):
        self.send(method="textDocument/didClose", params={"textDocument": self.doc})
        self.request("shutdown")
        self.send(method="exit")
        self.proc.stdin.close()
        self.assertEqual(self.proc.wait(timeout=10), 0)

    def send(self, **message):
        body = json.dumps({"jsonrpc": "2.0", **message}).encode()
        bridge["write_lsp_message"](self.proc.stdin, body)

    def request(self, method, **params):
        self.seq += 1
        self.send(id=self.seq, method=method, params=params)
        while True:
            response = json.loads(bridge["read_lsp_message"](self.proc.stdout))
            if response.get("method") == "textDocument/publishDiagnostics":
                data = response["params"]
                self.diagnostics[data["uri"]] = data["diagnostics"]
            if "method" in response:
                if "id" in response:
                    self.send(id=response["id"], result=None)
                continue
            self.assertEqual(response["id"], self.seq)
            self.assertNotIn("error", response)
            return response["result"]

    def change(self, text, **kwargs):
        self.version += 1
        self.send(method="textDocument/didChange", params={
            "textDocument": {**self.doc, "version": self.version},
            "contentChanges": [{"text": text, **kwargs}],
        })

    def hints(self, start=0):
        return self.request("textDocument/inlayHint", textDocument=self.doc,
                            range={"start": point(start), "end": point(20)})

    def fill(self, text, line=0):
        self.change(text)
        actions = self.request("textDocument/codeAction", textDocument=self.doc,
                               range={"start": point(line), "end": point(line)},
                               context={"diagnostics": []})
        action, = [a for a in actions if a["title"] == TITLE]
        edit, = action["edit"]["changes"][self.doc["uri"]]
        return bridge["apply_content_changes"](text, [
            {"range": edit["range"], "text": edit["newText"]},
        ])

    def test_workspace_files(self):
        for name, end in (("Kernel/Verifier.lean", 1), ("Kernel/Sugar.lean", 4),
                          ("Kernel/N.lean", 3), ("Kernel/Compiler.lean", 2),
                          ("Standard/IO.lean", 1), ("Standard/Process.lean", 1),
                          ("Langlands/Lattice.lean", 1), ("Langlands/Trigonometry.lean", 1),
                          ("Standard/QByte.lean", 2), ("Standard/String/ASCII.lean", 1),
                          ("Experimental/Hello.lean", 2),
                          ("Standard/Model/Constants.lean", 1), ("Standard/Model/Higgs.lean", 1),
                          ("Standard/Model/Photon.lean", 1)):
            path = ZED.parents[1] / name
            doc = {"uri": path.as_uri()}
            text = path.read_text()
            self.send(method="textDocument/didOpen", params={"textDocument": {
                **doc, "languageId": "lean4", "version": 1, "text": text,
            }})
            self.request("textDocument/waitForDiagnostics", **doc, version=1)
            self.assertEqual(self.diagnostics[doc["uri"]], [], name)
            folds = self.request("textDocument/foldingRange", textDocument=doc)
            self.assertEqual([f for f in folds if f.get("kind") == "imports"],
                             [{"startLine": 0, "endLine": end, "kind": "imports"}], name)
            if name == "Standard/Model/Photon.lean":
                # Remove each Photon tail in the open buffer. The quick fix must
                # restore the cycle or halt exactly, including column alignment.
                self.send(method="textDocument/didClose", params={"textDocument": self.doc})
                self.doc = doc
                for initial in ("with      r and r", "with      r and r̄"):
                    start = text.index(initial + "\n") + len(initial)
                    stop = text.find("\n\n", start)
                    if stop == -1:
                        stop = len(text.rstrip())
                    partial = text[:start] + text[stop:]
                    self.assertEqual(self.fill(partial, text[:start].count("\n")), text)
                self.change(text)
                self.request("textDocument/waitForDiagnostics", **doc, version=self.version)
                self.assertEqual(self.diagnostics[doc["uri"]], [], name)

    def test_upstream_actions(self):
        state = bridge["BridgeState"]("/host", "/container")
        state.on_client_message({"method": "textDocument/didOpen",
                                 "params": {"textDocument": {**self.doc, "text": SINGLE}}})
        params = {"textDocument": self.doc, "range": {"start": point(0), "end": point(0)}}
        state.on_client_message({"id": 5, "method": "textDocument/codeAction", "params": params})
        upstream = {"title": "Lean fix", "kind": "quickfix", "data": {"id": 4}}
        actions = state.on_server_message({"id": 5, "result": [upstream]})["result"]
        self.assertEqual(actions[0]["title"], TITLE)
        self.assertEqual(actions[1:], [upstream])

    def test_hints_disabled(self):
        settings = json.loads((ZED.parents[1] / ".zed/settings.json").read_text())
        self.assertIs(settings["languages"]["Lean 4"]["inlay_hints"]["enabled"], False)
        self.assertEqual(self.hints(), [])
        self.change(OPPOSITE + "\n    ↑ ↻, ↓ ↺\n")
        self.assertEqual(self.hints(), [])

    def test_state_alias_autofill(self):
        for alias, right, steps in [
            ("γ", "r", ["g and g", "b and b", "w and w"]),
            ("ℱ", "r̄", ["─ and ∅"]),
        ]:
            source = SPINS + f"dynamize Field as {alias}\n    with     r and {right}"
            expected = source + "".join("\n    then     " + row for row in steps[:-1])
            expected += "\n     and     " + steps[-1]
            self.assertEqual(self.fill(source, source.count("\n")), expected)
            self.assertEqual(self.fill(expected, expected.count("\n")), expected)

    def test_renamed_states_and_comments(self):
        source = SPINS.replace("as g\n", "as green\n").replace("as w\n", "as white\n")
        source += "dynamize Field as γ\n    with r and r  -- start"
        expected = source + ("\n    then green and green\n    then b and b"
                             "\n     and white and white")
        self.assertEqual(self.fill(source, source.count("\n")), expected)
        self.assertIsNone(bridge["cycle_edit"]("/- " + SPINS + "-/\ndynamize Field as γ\n    with r and r",
                                                SPINS.count("\n") + 2))

    def test_turnaround(self):
        source = STANDARD_IO.read_text().rstrip()
        initial = source.split("\n    then")[0]
        self.assertEqual(self.fill(initial, initial.count("\n")), source)
        self.assertEqual(self.fill(source, source.count("\n")), source)
        wrong = initial.replace("↓ and ↻", "↑ and ↻")
        self.assertIsNone(bridge["cycle_edit"](wrong, wrong.count("\n")))

    def test_fresh_vertical_single(self):
        source = "dynamize Primitive as  ℙ\n    with         ↑ and ↻"
        expected = source + (
            "\n    then         ─ and ↻"
            "\n    then         ↓ and ↻"
            "\n     and         ─ and ↻"
        )
        self.assertEqual(self.fill(source, 1), expected)
        self.assertEqual(self.fill(expected, 3), expected)

    def test_partial_named_spin(self):
        source = "dynamize Spin as  σ\n    with    ↑ and ↻ as r\n    then    ─ and ↻ as g"
        self.assertEqual(self.fill(source, 2),
                         source + "\n    then    ↓ and ↻\n     and    ─ and ↻")

    def test_alias_and_missing_closing_row(self):
        source = "dynamize Spin as σ\n    with ↑ and ↻ as r"
        expected = source + "\n    then ─ and ↻\n    then ↓ and ↻\n     and ─ and ↻"
        self.assertEqual(self.fill(source), expected)
        self.assertEqual(self.fill(expected), expected)
        self.assertEqual(self.fill(SPINS, SPINS.split("as w")[0].count("\n")), SPINS)
        source = SPINS + "dynamize Field as ℱ\n    with r and r\n    then g and g\n    then b and b"
        expected = source + "\n     and w and w"
        self.assertEqual(self.fill(source, source.count("\n")), expected)
        self.assertEqual(self.fill(expected, expected.count("\n")), expected)

    def test_fresh_vertical_pair(self):
        for name in ("Field", "Photon"):
            source = f"dynamize {name} as γ\n    with ↑ and ↻, ↑ and ↻"
            expected = source + (
                "\n    then ─ and ↻, ─ and ↻"
                "\n    then ↓ and ↻, ↓ and ↻"
                "\n     and ─ and ↻, ─ and ↻"
            )
            self.assertEqual(self.fill(source), expected)
            repeated = expected.replace("then", "with").replace("\n     and ", "\n    with ")
            self.assertEqual(self.fill(repeated, 2), expected)
            self.assertEqual(self.fill(source.replace("    with ", "  with   ")), expected)

    def test_fresh_vertical_halt(self):
        source = "dynamize Field as ℱ\n    with ↑ and ↻, ↓ and ↺"
        expected = source + "\n     and ─ and ↻, ─ and ↺ as ─ and ∅"
        self.assertEqual(self.fill(source), expected)
        self.assertEqual(self.fill(expected, 2), expected)

    def test_explicit_observation(self):
        initial = "dynamize Field as γ\n    with ↑ and ↻, ↑ and ↻"
        source = initial + "\n    then ─ and ↻, ─ and ↻   as ─ and ∅  -- stop"
        self.assertEqual(self.fill(source), initial + "\n     and ─ and ↻, ─ and ↻ as ─ and ∅  -- stop")

    def test_vertical(self):
        for header in ("dynamize Primitive as ℙ:", "dynamize Primitive as ℙ", "dynamize ℙ:"):
            source = header + "\n    with ↑ and ↻  -- initial"
            expected = source + "".join(f"\n    then {p} and ↻" for p in "─↓") + "\n     and ─ and ↻"
            self.assertEqual(self.fill(source), expected)
            self.assertEqual(self.fill(expected, 2), expected)
            self.assertEqual(self.hints(), [])

    def test_then_sequence(self):
        initial = "dynamize Primitive as ℙ\n    with ↑ and ↻"
        source = initial + "\n    then ─ and ↻"
        expected = source + "\n    then ↓ and ↻\n     and ─ and ↻"
        self.assertEqual(self.fill(source), expected)

    def test_structure_coupling(self):
        decl = "structure Photon as γ:\n    ℙ and ℙ\n\n"
        for header, prefix, end in ((PAIR, "", ""),
                                    ("dynamize Photon as γ:\n    with ↑ and ↻, ↑ and ↻", "then ", " and ")):
            source = decl + header
            row = f"\n    {prefix}─ and ↻, ─ and ↻"
            expected = source + "".join(
                f"\n    {prefix}{p} and ↻, {p} and ↻" for p in "─↓") + f"\n    {end}─ and ↻, ─ and ↻"
            self.assertEqual(self.fill(source + row, 3), expected)
            self.assertEqual(self.hints(), [])

    def test_autofill(self):
        steps = [f"{phase} and ↻" for phase in "─↓─"]
        single = SINGLE + "".join("\n    " + s for s in steps)
        pair = PAIR + "".join(f"\n    {s}, {s}" for s in steps)
        self.assertEqual(self.fill(SINGLE), single)
        self.assertEqual(self.fill(PAIR), pair)
        self.assertEqual(self.fill(PAIR + "\n    ─ and ↻, ─ and ↻", 1), pair)
        self.assertEqual(self.fill(OPPOSITE), OPPOSITE + "\n    ─ and ↻, ─ and ↺ as ─ and ∅")

    def test_fixed_points_have_no_edit(self):
        for source in ("dynamize ℙ with ↑ and ∅:", "dynamize Spin as σ\n    with ─ and ∅",
                       "dynamize Spin as σ\n    with ─ and ∅ as H",
                       SPINS + "dynamize Field as ℱ\n    with H and H"):
            self.assertIsNone(bridge["cycle_edit"](source, source.count("\n")))

    def test_neutral_and_reverse(self):
        source = "dynamize Spin as σ\n    with ─ and ↺"
        self.assertEqual(self.fill(source), source + "\n    then ↑ and ↺\n    then ─ and ↺\n     and ↓ and ↺")
        source = SPINS + "dynamize Field as ℱ\n    with w and H"
        expected = source + "\n    then r and H\n    then g and H\n     and b and H"
        self.assertEqual(self.fill(source, source.count("\n")), expected)

    def test_malformed_cycle_is_not_a_successor_table(self):
        source = SPINS.replace("then ↓ and ↻", "then ↑ and ↻") + "dynamize Field as ℱ\n    with r and r"
        self.assertIsNone(bridge["cycle_edit"](source, source.count("\n")))


if __name__ == "__main__":
    unittest.main()
