"""Exercise the real stdio bridge against n-dev with workspace files and temporary buffers."""

import json
import pathlib
import runpy
import subprocess
import sys
import tempfile
import unittest

from test_river import SPINS, COMPUTER_IO

ZED = pathlib.Path(__file__).resolve().parents[1]
BRIDGE = ZED / "bin/lean-lsp-docker.py"
sys.path.insert(0, str(BRIDGE.parent))
bridge = runpy.run_path(str(BRIDGE))
TITLE = "Dynamize: autofill cycle until closure or halt"
SINGLE = "dynamize ℙ with ↑ and ↻:"
PAIR = "dynamize «γ₂²» with ↑ and ↻, ↑ and ↻:"
OPPOSITE = "dynamize «γ₂²» with ↑ and ↻, ↓ and ↺:"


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
        for name, end in (("N/Verifier.lean", 1), ("N/Sugar.lean", 4),
                          ("N/Primes.lean", 3), ("N/Compiler.lean", 2),
                          ("ComputerScience/IO.lean", 1), ("ComputerScience/Process.lean", 1),
                          ("Langlands/Lattice.lean", 1), ("Langlands/Trigonometry.lean", 1),
                          ("ComputerScience/QByte.lean", 2), ("ComputerScience/String/ASCII.lean", 1),
                          ("Experimental/Hello.lean", 2), ("Experimental/UNSAT.lean", 1),
                          ("Langlands/Calculus.lean", 1), ("Langlands/Tensors.lean", 1),
                          ("Langlands/Lagrangian.lean", 2), ("Langlands/Primes.lean", 1),
                          ("StandardModel/Constants.lean", 1), ("StandardModel/Higgs.lean", 1),
                          ("StandardModel/Photon.lean", 1)):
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
            if name == "StandardModel/Photon.lean":
                # Remove each Photon tail in the open buffer. The quick fix must
                # restore the cycle or halt exactly, including column alignment.
                self.send(method="textDocument/didClose", params={"textDocument": self.doc})
                self.doc = doc
                for initial in ("loop      r and r", "loop      r̄ and r̄", "with      r and r̄"):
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
        for left, right, steps in [
            ("r", "r", ["g and g", "b and b", "w and w"]),
            ("r̄", "r̄", ["ḡ and ḡ", "b̄ and b̄", "w̄ and w̄"]),
            ("r", "r̄", []),
        ]:
            keyword = "loop" if steps else "with"
            opening = f"\n    {keyword}     {left} and {right}"
            source = SPINS + "dynamize Field as ℱ₂²" + opening
            expected = source + "".join("\n    then     " + row for row in steps)
            expected += opening if steps else "\n     and     ─ and ∅"
            self.assertEqual(self.fill(source, source.count("\n")), expected)
            self.assertEqual(self.fill(expected, expected.count("\n")), expected)

    def test_renamed_states_and_comments(self):
        source = SPINS.replace("as g", "as green").replace("as w", "as white")
        source += "dynamize Field as γ₂²\n    loop r and r  -- start"
        expected = source + ("\n    then green and green\n    then b and b"
                             "\n    then white and white\n    loop r and r")
        self.assertEqual(self.fill(source, source.count("\n")), expected)
        self.assertIsNone(bridge["cycle_edit"]("/- " + SPINS + "-/\ndynamize Field as γ₂²\n    loop r and r",
                                                SPINS.count("\n") + 2))

    def test_no_implicit_anti_states(self):
        source = SPINS.split("dynamize Spin as σ\n    loop ↓")[0]
        source += "dynamize Field as γ₂²\n    with r and r̄"
        self.assertIsNone(bridge["cycle_edit"](source, source.count("\n")))

    def test_turnaround(self):
        source = COMPUTER_IO.read_text().rstrip()
        prefix, forward, _ = source.split("dynamize Register")
        for full in (prefix + "dynamize Register" + forward.rstrip(), source):
            initial = full.rsplit("\n    then", 3)[0]
            self.assertEqual(self.fill(initial, initial.count("\n")), full)
            self.assertEqual(self.fill(full, full.count("\n")), full)
            wrong = initial.rsplit("    loop", 1)[0] + "    loop        ─ and ↻"
            self.assertIsNone(bridge["cycle_edit"](wrong, wrong.count("\n")))

    def test_fresh_vertical_single(self):
        source = "dynamize Primitive as  ℙ\n    loop         ↑ and ↻"
        expected = source + (
            "\n    then         ─ and ↻"
            "\n    then         ↓ and ↻"
            "\n    then         ─ and ↻\n    loop         ↑ and ↻"
        )
        self.assertEqual(self.fill(source, 1), expected)
        self.assertEqual(self.fill(expected, 3), expected)

    def test_partial_named_spin(self):
        source = "dynamize Spin as  σ\n    loop    ↑ and ↻ as r\n    then    ─ and ↻ as g"
        self.assertEqual(self.fill(source, 2),
                         source + "\n    then    ↓ and ↻\n    then    ─ and ↻\n    loop    ↑ and ↻ as r")

    def test_alias_and_missing_closing_row(self):
        source = "dynamize Spin as σ\n    loop ↑ and ↻ as r"
        expected = source + "\n    then ─ and ↻\n    then ↓ and ↻\n    then ─ and ↻\n    loop ↑ and ↻ as r"
        self.assertEqual(self.fill(source), expected)
        self.assertEqual(self.fill(expected), expected)
        self.assertEqual(self.fill(SPINS, SPINS.split("as w")[0].count("\n")), SPINS)
        source = SPINS + "dynamize Field as ℱ₂²\n    loop r and r\n    then g and g\n    then b and b"
        expected = source + "\n    then w and w\n    loop r and r"
        self.assertEqual(self.fill(source, source.count("\n")), expected)
        self.assertEqual(self.fill(expected, expected.count("\n")), expected)

    def test_fresh_vertical_pair(self):
        for name in ("Field", "Photon"):
            source = f"dynamize {name} as γ₂²\n    loop ↑ and ↻, ↑ and ↻"
            expected = source + (
                "\n    then ─ and ↻, ─ and ↻"
                "\n    then ↓ and ↻, ↓ and ↻"
                "\n    then ─ and ↻, ─ and ↻\n    loop ↑ and ↻, ↑ and ↻"
            )
            self.assertEqual(self.fill(source), expected)
            repeated = expected.rsplit("\n", 1)[0].replace("then", "with").replace("loop", "with")
            self.assertEqual(self.fill(repeated, 2), expected)
            self.assertEqual(self.fill(source.replace("    loop ", "  with   ")), expected)

    def test_fresh_vertical_halt(self):
        source = "dynamize Field as ℱ₂²\n    with ↑ and ↻, ↓ and ↺"
        expected = source + "\n     and ─ and ↻, ─ and ↺ as ─ and ∅"
        self.assertEqual(self.fill(source), expected)
        self.assertEqual(self.fill(expected, 2), expected)

    def test_explicit_observation(self):
        initial = "dynamize Field as γ₂²\n    with ↑ and ↻, ↑ and ↻"
        source = initial + "\n    then ─ and ↻, ─ and ↻   as ─ and ∅  -- stop"
        self.assertEqual(self.fill(source), initial + "\n     and ─ and ↻, ─ and ↻ as ─ and ∅  -- stop")

    def test_vertical(self):
        for header in ("dynamize Primitive as ℙ:", "dynamize Primitive as ℙ", "dynamize ℙ:"):
            source = header + "\n    loop ↑ and ↻  -- initial"
            expected = source + "".join(f"\n    then {p} and ↻" for p in "─↓") + "\n    then ─ and ↻\n    loop ↑ and ↻"
            self.assertEqual(self.fill(source), expected)
            self.assertEqual(self.fill(expected, 2), expected)
            self.assertEqual(self.hints(), [])

    def test_then_sequence(self):
        initial = "dynamize Primitive as ℙ\n    loop ↑ and ↻"
        source = initial + "\n    then ─ and ↻"
        expected = source + "\n    then ↓ and ↻\n    then ─ and ↻\n    loop ↑ and ↻"
        self.assertEqual(self.fill(source), expected)

    def test_structure_coupling(self):
        decl = "structure Photon as γ₂²:\n    ℙ and ℙ\n\n"
        for header, prefix in ((PAIR, ""),
                                    ("dynamize Photon as γ₂²:\n    loop ↑ and ↻, ↑ and ↻", "then ")):
            source = decl + header
            row = f"\n    {prefix}─ and ↻, ─ and ↻"
            expected = source + "".join(
                f"\n    {prefix}{p} and ↻, {p} and ↻" for p in "─↓─")
            if prefix:
                expected += "\n    loop ↑ and ↻, ↑ and ↻"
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
                       SPINS + "dynamize Field as ℱ₂²\n    with H and H"):
            self.assertIsNone(bridge["cycle_edit"](source, source.count("\n")))

    def test_neutral_and_reverse(self):
        source = "dynamize Spin as σ\n    loop ─ and ↺"
        self.assertEqual(self.fill(source), source + "\n    then ↑ and ↺\n    then ─ and ↺\n    then ↓ and ↺\n    loop ─ and ↺")
        source = SPINS + "dynamize Field as ℱ₂²\n    loop w and H"
        expected = source + "\n    then r and H\n    then g and H\n    then b and H\n    loop w and H"
        self.assertEqual(self.fill(source, source.count("\n")), expected)

    def test_malformed_cycle_is_not_a_successor_table(self):
        source = SPINS.replace("then ↓ and ↻", "then ↑ and ↻") + "dynamize Field as ℱ₂²\n    loop r and r"
        self.assertIsNone(bridge["cycle_edit"](source, source.count("\n")))


if __name__ == "__main__":
    unittest.main()
