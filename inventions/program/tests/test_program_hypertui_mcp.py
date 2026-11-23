"""Check the N workspace's HyperTUI transport against a framed child process."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
from textwrap import dedent
import unittest


PROVIDER = Path(__file__).resolve().parents[3] / "inventions/program/cloud/image/n-hypertui-mcp.py"
RELEASE = "hypertui://dev.n.workspace/release"


class HyperTUIMCPTests(unittest.TestCase):
    def test_the_only_tool_uses_the_same_world_for_each_command(self):
        with tempfile.TemporaryDirectory() as directory:
            world = Path(directory) / "world"
            state = Path(directory) / "release.n"
            world.write_text(
                f"#!{sys.executable}\n" + dedent(f"""
                    import sys
                    from pathlib import Path

                    assert sys.argv[1] == "--state" and sys.argv[3:] == ["--stdio"]
                    state = Path(sys.argv[2])

                    def page(error=""):
                        revision = int(state.read_text()) if state.exists() else 0
                        text = error + "URI: {RELEASE}\\n" + f"Revision: {{revision}}\\n"
                        sys.stdout.buffer.write(text.encode() + b"\\0")
                        sys.stdout.buffer.flush()

                    page()
                    for line in sys.stdin:
                        command = line.rstrip("\\n")
                        if command == ":review --revision=0":
                            if state.exists():
                                page("Error: stale revision\\n")
                                continue
                            state.write_text("1")
                        else:
                            assert command in ("", ":o {RELEASE}")
                        page()
                    """),
                encoding="utf-8",
            )
            world.chmod(0o700)
            requests = [
                {"id": 1, "method": "initialize"},
                {"method": "notifications/initialized"},
                {"id": 2, "method": "tools/list"},
                {"id": 3, "method": "command/exec"},
            ]
            commands = [
                ("shell", ""),
                ("hyperTUI", ":o file:///tmp/release.n"),
                ("hyperTUI", ":o https://example.com/"),
                ("hyperTUI", ":q"),
                ("hyperTUI", f":o {RELEASE}\n:review --revision=0"),
                ("hyperTUI", f":o {RELEASE}"),
                ("hyperTUI", ":review --revision=0"),
                ("hyperTUI", ""),
                ("hyperTUI", ":review --revision=0"),
            ]
            requests.extend(
                {"id": index, "method": "tools/call", "params": {
                    "name": name, "arguments": {"keys": command},
                }}
                for index, (name, command) in enumerate(commands, start=4)
            )
            result = subprocess.run(
                [sys.executable, str(PROVIDER), "--world-executable", str(world), "--state", str(state)],
                input="".join(json.dumps({"jsonrpc": "2.0", **request}) + "\n" for request in requests),
                capture_output=True,
                text=True,
                timeout=10,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stderr, "")
            responses = {row["id"]: row for row in map(json.loads, result.stdout.splitlines())}
            self.assertEqual(responses[1]["result"]["protocolVersion"], "2024-11-05")
            tools = responses[2]["result"]["tools"]
            self.assertEqual([tool["name"] for tool in tools], ["hyperTUI"])
            self.assertEqual(list(tools[0]["inputSchema"]["properties"]), ["keys"])
            self.assertEqual(responses[3]["error"]["code"], -32601)
            self.assertTrue(all(responses[i]["result"]["isError"] for i in range(4, 9)))
            self.assertIn("Revision: 0", responses[9]["result"]["content"][0]["text"])
            self.assertEqual(responses[10]["result"], responses[11]["result"])
            self.assertFalse(responses[10]["result"]["isError"])
            self.assertIn("Revision: 1", responses[10]["result"]["content"][0]["text"])
            self.assertTrue(responses[12]["result"]["isError"])
            self.assertIn("Error: stale revision", responses[12]["result"]["content"][0]["text"])
            self.assertEqual(state.read_text(), "1")
