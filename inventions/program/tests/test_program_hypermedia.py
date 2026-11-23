"""Exercise the N workspace through the native UI and agent terminal."""
from __future__ import annotations

from itertools import groupby
import json
import os
from pathlib import Path
import plistlib
import re
import select
import subprocess
import sys
import time
import unittest
import uuid

import test_program_targets as targets


ROOT = targets.ROOT
WORKSPACE = ROOT / "inventions/n/examples/workspace.n"
ORIGIN = "hypertui://dev.n.workspace"
TITLES = {
    "workspace": "Workspace",
    "release": "Release checklist",
    "reviewed": "Review complete",
}


@unittest.skipUnless(sys.platform == "darwin", "requires macOS")
class ProgramHypermediaTests(unittest.TestCase):
    setUpClass = classmethod(targets.AppleTargetTests.setUpClass.__func__)
    build = targets.AppleTargetTests.build
    require_sdk = targets.AppleTargetTests.require_sdk
    assert_apple_silicon = targets.AppleTargetTests.assert_apple_silicon

    def make_target(self, kind, name, *, source=WORKSPACE, target="arm64-apple-macos"):
        output = self.directory / name
        built = self.build(source, kind, output, target=target)
        self.assertEqual(built.returncode, 0, built.stderr)
        return output

    def terminal(self, binary, *commands):
        return subprocess.run(
            [str(binary)], input="\n".join(commands) + "\n", text=True,
            env={"PATH": ""}, capture_output=True, timeout=15,
        )

    def assert_trace(self, transcript, *expected):
        headings = re.findall(r"(?m)^# (.+)$", transcript)
        self.assertEqual([heading for heading, _ in groupby(headings)],
                         [TITLES[page] for page in expected], transcript)

    def test_native_and_terminal_follow_the_same_workspace(self):
        app = self.make_target("app", "Workspace.app")
        plist = plistlib.loads((app / "Contents/Info.plist").read_bytes())
        exe = app / "Contents/MacOS" / plist["CFBundleExecutable"]
        native = subprocess.run(
            [str(exe), "--verify-ui", "release", "review", "home"], text=True,
            env={"PATH": ""}, capture_output=True, timeout=15,
        )
        self.assertEqual(native.returncode, 0, native.stderr)
        self.assertEqual(json.loads(native.stdout), {
            "screens": ["workspace", "release", "reviewed", "workspace"],
            "final": "workspace",
        })

        exe = self.make_target("hypertui", "workspace-terminal")
        self.assert_apple_silicon(exe)
        agent = self.terminal(exe, f":o {ORIGIN}/workspace", f":o {ORIGIN}/release",
                              f":o! {ORIGIN}/release", ":review", ":help",
                              f":o {ORIGIN}/workspace", ":q")
        self.assertEqual(agent.returncode, 0, agent.stderr)
        self.assert_trace(agent.stdout, "workspace", "release", "reviewed", "workspace")

        release = agent.stdout.split("# Release checklist", 1)[1].split("# Review complete", 1)[0]
        self.assertIn("Build the app.\nRun the smoke checks.", release)
        self.assertIn("Mark reviewed", release)
        self.assertIn(":review", release)
        finished = agent.stdout.split("# Review complete", 1)[1].split("# Workspace", 1)[0]
        self.assertIn("The release checklist has been reviewed in this session.", finished)
        self.assertIn(f"{ORIGIN}/workspace", finished)
        self.assertNotIn(":review", finished)

    def test_terminal_rejects_undisclosed_commands_and_addresses(self):
        exe = self.make_target("hypertui", "workspace-disclosure")
        rejected = self.terminal(
            exe, f":o {ORIGIN}/workspace", ":review", ":release",
            f":o {ORIGIN}/reviewed", ":o hypertui://other.example/release",
            f":o {ORIGIN}/absent", ":unknown", f":o {ORIGIN}/release",
            ":review unexpected", ":review", ":review", f":o {ORIGIN}/workspace", ":q",
        )
        self.assertEqual(rejected.returncode, 0, rejected.stderr)
        self.assert_trace(rejected.stdout, "workspace", "release", "reviewed", "workspace")
        diagnostics = re.findall(r"(?m)^Error: .+$", rejected.stdout)
        self.assertEqual(len(diagnostics), 8, rejected.stdout)
        self.assertTrue(all("unadvertised action" in line for line in diagnostics), diagnostics)

    def test_framed_release_action_persists_and_checks_revision(self):
        executable = self.make_target("hypertui", "workspace-state")
        state = self.directory / "release.n"
        command = [str(executable), "--state", str(state.resolve()), "--stdio"]

        def stop(process):
            if process.poll() is None:
                process.kill()
            process.communicate(timeout=5)

        def frame(process):
            payload = bytearray()
            deadline = time.monotonic() + 5
            while not payload.endswith(b"\0"):
                remaining = max(0, deadline - time.monotonic())
                self.assertTrue(select.select([process.stdout], [], [], remaining)[0], "No HyperTUI frame")
                chunk = os.read(process.stdout.fileno(), 4096)
                self.assertTrue(chunk, "HyperTUI closed its output before the end of the frame")
                payload.extend(chunk)
            self.assertEqual(payload.count(b"\0"), 1)
            return payload[:-1].decode()

        def start():
            process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE, env={"PATH": ""})
            self.addCleanup(stop, process)
            self.assertIn(f"URI: {ORIGIN}/workspace", frame(process))
            return process

        def send(process, keys):
            process.stdin.write(keys.encode() + b"\n")
            process.stdin.flush()

        first, second = start(), start()
        send(first, ":review --revision=0")
        self.assertTrue(frame(first).startswith("Error: review is unavailable on this page."))
        self.assertFalse(state.exists())

        for process in (first, second):
            send(process, f":o {ORIGIN}/release")
            self.assertIn("`:review --revision=0` Mark reviewed", frame(process))
        for process in (first, second):
            send(process, ":review --revision=0")
        positive, stale = sorted(frame(process) for process in (first, second))
        self.assertTrue(positive.startswith("# Review complete"))
        self.assertTrue(stale.startswith("Error: stale review revision. Current revision is 1."))
        for page in (positive, stale):
            self.assertIn(f"URI: {ORIGIN}/reviewed\nRevision: 1", page)
            self.assertNotIn("Mark reviewed", page)
        self.assertTrue(state.read_bytes().startswith(b"NOBJ\0"))

        reopened = start()
        send(reopened, f":o {ORIGIN}/release")
        self.assertIn("The release checklist has a recorded review.", frame(reopened))
        send(reopened, "")
        self.assertIn("Revision: 1", frame(reopened))
        for process in (first, second, reopened):
            send(process, ":q")
            self.assertEqual(process.wait(timeout=5), 0)

    def test_keyboard_selection_and_reserved_command_escape(self):
        source = self.directory / "reserved.n"
        workspace = WORKSPACE.read_text(encoding="utf-8")
        source.write_text(workspace.replace("(action review ", "(action q "), encoding="utf-8")
        exe = self.make_target("hypertui", "workspace-keys", source=source)

        selected = self.terminal(exe, "", "j", "", "", "G", "gg", "G", "k", "", ":q")
        self.assertEqual(selected.returncode, 0, selected.stderr)
        self.assert_trace(selected.stdout, "workspace", "release", "workspace", "release", "reviewed")

        escaped = self.terminal(exe, f":o {ORIGIN}/release", ":do q", ":q")
        self.assertEqual(escaped.returncode, 0, escaped.stderr)
        self.assert_trace(escaped.stdout, "workspace", "release", "reviewed")

        quit_command = self.terminal(exe, f":o {ORIGIN}/release", ":q", ":do q")
        self.assertEqual(quit_command.returncode, 0, quit_command.stderr)
        self.assert_trace(quit_command.stdout, "workspace", "release")

    def test_invalid_graph_never_replaces_a_terminal(self):
        exe = self.make_target("hypertui", "workspace-protected")
        original = exe.read_bytes()
        source = self.directory / "invalid-workspace.n"
        valid = WORKSPACE.read_text(encoding="utf-8")
        cases = (
            valid.replace('"Mark reviewed" reviewed', '"Mark reviewed" absent'),
            valid.replace('(link home "Workspace" workspace)',
                          '(link review "Workspace" workspace)', 1),
            valid.replace('(link home "Workspace" workspace)',
                          '(action home primary "Workspace" workspace)', 1),
            valid.replace("Engineering workspace", "Engineering\u009bworkspace"),
        )
        for invalid in cases:
            with self.subTest(source=invalid):
                self.assertNotEqual(invalid, valid)
                source.write_text(invalid, encoding="utf-8")
                built = self.build(source, "hypertui", exe)
                self.assertNotEqual(built.returncode, 0)
                self.assertEqual(exe.read_bytes(), original)

    @unittest.skipUnless(os.environ.get("N_IOS_TEST_DEVICE"), "requires a booted iOS simulator UUID")
    def test_workspace_flow_in_uikit(self):
        self.require_sdk("iphonesimulator")
        device = str(uuid.UUID(os.environ["N_IOS_TEST_DEVICE"])).upper()
        identifier = f"dev.n.hypermediatests.t{uuid.uuid4().hex}"
        source = self.directory / "mobile-workspace.n"
        workspace = WORKSPACE.read_text(encoding="utf-8").replace("dev.n.workspace", identifier)
        long_text = "Café " * 60 + "Review the build."
        extra_blocks = f'    (text "{long_text}")\n' + '    (text "Run tests.\\nRecord results.")\n' * 12
        workspace = workspace.replace('    (action review primary', extra_blocks + '    (action review primary', 1)
        source.write_text(workspace, encoding="utf-8")
        app = self.make_target("app", "Mobile Workspace.app", source=source,
                               target="arm64-apple-ios-simulator")

        def simctl(command, *args):
            return subprocess.run(["xcrun", "simctl", command, device, *args],
                                  check=True, text=True, capture_output=True, timeout=30).stdout

        simctl("install", str(app))
        self.addCleanup(simctl, "uninstall", identifier)
        report = Path(simctl("get_app_container", identifier, "data").strip()) / "Documents/n-ui-report.json"
        simctl("launch", identifier, "--verify-ui", "release", "review", "home")
        deadline = time.monotonic() + 25
        while time.monotonic() < deadline:
            if report.is_file():
                self.assertEqual(json.loads(report.read_text(encoding="utf-8")), {
                    "screens": ["workspace", "release", "reviewed", "workspace"],
                    "final": "workspace",
                })
                return
            time.sleep(0.1)
        self.fail("UIKit did not write its verification report.")


if __name__ == "__main__":
    unittest.main()
