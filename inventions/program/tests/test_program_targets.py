"""Exercise the Apple target, proof, and native UI boundaries."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import plistlib
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import unittest
import uuid


ROOT = Path(__file__).resolve().parents[3]
CLI_SOURCE = ROOT / "inventions/n/examples/count.n"
APP_SOURCE = ROOT / "inventions/n/examples/counter-app.n"


@unittest.skipUnless(sys.platform == "darwin", "requires macOS")
class AppleTargetTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not shutil.which("xcrun") or not shutil.which(os.environ.get("FTN_LEAN") or "lean"):
            raise unittest.SkipTest("The targets require the macOS SDK and Lean.")
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.directory = Path(directory.name)
        cls.compiler = cls.directory / "n-compiler"
        subprocess.run([sys.executable, str(ROOT / "inventions/n/bin/n.py"), "program",
                        str(ROOT / "inventions/program/compiler.n"), "-o", str(cls.compiler)],
                       cwd=ROOT, check=True, capture_output=True, timeout=30)

    def build(self, source, kind, output, *, target="arm64-apple-macos"):
        return subprocess.run(
            [sys.executable, str(ROOT / "inventions/n/bin/n.py"), "build", str(source),
             "--target", target, "--kind", kind,
             "--compiler", str(self.compiler), "-o", str(output)],
            cwd=ROOT, capture_output=True, encoding="utf-8", timeout=45,
        )

    def assert_apple_silicon(self, path, platform="MACOS", minimum="15.0"):
        with path.open("rb") as stream:
            magic, cpu, _, kind = struct.unpack("<IIII", stream.read(16))
        self.assertEqual((magic, cpu, kind), (0xFEEDFACF, 0x0100000C, 2))
        metadata = subprocess.check_output(["xcrun", "vtool", "-show-build", str(path)], text=True)
        self.assertRegex(metadata, rf"(?m)^\s*platform\s+{re.escape(platform)}\s*$")
        self.assertRegex(metadata, rf"(?m)^\s*minos\s+{re.escape(minimum)}\s*$")

    def test_cli_is_a_native_program_with_arguments_and_stdout(self):
        binary = self.directory / "n-count"
        built = self.build(CLI_SOURCE, "cli", binary)
        self.assertEqual(built.returncode, 0, built.stderr)
        self.assert_apple_silicon(binary)
        outcome = subprocess.run([str(binary), "10"], env={"PATH": ""}, capture_output=True,
                                 text=True, check=True, timeout=15)
        self.assertEqual(outcome.stdout, "55\n")
        failure = subprocess.run([str(binary), "-1"], env={"PATH": ""}, capture_output=True,
                                 text=True, timeout=15)
        self.assertEqual(failure.returncode, 2)

    def test_checked_app_runs_the_declared_native_controls(self):
        app = self.directory / "N Demo.app"
        built = self.build(APP_SOURCE, "app", app)
        self.assertEqual(built.returncode, 0, built.stderr)
        contents = app / "Contents"
        info = plistlib.loads((contents / "Info.plist").read_bytes())
        self.assertEqual(info["CFBundlePackageType"], "APPL")
        self.assertEqual(info["CFBundleIdentifier"], "dev.n.counter")
        binary = contents / "MacOS" / info["CFBundleExecutable"]
        self.assert_apple_silicon(binary)
        subprocess.run(["codesign", "--verify", "--strict", str(app)], check=True, capture_output=True,
                       timeout=15)
        proof = contents / "Resources/Application.lean"
        table = subprocess.check_output([os.environ.get("FTN_LEAN") or "lean", "--run", str(proof)],
                                        cwd=ROOT, timeout=30)
        self.assertEqual(hashlib.sha256(table).hexdigest(), info["NDesktopModelSHA256"])
        response = subprocess.run([str(binary), "--verify-ui", "add", "add", "reset"], env={"PATH": ""},
                                  check=True, capture_output=True, text=True, timeout=15)
        self.assertEqual(json.loads(response.stdout),
                         {"screens": ["zero", "one", "two", "zero"], "final": "zero"})
        invalid = subprocess.run([str(binary), "--verify-ui", "add", "add", "add"], env={"PATH": ""},
                                 capture_output=True, text=True, timeout=15)
        self.assertEqual(invalid.returncode, 2)
        self.assertIn("unavailable on screen two", invalid.stderr)

    def test_invalid_application_cannot_replace_a_working_app(self):
        app = self.directory / "Replace.app"
        built = self.build(APP_SOURCE, "app", app)
        self.assertEqual(built.returncode, 0, built.stderr)
        model = app / "Contents/Info.plist"
        before = model.read_bytes()
        binary = app / "Contents/MacOS/NDesktop"
        built_binary = binary.read_bytes()

        source = self.directory / "bad.n"
        original = APP_SOURCE.read_text(encoding="utf-8")
        mutations = (
            (original.replace("reset secondary", "reset primary"), "proof and extraction"),
            (original.replace("reset secondary", "add secondary"), "proof and extraction"),
            (original.replace('"Add one" two', '"Add one" absent'), "Unknown desktop screen"),
        )
        for invalid, diagnostic in mutations:
            with self.subTest(diagnostic=diagnostic, source=invalid):
                source.write_text(invalid, encoding="utf-8")
                rejected = self.build(source, "app", app)
                self.assertNotEqual(rejected.returncode, 0)
                self.assertIn(diagnostic, rejected.stderr)
                self.assertEqual(model.read_bytes(), before)
                self.assertEqual(binary.read_bytes(), built_binary)

        source.write_text(original.replace("N Counter", "Updated Counter"), encoding="utf-8")
        rebuilt = self.build(source, "app", app)
        self.assertEqual(rebuilt.returncode, 0, rebuilt.stderr)
        self.assertEqual(plistlib.loads(model.read_bytes())["CFBundleDisplayName"], "Updated Counter")
        subprocess.run(["codesign", "--verify", "--strict", str(app)], check=True, capture_output=True,
                       timeout=15)

    def require_sdk(self, sdk):
        available = subprocess.run(["xcrun", "--sdk", sdk, "--show-sdk-path"],
                                   capture_output=True, timeout=15)
        if available.returncode:
            self.skipTest(f"The {sdk} SDK is unavailable.")

    def test_ios_device_and_simulator_lower_the_same_checked_model_as_macos(self):
        self.require_sdk("iphoneos")
        self.require_sdk("iphonesimulator")
        desktop = self.directory / "Model.app"
        built = self.build(APP_SOURCE, "app", desktop)
        self.assertEqual(built.returncode, 0, built.stderr)
        desktop_info = plistlib.loads((desktop / "Contents/Info.plist").read_bytes())
        desktop_proof = (desktop / "Contents/Resources/Application.lean").read_bytes()
        cases = (
            ("arm64-apple-ios", "IOS", "iPhoneOS"),
            ("arm64-apple-ios-simulator", "IOSSIMULATOR", "iPhoneSimulator"),
        )
        for target, macho_platform, bundle_platform in cases:
            with self.subTest(target=target):
                app = self.directory / f"{bundle_platform}.app"
                built = self.build(APP_SOURCE, "app", app, target=target)
                self.assertEqual(built.returncode, 0, built.stderr)
                self.assertFalse((app / "Contents").exists())
                info = plistlib.loads((app / "Info.plist").read_bytes())
                self.assertEqual(info["CFBundlePackageType"], "APPL")
                self.assertEqual(info["CFBundleSupportedPlatforms"], [bundle_platform])
                self.assertEqual(info["CFBundleIdentifier"], "dev.n.counter")
                self.assertEqual(info["MinimumOSVersion"], "17.0")
                self.assertEqual(info["UIDeviceFamily"], [1])
                scene = info["UIApplicationSceneManifest"]["UISceneConfigurations"]
                self.assertEqual(scene["UIWindowSceneSessionRoleApplication"], [{
                    "UISceneConfigurationName": "N Window",
                    "UISceneDelegateClassName": "NSceneDelegate",
                }])
                self.assertEqual(info["NDesktopBundleVersion"], desktop_info["NDesktopBundleVersion"])
                self.assertEqual(info["NDesktopModelSHA256"], desktop_info["NDesktopModelSHA256"])
                self.assertEqual((app / "Application.lean").read_bytes(), desktop_proof)
                binary = app / info["CFBundleExecutable"]
                self.assert_apple_silicon(binary, macho_platform, "17.0")
                if macho_platform == "IOSSIMULATOR":
                    subprocess.run(["codesign", "--verify", "--strict", str(app)], check=True,
                                   capture_output=True, timeout=15)
                    signature = subprocess.check_output(["codesign", "-d", "--verbose=4", str(app)],
                                                        stderr=subprocess.STDOUT, text=True, timeout=15)
                    self.assertIn("Signature=adhoc", signature)
                else:
                    self.assertFalse((app / "embedded.mobileprovision").exists())
                    signature = subprocess.run(["codesign", "-dv", str(binary)],
                                               capture_output=True, timeout=15)
                    self.assertNotEqual(signature.returncode, 0, signature.stdout + signature.stderr)

    def test_ios_target_rejects_command_line_kind(self):
        for target in ("arm64-apple-ios", "arm64-apple-ios-simulator"):
            with self.subTest(target=target):
                output = self.directory / f"{target}-cli"
                built = self.build(CLI_SOURCE, "cli", output, target=target)
                self.assertNotEqual(built.returncode, 0)
                self.assertIn("supports only --kind app", built.stderr)
                self.assertFalse(output.exists())

    def test_ios_device_cannot_replace_a_simulator_bundle(self):
        self.require_sdk("iphoneos")
        self.require_sdk("iphonesimulator")
        app = self.directory / "Mobile Replace.app"
        built = self.build(APP_SOURCE, "app", app, target="arm64-apple-ios-simulator")
        self.assertEqual(built.returncode, 0, built.stderr)
        plist = app / "Info.plist"
        before = plist.read_bytes()
        binary = app / plistlib.loads(before)["CFBundleExecutable"]
        built_binary = binary.read_bytes()

        rejected = self.build(APP_SOURCE, "app", app, target="arm64-apple-ios")
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn("different platform", rejected.stderr)
        self.assertEqual(plist.read_bytes(), before)
        self.assertEqual(binary.read_bytes(), built_binary)

    @unittest.skipUnless(os.environ.get("N_IOS_TEST_DEVICE"), "set N_IOS_TEST_DEVICE to a booted iOS simulator UUID")
    def test_checked_app_runs_the_declared_uikit_controls(self):
        self.require_sdk("iphonesimulator")
        device = str(uuid.UUID(os.environ["N_IOS_TEST_DEVICE"])).upper()
        inventory = json.loads(subprocess.check_output(
            ["xcrun", "simctl", "list", "devices", "booted", "-j"], text=True, timeout=15))
        booted_ios = {
            item["udid"].upper()
            for runtime, instances in inventory["devices"].items()
            if runtime.startswith("com.apple.CoreSimulator.SimRuntime.iOS-")
            for item in instances
            if item["state"] == "Booted"
        }
        self.assertIn(device, booted_ios, "N_IOS_TEST_DEVICE must identify a booted iOS simulator.")

        identifier = f"dev.n.targettests.t{uuid.uuid4().hex}"
        source = self.directory / "simulator.n"
        original = APP_SOURCE.read_text(encoding="utf-8")
        source.write_text(original.replace("dev.n.counter", identifier), encoding="utf-8")
        app = self.directory / "UIKit Verify.app"
        built = self.build(source, "app", app, target="arm64-apple-ios-simulator")
        self.assertEqual(built.returncode, 0, built.stderr)

        simctl = ["xcrun", "simctl"]
        subprocess.run([*simctl, "install", device, str(app)], check=True,
                       capture_output=True, timeout=30)
        self.addCleanup(subprocess.run, [*simctl, "uninstall", device, identifier],
                        check=True, capture_output=True, timeout=20)
        container = subprocess.check_output([*simctl, "get_app_container", device, identifier, "data"],
                                            encoding="utf-8", timeout=15).strip()
        report = Path(container) / "Documents/n-ui-report.json"

        def verify(*actions):
            report.unlink(missing_ok=True)
            subprocess.run([*simctl, "launch", "--terminate-running-process", device, identifier,
                            "--verify-ui", *actions], check=True, capture_output=True, timeout=30)
            deadline = time.monotonic() + 25
            while time.monotonic() < deadline:
                if report.is_file():
                    return json.loads(report.read_text(encoding="utf-8"))
                time.sleep(0.1)
            self.fail("The UIKit app did not write its verification report.")

        self.assertEqual(verify("add", "add", "reset"),
                         {"screens": ["zero", "one", "two", "zero"], "final": "zero"})
        unavailable = verify("add", "add", "add")
        self.assertIn("unavailable on screen two", unavailable["error"])


if __name__ == "__main__":
    unittest.main()
