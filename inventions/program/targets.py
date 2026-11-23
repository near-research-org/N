"""Build checked N applications for Apple and web hosts."""
from __future__ import annotations

import ctypes
from dataclasses import dataclass
import errno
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

from inventions.n.canonical.compiler import ROOT, CompilerUnavailable
from inventions.n.canonical.native import build_native, find_cc
from inventions.program.seed import DIRECTORY, compile_desktop, emit_program


DESKTOP = DIRECTORY / "desktop"
BUNDLE_MARKER = "NDesktopBundleVersion"


@dataclass(frozen=True)
class Target:
    clang_triple: str
    minimum_os: str
    sdk: str
    platform: str
    macho_platform: int
    framework: str

    @property
    def is_mac(self) -> bool:
        return self.sdk == "macosx"

    def bundle_contents(self, bundle: Path) -> Path:
        return bundle / "Contents" if self.is_mac else bundle

    def compiler_flags(self) -> list[str]:
        if sys.platform != "darwin":
            raise CompilerUnavailable(f"The {self.platform} SDK requires a macOS build host.")
        sdk = run(["xcrun", "--sdk", self.sdk, "--show-sdk-path"], f"{self.platform} SDK").strip()
        return ["-target", self.clang_triple, "-isysroot", sdk]

    def verify_executable(self, path: Path) -> None:
        with path.open("rb") as source:
            header = source.read(32)
            if len(header) != 32:
                raise ValueError("The linker produced a truncated executable.")
            magic, cpu, _, kind, command_count, command_bytes, _, _ = struct.unpack("<8I", header)
            if (magic, cpu, kind) != (0xFEEDFACF, 0x0100000C, 2):
                raise ValueError("The linker did not produce an ARM64 Mach-O executable.")
            if command_bytes > os.fstat(source.fileno()).st_size - len(header):
                raise ValueError("The linker produced truncated Mach-O commands.")
            commands = source.read(command_bytes)

        major, minor = map(int, self.minimum_os.split("."))
        minimum = (major << 16) | (minor << 8)
        offset = 0
        for _ in range(command_count):
            if offset + 8 > len(commands):
                break
            command, size = struct.unpack_from("<II", commands, offset)
            if size < 8 or offset + size > len(commands):
                break
            if command == 0x32 and size >= 24:  # LC_BUILD_VERSION
                platform, minos = struct.unpack_from("<II", commands, offset + 8)
                if (platform, minos) == (self.macho_platform, minimum):
                    return
                break
            offset += size
        raise ValueError(f"The linked executable does not target {self.clang_triple}.")


TARGETS = {
    "arm64-apple-macos": Target("arm64-apple-macos15.0", "15.0", "macosx", "MacOSX", 1, "AppKit"),
    "arm64-apple-ios": Target("arm64-apple-ios17.0", "17.0", "iphoneos", "iPhoneOS", 2, "UIKit"),
    "arm64-apple-ios-simulator": Target(
        "arm64-apple-ios17.0-simulator", "17.0", "iphonesimulator", "iPhoneSimulator", 7, "UIKit"
    ),
}
TARGET_NAMES = (*TARGETS, "web")


def run(argv: list[str], purpose: str) -> str:
    try:
        result = subprocess.run(argv, cwd=ROOT, capture_output=True, encoding="utf-8",
                                errors="replace", timeout=120)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise CompilerUnavailable(f"{purpose} failed: {exc}") from exc
    if result.returncode:
        details = "\n".join(value.strip() for value in (result.stdout, result.stderr) if value.strip())
        raise ValueError(f"{purpose} failed (exit {result.returncode}).\n{details}")
    return result.stdout


def lean_string(value: str) -> str:
    # JSON's escapes for quotes, backslashes, tabs and line breaks also quote Lean literals.
    return json.dumps(value, ensure_ascii=False)


def app_proof(model: dict) -> str:
    screens = model["screens"]
    indices = {screen["id"]: i for i, screen in enumerate(screens)}

    def index(name):
        try:
            return f"⟨{indices[name]}, by decide⟩"
        except KeyError as exc:
            raise ValueError(f"Unknown desktop screen: {name}") from exc

    shapes = []
    for screen in screens:
        actions = [
            "⟨" + ", ".join((lean_string(action["id"]), lean_string(action["label"]),
                             "true" if action["primary"] else "false", index(action["destination"]),
                             ".link" if action["kind"] == "link" else ".action")) + "⟩"
            for action in screen["actions"]
        ]
        texts = ", ".join(map(lean_string, screen["texts"]))
        shapes.append("  ⟨" + ", ".join((
            lean_string(screen["id"]), lean_string(screen["heading"]), "[" + texts + "]",
            "[" + ", ".join(actions) + "]",
        )) + "⟩")

    return "\n".join((
        (DESKTOP / "Model.lean").read_text(encoding="utf-8").rstrip(),
        "",
        f"def application : NDesktop.App {len(screens)} where",
        f"  title := {lean_string(model['title'])}",
        f"  bundleID := {lean_string(model['bundleID'])}",
        f"  initial := {index(model['initial'])}",
        "  screens := #v[\n" + ",\n".join(shapes) + "\n  ]",
        "",
        "set_option maxRecDepth 65536 in",
        "theorem application_checked : NDesktop.valid application = true := by decide +kernel",
        "",
        "def main : IO Unit := IO.print (NDesktop.renderC application application_checked)",
        "",
    ))


def checked_application(source: Path, stage: Path, *, compiler: Path | None) -> tuple[dict, Path, Path]:
    model = compile_desktop(source, compiler=compiler)
    bundle_id = model["bundleID"]
    if not re.fullmatch(r"[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+", bundle_id):
        raise ValueError(f"Invalid app bundle identifier: {bundle_id!r}")

    proof = stage / "Application.lean"
    proof.write_text(app_proof(model), encoding="utf-8")
    lean = os.environ.get("FTN_LEAN") or "lean"
    checked_table = run([lean, "--run", str(proof)], "Application proof and extraction")
    if not checked_table.startswith('#include "n_desktop.h"'):
        raise ValueError("The checked application model did not emit a C table.")
    table = stage / "model.c"
    table.write_text(checked_table, encoding="utf-8")
    return model, proof, table


def make_bundle(source: Path, stage: Path, target: Target, flags: list[str], *,
                compiler: Path | None, cc: str | None) -> tuple[Path, str]:
    model, proof, table = checked_application(source, stage, compiler=compiler)
    bundle_id = model["bundleID"]
    bundle = stage / "Desktop.app"
    contents = target.bundle_contents(bundle)
    binaries = contents / "MacOS" if target.is_mac else contents
    binary = binaries / "NDesktop"
    binary.parent.mkdir(parents=True)
    # A flat bundle with a top-level Resources directory is treated as a legacy macOS bundle.
    resources = contents / "Resources" if target.is_mac else contents
    resources.mkdir(exist_ok=True)
    shutil.copyfile(proof, resources / proof.name)

    link_flags = ["-framework", target.framework]
    if not target.is_mac:
        link_flags.extend(("-framework", "CoreGraphics"))
    if target.sdk == "iphoneos":
        link_flags.append("-Wl,-no_adhoc_codesign")
    run([find_cc(cc), *flags, "-O2", "-Werror", "-fobjc-arc", "-I", str(DESKTOP),
         str(table), str(DESKTOP / f"{target.framework.lower()}.m"),
         *link_flags, "-o", str(binary)],
        f"{target.framework} link")
    target.verify_executable(binary)
    metadata = {
        BUNDLE_MARKER: 1,
        "NDesktopModelSHA256": hashlib.sha256(table.read_bytes()).hexdigest(),
        "CFBundleIdentifier": bundle_id,
        "CFBundleName": model["title"],
        "CFBundleDisplayName": model["title"],
        "CFBundleExecutable": binary.name,
        "CFBundleInfoDictionaryVersion": "6.0",
        "CFBundlePackageType": "APPL",
        "CFBundleShortVersionString": "1.0",
        "CFBundleVersion": "1",
        "CFBundleSupportedPlatforms": [target.platform],
    }
    if target.is_mac:
        metadata.update({"LSMinimumSystemVersion": target.minimum_os, "NSHighResolutionCapable": True})
    else:
        metadata.update({
            "MinimumOSVersion": target.minimum_os,
            "UIDeviceFamily": [1],
            "UILaunchScreen": {},
            "UISupportedInterfaceOrientations": [
                "UIInterfaceOrientationPortrait",
                "UIInterfaceOrientationLandscapeLeft",
                "UIInterfaceOrientationLandscapeRight",
            ],
            "UIApplicationSceneManifest": {
                "UIApplicationSupportsMultipleScenes": False,
                "UISceneConfigurations": {
                    "UIWindowSceneSessionRoleApplication": [{
                        "UISceneConfigurationName": "N Window",
                        "UISceneDelegateClassName": "NSceneDelegate",
                    }],
                },
            },
        })
    with (contents / "Info.plist").open("wb") as stream:
        plistlib.dump(metadata, stream)
    if target.sdk != "iphoneos":
        run(["codesign", "--force", "--sign", "-", str(bundle)], "Local app signing")
        run(["codesign", "--verify", "--strict", str(bundle)], "App signature verification")
    return bundle, bundle_id


def make_hypertui(source: Path, stage: Path, binary: Path, flags: list[str], *,
                  compiler: Path | None, cc: str | None) -> None:
    _, _, table = checked_application(source, stage, compiler=compiler)
    program = stage / "hypertui.c"
    program.write_text(hypertui_c(compiler), encoding="utf-8")
    run([find_cc(cc), *flags, "-std=c11", "-O2", "-Werror", "-I", str(DIRECTORY), "-I", str(DESKTOP),
         str(program), str(table), "-o", str(binary)], "HyperTUI link")


def hypertui_c(compiler: Path | None) -> str:
    return '#include "hypertui_host.h"\n' + emit_program(DESKTOP / "hypertui.n", compiler=compiler)


def publish_tree(tree: Path, output: Path, verify_existing) -> None:
    libc = ctypes.CDLL(None, use_errno=True)
    source_path, output_path = os.fsencode(tree), os.fsencode(output)
    swap = 2
    if sys.platform == "darwin":
        rename = libc.renamex_np
        rename.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint]
        rename.restype = ctypes.c_int
        rename_args = (source_path, output_path)
        exclusive = 4
    else:
        rename = getattr(libc, "renameat2", None)
        if rename is None:
            raise CompilerUnavailable("Publishing a project requires atomic directory replacement support.")
        rename.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint]
        rename.restype = ctypes.c_int
        rename_args = (-100, source_path, -100, output_path)  # AT_FDCWD
        exclusive = 1
    if rename(*rename_args, exclusive) == 0:
        return
    result = ctypes.get_errno() or errno.EIO
    if result != errno.EEXIST:
        raise OSError(result, os.strerror(result), str(output))
    if output.is_symlink() or not output.is_dir():
        raise ValueError(f"Cannot replace a non-directory destination: {output}")
    verify_existing(output)
    if rename(*rename_args, swap) != 0:
        result = ctypes.get_errno() or errno.EIO
        raise OSError(result, os.strerror(result), str(output))


def publish_bundle(bundle: Path, output: Path, bundle_id: str, target: Target) -> None:
    def verify_existing(path):
        try:
            with (target.bundle_contents(path) / "Info.plist").open("rb") as stream:
                previous = plistlib.load(stream)
        except (OSError, plistlib.InvalidFileException) as exc:
            raise ValueError(f"Cannot replace an existing app without an N build marker: {path}") from exc
        if previous.get(BUNDLE_MARKER) != 1 or previous.get("CFBundleIdentifier") != bundle_id:
            raise ValueError(f"Cannot replace an unrelated app: {path}")
        defaults = ["MacOSX"] if target.is_mac else []
        if previous.get("CFBundleSupportedPlatforms", defaults) != [target.platform]:
            raise ValueError(f"Cannot replace an app for a different platform: {path}")

    publish_tree(bundle, output, verify_existing)


def build_web(source: Path, output: Path, *, compiler: Path | None) -> None:
    from inventions.program.web import emit_web

    if output.suffix != ".html":
        raise ValueError("The web target writes a standalone .html file.")
    with tempfile.TemporaryDirectory(prefix=".n-web-", dir=output.parent) as directory:
        stage = Path(directory)
        model, _, _ = checked_application(source, stage, compiler=compiler)
        html = stage / "app.html"
        html.write_text(emit_web(model), encoding="utf-8")
        os.replace(html, output)


def build_target(source: Path, output: Path, *, target_name: str, kind: str,
                 compiler: Path | None = None, cc: str | None = None) -> None:
    output = output.absolute()
    if target_name == "web":
        if kind != "app":
            raise ValueError("Target web supports only --kind app.")
        build_web(source, output, compiler=compiler)
        return
    target = TARGETS[target_name]
    if kind != "app" and not target.is_mac:
        raise ValueError(f"Target {target_name} supports only --kind app.")
    if kind == "app" and output.suffix != ".app":
        raise ValueError("The output of the app target must have a .app extension.")
    flags = target.compiler_flags()
    with tempfile.TemporaryDirectory(prefix=".n-target-", dir=output.parent) as directory:
        stage = Path(directory)
        if kind == "app":
            bundle, bundle_id = make_bundle(source, stage, target, flags, compiler=compiler, cc=cc)
            publish_bundle(bundle, output, bundle_id, target)
        else:
            binary = stage / "program"
            if kind == "hypertui":
                make_hypertui(source, stage, binary, flags, compiler=compiler, cc=cc)
            else:
                build_native(emit_program(source, compiler=compiler), binary,
                             cc=cc, include=DIRECTORY, compiler_flags=flags)
            target.verify_executable(binary)
            os.replace(binary, output)
