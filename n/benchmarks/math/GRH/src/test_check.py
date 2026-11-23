#!/usr/bin/env python3
"""Bounded checks of the RH checker; no Lean compilation or numerical experiments."""

from collections import Counter
from contextlib import redirect_stdout, ExitStack
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import check as checker
import build_support


class TemporaryTree(unittest.TestCase):
    def setUp(self):
        scratch = checker.ROOT / ".build" / "check-tests"
        scratch.mkdir(parents=True, exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(dir=scratch)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)

    def write(self, relative, contents=""):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents)
        return path


class LegacyEnvironmentTests(TemporaryTree):
    def setUp(self):
        super().setUp()
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.stack.enter_context(mock.patch.dict(os.environ, {}, clear=True))
        self.historical = self.root / 'historical.json'
        self.foundation = self.root / 'foundations/.build'
        self.stack.enter_context(mock.patch.object(build_support, 'ENVIRONMENT_FILE', self.historical))
        self.stack.enter_context(mock.patch.object(build_support, 'FOUNDATION_BUILD', self.foundation))
        self.stack.enter_context(mock.patch.object(build_support.shutil, 'which', return_value=None))

    def manifest(self, **values):
        return self.write('environment.json', json.dumps(values))

    def test_manifest_keeps_first_library_and_records_actual_source(self):
        root = self.root / 'restored'
        root.mkdir()
        manifest = self.manifest(lean='/manifest/lean', LEAN_PATH='/first/library:/second/library',
                                 lake_workspace=str(root))
        os.environ.update(N1_LEAN_ENV=str(manifest), N_LEAN='/override/lean')
        cfg = build_support.compiler_environment()
        self.assertEqual(cfg['lean'], '/override/lean')
        self.assertEqual(cfg['LEAN_PATH'].split(os.pathsep),
                         [str(self.foundation), '/first/library', '/second/library'])
        self.assertEqual(cfg['environment_source'], str(manifest.resolve()))
        self.assertEqual(build_support.source_slice(cfg), root.resolve())
        self.assertFalse(self.historical.exists())

    def test_slice_override_discovers_libraries_without_historical_config(self):
        root = self.root / 'restored'
        libraries = [root / '.lake/build/lib/lean', root / '.lake/packages/mathlib/.lake/build/lib/lean']
        for library in libraries:
            library.mkdir(parents=True)
        os.environ.update(N1_LEAN_SLICE=str(root), N_LEAN='/nix/lean', LEAN_PATH='/stale/library')
        cfg = build_support.compiler_environment()
        self.assertEqual(cfg['LEAN_PATH'].split(os.pathsep), [str(self.foundation), *map(str, libraries)])
        self.assertEqual(cfg['environment_source'], f'N1_LEAN_SLICE={root.resolve()}')
        self.assertEqual(build_support.source_slice(cfg), root.resolve())

    def test_conflicting_roots_are_rejected(self):
        manifest = self.manifest(lean='/manifest/lean', LEAN_PATH='', slice=str(self.root / 'a'))
        os.environ.update(N1_LEAN_ENV=str(manifest), N1_LEAN_SLICE=str(self.root / 'b'))
        with self.assertRaisesRegex(ValueError, 'Conflicting'):
            build_support.compiler_environment()

    def test_matching_manifest_and_explicit_root_are_accepted(self):
        root = self.root / 'restored'
        root.mkdir()
        manifest = self.manifest(lean='/manifest/lean', LEAN_PATH='', slice=str(root),
                                 lake_workspace=str(root / '.'))
        os.environ.update(N1_LEAN_ENV=str(manifest), N1_LEAN_SLICE=str(root))
        self.assertEqual(build_support.source_slice(build_support.compiler_environment()), root.resolve())

    def test_executable_name_resolves_before_callers_change_directory(self):
        manifest = self.manifest(lean='/manifest/lean', LEAN_PATH='')
        os.environ.update(N1_LEAN_ENV=str(manifest), N_LEAN='lean')
        with mock.patch.object(build_support.shutil, 'which', return_value='/nix/bin/lean'):
            self.assertEqual(build_support.compiler_environment()['lean'], '/nix/bin/lean')

    def test_relative_executable_lookup_is_also_made_absolute(self):
        manifest = self.manifest(lean='./bin/lean', LEAN_PATH='')
        os.environ['N1_LEAN_ENV'] = str(manifest)
        with mock.patch.object(build_support.shutil, 'which', return_value='./bin/lean'):
            self.assertEqual(build_support.compiler_environment()['lean'], str(Path('bin/lean').resolve()))

    def test_missing_source_root_is_only_an_error_for_source_builder(self):
        manifest = self.manifest(lean='/manifest/lean', LEAN_PATH='/library')
        os.environ['N1_LEAN_ENV'] = str(manifest)
        cfg = build_support.compiler_environment()
        self.assertEqual(cfg['LEAN_PATH'].split(os.pathsep), [str(self.foundation), '/library'])
        with self.assertRaisesRegex(ValueError, 'needs N1_LEAN_SLICE'):
            build_support.source_slice(cfg)

    def test_explicit_missing_slice_does_not_fall_back(self):
        os.environ.update(N1_LEAN_SLICE=str(self.root / 'missing'), N_LEAN='/nix/lean')
        with self.assertRaisesRegex(ValueError, 'does not exist'):
            build_support.compiler_environment()

    def test_historical_fallback_replaces_only_former_ftm_and_preserves_source(self):
        root = self.root / 'old-slice'
        root.mkdir()
        original = json.dumps({'lean': '/historical/lean',
                               'LEAN_PATH': f'/old/FTM/.build:/package/lib:{root}/.lake/build/lib/lean'})
        self.historical.write_text(original)
        cfg = build_support.compiler_environment()
        self.assertEqual(cfg['LEAN_PATH'].split(os.pathsep),
                         [str(self.foundation), '/package/lib', f'{root}/.lake/build/lib/lean'])
        self.assertEqual(cfg['environment_source'], str(self.historical))
        self.assertEqual(build_support.source_slice(cfg), root)
        self.assertEqual(self.historical.read_text(), original)

    def test_invalid_manifest_does_not_fall_back(self):
        manifest = self.manifest(lean='/manifest/lean', LEAN_PATH=[])
        os.environ['N1_LEAN_ENV'] = str(manifest)
        with self.assertRaisesRegex(ValueError, 'LEAN_PATH string'):
            build_support.compiler_environment()

    def test_artifact_links_follow_new_workspace_without_overwriting_local_files(self):
        source = self.write('new-slice/dependency.olean', 'new artifact')
        target = self.root / 'dependency.olean'
        target.symlink_to(self.root / 'retired-slice/dependency.olean')
        build_support.link_artifact(source, target)
        self.assertEqual(target.resolve(), source.resolve())
        self.assertEqual(target.read_text(), 'new artifact')
        target.unlink()
        target.write_text('local override')
        build_support.link_artifact(source, target)
        self.assertFalse(target.is_symlink())
        self.assertEqual(target.read_text(), 'local override')

    def test_links_absent_from_new_workspace_are_pruned_including_live_old_links(self):
        source = self.write('new-slice/kept.olean', 'new artifact').parent
        target = self.write('local-build/override.olean', 'local override').parent
        old = self.write('old-slice/removed.olean', 'old artifact')
        (target / 'removed.olean').symlink_to(old)
        (target / 'dangling.olean').symlink_to(self.root / 'absent')
        (target / 'kept.olean').symlink_to(old)
        build_support.prune_artifact_links(source, target)
        self.assertFalse((target / 'removed.olean').is_symlink())
        self.assertFalse((target / 'dangling.olean').is_symlink())
        self.assertTrue((target / 'kept.olean').is_symlink())
        self.assertEqual((target / 'override.olean').read_text(), 'local override')


class ProcessTests(TemporaryTree):
    def execute(self, program, timeout=5):
        log = self.root / "process.log"
        result = checker.run([sys.executable, "-B", "-c", program], self.root,
                             os.environ.copy(), log, timeout)
        return result, log.read_text()

    def test_nonzero_exit_is_failure_and_stderr_is_retained(self):
        result, log = self.execute("import sys; print('proof failed', file=sys.stderr); sys.exit(7)")
        self.assertEqual(result["status"], "failed")
        self.assertEqual(result["exit_code"], 7)
        self.assertIn("proof failed", log)

    def test_timeout_is_not_a_pass(self):
        result, _ = self.execute("import time; time.sleep(30)", timeout=0.1)
        self.assertEqual(result["status"], "timeout")
        self.assertNotEqual(result["exit_code"], 0)
        self.assertLess(result["elapsed_seconds"], 8)

    def test_missing_executable_is_launch_failed(self):
        result = checker.run([str(self.root / "missing-executable")], self.root,
                             os.environ.copy(), self.root / "launch.log", 1)
        self.assertEqual(result["status"], "launch-failed")
        self.assertIsNone(result["exit_code"])


class InventoryTests(TemporaryTree):
    def test_nested_comments_cannot_create_imports(self):
        name = "src/iterations/fixture/Example.lean"
        self.write(name, "import RealDependency -- import FakeInline\n"
                   "/- import FakeOuter\n /- import FakeInner -/\n-/\n"
                   "public meta import AnotherDependency\n")
        with mock.patch.object(checker, "ROOT", self.root):
            self.assertEqual(checker.source_info(name)["imports"],
                             ["RealDependency", "AnotherDependency"])

    def test_tracked_scope_is_complete_and_collision_is_separated(self):
        names = checker.tracked("src/iterations", "src/foundations")
        sources = [checker.source_info(name) for name in names if name.endswith(".lean")]
        self.assertEqual(sum(s["source"].startswith("src/foundations/") for s in sources), 41)
        self.assertEqual(sum(s["source"].startswith("src/iterations/") for s in sources), 247)
        self.assertEqual(Counter(s["scope"] for s in sources),
                         {"main": 259, "historical-overlays": 6, "liu-chain": 2,
                          "095-riemann-roch": 2, "125-split": 12, "127-boom-bust": 7})
        mellin = [s for s in sources if s["module"] == "Mellin"]
        self.assertEqual({s["scope"] for s in mellin}, {"main", "127-boom-bust"})
        reciprocal = [s for s in sources if s["module"] == "ThetaReciprocal"]
        self.assertEqual({s["scope"] for s in reciprocal}, {"main", "liu-chain"})
        ordered = checker.dependency_order(sources)
        self.assertEqual({s["source"] for s in ordered},
                         {name for name in names if name.endswith(".lean")})
        by_module = {(s["scope"], s["module"]): s for s in ordered}
        self.assertEqual(by_module["main", "RH.Xi"]["root"],
                         "src/iterations/019-generating-notches/formal")
        self.assertEqual(by_module["historical-overlays", "Zeta23.RvM.ZetaGrowth"]["root"],
                         "src/iterations/020-last-mile/rh-in-n/bridge/compatibility-overlay")

    @staticmethod
    def source(name, module, imports=(), scope="main"):
        return dict(source=name, module=module, scope=scope, imports=list(imports))

    def test_same_scope_duplicate_and_cycle_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "Duplicate module"):
            checker.dependency_order([self.source("a/A.lean", "A"),
                                      self.source("b/A.lean", "A")])
        with self.assertRaisesRegex(ValueError, "Circular local import"):
            checker.dependency_order([self.source("A.lean", "A", ["B"]),
                                      self.source("B.lean", "B", ["A"])])

    def test_scoped_import_uses_own_provider_then_main(self):
        sources = [self.source("main/A.lean", "A"),
                   self.source("liu/A.lean", "A", scope="liu-chain"),
                   self.source("main/B.lean", "B"),
                   self.source("liu/C.lean", "C", ["A", "B", "PartIV"], "liu-chain")]
        result = checker.dependency_order(sources)[-1]
        self.assertEqual(result["dependencies"], ["liu/A.lean", "main/B.lean"])
        self.assertEqual(result["external_imports"], ["PartIV"])

    def test_missing_leaf_in_earlier_package_hides_later_leaf(self):
        first = self.root / "first"
        second = self.root / "second"
        (first / "Mathlib").mkdir(parents=True)
        artifact = self.write("second/Mathlib/Target.olean")
        self.assertIsNone(checker.resolve_artifact("Mathlib.Target", [first, second]))
        self.assertEqual(checker.resolve_artifact("Mathlib.Target", [second]), str(artifact))
        self.assertIsNone(checker.resolve_artifact("Mathlib.Missing", [second]))


class ReportTests(TemporaryTree):
    def run_fixture(self, files, *, failures=(), no_output=(), sorry=(), changed=(),
                    artifacts=(), extra_args=()):
        for name, text in files.items():
            self.write(name, text)
        external = self.root / "external"
        external.mkdir()
        toolchain = self.root / "toolchain"
        (toolchain / "lib/lean").mkdir(parents=True)
        for module in artifacts:
            self.write("external/" + module.replace(".", "/") + ".olean")
        attempts = []

        def fake_run(command, cwd, env, log, timeout):
            source = Path(command[-1])
            name = source.relative_to(self.root).as_posix()
            attempts.append(name)
            output = Path(command[command.index("-o") + 1])
            log.write_text("declaration uses 'sorry'\n" if name in sorry else "checked\n")
            if name not in no_output:
                output.write_text("fixture artifact")
            if name in changed:
                source.write_text(source.read_text() + "\n-- changed during check\n")
            failed = name in failures
            return dict(status="failed" if failed else "passed",
                        exit_code=1 if failed else 0, elapsed_seconds=0)

        output = self.root / "report"

        def fake_metadata(command, **kwargs):
            text = "Lean version 4.34.1\n" if command[-1] == "--version" else str(toolchain) + "\n"
            return subprocess.CompletedProcess(command, 0, text, "")

        with ExitStack() as stack:
            stack.enter_context(mock.patch.object(checker, "ROOT", self.root))
            stack.enter_context(mock.patch.object(checker, "tracked", return_value=list(files)))
            stack.enter_context(mock.patch.object(checker, "CHECKS", []))
            stack.enter_context(mock.patch.object(checker, "configuration", return_value=(
                "fixture-lean", [external], {"mode": "test-fixture"})))
            stack.enter_context(mock.patch.object(checker, "run", side_effect=fake_run))
            stack.enter_context(mock.patch.object(checker.subprocess, "check_output", return_value="fixture-head\n"))
            stack.enter_context(mock.patch.object(checker.subprocess, "run", side_effect=fake_metadata))
            stack.enter_context(mock.patch.object(sys, "argv", ["check.py", "--allow-local", "--lean", "fixture-lean", "--output", str(output), *extra_args]))
            stack.enter_context(redirect_stdout(io.StringIO()))
            code = checker.main()
        return code, json.loads((output / "report.json").read_text()), attempts

    def test_failed_dependency_blocks_descendants_but_not_independent_modules(self):
        prefix = "src/iterations/fixture/"
        code, report, attempts = self.run_fixture({
            prefix + "A.lean": "", prefix + "B.lean": "import A\n",
            prefix + "C.lean": ""}, failures={prefix + "A.lean"})
        self.assertEqual(code, 1)
        self.assertEqual(report["status"], "failed")
        states = {s["module"]: s["status"] for s in report["lean"]}
        self.assertEqual(states, {"A": "failed", "B": "dependency-failed", "C": "passed"})
        self.assertNotIn(prefix + "B.lean", attempts)
        self.assertFalse((self.root / "report/lean/main/A.olean").exists())

    def test_missing_external_dependency_never_launches_compiler(self):
        code, report, attempts = self.run_fixture({
            "src/iterations/fixture/A.lean": "import Mathlib.Missing\n"})
        self.assertEqual((code, report["status"], attempts), (1, "failed", []))
        self.assertEqual(report["lean"][0]["status"], "dependency-missing")
        self.assertEqual(report["lean"][0]["missing"], ["Mathlib.Missing"])

    def test_zero_exit_without_artifact_is_not_success(self):
        name = "src/iterations/fixture/A.lean"
        code, report, _ = self.run_fixture({name: ""}, no_output={name})
        self.assertEqual(code, 1)
        self.assertEqual(report["lean"][0]["status"], "output-missing")

    def test_sorry_and_changed_source_are_not_success(self):
        a, b = "src/iterations/fixture/A.lean", "src/iterations/fixture/B.lean"
        code, report, _ = self.run_fixture({a: "", b: ""}, sorry={a}, changed={b})
        self.assertEqual(code, 1)
        self.assertEqual([s["status"] for s in report["lean"]],
                         ["untrusted-sorry", "source-changed"])

    def test_plan_is_explicitly_not_a_pass(self):
        code, report, attempts = self.run_fixture({
            "src/iterations/fixture/A.lean": ""}, extra_args=["--plan"])
        self.assertEqual((code, report["status"], attempts), (0, "planned", []))
        self.assertEqual(report["lean"][0]["status"], "not-run")

    def test_selected_run_includes_local_prerequisites(self):
        prefix = "src/iterations/fixture/"
        code, report, attempts = self.run_fixture({
            prefix + "A.lean": "", prefix + "B.lean": "import A\n",
            prefix + "C.lean": ""}, extra_args=["--only", "B.lean"])
        self.assertEqual((code, report["status"]), (0, "passed-selected"))
        self.assertEqual(attempts, [prefix + "A.lean", prefix + "B.lean"])
        self.assertEqual(report["lean"][-1]["status"], "not-selected")


if __name__ == "__main__":
    unittest.main()
