"""An added conjecture must not enter the suite as supporting proof progress."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from inventions.checker.benchmarks.derivations import evaluate


class OriginalTargetsOnly(unittest.TestCase):
    def test_extra_open_target_is_rejected_before_compilation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            progress = root / "experiments/math/Progress"
            progress.mkdir(parents=True)
            build = root / ".build"
            build.mkdir()
            (progress / "extra-manifest.json").write_text(json.dumps({"modules": [{
                "module": "UnrequestedTarget", "role": "open_bridge",
                "declaration": "unrequested_target",
            }]}))

            def forbidden_compilation(*args, **kwargs):
                self.fail("An extra open target reached the Lean compiler")

            with contextlib.redirect_stdout(io.StringIO()):
                report = evaluate(root, build, "unused", "unused", [], forbidden_compilation)
            self.assertEqual(report["status"], "build_error")
            self.assertEqual(len(report["records"]), 1)
            self.assertIn("Extra open targets are not allowed",
                          report["records"][0]["errors"][0]["data"])
            self.assertEqual(report["prerequisites"], [])


if __name__ == "__main__":
    unittest.main()
