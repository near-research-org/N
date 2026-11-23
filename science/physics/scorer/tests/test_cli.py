"""Exercise the executable and its files, including failure-before-write behavior."""
import hashlib
from html.parser import HTMLParser
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from test_likelihoods import receipt


CHECKER = Path(__file__).resolve().parents[1]


def source(**extra):
    return {"citation": "Synthetic CLI fixture", "year": 2026,
            "url": "https://example.org/fixture", **extra}


def prediction(value=0, uncertainty=0, status="derived", **extra):
    return {"value": value, "uncertainty": uncertainty, "status": status,
            "note": "Synthetic CLI fixture", **extra}


def catalogue():
    return {"schema_version": 1, "entries": [{
        "id": "fixture.mass", "area": "particles", "part": "A",
        "quantity": "Synthetic mass", "value": 10, "uncertainty": 2,
        "units": "GeV", "source": source(), "tests": "CLI numerical fixture",
        "correlated_with": [], "reference": prediction(10, 0, "input", source=source()),
    }]}


class ParsedHTML(HTMLParser):
    def __init__(self, text):
        super().__init__()
        self.tags = []
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        self.tags.append((tag, dict(attrs)))


class CLIIntegrationTests(unittest.TestCase):
    def setUp(self):
        scratch = CHECKER / "work"
        scratch.mkdir(exist_ok=True)
        self.temp = tempfile.TemporaryDirectory(prefix="cli-test-", dir=scratch)
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.catalogue = self.root / "catalogue.json"
        self.catalogue.write_text(json.dumps(catalogue()), encoding="utf-8")
        self.predictions = self.root / "predictions.json"
        self.output = self.root / "reports"
        self.output.mkdir()
        self.gaps = self.root / "GAPS.md"
        self.old_files = {
            self.output / "report.json": b'{"previous": "report"}\n',
            self.output / "index.html": b"<html>Previous report</html>\n",
            self.gaps: b"# Previous gaps\n",
        }
        for path, content in self.old_files.items():
            path.write_bytes(content)

    def cli(self, predictions=None, catalogue_path=None, extra=()):
        cmd = [sys.executable, str(CHECKER / "run.py"),
               "--catalogue", str(catalogue_path or self.catalogue),
               "--output", str(self.output), "--gaps", str(self.gaps)]
        if predictions is None:
            cmd.append("--reference-only")
        else:
            self.predictions.write_text(predictions if isinstance(predictions, str) else json.dumps(predictions), encoding="utf-8")
            cmd.extend(["--predictions", str(self.predictions)])
        cmd.extend(extra)
        return subprocess.run(cmd, cwd=self.root, text=True, capture_output=True, timeout=20)

    def assert_rejected_without_replacing_outputs(self, result, diagnostic):
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn(diagnostic, result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("Traceback", result.stderr)
        for path, content in self.old_files.items():
            self.assertEqual(path.read_bytes(), content, str(path))

    def test_reference_only_produces_valid_json_html_and_gaps(self):
        result = self.cli()
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads((self.output / "report.json").read_text(encoding="utf-8"))
        self.assertIsNone(report["theory"])
        self.assertEqual(report["reference"]["rows"][0]["verdict"], "pass with input")
        self.assertIsNone(report["reference"]["summary"]["chi2"])
        self.assertIn("fixture.mass", (self.output / "index.html").read_text(encoding="utf-8"))
        self.assertIn("fixture.mass", self.gaps.read_text(encoding="utf-8"))
        self.assertEqual(json.loads(result.stdout)["catalogue_entries"], 1)
        self.assertEqual(report["sources"][0]["sha256"], hashlib.sha256(self.catalogue.read_bytes()).hexdigest())

    def test_predictions_score_side_by_side_with_reference(self):
        result = self.cli({"fixture.mass": prediction(14, 0, units="GeV")})
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads((self.output / "report.json").read_text(encoding="utf-8"))
        self.assertEqual(report["theory"]["rows"][0]["pull"], 2)
        self.assertEqual(report["theory"]["summary"]["chi2"], 4)
        self.assertEqual(report["reference"]["rows"][0]["verdict"], "pass with input")
        self.assertEqual(report["sources"][-1]["sha256"], hashlib.sha256(self.predictions.read_bytes()).hexdigest())

    def test_source_and_prediction_text_and_attributes_are_escaped(self):
        payload = '<script>alert("unique-fixture")</script>'
        attr_payload = 'https://example.org/?q=" onmouseover="unique-fixture"&x=2'
        document = catalogue()
        document["entries"][0].update(quantity=payload, source=source(citation=payload, url=attr_payload), note=payload)
        self.catalogue.write_text(json.dumps(document), encoding="utf-8")
        result = self.cli({"fixture.mass": prediction(10, note=payload, source=source(citation=payload, url=attr_payload))})
        self.assertEqual(result.returncode, 0, result.stderr)
        page = (self.output / "index.html").read_text(encoding="utf-8")
        self.assertNotIn(payload, page)
        self.assertIn("&lt;script&gt;alert(&quot;unique-fixture&quot;)&lt;/script&gt;", page)
        tags = ParsedHTML(page).tags
        self.assertTrue(any(tag == "a" and attrs.get("href") == attr_payload for tag, attrs in tags))
        self.assertFalse(any(any(key.startswith("on") for key in attrs) for _, attrs in tags))

    def test_duplicate_top_level_prediction_keys_rejected(self):
        pred = json.dumps(prediction(10))
        raw = '{"fixture.mass":' + pred + ', "fixture.mass":' + pred + '}'
        self.assert_rejected_without_replacing_outputs(self.cli(raw), "duplicate JSON key")

    def test_explicit_null_predictions_are_invalid_not_absent(self):
        self.assert_rejected_without_replacing_outputs(self.cli('null'), 'ID-to-prediction object')

    def test_overflowing_pull_square_preserves_previous_reports(self):
        document = catalogue()
        document['entries'][0].update(value=0, uncertainty=1e-200)
        self.catalogue.write_text(json.dumps(document))
        self.assert_rejected_without_replacing_outputs(self.cli({'fixture.mass': prediction(1)}), 'finite precision')

    def test_overflowing_combined_uncertainty_never_gives_false_zero_pull(self):
        document = catalogue()
        document['entries'][0].update(value=0, uncertainty=1.5e308)
        self.catalogue.write_text(json.dumps(document))
        self.assert_rejected_without_replacing_outputs(self.cli({'fixture.mass': prediction(1e308,1.5e308)}), 'combined uncertainty')

    def test_overflowing_catalogue_covariance_error_is_a_clean_validation_failure(self):
        document = catalogue()
        document['entries'][0]['uncertainty'] = 1e200
        document['covariance_groups'] = [{'id':'fixture.group','ids':['fixture.mass'],
                                          'matrix':[[1e300]],'source':source()}]
        self.catalogue.write_text(json.dumps(document))
        self.assert_rejected_without_replacing_outputs(self.cli(), 'declared variance')

    def test_duplicate_nested_prediction_keys_rejected(self):
        raw = '{"fixture.mass":{"value":10,"value":12,"uncertainty":0,"status":"derived"}}'
        self.assert_rejected_without_replacing_outputs(self.cli(raw), "duplicate JSON key")

    def test_duplicate_catalogue_json_keys_rejected(self):
        raw = json.dumps(catalogue()).replace('"schema_version": 1', '"schema_version": 1, "schema_version": 1', 1)
        self.catalogue.write_text(raw, encoding="utf-8")
        self.assert_rejected_without_replacing_outputs(self.cli(), "duplicate JSON key")

    def test_unknown_prediction_id_rejected_without_replacing_reports(self):
        result = self.cli({"fixture.typo": prediction(10)})
        self.assert_rejected_without_replacing_outputs(result, "unknown prediction IDs")

    def test_nan_and_infinities_rejected_without_replacing_reports(self):
        for value in [float("nan"), float("inf"), -float("inf")]:
            with self.subTest(value=value):
                result = self.cli({"fixture.mass": prediction(value)})
                self.assert_rejected_without_replacing_outputs(result, "expected a finite number")

    def test_nan_catalogue_value_rejected_without_replacing_reports(self):
        document = catalogue()
        document["entries"][0]["value"] = float("nan")
        self.catalogue.write_text(json.dumps(document), encoding="utf-8")
        self.assert_rejected_without_replacing_outputs(self.cli(), "expected a finite number")

    def test_executable_prediction_source_url_rejected(self):
        result = self.cli({"fixture.mass": prediction(10, source=source(url="javascript:alert(1)"))})
        self.assert_rejected_without_replacing_outputs(result, "source URL must be http(s)")

    def test_invalid_prediction_units_rejected_without_replacing_reports(self):
        result = self.cli({"fixture.mass": prediction(10, units="MeV")})
        self.assert_rejected_without_replacing_outputs(result, "prediction units must be")

    def test_conflicting_cli_modes_rejected_without_replacing_reports(self):
        result = self.cli({"fixture.mass": prediction(10)}, extra=["--reference-only"])
        self.assert_rejected_without_replacing_outputs(result, "cannot be combined")

    def test_actual_catalogue_smoke_from_unrelated_working_directory(self):
        result = self.cli(catalogue_path=CHECKER / "catalogue")
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads((self.output / "report.json").read_text(encoding="utf-8"))
        self.assertTrue(report["catalogue"]["entries"])
        self.assertEqual(len(report["reference"]["rows"]), len(report["catalogue"]["entries"]))
        self.assertTrue(report["sources"])

    def test_joint_likelihood_is_separate_from_catalogue_chi_square(self):
        likelihood = self.root / "likelihood.json"
        likelihood.write_text(json.dumps({"schema_version": 1, "status": "evaluated",
            "likelihoods": [{"name": "synthetic.joint", "loglike": -5, "minus2_loglike": 10}],
            "joint_minus2_loglike": 10}))
        result = self.cli({"fixture.mass": prediction(14)}, extra=["--likelihood-report", str(likelihood)])
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads((self.output / "report.json").read_text())
        self.assertEqual(report["theory"]["summary"]["chi2"], 4)
        self.assertIsNone(report["reference"]["summary"]["chi2"])
        self.assertEqual(report["reference_likelihood_evaluation"]["joint_minus2_loglike"], 10)

    def test_failed_or_inconsistent_joint_likelihood_cannot_replace_reports(self):
        likelihood = self.root / "likelihood.json"
        for status, total in [("failed", 10), ("pilot_completed", 10), ("evaluated", 12)]:
            with self.subTest(status=status, total=total):
                likelihood.write_text(json.dumps({"schema_version": 1, "status": status,
                    "likelihoods": [{"name": "synthetic.joint", "loglike": -5, "minus2_loglike": 10}],
                    "joint_minus2_loglike": total}))
                result = self.cli(extra=["--likelihood-report", str(likelihood)])
                self.assert_rejected_without_replacing_outputs(result, "likelihood")

    def test_matched_joint_likelihoods_render_both_sides_without_double_counting(self):
        reference, theory = self.root / 'reference.json', self.root / 'theory.json'
        reference.write_text(json.dumps(receipt(10)))
        theory.write_text(json.dumps(receipt(16)))
        result = self.cli({'fixture.mass': prediction(14)}, extra=[
            '--likelihood-report', str(reference), '--theory-likelihood-report', str(theory)])
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads((self.output / 'report.json').read_text())
        self.assertEqual(report['likelihood_comparison']['delta_joint_minus2_loglike'], 6)
        self.assertEqual(report['theory']['summary']['chi2'], 4)
        page = (self.output / 'index.html').read_text()
        self.assertIn('Theory −2 ln L', page)
        self.assertIn('theory 16', page)
        self.assertIn('| `synthetic.joint` | evaluated | evaluated |', self.gaps.read_text())

    def test_composed_area_total_and_delta_are_exposed_by_cli(self):
        from test_composition import policy
        document=catalogue()
        document['entries'][0]['reference']=prediction(10,source=source())
        self.catalogue.write_text(json.dumps(document))
        reference,theory=self.root/'reference.json',self.root/'theory.json'
        reference.write_text(json.dumps(receipt(10)));theory.write_text(json.dumps(receipt(16)))
        policy_path=self.root/'policy.json';policy_path.write_text(json.dumps(policy(document,receipt(10))))
        result=self.cli({'fixture.mass':prediction(14)},extra=['--likelihood-report',str(reference),
            '--theory-likelihood-report',str(theory),'--composition-policy',str(policy_path)])
        self.assertEqual(result.returncode,0,result.stderr)
        report=json.loads((self.output/'report.json').read_text())
        self.assertAlmostEqual(report['reference']['summary']['selected_data_minus2_loglike'],10+math.log(8*math.pi))
        self.assertEqual(report['reference']['areas']['cosmology']['selected_data_minus2_loglike'],10)
        self.assertEqual(report['reference']['areas']['cosmology']['entries'],0)
        self.assertAlmostEqual(report['composed_likelihoods']['comparison']['delta_minus2_loglike'],10)
        page=(self.output/'index.html').read_text()
        self.assertIn('Likelihood-aware areas and total',page)
        self.assertIn('Matched total Δ (theory − reference): 10.000000',page)

    def test_stale_composition_policy_preserves_previous_reports(self):
        from test_composition import policy
        policy_path=self.root/'policy.json';policy_path.write_text(json.dumps(policy(catalogue(),receipt(10))))
        document=catalogue();document['entries'][0]['uncertainty']=3
        self.catalogue.write_text(json.dumps(document))
        self.assert_rejected_without_replacing_outputs(self.cli(extra=['--composition-policy',str(policy_path)]),'fingerprint mismatch')

    def test_unevaluated_theory_likelihood_is_a_gap(self):
        reference = self.root / 'reference.json'
        reference.write_text(json.dumps(receipt()))
        result = self.cli(extra=['--likelihood-report', str(reference)])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('| `synthetic.joint` | evaluated | open |', self.gaps.read_text())

    def test_reported_credible_interval_is_displayed_without_gaussian_pull(self):
        document = catalogue()
        document['entries'][0].update(uncertainty=None,
            reported_interval={'minimum': 8, 'maximum': 13, 'kind': '90% credible interval'})
        self.catalogue.write_text(json.dumps(document))
        result = self.cli({'fixture.mass': prediction(14)})
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads((self.output / 'report.json').read_text())
        self.assertIsNone(report['theory']['rows'][0]['pull'])
        self.assertIn('[8, 13] (90% credible interval; SD unavailable)', (self.output / 'index.html').read_text())

    def test_invalid_reported_interval_cannot_replace_report(self):
        document = catalogue()
        document['entries'][0]['reported_interval'] = {'minimum': 13, 'maximum': 8, 'kind': '90% credible interval'}
        self.catalogue.write_text(json.dumps(document))
        self.assert_rejected_without_replacing_outputs(self.cli(), 'minimum exceeds maximum')

    def test_reference_only_rejects_theory_likelihood(self):
        result = self.cli(extra=['--theory-likelihood-report', str(self.root / 'absent.json')])
        self.assert_rejected_without_replacing_outputs(result, 'cannot be combined')


if __name__ == "__main__":
    unittest.main()
