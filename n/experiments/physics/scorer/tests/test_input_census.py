"""Input disclosure is not evidence of independent parameter dimension."""
import copy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from input_census import build_input_census
from scoring import load_catalogue, score


def pred(status="derived", **extra):
    return {"status": status, "value": 1, "uncertainty": 0, "note": "Fixture", **extra}


def entries(*ids):
    return [{"id": ident, "reference": pred("open")} for ident in ids]


class InputCensusTests(unittest.TestCase):
    def codes(self, result):
        return {warning["code"] for warning in result["warnings"]}

    def test_shared_dependencies_and_input_fallback_match_scalar_contract(self):
        result = build_input_census(entries("a", "b", "c", "d"), {
            "a": pred("input", input_ids=["em.alpha_zero"]),
            "b": pred(input_ids=["em.alpha_zero", "mystery"]),
            "c": pred("input"),
            "d": pred("open", input_ids=["must_not_count"]),
        })
        self.assertEqual(result["catalogue_input_ids"], ["c", "em.alpha_zero", "mystery"])
        self.assertEqual(result["input_row_count"], 2)
        self.assertEqual(result["category_counts"]["fundamental"], 1)
        self.assertEqual(result["category_counts"]["unclassified"], 2)
        self.assertEqual(result["open_or_missing_prediction_count"], 1)
        self.assertFalse(result["complete"])
        self.assertIsNone(result["independent_parameter_count"])

    def test_missing_declarations_do_not_mean_zero_input_theory(self):
        result = build_input_census(entries("unspecified", "explicit", "missing"), {
            "unspecified": pred(), "explicit": pred(input_ids=[]),
        })
        warning = next(x for x in result["warnings"] if x["code"] == "missing_dependency_declarations")
        self.assertEqual(warning["ids"], ["unspecified"])
        self.assertEqual(result["catalogue_declared_input_count"], 0)
        self.assertFalse(result["complete"])
        self.assertEqual(result["open_or_missing_prediction_count"], 1)

    def test_exact_map_does_not_guess_from_prefix(self):
        result = build_input_census(entries("a"), {"a": pred(input_ids=["particle.new.mass", "ckm.proposed", "cosmology.unknown"])})
        self.assertEqual(result["category_counts"]["unclassified"], 3)
        self.assertIn("unclassified_inputs", self.codes(result))

    def test_explicit_metadata_can_classify_theory_specific_input(self):
        result = build_input_census(entries("a"), {
            "predictions": {"a": pred(input_ids=["scale", "weak.fermi_constant"])},
            "input_metadata": {
                "scale": {"category": "fundamental", "note": "Declared candidate-theory length scale."},
                "weak.fermi_constant": {"category": "calibration", "note": "This candidate uses it as a calibration."},
                "unused": {"category": "nuisance", "note": "Metadata does not declare an input."},
            },
        })
        self.assertEqual(result["category_counts"], {"fundamental": 1, "calibration": 1, "nuisance": 0, "unclassified": 0})
        self.assertTrue(all(x["classification_basis"] == "prediction_metadata" for x in result["inputs"]))
        self.assertIn("unused_classification_metadata", self.codes(result))

    def test_known_dependency_overlap_warns_without_subtracting_labels(self):
        result = build_input_census(entries("a"), {"a": pred(input_ids=["weak.fermi_constant", "particle.muon.lifetime"])})
        self.assertEqual(result["catalogue_declared_input_count"], 2)
        self.assertEqual(result["category_counts"]["fundamental"], 1)
        self.assertEqual(result["category_counts"]["calibration"], 1)
        self.assertIn("fermi_constant_muon_lifetime", self.codes(result))
        self.assertIsNone(result["independent_parameter_count"])

    def test_reference_metadata_classifies_inputs_and_preserves_notes_and_omissions(self):
        catalogue = entries("a", "b")
        for e in catalogue:
            e["reference"] = pred(input_ids=["nuclear.fitted_contact"], input_metadata={
                "nuclear.fitted_contact": {"category": "calibration", "note": "Source for " + e["id"]}},
                input_inventory_complete=False, input_inventory_omissions=["Unlisted form-factor coefficients"])
        result = build_input_census(catalogue)
        self.assertEqual(result["category_counts"]["calibration"], 1)
        self.assertEqual(result["inputs"][0]["classification_basis"], "prediction_metadata")
        declarations = result["inputs"][0]["classification_declarations"]
        self.assertEqual([item["note"] for item in declarations], ["Source for a", "Source for b"])
        self.assertEqual([item["entry_id"] for item in declarations], ["a", "b"])
        self.assertEqual(result["inventory_disclosures"][0]["omissions"], ["Unlisted form-factor coefficients"])
        self.assertFalse(result["complete"])

    def test_conflicting_explicit_categories_are_rejected_in_rows_and_envelope(self):
        records = {"a": pred(input_ids=["shared"], input_metadata={"shared": {"category": "calibration", "note": "First use"}}),
                   "b": pred(input_ids=["shared"], input_metadata={"shared": {"category": "fundamental", "note": "Conflicting use"}})}
        with self.assertRaisesRegex(ValueError, "conflicting categories for shared"):
            build_input_census(entries("a", "b"), records)
        with self.assertRaisesRegex(ValueError, "conflicting categories for shared"):
            build_input_census(entries("a"), {"predictions": {"a": records["a"]},
                "input_metadata": {"shared": {"category": "nuisance", "note": "Conflicting envelope"}}})

    def test_joint_likelihood_nuisance_and_alternative_coordinate_are_disclosed(self):
        result = build_input_census(entries("a"), {"a": pred(input_ids=["cosmology.A_s", "cosmology.theta_mc_100"])},
                                    {"versions": {"cobaya": "3.6.2"}, "point": {"As": 2.1e-9, "A_planck": 1, "H0": 67.36}})
        self.assertEqual(result["catalogue_declared_input_count"], 2)
        self.assertEqual(result["declared_inventory_count"], 4)
        amplitude = next(x for x in result["inputs"] if x["id"] == "cosmology.A_s")
        self.assertEqual(len(amplitude["uses"]), 2)
        self.assertEqual(result["category_counts"]["nuisance"], 1)
        self.assertIn("hubble_acoustic_parameterization", self.codes(result))
        self.assertIn("likelihood_point_only", self.codes(result))

    def test_unknown_likelihood_engine_does_not_claim_cobaya_aliases(self):
        result = build_input_census([], {}, {"point": {"A_planck": 1}})
        self.assertEqual(result["inputs"][0]["id"], "likelihood.point.A_planck")
        self.assertEqual(result["inputs"][0]["category"], "unclassified")

    def test_unknown_cobaya_parameter_stays_unclassified(self):
        result = build_input_census([], {}, {"versions": {"cobaya": "3.6.2"}, "point": {"custom": 1}})
        self.assertEqual(result["category_counts"]["unclassified"], 1)

    def test_nuisance_bundles_are_labels_not_parameter_counts(self):
        result = build_input_census(entries("a", "b"), {
            "a": pred(input_ids=[], nuisance_inputs=["Several reaction rates and correlations"]),
            "b": pred(input_ids=[], nuisance_inputs=["Several reaction rates and correlations"]),
        })
        self.assertEqual(result["nuisance_label_count"], 1)
        self.assertEqual(result["nuisance_declarations"][0]["entry_ids"], ["a", "b"])
        self.assertEqual(result["declared_inventory_count"], 0)
        self.assertIn("unresolved_nuisance_labels", self.codes(result))
        self.assertIsNone(result["independent_parameter_count"])

    def test_reference_mode_is_json_serializable_and_does_not_mutate_inputs(self):
        catalogue = {"entries": [{"id": "x", "reference": pred("input", input_ids=["em.alpha_zero"])}]}
        before = copy.deepcopy(catalogue)
        result = build_input_census(catalogue)
        self.assertEqual(result["catalogue_input_ids"], ["em.alpha_zero"])
        self.assertEqual(catalogue, before)
        json.dumps(result, allow_nan=False)

    def test_real_reference_count_agrees_with_scorer(self):
        catalogue = load_catalogue(Path(__file__).resolve().parents[1] / "catalogue")
        predictions = {entry["id"]: entry["reference"] for entry in catalogue["entries"]}
        result = build_input_census(catalogue)
        scalar = score(catalogue, predictions)["summary"]
        self.assertEqual(result["catalogue_declared_input_count"], scalar["input_count"])
        self.assertEqual(result["catalogue_input_ids"], scalar["input_ids"])
        self.assertEqual(result["input_row_count"], scalar["input_entries"])
        self.assertIn("fermi_constant_muon_lifetime", self.codes(result))
        for entry in catalogue["entries"]:
            if entry["reference"]["status"] == "open":
                continue
            for ident, info in entry["reference"].get("input_metadata", {}).items():
                if ident in entry["reference"].get("input_ids", []):
                    inventoried = next(item for item in result["inputs"] if item["id"] == ident)
                    self.assertEqual(inventoried["category"], info["category"])
                    self.assertEqual(inventoried["classification_basis"], "prediction_metadata")

    def test_invalid_metadata_is_rejected(self):
        with self.assertRaises(ValueError):
            build_input_census(entries("a"), {"predictions": {"a": pred()}, "input_metadata": {"x": {"category": "independent", "note": "Unsupported claim"}}})
        with self.assertRaises(ValueError):
            build_input_census(entries("a"), {"a": pred(input_ids="wrong")})
        with self.assertRaises(ValueError):
            build_input_census(entries("a"), {"unknown": pred()})

    def test_coefficient_bundle_counts_once_and_unknown_label_stays_unknown(self):
        records = {
            "a": pred(input_ids=["force.contacts", "em.alpha_zero", "unresolved.input"],
                      input_metadata={"force.contacts": {"category": "calibration",
                          "note": "The source supplies forty fitted contact coefficients.",
                          "source_parameter_count": 40}}),
            "b": pred(input_ids=["force.contacts"], input_metadata={
                "force.contacts": {"category": "calibration", "note": "The same forty coefficients are reused.",
                                   "source_parameter_count": 40}}),
        }
        result = build_input_census(entries("a", "b"), records)
        inputs = {item["id"]: item for item in result["inputs"]}
        self.assertEqual(result["catalogue_declared_input_count"], 3)
        self.assertEqual(inputs["force.contacts"]["source_parameter_count"], 40)
        self.assertEqual(inputs["force.contacts"]["parameter_count_basis"], "prediction_metadata")
        self.assertEqual(inputs["em.alpha_zero"]["source_parameter_count"], 1)
        self.assertEqual(inputs["em.alpha_zero"]["parameter_count_basis"], "explicit_canonical_map")
        self.assertIsNone(inputs["unresolved.input"]["source_parameter_count"])
        self.assertEqual(inputs["unresolved.input"]["parameter_count_basis"], "unknown")
        tally = result["source_parameter_tally"]
        self.assertEqual(tally["known_declared_coefficients"], 41)
        self.assertEqual(set(tally["known_count_input_ids"]), {"em.alpha_zero", "force.contacts"})
        self.assertEqual(tally["unknown_count_input_ids"], ["unresolved.input"])
        self.assertFalse(tally["all_listed_ids_have_counts"])
        self.assertFalse(tally["complete"])
        self.assertIsNone(tally["independent_parameter_count"])

    def test_explicit_coefficient_count_overrides_canonical_but_not_independence(self):
        result = build_input_census(entries("a"), {"a": pred(input_ids=["em.alpha_zero"],
            input_metadata={"em.alpha_zero": {"category": "calibration",
                "note": "This supplied calibration representation has two fitted source coefficients.",
                "source_parameter_count": 2}})})
        self.assertEqual(result["inputs"][0]["source_parameter_count"], 2)
        self.assertEqual(result["inputs"][0]["parameter_count_basis"], "prediction_metadata")
        tally = result["source_parameter_tally"]
        self.assertEqual(tally["known_declared_coefficients"], 2)
        self.assertTrue(tally["all_listed_ids_have_counts"])
        self.assertEqual(tally["unknown_count_input_ids"], [])
        self.assertFalse(tally["complete"])
        self.assertIsNone(tally["independent_parameter_count"])

    def test_conflicting_explicit_coefficient_counts_are_rejected(self):
        first = {"category": "calibration", "note": "First declared bundle", "source_parameter_count": 3}
        second = {"category": "calibration", "note": "Conflicting bundle dimension", "source_parameter_count": 4}
        records = {"a": pred(input_ids=["bundle"], input_metadata={"bundle": first}),
                   "b": pred(input_ids=["bundle"], input_metadata={"bundle": second})}
        with self.assertRaises(ValueError):
            build_input_census(entries("a", "b"), records)
        with self.assertRaises(ValueError):
            build_input_census(entries("a"), {"predictions": {"a": records["a"]},
                "input_metadata": {"bundle": second}})

    def test_source_coefficient_count_requires_positive_integer_not_boolean(self):
        for invalid in (True, False, 0, -1, 1.5, "40", None):
            with self.subTest(count=invalid), self.assertRaises(ValueError):
                build_input_census(entries("a"), {"a": pred(input_ids=["bundle"], input_metadata={
                    "bundle": {"category": "calibration", "note": "Invalid dimension",
                               "source_parameter_count": invalid}})})

    def test_coefficient_source_and_count_provenance_are_preserved_by_copy(self):
        source = {"citation": "Synthetic coefficient source", "year": 2026,
                  "url": "https://example.org/coefficients", "locator": "Table 4"}
        catalogue = [{"id": "a", "reference": pred(input_ids=["bundle"], input_metadata={
            "bundle": {"category": "calibration", "note": "Published source coefficients",
                       "source_parameter_count": 40, "source": source}})}]
        before = copy.deepcopy(catalogue)
        result = build_input_census(catalogue)
        declaration = result["inputs"][0]["classification_declarations"][0]
        self.assertEqual(declaration["source"], source)
        self.assertEqual(declaration["source_parameter_count"], 40)
        self.assertEqual(declaration["entry_id"], "a")
        declaration["source"]["citation"] = "Mutated report copy"
        self.assertEqual(catalogue, before)

    def test_coefficient_source_requires_normal_source_metadata(self):
        for source in ({"citation": "Missing URL", "year": 2026},
                       {"citation": "Invalid year", "year": True, "url": "https://example.org/source"},
                       {"citation": "Invalid URL", "year": 2026, "url": "data:text/plain,source"}):
            with self.subTest(source=source), self.assertRaises(ValueError):
                build_input_census(entries("a"), {"a": pred(input_ids=["bundle"], input_metadata={
                    "bundle": {"category": "calibration", "note": "Malformed source",
                               "source_parameter_count": 40, "source": source}})})

    def test_available_fixed_likelihood_inputs_are_counted_and_values_preserved(self):
        receipt = {"versions": {"cobaya": "3.6.2"}, "point": {"As": 2.1e-9},
                   "parameter_inventory": {"fixed": {
                       "mnu": {"value": 0.06}, "omk": {"value": 0},
                       "custom_scalar": {"value": 3.046},
                       "custom_expression": {"value": {"unavailable": "Unevaluated function"}},
                   }}}
        before = copy.deepcopy(receipt)
        result = build_input_census([], {}, receipt)
        inputs = {item["id"]: item for item in result["inputs"]}
        parameters = {item["name"]: item for item in result["likelihood_parameters"]}
        self.assertEqual(result["catalogue_declared_input_count"], 0)
        self.assertEqual(result["declared_inventory_count"], 5)
        self.assertEqual(parameters["As"]["kind"], "sampled_point")
        self.assertEqual(parameters["As"]["value"], 2.1e-9)
        for name, ident, value in (("mnu", "cosmology.neutrino_mass_sum", 0.06), ("omk", "cosmology.omega_k", 0)):
            self.assertEqual(parameters[name], {"name": name, "id": ident, "kind": "fixed", "value": value})
            self.assertEqual(inputs[ident]["category"], "fundamental")
            self.assertEqual(inputs[ident]["source_parameter_count"], 1)
        scalar = inputs[parameters["custom_scalar"]["id"]]
        self.assertEqual(scalar["category"], "unclassified")
        self.assertEqual(scalar["source_parameter_count"], 1)
        self.assertEqual(scalar["parameter_count_basis"], "reported_scalar_coordinate")
        expression = inputs[parameters["custom_expression"]["id"]]
        self.assertIsNone(expression["source_parameter_count"])
        self.assertEqual(expression["parameter_count_basis"], "unknown")
        self.assertEqual(parameters["custom_expression"]["value"], {"unavailable": "Unevaluated function"})
        tally = result["source_parameter_tally"]
        self.assertEqual(tally["known_declared_coefficients"], 4)
        self.assertEqual(tally["unknown_count_input_ids"], [parameters["custom_expression"]["id"]])
        self.assertIn("likelihood_inventory_incomplete", self.codes(result))
        self.assertNotIn("likelihood_point_only", self.codes(result))
        self.assertEqual(receipt, before)

    def test_likelihood_parameter_cannot_be_both_sampled_and_fixed(self):
        with self.assertRaises(ValueError):
            build_input_census([], {}, {"versions": {"cobaya": "3.6.2"}, "point": {"H0": 70},
                "parameter_inventory": {"fixed": {"H0": {"value": 67.36}}}})


if __name__ == "__main__":
    unittest.main()
