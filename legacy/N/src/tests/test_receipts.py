import copy
import json

import pytest

from n import lean, packages, registry
from n.jsonio import read, write

from conftest import adapter_description, environment_description, reports_for, write_reports


def evaluate(package, audit, replay, audit_exit=0, replay_exit=0):
    return lean.evaluate(packages.validate(package), list(packages.declarations(package)), audit, replay,
                         audit_exit, replay_exit)


def test_consistent_reports_verify(package):
    result = evaluate(package, *reports_for(package))
    assert result["complete"], result["failures"]
    assert result["declarations_checked"] == 9 and result["theorems_checked"] == 2
    assert result["axioms"] == ["ax"] and result["axiom_use"] == {"ax": 1}
    assert result["roots"] == ["useAx", "f"]


@pytest.mark.parametrize("change, failed", [
    (lambda a, r: r["theorem_axioms"][1][1].clear(), "theorem_axioms_unchanged"),
    (lambda a, r: (a["theorem_axioms"][1][1].clear(), r["theorem_axioms"][1][1].clear()),
     "theorem_axioms_match_package"),
    (lambda a, r: a["declarations"][0].__setitem__("statement_identical", False), "statements_identical"),
    (lambda a, r: a["declarations"][2].__setitem__("proof_or_value_identical", False), "values_identical"),
    (lambda a, r: a["declarations"][3].__setitem__("all_metadata_identical", False), "metadata_identical"),
    (lambda a, r: r.__setitem__("trust_level", 1), "fresh_kernel"),
    (lambda a, r: r.__setitem__("initial_declarations", 3), "fresh_kernel"),
    (lambda a, r: r.__setitem__("complete", False), "replay_complete"),
    (lambda a, r: a.__setitem__("failures", ["id"]), "audit_failures"),
    (lambda a, r: r["declarations"].pop(), "declaration_count"),
    (lambda a, r: a["declarations"][4].__setitem__("name", "h"), "declaration_order"),
    (lambda a, r: r["declarations"][4].__setitem__("unsafe", False), "safety_flags"),
    (lambda a, r: a.__setitem__("modules", ["Elsewhere"]), "modules"),
    (lambda a, r: r.__setitem__("roots", ["useAx"]), "roots"),
    (lambda a, r: r.__setitem__("axioms", []), "axiom_declarations"),
    (lambda a, r: a.__setitem__("contains_sorryAx", True), "sorry_reported"),
    (lambda a, r: r["root_axioms_official"][0][1].clear(), "root_axioms_official"),
    (lambda a, r: r.pop("root_axioms_official"), "root_axioms_official"),
    (lambda a, r: a["precomputed_axiom_differences"].append(
        {"name": "useAx", "precomputed": ["ax", "extra"], "closure": ["ax"], "precomputed_within_closure": False}),
     "precomputed_axioms_within_closure"),
    (lambda a, r: a.pop("precomputed_axiom_differences"), "precomputed_axioms_within_closure"),
])
def test_any_disagreement_fails(package, change, failed):
    audit, replay = reports_for(package)
    change(audit, replay)
    result = evaluate(package, audit, replay)
    assert not result["complete"] and not result["checks"][failed]
    assert result["declarations_checked"] is None


def test_lean_precomputed_underreports_are_reported_not_failed(package):
    audit, replay = reports_for(package)
    audit["precomputed_axiom_differences"].append(
        {"name": "useAx", "precomputed": [], "closure": ["ax"], "precomputed_within_closure": True})
    result = evaluate(package, audit, replay)
    assert result["complete"], result["failures"]
    assert result["lean_precomputed_axioms_underreported"]["first"] == ["useAx"]


def test_exit_codes_and_missing_reports_fail(package):
    audit, replay = reports_for(package)
    assert not evaluate(package, audit, replay, replay_exit=1)["checks"]["replay_exit_code"]
    result = evaluate(package, {"complete": False, "error": "boom"}, replay)
    assert not result["complete"] and "boom" in result["failures"][0]


def receipt_for(package):
    audit_run, replay_run = write_reports(package, *reports_for(package))
    receipt = lean.make_receipt(package, packages.validate(package), environment_description(),
                                adapter_description(), audit_run, replay_run, "0" * 64, 0)
    write(package / "checks" / lean.RECEIPT, receipt)
    return receipt


def test_receipt_binds_the_package(package):
    receipt = receipt_for(package)
    assert receipt["complete"] and receipt["package"]["package_sha256"] == packages.validate(package)["package_sha256"]
    manifest, verified = lean.verify_receipt(package)
    assert verified == read(package / "checks" / lean.RECEIPT)


@pytest.mark.parametrize("forge, message", [
    (lambda r: r.__setitem__("complete", False), "verdict differs"),
    (lambda r: r["checks"].__setitem__("roots", False), "verdict differs"),
    (lambda r: r["package"].__setitem__("package_sha256", "0" * 64), "another package"),
    (lambda r: r["adapter"]["sources"].__setitem__("Replay.lean", "0" * 64), "different adapter"),
    (lambda r: r["reports"].__setitem__("audit.json", "0" * 64), "changed after the check"),
    (lambda r: r["reports"].pop("replay.log"), "does not bind every report"),
    (lambda r: r["runs"]["replay"].__setitem__("exit_code", 1), "do not verify"),
])
def test_forged_receipts_are_refused(package, forge, message):
    receipt = copy.deepcopy(receipt_for(package))
    forge(receipt)
    write(package / "checks" / lean.RECEIPT, receipt)
    with pytest.raises(lean.LeanError, match=message):
        lean.verify_receipt(package)


def test_a_success_flag_cannot_stand_in_for_reports(package):
    receipt_for(package)
    audit, replay = reports_for(package)
    audit["declarations"][0]["statement_identical"] = False
    (package / "checks" / "audit.json").write_text(json.dumps(audit))
    receipt = json.loads((package / "checks" / lean.RECEIPT).read_text())
    from n.jsonio import file_digest
    receipt["reports"]["audit.json"] = file_digest(package / "checks" / "audit.json")
    write(package / "checks" / lean.RECEIPT, receipt)
    with pytest.raises(lean.LeanError, match="statements_identical"):
        lean.verify_receipt(package)


def test_registry_requires_consistency_even_when_the_producer_is_trusted(package, tmp_path):
    root = tmp_path / "registry"
    with pytest.raises(lean.LeanError, match="No receipt"):
        registry.install(package, root)
    assert registry.entries(root) == []
    receipt_for(package)
    entry = registry.install(package, root, trust_receipt=True)
    assert entry["status"] == "installed" and entry["declarations_checked"] == 9
    installed = root / entry["path"]
    assert (installed / "terms.n").stat().st_ino == (package / "terms.n").stat().st_ino
    assert entry["trust"]["kind"] == "explicit-producer-trust"
    assert registry.install(package, root, trust_receipt=True)["status"] == "already installed"
    [listed] = registry.entries(root, verify=True)
    assert listed["verified_now"] and listed["package_sha256"] == entry["package_sha256"]
    newer = receipt_for(package)
    write(package / "checks" / lean.RECEIPT, {**newer, "finished": "2099-01-01T00:00:00Z"})
    assert registry.install(package, root, trust_receipt=True)["status"] == "reinstalled with a newer receipt"
    [listed] = registry.entries(root, verify=True)
    assert listed["verified_now"]
    (installed / "checks" / "audit.log").write_text("changed\n")
    [listed] = registry.entries(root, verify=True)
    assert not listed["verified_now"]
