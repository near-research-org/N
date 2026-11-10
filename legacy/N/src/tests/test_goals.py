"""`n goals`: positions, the `sorry` scanner, goal parsing, and (with N_LEAN) Lean's server."""
import json

import pytest
from typer.testing import CliRunner

from n import goals, lean
from n.cli import app
from n.jsonio import write

from conftest import lean_executable

LEAN = lean_executable()
SOURCE = """theorem t1 (a b : Nat) (h : a ≤ b) : a < b + 1 := by
  sorry

-- a comment with sorry in it, and /- a block with sorry -/
/- nested /- sorry -/ sorry -/
theorem t2 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · sorry

def s := "sorry"
theorem t3 (h_sorry : True) : True := h_sorry
example : 2 + 2 = 4 := sorry
"""


def test_sorries_skip_comments_strings_and_identifiers():
    assert [(line, column) for line, column, _ in goals.sorries(SOURCE)] == [(2, 2), (9, 4), (13, 23)]


def test_positions_follow_lean_and_convert_to_utf16():
    lines = ["  𝒩 a := sorry"]  # 𝒩 is outside the BMP: two UTF-16 code units
    assert goals.lsp_position(lines, 1, 10) == {"line": 0, "character": 11}
    assert goals.lean_position(lines, {"line": 0, "character": 11}) == (1, 10)
    assert goals.parse_position("12:3") == (12, 3) and goals.parse_position("7") == (7, None)
    with pytest.raises(ValueError):
        goals.parse_position("a:b")
    with pytest.raises(ValueError):
        goals.lsp_position(lines, 2, 0)


def test_split_goal():
    split = goals.split_goal("case right\np q : Prop\nh : ∀ x,\n  x = x\n⊢ q ∧\n  p")
    assert split == {"case": "right", "hypotheses": ["p q : Prop", "h : ∀ x,\n  x = x"], "target": "q ∧\n  p"}


@pytest.fixture(scope="module")
def environment(tmp_path_factory):
    path = tmp_path_factory.mktemp("environment") / "environment.json"
    write(path, lean.environment_record(LEAN, []))
    return path


def cli(*arguments):
    result = CliRunner().invoke(app, [str(argument) for argument in arguments])
    return result.exit_code, result.stdout


@pytest.mark.skipif(LEAN is None, reason="set N_LEAN to a Lean 4.34.1 executable")
def test_goals_at_every_sorry_and_at_a_position(environment, tmp_path):
    path = tmp_path / "Holes.lean"
    path.write_text(SOURCE)
    code, output = cli("goals", "sorries", path, "-e", environment, "--memory-mb", 4096, "--threads", 1)
    assert code == 0, output
    report = json.loads(output)
    assert report["errors"] == 0 and report["sorries"] == 3 and not report["complete"]
    first, second, third = report["goals"]
    assert first["mode"] == "tactic" and first["goals"][0]["target"] == "a < b + 1"
    assert first["goals"][0]["hypotheses"] == ["a b : Nat", "h : a ≤ b"]
    assert second["goals"][0]["case"] == "right" and second["goals"][0]["target"] == "q"
    assert third["mode"] == "term" and third["term_goal"]["target"] == "2 + 2 = 4"
    assert sum(d["message"] == "declaration uses `sorry`" for d in report["diagnostics"]) == 3
    code, output = cli("goals", "at", path, "8:2", "7", "-e", environment, "--memory-mb", 4096, "--threads", 1)
    assert code == 0, output
    at = json.loads(output)["goals"]
    assert at[0]["line"] == 8 and at[0]["goals"][0]["case"] == "left"
    assert at[1]["column"] == 2 and at[1]["goals"][0]["target"] == "p ∧ q"


@pytest.mark.skipif(LEAN is None, reason="set N_LEAN to a Lean 4.34.1 executable")
def test_errors_are_reported_with_lean_positions(environment, tmp_path):
    path = tmp_path / "Broken.lean"
    path.write_text("theorem bad : 1 = 2 := by\n  decide\n")
    code, output = cli("goals", "sorries", path, "-e", environment, "--memory-mb", 4096, "--threads", 1)
    report = json.loads(output)
    assert code == 0 and report["errors"] == 1 and report["sorries"] == 0 and not report["complete"]
    [error] = [d for d in report["diagnostics"] if d["severity"] == "error"]
    assert (error["line"], error["column"]) == (2, 2) and "decide" in error["message"]
