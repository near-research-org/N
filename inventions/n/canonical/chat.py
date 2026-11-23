"""Copyable chat notation for Bend's parsed, unexpanded N source."""

import json
from pathlib import Path
import subprocess
import tempfile

from .compiler import CompileError, CompilerUnavailable, ROOT
from .packages import Import, frontend_binary

_SUPER = str.maketrans(
    "ABDEGHIJKLMNOPRTUVWabcdefghijklmnopqrstuvwxyz0123456789βγδθφχ",
    "ᴬᴮᴰᴱᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾᴿᵀᵁⱽᵂᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖ𐞥ʳˢᵗᵘᵛʷˣʸᶻ⁰¹²³⁴⁵⁶⁷⁸⁹ᵝᵞᵟᶿᵠᵡ",
)
_SUB = str.maketrans(
    "aehijklmnoprstuvx0123456789βγρφχ",
    "ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ₀₁₂₃₄₅₆₇₈₉ᵦᵧᵨᵩᵪ",
)


def term_text(term):
    amount = term["amount"]
    if term.get("unit") == "τ":
        amount = f"({amount}·τ)"
    forward = term["direction"] == 1
    alphabet = _SUPER if forward else _SUB
    if all(ord(letter) in alphabet for letter in amount):
        script = amount.translate(alphabet)
    else:
        script = ("^{" if forward else "_{") + amount + "}"
    return term["base"] + script


def scope_text(statements, open_goal):
    goal = next((s for s in reversed(statements) if s.get("rhs")), None) if open_goal else None
    lines = []
    for statement in statements:
        left = " ".join(map(term_text, statement["lhs"]))
        if statement.get("rhs"):
            right = " ".join(map(term_text, statement["rhs"]))
            left += (" ≅? " if statement is goal else " ≅ ") + right
        lines.append(left)
    return "\n".join(lines)


def render_file(source, *, bend=None, root=ROOT):
    """Render the imports and statements the author wrote, in their original order."""
    with tempfile.TemporaryDirectory(prefix="n-chat-") as temp:
        output = Path(temp) / "source.json"
        try:
            result = subprocess.run(
                [frontend_binary(root, bend, "ChatDisplay.bend"), Path(source).resolve(strict=True), output],
                capture_output=True, text=True, timeout=120,
            )
        except subprocess.TimeoutExpired as exc:
            raise CompilerUnavailable("Bend timed out while reading the N module.") from exc
        if result.returncode:
            raise CompileError(result.stderr.strip() or result.stdout.strip())
        imports = [Import(*row.split("\t")).line() for row in
                   Path(str(output) + ".imports").read_text(encoding="utf-8").splitlines()]
        document = json.loads(output.read_text(encoding="utf-8"))
    goals = document.get("goal_scopes", [])
    scopes = [scope_text(scope["statements"], goals == "all" or index in goals)
              for index, scope in enumerate(document["scopes"], 1)]
    return "\n".join([*imports, "\n\n".join(scopes)]) + "\n"
