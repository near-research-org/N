"""Render a checked N application as a standalone browser document."""
from __future__ import annotations

import json
from pathlib import Path


def emit_web(model: dict) -> str:
    template = Path(__file__).with_suffix(".html").read_text(encoding="utf-8")
    # A script's raw text ends at a closing tag even when its content is JSON.
    payload = json.dumps(model, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    return template.replace("@@MODEL@@", payload, 1)
