"""Exact minimum-step parallel N proof search (pure .n, zero sidecars)."""

from __future__ import annotations

from .compiler import ROOT
from .n_search import search_n


def shortest_search(
    source,
    *,
    seconds,
    modules=(),
    rules=(),
    exclude=(),
    occurrences=0,
    incumbent=None,
    max_steps=None,
    project=ROOT,
    bend=None,
    output=None,
    namespace=None,
    workers=None,
):
    del modules, rules, exclude, occurrences, incumbent
    return search_n(
        source,
        seconds=seconds,
        workers=workers,
        shortest=True,
        max_depth=max_steps if max_steps is not None else 16,
        bend=bend,
        root=project,
        output=output,
        namespace=namespace,
        verify_lean=output is not None,
    )
