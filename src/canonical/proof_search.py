"""Optimal multi-core parallel N proof search API (pure .n, zero sidecars)."""

from __future__ import annotations

from .compiler import ROOT
from .n_search import search_n


def search(
    source,
    *,
    seconds=60,
    checkpoint=None,
    project=ROOT,
    modules=(),
    bend=None,
    output=None,
    namespace=None,
    save=False,
    workers=None,
    max_depth=16,
    verify_lean=False,
):
    del checkpoint, modules, save
    return search_n(
        source,
        seconds=seconds,
        workers=workers,
        shortest=False,
        max_depth=max_depth,
        bend=bend,
        root=project,
        output=output,
        namespace=namespace,
        verify_lean=verify_lean,
    )
