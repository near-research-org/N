"""Resolve the preserved Lean dependency environment for the current RH layout."""
import json
import os
from pathlib import Path
import shutil

RH_ROOT = Path(__file__).resolve().parent
ENVIRONMENT_FILE = RH_ROOT / 'provenance/original-compiler-env.json'
FOUNDATION_BUILD = RH_ROOT / 'foundations/.build'


def compiler_environment():
    """Select a restored environment explicitly, or retain the historical fallback."""
    manifest = os.environ.get('N1_LEAN_ENV')
    selected_slice = os.environ.get('N1_LEAN_SLICE')
    historical = not manifest and not selected_slice
    if manifest or historical:
        source = Path(manifest).expanduser().resolve() if manifest else ENVIRONMENT_FILE
        cfg = json.loads(source.read_text())
        if not isinstance(cfg, dict) or not isinstance(cfg.get('LEAN_PATH'), str):
            raise ValueError(f'Expected an environment object with a LEAN_PATH string: {source}')
        paths = [p for p in cfg['LEAN_PATH'].split(os.pathsep) if p]
        provenance = str(source)
    else:
        root = Path(selected_slice).expanduser().resolve()
        if not root.is_dir():
            raise ValueError(f'N1_LEAN_SLICE does not exist: {root}')
        paths = [str(p) for p in [root / '.lake/build/lib/lean',
                 *sorted((root / '.lake/packages').glob('*/.lake/build/lib/lean'))] if p.is_dir()]
        cfg = {}
        provenance = f'N1_LEAN_SLICE={root}'

    roots = [Path(p).expanduser().resolve() for p in
             (selected_slice, cfg.get('slice'), cfg.get('lake_workspace')) if p]
    if len(set(roots)) > 1:
        raise ValueError('Conflicting N1_LEAN_SLICE and environment slice/lake_workspace roots')
    root = roots[0] if roots else None
    if historical:
        # The historical first entry is the former FTM output; the last is the slice library.
        if paths and Path(paths[-1]).parts[-4:] == ('.lake', 'build', 'lib', 'lean'):
            root = Path(paths[-1]).parents[3]
        paths = paths[1:]
    lean = os.environ.get('N_LEAN') or cfg.get('lean') or shutil.which('lean')
    if not isinstance(lean, str) or not lean:
        raise ValueError('Set N_LEAN or supply an environment containing the Lean executable')
    lean = str(Path(shutil.which(lean) or lean).expanduser().resolve())
    return {**cfg, 'lean': lean, 'slice': str(root) if root else None,
            'environment_source': provenance,
            'LEAN_PATH': os.pathsep.join(dict.fromkeys([str(FOUNDATION_BUILD), *paths]))}


def source_slice(environment):
    root = environment.get('slice')
    if not root:
        raise ValueError('This builder needs N1_LEAN_SLICE or a slice/lake_workspace in N1_LEAN_ENV')
    root = Path(root)
    if not root.is_dir():
        raise ValueError(f'Lean source workspace does not exist: {root}')
    return root


def link_artifact(source, target):
    if target.is_symlink():
        target.unlink()
    if not target.exists():
        target.symlink_to(source)


def prune_artifact_links(source, target):
    for artifact in target.rglob('*'):
        if artifact.is_symlink() and not (source / artifact.relative_to(target)).exists():
            artifact.unlink()
