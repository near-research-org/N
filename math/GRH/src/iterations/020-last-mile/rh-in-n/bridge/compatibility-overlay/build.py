#!/usr/bin/env python3
"""Build the four local compatibility adapters; do not modify upstream files."""
import hashlib, json, os, subprocess, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[5]))
from build_support import compiler_environment, source_slice, link_artifact, prune_artifact_links

B = Path(__file__).resolve().parent.parent
e = compiler_environment()
S = source_slice(e)
out = B / 'pnt-build'
upstream_build = S / '.lake/build/lib/lean'
modules = ['Zeta23/FromPNTPlus/ResidueCalcOnRectangles',
           'Zeta23/FromPNTPlus/EulerMaclaurin',
           'Zeta23/FromPNTPlus/ZetaConj', 'Zeta23/RvM/ZetaGrowth']
# Lean resolves a package-prefix directory in the first matching LEAN_PATH entry.
# Supply read-only symlinks for the unmodified members of that package.
prune_artifact_links(upstream_build / 'Zeta23', out / 'Zeta23')
for source in (upstream_build / 'Zeta23').rglob('*'):
    target = out / source.relative_to(upstream_build)
    if source.is_dir():
        target.mkdir(parents=True, exist_ok=True)
    else:
        link_artifact(source, target)
env = {**os.environ, 'LEAN_PATH': str(out) + ':' + e['LEAN_PATH']}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
records = []
for module in modules:
    # Never write through a symlink into upstream artifacts.
    for extension in ['.olean', '.ilean', '.olean.hash', '.ilean.hash', '.trace']:
        target = out / (module + extension)
        if target.is_symlink():
            target.unlink()
    cmd = [e['lean'], '-o', str(out / (module + '.olean')),
           '-i', str(out / (module + '.ilean')), module + '.lean']
    run = subprocess.run(cmd, cwd=B / 'compatibility-overlay', env=env,
                         capture_output=True, text=True)
    log = out / (module.replace('/', '_') + '.compatibility.log')
    log.write_text(run.stdout + run.stderr)
    print(module, run.returncode, flush=True)
    if run.returncode:
        raise SystemExit(run.stdout + run.stderr)
    rec = {'module': module.replace('/', '.'), 'build_exit_code': 0,
           'overlay_source': str(B / 'compatibility-overlay' / (module + '.lean')),
           'overlay_source_sha256': sha(B / 'compatibility-overlay' / (module + '.lean')),
           'upstream_source_sha256': sha(S / (module + '.lean')),
           'upstream_olean_sha256': sha(upstream_build / (module + '.olean')),
           'overlay_olean_sha256': sha(out / (module + '.olean')),
           'overlay_ilean_sha256': sha(out / (module + '.ilean'))}
    if '/FromPNTPlus/' in module:
        canonical = 'PrimeNumberTheoremAnd/' + module.split('/FromPNTPlus/')[1]
        rec['canonical_source_sha256'] = sha(S / '.lake/packages/PrimeNumberTheoremAnd' / (canonical + '.lean'))
    records.append(rec)
manifest = {'status': 'compiled', 'LEAN_PATH_prefix': str(out),
            'upstream_originals_modified': False,
            'scope': 'Canonical duplicate providers for these imported theorem branches, not API equivalence of every ZetaBounds theorem.',
            'modules': records}
(out / 'compatibility-overlay.verification.json').write_text(json.dumps(manifest, indent=2) + '\n')
