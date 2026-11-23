"""Recompile this recovered frontier against its pinned existing dependencies.

The compatibility-overlay/build.py script in the bridge restores its local
shared-declaration adapters if needed. Run this verifier with python3 -B.
Add --fresh to replay the new Gaussian endpoint in a fresh
Lean kernel too. This is not a claim to rebuild Mathlib or every upstream source.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from build_support import compiler_environment
BRIDGE = HERE.parent / '020-last-mile/rh-in-n/bridge'
MODULES = [
    'PhaseRecurrence', 'WeilZeroSideProved', 'GaussianMaximizer',
    'GaussianConverse', 'WeilZeroSide', 'NWeilBridge', 'KadiriFilter',
    'KadiriStepII', 'KadiriEdges', 'KadiriAssembly',
    'GaussianFourier', 'GaussianPrimeFormula', 'GaussianPrimeStructure',
]
ROOTS = [
    'WeilZetaProved.summable_zeroSide',
    'WeilZetaProved.zeroSide_nonneg_of_RH',
    'GaussianConverse.RH_iff_zeroSide_nonneg',
    'WeilZeta.RH_iff_zeroSide_nonneg',
    'NWeilBridge.square_eq_primeQuadratic',
    'Kadiri.kadiri_thm_3_1_q1_proved',
    'GaussianPrimeFormula.zeroSide_eq_primeSide',
    'GaussianPrimeFormula.RH_iff_primeSide_nonneg',
    'GaussianPrimeStructure.primeSide_eq_realPrimeSide',
    'GaussianPrimeStructure.RH_iff_realPrimeSide_nonneg',
]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true')
    parser.add_argument('--audit-only', action='store_true',
                        help='Check current compiled roots without repeating source builds.')
    args = parser.parse_args()
    cfg = compiler_environment()
    build = BRIDGE / 'pnt-build'
    build.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(build) + ':' + cfg['LEAN_PATH'],
               PATH=str(Path(cfg['lean']).parent) + os.pathsep + os.environ.get('PATH', ''),
               LEAN_NUM_THREADS='1')
    records = []

    def run(label, command, input_text=None):
        started = time.monotonic()
        result = subprocess.run(command, cwd=BRIDGE, env=env, input=input_text,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = build / ('recovery-' + label + '.log')
        log.write_text(result.stdout)
        record = {'label': label, 'command': command, 'exit_code': result.returncode,
                  'seconds': round(time.monotonic() - started, 3), 'log': str(log)}
        records.append(record)
        if result.returncode:
            raise RuntimeError(f'{label} failed; see {log}')
        if 'sorryAx' in result.stdout or 'declaration uses `sorry`' in result.stdout:
            raise RuntimeError(f'{label} contains an unfinished proof; see {log}')
        print(label + ': PASS', flush=True)
        return result.stdout

    status = 'failed'
    try:
        if not args.audit_only:
            for module in MODULES:
                source = BRIDGE / (module + '.lean')
                run(module, [cfg['lean'], '-o', str(build / (module + '.olean')),
                             '-i', str(build / (module + '.ilean')), source.name])
                records[-1]['source_sha256'] = sha(source)
        audit = '\n'.join('import ' + m for m in MODULES)
        audit += '\n' + '\n'.join('#print axioms ' + r for r in ROOTS) + '\n'
        result = run('axioms', [cfg['lean'], '--stdin'], audit)
        audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result)
        if {name for name, _ in audits} != set(ROOTS):
            raise RuntimeError('The endpoint audit did not report exactly the requested roots')
        for name, axioms in audits:
            used = {s.strip() for s in axioms.split(',') if s.strip()}
            if not used <= ALLOWED:
                raise RuntimeError(f'{name} uses unexpected axioms: {used - ALLOWED}')
        records[-1]['audited_roots'] = ROOTS
        if args.fresh:
            checker = str(Path(cfg['lean']).with_name('leanchecker'))
            run('GaussianConverse-fresh', [checker, '--fresh', 'GaussianConverse'])
        status = 'passed'
    finally:
        (HERE / 'verification.json').write_text(json.dumps({
            'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'status': status, 'rh_proved': False,
            'scope': 'Recovered sources and Gaussian RH equivalence; unconditional positivity remains open.',
            'lean': cfg['lean'], 'dependency_environment': cfg['environment_source'],
            'resolved_LEAN_PATH': cfg['LEAN_PATH'],
            'source_builds_this_run': not args.audit_only,
            'source_sha256': {m: sha(BRIDGE / (m + '.lean')) for m in MODULES},
            'compatibility_overlay': str(BRIDGE / 'compatibility-overlay'),
            'fresh_replay_requested': args.fresh, 'checks': records,
        }, indent=2) + '\n')

if __name__ == '__main__':
    main()
