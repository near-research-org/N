"""Compile the complete FTN declaration body and the projection derivation.
Usage: python3 verify.py --mathlib /path/to/pinned/mathlib
Imports/module export wrappers are narrowed for bounded memory; no FTN declaration
body is altered or omitted. Artifacts live under the repository's .build directory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
PIN = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
MODULES = ['NumberTheory.Chebyshev', 'NumberTheory.ArithmeticFunction.Moebius',
           'NumberTheory.DirichletCharacter.Basic', 'Algebra.Quaternion',
           'Analysis.SpecialFunctions.Complex.Log', 'Tactic.Linarith',
           'Tactic.Positivity', 'Tactic.Ring', 'Tactic.FunProp',
           'Tactic.FieldSimp', 'Tactic.Push', 'Tactic.NormNum']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mathlib', required=True, type=Path)
    args = parser.parse_args()
    lib = args.mathlib.resolve()
    rev = subprocess.check_output(['git', '-C', str(lib), 'rev-parse', 'HEAD'], text=True).strip()
    assert rev == PIN
    assert (ROOT/'lean-toolchain').read_text() == (lib/'lean-toolchain').read_text()
    lean = shutil.which('lean')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    assert (ROOT/'lean-toolchain').read_text().strip().split(':v')[-1] in version
    out = ROOT/'.build/direct-continuous-projection'
    out.mkdir(parents=True, exist_ok=True)
    paths = [out, lib/'.lake/build/lib/lean']
    for pkg in json.loads((lib/'lake-manifest.json').read_text())['packages']:
        for base in [lib/'.lake/packages'/pkg['name'], lib.parent/pkg['name']]:
            d = base/'.lake/build/lib/lean'
            if d.is_dir():
                paths.append(d)
                break
    source = (ROOT/'FTN.lean').read_text()
    assert source.startswith('import Mathlib\n')
    body = source[len('import Mathlib\n'):]
    foundation_names = re.findall(r'^theorem (\w+)', body, re.M)
    generated = ('module\n' + '\n'.join('public import Mathlib.'+m for m in MODULES) +
                 '\n@[expose] public section\n' + body + '\n' +
                 '\n'.join('#print axioms N.'+n for n in foundation_names)+'\n')
    assert body in generated
    (out/'FTN.lean').write_text(generated)
    shutil.copyfile(HERE/'ContinuousProjection.lean', out/'ContinuousProjection.lean')
    reports = {}
    for name in ['FTN', 'ContinuousProjection']:
        src = out/(name+'.lean')
        text = src.read_text()
        stripped = re.sub(r'/-.*?-/', '', text, flags=re.S)
        stripped = re.sub(r'--[^\n]*', '', stripped)
        assert not re.search(r'\b(?:sorry|admit|axiom)\b', stripped)
        expected = set(re.findall(r'^#print axioms (\S+)', text, re.M))
        prefix = 'N.' if name == 'FTN' else 'ContinuousProjection.'
        expected = {n if '.' in n else prefix+n for n in expected}
        assert {prefix+n for n in re.findall(r'^theorem (\w+)', text, re.M)} == expected
        for suffix in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']:
            src.with_suffix(suffix).unlink(missing_ok=True)
        cmd = [lean, '-j1', '-M1600', '--json', '-o', str(src.with_suffix('.olean')), str(src)]
        started = time.monotonic()
        peak = 0
        killed = False
        logpath = out/(name+'.jsonl')
        with logpath.open('w') as log:
            proc = subprocess.Popen(cmd, cwd=out,
                env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths))),
                stdout=log, stderr=subprocess.STDOUT)
            while proc.poll() is None:
                rss = subprocess.run(['ps', '-o', 'rss=', '-p', str(proc.pid)],
                    capture_output=True, text=True).stdout.strip()
                if rss:
                    peak = max(peak, int(rss))
                    if int(rss) > 1850000:
                        proc.kill()
                        killed = True
                time.sleep(.1)
            code = proc.wait()
        messages = []
        for line in logpath.read_text().splitlines():
            try:
                messages.append(json.loads(line))
            except json.JSONDecodeError:
                pass
        errors = [m for m in messages if m.get('severity') == 'error']
        audits = {}
        for m in messages:
            for declaration, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", m.get('data', '')):
                audits[declaration] = [a.strip() for a in deps.split(',') if a.strip()]
            for declaration in re.findall(r"'([^']+)' does not depend on any axioms", m.get('data', '')):
                audits[declaration] = []
        ok = (code == 0 and not errors and set(audits) == expected and
              all(set(deps) <= ALLOWED for deps in audits.values()))
        reports[name] = {'status': 'checked' if ok else 'rejected',
            'source_sha256': digest(src), 'exit_code': code, 'errors': errors,
            'axiom_audits': audits, 'peak_rss_kib_sampled': peak,
            'elapsed_seconds': round(time.monotonic()-started, 3), 'killed_by_guard': killed}
        if not ok:
            for suffix in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']:
                src.with_suffix(suffix).unlink(missing_ok=True)
            raise RuntimeError(logpath.read_text())
    result = {'status': 'checked', 'lean_version': version, 'mathlib_revision': rev,
        'ftn_source_sha256': digest(ROOT/'FTN.lean'),
        'ftn_body_sha256': hashlib.sha256(body.encode()).hexdigest(),
        'foundation_method': 'Complete unchanged FTN declaration body; narrowed imports and module/export wrapper; all theorem axioms audited',
        'new_source_sha256': digest(HERE/'ContinuousProjection.lean'),
        'rh_bound_proved': False, 'FTN_rule_changed': False, 'modules': reports}
    (HERE/'lean-results.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'theorems': {k:len(v['axiom_audits']) for k,v in reports.items()},
                      'peak_rss_kib': max(v['peak_rss_kib_sampled'] for v in reports.values())}))


if __name__ == '__main__':
    main()
