"""End-to-end tests against a short-lived Studio server and the real n-dev toolchain."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import signal
import subprocess
import sys
import unittest
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from uuid import uuid4

STUDIO = Path(__file__).resolve().parents[1]
ROOT = STUDIO.parent
TEMP = ROOT / 'Flake/Lean/.lake/studio-scratch'
HELLO = 'Experimental/Hello.lean'
TRIG = 'Langlands/Trigonometry.lean'
EXPECTED = [
    HELLO, 'Experimental/UNSAT.lean',
    'Langlands/Tensors.lean', 'Langlands/Lattice.lean', 'Langlands/Calculus.lean',
    TRIG, 'Langlands/Primes.lean', 'Langlands/Lagrangian.lean',
    'StandardModel/Constants.lean', 'StandardModel/Higgs.lean', 'StandardModel/Photon.lean',
    'ComputerScience/IO.lean', 'ComputerScience/Process.lean', 'ComputerScience/QByte.lean',
    'ComputerScience/String/ASCII.lean', 'N/Primes.lean',
]


def snapshot():
    result = {}
    for path in ROOT.rglob('*'):
        if STUDIO in path.parents or TEMP in path.parents or not path.is_file():
            continue
        stat = path.stat()
        result[path] = stat.st_size, stat.st_mtime_ns, stat.st_ino
    return result


class StudioTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.before = snapshot()
        cls.server = subprocess.Popen([sys.executable, '-B', str(STUDIO / 'server.py'),
                                       '--host', '127.0.0.1', '--port', '0'],
                                      stdout=subprocess.PIPE, text=True, shell=False)
        cls.addClassCleanup(cls.stop)
        cls.url = cls.server.stdout.readline().strip().split()[-1]
        assert cls.url.startswith('http://127.0.0.1:')

    @classmethod
    def stop(cls):
        if cls.server.poll() is None:
            cls.server.send_signal(signal.SIGINT)
            try:
                cls.server.wait(timeout=10)
            except subprocess.TimeoutExpired:
                cls.server.kill()
                cls.server.wait()
                raise
        cls.server.stdout.close()
        assert cls.server.returncode == 0
        after = snapshot()
        assert after == cls.before, set(after.items()) ^ set(cls.before.items())
        assert not TEMP.exists() or not list(TEMP.iterdir())
        remote = subprocess.run(['docker', 'exec', '-w', '/workspace/N/Flake/Lean', 'n-dev',
                                 'env', '-u', 'GIT_DIR', '-u', 'GIT_WORK_TREE', 'ls', '-A',
                                 '.lake/studio-scratch'], capture_output=True, text=True,
                                timeout=5, check=True, shell=False)
        assert not remote.stdout, remote.stdout

    def request(self, route, data=None, status=200, **headers):
        payload = json.dumps(data).encode() if data is not None else None
        req = Request(self.url + route, payload, {'Content-Type': 'application/json', **headers})
        try:
            response = urlopen(req, timeout=90)
        except HTTPError as exc:
            response = exc
        with response:
            body = response.read()
            self.assertEqual(response.status, status, body[:600])
            return json.loads(body) if response.headers.get_content_type() == 'application/json' else body

    def file(self, path, status=200):
        return self.request('/api/file?' + urlencode({'path': path}), status=status)

    def test_health_and_assets(self):
        health = self.request('/api/health')
        self.assertTrue(health['ok'], health)
        self.assertEqual(health['container'], 'n-dev')
        self.assertIn('Lean', health['leanToolchain'])
        self.assertIn(b'N Studio', self.request('/'))
        for asset in ['app.js', 'language.js', 'visual.js', 'style.css']:
            self.assertTrue(self.request('/' + asset))

    def test_files_and_jail(self):
        files = self.request('/api/files')
        self.assertEqual([f['path'] for f in files if f['group'] != 'Scratch'], EXPECTED)
        for path in EXPECTED:
            self.assertEqual(self.file(path), dict(path=path, content=(ROOT / path).read_text(),
                                                   readonly=path == 'N/Primes.lean'))
        for path in ['../Flake/Git/config', 'Studio/scratch/../../N/Primes.lean',
                     'N/Verifier.lean', '/etc/passwd', 'Studio/scratch/.lean']:
            self.file(path, 403)
            self.request('/api/save', dict(path=path, content='denied'), 403)
        self.request('/api/save', dict(path='N/Primes.lean', content='denied'), 403)
        self.request('/api/new', dict(name='../Bad'), 400)
        self.request('/api/format', dict(code=''), 403, Origin='https://example.org')
        self.request('/../server.py', status=403)

    def test_domain_routes(self):
        for route in ['/ComputerScience/IO', '/ComputerScience/String/ASCII', '/StandardModel/Constants']:
            with self.subTest(route=route):
                self.assertIn(b'N Studio', self.request(route))

    def test_scratch(self):
        name = 'Test' + uuid4().hex
        path = 'Studio/scratch/' + name + '.lean'
        new = self.request('/api/new', dict(name=name))
        self.addCleanup((ROOT / path).unlink, missing_ok=True)
        self.assertEqual(new['path'], path)
        self.assertTrue(new['content'].startswith('prelude\nimport N.Primes\n'))
        self.assertEqual(new['content'].count(' as cos\n'), 1)
        self.verified('verify', path)
        self.assertIn(path, [entry['path'] for entry in self.request('/api/files')])
        self.request('/api/new', dict(name=name), 409)
        self.request('/api/save', dict(path=path, content='changed', original='stale'), 409)
        updated = new['content'] + '-- saved\n'
        self.request('/api/save', dict(path=path, content=updated, original=new['content']))
        self.assertEqual(self.file(path)['content'], updated)
        link = STUDIO / 'scratch' / ('Link' + name + '.lean')
        link.symlink_to(ROOT / 'N/Primes.lean')
        self.addCleanup(link.unlink)
        self.file(str(link.relative_to(ROOT)), 403)

    def test_format(self):
        messy = """prelude
import N.Primes

dynamize Wave as σ
with ↑ and ↻ as cos
then ─ and ↻ as sin
then ↓ and ↻ as cos'
and ─ and ↻ as sin'
"""
        result = self.request('/api/format', dict(code=messy))
        self.assertTrue(result['ok'])
        self.assertEqual(result['code'], """prelude
import N.Primes

dynamize Wave as  σ
    with    ↑ and ↻ as cos
    then    ─ and ↻ as sin
    then    ↓ and ↻ as cos'
     and    ─ and ↻ as sin'
""")

    def verified(self, route, path):
        result = self.request('/api/' + route, dict(path=path, code=self.file(path)['content']))
        for field in ['ok', 'lintOk', 'leanOk', 'auditOk']:
            self.assertTrue(result[field], result['diagnostics'])
        self.assertEqual(result['axiomsUsed'], 0)
        self.assertGreater(result['declarationsAudited'], 0)
        return result

    def test_verify(self):
        for path in EXPECTED:
            with self.subTest(path=path):
                self.verified('verify', path)

    def test_rank_symbols(self):
        aliases = ['γ₂²', 'ℱ₂²', '𝕊₂²', 'Σ₂²', 'Σ₃³', '∇₂', '𝒯₃¹', 'ζ₂²']
        app = self.request('/app.js').decode()
        for alias in aliases:
            self.assertIn(f"['{alias}',", app)
        aliases += ['ℤ¹⁰', 'ℤ²⁰', 'X₁₀²⁰']
        script = """
import {parse} from './public/language.js'
const names = JSON.parse(process.argv[1])
const {blocks, html} = parse(names.map(name => 'structure Sample as ' + name).join('\\n'))
console.log(JSON.stringify([blocks.map(b => b.symbol), html]))
"""
        blocks, html = json.loads(subprocess.check_output(
            ['node', '--input-type=module', '-e', script, json.dumps(aliases)], cwd=STUDIO, text=True))
        self.assertEqual(blocks, aliases)
        for alias in aliases:
            self.assertIn('<span class="sym ', html)
            plain = re.sub(r'<[^>]+>', '', html)
            self.assertIn(alias, plain)

    def test_rank_diagnostics(self):
        for alias, message in [('γ', "Expected 'γ₂²'"), ('γ²₂', 'write time subscripts before'),
                               ('γ₀²', 'zero rank index is forbidden')]:
            with self.subTest(alias=alias):
                code = f'prelude\nimport StandardModel.Constants\n\nstructure Photon as {alias} with σ and σ\n'
                result = self.request('/api/verify', dict(code=code))
                self.assertFalse(result['leanOk'])
                self.assertIn(message, result['diagnostics'][0]['message'])

    def test_invalid(self):
        broken = 'prelude\nimport N.Primes\n\nenumerate Broken\n with Red as ↑\n and Blue as ↓\n'
        mismatch = self.file(HELLO)['content'].replace('↓Hello', '↓Hallo')
        for code, lint, line in [(broken, False, 4), (mismatch, True, 8)]:
            result = self.request('/api/verify', dict(code=code))
            self.assertFalse(result['ok'])
            self.assertEqual(result['lintOk'], lint)
            error = result['diagnostics'][0]
            self.assertEqual(error['line'], line)
            self.assertIsInstance(error['col'], int)
            self.assertEqual(error['severity'], 'error')
            self.assertNotIn('StudioScratch', error['message'])
        result = self.request('/api/run', dict(code=broken))
        self.assertFalse(result['runOk'])
        self.assertFalse(result['cCode'])
        self.assertIsNone(result['exitCode'])

    def test_lint_gate(self):
        for header in ['prelude\nimport N.Primes', '/- Header -/\nmodule\nprelude\npublic import N.Primes']:
            result = self.request('/api/run', dict(code=header + '\n#check N\n'))
            self.assertFalse(result['lintOk'])
            self.assertFalse(result['leanOk'])
            self.assertFalse(result['runOk'])
            self.assertTrue(result['lintErrors'])

    def test_concurrent_jobs(self):
        with ThreadPoolExecutor(2) as pool:
            jobs = [pool.submit(self.verified, 'verify', path) for path in (HELLO, TRIG)]
            counts = [job.result()['declarationsAudited'] for job in jobs]
            self.assertNotEqual(*counts)

    def test_native(self):
        for path in [HELLO, TRIG]:
            with self.subTest(path=path):
                result = self.verified('run', path)
                self.assertTrue(result['runOk'], result['compileError'] or result['stderr'])
                self.assertEqual(result['exitCode'], 0)
                self.assertIn('int main(void)', result['cCode'])
                if path == HELLO:
                    self.assertEqual(result['stdout'], 'Hello world\n')
                    self.assertIn(result['rawStdout'], ['Hello world', 'Hello world\n'])


if __name__ == '__main__':
    unittest.main(verbosity=2)
