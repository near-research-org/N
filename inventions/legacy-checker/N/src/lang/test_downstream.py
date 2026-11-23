
"""--downstream: a module built on a core adds only definitions (library rules), theorems and targets."""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
HEAD = "module M\nuses placement logic\nfunction foo\nrule foo.def (library): eq(X, ()) |- eq(foo(X), ())\n"


def check(text, *flags):
    with tempfile.TemporaryDirectory() as d:
        open(os.path.join(d, 'M.n'), 'w').write(text)
        r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'n.py'), 'check', 'M', *flags],
                           env={**os.environ, 'N1_PATH': d}, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr


class Downstream(unittest.TestCase):
    def test_definitions_pass(self):
        code, out = check(HEAD, '--downstream')
        self.assertEqual(code, 0, out)

    def test_rule_of_space_refused_downstream_only(self):
        text = HEAD + "rule sneak (space): eq(X, (())) |- eq(foo(X), ())\n"
        code, out = check(text)
        self.assertEqual(code, 0, out)
        code, out = check(text, '--downstream')
        self.assertNotEqual(code, 0)
        self.assertIn('a rule of space belongs in its core', out)

    def test_import_refused_downstream(self):
        code, out = check(HEAD + "rule borrowed (import): eq(X, (())) |- eq(foo(X), ())\n", '--downstream')
        self.assertIn('a rule of import belongs in its core', out)

    def test_standard_library_is_not_restricted(self):
        code, out = check("module M\nuses rh\n", '--downstream')
        self.assertEqual(code, 0, out)


if __name__ == '__main__':
    unittest.main()

