"""Compile the PNT+ modules behind zeta's Hadamard product into ./pnt-build (dependency order, parallel)."""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from build_support import compiler_environment, source_slice
HERE = os.path.dirname(os.path.abspath(__file__))
env = compiler_environment()
S = str(source_slice(env) / '.lake/packages/PrimeNumberTheoremAnd')
OUT = os.path.join(HERE, 'pnt-build'); PRE = os.path.join(S, '.lake/build/lib/lean')
OVERLAY = os.path.join(HERE, 'pnt-overlay')  # patched copies of PNT+ sources, same relative paths
FRESH = os.environ.get('PNT_FRESH') == '1'  # ignore the slice's precompiled PNT+ files
LP = OUT + ':' + env['LEAN_PATH']
def source(m):
    rel = m.replace('.', '/') + '.lean'
    return (OVERLAY, rel) if os.path.exists(os.path.join(OVERLAY, rel)) else (S, rel)
def imports(m):
    out = []
    root, rel = source(m)
    for line in open(os.path.join(root, rel)):
        g = re.match(r'\s*(?:public\s+)?(?:meta\s+)?import\s+(\S+)', line)
        if g: out.append(g.group(1))
    return out
deps, order = {}, []
def visit(m):
    if m in deps or not m.startswith('PrimeNumberTheoremAnd'): return
    if not FRESH and os.path.exists(os.path.join(PRE, m.replace('.', '/') + '.olean')): deps[m] = []; return
    deps[m] = [i for i in imports(m) if i.startswith('PrimeNumberTheoremAnd')]
    for i in deps[m]: visit(i)
    order.append(m)
for root in sys.argv[1:]: visit(root)
done, failed = set(m for m in deps if m not in order), {}
def compile(m):
    rel = m.replace('.', '/'); os.makedirs(os.path.dirname(os.path.join(OUT, rel)), exist_ok=True)
    t = time.time()
    root, srel = source(m)
    p = subprocess.run(['nice', '-n', '10', env['lean'], '-o', f'{OUT}/{rel}.olean', '-i', f'{OUT}/{rel}.ilean', srel],
                       cwd=root, env={**os.environ, 'LEAN_PATH': LP}, capture_output=True, text=True)
    return m, p.returncode, time.time() - t, (p.stdout + p.stderr)[-3000:]
pending = list(order)
with ThreadPoolExecutor(max_workers=6) as ex:
    running = {}
    while pending or running:
        for m in list(pending):
            if len(running) >= 6: break
            if any(d in failed for d in deps[m]): failed[m] = 'dependency failed'; pending.remove(m); continue
            if all(d in done for d in deps[m]): running[m] = ex.submit(compile, m); pending.remove(m)
        time.sleep(0.5)
        for m, f in list(running.items()):
            if f.done():
                _, rc, sec, log = f.result(); del running[m]
                if rc == 0: done.add(m); print(f'ok   {sec:6.1f}s {m}', flush=True)
                else: failed[m] = log; print(f'FAIL {sec:6.1f}s {m}\n{log}', flush=True)
print(f'built {len([m for m in order if m in done])}/{len(order)}, failed {len(failed)}')
