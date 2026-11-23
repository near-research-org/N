"""zeta(1/2 + i t) on the critical line, t in [0, 60], via mpmath; the first zeros marked. Numerics."""
import json
try:
    import mpmath
except ImportError:
    import subprocess, sys; subprocess.run([sys.executable, '-m', 'pip', 'install', '-q', 'mpmath']); import mpmath
mpmath.mp.dps = 15
T, N = 60.0, 1200
pts = []
for k in range(N + 1):
    t = T * k / N
    z = mpmath.zeta(mpmath.mpc(0.5, t))
    pts.append([round(float(z.real), 5), round(float(z.imag), 5)])
zeros = [float(mpmath.im(mpmath.zetazero(k))) for k in range(1, 12)]
zeros = [round(z, 4) for z in zeros if z <= T]
json.dump({'T': T, 'pts': pts, 'zeros': zeros}, open('zeta.json', 'w'), separators=(',', ':'))
print(len(pts), 'points; zeros up to', T, ':', zeros)
