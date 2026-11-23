"""Chain / beyond-cutoff split of the optimum's error, scaled by log N."""
import numpy as np, math
exec(open("split.py").read().split('print(f"{')[0])
for N in [100, 300, 1000, 3000, 5000]:
    aopt = np.zeros(NMAX+1); aopt[1:N+1] = -np.linalg.solve(A[:N,:N], b[:N])
    D, D2, ch, bey, tot, gr = split(aopt, N, 4_000_000)
    L = math.log(N)
    print(f"N={N:5d}  D={D:+.5f}  chain*logN={ch*L:.4f}  beyond*logN={bey*L:.4f}  total*logN={tot*L:.4f} (Gram {gr*L:.4f})")
