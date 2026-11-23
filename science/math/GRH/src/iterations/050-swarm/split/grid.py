"""Joint distribution of (|M|^2, |S|^2) at the worst split as an observed/expected table in quantile bins.
Reads worst_<q>.npz written by joint.py.  Usage: python grid.py q"""
import sys, numpy as np
q = int(sys.argv[1]); z = np.load(f"worst_{q}.npz"); a, b = z["a"].astype(float), z["b"].astype(float)
edges = [0, 0.5, 0.9, 0.99, 0.999, 1.0]
qa, qb = np.quantile(a, edges), np.quantile(b, edges); qa[-1] = qb[-1] = np.inf
ia, ib = np.digitize(a, qa[1:-1]), np.digitize(b, qb[1:-1])
H = np.zeros((5, 5)); np.add.at(H, (ia, ib), 1)
E = np.outer(H.sum(1), H.sum(0)) / len(a)
lab = ["0-50%", "50-90%", "90-99%", "99-99.9%", "top 0.1%"]
print(f"q={q}: observed/expected (independence) counts; rows |M|^2 quantile bin, columns |S|^2 quantile bin")
print(" " * 10 + "".join(f"{l:>14s}" for l in lab))
for i in range(5):
    print(f"{lab[i]:>10s}" + "".join(f"{H[i,j]:>7.0f}/{E[i,j]:<6.0f}" if E[i,j] >= 1 else f"{H[i,j]:>7.0f}/{E[i,j]:<6.2f}" for j in range(5)))
