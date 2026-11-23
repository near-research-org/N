"""Which new glyph sizes q (q, q², … with weight log q) restore positivity once W_k fails?"""
import numpy as np
from numpy.linalg import eigvalsh
from forcing import form
from forcing import system_k

def lam_with(k, q, S, J=32):
    sysq = system_k(k, S) + [(q ** j, np.log(q)) for j in range(1, 40) if j * np.log(q) < S + 0.01]
    A, P, _ = form(S / 2, sysq, J=J)
    return eigvalsh(A - P)[0]

def admissible(k, S, qs):
    v = np.array([lam_with(k, q, S) for q in qs])
    pos = v > 0
    runs, i = [], 0
    while i < len(qs):
        if pos[i]:
            j = i
            while j + 1 < len(qs) and pos[j + 1]: j += 1
            runs.append((qs[i], qs[j])); i = j + 1
        else: i += 1
    return runs, v

if __name__ == "__main__":
    for k, S, lo in ((0, 0.9, 1.05), (0, 1.0, 1.05), (1, 1.2, 2.05), (1, 1.25, 2.05)):
        qs = np.linspace(lo, np.exp(S) - 1e-3, 400)
        runs, v = admissible(k, S, qs)
        print(f"base W_{k}, S = {S}: new glyph q ∈ ({lo}, {np.exp(S):.3f}); λ without it = "
              f"{eigvalsh(np.subtract(*form(S/2, system_k(k, S), J=32)[:2]))[0]:+.2e}")
        print(f"   positive for q in: {[(round(a,4), round(b,4)) for a,b in runs] or 'nowhere'}", flush=True)
