"""Glyph forcing: the semilocal Weil form W_k (chain + the first k glyphs, all their powers)
at support S = 2L. Where does W_k stop being positive, compared with log p_{k+1}?"""
import sys
import numpy as np
from scipy.optimize import brentq
from numpy.linalg import eigvalsh
sys.path.insert(0, "../055-periodicity")
from weilform import form, integer_system

PR = [2, 3, 5, 7, 11]
def system_k(k, S):
    keep = PR[:k]
    return [(n, w) for n, w in integer_system(S + 0.01) if any(abs(w - np.log(p)) < 1e-12 for p in keep)]

def lam(k, S, J):
    A, P, _ = form(S / 2, system_k(k, S), J=J)
    return eigvalsh(A - P)[0]

if __name__ == "__main__":
  for k in (0, 1):
      print(f"W_{k}: chain + glyphs {PR[:k]}; next glyph {PR[k]} enters at S = log {PR[k]} = {np.log(PR[k]):.5f}")
      for J in (16, 24, 32):
          Ss = np.arange(0.5, 1.6, 0.05)
          vals = [lam(k, S, J) for S in Ss]
          i = next((i for i, v in enumerate(vals) if v < 0), None)
          if i is None:
              print(f"   J={J}: positive on all scanned S"); continue
          Sstar = brentq(lambda S: lam(k, S, J), Ss[i - 1], Ss[i], xtol=1e-6)
          print(f"   J={J}: W_{k} positive up to S* = {Sstar:.5f}   (S* − log {PR[k]} = {Sstar - np.log(PR[k]):+.5f})"
                f"   λ at log {PR[k]}: {lam(k, np.log(PR[k]), J):.3e}", flush=True)
