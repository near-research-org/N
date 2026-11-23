"""Gram matrix of the Baez-Duarte functions rho_k(x) = {1/(k x)} in L^2(0,inf),
via Vasyunin's closed form, checked against exact piecewise quadrature."""
import numpy as np, math, sys
from math import gcd, pi, log

EULER = 0.57721566490153286061
C0 = log(2*pi) - EULER

def vtable(N):
    """V[a,b] = sum_{m=1}^{b-1} {m a / b} cot(pi m / b), for 0<=a<b<=N."""
    V = np.zeros((N+1, N+1))
    for b in range(2, N+1):
        m = np.arange(1, b)
        cot = 1.0/np.tan(pi*m/b)
        a = np.arange(0, b)
        F = (np.outer(a, m) % b) / b
        V[0:b, b] = F @ cot
    return V

def gram(N, V=None):
    if V is None: V = vtable(N)
    h = np.arange(1, N+1)[:, None]; k = np.arange(1, N+1)[None, :]
    g = np.gcd(h, k); hh = h//g; kk = k//g
    Vhk = V[hh % kk, kk]          # V(h',k')
    Vkh = V[kk % hh, hh]          # V(k',h')
    A = C0/2*(1/hh + 1/kk) + (kk-hh)/(2*hh*kk)*np.log(hh/kk) - pi/(2*hh*kk)*(Vhk+Vkh)
    return A / g

def bvec(N):
    k = np.arange(1, N+1)
    return (np.log(k) + 1 - EULER)/k

def quad(h, k, T=None):
    """exact int_0^T {t/h}{t/k} dt/t^2 piecewise, plus mean-value tail."""
    L = h*k//gcd(h, k)
    if T is None: T = 20000*L
    pts = sorted(set(list(range(0, T+1, h)) + list(range(0, T+1, k))))
    s = 0.0
    # on [0, min(h,k)] : t^2/(hk) / t^2 = 1/(hk)
    for u, v in zip(pts[:-1], pts[1:]):
        a = u//h; b = u//k
        # (t/h - a)(t/k - b)/t^2 = 1/(hk) - (b/h + a/k)/t + ab/t^2
        if u == 0:
            s += v/(h*k)  # a=b=0
        else:
            s += (v-u)/(h*k) - (b/h + a/k)*math.log(v/u) + a*b*(1/u - 1/v)
    # tail: mean of {t/h}{t/k} over a period
    g = gcd(h, k)
    mean = 0.25 + (g*g)/(12*h*k)  # E[{x}{y}] for the lattice line
    return s + mean/T

if __name__ == "__main__":
    A = gram(12)
    for (h, k) in [(1,1),(1,2),(2,3),(3,5),(4,6),(5,7),(2,2),(6,9)]:
        print(h, k, A[h-1, k-1], quad(h, k))
