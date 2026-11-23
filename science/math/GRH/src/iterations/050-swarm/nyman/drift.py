"""Kill the drift D = sum a_k/k: does it recover most of the BCF finite-N loss?"""
import numpy as np, math
exec(open("split.py").read().split("def split")[0])
C = 2 + 0.57721566490153286061 - math.log(4*math.pi)
d2opt = np.load("d2opt_5000.npy")
def dist(a, N): a = a[1:N+1]; return 1 + 2*a@b[:N] + a@A[:N,:N]@a
print(f"{'N':>5} {'BCF':>8} {'BCF,a1-=D':>10} {'BCF,best 1-dim fix along 1/k':>12} {'opt':>8}   (x log N)")
for N in [100, 300, 1000, 3000, 5000]:
    L = math.log(N); k = np.arange(NMAX+1, dtype=float); k[0]=1; x = np.log(k)/L
    a = mu*np.clip(1-x, 0, None); a[N+1:] = 0
    D = sum(a[j]/j for j in range(1, N+1))
    a1 = a.copy(); a1[1] -= D
    # best multiple of the vector (mu(k) log k / k ...)? use the drift direction mu(k)*x (V'(0) mode)
    u = mu*x; u[N+1:] = 0
    # minimize dist(a + t u): quadratic in t
    au, uu = a[1:N+1], u[1:N+1]
    t = -(uu@b[:N] + uu@A[:N,:N]@au)/(uu@A[:N,:N]@uu)
    print(f"{N:5d} {dist(a,N)*L:8.4f} {dist(a1,N)*L:10.4f} {dist(a+t*u,N)*L:12.4f}(t={t:+.2f}) {d2opt[N-1]*L:8.4f}")
