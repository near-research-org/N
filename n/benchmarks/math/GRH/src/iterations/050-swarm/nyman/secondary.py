"""Second-order term of the Mobius mollifier mu(k) V(log k/log N), V(0)=1, V(1)=0.
Model: dist^2 log N = C * int V'^2 + K * V'(0)^2 / log N  (+ smaller).
Family V_a(x) = 1 - x + a x (1 - x):  int V'^2 = 1 + a^2/3,  V'(0) = a - 1."""
import numpy as np, math
exec(open("seethrough.py").read().split("# p^2-part")[0])
EULER = 0.57721566490153286061; C = 2 + EULER - math.log(4*math.pi)
kk = np.arange(NMAX+1, dtype=float); kk[0]=1
def dist(a, N):
    a = a[1:N+1]; return 1 + 2*a@b[:N] + a@A[:N,:N]@a
Ns = [100, 300, 1000, 3000, 5000]
avals = [0.0, 0.25, 0.5, 0.75, 1.0, 1.25]
X = []; Y = []
print("dist^2 log N for V_a; rows a, cols N")
for a in avals:
    row = []
    for N in Ns:
        L = math.log(N); x = np.log(kk)/L
        V = np.clip(1 - x + a*x*(1-x), None, None); V[np.arange(NMAX+1) > N] = 0
        d = dist(mu*V, N)*L; row.append(d)
        X.append([C*(1+a*a/3), (a-1)**2/L, (a-1)**2/L**2]); Y.append(d)
    print(f"a={a:5.2f} " + " ".join(f"{v:8.4f}" for v in row))
X = np.array(X); Y = np.array(Y)
# fit Y - C int V'^2 = K (a-1)^2/L + K2 (a-1)^2/L^2 + R/L
Z = Y - X[:,0]; Lcol = np.array([1/math.log(N) for a in avals for N in Ns])
M = np.column_stack([X[:,1], X[:,2], Lcol])
coef, res, *_ = np.linalg.lstsq(M, Z, rcond=None)
print("fit: excess = K (a-1)^2/L + K2 (a-1)^2/L^2 + R/L :", coef, " rms", math.sqrt(np.mean((M@coef-Z)**2)))
K = coef[0]
print(f"crossover where C/3 * L ~ K: L ~ {3*K/C:.0f}, N ~ 10^{3*K/C/math.log(10):.0f}")
for N in [1e3, 1e6, 1e12, 1e50, 1e100, 1e200]:
    L = math.log(N); astar = K/(K + C*L/3)
    print(f"N=1e{round(math.log10(N))}: best a ~ {astar:.3f}  (linear BCF is a=0)")
