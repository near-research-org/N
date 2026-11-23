import numpy as np, time, sys
from gram import vtable, gram, bvec
N = int(sys.argv[1])
t=time.time(); V = vtable(N); print("V", time.time()-t, flush=True)
A = gram(N, V); b = bvec(N)
np.save(f"A_{N}.npy", A)
w = np.linalg.eigvalsh(A[:min(N,2000),:min(N,2000)])
print("min eig", w[:3], "max", w[-1])
L = np.linalg.cholesky(A)
y = np.linalg.solve(L, b)  # triangular
d2 = 1 - np.cumsum(y**2)
for n in [1,2,5,10,20,50,100,200,500,1000,2000,3000,5000]:
    if n<=N: print(n, d2[n-1], d2[n-1]*np.log(n) if n>1 else None)
np.save(f"d2opt_{N}.npy", d2)
