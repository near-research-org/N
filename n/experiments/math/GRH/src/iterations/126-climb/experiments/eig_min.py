# EXPERIMENT (numerics, not a proof): smallest eigenvalue of Weil's form on pole-free curves of reach L
import math, cmath
def digamma(z):
    s=0
    while abs(z)<12: s-=1/z; z+=1
    z2=1/(z*z)
    return s+cmath.log(z)-1/(2*z)-z2*(1/12-z2*(1/120-z2/252))
def gam(r): return digamma(0.25+0.5j*r).real-math.log(math.pi)
def vm(n):
    for p in range(2,n+1):
        if n%p==0:
            m=n
            while m%p==0: m//=p
            return math.log(p) if m==1 else 0
    return 0
def weight(r,L):
    w=gam(r)
    n=2
    while math.log(n)<L:
        a=vm(n)
        if a: w-=2*a/math.sqrt(n)*math.cos(r*math.log(n))
        n+=1
    return w
def basis_vals(N,h,u):  # Legendre on [-h,h]
    x=u/h; P=[1.0,x]
    for n in range(1,N): P.append(((2*n+1)*x*P[n]-n*P[n-1])/(n+1))
    return P[:N+1]
def eig_min(L,N=14,M=400,R=400.0,K=6000):
    h=L/2
    us=[-h+(i+0.5)*2*h/M for i in range(M)]; du=2*h/M
    B=[basis_vals(N,h,u) for u in us]
    nb=N+1
    # Gram (L2) matrix and FT of each basis function on r grid
    G=[[sum(B[i][a]*B[i][b] for i in range(M))*du for b in range(nb)] for a in range(nb)]
    # pole-free constraints: c_a with sum c_a <phi_a, e^{±u/2}> = 0
    cons=[[sum(B[i][a]*math.exp(s*us[i]/2) for i in range(M))*du for a in range(nb)] for s in (1,-1)]
    # r grid: nonuniform, dense near 0
    rs=[]; ws=[]
    for k in range(K):
        t=(k+0.5)/K; r=R*t*t; dr=R*2*t/K; rs.append(r); ws.append(dr)
    Wm=[[0.0]*nb for _ in range(nb)]
    for r,dr in zip(rs,ws):
        w=weight(r,L)
        F=[]
        cs=[math.cos(r*u) for u in us]; sn=[math.sin(r*u) for u in us]
        for a in range(nb):
            re=sum(B[i][a]*cs[i] for i in range(M))*du; im=sum(B[i][a]*sn[i] for i in range(M))*du
            F.append((re,im))
        for a in range(nb):
            for b in range(a,nb):
                v=(F[a][0]*F[b][0]+F[a][1]*F[b][1])*w*dr*2/(2*math.pi)  # both signs of r
                Wm[a][b]+=v
    for a in range(nb):
        for b in range(a): Wm[a][b]=Wm[b][a]
    return Wm,G,cons
def nullspace_basis(cons,nb):
    # Gram-Schmidt complement of constraint vectors in R^nb (euclidean), return basis vectors
    vecs=[]
    cs=[c[:] for c in cons]
    # orthonormalize constraints
    Q=[]
    for c in cs:
        v=c[:]
        for q in Q:
            d=sum(x*y for x,y in zip(v,q)); v=[x-d*y for x,y in zip(v,q)]
        n=math.sqrt(sum(x*x for x in v)); Q.append([x/n for x in v])
    for k in range(nb):
        v=[1.0 if i==k else 0.0 for i in range(nb)]
        for q in Q+vecs:
            d=sum(x*y for x,y in zip(v,q)); v=[x-d*y for x,y in zip(v,q)]
        n=math.sqrt(sum(x*x for x in v))
        if n>1e-8: vecs.append([x/n for x in v])
    return vecs
def gen_eig_min(A,B):
    # min eigenvalue of A x = lam B x via Cholesky of B and Jacobi
    n=len(A)
    Lc=[[0.0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            s=B[i][j]-sum(Lc[i][k]*Lc[j][k] for k in range(j))
            Lc[i][j]=math.sqrt(s) if i==j else s/Lc[j][j]
    # inverse of Lc
    Li=[[0.0]*n for _ in range(n)]
    for i in range(n):
        Li[i][i]=1/Lc[i][i]
        for j in range(i):
            Li[i][j]=-sum(Lc[i][k]*Li[k][j] for k in range(j,i))/Lc[i][i]
    C=[[sum(Li[i][k]*sum(A[k][l]*Li[j][l] for l in range(n)) for k in range(n)) for j in range(n)] for i in range(n)]
    # Jacobi eigenvalues
    for sweep in range(60):
        off=sum(C[i][j]**2 for i in range(n) for j in range(n) if i!=j)
        if off<1e-18: break
        for p in range(n):
            for q in range(p+1,n):
                if abs(C[p][q])<1e-15: continue
                th=(C[q][q]-C[p][p])/(2*C[p][q]); t=(1 if th>=0 else -1)/(abs(th)+math.sqrt(th*th+1))
                c=1/math.sqrt(t*t+1); s=t*c
                for k in range(n):
                    akp,akq=C[k][p],C[k][q]; C[k][p]=c*akp-s*akq; C[k][q]=s*akp+c*akq
                for k in range(n):
                    apk,aqk=C[p][k],C[q][k]; C[p][k]=c*apk-s*aqk; C[q][k]=s*apk+c*aqk
    return min(C[i][i] for i in range(n))
import sys
for L in [float(x) for x in sys.argv[1:]]:
    Wm,G,cons=eig_min(L)
    V=nullspace_basis(cons,len(G))
    A=[[sum(v[a]*Wm[a][b]*w[b] for a in range(len(G)) for b in range(len(G))) for w in V] for v in V]
    Bm=[[sum(v[a]*G[a][b]*w[b] for a in range(len(G)) for b in range(len(G))) for w in V] for v in V]
    print(L, "%.3e" % gen_eig_min(A,Bm), flush=True)
