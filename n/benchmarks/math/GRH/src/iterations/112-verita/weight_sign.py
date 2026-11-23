# Experiment (numerics): sign of Weil's weight nu_X(t) = mu + Pi_X + P_X (Zeta23/Defs.lean).
import mpmath as mp
def Lam(n):
    p=next(d for d in range(2,n+1) if n%d==0)
    while n%p==0: n//=p
    return mp.log(p) if n==1 else 0
def nu(X,t):
    mu=mp.re(mp.digamma(mp.mpf(1)/4+1j*t/2))/(2*mp.pi)-mp.log(mp.pi)/(2*mp.pi)
    s=mp.mpf(1)/2+1j*t
    Pi=1/(2*mp.pi*(mp.mpf(1)/4+t*t))+mp.re((mp.mpf(X)**s-1)/s)/mp.pi
    P=-sum(Lam(n)/mp.sqrt(n)*mp.cos(t*mp.log(n)) for n in range(2,int(X)+1))/mp.pi
    return mu, Pi, P, mu+Pi+P
for L in [0.5,1,2,3,5]:
    X=mp.e**L
    ts=[i*0.05 for i in range(0,801)]
    vals=[(t,nu(X,t)[3]) for t in ts]
    neg=[t for t,v in vals if v<0]
    m=min(vals,key=lambda p:p[1])
    print(f"L={L}: nu(0)={float(vals[0][1]):+.3f}  min {float(m[1]):+.3f} at t={m[0]:.2f}  negative on {len(neg)}/{len(ts)} grid pts in [0,40]" + (f", first at t={neg[0]:.2f}" if neg else ""))
print("mu alone at t=0:", float(nu(2,0)[0]))
