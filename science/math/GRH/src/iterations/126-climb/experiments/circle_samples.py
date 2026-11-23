# EXPERIMENT (numerics): on the circle of length L, the weight is read at r_k = 2 pi k / L.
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
def w(r,L):
    s=gam(r); n=2
    while math.log(n)<L:
        a=vm(n)
        if a: s-=2*a/math.sqrt(n)*math.cos(r*math.log(n))
        n+=1
    return s
for L in [0.5,0.69,0.8,1.0,1.2,1.5,2.0,2.5,3.0,4.0,5.0]:
    neg=[k for k in range(0,400) if w(2*math.pi*k/L,L)<0]
    print(L, "negative samples k:", neg[:12], "count", len(neg))
