# Same rule for electricity:  force = k q1 q2 / r^2 * (1 + A w^2/c^2 + B w_r^2/c^2)   (like charges push)
# Two parallel neutral wires, d apart: each = fixed positive ions + electrons drifting at speed u.
# Sum all four pairings (e-e, e-ion, ion-e, ion-ion) along an infinite wire; static parts cancel.
# Compare the leftover with Ampere's measured force  F/L = 2 k I^2 / (c^2 d).
import math
k=8.988e9; c=2.998e8; e=1.602e-19
def force_per_length(A,B,u1,u2,d=1.0,lam=1.0,N=200000,Z=2000.0):
    # charge per length lam for each species; wire 2 element at height z, wire 1 element at origin
    def f(w,n):  # speed factor minus 1
        w2=sum(x*x for x in w); wr=sum(n[i]*w[i] for i in range(3)); return A*w2/c**2+B*wr*wr/c**2
    tot=0.0; dz=2*Z/N
    for i in range(N):
        z=-Z+(i+.5)*dz; r=math.hypot(d,z); n=(-d/r,0.0,-z/r)   # from wire-2 element to wire-1 element
        pairs=[(+1,(u1[0]-u2[0],0,u1[2]-u2[2])),   # electron(1)-electron(2): repel
               (-1,(u1[0],0,u1[2])),                 # electron(1)-ion(2): attract
               (-1,(-u2[0],0,-u2[2])),               # ion(1)-electron(2): attract
               (+1,(0,0,0))]                         # ion-ion: repel
        for sgn,w in pairs:
            tot+=sgn*k*lam*lam/r**2*(1+f(w,n))*n[0]*dz      # component along the line between wires
    return tot   # positive = push apart (toward +x for wire 1 at x=+d? n points from 2 to 1 = -x here)
u=1.0e-4*c
amp=2*k*(1*u)**2/(c**2*1.0)
for name,A,B in [("same numbers as gravity (3, -6)",3,-6),("Weber's 1846 law (1, -3/2)",1,-1.5)]:
    same=force_per_length(A,B,(0,0,u),(0,0,u)); opp=force_per_length(A,B,(0,0,u),(0,0,-u))
    print(f"{name:34s} currents same way: {('pull' if same>0 else 'push')} {abs(same)/amp:5.2f}x Ampere | opposite: {('pull' if opp>0 else 'push')} {abs(opp)/amp:5.2f}x Ampere")
