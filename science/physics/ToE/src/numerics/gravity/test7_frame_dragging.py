# Test 7: frame dragging (LAGEOS-type orbit-plane swing) around a spinning Earth.
# Earth = uniform ball of mass elements, each moving with w = Omega x y.  Satellite on a circular
# inclined orbit.  We keep only the part of the pull that is LINEAR in Earth's spin (reverses
# when the spin reverses) - the frame-dragging part; anything even in the spin acts like extra
# equatorial bulge and is absorbed into Earth's measured bulge.
# Orbit-plane swing rate from Gauss's equation, averaged around the orbit.
import math
G=6.674e-11; M=5.972e24; Rb=6.371e6; c=2.998e8; Om=7.292e-5
a=12.27e6; inc=math.radians(109.8)              # LAGEOS
V=math.sqrt(G*M/a); J=0.4*M*Rb*Rb*Om             # uniform ball: J = (2/5) M R^2 Omega
# mass elements (midpoint rule in r, cos(theta), phi)
Nr,Nt,Np=10,20,40; elems=[]; dm_tot=0
for i in range(Nr):
    r0=Rb*i/Nr; r1=Rb*(i+1)/Nr; rr=((r0**3+r1**3)/2)**(1/3); vol_r=(r1**3-r0**3)/3
    for j in range(Nt):
        ct=-1+(j+.5)*2/Nt; st=math.sqrt(1-ct*ct)
        for k in range(Np):
            ph=(k+.5)*2*math.pi/Np
            y=(rr*st*math.cos(ph),rr*st*math.sin(ph),rr*ct)
            dm=M*(vol_r*(2/Nt)*(2*math.pi/Np))/(4/3*math.pi*Rb**3)
            elems.append((y,(-Om*y[1],Om*y[0],0.0),dm))
def dot(p,q): return p[0]*q[0]+p[1]*q[1]+p[2]*q[2]
def spin_linear_accel(x,v,model):
    ax=ay=az=0.0
    for y,w,dm in elems:
        d=(x[0]-y[0],x[1]-y[1],x[2]-y[2]); r=math.sqrt(dot(d,d)); n=(d[0]/r,d[1]/r,d[2]/r); g=G*dm/r**2
        if model=="yours":
            # factor 1 + 3|v-w|^2/c^2 - 6(n.(v-w))^2/c^2 ; part linear in w:
            lin=(-6*dot(v,w)+12*dot(n,v)*dot(n,w))/c**2
            ax+=-g*n[0]*lin; ay+=-g*n[1]*lin; az+=-g*n[2]*lin
        else:
            # Einstein-Infeld-Hoffmann (harmonic coords), part linear in source velocity w:
            rad=-4*dot(v,w)/c**2
            ax+=-g*n[0]*rad; ay+=-g*n[1]*rad; az+=-g*n[2]*rad
            t1=-4*dot(n,v); t2=-3*dot(n,w)
            ax+=g*(t1*w[0]+t2*v[0])/c**2; ay+=g*(t1*w[1]+t2*v[1])/c**2; az+=g*(t1*w[2]+t2*v[2])/c**2
    return (ax,ay,az)
def node_rate(model,npts=36):
    W=(0.0,-math.sin(inc),math.cos(inc)); tot=0.0
    for p in range(npts):
        u=(p+.5)*2*math.pi/npts
        x=(a*math.cos(u),a*math.sin(u)*math.cos(inc),a*math.sin(u)*math.sin(inc))
        v=(-V*math.sin(u),V*math.cos(u)*math.cos(inc),V*math.cos(u)*math.sin(inc))
        acc=spin_linear_accel(x,v,model); aW=dot(acc,W)
        tot+=a*math.sin(u)*aW/(a*V*math.sin(inc))
    return tot/npts
mas=180/math.pi*3600e3*3.156e7
lt=2*G*J/(c*c*a**3)
print(f"Lense-Thirring formula (Einstein), uniform ball: {lt*mas:7.2f} mas/yr")
print(f"Einstein's equations through this code:         {node_rate('einstein')*mas:7.2f} mas/yr")
print(f"Your rule (relative velocities only):           {node_rate('yours')*mas:7.2f} mas/yr")
print(f"(for real Earth, J is ~0.33/0.4 of a uniform ball's, so Einstein -> ~31 mas/yr; the ratio is what matters)")
