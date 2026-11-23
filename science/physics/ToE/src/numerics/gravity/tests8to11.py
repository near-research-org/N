# Map the shape: four more gravity tests for the rule
#   pull = G m_i m_j / r^2 * (1 + 3 w^2/c^2 - 6 w_r^2/c^2),  w = relative velocity
import math
exec(open('tests1to6.py').read().split('print("Test 1')[0])
G=6.674e-11; c_real=2.998e8; Msun=1.989e30; mas_per_rad=180/math.pi*3600e3; yr=3.156e7

# generic "spinning thing carried around a mass": a tiny ring (moon) around body B while B orbits
# the puller A.  Pull on the ring from A uses G*mA; B's orbital speed uses the TOTAL mass.
def twist(GMpull,GMtot,R,vc=0.01,years=10,GMring=1.0,aring=1.0):
    V=math.sqrt(GMtot/R); c=V/vc
    for _ in range(20): V=math.sqrt(GMtot/R*(1+3*V*V/c**2))
    om=V/R; GMeff=GMpull*(1+3*V*V/c**2)
    def pull(x,v):
        r=math.sqrt(sum(t*t for t in x)); nn=[t/r for t in x]; k=-GMpull/r**2*factor(nn,v,c); return [k*t for t in nn]
    def newt(x):
        r=math.sqrt(sum(t*t for t in x)); return [-GMeff*t/r**3 for t in x]
    T=2*math.pi/om; aring=R*0.003; GMring=(2*math.pi/(T/13.4))**2*aring**3   # ~13 ring turns per orbit
    em=0.05; up=math.sqrt(GMring*(1+em)/(aring*(1-em))); s=[aring*(1-em),0,0,0,up,0]
    def f(st,t):
        u=st[:3];du=st[3:];xE=[R*math.cos(om*t),R*math.sin(om*t),0];vE=[-V*math.sin(om*t),V*math.cos(om*t),0]
        r=math.sqrt(sum(q*q for q in u)); aE=[-GMring*q/r**3 for q in u]
        xM=[xE[i]+u[i] for i in range(3)];vM=[vE[i]+du[i] for i in range(3)]
        pM=pull(xM,vM);pE=pull(xE,vE);nM=newt(xM);nE=newt(xE)
        return du+[aE[i]+(pM[i]-pE[i])-(nM[i]-nE[i]) for i in range(3)]
    steps=int(years*13.4*400); h=years*T/steps; t=0; angs=[]; times=[]
    for k in range(steps):
        k1=f(s,t);k2=f([s[i]+h/2*k1[i] for i in range(6)],t+h/2);k3=f([s[i]+h/2*k2[i] for i in range(6)],t+h/2);k4=f([s[i]+h*k3[i] for i in range(6)],t+h)
        s=[s[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(6)];t+=h
        if k%40==0:
            x,y,vx,vy=s[0],s[1],s[3],s[4];r=math.hypot(x,y);hz=x*vy-y*vx
            angs.append(math.atan2(-vx*hz/GMring-y/r,vy*hz/GMring-x/r));times.append(t)
    a=[angs[0]]
    for q in angs[1:]: a.append(a[-1]+((q-a[-1]+math.pi)%(2*math.pi)-math.pi))
    n=len(a);mt=sum(times)/n;ma=sum(a)/n
    slope=sum((times[i]-mt)*(a[i]-ma) for i in range(n))/sum((times[i]-mt)**2 for i in range(n))
    return slope/(1.5*GMpull*V/(c**2*R**2))      # ratio to (3/2) G mA V/(c^2 R^2)

# ---- Test 8: Gravity Probe B gyroscope tilt from moving around Earth (geodetic) ----
GMe=3.986e14; R=7.027e6
r8=twist(GMe,GMe,R); V=math.sqrt(GMe/R)
rate=r8*1.5*GMe*V/(c_real**2*R**2)*mas_per_rad*yr
print(f"Test 8  Gravity Probe B gyroscope tilt:   your rule {rate:6.0f} mas/yr   Einstein 6606   measured 6602 +- 18")

# ---- Test 9: Double Pulsar - pulsar B's spin axis turning (source A moves too) ----
mA,mB=1.3381,1.2489; Pb=8834.5; e=0.0878; M=mA+mB
GMtot=G*M*Msun; Rb=(GMtot*Pb**2/(4*math.pi**2))**(1/3)
r9=twist(G*mA*Msun,GMtot,Rb)
Vb=math.sqrt(GMtot/Rb)
yours=r9*1.5*G*mA*Msun*Vb/(c_real**2*Rb**2)/(1-e*e)*180/math.pi*yr
Tsun=G*Msun/c_real**3
einst=(2*math.pi/Pb)**(5/3)*Tsun**(2/3)*mA*(4*mB+3*mA)/(2*M**(4/3))/(1-e*e)*180/math.pi*yr
print(f"Test 9  Double Pulsar spin-axis turn:     your rule {yours:5.2f} deg/yr   Einstein {einst:5.2f}   measured 4.77 +- 0.66")
print(f"        (your/Einstein = {yours/einst:.3f};  Einstein's mass factor has 3*mA + 4*mB, yours comes out 3*mA + 3*mB = {3*M/(3*mA+4*mB):.3f})")

# ---- Test 10: Milky Way outer stars (galaxy rotation) ----
Mvis=6e10*Msun; kpc=3.086e19
for rk,obs in ((10,230),(20,215),(25,200)):
    v=math.sqrt(G*Mvis/(rk*kpc)); v*=math.sqrt(1+3*(v/c_real)**2)
    print(f"Test 10 Milky Way at {rk:2d} kpc:             your rule {v/1e3:5.0f} km/s   (Newton same)   measured ~{obs}")

# ---- Test 11: Hulse-Taylor orbit shrinking (energy carried off by gravitational waves) ----
def semimajor_drift(orbits=40,c=60.0):
    m1,m2=1.0,0.8; Mt=m1+m2; a0=1.0; e=0.6; rp=a0*(1-e); vp=math.sqrt(Mt*(1+e)/(a0*(1-e)))
    s=[-m2/Mt*rp,0,m1/Mt*rp,0,0,-m2/Mt*vp,0,m1/Mt*vp]
    def f(s):
        x1,y1,x2,y2,vx1,vy1,vx2,vy2=s;dx,dy=x1-x2,y1-y2;r=math.hypot(dx,dy);nn=(dx/r,dy/r)
        k=-factor(nn,(vx1-vx2,vy1-vy2),c)/r**2
        return [vx1,vy1,vx2,vy2,k*m2*nn[0],k*m2*nn[1],-k*m1*nn[0],-k*m1*nn[1]]
    T=2*math.pi*math.sqrt(a0**3/Mt); n=4000; h=T/n; rmax=[]; cur=0
    for i in range(orbits*n):
        s=rk4(f,s,h); r=math.hypot(s[0]-s[2],s[1]-s[3]); cur=max(cur,r)
        if (i+1)%n==0: rmax.append(cur); cur=0
    return (rmax[-1]-rmax[1])/rmax[1]
print(f"Test 11 Hulse-Taylor orbit shrinking:     your rule: farthest separation changed by {semimajor_drift():+.1e} over 40 orbits -> no shrinking")
print(f"                                          Einstein: shrinks (orbit period -2.40e-12 s per s)   measured: matches Einstein to 0.2%")
