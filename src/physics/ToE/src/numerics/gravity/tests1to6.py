# Re-run tests 1-6 for the rule:  pull = G m_i m_j / r^2 * (1 + 3 w^2/c^2 - 6 w_r^2/c^2)
# w = relative velocity, w_r = its component along the line between the two.
import math
def rk4(f,s,h):
    k1=f(s); k2=f([s[i]+h/2*k1[i] for i in range(len(s))])
    k3=f([s[i]+h/2*k2[i] for i in range(len(s))]); k4=f([s[i]+h*k3[i] for i in range(len(s))])
    return [s[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(len(s))]
def factor(n,w,c):          # n: unit vector source->body, w: relative velocity
    w2=sum(x*x for x in w); wr=sum(n[i]*w[i] for i in range(len(n)))
    return 1+3*w2/c**2-6*wr*wr/c**2

# ---- Tests 1 & 4: orbit drift around a fixed mass (Mercury e=0.21-like, Icarus e=0.83) ----
def drift(e,c=160.0,n=200000,orbits=2):
    GM=1.0;a=1.0
    def f(s):
        x,y,vx,vy=s;r=math.hypot(x,y);k=-GM/r**3*factor((x/r,y/r),(vx,vy),c);return [vx,vy,k*x,k*y]
    s=[a*(1-e),0,0,math.sqrt(GM*(1+e)/(a*(1-e)))];T=2*math.pi;h=T/n;ang=[];prd=0;prev=s
    for _ in range(n*orbits+n//2):
        s=rk4(f,s,h);rd=s[0]*s[2]+s[1]*s[3]
        if prd<0<=rd:
            w=-prd/(rd-prd);ang.append(math.atan2(prev[1]+w*(s[1]-prev[1]),prev[0]+w*(s[0]-prev[0])))
        prd=rd;prev=s
    d=[(ang[i+1]-ang[i]+math.pi)%(2*math.pi)-math.pi for i in range(len(ang)-1)]
    return (sum(d)/len(d))/(6*math.pi*GM/(c**2*a*(1-e*e)))
# ---- Tests 2 & 3: light bending and Cassini delay (light = particle at speed c, first order) ----
def light(b,X,c,GM=1.0,n=400000):
    s0=math.asinh(-X[0]/b);s1=math.asinh(X[1]/b);ds=(s1-s0)/n;bend=0;dv=0;dt=0
    for i in range(n):
        s=s0+(i+.5)*ds;x=b*math.sinh(s);dx=b*math.cosh(s)*ds;r=math.hypot(x,b)
        F=-GM/r**2*factor((x/r,b/r),(c,0),c)
        bend+=F*(b/r)*dx/c; dv+=F*(x/r)*dx/c; dt+=-dv/c**2*dx
    return abs(bend/c),dt
# ---- Test 5: two comparable masses, both moving (symmetric rule) ----
def binary(m1=1.0,m2=0.6,c=60.0,e=0.3,n=200000,orbits=3):
    M=m1+m2;a=1.0;rp=a*(1-e);vp=math.sqrt(M*(1+e)/(a*(1-e)))
    s=[-m2/M*rp,0,m1/M*rp,0, 0,-m2/M*vp,0,m1/M*vp]
    def f(s):
        x1,y1,x2,y2,vx1,vy1,vx2,vy2=s;dx,dy=x1-x2,y1-y2;r=math.hypot(dx,dy);nn=(dx/r,dy/r)
        k=-factor(nn,(vx1-vx2,vy1-vy2),c)/r**2
        return [vx1,vy1,vx2,vy2,k*m2*nn[0],k*m2*nn[1],-k*m1*nn[0],-k*m1*nn[1]]
    T=2*math.pi*math.sqrt(a**3/M);h=T/n;ang=[];prd=0;prev=s
    for _ in range(n*orbits+n//2):
        s=rk4(f,s,h);dx,dy=s[0]-s[2],s[1]-s[3];rd=dx*(s[4]-s[6])+dy*(s[5]-s[7])
        if prd<0<=rd:
            pdx,pdy=prev[0]-prev[2],prev[1]-prev[3];w=-prd/(rd-prd)
            ang.append(math.atan2(pdy+w*(dy-pdy),pdx+w*(dx-pdx)))
        prd=rd;prev=s
    d=[(ang[i+1]-ang[i]+math.pi)%(2*math.pi)-math.pi for i in range(len(ang)-1)]
    return (sum(d)/len(d))/(6*math.pi*M/(c**2*a*(1-e*e)))
# ---- Test 6: Moon's orbit twist from moving with Earth around the Sun ----
def moon(years=12,steps_per_day=24,vc=0.01):
    GMs=1.32712e20;GMe=3.986e14;R=1.496e11
    c=None
    # Earth on circular orbit under the rule: V^2/R = GMs/R^2 (1+3V^2/c^2); choose c = V/vc
    V=math.sqrt(GMs/R);c=V/vc
    for _ in range(20): V=math.sqrt(GMs/R*(1+3*V*V/c**2))
    GMeff=V*V*R; om=V/R
    def sunpull(x,v):
        r=math.sqrt(sum(t*t for t in x));nn=[t/r for t in x];k=-GMs/r**2*factor(nn,v,c);return [k*t for t in nn]
    def newt(x):
        r=math.sqrt(sum(t*t for t in x));return [-GMeff*t/r**3 for t in x]
    am=3.844e8;em=0.055;up=math.sqrt(GMe*(1+em)/(am*(1-em)))
    s=[am*(1-em),0,0,0,up,0]   # Moon relative to Earth, in Earth's orbital plane
    def f(st,t):
        u=st[:3];du=st[3:];xE=[R*math.cos(om*t),R*math.sin(om*t),0];vE=[-V*math.sin(om*t),V*math.cos(om*t),0]
        r=math.sqrt(sum(q*q for q in u))
        aE=[-GMe*q/r**3 for q in u]
        xM=[xE[i]+u[i] for i in range(3)];vM=[vE[i]+du[i] for i in range(3)]
        pM=sunpull(xM,vM);pE=sunpull(xE,vE);nM=newt(xM);nE=newt(xE)
        return du+[aE[i]+(pM[i]-pE[i])-(nM[i]-nE[i]) for i in range(3)]
    h=86400/steps_per_day;t=0;N=int(years*365.25*steps_per_day);angs=[];times=[]
    for k in range(N):
        g=lambda st,tt=t: f(st,tt)
        k1=f(s,t);k2=f([s[i]+h/2*k1[i] for i in range(6)],t+h/2);k3=f([s[i]+h/2*k2[i] for i in range(6)],t+h/2);k4=f([s[i]+h*k3[i] for i in range(6)],t+h)
        s=[s[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(6)];t+=h
        if k%(steps_per_day*5)==0:
            x,y,vx,vy=s[0],s[1],s[3],s[4];r=math.hypot(x,y);hz=x*vy-y*vx
            ex=vy*hz/GMe-x/r;ey=-vx*hz/GMe-y/r;angs.append(math.atan2(ey,ex));times.append(t)
    a=[angs[0]]
    for q in angs[1:]: a.append(a[-1]+((q-a[-1]+math.pi)%(2*math.pi)-math.pi))
    n=len(a);mt=sum(times)/n;ma=sum(a)/n
    slope=sum((times[i]-mt)*(a[i]-ma) for i in range(n))/sum((times[i]-mt)**2 for i in range(n))
    pred=1.5*V**3/(c**2*R)
    return slope/pred, pred
print("Test 1  Mercury-like orbit (e=0.21):      drift =",round(drift(0.21),4),"x measured law")
c=1e4; bend,_=light(1.0,(2e4,2e4),c)
print("Test 2  light bending:                     bend  =",round(bend/(4/(c*c)),4),"x measured")
GM=1.32712e20;cc=2.998e8;AU=1.496e11;Rs=6.96e8
d1=light(1.6*Rs,(AU,8.4*AU),cc,GM)[1]; d2=light(10*Rs,(AU,8.4*AU),cc,GM)[1]
print("Test 3  Cassini delay change 10->1.6 Rsun: ", round((d1-d2)*1e6,1),"us vs measured",round(2*GM/cc**3*math.log((10/1.6)**2)*1e6,1),"us")
print("Test 4  Icarus-like orbit (e=0.83):        drift =",round(drift(0.83,n=400000),4),"x measured law")
print("Test 5  two comparable masses (1 : 0.6):   drift =",round(binary(),4),"x Einstein's binary formula")
r,p=moon()
print("Test 6  Moon orbit twist:                  rate  =",round(r,4),"x (3/2)V^3/(c^2 R)  [=19.2 mas/yr at real c]")
