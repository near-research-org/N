import mpmath as mp
import numpy as np
from scipy.optimize import minimize_scalar, brentq, minimize
mp.mp.dps=60
A=mp.mpf(5)/6
xi=mp.findroot(lambda d:1188*d**3-2160*d**2+171*d+190,mp.mpf('.38858'))
def l_of(d,z=0,slope=0):return (5+12*z-6*d+12*slope*d)/(9+18*d)
def B_of(l):return mp.mpf(11)/12-l/4
def R(d,x,k,a=A):
 c=2/(3*k);D=3-(1+c)*x;P=(2-c*x)*(1-x);J=(a-d)*D+d*P
 return 1-d+(a-d)*d*P/(2*J)
def crit(eta=0,z=0,slope=0,alpha=A,kfree=None):
 f=lambda d:R(d,mp.mpf('.5'),kfree or 2*B_of(l_of(d,z,slope))-1,alpha)-mp.mpf(2)/3-eta
 d=mp.findroot(f,xi)
 l=l_of(d,z,slope);B=B_of(l);k=kfree or 2*B-1
 Rx=mp.diff(lambda dd:R(dd,mp.mpf('.5'),k,alpha),d)
 h=(mp.mpf('.5')-slope+mp.mpf('1.5')*l)/(-Rx)
 b=2*h-1-3*l
 return B,d,l,b,k
base=crit()
print('BASE B,d,l,b,k=',*[mp.nstr(x,35) for x in base])
for name,param in [('R','eta'),('constant','z'),('slope','slope'),('alpha','alpha')]:
 f=(lambda e:crit(**{param:A-e})[0]) if name=='alpha' else (lambda e:crit(**{param:e})[0])
 print(name,'derivative',mp.nstr(mp.diff(f,0),25),'finite1e-3',(mp.nstr((f(mp.mpf('.001'))-base[0])/mp.mpf('.001'),25)),'B1e-3',mp.nstr(f(mp.mpf('.001')),25))
for k in [mp.mpf('.74'),mp.mpf('.73'),mp.mpf(13)/18]: print('kfree',mp.nstr(k,10),*[mp.nstr(x,25) for x in crit(kfree=k)])

def EE(d,x,b,l,eta=0,z=0,slope=0,alpha=5/6,kfree=None):
 B=11/12-l/4;k=kfree if kfree is not None else max(13/18,2*B-1)
 return -.25-z+b/6+1.25*l+(.5-slope+l)*d+l*x*d-(1+b+3*l)/2*(1-R(d,x,k,alpha)+eta)

def max_rect(b,l,rect,kw):
 da,db,xa,xb=rect
 def overx(x):
  result=minimize_scalar(lambda d:-float(EE(d,x,b,l,**kw)),bounds=(da,db),method='bounded',options={'xatol':1e-14})
  candidates=[(float(EE(d,x,b,l,**kw)),d,x) for d in [da,db,result.x]]
  return max(candidates)
 xgrid=np.linspace(xa,xb,21)
 candidates=[overx(x) for x in xgrid]
 for i in range(1,len(xgrid)-1):
  if candidates[i][0]>=candidates[i-1][0] and candidates[i][0]>=candidates[i+1][0]:
   r=minimize_scalar(lambda x:-overx(x)[0],bounds=(xgrid[i-1],xgrid[i+1]),method='bounded',options={'xatol':1e-12})
   candidates.append(overx(r.x))
 return max(candidates)

print('GLOBAL CHECKS')
for kw in [{},{'eta':.001},{'z':.001},{'slope':.001},{'alpha':5/6-.001}]:
 mkw=dict(kw)
 if 'alpha' in mkw: mkw['alpha']=mp.mpf(5)/6-mp.mpf('.001')
 B,d,l,b,k=crit(**mkw)
 print(kw,max_rect(float(b),float(l),(0,kw.get('alpha',5/6),0,.5),kw))

# Local saved region open; evaluate unchanged boundary limits in complementary rectangles.
def local_max(b,l,eta,win):
 d0=.3886;lo=max(0,d0-win);hi=min(5/6,d0+win);x0=max(0,.5-win)
 rects=[((0,lo,0,.5),{}),((hi,5/6,0,.5),{}),((lo,hi,0,x0),{}),((lo,hi,x0,.5),{'eta':eta})]
 return max(max_rect(b,l,rect,kw) for rect,kw in rects)

def local_opt(eta,win):
 # Exchange constraints: solve finite minimax then locate worst continuous class.
 points=[(float(base[1]),.5,eta),(.3886-win,.5,0),(.3886+win,.5,0),(.3886,.5-win,0),(0,0,0),(5/6,.5,0)]
 init=np.array([float(base[3]),float(base[2])])
 for it in range(16):
  def cons(v):return np.array([-float(EE(d,x,v[0],v[1],eta=save)) for d,x,save in points])
  opt=minimize(lambda v:-v[1],init,method='SLSQP',bounds=[(0,.3),(.15,.2)],constraints={'type':'ineq','fun':cons},options={'ftol':1e-13,'maxiter':100})
  b,l=opt.x
  viol,d,x=local_max(b,l,eta,win)
  if viol<1e-11:break
  inside=(abs(d-.3886)<win-1e-10 and x>.5-win+1e-10)
  points.append((d,x,eta if inside else 0));init=opt.x
 return 11/12-l/4,b,l,viol,d,x,it,opt.success
for win in [.2,.1,.05,.02]:
 vals=local_opt(.001,win)
 print('LOCAL',win,vals,'finite slope',(vals[0]-float(base[0]))/.001)
