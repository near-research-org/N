import mpmath as mp
import numpy as np
from scipy.optimize import minimize_scalar
mp.mp.dps=60
alpha=mp.mpf(5)/6
xi=mp.findroot(lambda d:1188*d**3-2160*d**2+171*d+190,mp.mpf('.38858'))
def l_of(d): return (5-6*d)/(9+18*d)
def B_of(l):return mp.mpf(11)/12-l/4
def full_R(d,x,k,keep=1,gM=1,gS=1):
 c=2/(3*k); a=1-x*gM; b=2-c*x*gS;Q=a*b/(a+b)
 loss=(alpha-d)*d*Q/(2*(alpha-d+d*Q))
 return 1-d+keep*loss

def crit(keep=1,gM=1,gS=1):
 f=lambda d:full_R(d,mp.mpf('.5'),2*B_of(l_of(d))-1,keep,gM,gS)-mp.mpf(2)/3
 d=mp.findroot(f,xi)
 l=l_of(d);B=B_of(l);k=2*B-1
 Rder=mp.diff(lambda dd:full_R(dd,mp.mpf('.5'),k,keep,gM,gS),d)
 h=(mp.mpf('.5')+mp.mpf('1.5')*l)/(-Rder)
 b=2*h-1-3*l
 return B,d,l,b,k
base=crit()
print('density')
for keep in ['1','.99','.95','.9','.75','.5','0']:
 print(keep,*[mp.nstr(v,30) for v in crit(keep=mp.mpf(keep))])
print('moment x=1/2 saddle; full-continuum inverse-length correction is in moment_interior.py')
for key in ['gM','gS']:
 for frac in ['.01','.1']:
  kw={key:1+mp.mpf(frac)}
  print(key,frac,*[mp.nstr(v,25) for v in crit(**kw)],'deltaB',mp.nstr(crit(**kw)[0]-base[0],25))
B,d,l,b,k=base;x=mp.mpf('.5');c=2/(3*k)
a=1-x;bcoef=2-c*x;Q=a*bcoef/(a+bcoef)
loss=full_R(d,x,k)-(1-d)
gamma=bcoef/(a+bcoef)
beta=(alpha-d)/(alpha-d+d*Q)
eta=mp.mpf('.01')*loss/(gamma*beta)
t=1+d*Q/(2*(alpha-d+d*Q));r=(bcoef*t+a-bcoef/2)/(a+bcoef)
print('critical c,a,bcoef,Q,loss,gamma,beta,net,eta1percent,t,r,m',*[mp.nstr(v,30) for v in [c,a,bcoef,Q,loss,gamma,beta,gamma*beta,eta,t,r,t-r]])
for key in ['gM','gS']:
 for frac in ['.01','.1']:
  rr=full_R(d,x,k,**{key:1+mp.mpf(frac)})
  print('fixedcritical',key,frac,mp.nstr(rr,30),'deltaR',mp.nstr(rr-full_R(d,x,k),30))
# Required eta at the actual 1%-reduced-loss optimum, rather than original point.
B1,d1,l1,b1,k1=crit(keep=mp.mpf('.99'))
a1=mp.mpf('.5');bc1=2-1/(3*k1);Q1=a1*bc1/(a1+bc1)
loss1=full_R(d1,x,k1)-(1-d1)
fac1=(bc1/(a1+bc1))*(alpha-d1)/(alpha-d1+d1*Q1)
print('onepercentnewpoint',*[mp.nstr(v,30) for v in [B1,d1,k1,loss1,fac1,mp.mpf('.01')*loss1/fac1]])
