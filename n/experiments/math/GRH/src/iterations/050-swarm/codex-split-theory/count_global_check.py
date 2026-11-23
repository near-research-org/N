from pathlib import Path
import numpy as np
from scipy.optimize import minimize_scalar
from contextlib import redirect_stdout
import io
with redirect_stdout(io.StringIO()):
 exec(Path(__file__).with_name('count_density.py').read_text())
def E(d,x,b,l,keep=1,gM=1,gS=1):
 k=2*(11/12-l/4)-1;c=2/(3*k)
 a=1-x*gM;bc=2-c*x*gS;Q=a*bc/(a+bc)
 R=1-d+keep*(5/6-d)*d*Q/(2*(5/6-d+d*Q))
 return -.25+b/6+1.25*l+(.5+l)*d+l*x*d-(1+b+3*l)/2*(1-R)
def wholemax(b,l,**kw):
 def onx(x):
  f=lambda d:-E(d,x,b,l,**kw)
  z=minimize_scalar(f,bounds=(0,5/6),method='bounded',options={'xatol':1e-14})
  return max((E(d,x,b,l,**kw),d,x) for d in [0,5/6,z.x])
 xs=np.linspace(0,.5,101);cs=[onx(x) for x in xs]
 for i in range(1,len(xs)-1):
  if cs[i][0]>=cs[i-1][0] and cs[i][0]>=cs[i+1][0]:
   z=minimize_scalar(lambda x:-onx(x)[0],bounds=(xs[i-1],xs[i+1]),method='bounded',options={'xatol':1e-14})
   cs.append(onx(z.x))
 return max(cs)
for kw in [{'keep':.99},{'keep':.95},{'keep':.75},{'keep':0},{'gM':1.1},{'gS':1.1}]:
 B,d,l,b,k=crit(**kw)
 print(kw,wholemax(float(b),float(l),**kw))
