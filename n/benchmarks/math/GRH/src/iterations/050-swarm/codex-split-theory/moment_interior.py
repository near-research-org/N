from pathlib import Path
from contextlib import redirect_stdout
import io
with redirect_stdout(io.StringIO()):exec(Path(__file__).with_name('count_global_check.py').read_text())
def ldx(d,x):return (5-6*d)/(9+12*d*(1+x))
def critical_eq(d,x):
 l=ldx(d,x);k=2*B_of(l)-1
 rr=full_R(d,x,k,gM=mp.mpf('1.1'))
 rd=mp.diff(lambda dd:full_R(dd,x,k,gM=mp.mpf('1.1')),d)
 rx=mp.diff(lambda xx:full_R(d,xx,k,gM=mp.mpf('1.1')),x)
 h=-(mp.mpf('.5')+l*(1+x))/rd
 return rr-mp.mpf(2)/3,l*d+h*rx
d,x=mp.findroot(critical_eq,(mp.mpf('.378'),mp.mpf('.483')))
l=ldx(d,x);B=B_of(l);k=2*B-1
rd=mp.diff(lambda dd:full_R(dd,x,k,gM=mp.mpf('1.1')),d)
h=-(mp.mpf('.5')+l*(1+x))/rd;b=2*h-1-3*l
print('gM1.1interior B,d,x,l,b,k=',*[mp.nstr(t,35) for t in [B,d,x,l,b,k]])
print('fullcontinuummax',wholemax(float(b),float(l),gM=1.1))
print('deltaB',mp.nstr(B-base[0],35))
