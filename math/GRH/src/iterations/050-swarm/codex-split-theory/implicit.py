from pathlib import Path
import sympy as s
import mpmath as m
exec(Path(__file__).with_name('sensitivity.py').read_text().split("print('GLOBAL CHECKS')")[0])
d=s.symbols('d')
l=(5-6*d)/(9+18*d);B=s.Rational(11,12)-l/4;k=2*B-1
rr=R(d,s.Rational(1,2),k,s.Rational(5,6))
print('Rdiag',s.factor(rr))
print('Rdiag -2/3',s.factor(rr-s.Rational(2,3)))
print('Rdiag derivative',s.factor(s.diff(rr,d)))
print('Bdiag derivative',s.factor(s.diff(B,d)))
for target in [m.mpf('.8748'),m.mpf('.8749')]:
 for kind in ['eta','z']:
  amount=m.findroot(lambda e:crit(**{kind:e})[0]-target,.001)
  print('target',target,kind,m.nstr(amount,25))
# full finite R-saving optimal b at eta .001 and outside-neighborhood margin
_,dd,ll,bb,kk=crit(eta=mp.mpf('.001'))
print('globalRpoint',*[mp.nstr(t,25) for t in [bb,ll,dd,kk]])
for eps in ['.0001','.00001']:
 eta=mp.mpf(eps)
 print('Rfinite',eps,mp.nstr(crit(eta=eta)[0],25))
