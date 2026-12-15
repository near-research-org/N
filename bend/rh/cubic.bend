import Base
import ../math/rational.bend as Q
import ../math/profile.bend as Sites
import ../volume/mixed.bend as G
import ../volume/power_basis.bend as P
import ../volume/power_lattice.bend as L
import ../volume/field_gram.bend as F
import ./field_lifts.bend as J
import ./places.bend as Z
import ./group.bend as T

# s³ - s + 3 is irreducible over Q and splits completely at 3.
# X has rows (s/3,1) and (1/3,0). Its determinant is -1/3.
def z() -> Q.Q: Q.natural(0n)
def o() -> Q.Q: Q.natural(1n)
def p() -> Q.Q: Q.natural(3n)
def f() -> P.Row: [p(),Q.neg(o()),z()]
def e() -> P.Row: [o(),z(),z()]
def cs() -> F.Family:
  [[[z(),Q.unit(2n),z()],[Q.unit(2n),z(),z()]],[e(),[z(),z(),z()]]]

def form() -> J.Form: J.Pairing{cs(),cs()}

def zero() -> L.View: L.RootAt{z(),1n}
def plus() -> L.View: L.RootAt{o(),1n}
def minus() -> L.View: L.RootAt{Q.neg(o()),1n}
def views() -> J.Views: [zero(),plus(),minus()]
def a() -> G.Matrix: [[o(),z()],[z(),p()]]
def b() -> G.Matrix: [[p(),z()],[Q.neg(o()),o()]]
def c() -> G.Matrix: [[p(),z()],[o(),o()]]

def run(v: L.View) -> G.Matrix: L.run(f(),1n,v,2n,cs())
def first() -> {run(zero()) == a() : G.Matrix}: {==}
def second() -> {run(plus()) == b() : G.Matrix}: {==}
def third() -> {run(minus()) == c() : G.Matrix}: {==}

def at_zero() -> L.Solution(f(),1n,zero(),2n,cs(),a(),1n):
  L.certify(f(),1n,zero(),2n,cs(),a(),1n,{==})
def at_plus() -> L.Solution(f(),1n,plus(),2n,cs(),b(),1n):
  L.certify(f(),1n,plus(),2n,cs(),b(),1n,{==})
def at_minus() -> L.Solution(f(),1n,minus(),2n,cs(),c(),1n):
  L.certify(f(),1n,minus(),2n,cs(),c(),1n,{==})

def wrong_root() -> {L.test(f(),1n,minus(),2n,cs(),b(),1n) == False{} : Bool}: {==}
def wrong_pivot() -> {L.test(f(),1n,plus(),2n,cs(),a(),1n) == False{} : Bool}: {==}

def g0() -> {J.determinant(f(),2n,form(),a(),a()) == e() : P.Row}: {==}
def g1() -> {J.determinant(f(),2n,form(),b(),b()) == e() : P.Row}: {==}
def g2() -> {J.determinant(f(),2n,form(),c(),c()) == e() : P.Row}: {==}

def pivot0() -> J.Chosen(f(),2n,cs(),1n,zero(),a()):
  J.pick(f(),2n,cs(),1n,zero(),a(),1n,first(),at_zero())
def pivot1() -> J.Chosen(f(),2n,cs(),1n,plus(),b()):
  J.pick(f(),2n,cs(),1n,plus(),b(),1n,second(),at_plus())
def pivot2() -> J.Chosen(f(),2n,cs(),1n,minus(),c()):
  J.pick(f(),2n,cs(),1n,minus(),c(),1n,third(),at_minus())

def row(k: Nat) -> Z.Place: Z.At{Z.Diff{0n,2n},Z.Diff{0n,0n},Z.Diff{0n,0n},k}
def group(+k: Nat) -> List<&2,Z.Place>: [row(k),row(k),row(k)]
def table() -> J.Sources(f(),2n,form(),[Sites.At{1n,1n}],[views()],[group(1n)]):
  ({==},({==},((
    J.submit(f(),2n,form(),1n,zero(),1n,row(1n),a(),a(),0n,e(),
      pivot0(),pivot0(),g0(),{==},{==},{==},{==},{==}),
    (J.submit(f(),2n,form(),1n,plus(),1n,row(1n),b(),b(),0n,e(),
      pivot1(),pivot1(),g1(),{==},{==},{==},{==},{==}),
     (J.submit(f(),2n,form(),1n,minus(),1n,row(1n),c(),c(),0n,e(),
      pivot2(),pivot2(),g2(),{==},{==},{==},{==},{==}),{==}))),{==})))

def fits() -> T.Fits(3n,[group(1n)]):
  J.fits(f(),2n,form(),[Sites.At{1n,1n}],[views()],[group(1n)],table())

# A simultaneous coefficient check needs two factors. The
# changed Gram determinant now has strictly positive order.
def both() -> G.Matrix: [[p(),z()],[z(),p()]]
def chosen() -> {run(L.Coefficients{}) == both() : G.Matrix}: {==}
def common() -> L.Solution(f(),1n,L.Coefficients{},2n,cs(),both(),2n):
  L.certify(f(),1n,L.Coefficients{},2n,cs(),both(),2n,{==})
def nine() -> P.Row: [Q.natural(9n),z(),z()]
def larger() -> {J.determinant(f(),2n,form(),both(),both()) == nine() : P.Row}: {==}
def shared() -> J.Chosen(f(),2n,cs(),1n,L.Coefficients{},both()):
  J.pick(f(),2n,cs(),1n,L.Coefficients{},both(),2n,chosen(),common())

def simultaneous() -> J.AtImage(f(),2n,form(),1n,L.Coefficients{},1n,row(2n)):
  J.submit(f(),2n,form(),1n,L.Coefficients{},1n,row(2n),both(),both(),2n,nine(),
    shared(),shared(),larger(),{==},{==},{==},{==},{==})
def one_short() -> {L.check(f(),1n,L.Coefficients{},2n,cs(),1n) == False{} : Bool}: {==}
def too_few_digits() ->
  {L.accepts(f(),1n,zero(),1n,[[[z(),Q.unit(8n),z()]]]) == False{} : Bool}: {==}
def unsafe_zero() ->
  {L.order(f(),1n,zero(),[o(),Q.unit(2n),z()],0n) == False{} : Bool}: {==}
