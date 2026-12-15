import Base
import ../math/rational.bend as Q
import ../volume/eliminate.bend as E
import ../volume/mixed.bend as G
import ../volume/field_gram.bend as F
import ../volume/power_basis.bend as P
import ../volume/power_lattice.bend as L
import ./quadratic.bend as X
import ./field_lifts.bend as J
import ./pairings.bend as Y
import ./group.bend as T

# The first coefficient is (1-s)/3 = 1/(1+s). The second is 1.
# At 2 use both coefficients. At 3 follow each simple root.
def all() -> L.View: L.Coefficients{}
def minus() -> L.View: L.RootAt{Q.natural(221n),6n}
def plus() -> L.View: L.RootAt{Q.neg(Q.natural(221n)),6n}
def schedule() -> J.Schedule: [[all(),all()],[minus(),plus()]]
def id() -> G.Matrix: E.identity(2n)
def clear() -> G.Matrix: [[Q.natural(3n),Q.natural(0n)],[Q.natural(0n),Q.natural(1n)]]
def ramified() -> {L.run(P.quad(),0n,all(),2n,F.sample()) == id() : G.Matrix}: {==}
def first() -> {L.run(P.quad(),1n,minus(),2n,F.sample()) == clear() : G.Matrix}: {==}
def second() -> {L.run(P.quad(),1n,plus(),2n,F.sample()) == id() : G.Matrix}: {==}

def at_two() -> L.Solution(P.quad(),0n,all(),2n,F.sample(),id(),0n):
  L.certify(P.quad(),0n,all(),2n,F.sample(),id(),0n,{==})

def at_minus() -> L.Solution(P.quad(),1n,minus(),2n,F.sample(),clear(),1n):
  L.certify(P.quad(),1n,minus(),2n,F.sample(),clear(),1n,{==})

def at_plus() -> L.Solution(P.quad(),1n,plus(),2n,F.sample(),id(),0n):
  L.certify(P.quad(),1n,plus(),2n,F.sample(),id(),0n,{==})

def bar() -> F.Family: F.mirror(F.sample())
def form() -> J.Form: J.Pairing{F.sample(),bar()}
def one() -> P.Row: [Q.natural(1n),Q.natural(0n)]

def base() -> {J.determinant(P.quad(),2n,form(),id(),id()) == X.det() : P.Row}: {==}
def left() -> {J.determinant(P.quad(),2n,form(),clear(),id()) == one() : P.Row}: {==}
def right() -> {J.determinant(P.quad(),2n,form(),id(),clear()) == one() : P.Row}: {==}

def opposite_two() -> {L.run(P.quad(),0n,all(),2n,bar()) == id() : G.Matrix}: {==}
def opposite_minus() -> {L.run(P.quad(),1n,minus(),2n,bar()) == id() : G.Matrix}: {==}
def opposite_plus() -> {L.run(P.quad(),1n,plus(),2n,bar()) == clear() : G.Matrix}: {==}

def reflected_two() -> L.Solution(P.quad(),0n,all(),2n,bar(),id(),0n):
  L.certify(P.quad(),0n,all(),2n,bar(),id(),0n,{==})

def reflected_minus() -> L.Solution(P.quad(),1n,minus(),2n,bar(),id(),0n):
  L.certify(P.quad(),1n,minus(),2n,bar(),id(),0n,{==})

def reflected_plus() -> L.Solution(P.quad(),1n,plus(),2n,bar(),clear(),1n):
  L.certify(P.quad(),1n,plus(),2n,bar(),clear(),1n,{==})

def two() -> J.AtImage(P.quad(),2n,form(),0n,all(),1n,X.above_two()):
  J.submit(P.quad(),2n,form(),0n,all(),1n,X.above_two(),id(),id(),0n,X.det(),
    J.pick(P.quad(),2n,F.sample(),0n,all(),id(),0n,ramified(),at_two()),
    J.pick(P.quad(),2n,bar(),0n,all(),id(),0n,opposite_two(),reflected_two()),base(),{==},{==},{==},{==},{==})

def at_first() -> J.AtImage(P.quad(),2n,form(),1n,minus(),2n,X.minus(1n)):
  J.submit(P.quad(),2n,form(),1n,minus(),2n,X.minus(1n),clear(),id(),0n,one(),
    J.pick(P.quad(),2n,F.sample(),1n,minus(),clear(),1n,first(),at_minus()),
    J.pick(P.quad(),2n,bar(),1n,minus(),id(),0n,opposite_minus(),reflected_minus()),left(),{==},{==},{==},{==},{==})

def at_second() -> J.AtImage(P.quad(),2n,form(),1n,plus(),2n,X.plus(1n)):
  J.submit(P.quad(),2n,form(),1n,plus(),2n,X.plus(1n),id(),clear(),0n,one(),
    J.pick(P.quad(),2n,F.sample(),1n,plus(),id(),0n,second(),at_plus()),
    J.pick(P.quad(),2n,bar(),1n,plus(),clear(),1n,opposite_plus(),reflected_plus()),right(),{==},{==},{==},{==},{==})

def images() -> J.Sources(P.quad(),2n,form(),Y.sites(),schedule(),X.groups(1n,1n)):
  ({==},({==},((two(),(two(),{==})),
    ({==},({==},((at_first(),(at_second(),{==})),{==}))))))

def fits() -> T.Fits(P.degree(P.quad()),X.groups(1n,1n)):
  J.fits(P.quad(),2n,form(),Y.sites(),schedule(),X.groups(1n,1n),images())

def duplicate() -> {J.distinct(1n,[plus(),plus()]) == False{} : Bool}: {==}
def unpaid() -> {L.test(P.quad(),1n,minus(),2n,F.sample(),id(),1n) == False{} : Bool}: {==}
def expensive() -> {L.test(P.quad(),1n,plus(),2n,F.sample(),clear(),0n) == False{} : Bool}: {==}
def different_lengths() -> {J.aligned(J.Pairing{F.sample(),[]}) == False{} : Bool}: {==}
def ragged() -> {L.accepts(P.quad(),0n,all(),2n,
  [[[Q.natural(1n)],[Q.natural(1n),Q.natural(0n)]]]) == False{} : Bool}: {==}
def repeated_root() -> {J.distinct(1n,[minus(),L.RootAt{Q.natural(5n),3n}]) == False{} : Bool}: {==}
