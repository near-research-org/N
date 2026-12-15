import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./matrix_linear.bend as L
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./jet_chain.bend as J
import ./sign_orbit.bend as C

# A scalar example with different input, class and translation indices.
def seed(g: Nat) -> S.Vector: [C.num(1n+g,0n)]
def step(x: Nat,j: Nat,g: Nat,h: Nat) -> J.Step:
  +a = Nat.add(1n+x,Nat.add(j,Nat.add(g,Nat.mul(2n,h))))
  J.Jet{Nat.mul(a,a),[[C.num(a,0n)]]}

def expand(ns: T.Levels,ws: T.Support,h: Nat) -> T.Tree: T.build(~seed,~step,ns,ws,0n,h)
def weights() -> T.Support: [B.encode(1n),B.encode(2n)]
def run() -> J.Paths: T.paths(expand([2n,2n],weights(),0n))
def counted(+ns: T.Levels,+ws: T.Support,+h: Nat) ->
  {J.weight(T.paths(expand(ns,ws,h))) == Nat.mul(T.width(ns),T.mass(ws)) : Nat}:
  T.multiplicity(~seed,~step,False{},ns,ws,h)
def check() -> {J.weight(run()) == 12n : Nat}: counted([2n,2n],weights(),0n)

def number(+ns: T.Levels,+ws: T.Support,+h: Nat) ->
  {List.length(&2,J.Path,T.paths(expand(ns,ws,h))) == Nat.mul(T.width(ns),List.length(&2,B.Bits,ws)) : Nat}:
  T.multiplicity(~seed,~step,True{},ns,ws,h)

# For translation 0, stage 0 gives 5 and 11, then 2*5+3*11 = 43.
# For translation 1, it gives 8 and 14, then 3*8+4*14 = 80.
# The weight 2 is charged once, so the total is 43+2*80.
def tree() -> T.Tree: expand([2n,2n],weights(),0n)
def combined() -> {T.read(False{},0n,run()) == 203n : Nat}:
  T.expand(False{},0n,tree())
def eight() -> {List.length(&2,J.Path,run()) == 8n : Nat}: number([2n,2n],weights(),0n)

# The zero-stage case evaluates the seed at the requested endpoint.
def initial() -> {T.read(False{},0n,T.paths(expand([],weights(),2n))) == 9n : Nat}:
  T.expand(False{},0n,expand([],weights(),2n))

# Rectangular maps force forward evaluation. Extract the second
# entry after sending an integer x to [x,-x].
def rectangle(x: Nat,j: Nat,g: Nat,h: Nat) -> J.Step:
  match j:
    case 0n: J.Jet{2n,[[C.num(1n,0n)],[C.num(0n,1n)]]}
    case _: J.Jet{1n,[[C.num(0n,0n),C.num(1n,0n)]]}

def single() -> T.Support: [B.encode(1n)]
def neg() -> T.Tree: T.build(~seed,~rectangle,[1n,1n],single(),0n,0n)
def direct_bound() -> M.Le(S.norm(1n,T.direct(neg())),2n):
  T.bound(1n,neg(),2n,J.certify(1n,T.paths(neg()),{==}),
    T.estimate(~seed,~rectangle,[1n,1n],single(),0n,2n,1n,{==},{==}))

def test(+t: T.Tree,k: Nat,m: Nat,+p: Nat,+n: Nat) -> Bool:
  +xs = T.paths(t)
  +v = S.at(T.direct(t),0n)
  Nat.is_eq(List.length(&2,J.Path,xs),k) && Nat.is_eq(J.weight(xs),m) && J.check(1n,xs) &&
    Nat.is_eq(T.read(False{},0n,xs),p) && Nat.is_eq(T.read(True{},0n,xs),n) &&
    Nat.is_eq(L.rail(False{},v),p) && Nat.is_eq(L.rail(True{},v),n)

def matches() -> Bool:
  test(tree(),8n,12n,203n,0n) && test(expand([],weights(),2n),2n,3n,9n,0n) &&
    test(expand([2n,0n],weights(),1n),0n,0n,0n,0n) &&
    test(expand([2n,2n],[],0n),0n,0n,0n,0n) &&
    test(expand([2n],[B.End{},B.encode(1n)],0n),4n,2n,8n,0n) &&
    test(neg(),1n,1n,0n,1n) &&
    Bool.not(J.check(1n,[J.PathAt{B.encode(1n),seed(0n),[rectangle(0n,1n,0n,0n),rectangle(0n,0n,0n,0n)]}]))
