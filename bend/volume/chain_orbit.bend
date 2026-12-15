import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/power_laws.bend as W
import ../math/products.bend as A
import ./average.bend as Avg
import ./branch_sum.bend as S
import ./gram.bend as G
import ./jet_chain.bend as J
import ./orbit_norm.bend as O
import ./sign_orbit.bend as C
import ./signed_sum.bend as D
import ./square.bend as R

# Splitting a mixed product according to its sign must never lose
# the squared length of the second input.
def last(+negative: Bool,+a: B.Bits,+b: B.Bits) ->
  {O.input(G.Last{negative,a,b}) == R.sq(B.value(b)) : Nat}:
  match negative:
    case False{}: P.mul(b,b)
    case True{}:
      %P.mul(b,b) : {O.input(G.Last{True{},a,b}) == _ : Nat}
      P.add(B.End{},R.norm(b))

def next(+negative: Bool,+a: B.Bits,+b: B.Bits,+rest: G.Paired) ->
  {O.input(G.Next{negative,a,b,rest}) == Nat.add(R.sq(B.value(b)),O.input(rest)) : Nat}:
  match negative:
    case False{}:
      %P.mul(b,b) : {O.input(G.Next{False{},a,b,rest}) == Nat.add(_,O.input(rest)) : Nat}
      P.add(R.norm(b),Avg.sum_right(R.squares(G.split(False{},rest))))
    case True{}:
      +r = Avg.sum_right(R.squares(G.split(False{},rest)))
      %P.mul(b,b) : {O.input(G.Next{True{},a,b,rest}) == Nat.add(_,O.input(rest)) : Nat}
      %P.add(R.norm(b),r) :
        {O.input(G.Next{True{},a,b,rest}) == _ : Nat}
      P.add(B.End{},B.add(R.norm(b),r))

def four(+b: B.Bits) ->
  {R.sq(B.value(B.mul(B.encode(2n),b))) == Nat.mul(4n,R.sq(B.value(b))) : Nat}:
  %Equal.sym(Nat,B.value(B.mul(B.encode(2n),b)),Nat.mul(2n,B.value(b)),P.mul(B.encode(2n),b)) :
    {R.sq(_) == Nat.mul(4n,R.sq(B.value(b))) : Nat}
  W.regroup(2n,B.value(b),2n,B.value(b))

def attach(+neg: Bool,+a: B.Bits,+b: C.Atom,+tail: G.Paired,+z: Nat,
           h: {O.input(tail) == Nat.mul(4n,z) : Nat}) ->
  {O.input(G.Next{neg,a,C.doubled(b),tail}) == Nat.mul(4n,Nat.add(R.sq(D.mag(b)),z)) : Nat}:
  +x = R.sq(D.mag(b))
  +y = O.input(G.Next{neg,a,C.doubled(b),tail})
  %Equal.sym(Nat,Nat.mul(4n,Nat.add(x,z)),Nat.add(Nat.mul(4n,x),Nat.mul(4n,z)),P.add_right(4n,x,z)) :
    {y == _ : Nat}
  %h : {y == Nat.add(Nat.mul(4n,x),_) : Nat}
  %four(C.magnitude(b)) : {y == Nat.add(_,O.input(tail)) : Nat}
  next(neg,a,C.doubled(b),tail)

def length(+a: C.Atom,+b: C.Atom) -> Nat:
  Nat.add(R.sq(D.mag(a)),Nat.add(R.sq(D.mag(b)),R.sq(D.mag(b))))

def measured(+y: C.Point,+a: C.Atom,+b: C.Atom) ->
  {O.input(C.measure(y,C.At{a,b})) == Nat.mul(4n,length(a,b)) : Nat}:
  match y:
    case C.At{+x,+z}:
      +neg = C.relative(z,b)
      +u = C.magnitude(z)
      +v = C.doubled(b)
      +end: G.Paired = G.Last{neg,u,v}
      +s = R.sq(D.mag(b))
      attach(C.relative(x,a),C.magnitude(x),a,G.Next{neg,u,v,end},Nat.add(s,s),
        attach(neg,u,b,end,s,
          %four(C.magnitude(b)) : {O.input(end) == _ : Nat}
          last(neg,u,v)))

# A terminal coordinate vector [b,b,a] represents a+b*s, s^2=-2.
# Its equal coordinates are checked before taking the projection.
def point(+ts: S.Terms) -> C.Point:
  C.At{D.normal(S.sum(2n,ts)),D.normal(S.sum(1n,ts))}

def Twin(+ts: S.Terms) -> Type: {S.sum(0n,ts) == S.sum(1n,ts) : C.Atom}

def link(+ts: S.Terms,+y: C.Point,twin: Twin(ts)) ->
  {O.input(C.measure(y,point(ts))) == Nat.mul(4n,S.energy(3n,ts)) : Nat}:
  +a = S.sum(2n,ts)
  +b = S.sum(1n,ts)
  +c = S.sum(0n,ts)
  +l = O.input(C.measure(y,point(ts)))
  %Equal.sym(Nat,Nat.add(R.sq(D.mag(c)),0n),R.sq(D.mag(c)),P.zero(R.sq(D.mag(c)))) :
    {l == Nat.mul(4n,Nat.add(R.sq(D.mag(a)),Nat.add(R.sq(D.mag(b)),_))) : Nat}
  %Equal.sym(C.Atom,c,b,twin) :
    {l == Nat.mul(4n,Nat.add(R.sq(D.mag(a)),Nat.add(R.sq(D.mag(b)),R.sq(D.mag(_))))) : Nat}
  %D.normal_ok(a) :
    {l == Nat.mul(4n,Nat.add(R.sq(_),Nat.add(R.sq(D.mag(b)),R.sq(D.mag(b))))) : Nat}
  %D.normal_ok(b) :
    {l == Nat.mul(4n,Nat.add(R.sq(D.mag(D.normal(a))),Nat.add(R.sq(_),R.sq(_)))) : Nat}
  measured(y,D.normal(a),D.normal(b))

def value(xs: J.Paths) -> C.Point: point(J.terms(xs))

def Ready(+xs: J.Paths,u: Nat) -> Type:
  (J.Sized(3n,xs) & (Twin(J.terms(xs)) & M.Le(J.budget(xs),Nat.add(J.spread(3n,xs),u))))

def input(+xs: J.Paths,+z: C.Point,+u: Nat,h: Ready(xs,u)) ->
  M.Le(O.input(C.entry(value(xs),z)),Nat.mul(4n,u)):
  (valid,both) = h
  (twins,price) = both
  +ts = J.terms(xs)
  +y = C.project(value(xs),z)
  %Equal.sym(Nat,O.input(C.measure(y,point(ts))),Nat.mul(4n,S.energy(3n,ts)),link(ts,y,twins)) :
    M.Le(_,Nat.mul(4n,u))
  A.left(4n,S.energy(3n,ts),u,J.sharpen(3n,xs,u,valid,price))

def pass(+xs: J.Paths,+ys: J.Paths,+u: Nat,
         first: Ready(xs,u),second: Ready(ys,u),eq: O.Orthogonal(C.orbit(value(xs),value(ys)))) ->
  O.Clears(C.orbit(value(xs),value(ys)),2n,u):
  (eq,({==},(input(xs,value(ys),u,first),(input(ys,value(xs),u,second),{==}))))
