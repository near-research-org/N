import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ./lattice.bend as L
import ./matrix_linear.bend as G
import ./rail_balance.bend as H
import ./sign_orbit.bend as Z
import ./signed_sum.bend as D

# Compare the signed values even when both binary rails carry a common offset.
def pos(x: Z.Atom) -> Nat: G.rail(False{},x)
def neg(x: Z.Atom) -> Nat: G.rail(True{},x)
def same(+x: Z.Atom,+y: Z.Atom) -> Bool:
  Nat.is_eq(Nat.add(pos(x),neg(y)),Nat.add(pos(y),neg(x)))

def diff(+x: Z.Atom,+y: Z.Atom) -> Z.Atom:
  D.reduced(Nat.add(pos(x),neg(y)),Nat.add(neg(x),pos(y)))
def square(+x: Z.Atom) -> Nat: Nat.mul(D.mag(x),D.mag(x))
def distance(+x: Z.Atom,+y: Z.Atom) -> Nat: square(diff(x,y))

def read(+x: Z.Atom,+y: Z.Atom,h: {same(x,y) == True{} : Bool}) ->
  H.Same(pos(x),neg(x),pos(y),neg(y)):
  L.equal(Nat.add(pos(x),neg(y)),Nat.add(pos(y),neg(x)),h)
def reverse(+x: Z.Atom,+y: Z.Atom,h: {same(x,y) == True{} : Bool}) ->
  H.Same(neg(x),pos(x),neg(y),pos(y)):
  %P.comm(pos(y),neg(x)) : {_ == Nat.add(neg(y),pos(x)) : Nat}
  %P.comm(pos(x),neg(y)) : {Nat.add(pos(y),neg(x)) == _ : Nat}
  Equal.sym(Nat,Nat.add(pos(x),neg(y)),Nat.add(pos(y),neg(x)),read(x,y,h))

def congruent(+x: Z.Atom,+y: Z.Atom,+u: Z.Atom,+v: Z.Atom,
              h: {same(x,u) == True{} : Bool},k: {same(y,v) == True{} : Bool}) ->
  {diff(x,y) == diff(u,v) : Z.Atom}:
  H.normal(Nat.add(pos(x),neg(y)),Nat.add(neg(x),pos(y)),
           Nat.add(pos(u),neg(v)),Nat.add(neg(u),pos(v)),
           H.add(pos(x),neg(x),pos(u),neg(u),neg(y),pos(y),neg(v),pos(v),read(x,u,h),reverse(y,v,k)))

# Regroup the subtracted coefficient into a common offset.
def group(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(b,d),Nat.add(a,c)) : Nat}:
  %P.comm(Nat.add(a,c),Nat.add(b,d)) : {Nat.add(Nat.add(a,b),Nat.add(c,d)) == _ : Nat}
  P.interchange(a,b,c,d)
def pair(+u: Z.Atom,+v: Z.Atom,+t: Z.Atom) ->
  {Nat.add(pos(Z.sub(u,t)),neg(Z.sub(v,t))) == Nat.add(Nat.add(neg(t),pos(t)),Nat.add(pos(u),neg(v))) : Nat}:
  match u v t:
    case Z.Diff{+a,_} Z.Diff{_,+c} Z.Diff{+d,+b}:
      +l = Nat.add(B.value(B.add(a,b)),B.value(B.add(c,d)))
      %group(B.value(a),B.value(b),B.value(c),B.value(d)) : {l == _ : Nat}
      %P.add(a,b) : {l == Nat.add(_,Nat.add(B.value(c),B.value(d))) : Nat}
      %P.add(c,d) : {l == Nat.add(B.value(B.add(a,b)),_) : Nat}
      {==}
def cancel(+u: Z.Atom,+v: Z.Atom,+t: Z.Atom) ->
  {diff(Z.sub(u,t),Z.sub(v,t)) == diff(u,v) : Z.Atom}:
  +l = diff(Z.sub(u,t),Z.sub(v,t))
  +c = Nat.add(neg(t),pos(t))
  +a = Nat.add(pos(u),neg(v))
  +b = Nat.add(neg(u),pos(v))
  %H.offset(c,a,b) : {l == _ : Z.Atom}
  %pair(u,v,t) : {l == D.reduced(_,Nat.add(c,b)) : Z.Atom}
  +r = Nat.add(pos(Z.sub(u,t)),neg(Z.sub(v,t)))
  %P.comm(pos(v),neg(u)) : {l == D.reduced(r,Nat.add(c,_)) : Z.Atom}
  %pair(v,u,t) : {l == D.reduced(r,_) : Z.Atom}
  %P.comm(neg(Z.sub(u,t)),pos(Z.sub(v,t))) : {l == D.reduced(r,_) : Z.Atom}
  {==}

def shifted(+x: Z.Atom,+y: Z.Atom,+u: Z.Atom,+v: Z.Atom,+t: Z.Atom,
            h: {same(x,Z.sub(u,t)) == True{} : Bool},k: {same(y,Z.sub(v,t)) == True{} : Bool}) ->
  {distance(x,y) == distance(u,v) : Nat}:
  %cancel(u,v,t) : {distance(x,y) == square(_) : Nat}
  %congruent(x,y,Z.sub(u,t),Z.sub(v,t),h,k) : {distance(x,y) == square(_) : Nat}
  {==}
