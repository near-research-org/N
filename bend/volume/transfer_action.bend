import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/cofactor.bend as H
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./fixed_mean.bend as W
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./matrix_linear.bend as L
import ./rail_balance.bend as D

# Cancel a positive common denominator after balancing the signed sum.
def cancel(+r: Nat,+x: Nat,+y: Nat,h: {Nat.mul(1n+r,x) == Nat.mul(1n+r,y) : Nat}) ->
  {x == y : Nat}:
  match r:
    case 0n:
      %P.zero(x) : {_ == y : Nat}
      %P.zero(y) : {Nat.add(x,0n) == _ : Nat}
      h
    case 1n+j:
      H.cancel(x,y,j,
        %A.flip(2n+j,x) : {_ == Nat.mul(y,2n+j) : Nat}
        %A.flip(2n+j,y) : {Nat.mul(2n+j,x) == _ : Nat}
        h)

def unscale(+m: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,
            pos: M.Le(1n,m),h: D.Same(Nat.mul(m,a),Nat.mul(m,b),Nat.mul(m,c),Nat.mul(m,d))) ->
  D.Same(a,b,c,d):
  match m:
    case 0n: M.impossible(D.Same(a,b,c,d),pos)
    case 1n++r:
      +m: Nat = 1n+r
      cancel(r,Nat.add(a,d),Nat.add(c,b),
        %Equal.sym(Nat,Nat.mul(m,Nat.add(a,d)),Nat.add(Nat.mul(m,a),Nat.mul(m,d)),P.add_right(m,a,d)) :
          {_ == Nat.mul(m,Nat.add(c,b)) : Nat}
        %Equal.sym(Nat,Nat.mul(m,Nat.add(c,b)),Nat.add(Nat.mul(m,c),Nat.mul(m,b)),P.add_right(m,c,b)) :
          {Nat.add(Nat.mul(m,a),Nat.mul(m,d)) == _ : Nat}
        h)

def Law(+m: Nat,+t: T.Tree,+v: S.Vector,+b: Bool,+i: Nat,+ks: J.Steps) -> Type:
  {T.value(b,i,ks,t) == Nat.mul(m,Q.read(b,i,ks,v)) : Nat}

def Same(+v: S.Vector,+i: Nat,+us: J.Steps,+ks: J.Steps) -> Type:
  D.Same(Q.read(False{},i,us,v),Q.read(True{},i,us,v),Q.read(False{},i,ks,v),Q.read(True{},i,ks,v))

def transfer(+m: Nat,+t: T.Tree,+v: S.Vector,+i: Nat,+us: J.Steps,+ks: J.Steps,
             pos: M.Le(1n,m),h: W.Same(i,us,ks,t),
             p: Law(m,t,v,False{},i,us),n: Law(m,t,v,True{},i,us),
             u: Law(m,t,v,False{},i,ks),w: Law(m,t,v,True{},i,ks)) ->
  Same(v,i,us,ks):
  +a = Q.read(False{},i,us,v)
  +b = Q.read(True{},i,us,v)
  +c = Q.read(False{},i,ks,v)
  +d = Q.read(True{},i,ks,v)
  +x = T.value(False{},i,us,t)
  +y = T.value(True{},i,us,t)
  +z = T.value(False{},i,ks,t)
  unscale(m,a,b,c,d,pos,
    %p : {Nat.add(_,Nat.mul(m,d)) == Nat.add(Nat.mul(m,c),Nat.mul(m,b)) : Nat}
    %n : {Nat.add(x,Nat.mul(m,d)) == Nat.add(Nat.mul(m,c),_) : Nat}
    %u : {Nat.add(x,Nat.mul(m,d)) == Nat.add(_,y) : Nat}
    %w : {Nat.add(x,_) == Nat.add(z,y) : Nat}
    h)

# A direct vector certificate also gives every later linear test.
def image(+m: Nat,+t: T.Tree,+v: S.Vector,+b: Bool,+i: Nat,+ks: J.Steps,
          h: {T.direct(t) == L.mix(L.Scale{B.encode(m)},v,[]) : S.Vector}) ->
  Law(m,t,v,b,i,ks):
  +w: L.Op = L.Scale{B.encode(m)}
  +a = Q.read(b,i,ks,v)
  %Equal.sym(S.Vector,T.direct(t),L.mix(w,v,[]),h) : {Q.read(b,i,ks,_) == Nat.mul(m,a) : Nat}
  %P.encode(m) : {Q.read(b,i,ks,L.mix(w,v,[])) == Nat.mul(_,a) : Nat}
  L.image(w,b,i,ks,v,[])


def direct(+m: Nat,+t: T.Tree,+v: S.Vector,+i: Nat,+us: J.Steps,+ks: J.Steps,
           pos: M.Le(1n,m),h: W.Same(i,us,ks,t),
           +eq: {T.direct(t) == L.mix(L.Scale{B.encode(m)},v,[]) : S.Vector}) ->
  Same(v,i,us,ks):
  transfer(m,t,v,i,us,ks,pos,h,
    image(m,t,v,False{},i,us,eq),image(m,t,v,True{},i,us,eq),
    image(m,t,v,False{},i,ks,eq),image(m,t,v,True{},i,ks,eq))
