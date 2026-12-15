import Base
import ../adder/binary.bend as B
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_slice.bend as G
import ./combine.bend as C
import ./jet_chain.bend as J
import ./reindex.bend as R

def points(~point: Nat -> Nat -> C.Point,+j: Nat,xs: R.Labels) -> C.Points:
  match xs:
    case Nil{}: []
    case x <> tail: point(j,x) <> points(~point,j,tail)

def layer(~point: Nat -> Nat -> C.Point,j: Nat,d: Nat,xs: R.Labels) -> C.Layer:
  C.Cut{d,points(~point,j,xs)}

# Each summand evaluates the same suffix with its own point on the route.
type Probe is Data:
  At{j: Nat,d: Nat,ls: C.Plan,ps: C.Points,i: Nat,ks: J.Steps}

def term(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,+v: Probe,+b: Bool,+x: Nat) -> Nat:
  match v:
    case At{j,d,ls,ps,i,ks}:
      +p = point(j,x)
      Nat.mul(B.value(C.weight(d,p)),T.value(b,i,ks,C.build(~f,ls,True{},p <> ps)))

def expand(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,+j: Nat,+d: Nat,+xs: R.Labels,
           +ls: C.Plan,+ps: C.Points,+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,C.build(~f,layer(~point,j,d,xs) <> ls,True{},ps)) ==
    R.sum(~Probe,~(term(~f,~point)),At{j,d,ls,ps,i,ks},b,xs) : Nat}:
  match xs:
    case Nil{}: G.empty(b,i,ks)
    case +x <> +tail:
      +p = point(j,x)
      +l = T.value(b,i,ks,C.build(~f,layer(~point,j,d,x <> tail) <> ls,True{},ps))
      %expand(~f,~point,j,d,tail,ls,ps,b,i,ks) : {l == Nat.add(term(~f,~point,At{j,d,ls,ps,i,ks},b,x),_) : Nat}
      C.join(b,i,ks,True{},C.weight(d,p),C.build(~f,ls,True{},p <> ps),
        C.build(~f,layer(~point,j,d,tail) <> ls,True{},ps))

def exchange(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,+j: Nat,+d: Nat,
             +xs: R.Labels,+ys: R.Labels,+ls: C.Plan,+ps: C.Points,+b: Bool,+i: Nat,+ks: J.Steps,
             h: {R.perm(xs,ys) == True{} : Bool}) ->
  {T.value(b,i,ks,C.build(~f,layer(~point,j,d,xs) <> ls,True{},ps)) ==
    T.value(b,i,ks,C.build(~f,layer(~point,j,d,ys) <> ls,True{},ps)) : Nat}:
  +v: Probe = At{j,d,ls,ps,i,ks}
  +l = T.value(b,i,ks,C.build(~f,layer(~point,j,d,xs) <> ls,True{},ps))
  +r = T.value(b,i,ks,C.build(~f,layer(~point,j,d,ys) <> ls,True{},ps))
  %Equal.sym(Nat,r,R.sum(~Probe,~(term(~f,~point)),v,b,ys),expand(~f,~point,j,d,ys,ls,ps,b,i,ks)) : {l == _ : Nat}
  %R.exchange(~Probe,~(term(~f,~point)),v,b,xs,ys,h) : {l == _ : Nat}
  expand(~f,~point,j,d,xs,ls,ps,b,i,ks)
