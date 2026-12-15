import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/positive.bend as N
import ../math/power_laws.bend as W
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./lattice.bend as V
import ./plan_bound.bend as H
import ./table_mass.bend as D
import ./tree_scale.bend as X

# A local denominator may be a proper divisor of a power of q.
type Entry is Data:
  At{exponent: Nat,multiplier: Nat}
def Entries() -> Data: List<&2,Entry>
def aligned(+q: Nat,ls: C.Plan,es: Entries) -> Bool:
  match ls es:
    case Nil{} Nil{}: Nat.is_le(1n,q)
    case C.Cut{d,_} <> rest At{e,m} <> more:
      Nat.is_eq(Nat.mul(m,d),N.repeat(q,e)) && aligned(q,rest,more)
    case _ _: False{}
def degree(es: Entries) -> Nat:
  match es:
    case Nil{}: 0n
    case At{e,_} <> more: Nat.add(e,degree(more))
def factor(es: Entries) -> Nat:
  match es:
    case Nil{}: 1n
    case At{_,m} <> more: Nat.mul(m,factor(more))

def pair(+a: Nat,+b: Nat,+c: Nat,+d: Nat,x: {a == b : Nat},y: {c == d : Nat}) ->
  {Nat.mul(a,c) == Nat.mul(b,d) : Nat}:
  %x : {Nat.mul(a,c) == Nat.mul(_,d) : Nat}
  %y : {Nat.mul(a,c) == Nat.mul(a,_) : Nat}
  {==}

def cleared(+q: Nat,+ls: C.Plan,+es: Entries,h: {aligned(q,ls,es) == True{} : Bool}) ->
  {Nat.mul(factor(es),C.product(ls)) == N.repeat(q,degree(es)) : Nat}:
  match ls es:
    case Nil{} Nil{}: {==}
    case Nil{} +x <> +xs: M.impossible({Nat.mul(factor(x <> xs),1n) == N.repeat(q,degree(x <> xs)) : Nat},h)
    case +y <> +ys Nil{}: M.impossible({Nat.mul(1n,C.product(y <> ys)) == 1n : Nat},h)
    case C.Cut{+d,_} <> +rest At{+e,+m} <> +more:
      +a = factor(more)
      +b = C.product(rest)
      +u = Nat.mul(m,d)
      +v = N.repeat(q,e)
      +l = Nat.mul(Nat.mul(m,a),Nat.mul(d,b))
      %Equal.sym(Nat,N.repeat(q,Nat.add(e,degree(more))),Nat.mul(v,N.repeat(q,degree(more))),
        W.add(q,e,degree(more))) : {l == _ : Nat}
      %W.regroup(m,d,a,b) : {_ == Nat.mul(v,N.repeat(q,degree(more))) : Nat}
      U.both(Nat.is_eq(u,v),aligned(q,rest,more),h,
        {Nat.mul(u,Nat.mul(a,b)) == Nat.mul(v,N.repeat(q,degree(more))) : Nat},one => tail =>
        pair(u,v,Nat.mul(a,b),N.repeat(q,degree(more)),V.equal(u,v,one),cleared(q,rest,more,tail)))

def scale(es: Entries,t: T.Tree) -> T.Tree: X.scale(B.encode(factor(es)),t)

def value(+q: Nat,+ls: C.Plan,+es: Entries,+t: T.Tree,+b: Bool,+i: Nat,+ks: J.Steps,+z: Nat,
          h: {aligned(q,ls,es) == True{} : Bool},
          u: {T.value(b,i,ks,t) == Nat.mul(C.product(ls),z) : Nat}) ->
  {T.value(b,i,ks,scale(es,t)) == Nat.mul(N.repeat(q,degree(es)),z) : Nat}:
  +m = factor(es)
  +d = C.product(ls)
  +l = T.value(b,i,ks,scale(es,t))
  %cleared(q,ls,es,h) : {l == Nat.mul(_,z) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.mul(m,d),z),Nat.mul(m,Nat.mul(d,z)),A.assoc(m,d,z)) : {l == _ : Nat}
  %u : {l == Nat.mul(m,_) : Nat}
  %P.encode(m) : {l == Nat.mul(_,T.value(b,i,ks,t)) : Nat}
  X.value(b,i,ks,B.encode(m),t)

def mass(+es: Entries,+t: T.Tree) ->
  {J.weight(T.paths(scale(es,t))) == Nat.mul(factor(es),J.weight(T.paths(t))) : Nat}:
  +m = factor(es)
  +l = J.weight(T.paths(scale(es,t)))
  %Equal.sym(Nat,J.weight(T.paths(t)),T.total(False{},t),D.amount(False{},t)) : {l == Nat.mul(m,_) : Nat}
  %P.encode(m) : {l == Nat.mul(_,T.total(False{},t)) : Nat}
  %X.mass(B.encode(m),t) : {l == _ : Nat}
  D.amount(False{},scale(es,t))

def uniform(~f: C.Points -> S.Vector,+q: Nat,+ls: C.Plan,+es: Entries,+cap: Nat,
            h: {aligned(q,ls,es) == True{} : Bool},ok: {C.valid(ls) == True{} : Bool},
            fits: {H.small(cap,ls) == True{} : Bool}) ->
  M.Le(J.weight(T.paths(scale(es,C.flat(~f,ls)))),Nat.mul(N.repeat(cap,H.depth(ls)),N.repeat(q,degree(es)))):
  +m = factor(es)
  +d = C.product(ls)
  +a = N.repeat(cap,H.depth(ls))
  +t = C.flat(~f,ls)
  +l = J.weight(T.paths(scale(es,t)))
  +w = J.weight(T.paths(t))
  %cleared(q,ls,es,h) : M.Le(l,Nat.mul(a,_))
  %A.swap(m,a,d) : M.Le(l,_)
  %Equal.sym(Nat,l,Nat.mul(m,w),mass(es,t)) : M.Le(_,Nat.mul(m,Nat.mul(a,d)))
  A.left(m,w,Nat.mul(a,d),H.uniform(~f,ls,cap,ok,fits))
