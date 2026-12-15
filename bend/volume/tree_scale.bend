import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_slice.bend as G
import ./jet_chain.bend as J
import ./matrix_linear.bend as L

def scale(+w: B.Bits,t: T.Tree) -> T.Tree:
  match t:
    case T.Empty{}: T.Empty{}
    case T.Seed{a,v}: T.Seed{B.mul(w,a),v}
    case T.Sum{x,y}: T.Sum{scale(w,x),scale(w,y)}
    case T.Lift{k,x}: T.Lift{k,scale(w,x)}

def evaluate(+t: T.Tree,+b: Bool,+i: Nat,+ks: J.Steps,+w: B.Bits) ->
  {T.value(b,i,ks,scale(w,t)) == Nat.mul(B.value(w),T.value(b,i,ks,t)) : Nat}:
  match t:
    case T.Empty{}:
      +m = B.value(w)
      %Equal.sym(Nat,T.value(b,i,ks,T.Empty{}),0n,G.empty(b,i,ks)) : {_ == Nat.mul(m,_) : Nat}
      Equal.sym(Nat,Nat.mul(m,0n),0n,A.zero(m))
    case T.Seed{+a,+v}:
      +m = B.value(w)
      +n = B.value(a)
      +z = L.rail(b,S.at(J.run(ks,v),i))
      +l = T.value(b,i,ks,T.Seed{B.mul(w,a),v})
      %Equal.sym(Nat,T.value(b,i,ks,T.Seed{a,v}),Nat.mul(n,z),L.image(L.Scale{a},b,i,ks,v,[])) :
        {l == Nat.mul(m,_) : Nat}
      %A.assoc(m,n,z) : {l == _ : Nat}
      %P.mul(w,a) : {l == Nat.mul(_,z) : Nat}
      L.image(L.Scale{B.mul(w,a)},b,i,ks,v,[])
    case T.Sum{+x,+y}:
      +m = B.value(w)
      +u = T.value(b,i,ks,x)
      +v = T.value(b,i,ks,y)
      +l = T.value(b,i,ks,T.Sum{scale(w,x),scale(w,y)})
      %Equal.sym(Nat,T.value(b,i,ks,T.Sum{x,y}),Nat.add(u,v),G.plus(b,i,ks,x,y)) : {l == Nat.mul(m,_) : Nat}
      %Equal.sym(Nat,Nat.mul(m,Nat.add(u,v)),Nat.add(Nat.mul(m,u),Nat.mul(m,v)),P.add_right(m,u,v)) :
        {l == _ : Nat}
      %evaluate(x,b,i,ks,w) : {l == Nat.add(_,Nat.mul(m,v)) : Nat}
      %evaluate(y,b,i,ks,w) : {l == Nat.add(T.value(b,i,ks,scale(w,x)),_) : Nat}
      G.plus(b,i,ks,scale(w,x),scale(w,y))
    case T.Lift{J.Jet{+k,+a},+x}: evaluate(x,b,i,J.Jet{k,a} <> ks,w)

def value(+b: Bool,+i: Nat,+ks: J.Steps,+w: B.Bits,+t: T.Tree) ->
  {T.value(b,i,ks,scale(w,t)) == Nat.mul(B.value(w),T.value(b,i,ks,t)) : Nat}:
  evaluate(t,b,i,ks,w)

def mass(+w: B.Bits,+t: T.Tree) ->
  {T.total(False{},scale(w,t)) == Nat.mul(B.value(w),T.total(False{},t)) : Nat}:
  match t:
    case T.Empty{}: Equal.sym(Nat,Nat.mul(B.value(w),0n),0n,A.zero(B.value(w)))
    case T.Seed{+a,_}: P.mul(w,a)
    case T.Lift{_,+x}: mass(w,x)
    case T.Sum{+x,+y}:
      +m = B.value(w)
      +u = T.total(False{},x)
      +v = T.total(False{},y)
      +z = T.total(False{},scale(w,y))
      %Equal.sym(Nat,T.total(False{},scale(w,x)),Nat.mul(m,u),mass(w,x)) :
        {Nat.add(_,z) == Nat.mul(m,Nat.add(u,v)) : Nat}
      %Equal.sym(Nat,z,Nat.mul(m,v),mass(w,y)) : {Nat.add(Nat.mul(m,u),_) == Nat.mul(m,Nat.add(u,v)) : Nat}
      Equal.sym(Nat,Nat.mul(m,Nat.add(u,v)),Nat.add(Nat.mul(m,u),Nat.mul(m,v)),P.add_right(m,u,v))

def count(+w: B.Bits,+t: T.Tree) ->
  {T.total(True{},scale(w,t)) == T.total(True{},t) : Nat}:
  match t:
    case T.Empty{}: {==}
    case T.Seed{_,_}: {==}
    case T.Lift{_,+x}: count(w,x)
    case T.Sum{+x,+y}:
      +l = T.total(True{},scale(w,T.Sum{x,y}))
      %count(w,x) : {l == Nat.add(_,T.total(True{},y)) : Nat}
      %count(w,y) : {l == Nat.add(T.total(True{},scale(w,x)),_) : Nat}
      {==}
