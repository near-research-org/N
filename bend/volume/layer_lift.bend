import Base
import ../adder/binary.bend as B
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_slice.bend as G
import ./combine.bend as C
import ./fixed_sum.bend as F
import ./jet_chain.bend as J
import ./rail_balance.bend as D

# A joint leaf is evaluated only when all the labels are known.
# The action may introduce a common offset in the two binary parts.
def test(k: J.Step,x: S.Vector,y: S.Vector) -> Bool:
  F.test(k,F.At{0n,x},F.At{0n,y})

def leaf(+i: Nat,+k: J.Step,+ks: J.Steps,+x: S.Vector,+y: S.Vector,
         h: {test(k,x,y) == True{} : Bool}) ->
  F.Related(i,k,ks,T.Seed{B.encode(1n),x},T.Seed{B.encode(1n),y}):
  F.each(i,k,ks,1n,F.At{0n,x},F.At{0n,y},h)

def empty(+i: Nat,+k: J.Step,+ks: J.Steps) -> F.Related(i,k,ks,T.Empty{},T.Empty{}):
  +us: J.Steps = k <> ks
  +a = T.value(False{},i,us,T.Empty{})
  +b = T.value(True{},i,us,T.Empty{})
  +c = T.value(False{},i,ks,T.Empty{})
  +d = T.value(True{},i,ks,T.Empty{})
  %Equal.sym(Nat,a,0n,G.empty(False{},i,us)) : D.Same(_,b,c,d)
  %Equal.sym(Nat,b,0n,G.empty(True{},i,us)) : D.Same(0n,_,c,d)
  %Equal.sym(Nat,c,0n,G.empty(False{},i,ks)) : D.Same(0n,0n,_,d)
  %Equal.sym(Nat,d,0n,G.empty(True{},i,ks)) : D.Same(0n,0n,0n,_)
  {==}

def branch(w: B.Bits,x: T.Tree,tail: T.Tree) -> T.Tree:
  T.Sum{C.apply(True{},w,x),tail}

def join(+i: Nat,+k: J.Step,+ks: J.Steps,+w: B.Bits,+v: B.Bits,+x: T.Tree,+y: T.Tree,+r: T.Tree,+s: T.Tree,
         eq: {w == v : B.Bits},one: F.Related(i,k,ks,x,y),more: F.Related(i,k,ks,r,s)) ->
  F.Related(i,k,ks,branch(w,x,r),branch(v,y,s)):
  +us: J.Steps = k <> ks
  +m = B.value(w)
  +a = T.value(False{},i,us,x)
  +b = T.value(True{},i,us,x)
  +c = T.value(False{},i,ks,y)
  +d = T.value(True{},i,ks,y)
  +e = T.value(False{},i,us,r)
  +f = T.value(True{},i,us,r)
  +g = T.value(False{},i,ks,s)
  +h = T.value(True{},i,ks,s)
  +l = branch(w,x,r)
  +t = branch(w,y,s)
  +p = Nat.add(Nat.mul(m,a),e)
  +q = Nat.add(Nat.mul(m,b),f)
  +u = Nat.add(Nat.mul(m,c),g)
  +z = Nat.add(Nat.mul(m,d),h)
  %eq : F.Related(i,k,ks,l,branch(_,y,s))
  %Equal.sym(Nat,T.value(False{},i,us,l),p,C.join(False{},i,us,True{},w,x,r)) :
    D.Same(_,T.value(True{},i,us,l),T.value(False{},i,ks,t),T.value(True{},i,ks,t))
  %Equal.sym(Nat,T.value(True{},i,us,l),q,C.join(True{},i,us,True{},w,x,r)) :
    D.Same(p,_,T.value(False{},i,ks,t),T.value(True{},i,ks,t))
  %Equal.sym(Nat,T.value(False{},i,ks,t),u,C.join(False{},i,ks,True{},w,y,s)) :
    D.Same(p,q,_,T.value(True{},i,ks,t))
  %Equal.sym(Nat,T.value(True{},i,ks,t),z,C.join(True{},i,ks,True{},w,y,s)) :
    D.Same(p,q,u,_)
  D.add(Nat.mul(m,a),Nat.mul(m,b),Nat.mul(m,c),Nat.mul(m,d),e,f,g,h,D.scale(m,a,b,c,d,one),more)
