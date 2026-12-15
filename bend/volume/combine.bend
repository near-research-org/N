import Base
import ../adder/binary.bend as B
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_slice.bend as G
import ./cut.bend as K
import ./fixed_sum.bend as F
import ./jet_chain.bend as J
import ./matrix_linear.bend as L
import ./reindex.bend as R
import ./tree_scale.bend as X

# Each entry carries the label of the chosen point, its cover
# multiplicity, and the list of its images, with repetitions.
type Point is Data:
  At{x: Nat,m: Nat,images: R.Labels}
def Points() -> Data: List<&2,Point>
type Layer is Data:
  Cut{d: Nat,points: Points}
def Plan() -> Data: List<&2,Layer>

def images(~front: Nat -> Nat -> Nat,+x: Nat,n: Nat) -> R.Labels:
  match n:
    case 0n: []
    case 1n++j: front(j,x) <> images(~front,x,j)
def points(~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,+c: K.Cut,+r: Nat,xs: R.Labels) -> Points:
  match xs:
    case Nil{}: []
    case +x <> tail:
      At{x,K.count(~back,c,x),images(~front,x,r)} <> points(~front,~back,c,r,tail)
def layer(~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,c: K.Cut,d: Nat) -> Layer:
  match c:
    case K.At{+r,+xs}: Cut{d,points(~front,~back,K.At{r,xs},r,xs)}

def weight(d: Nat,x: Point) -> B.Bits:
  match x:
    case At{_,m,_}: K.weight(d,m)

# A route lists the latest choice first. Leaf data may depend on
# the entire route. 'flat' pushes each coefficient to the leaves.
# 'nested' computes each inner vector before multiplying it.
def apply(flat: Bool,w: B.Bits,t: T.Tree) -> T.Tree:
  match flat:
    case False{}: T.Seed{w,T.direct(t)}
    case True{}: X.scale(w,t)
def build(~f: Points -> S.Vector,ls: Plan,+flat: Bool,+route: Points) -> T.Tree:
  match ls:
    case Nil{}: T.Seed{B.encode(1n),f(route)}
    case Cut{_,Nil{}} <> _: T.Empty{}
    case Cut{+d,+x <> xs} <> +rest:
      T.Sum{apply(flat,weight(d,x),build(~f,rest,flat,x <> route)),
        build(~f,Cut{d,xs} <> rest,flat,route)}
def flat(~f: Points -> S.Vector,ls: Plan) -> T.Tree: build(~f,ls,True{},[])
def nested(~f: Points -> S.Vector,ls: Plan) -> T.Tree: build(~f,ls,False{},[])

def factor(+b: Bool,+i: Nat,+ks: J.Steps,+mode: Bool,+w: B.Bits,+t: T.Tree) ->
  {T.value(b,i,ks,apply(mode,w,t)) == Nat.mul(B.value(w),T.value(b,i,ks,t)) : Nat}:
  match mode:
    case True{}: X.value(b,i,ks,w,t)
    case False{}: L.image(L.Scale{w},b,i,ks,T.direct(t),[])

def join(+b: Bool,+i: Nat,+ks: J.Steps,+mode: Bool,+w: B.Bits,+t: T.Tree,+u: T.Tree) ->
  {T.value(b,i,ks,T.Sum{apply(mode,w,t),u}) ==
    Nat.add(Nat.mul(B.value(w),T.value(b,i,ks,t)),T.value(b,i,ks,u)) : Nat}:
  +l = T.value(b,i,ks,T.Sum{apply(mode,w,t),u})
  %factor(b,i,ks,mode,w,t) : {l == Nat.add(_,T.value(b,i,ks,u)) : Nat}
  G.plus(b,i,ks,apply(mode,w,t),u)

def same(~f: Points -> S.Vector,+ls: Plan,+route: Points,+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,build(~f,ls,True{},route)) == T.value(b,i,ks,build(~f,ls,False{},route)) : Nat}:
  match ls:
    case Nil{}: {==}
    case Cut{_,Nil{}} <> _: {==}
    case Cut{+d,+x <> +xs} <> +rest:
      +tail: Plan = Cut{d,xs} <> rest
      +w = weight(d,x)
      +u = build(~f,rest,False{},x <> route)
      +v = build(~f,tail,False{},route)
      +l = T.value(b,i,ks,build(~f,Cut{d,x <> xs} <> rest,True{},route))
      +r = T.value(b,i,ks,T.Sum{apply(False{},w,u),v})
      %Equal.sym(Nat,r,Nat.add(Nat.mul(B.value(w),T.value(b,i,ks,u)),T.value(b,i,ks,v)),
        join(b,i,ks,False{},w,u,v)) : {l == _ : Nat}
      %same(~f,rest,x <> route,b,i,ks) : {l == Nat.add(Nat.mul(B.value(w),_),T.value(b,i,ks,v)) : Nat}
      %same(~f,tail,route,b,i,ks) : {l == Nat.add(Nat.mul(B.value(w),T.value(b,i,ks,build(~f,rest,True{},x <> route))),_) : Nat}
      join(b,i,ks,True{},w,build(~f,rest,True{},x <> route),build(~f,tail,True{},route))

def product(ls: Plan) -> Nat:
  match ls:
    case Nil{}: 1n
    case Cut{d,_} <> rest: Nat.mul(d,product(rest))

def verified(d: Nat,x: Point) -> Bool:
  match x:
    case At{_,0n,_}: False{}
    case At{_,1n+p,_}: F.exact(d,p)

def exact(+d: Nat,xs: Points) -> Bool:
  match xs:
    case Nil{}: Nat.is_le(1n,d)
    case x <> tail: verified(d,x) && exact(d,tail)

def valid(ls: Plan) -> Bool:
  match ls:
    case Nil{}: True{}
    case Cut{d,xs} <> tail: exact(d,xs) && valid(tail)
