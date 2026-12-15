import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./affine_character.bend as A
import ./character.bend as H
import ./character_basis.bend as D
import ./cyclic.bend as C
import ./dual.bend as R
import ./fourier.bend as F
import ./pairing.bend as V
import ./products.bend as P
import ./weyl_loop.bend as L

# The last entry at a split level has one residue per place.
def units(+p: B.Bits,t: V.Vec) -> Bool:
  match t:
    case Nil{}: True{}
    case a <> tail: F.unit(p,C.red(p,a)) && units(p,tail)

def Zero(+p: B.Bits,+t: V.Vec) -> Type:
  &i:Nat -> (M.Le(1n+i,L.width(t)) & {C.red(p,D.coordinate(t,i)) == 0n : Nat})

def lift(+p: B.Bits,+a: Nat,+t: V.Vec,z: Zero(p,t)) -> Zero(p,a <> t):
  (i,h) = z
  (1n+i,h)

def nonunit(+p: B.Bits,+x: Nat,field: {F.field(p) == True{} : Bool},
            b: M.Le(x,B.value(p)),h: {F.unit(p,x) == False{} : Bool}) -> {x == 0n : Nat}:
  match x:
    case 0n: {==}
    case 1n++i:
      M.impossible({1n+i == 0n : Nat},%h : {_ == True{} : Bool}
        F.nonzero(p,1n+i,[],field,b,{==},{==}))

def missing(+p: B.Bits,+t: V.Vec,+field: {F.field(p) == True{} : Bool},
            h: {units(p,t) == False{} : Bool}) -> Zero(p,t):
  match t:
    case Nil{}: M.impossible(Zero(p,[]),Equal.sym(Bool,True{},False{},h))
    case +a <> +tail:
      +u = F.unit(p,C.red(p,a))
      F.decide(u,Zero(p,a <> tail),
        q => lift(p,a,tail,missing(p,tail,field,%q : {(_ && units(p,tail)) == False{} : Bool} h)),
        r => (0n,M.zero(L.width(tail)),nonunit(p,C.red(p,a),field,C.bound(p,a),r)))

def at_index(+p: B.Bits,+t: V.Vec,+i: Nat,h: {units(p,t) == True{} : Bool},b: M.Le(1n+i,L.width(t))) ->
  {F.unit(p,C.red(p,D.coordinate(t,i))) == True{} : Bool}:
  match t i:
    case Nil{} +j: M.impossible({F.unit(p,C.red(p,0n)) == True{} : Bool},b)
    case +a <> +tail 0n:
      +u = F.unit(p,C.red(p,a))
      F.both(u,units(p,tail),h,{u == True{} : Bool},q => _ => q)
    case +a <> +tail 1n++j:
      F.both(F.unit(p,C.red(p,a)),units(p,tail),h,{F.unit(p,C.red(p,D.coordinate(tail,j))) == True{} : Bool},
        _ => q => at_index(p,tail,j,q,b))

def reject(+p: B.Bits,+t: V.Vec,+i: Nat,b: M.Le(1n+i,L.width(t)),
           z: {C.red(p,D.coordinate(t,i)) == 0n : Nat}) -> {units(p,t) == False{} : Bool}:
  F.decide(units(p,t),{units(p,t) == False{} : Bool},
    h => M.impossible({units(p,t) == False{} : Bool},
      %C.small(p,0n,M.zero(B.value(p))) : {F.one_at(_) == True{} : Bool}
      %z : {F.unit(p,_) == True{} : Bool}
      at_index(p,t,i,h,b)),
    q => q)

# A scalar supported at one place acts identically at all the others.
def scale(p: B.Bits,i: Nat,u: Nat,x: V.Vec) -> V.Vec:
  match i x:
    case _ Nil{}: []
    case 0n a <> tail: C.red(p,Nat.mul(u,a)) <> tail
    case 1n+j a <> tail: a <> scale(p,j,u,tail)

def fix_zero(+p: B.Bits,+u: Nat,+a: Nat,+b: Nat,h: {F.unit(p,u) == True{} : Bool},
             +z: {C.red(p,b) == 0n : Nat}) ->
  {H.hit(C.red(p,C.red(p,Nat.mul(u,a))),C.red(p,b)) == H.hit(C.red(p,a),C.red(p,b)) : Nat}:
  +v = F.inv(p,u)
  +x = C.red(p,a)
  +y = C.red(p,b)
  +r = Nat.mul(u,a)
  %Equal.sym(Nat,C.red(p,C.red(p,r)),C.red(p,r),C.small(p,C.red(p,r),C.bound(p,r))) : {H.hit(_,y) == H.hit(x,y) : Nat}
  %C.mul_right(p,u,a) : {H.hit(_,y) == H.hit(x,y) : Nat}
  %Equal.sym(Nat,y,0n,z) : {H.hit(C.red(p,Nat.mul(u,x)),_) == H.hit(x,y) : Nat}
  %C.small(p,0n,M.zero(B.value(p))) : {H.hit(C.red(p,Nat.mul(u,x)),_) == H.hit(x,y) : Nat}
  %P.zero(u) : {H.hit(C.red(p,Nat.mul(u,x)),C.red(p,_)) == H.hit(x,y) : Nat}
  %z : {H.hit(C.red(p,Nat.mul(u,x)),C.red(p,Nat.mul(u,_))) == H.hit(x,y) : Nat}
  Equal.sym(Nat,H.hit(x,y),H.hit(C.red(p,Nat.mul(u,x)),C.red(p,Nat.mul(u,y))),
    A.preserve(p,v,u,x,y,%P.flip(u,v) : {C.red(p,_) == 1n : Nat}
      F.valid(C.red(p,Nat.mul(u,v)),h),C.bound(p,a),C.bound(p,b)))

def invariant(+p: B.Bits,+i: Nat,+u: Nat,+x: V.Vec,+t: V.Vec,h: {F.unit(p,u) == True{} : Bool},
              z: {C.red(p,D.coordinate(t,i)) == 0n : Nat}) ->
  {R.same(p,scale(p,i,u,x),t) == R.same(p,x,t) : Bool}:
  match i x t:
    case _ Nil{} _: {==}
    case 0n _ <> _ Nil{}: {==}
    case 1n+j _ <> _ Nil{}: {==}
    case 0n +a <> +xs +b <> +ts:
      %fix_zero(p,u,a,b,h,z) : {R.same(p,scale(p,0n,u,a <> xs),b <> ts) == (F.one_at(_) && R.same(p,xs,ts)) : Bool}
      {==}
    case 1n++j +a <> +xs +b <> +ts:
      %invariant(p,j,u,xs,ts,h,z) : {R.same(p,scale(p,1n+j,u,a <> xs),b <> ts) ==
        (F.one_at(H.hit(C.red(p,a),C.red(p,b))) && _) : Bool}
      {==}
