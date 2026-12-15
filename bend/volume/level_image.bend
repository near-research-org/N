import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/positive.bend as N
import ../math/radix.bend as X
import ./combine.bend as C
import ./finite_image.bend as F
import ./inverses.bend as U
import ./lattice.bend as V
import ./level_rank.bend as L
import ./reindex.bend as R

# A representative gives a row-major list of residue labels,
# indexed by the stage and the cut point. Never drop a repeated code.
def codes(~matrix: Nat -> Nat -> X.Digits,+p: B.Bits,+j: Nat,xs: C.Points) -> R.Labels:
  match xs:
    case Nil{}: []
    case C.At{x,_,_} <> tail: X.code(p,matrix(j,x)) <> codes(~matrix,p,j,tail)
def shape(~matrix: Nat -> Nat -> X.Digits,+j: Nat,+d: Nat,xs: C.Points) -> Bool:
  match xs:
    case Nil{}: True{}
    case C.At{x,_,_} <> tail: Nat.is_eq(X.width(matrix(j,x)),d) && shape(~matrix,j,d,tail)
def check(~matrix: Nat -> Nat -> X.Digits,p: B.Bits,+j: Nat,n: Nat,+xs: C.Points) -> Bool:
  shape(~matrix,j,L.square(n),xs) && F.distinct(codes(~matrix,p,j,xs))

def length(~matrix: Nat -> Nat -> X.Digits,+p: B.Bits,+j: Nat,+xs: C.Points) ->
  {F.size(codes(~matrix,p,j,xs)) == List.length(&2,C.Point,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case C.At{_,_,_} <> +tail:
      Equal.cong(Nat,Nat,n => 1n+n,F.size(codes(~matrix,p,j,tail)),
        List.length(&2,C.Point,tail),length(~matrix,p,j,tail))

def below(~matrix: Nat -> Nat -> X.Digits,+p: B.Bits,+j: Nat,+d: Nat,+xs: C.Points,
          h: {shape(~matrix,j,d,xs) == True{} : Bool}) ->
  {F.below(N.repeat(N.value(p),d),codes(~matrix,p,j,xs)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case C.At{+x,_,_} <> +tail:
      +w = matrix(j,x)
      +a = X.code(p,w)
      +b = N.repeat(N.value(p),d)
      +ys = codes(~matrix,p,j,tail)
      U.both(Nat.is_eq(X.width(w),d),shape(~matrix,j,d,tail),h,{F.below(b,a <> ys) == True{} : Bool},
        one => rest => F.cons(b,a,ys,
          %V.equal(X.width(w),d,one) : M.Le(1n+a,N.repeat(N.value(p),_))
          X.limit(p,w),
          below(~matrix,p,j,d,tail,rest)))

def index(~matrix: Nat -> Nat -> X.Digits,+g: B.Bits,+f: Nat,+j: Nat,+n: Nat,+xs: C.Points,
          h: {check(~matrix,N.power(g,f),j,n,xs) == True{} : Bool}) ->
  M.Le(List.length(&2,C.Point,xs),L.cap(g,f,n)):
  +p = N.power(g,f)
  +ys = codes(~matrix,p,j,xs)
  +d = L.square(n)
  +b = N.repeat(N.value(p),d)
  %length(~matrix,p,j,xs) : M.Le(_,L.cap(g,f,n))
  %L.rewrite(g,f,n) : M.Le(F.size(ys),_)
  U.both(shape(~matrix,j,d,xs),F.distinct(ys),h,M.Le(F.size(ys),b),fit => unique =>
    F.bound(b,ys,unique,below(~matrix,p,j,d,xs,fit)))
