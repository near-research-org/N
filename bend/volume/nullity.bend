import Base
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ../math/isqrt.bend as I
import ./gains.bend as G
import ./offers.bend as F

# For a block with inverse image of dimension k the gain g satisfies
# k*p + g = v*p. The preimage list is in the same order as the choices.
def Fits(xs: F.Choices,ks: List<&2,Nat>,+p: Nat,+v: Nat) -> Type:
  match xs ks:
    case F.Last{g,_} k <> Nil{}: {Nat.add(Nat.mul(k,p),g) == Nat.mul(v,p) : Nat}
    case F.More{g,_,tail} k <> rest:
      ({Nat.add(Nat.mul(k,p),g) == Nat.mul(v,p) : Nat} & Fits(tail,rest,p,v))
    case _ _: {False{} == True{} : Bool}

def scaled(ks: List<&2,Nat>,+p: Nat) -> Nat:
  match ks:
    case Nil{}: 0n
    case k <> tail: Nat.add(Nat.mul(k,p),scaled(tail,p))

def four(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  +y = Nat.add(Nat.add(a,c),Nat.add(b,d))
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),Nat.add(c,d)),Nat.add(a,Nat.add(b,Nat.add(c,d))),
    P.assoc(a,b,Nat.add(c,d))) : {_ == y : Nat}
  %P.swap(c,b,d) : {Nat.add(a,_) == y : Nat}
  Equal.sym(Nat,y,Nat.add(a,Nat.add(c,Nat.add(b,d))),P.assoc(a,c,Nat.add(b,d)))

def sum(+xs: F.Choices,+ks: List<&2,Nat>,+p: Nat,+v: Nat,h: Fits(xs,ks,p,v)) ->
  {Nat.add(scaled(ks,p),F.total(xs)) == Nat.mul(F.count(xs),Nat.mul(v,p)) : Nat}:
  match xs ks:
    case F.Last{+g,_} +k <> Nil{}:
      +a = Nat.mul(k,p)
      +m = Nat.mul(v,p)
      %Equal.sym(Nat,Nat.add(m,0n),m,P.zero(m)) : {Nat.add(Nat.add(a,0n),g) == _ : Nat}
      %Equal.sym(Nat,Nat.add(a,0n),a,P.zero(a)) : {Nat.add(_,g) == m : Nat}
      h
    case F.More{+g,_,+tail} +k <> +rest:
      (head,remaining) = h
      +a = Nat.mul(k,p)
      +b = scaled(rest,p)
      +d = F.total(tail)
      +w = Nat.add(Nat.add(a,b),Nat.add(g,d))
      %head : {w == Nat.add(_,Nat.mul(F.count(tail),Nat.mul(v,p))) : Nat}
      %sum(tail,rest,p,v,remaining) : {w == Nat.add(Nat.add(a,g),_) : Nat}
      four(a,b,g,d)
    case F.Last{g,r} k <> j <> rest:
      M.impossible({Nat.add(scaled(k <> j <> rest,p),g) == Nat.mul(1n,Nat.mul(v,p)) : Nat},h)
    case F.Last{g,r} Nil{}:
      M.impossible({g == Nat.mul(1n,Nat.mul(v,p)) : Nat},h)
    case F.More{g,r,+tail} Nil{}:
      M.impossible({Nat.add(g,F.total(tail)) == Nat.mul(1n+F.count(tail),Nat.mul(v,p)) : Nat},h)

# Clear denominators in 2*mean(k)/v <= 1 + f/d + 2E/p.
# Here w=2d and x=(d-f)*p-w*E, the live excess.
def Upper(+xs: F.Choices,ks: List<&2,Nat>,+p: Nat,+v: Nat,+w: Nat,x: Nat) -> Type:
  M.Le(Nat.add(Nat.mul(w,scaled(ks,p)),Nat.mul(F.count(xs),Nat.mul(v,x))),
       Nat.mul(w,Nat.mul(F.count(xs),Nat.mul(v,p))))

def mean(+xs: F.Choices,+ks: List<&2,Nat>,+p: Nat,+v: Nat,+w: Nat,+x: Nat,
         rows: Fits(xs,ks,p,v),bound: Upper(xs,ks,p,v,w,x)) ->
  F.Mean(xs,w,Nat.mul(v,x)):
  +a = scaled(ks,p)
  +b = F.total(xs)
  +u = Nat.mul(w,a)
  +z = Nat.mul(F.count(xs),Nat.mul(v,x))
  I.cancel(u,z,Nat.mul(w,b),
    %G.add_right(w,a,b) : M.Le(Nat.add(u,z),_)
    %Equal.sym(Nat,Nat.add(a,b),Nat.mul(F.count(xs),Nat.mul(v,p)),sum(xs,ks,p,v,rows)) :
      M.Le(Nat.add(u,z),Nat.mul(w,_))
    bound)
