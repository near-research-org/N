import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/order.bend as O
import ../adder/proof.bend as P
import ./positive.bend as N
import ./rational.bend as Q
import ./local.bend as L
import ./profile.bend as F
import ./copowers.bend as C
import ./log_formula.bend as D

# 3bf9ddd:nc/nt/grh/short_forms.n, scale_from_prime_lists.
# Build the positive product by predecessor arithmetic. The proofs
# require an exponent for each site, including sites of order zero.
def word(xs: F.Sites,ns: F.Powers) -> B.Bits:
  match xs ns:
    case F.At{r,_} <> tail n <> rest:
      Q.both(N.power(B.encode(1n+r),n),word(tail,rest))
    case _ _: B.End{}

def scale(+xs: F.Sites,ns: F.Powers,ds: F.Powers) -> Q.Q:
  Q.Ratio{Q.den(word(xs,ns)),B.End{},word(xs,ds)}

def Reconstruction(+xs: F.Sites,+ns: F.Powers) -> Type:
  ({N.value(word(xs,ns)) == F.value(xs,ns) : Nat} & C.Aligned(xs,ns))

def advance(+r: Nat,+w: Nat,+n: Nat,+xs: F.Sites,+ns: F.Powers,h: Reconstruction(xs,ns)) ->
  Reconstruction(F.At{r,w} <> xs,n <> ns):
  (eq,aligned) = h
  +d = B.encode(1n+r)
  +y = word(xs,ns)
  +v = N.value(Q.both(N.power(d,n),y))
  (%eq : {v == Nat.mul(N.repeat(2n+r,n),_) : Nat}
   %P.encode(1n+r) : {v == Nat.mul(N.repeat(1n+_,n),N.value(y)) : Nat}
   %N.power_ok(d,n) : {v == Nat.mul(_,N.value(y)) : Nat}
   N.both(N.power(d,n),y),aligned)

def reconstruct(+xs: F.Sites,+ns: F.Powers,h: C.Aligned(xs,ns)) -> Reconstruction(xs,ns):
  match xs ns:
    case Nil{} Nil{}: ({==},h)
    case Nil{} +n <> +rest: M.impossible(Reconstruction([],n <> rest),h)
    case F.At{+r,+w} <> +tail Nil{}: M.impossible(Reconstruction(F.At{r,w} <> tail,[]),h)
    case F.At{+r,+w} <> +tail +n <> +rest:
      advance(r,w,n,tail,rest,reconstruct(tail,rest,h))

def remove_zero(+a: Nat) -> {Nat.sub(a,0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+k: {==}

def absolute(+x: B.Bits,d: B.Bits) ->
  {B.value(L.numerator(Q.Ratio{x,B.End{},d})) == B.value(x) : Nat}:
  +v = B.value(x)
  +z = B.value(L.numerator(Q.Ratio{x,B.End{},d}))
  %P.zero(v) : {z == _ : Nat}
  %remove_zero(v) : {z == Nat.add(_,0n) : Nat}
  %O.sub_ok(x,B.End{}) : {z == Nat.add(_,0n) : Nat}
  %O.sub_ok(B.End{},x) : {z == Nat.add(B.value(O.sub(x,B.End{})),_) : Nat}
  P.add(O.sub(x,B.End{}),O.sub(B.End{},x))

def numerator(+xs: F.Sites,+ns: F.Powers,+ds: F.Powers) ->
  {B.value(L.numerator(scale(xs,ns,ds))) == N.value(word(xs,ns)) : Nat}:
  %N.exact(word(xs,ns)) : {B.value(L.numerator(scale(xs,ns,ds))) == _ : Nat}
  absolute(Q.den(word(xs,ns)),word(xs,ds))

def certify(+xs: F.Sites,+x: B.Bits,+ns: F.Powers,h: C.Pairwise(xs),
            data: Reconstruction(xs,ns),link: {B.value(x) == N.value(word(xs,ns)) : Nat}) ->
  F.Complete(xs,x,ns):
  (eq,aligned) = data
  +v = B.value(x)
  +w = word(xs,ns)
  P.duplicate(v,N.value(w),link,F.Complete(xs,x,ns),a => b =>
    (%Equal.sym(Nat,v,N.value(w),a) : M.Le(1n,_) M.zero(B.value(w)),
     (%eq : {v == _ : Nat} b,C.units(xs,ns,h,aligned))))

def Complete(+xs: F.Sites,+q: Q.Q,ns: F.Powers,ds: F.Powers) -> Type:
  (F.Complete(xs,L.numerator(q),ns) & F.Complete(xs,L.denominator(q),ds))

def complete(+xs: F.Sites,+ns: F.Powers,+ds: F.Powers,
             h: C.Pairwise(xs),a: C.Aligned(xs,ns),b: C.Aligned(xs,ds)) ->
  Complete(xs,scale(xs,ns,ds),ns,ds):
  +q = scale(xs,ns,ds)
  C.twice(Complete(xs,q,ns,ds),xs,h,u => v =>
    (certify(xs,L.numerator(q),ns,u,reconstruct(xs,ns,a),numerator(xs,ns,ds)),
     certify(xs,L.denominator(q),ds,v,reconstruct(xs,ds,b),N.exact(word(xs,ds)))))

def Orders(+xs: F.Sites,+q: Q.Q,ns: F.Powers,ds: F.Powers) -> Type:
  ({F.read(xs,L.numerator(q)) == ns : F.Powers} &
   {F.read(xs,L.denominator(q)) == ds : F.Powers})

def orders(+xs: F.Sites,+q: Q.Q,+ns: F.Powers,+ds: F.Powers,h: Complete(xs,q,ns,ds)) ->
  Orders(xs,q,ns,ds):
  (a,b) = h
  (F.exact(xs,L.numerator(q),ns,a),F.exact(xs,L.denominator(q),ds,b))

def logarithm(+xs: F.Sites,+q: Q.Q,+ns: F.Powers,+ds: F.Powers,+k: Nat,h: Complete(xs,q,ns,ds)) ->
  D.Formula(xs,L.numerator(q),L.denominator(q),k):
  (a,b) = h
  D.formula(xs,L.numerator(q),L.denominator(q),ns,ds,k,a,b)

def outside(+xs: F.Sites,+q: Q.Q,+ns: F.Powers,+ds: F.Powers,+r: Nat,
            h: Complete(xs,q,ns,ds),u: F.Away(xs,ns,2n+r),v: F.Away(xs,ds,2n+r)) ->
  ({L.order(L.numerator(q),r) == 0n : Nat} & {L.order(L.denominator(q),r) == 0n : Nat}):
  (a,b) = h
  (F.outside(xs,L.numerator(q),ns,r,a,u),F.outside(xs,L.denominator(q),ds,r,b,v))
