import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./profile.bend as F
import ./positive.bend as N
import ./units.bend as U

# Each pair of moduli supplies both inverses once. Neither the weights
# nor the powers influence this property of the support.
def Across(+p: Nat,xs: F.Sites) -> Type:
  match xs:
    case Nil{}: {0n == 0n : Nat}
    case F.At{+r,_} <> tail:
      ((U.Invertible(p,2n+r) & U.Invertible(2n+r,p)) & Across(p,tail))

def Pairwise(xs: F.Sites) -> Type:
  match xs:
    case Nil{}: {0n == 0n : Nat}
    case F.At{r,_} <> +tail: (Across(2n+r,tail) & Pairwise(tail))

def Aligned(xs: F.Sites,ns: F.Powers) -> Type:
  match xs ns:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case F.At{_,_} <> tail _ <> rest: Aligned(tail,rest)
    case _ _: {False{} == True{} : Bool}

def reuse(-T: Type,+d: Nat,+p: Nat,h: U.Invertible(d,p),
          k: U.Invertible(d,p) -> U.Invertible(d,p) -> T) -> T:
  (+u,rest) = h
  (+n,eq) = rest
  P.duplicate(Nat.mul(d,u),1n+Nat.mul(n,p),eq,T,a => b => k((u,n,a),(u,n,b)))

def duplicate(-T: Type,+p: Nat,+xs: F.Sites,h: Across(p,xs),
              k: Across(p,xs) -> Across(p,xs) -> T) -> T:
  match xs:
    case Nil{}: k({==},{==})
    case F.At{+r,_} <> +tail:
      (both,more) = h
      (left,right) = both
      reuse(T,p,2n+r,left,a => b =>
        reuse(T,2n+r,p,right,c => d =>
          duplicate(T,p,tail,more,e => f => k(((a,c),e),((b,d),f)))))

def twice(-T: Type,+xs: F.Sites,h: Pairwise(xs),k: Pairwise(xs) -> Pairwise(xs) -> T) -> T:
  match xs:
    case Nil{}: k({==},{==})
    case F.At{+r,_} <> +tail:
      (first,more) = h
      duplicate(T,2n+r,tail,first,a => b =>
        twice(T,tail,more,c => d => k((a,c),(b,d))))

def two_three(w: Nat,v: Nat) -> Pairwise([F.At{0n,w},F.At{1n,v}]):
  ((((2n,1n,{==}),(1n,1n,{==})),{==}),({==},{==}))

# u is the product already passed. Keep one inverse of u for each
# remaining modulus.
def Prefix(+u: Nat,xs: F.Sites) -> Type:
  match xs:
    case Nil{}: {0n == 0n : Nat}
    case F.At{r,_} <> tail: (U.Invertible(u,2n+r) & Prefix(u,tail))

def start(+xs: F.Sites) -> Prefix(1n,xs):
  match xs:
    case Nil{}: {==}
    case F.At{+r,_} <> +tail: (U.one(2n+r),start(tail))

# Use each pair in both directions. For the current modulus p, combine
# all the tail factors. For each later modulus, extend its prefix by p^n.
def extend(-T: Type,+p: Nat,+n: Nat,+u: Nat,+xs: F.Sites,+ns: F.Powers,
           h: Across(p,xs),previous: Prefix(u,xs),a: Aligned(xs,ns),
           k: U.Invertible(F.value(xs,ns),p) -> Prefix(Nat.mul(u,N.repeat(p,n)),xs) -> Aligned(xs,ns) -> T) -> T:
  match xs ns:
    case Nil{} Nil{}: k(U.one(p),{==},{==})
    case Nil{} _ <> _: M.impossible(T,a)
    case F.At{_,_} <> _ Nil{}: M.impossible(T,a)
    case F.At{+r,_} <> +tail +m <> +rest:
      (both,more) = h
      (left,right) = both
      (one,later) = previous
      extend(T,p,n,u,tail,rest,more,later,a,b => c => d =>
        k(U.product(N.repeat(2n+r,m),F.value(tail,rest),p,F.power(2n+r,m,p,right),b),
          (U.product(u,N.repeat(p,n),2n+r,one,F.power(p,n,2n+r,left)),c),d))

def walk(+xs: F.Sites,+ns: F.Powers,+u: Nat,h: Pairwise(xs),a: Aligned(xs,ns),
         previous: Prefix(u,xs)) -> F.Units(xs,ns,u):
  match xs ns:
    case Nil{} Nil{}: {==}
    case Nil{} _ <> _: a
    case F.At{_,_} <> _ Nil{}: a
    case F.At{+r,+w} <> +tail +n <> +rest:
      (first,more) = h
      (one,later) = previous
      extend(F.Units(F.At{r,w} <> tail,n <> rest,u),2n+r,n,u,tail,rest,first,later,a,
        b => c => d =>
          (U.product(u,F.value(tail,rest),2n+r,one,b),
           walk(tail,rest,Nat.mul(u,N.repeat(2n+r,n)),more,d,c)))

def units(+xs: F.Sites,+ns: F.Powers,h: Pairwise(xs),a: Aligned(xs,ns)) -> F.Units(xs,ns,1n):
  walk(xs,ns,1n,h,a,start(xs))

def two_sides(+w: Nat,+v: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  (F.Units([F.At{0n,w},F.At{1n,v}],[a,b],1n) & F.Units([F.At{0n,w},F.At{1n,v}],[c,d],1n)):
  +xs: F.Sites = [F.At{0n,w},F.At{1n,v}]
  twice((F.Units(xs,[a,b],1n) & F.Units(xs,[c,d],1n)),xs,two_three(w,v),
    i => j => (units(xs,[a,b],i,{==}),units(xs,[c,d],j,{==})))

# Two equal moduli cannot be certified even with different log weights.
def repeated(-T: Type,+r: Nat,w: Nat,v: Nat,h: Pairwise([F.At{r,w},F.At{r,v}])) -> T:
  (first,_) = h
  (both,_) = first
  (self,_) = both
  U.exclude(T,2n+r,1n,r,self,Equal.sym(Nat,Nat.add(2n+r,0n),2n+r,P.zero(2n+r)))
