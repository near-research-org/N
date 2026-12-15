import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./products.bend as A
import ./positive.bend as N
import ./units.bend as U
import ./local.bend as L
import ./cofactor.bend as C

# 3bf9ddd:nc/nt/grh/short_forms.n, scale_from_prime_lists.
# A site stores its modulus minus two and its log weight. We establish
# equality of the exponent lists before applying any weights.
type Site is Data:
  At{r: Nat,w: Nat}

def Sites() -> Data: List<&2,Site>
def Powers() -> Data: List<&2,Nat>

def read(xs: Sites,+x: B.Bits) -> Powers:
  match xs:
    case Nil{}: []
    case At{r,_} <> tail: L.order(x,r) <> read(tail,x)

def value(xs: Sites,ks: Powers) -> Nat:
  match xs ks:
    case Nil{} Nil{}: 1n
    case At{r,_} <> tail k <> rest: Nat.mul(N.repeat(2n+r,k),value(tail,rest))
    case _ _: 0n

def weight(xs: Sites,ks: Powers) -> Nat:
  match xs ks:
    case At{_,w} <> tail k <> rest: Nat.add(Nat.mul(w,k),weight(tail,rest))
    case _ _: 0n

# u is the product already passed. At each site remove its own
# power, and exhibit an inverse for the entire remaining cofactor.
def Units(xs: Sites,ks: Powers,+u: Nat) -> Type:
  match xs ks:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case At{+r,_} <> +tail +k <> +rest:
      (U.Invertible(Nat.mul(u,value(tail,rest)),2n+r) &
       Units(tail,rest,Nat.mul(u,N.repeat(2n+r,k))))
    case _ _: {False{} == True{} : Bool}

def Complete(+xs: Sites,+x: B.Bits,+ks: Powers) -> Type:
  (M.Le(1n,B.value(x)) & ({B.value(x) == value(xs,ks) : Nat} & Units(xs,ks,1n)))

def walk(+xs: Sites,+ks: Powers,+x: B.Bits,+u: Nat,pos: M.Le(1n,B.value(x)),
         eq: {B.value(x) == Nat.mul(u,value(xs,ks)) : Nat},h: Units(xs,ks,u)) ->
  {read(xs,x) == ks : Powers}:
  match xs ks:
    case Nil{} Nil{}: {==}
    case Nil{} +k <> +rest: M.impossible({read([],x) == k <> rest : Powers},h)
    case +site <> +tail Nil{}: M.impossible({read(site <> tail,x) == [] : Powers},h)
    case At{+r,_} <> +tail +k <> +rest:
      (inv,following) = h
      +v = value(tail,rest)
      +b = N.repeat(2n+r,k)
      +y = Nat.mul(Nat.mul(u,b),v)
      P.duplicate(B.value(x),y,
        %Equal.sym(Nat,y,Nat.mul(u,Nat.mul(b,v)),A.assoc(u,b,v)) : {B.value(x) == _ : Nat} eq,
        {L.order(x,r) <> read(tail,x) == k <> rest : Powers},
        now => next => M.twice(Nat.is_le(1n,B.value(x)),pos,
          {L.order(x,r) <> read(tail,x) == k <> rest : Powers},a => z =>
          %C.exact(x,r,k,Nat.mul(u,v),a,
            %A.rotate(u,b,v) : {B.value(x) == _ : Nat} now,inv) :
            {L.order(x,r) <> read(tail,x) == _ <> rest : Powers}
          %walk(tail,rest,x,Nat.mul(u,b),z,next,following) :
            {L.order(x,r) <> read(tail,x) == L.order(x,r) <> _ : Powers}
          {==}))

def exact(+xs: Sites,+x: B.Bits,+ks: Powers,h: Complete(xs,x,ks)) ->
  {read(xs,x) == ks : Powers}:
  (pos,both) = h
  (eq,inv) = both
  walk(xs,ks,x,1n,pos,
    %Equal.sym(Nat,Nat.add(value(xs,ks),0n),value(xs,ks),P.zero(value(xs,ks))) :
      {B.value(x) == _ : Nat}
    eq,inv)

def unique(+sites: Sites,+x: B.Bits,+ks: Powers,+ms: Powers,
           a: Complete(sites,x,ks),b: Complete(sites,x,ms)) -> {ks == ms : Powers}:
  %exact(sites,x,ks,a) : {_ == ms : Powers}
  exact(sites,x,ms,b)

# For a nonzero fraction x/y the infinite-place reading has the
# numerator sign first. The local readings use the opposite order.
def formula(+xs: Sites,+x: B.Bits,+y: B.Bits,+ns: Powers,+ds: Powers,
            a: Complete(xs,x,ns),b: Complete(xs,y,ds)) ->
  {Nat.add(weight(xs,ns),weight(xs,read(xs,y))) ==
   Nat.add(weight(xs,ds),weight(xs,read(xs,x))) : Nat}:
  %exact(xs,x,ns,a) :
    {Nat.add(weight(xs,_),weight(xs,read(xs,y))) == Nat.add(weight(xs,ds),weight(xs,read(xs,x))) : Nat}
  %exact(xs,y,ds,b) :
    {Nat.add(weight(xs,read(xs,x)),weight(xs,read(xs,y))) == Nat.add(weight(xs,_),weight(xs,read(xs,x))) : Nat}
  P.comm(weight(xs,read(xs,x)),weight(xs,read(xs,y)))

def power(+a: Nat,+k: Nat,+p: Nat,h: U.Invertible(a,p)) -> U.Invertible(N.repeat(a,k),p):
  match k:
    case 0n: U.one(p)
    case 1n+j:
      (+u,pair) = h
      (+n,eq) = pair
      P.duplicate(Nat.mul(a,u),1n+Nat.mul(n,p),eq,U.Invertible(N.repeat(a,1n+j),p),
        x => y => U.product(a,N.repeat(a,j),p,(u,n,x),power(a,j,p,(u,n,y))))

# Outside the support, only one inverse per distinct base is needed.
def Away(xs: Sites,ks: Powers,+p: Nat) -> Type:
  match xs ks:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case At{r,_} <> tail k <> rest:
      match k:
        case 0n: Away(tail,rest,p)
        case 1n+j: (U.Invertible(2n+r,p) & Away(tail,rest,p))
    case _ _: {False{} == True{} : Bool}

def outside_unit(+xs: Sites,+ks: Powers,+p: Nat,h: Away(xs,ks,p)) ->
  U.Invertible(value(xs,ks),p):
  match xs ks:
    case Nil{} Nil{}: U.one(p)
    case Nil{} _ <> _: M.impossible(U.Invertible(0n,p),h)
    case At{_,_} <> _ Nil{}: M.impossible(U.Invertible(0n,p),h)
    case At{+r,_} <> +tail +k <> +rest:
      match k:
        case 0n: U.product(1n,value(tail,rest),p,U.one(p),outside_unit(tail,rest,p,h))
        case 1n+j:
          (a,b) = h
          U.product(N.repeat(2n+r,1n+j),value(tail,rest),p,power(2n+r,1n+j,p,a),
            outside_unit(tail,rest,p,b))

def outside(+xs: Sites,+x: B.Bits,+ks: Powers,+r: Nat,h: Complete(xs,x,ks),inv: Away(xs,ks,2n+r)) ->
  {L.order(x,r) == 0n : Nat}:
  (_,both) = h
  (eq,_) = both
  L.unit(x,r,%Equal.sym(Nat,B.value(x),value(xs,ks),eq) : U.Invertible(_,2n+r)
    outside_unit(xs,ks,2n+r,inv))
