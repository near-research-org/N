import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/isqrt.bend as I
import ../math/local.bend as L
import ../math/profile.bend as F
import ../math/rational.bend as Q
import ../math/sums.bend as S
import ./places.bend as Z

# Use the same modulus and weight for both signs of a fraction.
def Fees() -> Data: List<&2,Z.Signed>
def Rows() -> Data: List<&2,Z.Place>
def part(positive: Bool,e: Z.Signed) -> Nat:
  match positive:
    case True{}: Z.pos(e)
    case False{}: Z.neg(e)

def charge(k: Nat,w: Nat,n: Nat,e: Nat) -> Nat: Nat.add(Nat.mul(k,Nat.mul(w,n)),e)

# The price is evaluated on the factorization of the rational norm.
def bill(+positive: Bool,+k: Nat,sites: F.Sites,ns: F.Powers,fees: Fees) -> Nat:
  match sites ns fees:
    case F.At{_,w} <> tail n <> rest e <> more:
      Nat.add(charge(k,w,n,part(positive,e)),bill(positive,k,tail,rest,more))
    case _ _ _: 0n

# The local test uses the orders from binary division, independently
# of the factorization. Allow signed budgets at every place.
def accepts(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
            +x: Z.Place,+e: Z.Signed,+q: Q.Q,+k: Nat,+r: Nat,+w: Nat) -> Bool:
  Nat.is_le(Nat.add(a(x),charge(k,w,L.order(L.denominator(q),r),Z.neg(e))),
            Nat.add(b(x),charge(k,w,L.order(L.numerator(q),r),Z.pos(e))))

def Local(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
          sites: F.Sites,xs: Rows,fees: Fees,+q: Q.Q,+k: Nat) -> Type:
  match sites xs fees:
    case Nil{} Nil{} Nil{}: {0n == 0n : Nat}
    case F.At{+r,+w} <> tail +x <> rest +e <> more:
      ({accepts(~a,~b,x,e,q,k,r,w) == True{} : Bool} &
       Local(~a,~b,tail,rest,more,q,k))
    case _ _ _: {False{} == True{} : Bool}

def Total(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
          +sites: F.Sites,+xs: Rows,+fees: Fees,+q: Q.Q,+k: Nat) -> Type:
  M.Le(Nat.add(S.total(~Z.Place,~a,xs),bill(False{},k,sites,F.read(sites,L.denominator(q)),fees)),
       Nat.add(S.total(~Z.Place,~b,xs),bill(True{},k,sites,F.read(sites,L.numerator(q)),fees)))

def pool(+a: Nat,+b: Nat,+u: Nat,+v: Nat,+x: Nat,+y: Nat,+s: Nat,+t: Nat,
         h: M.Le(Nat.add(a,u),Nat.add(b,v)),j: M.Le(Nat.add(x,s),Nat.add(y,t))) ->
  M.Le(Nat.add(Nat.add(a,x),Nat.add(u,s)),Nat.add(Nat.add(b,y),Nat.add(v,t))):
  %P.interchange(a,u,x,s) : M.Le(_,Nat.add(Nat.add(b,y),Nat.add(v,t)))
  %P.interchange(b,v,y,t) : M.Le(Nat.add(Nat.add(a,u),Nat.add(x,s)),_)
  M.sum(Nat.add(a,u),Nat.add(b,v),Nat.add(x,s),Nat.add(y,t),h,j)

def collect(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
            +sites: F.Sites,+xs: Rows,+fees: Fees,+q: Q.Q,+k: Nat,
            h: Local(~a,~b,sites,xs,fees,q,k)) -> Total(~a,~b,sites,xs,fees,q,k):
  match sites xs fees:
    case Nil{} Nil{} Nil{}: {==}
    case F.At{+r,+w} <> +tail +x <> +rest +e <> +more:
      (one,later) = h
      +u = charge(k,w,L.order(L.denominator(q),r),Z.neg(e))
      +v = charge(k,w,L.order(L.numerator(q),r),Z.pos(e))
      pool(a(x),b(x),u,v,S.total(~Z.Place,~a,rest),S.total(~Z.Place,~b,rest),
        bill(False{},k,tail,F.read(tail,L.denominator(q)),more),
        bill(True{},k,tail,F.read(tail,L.numerator(q)),more),one,
        collect(~a,~b,tail,rest,more,q,k,later))
    case Nil{} Nil{} +e <> +more: M.impossible(Total(~a,~b,[],[],e <> more,q,k),h)
    case Nil{} +x <> +rest _: M.impossible(Total(~a,~b,[],x <> rest,fees,q,k),h)
    case F.At{+r,+w} <> +tail Nil{} _:
      M.impossible(Total(~a,~b,F.At{r,w} <> tail,[],fees,q,k),h)
    case F.At{+r,+w} <> +tail +x <> +rest Nil{}:
      M.impossible(Total(~a,~b,F.At{r,w} <> tail,x <> rest,[],q,k),h)

# After summing the local bounds, pay once for the archimedean
# size. The two copies of the auxiliary norm cancel exactly.
def cancel(+a: Nat,+b: Nat,+u: Nat,+v: Nat,+i: Nat,+j: Nat,
           local: M.Le(Nat.add(a,u),Nat.add(b,v)),
           price: M.Le(Nat.add(v,i),Nat.add(u,j))) ->
  M.Le(Nat.add(a,i),Nat.add(b,j)):
  I.cancel(Nat.add(u,v),Nat.add(a,i),Nat.add(b,j),
    %P.comm(v,u) : M.Le(Nat.add(Nat.add(u,v),Nat.add(a,i)),Nat.add(_,Nat.add(b,j)))
    pool(u,v,a,b,v,u,i,j,
      %P.comm(a,u) : M.Le(_,Nat.add(v,b))
      %P.comm(b,v) : M.Le(Nat.add(a,u),_)
      local,price))

def Height(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
           +sites: F.Sites,xs: Rows,i: Nat,j: Nat) -> Type:
  &q:Q.Q -> &k:Nat -> &ns:F.Powers -> &ds:F.Powers -> &fees:Fees ->
    (F.Complete(sites,L.numerator(q),ns) &
     (F.Complete(sites,L.denominator(q),ds) &
      (Local(~a,~b,sites,xs,fees,q,k) &
       M.Le(Nat.add(bill(True{},k,sites,ns,fees),i),
            Nat.add(bill(False{},k,sites,ds,fees),j)))))

def bound(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
          +sites: F.Sites,+xs: Rows,+i: Nat,+j: Nat,h: Height(~a,~b,sites,xs,i,j)) ->
  M.Le(Nat.add(S.total(~Z.Place,~a,xs),i),Nat.add(S.total(~Z.Place,~b,xs),j)):
  (+q,first) = h
  (+k,second) = first
  (+ns,third) = second
  (+ds,fourth) = third
  (+fees,all) = fourth
  (num,rest) = all
  (den,checks) = rest
  (local,price) = checks
  +a0 = S.total(~Z.Place,~a,xs)
  +b0 = S.total(~Z.Place,~b,xs)
  +u = bill(False{},k,sites,ds,fees)
  +v = bill(True{},k,sites,ns,fees)
  cancel(a0,b0,u,v,i,j,
    %F.exact(sites,L.numerator(q),ns,num) : M.Le(Nat.add(a0,u),Nat.add(b0,bill(True{},k,sites,_,fees)))
    %F.exact(sites,L.denominator(q),ds,den) :
      M.Le(Nat.add(a0,bill(False{},k,sites,_,fees)),Nat.add(b0,bill(True{},k,sites,F.read(sites,L.numerator(q)),fees)))
    collect(~a,~b,sites,xs,fees,q,k,local),price)

def Arch(+sites: F.Sites,+xs: Rows,n: Nat,s: Nat,g: Nat,x: Nat) -> Type:
  Height(~Z.jm,~Z.jp,sites,xs,0n,Z.arch(n,s,g,x))

def arch(+sites: F.Sites,+xs: Rows,+n: Nat,+s: Nat,+g: Nat,+x: Nat,
         h: Arch(sites,xs,n,s,g,x)) -> Z.Arch(xs,n,s,g,x):
  %P.zero(S.total(~Z.Place,~Z.jm,xs)) :
    M.Le(_,Nat.add(S.total(~Z.Place,~Z.jp,xs),Z.arch(n,s,g,x)))
  bound(~Z.jm,~Z.jp,sites,xs,0n,Z.arch(n,s,g,x),h)

def Lift(sites: F.Sites,xs: Rows,+d: Nat,g: Nat,l: Nat,rp: Nat,rm: Nat) -> Type:
  Height(~Z.vp,~Z.vm,sites,xs,Nat.mul(d,Nat.add(g,rp)),Nat.mul(d,Nat.add(rm,Nat.mul(2n,l))))

def lift(+sites: F.Sites,+xs: Rows,+d: Nat,+g: Nat,+l: Nat,+rp: Nat,+rm: Nat,
         h: Lift(sites,xs,d,g,l,rp,rm)) -> Z.Lift(xs,d,g,l,rp,rm):
  bound(~Z.vp,~Z.vm,sites,xs,Nat.mul(d,Nat.add(g,rp)),Nat.mul(d,Nat.add(rm,Nat.mul(2n,l))),h)

def Normal(sites: F.Sites,xs: Rows,d: Nat,l: Nat) -> Type:
  Height(~Z.wp,~Z.wm,sites,xs,0n,Nat.mul(d,l))

def normal(+sites: F.Sites,+xs: Rows,+d: Nat,+l: Nat,
           h: Normal(sites,xs,d,l)) -> Z.Normal(xs,d,l):
  %P.zero(S.total(~Z.Place,~Z.wp,xs)) :
    M.Le(_,Nat.add(S.total(~Z.Place,~Z.wm,xs),Nat.mul(d,l)))
  bound(~Z.wp,~Z.wm,sites,xs,0n,Nat.mul(d,l),h)

# For the special case with no local loss, place the auxiliary
# rational norm itself on the two rails, with its exponent k.
def reading(+q: Q.Q,+k: Nat,+r: Nat,+w: Nat) -> Z.Signed:
  Z.Diff{Nat.mul(k,Nat.mul(w,L.order(L.numerator(q),r))),
         Nat.mul(k,Nat.mul(w,L.order(L.denominator(q),r)))}

def opposite(x: Z.Signed) -> Z.Signed:
  match x:
    case Z.Diff{p,m}: Z.Diff{m,p}

# Transport a height to a weaker signed budget without changing
# the rational, its orders, or any of the local inequalities.
def relax(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
          +sites: F.Sites,+xs: Rows,+i: Nat,+j: Nat,+u: Nat,+v: Nat,
          h: Height(~a,~b,sites,xs,i,j),room: M.Le(Nat.add(j,u),Nat.add(i,v))) ->
  Height(~a,~b,sites,xs,u,v):
  (+q,first) = h
  (+k,second) = first
  (+ns,third) = second
  (+ds,fourth) = third
  (+fees,all) = fourth
  (num,rest) = all
  (den,checks) = rest
  (local,price) = checks
  (q,k,ns,ds,fees,(num,(den,(local,
    cancel(bill(True{},k,sites,ns,fees),bill(False{},k,sites,ds,fees),i,j,u,v,price,room)))))
