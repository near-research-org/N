import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/isqrt.bend as I
import ../math/local.bend as L
import ../math/profile.bend as F
import ../math/rational.bend as Q
import ../math/sums.bend as S
import ../volume/power_basis.bend as B
import ./places.bend as Z
import ./height.bend as V
import ./group.bend as G

# Separate the weighted order (including multiplicity) from the
# allowance for each embedding. Both are signed, in the same units.
type Contribution is Data:
  At{ord: Z.Signed,fee: Z.Signed}

def View() -> Data: List<&2,Contribution>
def order(+x: Contribution) -> Z.Signed:
  match x:
    case At{o,_}: o

def fee(+x: Contribution) -> Z.Signed:
  match x:
    case At{_,e}: e

def op(+x: Contribution) -> Nat: Z.pos(order(x))
def om(+x: Contribution) -> Nat: Z.neg(order(x))
def ep(+x: Contribution) -> Nat: Z.pos(fee(x))
def em(+x: Contribution) -> Nat: Z.neg(fee(x))
def plus(+x: Contribution) -> Nat: Nat.add(op(x),ep(x))
def minus(+x: Contribution) -> Nat: Nat.add(om(x),em(x))
def ps(+x: Contribution) -> {plus(x) == Nat.add(op(x),ep(x)) : Nat}: {==}
def ms(+x: Contribution) -> {minus(x) == Nat.add(om(x),em(x)) : Nat}: {==}

def cost(+ys: View) -> Z.Signed: Z.Diff{S.total(~Contribution,~ep,ys),S.total(~Contribution,~em,ys)}
def up(ys: View) -> Nat: S.total(~Contribution,~plus,ys)
def down(ys: View) -> Nat: S.total(~Contribution,~minus,ys)

def Each(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,xs: V.Rows,ys: View) -> Type:
  match xs ys:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case +x <> rest +y <> more:
      (M.Le(Nat.add(a(x),minus(y)),Nat.add(b(x),plus(y))) & Each(~a,~b,rest,more))
    case _ _: {False{} == True{} : Bool}

def add(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,+xs: V.Rows,+ys: View,
        h: Each(~a,~b,xs,ys)) ->
  M.Le(Nat.add(S.total(~Z.Place,~a,xs),down(ys)),Nat.add(S.total(~Z.Place,~b,xs),up(ys))):
  match xs ys:
    case Nil{} Nil{}: {==}
    case +x <> +rest +y <> +more:
      (one,tail) = h
      V.pool(a(x),b(x),minus(y),plus(y),S.total(~Z.Place,~a,rest),S.total(~Z.Place,~b,rest),
             down(more),up(more),one,add(~a,~b,rest,more,tail))
    case Nil{} +y <> +more: M.impossible(M.Le(down(y <> more),up(y <> more)),h)
    case +x <> +rest Nil{}:
      M.impossible(M.Le(Nat.add(S.total(~Z.Place,~a,x <> rest),0n),
                        Nat.add(S.total(~Z.Place,~b,x <> rest),0n)),h)

# The sum of orders must be the order of the norm. Cross-add to
# support cancellation both between images and within a fraction.
def Link(+ys: View,p: Nat,m: Nat) -> Type:
  {Nat.add(S.total(~Contribution,~op,ys),m) == Nat.add(S.total(~Contribution,~om,ys),p) : Nat}

def swap(+a: Nat,+b: Nat,+p: Nat,+m: Nat,+e: Nat,+f: Nat,
         h: {Nat.add(a,m) == Nat.add(b,p) : Nat}) ->
  M.Le(Nat.add(Nat.add(a,e),Nat.add(m,f)),Nat.add(Nat.add(b,f),Nat.add(p,e))):
  %P.interchange(a,m,e,f) : M.Le(_,Nat.add(Nat.add(b,f),Nat.add(p,e)))
  %P.interchange(b,p,f,e) : M.Le(Nat.add(Nat.add(a,m),Nat.add(e,f)),_)
  %h : M.Le(Nat.add(Nat.add(a,m),Nat.add(e,f)),Nat.add(_,Nat.add(f,e)))
  %P.comm(e,f) : M.Le(Nat.add(Nat.add(a,m),Nat.add(e,f)),Nat.add(Nat.add(a,m),_))
  M.same(Nat.add(Nat.add(a,m),Nat.add(e,f)))

def transfer(+ys: View,+p: Nat,+m: Nat,h: Link(ys,p,m)) ->
  M.Le(Nat.add(up(ys),Nat.add(m,Z.neg(cost(ys)))),Nat.add(down(ys),Nat.add(p,Z.pos(cost(ys))))):
  +a = S.total(~Contribution,~op,ys)
  +b = S.total(~Contribution,~om,ys)
  +e = S.total(~Contribution,~ep,ys)
  +f = S.total(~Contribution,~em,ys)
  %Equal.sym(Nat,up(ys),Nat.add(a,e),S.split(~Contribution,~op,~ep,~plus,~ps,ys)) :
    M.Le(Nat.add(_,Nat.add(m,f)),Nat.add(down(ys),Nat.add(p,e)))
  %Equal.sym(Nat,down(ys),Nat.add(b,f),S.split(~Contribution,~om,~em,~minus,~ms,ys)) :
    M.Le(Nat.add(Nat.add(a,e),Nat.add(m,f)),Nat.add(_,Nat.add(p,e)))
  swap(a,b,p,m,e,f,h)

def linear(~a: @+x:Z.Place -> Nat,+xs: V.Rows) -> Type:
  {S.total(~Z.Place,~a,xs) == a(G.sum(xs)) : Nat}

def Site(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
         xs: V.Rows,e: Z.Signed,+q: Q.Q,+k: Nat,+r: Nat,+w: Nat) -> Type:
  &ys:View ->
    ((linear(~a,xs) & linear(~b,xs)) & (Each(~a,~b,xs,ys) &
      ({cost(ys) == e : Z.Signed} &
       Link(ys,Nat.mul(k,Nat.mul(w,L.order(L.numerator(q),r))),
               Nat.mul(k,Nat.mul(w,L.order(L.denominator(q),r)))))))

def site(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
         +xs: V.Rows,+e: Z.Signed,+q: Q.Q,+k: Nat,+r: Nat,+w: Nat,
         h: Site(~a,~b,xs,e,q,k,r,w)) ->
  {V.accepts(~a,~b,G.sum(xs),e,q,k,r,w) == True{} : Bool}:
  (+ys,data) = h
  (lin,both) = data
  (left,right) = lin
  (each,rest) = both
  (eq,link) = rest
  +p = Nat.mul(k,Nat.mul(w,L.order(L.numerator(q),r)))
  +m = Nat.mul(k,Nat.mul(w,L.order(L.denominator(q),r)))
  %eq : {V.accepts(~a,~b,G.sum(xs),_,q,k,r,w) == True{} : Bool}
  %left : M.Le(Nat.add(_,Nat.add(m,Z.neg(cost(ys)))),Nat.add(b(G.sum(xs)),Nat.add(p,Z.pos(cost(ys)))))
  %right : M.Le(Nat.add(S.total(~Z.Place,~a,xs),Nat.add(m,Z.neg(cost(ys)))),Nat.add(_,Nat.add(p,Z.pos(cost(ys)))))
  V.cancel(S.total(~Z.Place,~a,xs),S.total(~Z.Place,~b,xs),down(ys),up(ys),
      Nat.add(m,Z.neg(cost(ys))),Nat.add(p,Z.pos(cost(ys))),
      add(~a,~b,xs,ys,each),transfer(ys,p,m,link))

def All(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,sites: F.Sites,
        groups: G.Groups,fees: V.Fees,+q: Q.Q,+k: Nat) -> Type:
  match sites groups fees:
    case Nil{} Nil{} Nil{}: {0n == 0n : Nat}
    case F.At{r,w} <> tail xs <> rest e <> more:
      (Site(~a,~b,xs,e,q,k,r,w) & All(~a,~b,tail,rest,more,q,k))
    case _ _ _: {False{} == True{} : Bool}

def project(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
            +sites: F.Sites,
            +groups: G.Groups,+fees: V.Fees,+q: Q.Q,+k: Nat,
            h: All(~a,~b,sites,groups,fees,q,k)) ->
  V.Local(~a,~b,sites,G.totals(groups),fees,q,k):
  match sites groups fees:
    case Nil{} Nil{} Nil{}: h
    case F.At{+r,+w} <> +tail +xs <> +rest +e <> +more:
      (one,later) = h
      (site(~a,~b,xs,e,q,k,r,w,one),project(~a,~b,tail,rest,more,q,k,later))
    case Nil{} Nil{} +e <> +more: M.impossible(V.Local(~a,~b,[],[],e <> more,q,k),h)
    case Nil{} +xs <> +rest _: M.impossible(V.Local(~a,~b,[],G.totals(xs <> rest),fees,q,k),h)
    case F.At{+r,+w} <> +tail Nil{} _:
      M.impossible(V.Local(~a,~b,F.At{r,w} <> tail,[],fees,q,k),h)
    case F.At{+r,+w} <> +tail +xs <> +rest Nil{}:
      M.impossible(V.Local(~a,~b,F.At{r,w} <> tail,G.totals(xs <> rest),[],q,k),h)

# The finite bill separates into the norm and the sum of local fees.
def fees(+sign: Bool,es: V.Fees) -> Nat:
  match es:
    case Nil{}: 0n
    case e <> tail: Nat.add(V.part(sign,e),fees(sign,tail))

def weight(+k: Nat,sites: F.Sites,ns: F.Powers) -> Nat:
  match sites ns:
    case F.At{_,w} <> tail n <> rest:
      Nat.add(Nat.mul(k,Nat.mul(w,n)),weight(k,tail,rest))
    case _ _: 0n

def Aligned(sites: F.Sites,ns: F.Powers,es: V.Fees) -> Type:
  match sites ns es:
    case Nil{} Nil{} Nil{}: {0n == 0n : Nat}
    case F.At{_,_} <> tail _ <> rest _ <> more: Aligned(tail,rest,more)
    case _ _ _: {False{} == True{} : Bool}

def Split(+sign: Bool,+k: Nat,+sites: F.Sites,+ns: F.Powers,+es: V.Fees) -> Type:
  {V.bill(sign,k,sites,ns,es) == Nat.add(weight(k,sites,ns),fees(sign,es)) : Nat}

def split(+sign: Bool,+k: Nat,+sites: F.Sites,+ns: F.Powers,+es: V.Fees,
          h: Aligned(sites,ns,es)) -> Split(sign,k,sites,ns,es):
  match sites ns es:
    case Nil{} Nil{} Nil{}: {==}
    case F.At{+r,+w} <> +tail +n <> +rest +e <> +more:
      +a = Nat.mul(k,Nat.mul(w,n))
      +b = V.part(sign,e)
      +x = weight(k,tail,rest)
      +y = fees(sign,more)
      %Equal.sym(Nat,V.bill(sign,k,tail,rest,more),Nat.add(x,y),split(sign,k,tail,rest,more,h)) :
        {Nat.add(Nat.add(a,b),_) == Nat.add(Nat.add(a,x),Nat.add(b,y)) : Nat}
      P.interchange(a,b,x,y)
    case Nil{} Nil{} +e <> +more: M.impossible(Split(sign,k,[],[],e <> more),h)
    case Nil{} +n <> +rest _: M.impossible(Split(sign,k,[],n <> rest,es),h)
    case F.At{+r,+w} <> +tail Nil{} _:
      M.impossible(Split(sign,k,F.At{r,w} <> tail,[],es),h)
    case F.At{+r,+w} <> +tail +n <> +rest Nil{}:
      M.impossible(Split(sign,k,F.At{r,w} <> tail,n <> rest,[]),h)

# At infinity each log size is bounded by its own allowance. Their
# signed sum agrees with the finite weighted order of the norm.
def Infinity(+ys: View,+p: Nat,+m: Nat) -> Type:
  (S.Both(~Contribution,~em,~op,~ep,~om,ys) & Link(ys,p,m))

def arch(+ys: View,+p: Nat,+m: Nat,h: Infinity(ys,p,m)) ->
  M.Le(Nat.add(p,Z.neg(cost(ys))),Nat.add(m,Z.pos(cost(ys)))):
  (bounds,eq) = h
  +u = S.total(~Contribution,~op,ys)
  +v = S.total(~Contribution,~om,ys)
  +a = Z.neg(cost(ys))
  +b = Z.pos(cost(ys))
  %P.comm(a,p) : M.Le(_,Nat.add(m,b))
  %P.comm(b,m) : M.Le(Nat.add(a,p),_)
  V.cancel(a,b,u,v,p,m,S.bound(~Contribution,~em,~op,~ep,~om,ys,bounds),
    %eq : M.Le(_,Nat.add(u,m)) M.same(Nat.add(u,m)))

def Price(+degree: Nat,+sites: F.Sites,+k: Nat,+ns: F.Powers,+ds: F.Powers,+es: V.Fees,
          i: Nat,j: Nat) -> Type:
  &ys:View ->
    ({List.length(&2,Contribution,ys) == degree : Nat} &
     (Infinity(ys,weight(k,sites,ns),weight(k,sites,ds)) &
      M.Le(Nat.add(Z.pos(cost(ys)),Nat.add(fees(True{},es),i)),
           Nat.add(Z.neg(cost(ys)),Nat.add(fees(False{},es),j)))))

def settle(+sites: F.Sites,+k: Nat,+ns: F.Powers,+ds: F.Powers,+es: V.Fees,
           +i: Nat,+j: Nat,an: Aligned(sites,ns,es),ad: Aligned(sites,ds,es),
           h: M.Le(Nat.add(weight(k,sites,ns),Nat.add(fees(True{},es),i)),
                   Nat.add(weight(k,sites,ds),Nat.add(fees(False{},es),j)))) ->
  M.Le(Nat.add(V.bill(True{},k,sites,ns,es),i),Nat.add(V.bill(False{},k,sites,ds,es),j)):
  +p = weight(k,sites,ns)
  +m = weight(k,sites,ds)
  +a = fees(True{},es)
  +b = fees(False{},es)
  %Equal.sym(Nat,V.bill(True{},k,sites,ns,es),Nat.add(p,a),split(True{},k,sites,ns,es,an)) :
    M.Le(Nat.add(_,i),Nat.add(V.bill(False{},k,sites,ds,es),j))
  %Equal.sym(Nat,V.bill(False{},k,sites,ds,es),Nat.add(m,b),split(False{},k,sites,ds,es,ad)) :
    M.Le(Nat.add(Nat.add(p,a),i),Nat.add(_,j))
  %Equal.sym(Nat,Nat.add(Nat.add(p,a),i),Nat.add(p,Nat.add(a,i)),P.assoc(p,a,i)) :
    M.Le(_,Nat.add(Nat.add(m,b),j))
  %Equal.sym(Nat,Nat.add(Nat.add(m,b),j),Nat.add(m,Nat.add(b,j)),P.assoc(m,b,j)) :
    M.Le(Nat.add(p,Nat.add(a,i)),_)
  h

def pay(+degree: Nat,+sites: F.Sites,+k: Nat,+ns: F.Powers,+ds: F.Powers,+es: V.Fees,
        +i: Nat,+j: Nat,an: Aligned(sites,ns,es),ad: Aligned(sites,ds,es),
        h: Price(degree,sites,k,ns,ds,es,i,j)) ->
  M.Le(Nat.add(V.bill(True{},k,sites,ns,es),i),Nat.add(V.bill(False{},k,sites,ds,es),j)):
  (+ys,both) = h
  (_,rest) = both
  (inf,budget) = rest
  +p = weight(k,sites,ns)
  +m = weight(k,sites,ds)
  +a = fees(True{},es)
  +b = fees(False{},es)
  settle(sites,k,ns,ds,es,i,j,an,ad,
    V.cancel(p,m,Z.neg(cost(ys)),Z.pos(cost(ys)),Nat.add(a,i),Nat.add(b,j),
             arch(ys,p,m,inf),budget))

def Witness(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
            +f: B.Row,+sites: F.Sites,groups: G.Groups,i: Nat,j: Nat) -> Type:
  &t:B.Row -> &q:Q.Q -> &k:Nat -> &ns:F.Powers -> &ds:F.Powers -> &es:V.Fees ->
    ((B.Shape(f,t) & Q.same(B.norm(f,t),q)) &
     ((F.Complete(sites,L.numerator(q),ns) & F.Complete(sites,L.denominator(q),ds)) &
      (All(~a,~b,sites,groups,es,q,k) &
       ((Aligned(sites,ns,es) & Aligned(sites,ds,es)) &
        Price(B.degree(f),sites,k,ns,ds,es,i,j)))))

def descend(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
            +f: B.Row,+sites: F.Sites,+groups: G.Groups,+i: Nat,+j: Nat,
            h: Witness(~a,~b,f,sites,groups,i,j)) ->
  V.Height(~a,~b,sites,G.totals(groups),i,j):
  (_,one) = h
  (+q,two) = one
  (+k,three) = two
  (+ns,four) = three
  (+ds,five) = four
  (+es,data) = five
  (_,checked) = data
  (complete,more) = checked
  (num,den) = complete
  (all,rest) = more
  (aligned,price) = rest
  (an,ad) = aligned
  (q,k,ns,ds,es,(num,(den,(project(~a,~b,sites,groups,es,q,k,all),
    pay(B.degree(f),sites,k,ns,ds,es,i,j,an,ad,price)))))

# Share the degree, groups and weighted primes across all three norms.
def Evidence(+f: B.Row,+sites: F.Sites,+groups: G.Groups,
             +d: Nat,n: Nat,s: Nat,+l: Nat,x: Nat,+g: Nat,rp: Nat,rm: Nat) -> Type:
  (G.Fits(B.degree(f),groups) &
   (Witness(~Z.jm,~Z.jp,f,sites,groups,0n,Z.arch(n,s,g,x)) &
    (Witness(~Z.vp,~Z.vm,f,sites,groups,Nat.mul(d,Nat.add(g,rp)),Nat.mul(d,Nat.add(rm,Nat.mul(2n,l)))) &
     Witness(~Z.wp,~Z.wm,f,sites,groups,0n,Nat.mul(d,l)))))

def Bounds(+sites: F.Sites,+xs: V.Rows,+d: Nat,n: Nat,s: Nat,+l: Nat,x: Nat,+g: Nat,rp: Nat,rm: Nat) -> Type:
  (Z.Local(xs) & (V.Arch(sites,xs,n,s,g,x) &
    (V.Lift(sites,xs,d,g,l,rp,rm) & V.Normal(sites,xs,d,l))))

def bounds(+f: B.Row,+sites: F.Sites,+groups: G.Groups,
           +d: Nat,+n: Nat,+s: Nat,+l: Nat,+x: Nat,+g: Nat,+rp: Nat,+rm: Nat,
           h: Evidence(f,sites,groups,d,n,s,l,x,g,rp,rm)) ->
  Bounds(sites,G.totals(groups),d,n,s,l,x,g,rp,rm):
  (fits,all) = h
  (aux,rest) = all
  (stages,normal) = rest
  (G.collect(B.degree(f),groups,fits),
   (descend(~Z.jm,~Z.jp,f,sites,groups,0n,Z.arch(n,s,g,x),aux),
    (descend(~Z.vp,~Z.vm,f,sites,groups,Nat.mul(d,Nat.add(g,rp)),Nat.mul(d,Nat.add(rm,Nat.mul(2n,l))),stages),
     descend(~Z.wp,~Z.wm,f,sites,groups,0n,Nat.mul(d,l),normal))))

# Finite HeightLe.nonneg. Identical readings on the two sides
# represent log(1). A signed bound j-i for this family must be >= 0.
def nonnegative(~a: @+x:Z.Place -> Nat,+f: B.Row,+sites: F.Sites,+groups: G.Groups,
                +i: Nat,+j: Nat,h: Witness(~a,~a,f,sites,groups,i,j)) -> M.Le(i,j):
  I.cancel(S.total(~Z.Place,~a,G.totals(groups)),i,j,
    V.bound(~a,~a,sites,G.totals(groups),i,j,descend(~a,~a,f,sites,groups,i,j,h)))

def negative_impossible(~a: @+x:Z.Place -> Nat,-T: Type,+f: B.Row,+sites: F.Sites,+groups: G.Groups,
                        h: Witness(~a,~a,f,sites,groups,1n,0n)) -> T:
  M.impossible(T,nonnegative(~a,f,sites,groups,1n,0n,h))
