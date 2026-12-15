import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./fixed_sum.bend as F
import ./inverses.bend as U
import ./lattice.bend as V
import ./reindex.bend as R

# Points in the cut are labels. The r representatives are numbered
# 0 through r-1. back(k,t) is the inverse image of t under k.
type Cut is Data:
  At{r: Nat,points: R.Labels}
def keep(b: Bool,j: Nat,tail: R.Labels) -> R.Labels:
  match b:
    case True{}: j <> tail
    case False{}: tail
def select(~back: Nat -> Nat -> Nat,+xs: R.Labels,+t: Nat,r: Nat) -> R.Labels:
  match r:
    case 0n: []
    case 1n++k: keep(R.has(back(k,t),xs),k,select(~back,xs,t,k))
def hits(~back: Nat -> Nat -> Nat,c: Cut,t: Nat) -> R.Labels:
  match c:
    case At{r,xs}: select(~back,xs,t,r)
def one(+v: Nat,+b: Bool,+k: Nat) -> Nat: 1n
def size(js: R.Labels) -> Nat: R.sum(~Nat,~one,0n,False{},js)
def count(~back: Nat -> Nat -> Nat,c: Cut,t: Nat) -> Nat: size(hits(~back,c,t))

# A change of variable on the representatives witnessing membership.
# Checking the bijection on those labels suffices for the count.
def move(~shift: Nat -> Nat -> Nat,+k: Nat,js: R.Labels) -> R.Labels:
  match js:
    case Nil{}: []
    case j <> tail: shift(k,j) <> move(~shift,k,tail)
def length(~shift: Nat -> Nat -> Nat,+k: Nat,+js: R.Labels) ->
  {size(move(~shift,k,js)) == size(js) : Nat}:
  match js:
    case Nil{}: {==}
    case _ <> +tail:
      Equal.cong(Nat,Nat,n => 1n+n,size(move(~shift,k,tail)),size(tail),length(~shift,k,tail))
def stable(~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,+c: Cut,+t: Nat,+k: Nat) -> Bool:
  R.perm(move(~shift,k,hits(~back,c,t)),hits(~back,c,back(k,t)))

def bijection(~shift: Nat -> Nat -> Nat,+k: Nat,+js: R.Labels,+xs: R.Labels,
              h: {R.perm(move(~shift,k,js),xs) == True{} : Bool}) ->
  {size(js) == size(xs) : Nat}:
  %length(~shift,k,js) : {_ == size(xs) : Nat}
  R.exchange(~Nat,~one,0n,False{},move(~shift,k,js),xs,h)

def preserved(~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,+c: Cut,+t: Nat,+k: Nat,
              h: {stable(~back,~shift,c,t,k) == True{} : Bool}) ->
  {count(~back,c,t) == count(~back,c,back(k,t)) : Nat}:
  bijection(~shift,k,hits(~back,c,t),hits(~back,c,back(k,t)),h)

def weight(den: Nat,m: Nat) -> B.Bits:
  match m:
    case 0n: B.End{}
    case 1n+p: F.weight(den,p)
def cost(~back: Nat -> Nat -> Nat,c: Cut,den: Nat,t: Nat) -> B.Bits:
  weight(den,count(~back,c,t))

def valid(~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,+c: Cut,+t: Nat,js: R.Labels) -> Bool:
  match js:
    case Nil{}: True{}
    case k <> tail: stable(~back,~shift,c,t,k) && valid(~back,~shift,c,t,tail)

# Sum the actual weights at the inverse images in the cut.
def density(~back: Nat -> Nat -> Nat,+c: Cut,+den: Nat,+t: Nat,js: R.Labels) -> B.Bits:
  match js:
    case Nil{}: B.End{}
    case k <> tail: B.add(cost(~back,c,den,back(k,t)),density(~back,c,den,t,tail))

def mass(~back: Nat -> Nat -> Nat,+c: Cut,den: Nat,+t: Nat) -> B.Bits:
  density(~back,c,den,t,hits(~back,c,t))

def sum(~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,+c: Cut,+den: Nat,+t: Nat,+js: R.Labels,
        h: {valid(~back,~shift,c,t,js) == True{} : Bool}) ->
  {B.value(density(~back,c,den,t,js)) == Nat.mul(size(js),B.value(cost(~back,c,den,t))) : Nat}:
  match js:
    case Nil{}: {==}
    case +k <> +tail:
      +x = cost(~back,c,den,back(k,t))
      +y = density(~back,c,den,t,tail)
      +w = B.value(cost(~back,c,den,t))
      +l = B.value(B.add(x,y))
      U.both(stable(~back,~shift,c,t,k),valid(~back,~shift,c,t,tail),h,
        {l == Nat.add(w,Nat.mul(size(tail),w)) : Nat},link => rest =>
          %Equal.sym(Nat,count(~back,c,t),count(~back,c,back(k,t)),preserved(~back,~shift,c,t,k,link)) :
            {l == Nat.add(B.value(weight(den,_)),Nat.mul(size(tail),w)) : Nat}
          %sum(~back,~shift,c,den,t,tail,rest) : {l == Nat.add(B.value(x),_) : Nat}
          P.add(x,y))

def check(~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,+c: Cut,+den: Nat,+t: Nat) -> Bool:
  +js = hits(~back,c,t)
  Nat.is_le(1n,den) && (Nat.is_eq(Nat.mul(B.value(weight(den,size(js))),size(js)),den) &&
    valid(~back,~shift,c,t,js))

def partition(~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,+c: Cut,+den: Nat,+t: Nat,
              h: {check(~back,~shift,c,den,t) == True{} : Bool}) ->
  {B.value(mass(~back,c,den,t)) == den : Nat}:
  +js = hits(~back,c,t)
  +n = size(js)
  +a = B.value(weight(den,n))
  +l = B.value(mass(~back,c,den,t))
  +b = Nat.is_eq(Nat.mul(a,n),den)
  +v = valid(~back,~shift,c,t,js)
  U.both(Nat.is_le(1n,den),b && v,h,{l == den : Nat},pos => pair =>
    U.both(b,v,pair,{l == den : Nat},price => moves =>
      %V.equal(Nat.mul(a,n),den,price) : {l == _ : Nat}
      %A.flip(n,a) : {l == _ : Nat}
      sum(~back,~shift,c,den,t,js,moves)))

# This equality holds for either component of any integrand.
def recover(~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,+c: Cut,+den: Nat,+t: Nat,+x: B.Bits,
            h: {check(~back,~shift,c,den,t) == True{} : Bool}) ->
  {B.value(B.mul(mass(~back,c,den,t),x)) == Nat.mul(den,B.value(x)) : Nat}:
  +u = mass(~back,c,den,t)
  %partition(~back,~shift,c,den,t,h) : {B.value(B.mul(u,x)) == Nat.mul(_,B.value(x)) : Nat}
  P.mul(u,x)

def covered(~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,+c: Cut,+den: Nat,ts: R.Labels) -> Bool:
  match ts:
    case Nil{}: True{}
    case t <> tail: check(~back,~shift,c,den,t) && covered(~back,~shift,c,den,tail)

def total(~f: Nat -> B.Bits,ts: R.Labels) -> B.Bits:
  match ts:
    case Nil{}: B.End{}
    case t <> tail: B.add(f(t),total(~f,tail))
def weighted(~f: Nat -> B.Bits,~back: Nat -> Nat -> Nat,+c: Cut,+den: Nat,ts: R.Labels) -> B.Bits:
  match ts:
    case Nil{}: B.End{}
    case +t <> tail: B.add(B.mul(mass(~back,c,den,t),f(t)),weighted(~f,~back,c,den,tail))

def integrate(~f: Nat -> B.Bits,~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,
              +c: Cut,+den: Nat,+ts: R.Labels,h: {covered(~back,~shift,c,den,ts) == True{} : Bool}) ->
  {B.value(weighted(~f,~back,c,den,ts)) == Nat.mul(den,B.value(total(~f,ts))) : Nat}:
  match ts:
    case Nil{}: Equal.sym(Nat,Nat.mul(den,0n),0n,A.zero(den))
    case +t <> +tail:
      +p = B.mul(mass(~back,c,den,t),f(t))
      +q = weighted(~f,~back,c,den,tail)
      +x = B.value(f(t))
      +y = B.value(total(~f,tail))
      +l = B.value(B.add(p,q))
      %Equal.sym(Nat,B.value(total(~f,t <> tail)),Nat.add(x,y),P.add(f(t),total(~f,tail))) :
        {l == Nat.mul(den,_) : Nat}
      %Equal.sym(Nat,Nat.mul(den,Nat.add(x,y)),Nat.add(Nat.mul(den,x),Nat.mul(den,y)),P.add_right(den,x,y)) :
        {l == _ : Nat}
      U.both(check(~back,~shift,c,den,t),covered(~back,~shift,c,den,tail),h,
        {l == Nat.add(Nat.mul(den,x),Nat.mul(den,y)) : Nat},one => more =>
          %recover(~back,~shift,c,den,t,f(t),one) : {l == Nat.add(_,Nat.mul(den,y)) : Nat}
          %integrate(~f,~back,~shift,c,den,tail,more) : {l == Nat.add(B.value(p),_) : Nat}
          P.add(p,q))

# Inverse multiplicity weights in fixed_sum use a positive count.
# Reject a zero count and repeated cut points at construction.
type Build is Data:
  NoTable{}
  Counted{xs: F.Table}
def attach(duplicate: Bool,m: Nat,v: S.Vector,rest: Build) -> Build:
  match duplicate m rest:
    case False{} 1n+p Counted{tail}: Counted{F.At{p,v} <> tail}
    case _ _ _: NoTable{}

# Pass the number of representatives to a value that may itself
# be a sum over those representatives.
def populate(~back: Nat -> Nat -> Nat,~value: @+r:Nat -> @+t:Nat -> S.Vector,
             +r: Nat,+c: Cut,ts: R.Labels) -> Build:
  match ts:
    case Nil{}: Counted{[]}
    case +t <> +tail: attach(R.has(t,tail),count(~back,c,t),value(r,t),populate(~back,~value,r,c,tail))

def constant(~value: Nat -> S.Vector,+r: Nat,+t: Nat) -> S.Vector: value(t)
def entries(~back: Nat -> Nat -> Nat,~value: Nat -> S.Vector,+c: Cut,ts: R.Labels) -> Build:
  populate(~back,~(constant(~value)),0n,c,ts)

def table(~back: Nat -> Nat -> Nat,~value: Nat -> S.Vector,+c: Cut) -> Build:
  match c:
    case At{r,+xs}: entries(~back,~value,At{r,xs},xs)

def formed(q: Build) -> Bool:
  match q:
    case NoTable{}: False{}
    case Counted{_}: True{}
def take(+q: Build,h: {formed(q) == True{} : Bool}) -> F.Table:
  match q:
    case NoTable{}: M.impossible(F.Table,h)
    case Counted{xs}: xs
