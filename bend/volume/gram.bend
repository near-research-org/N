import Base
import ../adder/binary.bend as B
import ../adder/evaluate.bend as E
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ./average.bend as A
import ./square.bend as S
import ./gains.bend as G

# A pair of signed vectors. Only their relative signs enter a real
# scalar product. Complex coordinates use one row for each component.
type Paired is Data:
  Last{negative: Bool,a: B.Bits,b: B.Bits}
  Next{negative: Bool,a: B.Bits,b: B.Bits,rest: Paired}

# An unmatched product contributes zero, preserving BOTH squared lengths.
def keep(side: Bool,negative: Bool) -> Bool:
  match side:
    case True{}: negative
    case False{}: Bool.not(negative)

def last(hit: Bool,a: B.Bits,b: B.Bits) -> A.Rows:
  match hit:
    case True{}: A.Last{a,b}
    case False{}: A.More{a,B.End{},A.Last{B.End{},b}}

def join(hit: Bool,a: B.Bits,b: B.Bits,xs: A.Rows) -> A.Rows:
  match hit:
    case True{}: A.More{a,b,xs}
    case False{}: A.More{a,B.End{},A.More{B.End{},b,xs}}

def split(+side: Bool,p: Paired) -> A.Rows:
  match p:
    case Last{neg,a,b}: last(keep(side,neg),a,b)
    case Next{neg,a,b,rest}: join(keep(side,neg),a,b,split(side,rest))

type Columns is Data:
  End{}
  Term{weight: B.Bits,pair: Paired,rest: Columns}

def fees(xs: Columns) -> B.Bits:
  match xs:
    case End{}: B.End{}
    case Term{w,_,tail}: B.add(w,fees(tail))

def sum(+neg: Bool,xs: Columns) -> B.Bits:
  match xs:
    case End{}: B.End{}
    case Term{w,p,tail}: B.add(B.mul(w,S.mixed(split(neg,p))),sum(neg,tail))

def cost(xs: Columns) -> Nat: B.value(fees(xs))
def plus(xs: Columns) -> Nat: B.value(sum(False{},xs))
def minus(xs: Columns) -> Nat: B.value(sum(True{},xs))
def both(+n: Nat) -> Nat: Nat.add(n,n)

# n is the squared radius of each ball. In the application the vectors
# are the normalized residual and the corresponding projector column.
def Ball(+p: Paired,+n: Nat) -> Type:
  (M.Le(S.energy(split(False{},p)),n) & M.Le(S.mass(split(False{},p)),n))

def Fits(xs: Columns,+n: Nat) -> Type:
  match xs:
    case End{}: {0n == 0n : Nat}
    case Term{_,p,tail}: (Ball(p,n) & Fits(tail,n))

def one(+p: Paired,+n: Nat,h: Ball(p,n)) -> M.Le(S.overlap(split(False{},p)),both(n)):
  (a,b) = h
  +r = split(False{},p)
  M.trans(S.overlap(r),Nat.add(S.energy(r),S.mass(r)),both(n),S.bound(r),
    M.sum(S.energy(r),n,S.mass(r),n,a,b))

def bound(+xs: Columns,+n: Nat,h: Fits(xs,n)) ->
  M.Le(plus(xs),Nat.mul(cost(xs),both(n))):
  match xs:
    case End{}: {==}
    case Term{+w,+p,+tail}:
      (ball,rest) = h
      +r = split(False{},p)
      +u = S.mixed(r)
      +s = sum(False{},tail)
      +t = both(n)
      +m = B.value(w)
      +x = plus(Term{w,p,tail})
      +y = Nat.mul(Nat.add(m,cost(tail)),t)
      %Equal.sym(Nat,cost(Term{w,p,tail}),Nat.add(m,cost(tail)),P.add(w,fees(tail))) :
        M.Le(x,Nat.mul(_,t))
      %Equal.sym(Nat,x,Nat.add(B.value(B.mul(w,u)),plus(tail)),P.add(B.mul(w,u),s)) :
        M.Le(_,y)
      %Equal.sym(Nat,B.value(B.mul(w,u)),Nat.mul(m,S.overlap(r)),P.mul(w,u)) :
        M.Le(Nat.add(_,plus(tail)),y)
      %Equal.sym(Nat,y,Nat.add(Nat.mul(m,t),Nat.mul(cost(tail),t)),M.distribute(m,cost(tail),t)) :
        M.Le(Nat.add(Nat.mul(m,S.overlap(r)),plus(tail)),_)
      M.sum(Nat.mul(m,S.overlap(r)),Nat.mul(m,t),plus(tail),Nat.mul(cost(tail),t),
        M.product(m,m,S.overlap(r),t,M.same(m),one(p,n,ball)),bound(tail,n,rest))

# For E=I-P*P and inverse-image projector Q, tr Q is the squared
# length of P Q plus Re tr(Q E). Both signs come from the same rows.
def Trace(+xs: Columns,+n: Nat,k: Nat,image: Nat) -> Type:
  {Nat.add(Nat.mul(k,both(n)),minus(xs)) ==
   Nat.add(Nat.mul(image,both(n)),plus(xs)) : Nat}

def rank(+xs: Columns,+n: Nat,+k: Nat,+image: Nat,pos: M.Le(1n,n),
         cols: Fits(xs,n),tr: Trace(xs,n,k,image)) ->
  M.Le(k,Nat.add(image,cost(xs))):
  +t = both(n)
  +a = Nat.mul(k,t)
  +b = Nat.mul(image,t)
  +c = Nat.mul(cost(xs),t)
  +z = Nat.mul(Nat.add(image,cost(xs)),t)
  G.factor(k,Nat.add(image,cost(xs)),t,M.widen(1n,n,n,pos),
    M.trans(a,Nat.add(a,minus(xs)),z,M.append(a,minus(xs)),
      %Equal.sym(Nat,Nat.add(a,minus(xs)),Nat.add(b,plus(xs)),tr) : M.Le(_,z)
      %Equal.sym(Nat,z,Nat.add(b,c),M.distribute(image,cost(xs),t)) :
        M.Le(Nat.add(b,plus(xs)),_)
      M.sum(b,b,plus(xs),c,M.same(b),bound(xs,n,cols))))

def side(k: B.Bits,+n: B.Bits,terms: B.Bits) -> E.Expr:
  E.Plus{E.Times{E.Word{k},E.Plus{E.Word{n},E.Word{n}}},E.Word{terms}}

def Binary(+xs: Columns,+n: B.Bits,k: B.Bits,image: B.Bits) -> Type:
  E.Same(side(k,n,sum(True{},xs)),side(image,n,sum(False{},xs)))

def checked(+xs: Columns,+n: B.Bits,+k: B.Bits,+image: B.Bits,h: Binary(xs,n,k,image)) ->
  Trace(xs,B.value(n),B.value(k),B.value(image)):
  E.equal(side(k,n,sum(True{},xs)),side(image,n,sum(False{},xs)),h)

def Test(+p: Paired,+n: B.Bits) -> Type:
  ( {E.le(E.Word{A.sum_left(S.squares(split(False{},p)))},E.Word{n}) == True{} : Bool} &
    {E.le(E.Word{A.sum_right(S.squares(split(False{},p)))},E.Word{n}) == True{} : Bool} )

def ball(+p: Paired,+n: B.Bits,h: Test(p,n)) -> Ball(p,B.value(n)):
  (a,b) = h
  +s = S.squares(split(False{},p))
  (E.below(E.Word{A.sum_left(s)},E.Word{n},a),
   E.below(E.Word{A.sum_right(s)},E.Word{n},b))
