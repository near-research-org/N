import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../math/log.bend as L
import ../math/dyadic.bend as Y
import ../math/reduce.bend as R
import ../math/isqrt.bend as I
import ./division.bend as D
import ./class.bend as A

# 3bf9ddd:nc/nt/grh/prime_sums.n, at level 18480. Skip all
# noncontributing residue classes. The twist is an odd prime.
def phi() -> B.Bits: Y.shift(8n,B.encode(15n))

# Traverse a block of 2^depth trial divisors, stopping on the first
# factor. Splitting the range keeps the call stack logarithmic.
type Search is Data:
  Next{last: B.Bits}
  Found{prime: B.Bits}

def tested(hit: Bool,p: B.Bits) -> Search:
  match hit:
    case True{}: Found{p}
    case False{}: Next{p}

def block(depth: Nat,+x: B.Bits,s: Search) -> Search:
  match depth s:
    case _ Found{p}: Found{p}
    case 0n Next{+last}: tested(D.equal(D.residue(x,last),B.End{}),L.next(last))
    case 1n++k Next{last}: block(k,x,block(k,x,Next{last}))

def first(s: Search,x: B.Bits) -> B.Bits:
  match s:
    case Found{p}: p
    case Next{_}: x

def pure(n: Nat,+x: B.Bits,+p: B.Bits,ok: Bool) -> Bool:
  match n ok:
    case _ False{}: False{}
    case 0n True{}: D.equal(x,Y.one())
    case 1n+k True{}:
      D.equal(x,Y.one()) || pure(k,L.quotient(x,p),p,D.equal(D.residue(x,p),B.End{}))

def keep(yes: Bool,x: B.Bits) -> B.Bits:
  match yes:
    case True{}: x
    case False{}: B.End{}

# For n>1 return the base prime of a prime power, or 0 otherwise.
def base(+n: B.Bits) -> B.Bits:
  +p = first(block(R.width(D.trim(I.root(n))),n,Next{Y.one()}),n)
  keep(O.le(B.encode(2n),n) && pure(R.width(n),n,L.prev(p),True{}),p)

def symbol(+twist: B.Bits,n: B.Bits) -> B.Bits:
  D.power(O.tail(L.prev(twist)),n,L.prev(twist))

def charge(zero: Bool,split: Bool) -> B.Bits:
  match zero split:
    case True{} _: Y.one()
    case False{} True{}: B.End{}
    case False{} False{}: B.encode(2n)

def factor(+s: B.Bits) -> B.Bits:
  charge(D.equal(s,B.End{}),D.equal(s,Y.one()))

type Config is Data:
  Level{places: Nat,two: B.Bits,twist: B.Bits}

def config(+places: Nat,twist: B.Bits) -> Config:
  Level{places,L.log_two(places),twist}

def weight(c: Config,p: B.Bits,m: B.Bits) -> B.Bits:
  match c p:
    case _ B.End{}: B.End{}
    case Level{bits,two,_} B.Digit{b,t}:
      B.mul(B.mul(phi(),m),L.scaled(bits,two,L.prev(B.Digit{b,t})))

def active(c: Config,+n: B.Bits,m: B.Bits) -> B.Bits:
  match m:
    case B.End{}: B.End{}
    case B.Digit{b,t}: weight(c,base(n),B.Digit{b,t})

def contribution(c: Config,+n: B.Bits) -> B.Bits:
  match c:
    case Level{p,two,+d}: active(Level{p,two,d},n,factor(symbol(d,n)))

# Keep the unscaled sum of masses and the sum weighted by 1/r.
# Both are fixed point integers with the same precision.
type State is Data:
  Totals{mass: B.Bits,weighted: B.Bits}

def start() -> State: Totals{B.End{},B.End{}}

def accept(state: State,+x: B.Bits,+m: B.Bits) -> State:
  match state:
    case Totals{a,b}: Totals{B.add(a,m),B.add(b,L.quotient(m,x))}

def admit(c: Config,state: State,+pred: B.Bits,eligible: Bool) -> State:
  match eligible:
    case False{}: state
    case True{}: accept(state,pred,contribution(c,L.next(pred)))

def step(c: Config,state: State,+pred: B.Bits) -> State:
  admit(c,state,pred,D.equal(D.residue(pred,L.prev(A.level())),B.End{}))

# Before position start+1 the only possible arrivals are at 1+j*M.
type Cursor is Data:
  At{next: B.Bits,state: State}

def batch(depth: Nat,+c: Config,r: Cursor) -> Cursor:
  match depth r:
    case 0n At{+x,s}: At{B.add(x,A.level()),admit(c,s,x,True{})}
    case 1n++k At{x,s}: batch(k,c,batch(k,c,At{x,s}))

def preload(n: B.Bits,+depth: Nat,+c: Config,r: Cursor) -> Cursor:
  match n:
    case B.End{}: r
    case B.Digit{False{},tail}: preload(tail,1n+depth,c,r)
    case B.Digit{True{},tail}: preload(tail,1n+depth,c,batch(depth,c,r))

def totals(r: Cursor) -> State:
  match r:
    case At{_,s}: s

def before(c: Config,pred: B.Bits) -> State:
  n = L.quotient(L.prev(pred),L.prev(A.level()))
  totals(preload(n,0n,c,At{A.level(),start()}))
