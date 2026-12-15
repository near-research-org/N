import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/order.bend as O
import ../math/complex.bend as Z
import ../math/rational.bend as Q
import ./basis.bend as A
import ./offers.bend as F
import ./average.bend as R
import ./compression.bend as C
import ./projection.bend as L
import ./gram.bend as G
import ./ramify.bend as T
import ./square.bend as J
import ./frame.bend as Mx
import ./fill.bend as H
import ./selection.bend as S

# Two orthogonal blocks. Histories list the chosen indices newest first.
# There are only four possible spans, even with repeated indices.
def axis(i: Bool) -> H.Column:
  match i:
    case False{}: [Z.i()]
    case True{}: [Z.zero(),Z.one()]

def basis(m: Nat) -> H.Block:
  match m:
    case 0n: []
    case 1n: [axis(False{})]
    case 2n: [axis(True{})]
    case 3n+k: [axis(False{}),axis(True{})]

# In this orthonormal basis D Y is the identity. Each projector is
# diagonal. Read its entries from the actual span representatives.
def diagonal(m: Nat,i: Bool) -> Q.Q: Mx.one_block(axis(i),basis(m))

def scaled(empty: Bool) -> B.Bits:
  match empty:
    case True{}: B.End{}
    case False{}: B.encode(6n)

def entry(m: Nat,i: Bool) -> B.Bits: scaled(Q.zero_test(diagonal(m,i)))

def check_entry(+m: Nat,+i: Bool) -> Q.same(Q.mul(Q.natural(6n),diagonal(m,i)),
    Q.natural(B.value(entry(m,i)))):
  match m i:
    case 0n False{}: {==}
    case 0n True{}: {==}
    case 1n False{}: {==}
    case 1n True{}: {==}
    case 2n False{}: {==}
    case 2n True{}: {==}
    case 3n+k False{}: {==}
    case 3n+k True{}: {==}

def orthogonal() -> Z.same(Z.inner(axis(False{}),axis(True{})),Z.zero()): {==}
def unit(+i: Bool) -> Z.same(Z.inner(axis(i),axis(i)),Z.one()):
  match i:
    case False{}: {==}
    case True{}: {==}

def coords(+m: Nat) -> R.Rows:
  R.More{entry(3n,False{}),entry(m,False{}),R.Last{entry(3n,True{}),entry(m,True{})}}

def push(m: Nat,i: Bool) -> Nat:
  match m i:
    case 0n False{}: 1n
    case 0n True{}: 2n
    case 1n False{}: 1n
    case 2n True{}: 2n
    case _ _: 3n

def deficit(m: Nat) -> Nat:
  match m:
    case 0n: 18n
    case 1n: 9n
    case 2n: 9n
    case 3n+k: 0n

def read(+m: Nat,i: Bool) -> Nat:
  s = A.scan(basis(m),0n,A.empty())
  Nat.mul(Nat.sub(2n,A.rank(A.insert(axis(i),2n,s))),9n)

def rank(+m: Nat,+i: Bool) -> {read(m,i) == deficit(push(m,i)) : Nat}:
  match m i:
    case 0n False{}: {==}
    case 0n True{}: {==}
    case 1n False{}: {==}
    case 1n True{}: {==}
    case 2n False{}: {==}
    case 2n True{}: {==}
    case 3n+k False{}: {==}
    case 3n+k True{}: {==}

def span(xs: List<&2,Bool>) -> Nat:
  match xs:
    case Nil{}: 0n
    case i <> tail: push(span(tail),i)

def len(xs: List<&2,Bool>) -> Nat: List.length(&2,Bool,xs)

def State(t: Nat,r: Nat) -> Type:
  &xs:List<&2,Bool> -> ({len(xs) == t : Nat} & {deficit(span(xs)) == r : Nat})

def child(+xs: List<&2,Bool>,+m: Nat,+i: Bool,h: {span(xs) == m : Nat}) ->
  State(1n+len(xs),read(m,i)):
  %Equal.sym(Nat,read(m,i),deficit(push(m,i)),rank(m,i)) : State(1n+len(xs),_)
  (i <> xs,({==},%h : {deficit(span(i <> xs)) == deficit(push(_,i)) : Nat}
               {==}))

# Each inverse image of a coordinate axis has dimension zero or one.
# The common unit for one dimension is W * P * T = 72.
def projected(+m: Nat) -> Nat:
  Nat.mul(72n,List.length(&2,H.Column,basis(m)))

def unweighted(+m: Nat) -> M.Le(projected(m),Nat.add(J.overlap(coords(m)),0n)):
  match m:
    case 0n: L.prove(0n,J.overlap(coords(0n)),0n,0n,G.End{},1n,L.empty(),L.empty(),L.empty(),
      0n,0n,T.Stop{},0n,{==},{==},{==},{==},{==},{==})
    case 1n: L.prove(72n,J.overlap(coords(1n)),72n,72n,G.End{},1n,L.Slice{72n,0n},L.empty(),L.empty(),
      0n,0n,T.Stop{},0n,{==},{==},{==},{==},{==},{==})
    case 2n: L.prove(72n,J.overlap(coords(2n)),72n,72n,G.End{},1n,L.Slice{72n,0n},L.empty(),L.empty(),
      0n,0n,T.Stop{},0n,{==},{==},{==},{==},{==},{==})
    case 3n+k: L.prove(144n,J.overlap(coords(3n)),144n,144n,G.End{},1n,L.Slice{144n,0n},L.empty(),L.empty(),
      0n,0n,T.Stop{},0n,{==},{==},{==},{==},{==},{==})

def Available(xs: List<&2,Bool>,+x: Nat) -> Type:
  F.Family(State,len(xs),4n+x,4n,Nat.mul(1n,x))

def family(+xs: List<&2,Bool>,+m: Nat,+x: Nat,h: {span(xs) == m : Nat},
           eq: {deficit(m) == 4n+x : Nat}) -> Available(xs,x):
  match m:
    case 0n:
      %S.remove(4n,14n,x,eq) : Available(xs,_)
      S.twice(span(xs),0n,h,Available(xs,14n),a => b =>
        (F.More{9n,9n,F.Last{9n,9n}},((({==},child(xs,0n,False{},a)),
          ({==},child(xs,0n,True{},b))),
          C.mean(F.More{9n,9n,F.Last{9n,9n}},[0n,0n],9n,1n,4n,14n,
            coords(0n),2n,0n,88n,({==},{==}),{==},unweighted(0n),{==},{==}))))
    case 1n:
      %S.remove(4n,5n,x,eq) : Available(xs,_)
      S.twice(span(xs),1n,h,Available(xs,5n),a => b =>
        (F.More{0n,9n,F.Last{9n,0n}},((({==},child(xs,1n,False{},a)),
          ({==},child(xs,1n,True{},b))),
          C.mean(F.More{0n,9n,F.Last{9n,0n}},[1n,0n],9n,1n,4n,5n,
            coords(1n),2n,0n,88n,({==},{==}),{==},unweighted(1n),{==},{==}))))
    case 2n:
      %S.remove(4n,5n,x,eq) : Available(xs,_)
      S.twice(span(xs),2n,h,Available(xs,5n),a => b =>
        (F.More{9n,0n,F.Last{0n,9n}},((({==},child(xs,2n,False{},a)),
          ({==},child(xs,2n,True{},b))),
          C.mean(F.More{9n,0n,F.Last{0n,9n}},[0n,1n],9n,1n,4n,5n,
            coords(2n),2n,0n,88n,({==},{==}),{==},unweighted(2n),{==},{==}))))
    case 3n+k:
      M.impossible(Available(xs,x),Equal.cong(Nat,Bool,O.positive,0n,4n+x,eq))

def source(+t: Nat,+x: Nat,state: State(t,4n+x)) ->
  F.Family(State,t,4n+x,4n,Nat.mul(1n,x)):
  (+xs,h) = state
  (length,eq) = h
  %length : F.Family(State,_,4n+x,4n,Nat.mul(1n,x))
  family(xs,span(xs),x,{==},eq)

def supply(+n: Nat) -> F.Supply(n,State,4n,1n,4n):
  match n:
    case 0n: {==}
    case 1n+k: (t => x => live => s => source(t,x,s),supply(k))

def covered() -> S.Covered(State,2n,1n,B.encode(9n),B.End{}):
  F.few(State,2n,1n,B.encode(9n),B.End{},{==},{==},([],({==},{==})),supply(17n))

def indices(xs: List<&2,Bool>) -> List<&2,Nat>:
  match xs:
    case Nil{}: []
    case False{} <> tail: 0n <> indices(tail)
    case True{} <> tail: 1n <> indices(tail)

def choices(proof: S.Covered(State,2n,1n,B.encode(9n),B.End{})) -> List<&2,Nat>:
  (_,part) = proof
  (_,both) = part
  (state,_) = both
  (trace,_) = state
  indices(trace)

def selected(s: H.Selection) -> List<&2,Nat>:
  match s:
    case H.Filled{js,_}: js
    case _: []

def blocks() -> H.Family: [[axis(False{})],[axis(True{})]]
def from_mean() -> {choices(covered()) == [1n,0n] : List<&2,Nat>}: {==}
def agree() ->
  {choices(covered()) == selected(H.select(2n,1n,Q.natural(9n),blocks())) : List<&2,Nat>}: {==}

# Shorten the first column to (1+i)/2. Its squared length is 1/2.
# The projector onto its span still has squared norm 1.
def short() -> H.Column: [Z.Plane{Q.unit(1n),Q.unit(1n)}]
def shortened() -> H.Family: [[short()],[axis(True{})]]
def measured_loss() -> Q.same(Mx.loss(shortened()),Q.unit(1n)): {==}
def measured_energy() -> Q.same(Mx.energy(shortened()),Q.frac(5n,0n,3n)): {==}
def short_frame() -> {Mx.check(2n,1n,Q.natural(9n),shortened()) == True{} : Bool}: {==}

def reduced() -> R.Rows:
  R.More{B.encode(3n),entry(1n,False{}),R.Last{B.encode(6n),entry(1n,True{})}}

def residual() -> G.Columns:
  G.Term{B.encode(36n),G.Last{False{},B.encode(1n),B.encode(1n)},G.End{}}

def charge() -> M.Le(72n,Nat.add(J.overlap(reduced()),G.cost(residual()))):
  L.prove(72n,J.overlap(reduced()),72n,36n,residual(),1n,L.Slice{36n,0n},L.empty(),L.empty(),
    0n,0n,T.Stop{},0n,{==},(({==},{==}),{==}),{==},{==},{==},{==})

def weighted() -> F.Mean(F.More{0n,9n,F.Last{9n,0n}},4n,5n):
  C.mean(F.More{0n,9n,F.Last{9n,0n}},[1n,0n],9n,1n,4n,5n,
    reduced(),2n,G.cost(residual()),88n,({==},{==}),{==},charge(),{==},{==})
