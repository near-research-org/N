import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/rational.bend as Q
import ../math/local.bend as O
import ../math/copowers.bend as C
import ../math/scale_product.bend as G
import ../volume/axes.bend as A
import ../volume/fill.bend as F
import ./endgame.bend as E
import ./height.bend as V
import ./log_example.bend as X
import ./normalize.bend as N
import ./pairings.bend as J
import ./places.bend as Z
import ./selected.bend as S
import ./short_cost.bend as K

# Losses 0, 1/2. Gains 1/2, 7/2. Taking floors gives -1,-3.
def plan() -> N.Plan: [N.At{0n,0n,1n},N.At{1n,1n,7n}]
def q() -> Q.Q: N.scale(1n,plan())
def ratio() -> Q.same(q(),J.lift()): {==}

def orders() -> G.Orders(N.bases(plan()),q(),[0n,0n],[1n,3n]):
  N.exact(1n,plan(),C.two_three(0n,0n))

def five() ->
  ({O.order(O.numerator(q()),3n) == 0n : Nat} & {O.order(O.denominator(q()),3n) == 0n : Nat}):
  G.outside(N.bases(plan()),q(),[0n,0n],[1n,3n],3n,N.complete(1n,plan(),C.two_three(0n,0n)),
    {==},((3n,1n,{==}),((2n,1n,{==}),{==})))

def all_precisions(+k: Nat) -> N.Limit(1n,plan(),k):
  N.eventually(1n,plan(),k,C.two_three(0n,0n))

def mixed_signs() -> Q.same(N.scale(1n,[N.At{0n,5n,0n},N.At{1n,0n,1n}]),Q.frac(4n,0n,2n)): {==}

# Truncating -1/2 to zero would give 1/27. The weighted inequality
# would then require 230 <= 210. Dropping the loss at 3 instead
# leaves the second determinant fee unpaid.
def truncated() ->
  {Nat.is_le(Nat.add(Nat.mul(2n,N.plus(3n,plan(),Q.unit(26n))),N.gain(3n,plan())),
             Nat.add(Nat.mul(2n,N.minus(3n,plan(),Q.unit(26n))),N.loss(3n,plan()))) == False{} : Bool}: {==}

def no_loss(-T: Type,h: K.Fits(3n,2n,[N.At{0n,0n,1n},N.At{1n,0n,7n}],X.rows(),2n)) -> T:
  (_,second) = h
  (bad,_) = second
  M.impossible(T,bad)

def projected() -> K.Projected(3n,1n+1n,plan(),N.scale(1n,plan()),9n,15n,5n,54n): {==}

def fees(+k: Nat) -> K.Fits(3n,1n+1n,plan(),X.rows(),Nat.mul(2n+k,1n)):
  (M.zero(Nat.mul(Nat.mul(2n+k,1n),0n)),(M.zero(Nat.mul(Nat.mul(k,1n),30n)),{==}))

def budget() -> M.Le(N.loss(3n,plan()),Nat.mul(1n+1n,15n)): {==}

def paid(+k: Nat) -> K.Short(3n,1n,plan(),X.rows(),Nat.mul(2n+k,1n),15n,80n,74n,54n):
  K.certify(3n,1n,plan(),X.rows(),Nat.mul(2n+k,1n),15n,80n,74n,54n,9n,5n,
    C.two_three(0n,0n),fees(k),budget(),projected(),{==},{==})

def stages() -> V.Lift(X.sites(),X.rows(),2n,74n,80n,169n,0n):
  V.relax(~Z.vp,~Z.vm,X.sites(),X.rows(),366n,200n,486n,320n,X.stages(),{==})

def normalization() -> V.Normal(X.sites(),X.rows(),2n,80n):
  V.relax(~Z.wp,~Z.wm,X.sites(),X.rows(),0n,100n,0n,160n,X.normalization(),{==})

def Measured(t: Nat,r: Nat) -> Type:
  E.Family(2n,B.encode(9n),80n,15n,4n,169n,0n,Nat.mul(t,1n),r)

def finish(+t: Nat,+r: Nat,low: M.Le(r,8n),state: A.State(t,r)) -> Measured(t,r):
  S.with_basis(Measured,t,r,low,state,j => k =>
    E.from_short(3n,1n,plan(),X.rows(),2n,B.encode(9n),80n,15n,4n,169n,0n,Nat.mul(2n+k,1n),r,
      List.length(&2,F.Column,A.basis(3n+j)),0n,74n,54n,{==},M.zero(r),
      paid(k),X.mixed(),X.auxiliary(),stages(),normalization()))

def selected() -> M.Le(169n,Nat.add(0n,E.limit(80n,1n,2n))):
  E.tight(A.State,2n,1n,B.encode(9n),B.End{},80n,15n,4n,1n,2n,169n,0n,
    {==},({==},({==},{==})),S.path(),t => r => low => state => finish(t,r,low,state))
