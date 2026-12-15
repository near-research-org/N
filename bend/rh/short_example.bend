import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/rational.bend as Q
import ../math/products.bend as Products
import ../math/profile.bend as Profile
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
import ./local_index.bend as I
import ./lift_index.bend as Lift
import ./lift_example.bend as Example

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

# With one column per translate the half-unit loss at 3 permits
# no positive integer index, even for arbitrarily many translates.
def indivisible(-T: Type,+h: Nat,data: I.Allowed(1n,1n,1n,h,30n,30n)) -> T:
  M.impossible(T,
    %Products.zero(h) : M.Le(30n,_) I.test(1n,1n,1n,h,30n,30n,data))

def pooled() -> K.Fits(3n,2n,plan(),X.rows(),2n): fees(0n)

# Raise both local entries at 3 by 1/2. Keep the scale fixed,
# derive the changes from the lifts and pay for the larger loss.
def whole() -> N.Plan: Example.whole()
def same_scale() -> Q.same(N.scale(1n,whole()),q()): {==}

def local_budget() -> M.Le(N.loss(3n,whole()),Nat.mul(1n+1n,30n)): {==}
def local_projected() -> K.Projected(3n,1n+1n,whole(),N.scale(1n,whole()),9n,30n,5n,54n): {==}

def integral(+k: Nat,checks: I.Checks(3n,1n,whole(),X.rows(),2n+k,1n)) ->
  K.Short(3n,1n,whole(),X.rows(),Nat.mul(2n+k,1n),30n,155n,134n,54n):
  K.certify(3n,1n,whole(),X.rows(),Nat.mul(2n+k,1n),30n,155n,134n,54n,9n,5n,
    C.two_three(0n,0n),I.fits(3n,1n,whole(),X.rows(),2n+k,1n,checks),
    local_budget(),local_projected(),{==},{==})

def larger() -> V.Lift(X.sites(),X.rows(),2n,134n,155n,259n,0n):
  V.relax(~Z.vp,~Z.vm,X.sites(),X.rows(),366n,200n,786n,620n,X.stages(),{==})

def rescale() -> V.Normal(X.sites(),X.rows(),2n,155n):
  V.relax(~Z.wp,~Z.wm,X.sites(),X.rows(),0n,100n,0n,310n,X.normalization(),{==})

def Grouped(t: Nat,r: Nat) -> Type:
  E.Family(2n,B.encode(9n),155n,30n,4n,259n,0n,Nat.mul(t,1n),r)

def from_lifts(+j: Nat,+k: Nat,+r: Nat,data: Lift.Priced(2n,3n,1n,whole(),X.rows(),2n+k,1n)) ->
  Grouped(2n+k,r):
  (mixed,checks) = data
  E.from_short(3n,1n,whole(),X.rows(),2n,B.encode(9n),155n,30n,4n,259n,0n,Nat.mul(2n+k,1n),r,
    List.length(&2,F.Column,A.basis(3n+j)),0n,134n,54n,{==},M.zero(r),
    integral(k,checks),mixed,X.auxiliary(),larger(),rescale())

def whole_rows(+t: Nat,+r: Nat,low: M.Le(r,8n),state: A.State(t,r)) -> Grouped(t,r):
  S.with_basis(Grouped,t,r,low,state,j => k => from_lifts(j,k,r,Example.priced(k)))

def with_integer_indices() -> M.Le(259n,Nat.add(0n,E.limit(155n,1n,2n))):
  E.tight(A.State,2n,1n,B.encode(9n),B.End{},155n,30n,4n,1n,2n,259n,0n,
    {==},({==},({==},{==})),S.path(),t => r => low => state => whole_rows(t,r,low,state))

def admissible() -> N.Bounds(1n,whole(),N.scale(1n,whole())):
  N.measured(1n,whole(),C.two_three(0n,0n))

# A second factor of 2 in the denominator still passes the weighted
# upper bound. Its order -2 falls outside the permitted interval.
def cheaper() -> N.Floor(3n,whole(),2n,Q.unit(107n)): {==}

def extra_two() -> G.Orders(N.bases(whole()),Q.unit(107n),[0n,0n],[2n,3n]): ({==},{==})

def reject(-T: Type,h: N.Windows(1n,whole(),[0n,0n],[2n,3n])) -> T:
  (two,_) = h
  (_,bad) = two
  M.impossible(T,bad)

def excess_order(-T: Type,+x: Q.Q,h: N.Bounds(1n,whole(),x),
                 orders: G.Orders(N.bases(whole()),x,[0n,0n],[2n,3n])) -> T:
  (a,b) = orders
  reject(T,%a : N.Windows(1n,whole(),_,[2n,3n])
    %b : N.Windows(1n,whole(),Profile.read(N.bases(whole()),O.numerator(x)),_) h)

def excess(-T: Type,h: N.Bounds(1n,whole(),Q.unit(107n))) -> T:
  excess_order(T,Q.unit(107n),h,extra_two())
