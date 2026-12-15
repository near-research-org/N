import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../volume/axes.bend as A
import ../volume/fill.bend as X
import ../volume/selection.bend as S
import ../volume/offers.bend as F
import ./scale.bend as D
import ./endgame.bend as E
import ./prime_window.bend as W
import ./places.bend as Z
import ./pairings.bend as J
import ./quadratic.bend as Q
import ./embeddings.bend as C

# The exact two-axis frame from the projection proof. In the endgame
# example only, take B=1, L=2, K+extra=4, R=10-2.
def path() -> S.Tight(A.State,2n,1n,B.encode(9n),B.End{}):
  F.tight(A.State,2n,1n,B.encode(9n),B.End{},{==},{==},([],({==},{==})),A.supply(17n))

def history() ->
  {A.choices(S.forget(A.State,2n,1n,B.encode(9n),B.End{},path())) == [1n,0n] : List<&2,Nat>}: {==}

def Measured(t: Nat,r: Nat) -> Type:
  E.Family(2n,B.encode(9n),2n,1n,4n,10n,2n,Nat.mul(t,1n),r)

# Y = -4+14 and J = 4-10, so the base determinant has local logs 0 and 4.
def volume() ->
  ({Z.plus(J.readings(0n,2n)) == 16n : Nat} & {Z.minus(J.readings(0n,2n)) == 6n : Nat}):
  ({==},{==})

# Splitting the fee evenly violates the second local inequality.
def misplaced(-T: Type,h: Z.Local(J.readings(1n,1n))) -> T:
  (_,rest) = h
  (second,_) = rest
  M.impossible(T,second)

def same_total() -> {Z.delta(J.readings(0n,2n)) == Z.delta(J.readings(1n,1n)) : Nat}: {==}

def finish(+k: Nat,+r: Nat,+t: Nat,charge: M.Le(2n,Nat.mul(Nat.mul(t,1n),1n)),
           proof: (Q.Coordinates & C.Bounds(J.sites(),J.readings(0n,2n),2n,2n,0n,2n,4n,3n,10n,2n))) ->
  Measured(t,r):
  # The three bounds come from the individual conjugates. The
  # mixed determinants independently check the same prime totals.
  (_,prime_totals) = proof
  (_,bounds) = prime_totals
  (aux,pair) = bounds
  (lifts,normal) = pair
  E.from_norms(J.sites(),J.readings(0n,2n),[0n,1n],2n,B.encode(9n),2n,1n,4n,10n,2n,Nat.mul(t,1n),r,
    List.length(&2,X.Column,A.basis(3n+k)),0n,3n,{==},M.zero(r),
    (M.zero(Nat.mul(Nat.mul(t,1n),0n)),(charge,{==})),{==},
    J.family(),aux,lifts,normal)

# The actual span supplies the row count. Both single-axis spans
# have deficit 9, one unit above the threshold.
def Supply(goal: S.States,r: Nat) -> Type:
  @+j:Nat -> @+k:Nat -> goal(2n+k,r)

def full(-goal: S.States,+m: Nat,+k: Nat,+r: Nat,h: M.Le(A.deficit(m),8n),
         supply: Supply(goal,r)) -> goal(2n+k,r):
  match m:
    case 0n: M.impossible(goal(2n+k,r),h)
    case 1n: M.impossible(goal(2n+k,r),h)
    case 2n: M.impossible(goal(2n+k,r),h)
    case 3n+j: supply(j,k)

def read(-goal: S.States,+xs: List<&2,Bool>,+r: Nat,h: M.Le(A.deficit(A.span(xs)),8n),
         supply: Supply(goal,r)) -> goal(A.len(xs),r):
  match xs:
    case Nil{}: M.impossible(goal(0n,r),h)
    case False{} <> Nil{}: M.impossible(goal(1n,r),h)
    case True{} <> Nil{}: M.impossible(goal(1n,r),h)
    case +a <> +b <> +tail: full(goal,A.span(a <> b <> tail),A.len(tail),r,h,supply)

def with_basis(-goal: S.States,+t: Nat,+r: Nat,low: M.Le(r,8n),state: A.State(t,r),
               supply: Supply(goal,r)) -> goal(t,r):
  (+xs,data) = state
  (length,rank) = data
  %length : goal(_,r)
  read(goal,xs,r,%Equal.sym(Nat,A.deficit(A.span(xs)),r,rank) : M.Le(_,8n) low,supply)

def rows(+t: Nat,+r: Nat,low: M.Le(r,8n),state: A.State(t,r)) -> Measured(t,r):
  with_basis(Measured,t,r,low,state,j => k =>
    finish(j,r,2n+k,M.zero(Nat.mul(Nat.mul(k,1n),1n)),Q.bounds()))

def selected() -> M.Le(3n,Nat.add(2n,8n)):
  E.prime(A.State,2n,1n,B.encode(9n),B.End{},
    2n,1n,4n,1n,6n,10n,2n,4n,3n,2n,0n,1n,0n,8n,
    {==},D.fit(B.encode(9n),B.End{},2n,1n,2n,4n,{==},{==},{==},{==}),
    path(),t => r => low => state => rows(t,r,low,state),
    ({==},({==},({==},{==}))))

def rounded() -> M.Le(10n,Nat.add(2n,70n)):
  E.rounded(A.State,2n,1n,B.encode(9n),B.End{},
    2n,1n,4n,2n,15n,10n,2n,{==},({==},({==},{==})),A.covered(),
    t => r => low => state => rows(t,r,low,state))

# Separate extremal algebra tests. These attain the cost ceilings
# without asserting that the selector needs all of its permitted calls.
# d=5, n=1, s=4, P/E=5, z=30. The two charges saturate.
def old_ceiling() -> M.Le(70n,Nat.add(0n,E.limit(2n,2n,15n))):
  E.settle(5n,B.encode(5n),B.End{},2n,5n,5n,2n,15n,6n,70n,0n,30n,20n,
    {==},({==},({==},{==})),{==},{==},
    (1n,4n,150n,0n,320n,0n,({==},({==},({==},({==},{==}))))))

def new_ceiling() -> M.Le(64n,Nat.add(0n,E.limit(4n,1n,6n))):
  E.settle(5n,B.encode(5n),B.End{},4n,4n,5n,1n,6n,6n,64n,0n,30n,20n,
    {==},({==},({==},{==})),{==},{==},
    (1n,4n,120n,0n,260n,0n,({==},({==},({==},({==},{==}))))))

def one_less() ->
  ({Nat.is_le(70n,Nat.mul(34n,2n)) == False{} : Bool} &
   {Nat.is_le(64n,Nat.mul(15n,4n)) == False{} : Bool}):
  ({==},{==})

def sharp() -> M.Le(9n,Nat.add(0n,9n)):
  W.bound(E.limit(4n,1n,6n),64n,0n,8n,9n,0n,1n,0n,1n,9n,
    new_ceiling(),({==},({==},({==},{==}))))
