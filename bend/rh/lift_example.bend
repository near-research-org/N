import Base
import ../adder/monotone.bend as M
import ../math/rational.bend as Q
import ../math/reduce.bend as R
import ../volume/eliminate.bend as E
import ../volume/mixed.bend as G
import ../volume/lattice.bend as V
import ./normalize.bend as N
import ./local_index.bend as I
import ./lift_index.bend as J
import ./log_example.bend as X
import ./pairings.bend as P

# Return the same orthogonal family as pairings.base from a single
# rational scale. The two unscaled lengths are example inputs.
def whole() -> N.Plan: [N.At{0n,0n,1n},N.At{1n,2n,8n}]
def z() -> Q.Q: Q.natural(0n)
def scaled(n: Nat) -> Q.Q: R.normal(Q.mul(N.scale(1n,whole()),Q.natural(n)))
def projected() -> G.Matrix: [[scaled(18n),z()],[z(),scaled(54n)]]
def cs() -> G.Matrix: [[Q.unit(2n),z()],[z(),Q.natural(1n)]]
def input() -> {projected() == cs() : G.Matrix}: {==}
def base() -> {G.pairs(cs(),cs()) == G.pairs(P.base(),E.identity(2n)) : G.Matrix}: {==}

def two() -> G.Matrix: E.identity(2n)
def three() -> G.Matrix: [[Q.natural(3n),z()],[z(),Q.natural(1n)]]
def change_two() -> {E.run(0n,2n,cs()) == two() : G.Matrix}: {==}
def change_three() -> {E.run(1n,2n,cs()) == three() : G.Matrix}: {==}

def at_two() -> V.Solution(0n,2n,cs(),two(),0n):
  V.certify(0n,2n,cs(),two(),0n,{==})

def at_three() -> V.Solution(1n,2n,cs(),three(),1n):
  V.certify(1n,2n,cs(),three(),1n,{==})

def unpaid() -> {V.test(1n,2n,cs(),two(),0n) == False{} : Bool}: {==}

def before() -> G.Matrix: [[Q.unit(8n),z()],[z(),Q.natural(1n)]]
def gram_two() -> {J.gram(cs(),two()) == before() : G.Matrix}: {==}
def gram_three() -> {J.gram(cs(),three()) == E.identity(2n) : G.Matrix}: {==}

def first(+k: Nat) ->
  J.Input(2n,0n,20n,X.first(),cs(),two(),Nat.mul(2n+k,I.cap(1n,1n,0n))):
  J.assemble(2n,0n,20n,X.first(),cs(),two(),Nat.mul(2n+k,I.cap(1n,1n,0n)),before(),
    V.relax(0n,2n,cs(),two(),0n,Nat.mul(2n+k,I.cap(1n,1n,0n)),at_two(),
      M.zero(Nat.mul(2n+k,0n))),{==},{==},gram_two(),({==},({==},{==})))

def second(+k: Nat) ->
  J.Input(2n,1n,30n,X.second(),cs(),three(),Nat.mul(2n+k,I.cap(1n,1n,2n))):
  J.assemble(2n,1n,30n,X.second(),cs(),three(),Nat.mul(2n+k,I.cap(1n,1n,2n)),E.identity(2n),
    V.relax(1n,2n,cs(),three(),1n,Nat.mul(2n+k,I.cap(1n,1n,2n)),at_three(),
      M.zero(1n+Nat.mul(k,1n))),{==},{==},gram_three(),({==},({==},{==})))

def coefficients(+k: Nat) -> J.Sources(2n,3n,1n,whole(),X.rows(),cs(),2n+k,1n):
  J.cons(2n,3n,1n,0n,0n,1n,[N.At{1n,2n,8n}],X.first(),[X.second()],cs(),2n+k,1n,
    20n,two(),{==},change_two(),first(k),
    J.cons(2n,3n,1n,1n,2n,8n,[],X.second(),[],cs(),2n+k,1n,30n,three(),{==},
      change_three(),second(k),{==}))

def sources(+k: Nat) -> J.Sources(2n,3n,1n,whole(),X.rows(),projected(),2n+k,1n):
  %Equal.sym(G.Matrix,projected(),cs(),input()) :
    J.Sources(2n,3n,1n,whole(),X.rows(),_,2n+k,1n) coefficients(k)

def priced(+k: Nat) -> J.Priced(2n,3n,1n,whole(),X.rows(),2n+k,1n):
  J.family(2n,3n,1n,whole(),X.rows(),projected(),2n+k,1n,sources(k))
