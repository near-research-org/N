import Base
import ../adder/binary.bend as B
import ../math/weyl.bend as W
import ../math/weyl_word.bend as Y
import ./branch_sum.bend as S
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./phase_distance.bend as D
import ./phase_energy.bend as E
import ./weyl_field.bend as G
import ./sign_orbit.bend as Z
import ./weyl_energy.bend as A
import ./weyl_sample.bend as T

def measure(v: S.Vector) -> Nat: A.energy(T.p(),1n,v)
def second() -> S.Vector: A.apply(T.p(),T.loop(),T.first())
def grows() -> ({J.energy(T.first()) == 1n : Nat} & {J.energy(second()) == 2n : Nat}):
  ({==},{==})
def preserved() -> {measure(second()) == measure(T.first()) : Nat}:
  A.exact(T.p(),T.loop(),T.first(),{==})
def fixed() -> {measure(T.first()) == 4n : Nat}: {==}

# This output has the right energy but the phase went backwards.
def wrong() ->
  ({measure(T.second()) == measure(T.first()) : Nat} &
   {A.valid(T.p(),Y.collect(T.loop()),T.seed(),T.second()) == False{} : Bool}):
  ({==},{==})

def laps() -> A.Words: [T.loop(),T.loop(),T.loop()]
def round() -> {measure(A.run(T.p(),laps(),T.seed())) == measure(T.seed()) : Nat}:
  A.chain(T.p(),1n,laps(),T.seed(),{==})
def multi() -> S.Vector:
  [Z.num(2n,1n),Z.num(0n,3n),Z.num(5n,4n),Z.num(2n,0n),Z.num(1n,4n),Z.num(0n,3n)]
def all() -> {measure(multi()) == 100n : Nat}: {==}
def moves() -> A.Words: [T.zx(),T.xz(),T.loop()]
def translated() -> {measure(A.run(T.p(),moves(),multi())) == measure(multi()) : Nat}:
  A.chain(T.p(),1n,moves(),multi(),{==})

# Rank two, unequal input widths, all positions occupied.
def binary() -> B.Bits: B.encode(1n)
def mixed() -> Y.Moves: [W.By{[1n],[1n,1n]}]
def input() -> S.Vector: [T.u(),Z.num(2n,0n),Z.num(3n,0n),Z.num(4n,0n)]
def output() -> S.Vector: [Z.num(0n,3n),Z.num(4n,0n),T.u(),Z.num(0n,2n)]
def rank_two() -> {A.energy(binary(),2n,A.apply(binary(),mixed(),input())) == 60n : Nat}:
  A.exact(binary(),mixed(),input(),{==})

# At N=4 the coefficient vector of 1+z^2 cancels at i, but
# evaluates to 2 at -1. Both nonprimitive and primitive roots count.
def four() -> B.Bits: B.encode(3n)
def even() -> S.Vector: [T.u(),T.o(),T.u()]
def composite() -> {A.energy(four(),0n,even()) == 8n : Nat}: {==}

# Evaluate a single signed coefficient without building any rows.
def image() -> G.Field: G.apply(T.loop(),G.Plain{T.first()})
def direct() -> {G.energy(T.p(),1n,image()) == measure(T.first()) : Nat}:
  G.exact(T.p(),T.loop(),G.Plain{T.first()})
def lazy() -> Bool:
  +p = T.p()
  +u = G.block(p,image(),[0n])
  +b = binary()
  +w = G.apply(mixed(),G.Plain{input()})
  D.same(E.read(p,u,0n),T.n()) && D.same(E.read(p,u,1n),T.n()) && D.same(E.read(p,u,2n),T.o()) &&
    D.same(E.read(b,G.block(b,w,[0n,0n]),0n),Z.num(0n,3n)) &&
    D.same(E.read(b,G.block(b,w,[0n,1n]),0n),Z.num(4n,0n)) &&
    D.same(E.read(b,G.block(b,w,[1n,0n]),0n),T.u()) &&
    D.same(E.read(b,G.block(b,w,[1n,1n]),0n),Z.num(0n,2n)) &&
    Nat.is_eq(G.energy(b,2n,w),60n) &&
    Nat.is_eq(G.energy(p,1n,G.apply(T.zx(),G.Plain{multi()})),100n)

def matches() -> Bool:
  +p = T.p()
  +op = Y.collect(T.loop())
  +v = multi()
  +s = T.seed()
  +f = T.first()
  +b = binary()
  +m = mixed()
  +x = input()
  +w: E.Block = E.Start{0n,even()}
  lazy() && Nat.is_eq(J.energy(second()),2n) &&
    Nat.is_eq(measure(second()),4n) && Nat.is_eq(measure(f),4n) &&
    A.accepts(p,1n,laps(),s) && Q.check(A.run(p,laps(),s),s) &&
    A.accepts(p,1n,moves(),v) && Nat.is_eq(measure(A.run(p,moves(),v)),100n) &&
    A.valid(p,op,s,f) && Bool.not(A.valid(p,op,s,T.second())) &&
    Bool.not(A.valid(p,op,s,s)) && Bool.not(A.valid(p,op,s,[])) &&
    Bool.not(A.valid(p,op,[],f)) && Bool.not(A.valid(p,op,s,T.o() <> f)) &&
    Bool.not(A.accepts(p,2n,laps(),s)) &&
    A.verify(b,m,x) && Q.check(A.apply(b,m,x),output()) &&
    Nat.is_eq(A.energy(b,2n,A.apply(b,m,x)),60n) &&
    Nat.is_eq(E.energy(four(),E.turn(four(),w,7n)),8n) &&
    Nat.is_eq(E.energy(four(),E.turn(four(),w,0n)),8n)
