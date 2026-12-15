import Base
import ../standard.bend as S
import ../math/complex.bend as C
import ../math/rational.bend as R
import ../math/hasse.bend as H
import ../math/radix.bend as X
import ../math/weyl.bend as W
import ../primes/division.bend as D

def difference() -> {S.value((S.nat(3n) - S.nat(5n) : S.N)) == 0n : Nat}: {==}
def rational() -> {S.Q.is_eq((H.zeta(0n) + R.unit(1n) : S.Q),R.natural(0n)) == True{} : Bool}: {==}
def complex() -> {S.C.is_eq((C.i() * C.i() : S.C),C.neg(C.one())) == True{} : Bool}: {==}

def unpack(x: Maybe<D.QR>) -> List<Nat>:
  match x:
    case None{}: []
    case Some{D.Divided{q,r}}: [S.value(q),S.value(r)]

def division() -> {unpack(S.divmod(S.nat(31n),S.nat(7n))) == [4n,3n] : List<Nat>}: {==}
def by_zero() -> {unpack(S.divmod(S.nat(31n),S.nat(0n))) == [] : List<Nat>}: {==}
def by_padded_zero() ->
  {unpack(S.divmod(S.nat(31n),(S.nat(3n) - S.nat(3n) : S.N))) == [] : List<Nat>}: {==}
def floor_root() -> {S.value(S.isqrt(S.nat(31n))) == 5n : Nat}: {==}
def peak() -> {S.value(S.maximum([S.nat(2n),S.nat(8n),S.nat(8n),S.nat(3n)])) == 8n : Nat}: {==}

def code(x: Maybe<S.N>) -> List<Nat>:
  match x:
    case None{}: []
    case Some{u}: [S.value(u)]
def digits(xs: Maybe<X.Digits>) -> Maybe<List<&2,Nat>>:
  match xs:
    case None{}: None{}
    case Some{ys}: Some{X.values(ys)}
def packed() ->
  {code(S.pack_residues(S.nat(5n),[S.nat(8n),S.nat(4n),S.nat(0n)])) == [23n] : List<Nat>}: {==}
def expanded() ->
  {digits(S.unpack_digits(S.nat(5n),3n,S.nat(23n))) == Some{[3n,4n,0n]} : Maybe<List<&2,Nat>>}: {==}
def overflow() -> {S.unpack_digits(S.nat(5n),2n,S.nat(25n)) == None{} : Maybe<X.Digits>}: {==}
def empty() -> {S.unpack_digits(S.nat(3n),0n,S.nat(0n)) == Some{[]} : Maybe<X.Digits>}: {==}
def unit_base() ->
  {digits(S.unpack_digits(S.nat(1n),2n,S.nat(0n))) == Some{[0n,0n]} : Maybe<List<&2,Nat>>}: {==}
def zero_base() -> {S.pack_residues((S.nat(3n) - S.nat(3n) : S.N),[]) == None{} : Maybe<S.N>}: {==}
def read_zero() -> {S.unpack_digits(S.nat(0n),1n,S.nat(0n)) == None{} : Maybe<X.Digits>}: {==}

def x() -> W.Move: S.move([S.nat(1n)],[])
def z() -> W.Move: S.move([],[S.nat(1n)])
def start() -> W.State: S.state([S.nat(0n)],S.nat(0n))
def order() ->
  ({S.weyl(S.nat(3n),[z(),x()],start()) == Some{W.At{[1n],1n}} : Maybe<W.State>} &
   {S.weyl(S.nat(3n),[x(),z()],start()) == Some{W.At{[1n],0n}} : Maybe<W.State>}):
  ({==},{==})
def turn(n: Nat) -> Maybe<W.State>:
  S.weyl_loop(S.nat(3n),[S.nat(1n)],[S.nat(1n)],S.nat(n),start())
def lap() ->
  ({turn(1n) == Some{W.At{[0n],1n}} : Maybe<W.State>} &
   ({turn(2n) == Some{W.At{[0n],2n}} : Maybe<W.State>} &
    {turn(3n) == Some{start()} : Maybe<W.State>})):
  ({==},({==},{==}))
def zero_period() ->
  ({S.weyl(S.nat(0n),[],start()) == None{} : Maybe<W.State>} &
   {S.weyl_loop(S.nat(0n),[],[],S.nat(0n),start()) == None{} : Maybe<W.State>}):
  ({==},{==})

# Two positions, dot product two modulo six. Three laps suffice.
def short(laps: Nat) -> Maybe<W.State>:
  S.weyl_loop(S.nat(6n),[S.nat(1n),S.nat(1n)],[S.nat(1n),S.nat(1n)],S.nat(laps),
    S.state([S.nat(7n),S.nat(11n)],S.nat(5n)))
def composite() ->
  ({short(1n) == Some{W.At{[1n,5n],1n}} : Maybe<W.State>} &
    {short(3n) == Some{W.At{[1n,5n],5n}} : Maybe<W.State>}):
  ({==},{==})
def empty_word() ->
  {S.weyl(S.nat(5n),[],S.state([S.nat(8n)],S.nat(17n))) == Some{W.At{[3n],2n}} : Maybe<W.State>}: {==}

def main() -> List<Nat>:
  +x = S.nat(31n)
  +y = S.nat(17n)
  [S.value((x + y : S.N)),S.value((x * y : S.N))]
