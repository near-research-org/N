import Base
import ../standard.bend as S
import ../math/complex.bend as C
import ../math/rational.bend as R
import ../math/hasse.bend as H
import ../math/radix.bend as X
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

def main() -> List<Nat>:
  +x = S.nat(31n)
  +y = S.nat(17n)
  [S.value((x + y : S.N)),S.value((x * y : S.N))]
