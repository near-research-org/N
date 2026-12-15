import Base
import ./class.bend as A
import ./window.bend as W
import ./sums.bend as S
import ./balance.bend as Balance
import ./division.bend as D
import ./euclid.bend as E
import ../adder/binary.bend as B
import ../math/log.bend as L

def witnesses() -> List<W.Witness>:
  [W.Prime{14n,23n,[2n,2n,2n,2n,2n,3n,5n,7n,7n,11n]},
   W.Prime{43n,17n,[2n,2n,2n,2n,3n,5n,7n,11n,43n]},
   W.Prime{46n,31n,[2n,2n,2n,2n,2n,3n,5n,7n,11n,23n]}]

def early() -> {W.interval(1n,37n,[]) == True{} : Bool}: {==}
def gap() -> {W.interval(37n,38n,[]) == False{} : Bool}: {==}
def extension() -> {W.interval(37n,38n,witnesses()) == True{} : Bool}: {==}

def base(n: Nat) -> Nat: B.value(S.base(B.encode(n)))
def prime_powers() ->
  {[base(1n),base(2n),base(4n),base(9n),base(225n),base(27n),base(97n)] ==
    [0n,2n,2n,3n,0n,3n,97n] : List<Nat>}: {==}
def charge(x: B.Bits) -> Nat: B.value(S.factor(S.symbol(A.d(),x)))
def weights() ->
  {[charge(A.candidate(1n)),charge(A.d()),charge(A.candidate(14n))] == [0n,1n,2n] : List<Nat>}: {==}

def log_two() -> {D.equal(L.log_two(12n),B.mul(B.encode(43n),B.encode(66n))) == True{} : Bool}: {==}
def log_nine() -> {D.equal(L.log(12n,B.encode(8n)),B.mul(B.encode(52n),B.encode(173n))) == True{} : Bool}: {==}
