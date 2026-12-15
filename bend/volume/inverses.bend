import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ../primes/division.bend as D
import ../math/rational.bend as Q
import ../math/units.bend as U
import ../math/local.bend as L
import ./integral.bend as I

def one(n: Nat) -> Bool:
  match n:
    case 1n: True{}
    case _: False{}

def exact(+n: Nat,h: {one(n) == True{} : Bool}) -> {n == 1n : Nat}:
  match n:
    case 0n: M.impossible({0n == 1n : Nat},h)
    case 1n: {==}
    case 2n+k: M.impossible({2n+k == 1n : Nat},h)

def hit(d: B.Bits,u: B.Bits,r: Nat) -> Bool:
  one(B.value(D.times(d,u,B.encode(1n+r))))

# Search 1 through p-1 for small moduli p = 2+r. Only the final
# residue matters for soundness, even when p is composite.
def choose(yes: Bool,u: B.Bits,v: B.Bits) -> B.Bits:
  match yes:
    case True{}: u
    case False{}: v

def search(+d: B.Bits,+r: Nat,fuel: Nat,+u: B.Bits) -> B.Bits:
  match fuel:
    case 0n: u
    case 1n+k: choose(hit(d,u,r),u,search(d,r,k,B.bump(u,True{})))

def candidate(+d: B.Bits,+r: Nat) -> B.Bits:
  search(D.residue(d,B.encode(1n+r)),r,r,B.encode(1n))

def witness(+d: B.Bits,+u: B.Bits,+r: Nat,h: {hit(d,u,r) == True{} : Bool}) ->
  U.Invertible(B.value(d),2n+r):
  +x = B.mul(d,u)
  +m = B.encode(1n+r)
  +q = B.value(D.quotient(D.divide(x,m)))
  +a = B.value(D.residue(x,m))
  (B.value(u),q,
    %P.mul(d,u) : {_ == 1n+Nat.mul(q,2n+r) : Nat}
    %exact(a,h) : {B.value(x) == Nat.add(_,Nat.mul(q,2n+r)) : Nat}
    Equal.sym(Nat,Nat.add(a,Nat.mul(q,2n+r)),B.value(x),L.reconstruction(x,r)))

def both(+a: Bool,+b: Bool,h: {(a && b) == True{} : Bool},-T: Type,
         k: {a == True{} : Bool} -> {b == True{} : Bool} -> T) -> T:
  match a:
    case False{}: M.impossible(T,h)
    case True{}: k({==},h)

def row(xs: List<&2,Q.Q>,+r: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> tail:
      +d = L.denominator(x)
      hit(d,candidate(d,r),r) && row(tail,r)

def check(xs: List<&2,List<&2,Q.Q>>,+r: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case xs0 <> tail: row(xs0,r) && check(tail,r)

def certify_row(+xs: List<&2,Q.Q>,+r: Nat,h: {row(xs,r) == True{} : Bool}) -> I.Row(xs,2n+r):
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +d = L.denominator(x)
      +u = candidate(d,r)
      both(hit(d,u,r),row(tail,r),h,I.Row(x <> tail,2n+r),
        a => b => (witness(d,u,r,a),certify_row(tail,r,b)))

def certify(+xs: List<&2,List<&2,Q.Q>>,+r: Nat,h: {check(xs,r) == True{} : Bool}) -> I.Matrix(xs,2n+r):
  match xs:
    case Nil{}: {==}
    case +xs0 <> +tail:
      both(row(xs0,r),check(tail,r),h,I.Matrix(xs0 <> tail,2n+r),
        a => b => (certify_row(xs0,r,a),certify(tail,r,b)))

def sample() -> List<&2,List<&2,Q.Q>>:
  [[Q.unit(1n),Q.natural(2n)],[Q.neg(Q.unit(6n)),Q.mul(Q.unit(1n),Q.unit(2n))]]

def at_five() -> I.Matrix(sample(),5n): certify(sample(),3n,{==})
def at_three() -> {check(sample(),1n) == False{} : Bool}: {==}
def nonunit() -> {check([[Q.unit(3n)]],4n) == False{} : Bool}: {==}
