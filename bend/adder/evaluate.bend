import Base
import ./binary.bend as B
import ./proof.bend as P
import ./order.bend as O
import ./monotone.bend as M

# Compare two natural expressions by evaluating both on the measured
# bits. The proof checker never has to unfold the natural products.
type Expr is Data:
  Word{bits: B.Bits}
  Plus{left: Expr,right: Expr}
  Times{left: Expr,right: Expr}

def value(e: Expr) -> Nat:
  match e:
    case Word{w}: B.value(w)
    case Plus{a,b}: Nat.add(value(a),value(b))
    case Times{a,b}: Nat.mul(value(a),value(b))

def run(e: Expr) -> B.Bits:
  match e:
    case Word{w}: w
    case Plus{a,b}: B.add(run(a),run(b))
    case Times{a,b}: B.mul(run(a),run(b))

def correct(+e: Expr) -> {B.value(run(e)) == value(e) : Nat}:
  match e:
    case Word{w}: {==}
    case Plus{+a,+b}:
      %correct(a) : {B.value(run(Plus{a,b})) == Nat.add(_,value(b)) : Nat}
      %correct(b) : {B.value(run(Plus{a,b})) == Nat.add(B.value(run(a)),_) : Nat}
      P.add(run(a),run(b))
    case Times{+a,+b}:
      %correct(a) : {B.value(run(Times{a,b})) == Nat.mul(_,value(b)) : Nat}
      %correct(b) : {B.value(run(Times{a,b})) == Nat.mul(B.value(run(a)),_) : Nat}
      P.mul(run(a),run(b))

def le(a: Expr,b: Expr) -> Bool: O.le(run(a),run(b))

def below(+a: Expr,+b: Expr,h: {le(a,b) == True{} : Bool}) ->
  M.Le(value(a),value(b)):
  %correct(a) : M.Le(_,value(b))
  %correct(b) : M.Le(B.value(run(a)),_)
  %O.le_ok(run(a),run(b)) : {_ == True{} : Bool}
  h

def meet(+a: Nat,+b: Nat,l: M.Le(a,b),r: M.Le(b,a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 1n+n 0n: M.impossible({1n+n == 0n : Nat},l)
    case 0n 1n+n: M.impossible({0n == 1n+n : Nat},r)
    case 1n+x 1n+y:
      Equal.cong(Nat,Nat,z => 1n+z,x,y,meet(x,y,l,r))

def Same(+a: Expr,+b: Expr) -> Type:
  ({le(a,b) == True{} : Bool} & {le(b,a) == True{} : Bool})

def equal(+a: Expr,+b: Expr,h: Same(a,b)) -> {value(a) == value(b) : Nat}:
  (l,r) = h
  meet(value(a),value(b),below(a,b,l),below(b,a,r))
