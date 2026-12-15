import Base
import ./binary.bend as B
import ./order.bend as O
import ./monotone.bend as M
import ./proof.bend as P

def pick(b: Bool,x: B.Bits,y: B.Bits) -> B.Bits:
  match b:
    case True{}: y
    case False{}: x

def larger(+x: B.Bits,+m: B.Bits) -> B.Bits: pick(O.le(x,m),x,m)

def peak(xs: List<&2,B.Bits>) -> B.Bits:
  match xs:
    case Nil{}: B.End{}
    case x <> Nil{}: x
    case x <> y <> ys: larger(x,peak(y <> ys))

def gap(+x: B.Bits,+m: B.Bits) -> B.Bits: O.sub(m,x)

# Zero-based lookup in a nonempty list. Past the end, repeat the last entry.
def at(xs: List<&2,B.Bits>,x: B.Bits,i: Nat) -> B.Bits:
  match xs i:
    case Nil{} _: x
    case y <> ys 0n: x
    case y <> ys 1n+j: at(ys,y,j)

def reverse(+a: Nat,+b: Nat,h: {Nat.is_le(a,b) == False{} : Bool}) -> M.Le(b,a):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: M.impossible(M.Le(1n+j,0n),Equal.sym(Bool,True{},False{},h))
    case 1n+k 0n: {==}
    case 1n+k 1n+j: reverse(k,j,h)

def left(+x: B.Bits,+y: B.Bits,+b: Bool,h: {Nat.is_le(B.value(x),B.value(y)) == b : Bool}) ->
  M.Below(x,pick(b,x,y)):
  match b:
    case True{}: h
    case False{}: M.same(B.value(x))

def right(+x: B.Bits,+y: B.Bits,+b: Bool,h: {Nat.is_le(B.value(x),B.value(y)) == b : Bool}) ->
  M.Below(y,pick(b,x,y)):
  match b:
    case True{}: M.same(B.value(y))
    case False{}: reverse(B.value(x),B.value(y),h)

def test(+x: B.Bits,+y: B.Bits) -> {Nat.is_le(B.value(x),B.value(y)) == O.le(x,y) : Bool}:
  Equal.sym(Bool,O.le(x,y),Nat.is_le(B.value(x),B.value(y)),O.le_ok(x,y))

def bound(+xs: List<&2,B.Bits>,+x: B.Bits,+i: Nat) ->
  M.Below(at(xs,x,i),peak(x <> xs)):
  match xs i:
    case Nil{} _: M.same(B.value(x))
    case y <> ys 0n:
      +m = peak(y <> ys)
      left(x,m,O.le(x,m),test(x,m))
    case y <> ys 1n+j:
      +m = peak(y <> ys)
      M.trans(B.value(at(ys,y,j)),B.value(m),B.value(peak(x <> y <> ys)),
        bound(ys,y,j),right(x,m,O.le(x,m),test(x,m)))

def restore(+a: Nat,+b: Nat,h: M.Le(a,b)) -> {Nat.add(a,Nat.sub(b,a)) == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+k 0n: M.impossible({Nat.add(1n+k,0n) == 0n : Nat},h)
    case 1n+k 1n+j:
      Equal.cong(Nat,Nat,t => 1n+t,Nat.add(k,Nat.sub(j,k)),j,restore(k,j,h))

def exact(+x: B.Bits,+m: B.Bits,h: M.Below(x,m)) ->
  {B.value(B.add(gap(x,m),x)) == B.value(m) : Nat}:
  +v = B.value(B.add(gap(x,m),x))
  %restore(B.value(x),B.value(m),h) : {v == _ : Nat}
  %O.sub_ok(m,x) : {v == Nat.add(B.value(x),_) : Nat}
  %P.comm(B.value(gap(x,m)),B.value(x)) : {v == _ : Nat}
  P.add(gap(x,m),x)

def restored(+xs: List<&2,B.Bits>,+x: B.Bits,+i: Nat) ->
  {B.value(B.add(gap(at(xs,x,i),peak(x <> xs)),at(xs,x,i))) == B.value(peak(x <> xs)) : Nat}:
  exact(at(xs,x,i),peak(x <> xs),bound(xs,x,i))

def step(b: Bool,i: Nat) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n+i

def index(+xs: List<&2,B.Bits>,+x: B.Bits) -> Nat:
  match xs:
    case Nil{}: 0n
    case y <> ys: step(O.le(x,peak(y <> ys)),index(ys,y))

def witness(+x: B.Bits,+y: B.Bits,+ys: List<&2,B.Bits>,+b: Bool,
            h: {at(ys,y,index(ys,y)) == peak(y <> ys) : B.Bits}) ->
  {at(y <> ys,x,step(b,index(ys,y))) == pick(b,x,peak(y <> ys)) : B.Bits}:
  match b:
    case False{}: {==}
    case True{}: h

def attained(+xs: List<&2,B.Bits>,+x: B.Bits) ->
  {at(xs,x,index(xs,x)) == peak(x <> xs) : B.Bits}:
  match xs:
    case Nil{}: {==}
    case y <> ys: witness(x,y,ys,O.le(x,peak(y <> ys)),attained(ys,y))
