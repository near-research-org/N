import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as A
import ../adder/monotone.bend as M
import ../adder/peak.bend as P
import ./record.bend as R

def fill(+x: B.Bits,+m: B.Bits,h: M.Below(x,m)) ->
  {Nat.add(B.value(P.gap(x,m)),B.value(x)) == B.value(m) : Nat}:
  %A.add(P.gap(x,m),x) : {_ == B.value(m) : Nat}
  P.exact(x,m,h)

def Balance(delta: B.Bits,c: B.Bits,d: B.Bits,o: B.Bits,m: B.Bits) -> Type:
  {Nat.add(B.value(delta),Nat.add(B.value(c),B.value(o))) == Nat.add(B.value(m),B.value(d)) : Nat}

def cancel(+c: B.Bits,+d: B.Bits,+o: B.Bits,+m: B.Bits,
           h: M.Below(d,o),k: M.Below(R.score(c,d,o),m)) ->
  Balance(P.gap(R.score(c,d,o),m),c,d,o,m):
  +g = P.gap(d,o)
  +s = R.score(c,d,o)
  +a = B.value(P.gap(s,m))
  +b = B.value(c)
  +e = B.value(d)
  +rhs = Nat.add(B.value(m),e)
  %fill(d,o,h) : {Nat.add(a,Nat.add(b,_)) == rhs : Nat}
  %A.assoc(b,B.value(g),e) : {Nat.add(a,_) == rhs : Nat}
  %A.assoc(a,Nat.add(b,B.value(g)),e) : {_ == rhs : Nat}
  %A.add(c,g) : {Nat.add(Nat.add(a,_),e) == rhs : Nat}
  Equal.cong(Nat,Nat,t => Nat.add(t,e),Nat.add(a,B.value(s)),B.value(m),fill(s,m,k))

def credits(xs: List<&2,R.Row>) -> List<&2,B.Bits>:
  match xs:
    case Nil{}: []
    case R.Point{_,_,c,_} <> ys: c <> credits(ys)

def deltas(xs: List<&2,R.Reading>) -> List<&2,B.Bits>:
  match xs:
    case Nil{}: []
    case R.Gap{_,_,a} <> ys: a <> deltas(ys)

def get(xs: List<&2,B.Bits>,i: Nat) -> B.Bits:
  match xs:
    case Nil{}: B.End{}
    case x <> ys: P.at(ys,x,i)

def At(+xs: List<&2,R.Row>,rs: List<&2,R.Reading>,+i: Nat,o: B.Bits,m: B.Bits) -> Type:
  Balance(get(deltas(rs),i),get(credits(xs),i),get(R.debits(xs),i),o,m)

# Descend all three columns together, retaining both global bounds.
def row(+xs: List<&2,R.Row>,+r: R.Row,+i: Nat,+o: B.Bits,+m: B.Bits,
        h: M.Below(get(R.debits(r <> xs),i),o),
        k: M.Below(get(R.scores(r <> xs,o),i),m)) ->
  At(r <> xs,R.differences(r <> xs,o,m),i,o,m):
  match xs r i:
    case Nil{} R.Point{_,_,c,d} _: cancel(c,d,o,m,h,k)
    case R.Point{_,_,_,_} <> ys R.Point{_,_,c,d} 0n: cancel(c,d,o,m,h,k)
    case R.Point{x,l,c,d} <> ys R.Point{_,_,_,_} 1n+j:
      row(ys,R.Point{x,l,c,d},j,o,m,h,k)

def offset(xs: List<&2,R.Row>) -> B.Bits: P.peak(R.debits(xs))
def high(+xs: List<&2,R.Row>) -> B.Bits: P.peak(R.scores(xs,offset(xs)))

# Every zero-based index, with the same last-entry convention as P.at.
def reference(+xs: List<&2,R.Row>,+r: R.Row,+i: Nat) ->
  At(r <> xs,R.reference(r <> xs),i,offset(r <> xs),high(r <> xs)):
  match r:
    case R.Point{x,l,+c,+d}:
      +p: R.Row = R.Point{x,l,c,d}
      +o = offset(p <> xs)
      row(xs,p,i,o,high(p <> xs),P.bound(R.debits(xs),d,i),
          P.bound(R.scores(xs,o),R.score(c,d,o),i))
