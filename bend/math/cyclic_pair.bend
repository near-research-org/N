import Base
import ../adder/binary.bend as B
import ./cyclic.bend as C
import ./pairing.bend as V

# Evaluate on any natural representatives. Positions are reduced
# after each shift, and phase exponents after each multiplication.
def reduce(+p: B.Bits,x: V.Vec) -> V.Vec:
  match x:
    case Nil{}: []
    case a <> xs: C.red(p,a) <> reduce(p,xs)
def shift(+p: B.Bits,x: V.Vec,y: V.Vec) -> V.Vec: reduce(p,V.plus(x,y))

def twice(+p: B.Bits,+x: V.Vec) -> {reduce(p,reduce(p,x)) == reduce(p,x) : V.Vec}:
  match x:
    case Nil{}: {==}
    case +a <> +xs:
      +l = reduce(p,reduce(p,a <> xs))
      %C.small(p,C.red(p,a),C.bound(p,a)) : {l == _ <> reduce(p,xs) : V.Vec}
      %twice(p,xs) : {l == C.red(p,C.red(p,a)) <> _ : V.Vec}
      {==}

def inner(+p: B.Bits,+x: V.Vec,+y: V.Vec) ->
  {shift(p,x,reduce(p,y)) == shift(p,x,y) : V.Vec}:
  match x y:
    case Nil{} +v: twice(p,v)
    case _ <> _ Nil{}: {==}
    case +a <> +xs +b <> +ys:
      +l = shift(p,a <> xs,reduce(p,b <> ys))
      %C.add_right(p,a,b) : {l == _ <> shift(p,xs,ys) : V.Vec}
      %inner(p,xs,ys) : {l == C.red(p,Nat.add(a,C.red(p,b))) <> _ : V.Vec}
      {==}

def combine(+p: B.Bits,+x: V.Vec,+y: V.Vec,+z: V.Vec) ->
  {shift(p,x,shift(p,y,z)) == shift(p,V.plus(x,y),z) : V.Vec}:
  %Equal.sym(V.Vec,V.plus(V.plus(x,y),z),V.plus(x,V.plus(y,z)),V.assoc(x,y,z)) :
    {shift(p,x,shift(p,y,z)) == reduce(p,_) : V.Vec}
  inner(p,x,V.plus(y,z))

def add(+p: B.Bits,+a: Nat,+b: Nat,+c: Nat,+d: Nat,
        x: {C.red(p,a) == C.red(p,c) : Nat},y: {C.red(p,b) == C.red(p,d) : Nat}) ->
  {C.red(p,Nat.add(a,b)) == C.red(p,Nat.add(c,d)) : Nat}:
  %C.add_left(p,a,b) : {_ == C.red(p,Nat.add(c,d)) : Nat}
  %C.add_left(p,c,d) : {C.red(p,Nat.add(C.red(p,a),b)) == _ : Nat}
  %x : {C.red(p,Nat.add(C.red(p,a),b)) == C.red(p,Nat.add(_,d)) : Nat}
  +r = C.red(p,a)
  %C.add_right(p,r,b) : {_ == C.red(p,Nat.add(r,d)) : Nat}
  %C.add_right(p,r,d) : {C.red(p,Nat.add(r,C.red(p,b))) == _ : Nat}
  %y : {C.red(p,Nat.add(r,C.red(p,b))) == C.red(p,Nat.add(r,_)) : Nat}
  {==}

def dot(+p: B.Bits,+x: V.Vec,+y: V.Vec) ->
  {C.red(p,V.dot(x,reduce(p,y))) == C.red(p,V.dot(x,y)) : Nat}:
  match x y:
    case Nil{} _: {==}
    case _ <> _ Nil{}: {==}
    case +a <> +xs +b <> +ys:
      add(p,Nat.mul(a,C.red(p,b)),V.dot(xs,reduce(p,ys)),Nat.mul(a,b),V.dot(xs,ys),
        C.mul_right(p,a,b),dot(p,xs,ys))
