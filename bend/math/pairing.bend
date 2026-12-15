import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./products.bend as A

# Missing coordinates contribute zero. Addition keeps the longer
# width, while the pairing needs only the common prefix.
def Vec() -> Data: List<&2,Nat>
def plus(xs: Vec,ys: Vec) -> Vec:
  match xs:
    case Nil{}: ys
    case x <> us:
      match ys:
        case Nil{}: x <> us
        case y <> vs: Nat.add(x,y) <> plus(us,vs)
def dot(xs: Vec,ys: Vec) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> us:
      match ys:
        case Nil{}: 0n
        case y <> vs: Nat.add(Nat.mul(x,y),dot(us,vs))

def empty(+x: Vec) -> {plus(x,[]) == x : Vec}:
  match x:
    case Nil{}: {==}
    case _ <> _: {==}
def zero(+x: Vec) -> {dot(x,[]) == 0n : Nat}:
  match x:
    case Nil{}: {==}
    case _ <> _: {==}

def assoc(+x: Vec,+y: Vec,+z: Vec) ->
  {plus(plus(x,y),z) == plus(x,plus(y,z)) : Vec}:
  match x y z:
    case Nil{} _ _: {==}
    case _ <> _ Nil{} _: {==}
    case _ <> _ _ <> _ Nil{}: {==}
    case +a <> +u +b <> +v +c <> +w:
      +l = plus(plus(a <> u,b <> v),c <> w)
      %P.assoc(a,b,c) : {l == _ <> plus(u,plus(v,w)) : Vec}
      %assoc(u,v,w) : {l == Nat.add(Nat.add(a,b),c) <> _ : Vec}
      {==}

def comm(+x: Vec,+y: Vec) -> {plus(x,y) == plus(y,x) : Vec}:
  match x y:
    case Nil{} +v: Equal.sym(Vec,plus(v,[]),v,empty(v))
    case _ <> _ Nil{}: {==}
    case +a <> +u +b <> +v:
      +l = plus(a <> u,b <> v)
      %P.comm(a,b) : {l == _ <> plus(v,u) : Vec}
      %comm(u,v) : {l == Nat.add(a,b) <> _ : Vec}
      {==}

def symmetric(+x: Vec,+y: Vec) -> {dot(x,y) == dot(y,x) : Nat}:
  match x y:
    case Nil{} +v: Equal.sym(Nat,dot(v,[]),0n,zero(v))
    case _ <> _ Nil{}: {==}
    case +a <> +u +b <> +v:
      +l = dot(a <> u,b <> v)
      %A.flip(a,b) : {l == Nat.add(_,dot(v,u)) : Nat}
      %symmetric(u,v) : {l == Nat.add(Nat.mul(a,b),_) : Nat}
      {==}

def left(+x: Vec,+y: Vec,+z: Vec) ->
  {dot(plus(x,y),z) == Nat.add(dot(x,z),dot(y,z)) : Nat}:
  match x y z:
    case Nil{} _ _: {==}
    case +a <> +u Nil{} +w:
      +d = dot(a <> u,w)
      Equal.sym(Nat,Nat.add(d,0n),d,P.zero(d))
    case _ <> _ _ <> _ Nil{}: {==}
    case +a <> +u +b <> +v +c <> +w:
      +l = dot(plus(a <> u,b <> v),c <> w)
      +i = Nat.mul(a,c)
      +j = Nat.mul(b,c)
      %P.interchange(i,j,dot(u,w),dot(v,w)) : {l == _ : Nat}
      %M.distribute(a,b,c) : {l == Nat.add(_,Nat.add(dot(u,w),dot(v,w))) : Nat}
      %left(u,v,w) : {l == Nat.add(Nat.mul(Nat.add(a,b),c),_) : Nat}
      {==}

def right(+x: Vec,+y: Vec,+z: Vec) ->
  {dot(x,plus(y,z)) == Nat.add(dot(x,y),dot(x,z)) : Nat}:
  +l = dot(x,plus(y,z))
  %symmetric(y,x) : {l == Nat.add(_,dot(x,z)) : Nat}
  %symmetric(z,x) : {l == Nat.add(dot(y,x),_) : Nat}
  %symmetric(plus(y,z),x) : {_ == Nat.add(dot(y,x),dot(z,x)) : Nat}
  left(y,z,x)
