import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ./cyclic.bend as C
import ./cyclic_pair.bend as R
import ./pairing.bend as V
import ./positive.bend as N
import ./weyl.bend as W

# Operators in product order. The rightmost acts first.
def Moves() -> Data: List<&2,W.Move>
type Product is Data:
  At{move: W.Move,exponent: Nat}
def join(+x: W.Move,v: Product) -> Product:
  match v:
    case At{+y,e}: At{W.add(x,y),Nat.add(e,W.cross(x,y))}
def collect(ms: Moves) -> Product:
  match ms:
    case Nil{}: At{W.By{[],[]},0n}
    case x <> more: join(x,collect(more))
def apply(+p: B.Bits,v: Product,s: W.State) -> W.State:
  match v:
    case At{x,e}: W.spin(p,e,W.act(p,x,s))
def run(+p: B.Bits,ms: Moves,s: W.State) -> W.State:
  match ms:
    case Nil{}: W.act(p,W.By{[],[]},s)
    case x <> rest: W.act(p,x,run(p,rest,s))

def sum(+p: B.Bits,+a: Nat,+b: Nat,+s: W.State) ->
  {W.spin(p,a,W.spin(p,b,s)) == W.spin(p,Nat.add(a,b),s) : W.State}:
  match s:
    case W.At{+x,+r}:
      +l = W.spin(p,a,W.spin(p,b,W.At{x,r}))
      %Equal.sym(Nat,Nat.add(Nat.add(a,b),r),Nat.add(a,Nat.add(b,r)),P.assoc(a,b,r)) :
        {l == W.At{x,C.red(p,_)} : W.State}
      %C.add_right(p,a,Nat.add(b,r)) : {l == W.At{x,_} : W.State}
      {==}

def commute(+p: B.Bits,+a: Nat,+b: Nat,+r: Nat) ->
  {C.red(p,Nat.add(a,C.red(p,Nat.add(b,r)))) == C.red(p,Nat.add(b,C.red(p,Nat.add(a,r)))) : Nat}:
  +l = C.red(p,Nat.add(a,C.red(p,Nat.add(b,r))))
  %Equal.sym(Nat,C.red(p,Nat.add(b,C.red(p,Nat.add(a,r)))),C.red(p,Nat.add(b,Nat.add(a,r))),
    C.add_right(p,b,Nat.add(a,r))) : {l == _ : Nat}
  %P.swap(a,b,r) : {l == C.red(p,_) : Nat}
  C.add_right(p,a,Nat.add(b,r))

def central(+p: B.Bits,+x: W.Move,+a: Nat,+s: W.State) ->
  {W.act(p,x,W.spin(p,a,s)) == W.spin(p,a,W.act(p,x,s)) : W.State}:
  match x s:
    case W.By{+u,+v} W.At{+z,+r}:
      %commute(p,V.dot(v,z),a,r) :
        {W.act(p,W.By{u,v},W.spin(p,a,W.At{z,r})) == W.At{R.shift(p,u,z),_} : W.State}
      {==}

def extend(+p: B.Bits,+x: W.Move,+v: Product,+s: W.State) ->
  {W.act(p,x,apply(p,v,s)) == apply(p,join(x,v),s) : W.State}:
  match v:
    case At{+y,+e}:
      +l = W.act(p,x,apply(p,At{y,e},s))
      %sum(p,e,W.cross(x,y),W.act(p,W.add(x,y),s)) : {l == _ : W.State}
      %W.product(p,x,y,s) : {l == W.spin(p,e,_) : W.State}
      central(p,x,e,W.act(p,y,s))

def exact(+p: B.Bits,+ms: Moves,+s: W.State) ->
  {run(p,ms,s) == apply(p,collect(ms),s) : W.State}:
  match ms:
    case Nil{}:
      match s:
        case W.At{+x,+r}:
          %C.small(p,C.red(p,r),C.bound(p,r)) :
            {W.At{R.reduce(p,x),_} == apply(p,collect([]),W.At{x,r}) : W.State}
          {==}
    case +x <> +rest:
      %extend(p,x,collect(rest),s) : {run(p,x <> rest,s) == _ : W.State}
      %exact(p,rest,s) : {run(p,x <> rest,s) == W.act(p,x,_) : W.State}
      {==}

def phase(+p: B.Bits,v: Product) -> Nat:
  match v:
    case At{_,e}: C.red(p,e)
def finite(+p: B.Bits,+ms: Moves) -> {W.power(p,phase(p,collect(ms)),N.value(p)) == 0n : Nat}:
  W.finite(p,phase(p,collect(ms)))
