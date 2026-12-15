import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./cyclic.bend as C
import ./cyclic_pair.bend as R
import ./fourier.bend as F
import ./last_axis.bend as K
import ./pairing.bend as V
import ./unit_support.bend as U
import ./weyl_loop.bend as L

# One upper vector per place. The length of the last entry t
# determines the number of places. Omitted upper vectors are zero.
def Upper() -> Data: List<&2,V.Vec>
def Column() -> Data: List<&2,K.Point>
def first(xs: Upper) -> V.Vec:
  match xs:
    case Nil{}: []
    case a <> _: a
def rest(xs: Upper) -> Upper:
  match xs:
    case Nil{}: []
    case _ <> tail: tail
def corner(ys: Column) -> V.Vec:
  match ys:
    case Nil{}: []
    case y <> more: K.end(y) <> corner(more)
def column(+p: B.Bits,t: V.Vec,+xs: Upper) -> Column:
  match t:
    case Nil{}: []
    case a <> tail: K.reduced(p,first(xs),a) <> column(p,tail,rest(xs))

# Use a representative of t and the actual modular inverse found
# by search. The last basis vector is fed to the group action.
def inv(+p: B.Bits,a: Nat) -> Nat: F.inv(p,C.red(p,a))
def at(+p: B.Bits,x: V.Vec,+a: Nat) -> K.Point:
  K.forward(p,x,a,inv(p,a),K.At{[],1n})
def image(+p: B.Bits,t: V.Vec,+xs: Upper) -> Column:
  match t:
    case Nil{}: []
    case a <> tail: at(p,first(xs),a) <> image(p,tail,rest(xs))
def inverse_ok(+p: B.Bits,+a: Nat,h: {F.unit(p,C.red(p,a)) == True{} : Bool}) ->
  {C.red(p,Nat.mul(a,inv(p,a))) == 1n : Nat}:
  %C.mul_left(p,a,inv(p,a)) : {_ == 1n : Nat}
  F.valid(C.red(p,Nat.mul(C.red(p,a),inv(p,a))),h)

def complete(+p: B.Bits,+t: V.Vec,+xs: Upper,h: {U.units(p,t) == True{} : Bool}) ->
  {image(p,t,xs) == column(p,t,xs) : Column}:
  match t:
    case Nil{}: {==}
    case +a <> +tail:
      +l = image(p,a <> tail,xs)
      F.both(F.unit(p,C.red(p,a)),U.units(p,tail),h,{l == column(p,a <> tail,xs) : Column},q => r =>
        %K.last_col(p,first(xs),a,inv(p,a),inverse_ok(p,a,q)) : {l == _ <> column(p,tail,rest(xs)) : Column}
        %complete(p,tail,rest(xs),r) : {l == at(p,first(xs),a) <> _ : Column}
        {==})

def projection(+p: B.Bits,+t: V.Vec,+xs: Upper) ->
  {corner(column(p,t,xs)) == R.reduce(p,t) : V.Vec}:
  match t:
    case Nil{}: {==}
    case +a <> +tail:
      %projection(p,tail,rest(xs)) : {corner(column(p,a <> tail,xs)) == C.red(p,a) <> _ : V.Vec}
      {==}

def recover(+p: B.Bits,+xs: Upper,+t: V.Vec,h: {U.units(p,t) == True{} : Bool},
            c: {R.reduce(p,t) == t : V.Vec}) ->
  {corner(image(p,t,xs)) == t : V.Vec}:
  %c : {corner(image(p,t,xs)) == _ : V.Vec}
  %Equal.sym(Column,image(p,t,xs),column(p,t,xs),complete(p,t,xs,h)) : {corner(_) == R.reduce(p,t) : V.Vec}
  projection(p,t,xs)
