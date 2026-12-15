import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ./cyclic.bend as C
import ./cyclic_pair.bend as R
import ./pairing.bend as V
import ./positive.bend as N
import ./products.bend as A

# Split coordinates. By{a,b} translates a basis index by a and
# multiplies by the additive character with frequency b at the old index.
type Move is Data:
  By{a: V.Vec,b: V.Vec}
type State is Data:
  At{x: V.Vec,r: Nat}

def spin(+p: B.Bits,e: Nat,s: State) -> State:
  match s:
    case At{x,r}: At{x,C.red(p,Nat.add(e,r))}
def act(+p: B.Bits,m: Move,s: State) -> State:
  match m s:
    case By{a,b} At{+x,r}: At{R.shift(p,a,x),C.red(p,Nat.add(V.dot(b,x),r))}
def add(u: Move,v: Move) -> Move:
  match u v:
    case By{a,b} By{c,d}: By{V.plus(a,c),V.plus(b,d)}
def cross(u: Move,v: Move) -> Nat:
  match u v:
    case By{_,b} By{c,_}: V.dot(b,c)

def collect(+a: Nat,+b: Nat,+c: Nat,+r: Nat) ->
  {Nat.add(Nat.add(a,b),Nat.add(c,r)) == Nat.add(a,Nat.add(Nat.add(b,c),r)) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(b,c),r),Nat.add(b,Nat.add(c,r)),P.assoc(b,c,r)) :
    {Nat.add(Nat.add(a,b),Nat.add(c,r)) == Nat.add(a,_) : Nat}
  P.assoc(a,b,Nat.add(c,r))

def phase(+p: B.Bits,+b: V.Vec,+c: V.Vec,+d: V.Vec,+x: V.Vec,+r: Nat) ->
  {C.red(p,Nat.add(V.dot(b,R.shift(p,c,x)),C.red(p,Nat.add(V.dot(d,x),r)))) ==
    C.red(p,Nat.add(V.dot(b,c),C.red(p,Nat.add(V.dot(V.plus(b,d),x),r)))) : Nat}:
  +a = V.dot(b,c)
  +u = V.dot(b,x)
  +v = V.dot(d,x)
  +y = V.dot(b,R.shift(p,c,x))
  +z = V.dot(V.plus(b,d),x)
  +l = C.red(p,Nat.add(y,C.red(p,Nat.add(v,r))))
  %Equal.sym(Nat,C.red(p,Nat.add(a,C.red(p,Nat.add(z,r)))),C.red(p,Nat.add(a,Nat.add(z,r))),
    C.add_right(p,a,Nat.add(z,r))) : {l == _ : Nat}
  %Equal.sym(Nat,z,Nat.add(u,v),V.left(b,d,x)) : {l == C.red(p,Nat.add(a,Nat.add(_,r))) : Nat}
  %collect(a,u,v,r) : {l == C.red(p,_) : Nat}
  %V.right(b,c,x) : {l == C.red(p,Nat.add(_,Nat.add(v,r))) : Nat}
  R.add(p,y,C.red(p,Nat.add(v,r)),V.dot(b,V.plus(c,x)),Nat.add(v,r),
    R.dot(p,b,V.plus(c,x)),C.small(p,C.red(p,Nat.add(v,r)),C.bound(p,Nat.add(v,r))))

# Outer shift u follows inner shift v. The scalar uses the
# frequency of u and the displacement of v, in that order.
def product(+p: B.Bits,+u: Move,+v: Move,+s: State) ->
  {act(p,u,act(p,v,s)) == spin(p,cross(u,v),act(p,add(u,v),s)) : State}:
  match u v s:
    case By{+a,+b} By{+c,+d} At{+x,+r}:
      +l = act(p,By{a,b},act(p,By{c,d},At{x,r}))
      +e = C.red(p,Nat.add(V.dot(V.plus(b,d),x),r))
      %R.combine(p,a,c,x) : {l == At{_,C.red(p,Nat.add(V.dot(b,c),e))} : State}
      %phase(p,b,c,d,x,r) : {l == At{R.shift(p,a,R.shift(p,c,x)),_} : State}
      {==}

# Iterate the actual multiplication of phases.
def power(+p: B.Bits,+a: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+i: C.red(p,Nat.add(a,power(p,a,i)))
def exponent(+p: B.Bits,+a: Nat,+n: Nat) -> {power(p,a,n) == C.red(p,Nat.mul(n,a)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+i:
      %C.add_right(p,a,Nat.mul(i,a)) : {power(p,a,1n+i) == _ : Nat}
      %exponent(p,a,i) : {power(p,a,1n+i) == C.red(p,Nat.add(a,_)) : Nat}
      {==}
def finite(+p: B.Bits,+a: Nat) -> {power(p,a,N.value(p)) == 0n : Nat}:
  %C.period(p,a) : {power(p,a,N.value(p)) == _ : Nat}
  %A.flip(N.value(p),a) : {power(p,a,N.value(p)) == C.red(p,_) : Nat}
  exponent(p,a,N.value(p))

def scalar(+p: B.Bits,+u: Move,+s: State) ->
  {spin(p,0n,act(p,u,s)) == act(p,u,s) : State}:
  match u s:
    case By{+a,+b} At{+x,+r}:
      +e = Nat.add(V.dot(b,x),r)
      +t = act(p,By{a,b},At{x,r})
      %C.small(p,C.red(p,e),C.bound(p,e)) :
        {spin(p,0n,t) == At{R.shift(p,a,x),_} : State}
      {==}

def compose(+p: B.Bits,+u: Move,+v: Move,+s: State,h: {cross(u,v) == 0n : Nat}) ->
  {act(p,u,act(p,v,s)) == act(p,add(u,v),s) : State}:
  +l = act(p,u,act(p,v,s))
  %scalar(p,add(u,v),s) : {l == _ : State}
  %h : {l == spin(p,_,act(p,add(u,v),s)) : State}
  product(p,u,v,s)
