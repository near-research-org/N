import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./cyclic.bend as C
import ./cyclic_pair.bend as R
import ./pairing.bend as V
import ./positive.bend as N
import ./products.bend as A
import ./weyl.bend as W
import ./weyl_word.bend as Y

def position(a: V.Vec) -> W.Move: W.By{a,[]}
def frequency(b: V.Vec) -> W.Move: W.By{[],b}
def times(+n: Nat,a: V.Vec) -> V.Vec:
  match a:
    case Nil{}: []
    case x <> xs: Nat.mul(n,x) <> times(n,xs)
def inverse(p: B.Bits,a: V.Vec) -> V.Vec: times(B.value(p),a)
def laps(+p: B.Bits,+a: V.Vec,+b: V.Vec,n: Nat) -> Y.Moves:
  match n:
    case 0n: []
    case 1n+k:
      frequency(b) <> position(a) <> frequency(inverse(p,b)) <> position(inverse(p,a)) <> laps(p,a,b,k)
def normal(+p: B.Bits,s: W.State) -> W.State: W.act(p,W.By{[],[]},s)
def width(x: V.Vec) -> Nat: List.length(&2,Nat,x)

def shift(+p: B.Bits,+x: Nat,+r: Nat) ->
  {C.red(p,Nat.add(Nat.mul(N.value(p),x),r)) == C.red(p,r) : Nat}:
  %A.flip(x,N.value(p)) : {C.red(p,Nat.add(_,r)) == C.red(p,r) : Nat}
  %P.comm(r,Nat.mul(x,N.value(p))) : {C.red(p,_) == C.red(p,r) : Nat}
  C.shift(p,r,x)

def back(+p: B.Bits,+a: V.Vec,+x: V.Vec,h: M.Le(width(a),width(x))) ->
  {R.shift(p,V.plus(a,inverse(p,a)),x) == R.reduce(p,x) : V.Vec}:
  match a x:
    case Nil{} _: {==}
    case +i <> +rest Nil{}: M.impossible({R.shift(p,V.plus(i <> rest,inverse(p,i <> rest)),[]) == [] : V.Vec},h)
    case +i <> +rest +j <> +tail:
      +l = R.shift(p,V.plus(i <> rest,inverse(p,i <> rest)),j <> tail)
      %shift(p,i,j) : {l == _ <> R.reduce(p,tail) : V.Vec}
      %back(p,rest,tail,h) : {l == C.red(p,Nat.add(Nat.mul(N.value(p),i),j)) <> _ : V.Vec}
      {==}

def scale(+n: Nat,+b: V.Vec,+x: V.Vec) ->
  {V.dot(times(n,b),x) == Nat.mul(n,V.dot(b,x)) : Nat}:
  match b x:
    case Nil{} _: Equal.sym(Nat,Nat.mul(n,0n),0n,A.zero(n))
    case _ <> _ Nil{}: Equal.sym(Nat,Nat.mul(n,0n),0n,A.zero(n))
    case +i <> +rest +j <> +tail:
      +l = V.dot(times(n,i <> rest),j <> tail)
      +d = V.dot(rest,tail)
      %Equal.sym(Nat,Nat.mul(n,Nat.add(Nat.mul(i,j),d)),Nat.add(Nat.mul(n,Nat.mul(i,j)),Nat.mul(n,d)),
        P.add_right(n,Nat.mul(i,j),d)) : {l == _ : Nat}
      %A.assoc(n,i,j) : {l == Nat.add(_,Nat.mul(n,d)) : Nat}
      %scale(n,rest,tail) : {l == Nat.add(Nat.mul(Nat.mul(n,i),j),_) : Nat}
      {==}

def modulation(+p: B.Bits,+b: V.Vec,+x: V.Vec) ->
  {V.dot(V.plus(b,inverse(p,b)),x) == Nat.mul(N.value(p),V.dot(b,x)) : Nat}:
  %scale(B.value(p),b,x) : {V.dot(V.plus(b,inverse(p,b)),x) == Nat.add(V.dot(b,x),_) : Nat}
  V.left(b,inverse(p,b),x)

def after(+p: B.Bits,+u: W.Move,+s: W.State) ->
  {normal(p,W.act(p,u,s)) == W.act(p,u,s) : W.State}:
  match u s:
    case W.By{+a,+b} W.At{+x,+r}:
      +e = Nat.add(V.dot(b,x),r)
      +l = normal(p,W.act(p,W.By{a,b},W.At{x,r}))
      %R.twice(p,V.plus(a,x)) : {l == W.At{_,C.red(p,e)} : W.State}
      %C.small(p,C.red(p,e),C.bound(p,e)) : {l == W.At{R.reduce(p,R.shift(p,a,x)),_} : W.State}
      {==}

def undo_position(+p: B.Bits,+a: V.Vec,+x: V.Vec,+r: Nat,h: M.Le(width(a),width(x))) ->
  {W.act(p,position(a),W.act(p,position(inverse(p,a)),W.At{x,r})) == normal(p,W.At{x,r}) : W.State}:
  +l = W.act(p,position(a),W.act(p,position(inverse(p,a)),W.At{x,r}))
  %back(p,a,x,h) : {l == W.At{_,C.red(p,r)} : W.State}
  W.compose(p,position(a),position(inverse(p,a)),W.At{x,r},{==})

def undo_frequency(+p: B.Bits,+b: V.Vec,+s: W.State) ->
  {W.act(p,frequency(b),W.act(p,frequency(inverse(p,b)),s)) == normal(p,s) : W.State}:
  match s:
    case W.At{+x,+r}:
      +l = W.act(p,frequency(b),W.act(p,frequency(inverse(p,b)),W.At{x,r}))
      %shift(p,V.dot(b,x),r) : {l == W.At{R.reduce(p,x),_} : W.State}
      %modulation(p,b,x) : {l == W.At{R.reduce(p,x),C.red(p,Nat.add(_,r))} : W.State}
      W.compose(p,frequency(b),frequency(inverse(p,b)),W.At{x,r},V.zero(b))

def swap(+p: B.Bits,+a: V.Vec,+b: V.Vec,+s: W.State) ->
  {W.act(p,frequency(b),W.act(p,position(a),s)) ==
    W.spin(p,V.dot(b,a),W.act(p,position(a),W.act(p,frequency(b),s))) : W.State}:
  +l = W.act(p,frequency(b),W.act(p,position(a),s))
  +e = V.dot(b,a)
  +u = W.act(p,position(a),W.act(p,frequency(b),s))
  +v = W.act(p,W.add(position(a),frequency(b)),s)
  %Equal.sym(W.State,u,v,W.compose(p,position(a),frequency(b),s,{==})) : {l == W.spin(p,e,_) : W.State}
  %Equal.sym(V.Vec,V.plus(a,[]),a,V.empty(a)) : {l == W.spin(p,e,W.act(p,W.By{_,b},s)) : W.State}
  %V.empty(b) : {l == W.spin(p,e,W.act(p,W.By{a,_},s)) : W.State}
  W.product(p,frequency(b),position(a),s)

def step(+p: B.Bits,+a: V.Vec,+b: V.Vec,s: W.State) -> W.State:
  W.act(p,frequency(b),W.act(p,position(a),
    W.act(p,frequency(inverse(p,b)),W.act(p,position(inverse(p,a)),s))))

def once(+p: B.Bits,+a: V.Vec,+b: V.Vec,+x: V.Vec,+r: Nat,h: M.Le(width(a),width(x))) ->
  {step(p,a,b,W.At{x,r}) == W.At{R.reduce(p,x),C.red(p,Nat.add(V.dot(b,a),r))} : W.State}:
  +s: W.State = W.At{x,r}
  +l = step(p,a,b,s)
  +t = W.act(p,position(inverse(p,a)),s)
  +e = V.dot(b,a)
  %C.add_right(p,e,r) : {l == W.At{R.reduce(p,x),_} : W.State}
  %undo_position(p,a,x,r,h) : {l == W.spin(p,e,_) : W.State}
  %after(p,position(inverse(p,a)),s) : {l == W.spin(p,e,W.act(p,position(a),_)) : W.State}
  %undo_frequency(p,b,t) : {l == W.spin(p,e,W.act(p,position(a),_)) : W.State}
  swap(p,a,b,W.act(p,frequency(inverse(p,b)),t))

def many(+p: B.Bits,+a: V.Vec,+b: V.Vec,n: Nat,s: W.State) -> W.State:
  match n:
    case 0n: normal(p,s)
    case 1n+k: step(p,a,b,many(p,a,b,k,s))

def width_ok(+p: B.Bits,+x: V.Vec) -> {width(R.reduce(p,x)) == width(x) : Nat}:
  match x:
    case Nil{}: {==}
    case _ <> +tail: Equal.cong(Nat,Nat,n => 1n+n,width(R.reduce(p,tail)),width(tail),width_ok(p,tail))

def orbit(+p: B.Bits,+a: V.Vec,+b: V.Vec,+n: Nat,+x: V.Vec,+r: Nat,
          +h: {Nat.is_le(width(a),width(x)) == True{} : Bool}) ->
  {many(p,a,b,n,W.At{x,r}) == W.At{R.reduce(p,x),C.red(p,Nat.add(Nat.mul(n,V.dot(b,a)),r))} : W.State}:
  match n:
    case 0n: {==}
    case 1n++k:
      +e = V.dot(b,a)
      +y = R.reduce(p,x)
      +v = Nat.mul(k,e)
      +d = C.red(p,Nat.add(v,r))
      %Equal.sym(W.State,many(p,a,b,k,W.At{x,r}),W.At{y,d},orbit(p,a,b,k,x,r,h)) : {step(p,a,b,_) == W.At{y,C.red(p,Nat.add(Nat.add(e,v),r))} : W.State}
      %R.twice(p,x) : {step(p,a,b,W.At{y,d}) == W.At{_,C.red(p,Nat.add(Nat.add(e,v),r))} : W.State}
      %Equal.sym(Nat,Nat.add(Nat.add(e,v),r),Nat.add(e,Nat.add(v,r)),P.assoc(e,v,r)) :
        {step(p,a,b,W.At{y,d}) == W.At{R.reduce(p,y),C.red(p,_)} : W.State}
      %C.add_right(p,e,Nat.add(v,r)) : {step(p,a,b,W.At{y,d}) == W.At{R.reduce(p,y),_} : W.State}
      once(p,a,b,y,d,%Equal.sym(Nat,width(y),width(x),width_ok(p,x)) : M.Le(width(a),_) h)

def closed(+p: B.Bits,+a: V.Vec,+b: V.Vec,+x: V.Vec,+r: Nat,h: M.Le(width(a),width(x))) ->
  {many(p,a,b,N.value(p),W.At{x,r}) == normal(p,W.At{x,r}) : W.State}:
  %shift(p,V.dot(b,a),r) : {many(p,a,b,N.value(p),W.At{x,r}) == W.At{R.reduce(p,x),_} : W.State}
  orbit(p,a,b,N.value(p),x,r,h)

def run(+p: B.Bits,+a: V.Vec,+b: V.Vec,+n: Nat,+s: W.State) ->
  {Y.run(p,laps(p,a,b,n),s) == many(p,a,b,n,s) : W.State}:
  match n:
    case 0n: {==}
    case 1n++k:
      %run(p,a,b,k,s) : {Y.run(p,laps(p,a,b,1n+k),s) == step(p,a,b,_) : W.State}
      {==}

def returns(+p: B.Bits,+a: V.Vec,+b: V.Vec,+x: V.Vec,+r: Nat,h: M.Le(width(a),width(x))) ->
  {Y.run(p,laps(p,a,b,N.value(p)),W.At{x,r}) == normal(p,W.At{x,r}) : W.State}:
  %closed(p,a,b,x,r,h) : {Y.run(p,laps(p,a,b,N.value(p)),W.At{x,r}) == _ : W.State}
  run(p,a,b,N.value(p),W.At{x,r})

# Unit pairing gives a first return time, starting in phase zero.
# Every earlier positive lap still has a nonzero phase.
def first(+p: B.Bits,+a: V.Vec,+b: V.Vec,+j: Nat,+x: V.Vec,h: M.Le(width(a),width(x)),
          unit: {V.dot(b,a) == 1n : Nat},early: M.Le(1n+j,B.value(p))) ->
  {Y.run(p,laps(p,a,b,1n+j),W.At{x,0n}) == W.At{R.reduce(p,x),1n+j} : W.State}:
  +l = Y.run(p,laps(p,a,b,1n+j),W.At{x,0n})
  %C.small(p,1n+j,early) : {l == W.At{R.reduce(p,x),_} : W.State}
  %N.one(1n+j) : {l == W.At{R.reduce(p,x),C.red(p,_)} : W.State}
  %unit : {l == W.At{R.reduce(p,x),C.red(p,Nat.mul(1n+j,_))} : W.State}
  %P.zero(Nat.mul(1n+j,V.dot(b,a))) : {l == W.At{R.reduce(p,x),C.red(p,_)} : W.State}
  %orbit(p,a,b,1n+j,x,0n,h) : {l == _ : W.State}
  run(p,a,b,1n+j,W.At{x,0n})
