import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./affine_character.bend as A
import ./cyclic.bend as C
import ./cyclic_pair.bend as R
import ./pairing.bend as V
import ./positive.bend as N
import ./products.bend as U
import ./weyl_loop.bend as L
import ./weyl_word.bend as Y

# One split place. With r*t = 1 mod N, the two shears give
# [ I+r*u*u^T  u ] [x]    [ x+r*u*b ]
# [    u^T     t ] [a]  = [ b=u.x+ta ]
# The distinguished last coordinate is separate, so [] denotes
# any number of leading zeroes when applying the last basis.
type Point is Data:
  At{prefix: V.Vec,last: Nat}
def reduced(+p: B.Bits,x: V.Vec,a: Nat) -> Point: At{R.reduce(p,x),C.red(p,a)}
def end(s: Point) -> Nat:
  match s:
    case At{_,a}: a
def row(+p: B.Bits,u: V.Vec,t: Nat,x: V.Vec,a: Nat) -> Nat:
  C.red(p,Nat.add(V.dot(u,x),Nat.mul(t,a)))
def offset(+p: B.Bits,u: V.Vec,r: Nat,b: Nat) -> V.Vec:
  L.times(C.red(p,Nat.mul(r,b)),u)
def forward(+p: B.Bits,+u: V.Vec,t: Nat,r: Nat,s: Point) -> Point:
  match s:
    case At{+x,a}:
      +b = row(p,u,t,x,a)
      At{R.shift(p,offset(p,u,r,b),x),b}
def diff(+p: B.Bits,d: Nat,b: Nat) -> Nat:
  C.red(p,Nat.add(Nat.mul(B.value(p),d),b))
def inverse(+p: B.Bits,+u: V.Vec,+r: Nat,s: Point) -> Point:
  match s:
    case At{y,+b}:
      +x = R.shift(p,L.inverse(p,offset(p,u,r,b)),y)
      At{x,C.red(p,Nat.mul(r,diff(p,V.dot(u,x),b)))}

def last_row(+p: B.Bits,+u: V.Vec,+t: Nat,+r: Nat,+x: V.Vec,+a: Nat) ->
  {end(forward(p,u,t,r,At{x,a})) == C.red(p,Nat.add(V.dot(u,x),Nat.mul(t,a))) : Nat}: {==}

def ones(+u: V.Vec) -> {L.times(1n,u) == u : V.Vec}:
  match u:
    case Nil{}: {==}
    case +x <> +xs:
      +l = L.times(1n,x <> xs)
      %P.zero(x) : {l == _ <> xs : V.Vec}
      %ones(xs) : {l == Nat.add(x,0n) <> _ : V.Vec}
      {==}
def last_col(+p: B.Bits,+u: V.Vec,+t: Nat,+r: Nat,h: {C.red(p,Nat.mul(t,r)) == 1n : Nat}) ->
  {forward(p,u,t,r,At{[],1n}) == reduced(p,u,t) : Point}:
  +b = C.red(p,t)
  +v = offset(p,u,r,b)
  %Equal.sym(Nat,V.dot(u,[]),0n,V.zero(u)) :
    {At{R.shift(p,offset(p,u,r,C.red(p,Nat.add(_,Nat.mul(t,1n)))),[]),C.red(p,Nat.add(_,Nat.mul(t,1n)))} == reduced(p,u,t) : Point}
  %Equal.sym(Nat,Nat.mul(t,1n),t,N.one(t)) :
    {At{R.shift(p,offset(p,u,r,C.red(p,_)),[]),C.red(p,_)} == reduced(p,u,t) : Point}
  %Equal.sym(V.Vec,V.plus(v,[]),v,V.empty(v)) : {At{R.reduce(p,_),b} == reduced(p,u,t) : Point}
  %ones(u) : {At{R.reduce(p,v),b} == At{R.reduce(p,_),b} : Point}
  %h : {At{R.reduce(p,v),b} == At{R.reduce(p,L.times(_,u)),b} : Point}
  %U.flip(r,t) : {At{R.reduce(p,v),b} == At{R.reduce(p,L.times(C.red(p,_),u)),b} : Point}
  %C.mul_right(p,r,t) : {At{R.reduce(p,v),b} == At{R.reduce(p,L.times(_,u)),b} : Point}
  {==}

def length(+u: V.Vec,+k: Nat) -> {L.width(L.times(k,u)) == L.width(u) : Nat}:
  match u:
    case Nil{}: {==}
    case _ <> +xs:
      Equal.cong(Nat,Nat,j => 1n+j,L.width(L.times(k,xs)),L.width(xs),length(xs,k))

def subtract(+p: B.Bits,+d: Nat,+a: Nat) -> {diff(p,d,C.red(p,Nat.add(d,a))) == C.red(p,a) : Nat}:
  +v = Nat.mul(B.value(p),d)
  +l = diff(p,d,C.red(p,Nat.add(d,a)))
  %L.shift(p,d,a) : {l == _ : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(d,v),a),Nat.add(d,Nat.add(v,a)),P.assoc(d,v,a)) : {l == C.red(p,_) : Nat}
  %C.add_right(p,d,Nat.add(v,a)) : {l == _ : Nat}
  Y.commute(p,v,d,a)

def solve(+p: B.Bits,+u: V.Vec,+t: Nat,+r: Nat,+x: V.Vec,+a: Nat,
          h: {C.red(p,Nat.mul(t,r)) == 1n : Nat}) ->
  {C.red(p,Nat.mul(r,diff(p,V.dot(u,R.reduce(p,x)),row(p,u,t,x,a)))) == C.red(p,a) : Nat}:
  +d = V.dot(u,x)
  +e = V.dot(u,R.reduce(p,x))
  +b = row(p,u,t,x,a)
  +v = B.value(p)
  %Equal.sym(Nat,diff(p,e,b),diff(p,d,b),
    R.add(p,Nat.mul(v,e),b,Nat.mul(v,d),b,
      %C.mul_right(p,v,e) : {_ == C.red(p,Nat.mul(v,d)) : Nat}
      %C.mul_right(p,v,d) : {C.red(p,Nat.mul(v,C.red(p,e))) == _ : Nat}
      %R.dot(p,u,x) : {C.red(p,Nat.mul(v,C.red(p,e))) == C.red(p,Nat.mul(v,_)) : Nat}
      {==},{==})) : {C.red(p,Nat.mul(r,_)) == C.red(p,a) : Nat}
  %Equal.sym(Nat,diff(p,d,b),C.red(p,Nat.mul(t,a)),subtract(p,d,Nat.mul(t,a))) : {C.red(p,Nat.mul(r,_)) == C.red(p,a) : Nat}
  A.unscale(p,r,t,a,%U.flip(t,r) : {C.red(p,_) == 1n : Nat} h)

def unshift(+p: B.Bits,+v: V.Vec,+x: V.Vec,h: M.Le(L.width(v),L.width(x))) ->
  {R.shift(p,L.inverse(p,v),R.shift(p,v,x)) == R.reduce(p,x) : V.Vec}:
  +w = L.inverse(p,v)
  +l = R.shift(p,w,R.shift(p,v,x))
  %L.back(p,v,x,h) : {l == _ : V.Vec}
  %V.comm(w,v) : {l == R.shift(p,_,x) : V.Vec}
  R.combine(p,w,v,x)
def left(+p: B.Bits,+u: V.Vec,+t: Nat,+r: Nat,+x: V.Vec,+a: Nat,
         h: {C.red(p,Nat.mul(t,r)) == 1n : Nat},b: M.Le(L.width(u),L.width(x))) ->
  {inverse(p,u,r,forward(p,u,t,r,At{x,a})) == reduced(p,x,a) : Point}:
  +j = row(p,u,t,x,a)
  +v = offset(p,u,r,j)
  %Equal.sym(V.Vec,R.shift(p,L.inverse(p,v),R.shift(p,v,x)),R.reduce(p,x),
    unshift(p,v,x,%Equal.sym(Nat,L.width(v),L.width(u),length(u,C.red(p,Nat.mul(r,j)))) : M.Le(_,L.width(x)) b)) :
    {At{_,C.red(p,Nat.mul(r,diff(p,V.dot(u,_),j)))} == reduced(p,x,a) : Point}
  %solve(p,u,t,r,x,a,h) :
    {At{R.reduce(p,x),C.red(p,Nat.mul(r,diff(p,V.dot(u,R.reduce(p,x)),j)))} == At{R.reduce(p,x),_} : Point}
  {==}

def restore(+p: B.Bits,+d: Nat,+b: Nat) -> {C.red(p,Nat.add(d,diff(p,d,b))) == C.red(p,b) : Nat}:
  +v = Nat.mul(B.value(p),d)
  +l = C.red(p,Nat.add(d,diff(p,d,b)))
  %L.shift(p,d,b) : {l == _ : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(d,v),b),Nat.add(d,Nat.add(v,b)),P.assoc(d,v,b)) : {l == C.red(p,_) : Nat}
  C.add_right(p,d,Nat.add(v,b))
def recover(+p: B.Bits,+t: Nat,+r: Nat,+d: Nat,+b: Nat,h: {C.red(p,Nat.mul(t,r)) == 1n : Nat}) ->
  {C.red(p,Nat.add(d,Nat.mul(t,C.red(p,Nat.mul(r,diff(p,d,b)))))) == C.red(p,b) : Nat}:
  +z = diff(p,d,b)
  +m = Nat.mul(t,C.red(p,Nat.mul(r,z)))
  %restore(p,d,b) : {C.red(p,Nat.add(d,m)) == _ : Nat}
  R.add(p,d,m,d,z,{==},A.unscale(p,t,r,z,h))

def right(+p: B.Bits,+u: V.Vec,+t: Nat,+r: Nat,+y: V.Vec,+b: Nat,
          h: {C.red(p,Nat.mul(t,r)) == 1n : Nat},g: M.Le(L.width(u),L.width(y))) ->
  {forward(p,u,t,r,inverse(p,u,r,At{y,b})) == reduced(p,y,b) : Point}:
  +v = offset(p,u,r,b)
  +w = L.inverse(p,v)
  +x = R.shift(p,w,y)
  +d = V.dot(u,x)
  +a = C.red(p,Nat.mul(r,diff(p,d,b)))
  %Equal.sym(Nat,row(p,u,t,x,a),C.red(p,b),recover(p,t,r,d,b,h)) :
    {At{R.shift(p,offset(p,u,r,_),x),_} == reduced(p,y,b) : Point}
  %Equal.sym(Nat,C.red(p,Nat.mul(r,C.red(p,b))),C.red(p,Nat.mul(r,b)),C.mul_right(p,r,b)) :
    {At{R.shift(p,L.times(_,u),x),C.red(p,b)} == reduced(p,y,b) : Point}
  %L.back(p,v,y,%Equal.sym(Nat,L.width(v),L.width(u),length(u,C.red(p,Nat.mul(r,b)))) : M.Le(_,L.width(y)) g) :
    {At{R.shift(p,v,x),C.red(p,b)} == At{_,C.red(p,b)} : Point}
  %R.combine(p,v,w,y) : {At{R.shift(p,v,x),C.red(p,b)} == At{_,C.red(p,b)} : Point}
  {==}

# Over Z/5, u=(1,2), t=3, r=2. Use unreduced representatives.
def sample() -> {forward(B.encode(4n),[1n,2n],3n,2n,At{[7n,3n],7n}) == At{[0n,4n],4n} : Point}: {==}
def undo() -> {inverse(B.encode(4n),[1n,2n],2n,At{[0n,4n],4n}) == At{[2n,3n],2n} : Point}: {==}
