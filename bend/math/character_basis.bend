import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ./cyclic.bend as C
import ./cyclic_pair.bend as R
import ./pairing.bend as V
import ./products.bend as A
import ./weyl_loop.bend as L

# Vectors are finite with implicit trailing zeros. Probe coordinate i
# with i leading zeros and a single 1. Extract reduced exponents.
def pad(i: Nat,xs: V.Vec) -> V.Vec:
  match i:
    case 0n: xs
    case 1n+j: 0n <> pad(j,xs)
def weights(~f: @+x:V.Vec -> Nat,+p: B.Bits,n: Nat,+i: Nat) -> V.Vec:
  match n:
    case 0n: []
    case 1n+k: C.red(p,f(pad(i,[1n]))) <> weights(~f,p,k,1n+i)

def together(+i: Nat,+x: V.Vec,+y: V.Vec) ->
  {V.plus(pad(i,x),pad(i,y)) == pad(i,V.plus(x,y)) : V.Vec}:
  match i:
    case 0n: {==}
    case 1n++j:
      %together(j,x,y) : {V.plus(pad(1n+j,x),pad(1n+j,y)) == 0n <> _ : V.Vec}
      {==}

# An idempotent additive value vanishes modulo the period.
def vanish(+p: B.Bits,+x: Nat,h: {C.red(p,x) == C.red(p,Nat.add(x,x)) : Nat}) ->
  {C.red(p,x) == C.red(p,0n) : Nat}:
  +b = Nat.mul(B.value(p),x)
  %L.shift(p,x,x) : {_ == C.red(p,0n) : Nat}
  %L.shift(p,x,0n) : {C.red(p,Nat.add(Nat.add(x,b),x)) == _ : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(x,b),0n),Nat.add(x,b),P.zero(Nat.add(x,b))) :
    {C.red(p,Nat.add(Nat.add(x,b),x)) == C.red(p,_) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(x,b),x),Nat.add(x,Nat.add(b,x)),P.assoc(x,b,x)) :
    {C.red(p,_) == C.red(p,Nat.add(x,b)) : Nat}
  %P.comm(x,b) : {C.red(p,Nat.add(x,_)) == C.red(p,Nat.add(x,b)) : Nat}
  %P.assoc(x,x,b) : {C.red(p,_) == C.red(p,Nat.add(x,b)) : Nat}
  R.add(p,Nat.add(x,x),b,x,b,Equal.sym(Nat,C.red(p,x),C.red(p,Nat.add(x,x)),h),{==})

def increment(~f: @+x:V.Vec -> Nat,~p: B.Bits,
    ~additive: @+x:V.Vec -> @+y:V.Vec -> {C.red(p,f(V.plus(x,y))) == C.red(p,Nat.add(f(x),f(y))) : Nat},
    +i: Nat,+xs: V.Vec,+k: Nat,+r: Nat,h: {C.red(p,f(pad(i,0n <> xs))) == C.red(p,r) : Nat}) ->
  {C.red(p,f(pad(i,k <> xs))) == C.red(p,Nat.add(Nat.mul(C.red(p,f(pad(i,[1n]))),k),r)) : Nat}:
  match k:
    case 0n:
      +w = C.red(p,f(pad(i,[1n])))
      %Equal.sym(Nat,Nat.mul(w,0n),0n,A.zero(w)) :
        {C.red(p,f(pad(i,0n <> xs))) == C.red(p,Nat.add(_,r)) : Nat}
      h
    case 1n++j:
      +a = pad(i,[1n])
      +b = pad(i,j <> xs)
      +w = C.red(p,f(a))
      +l = C.red(p,f(pad(i,(1n+j) <> xs)))
      +s = Nat.add(Nat.mul(w,j),r)
      %Equal.sym(Nat,Nat.mul(w,1n+j),Nat.add(w,Nat.mul(w,j)),P.mul_succ(w,j)) :
        {l == C.red(p,Nat.add(_,r)) : Nat}
      %Equal.sym(Nat,Nat.add(Nat.add(w,Nat.mul(w,j)),r),Nat.add(w,s),P.assoc(w,Nat.mul(w,j),r)) :
        {l == C.red(p,_) : Nat}
      %together(i,[1n],j <> xs) : {C.red(p,f(_)) == C.red(p,Nat.add(w,s)) : Nat}
      %Equal.sym(Nat,C.red(p,f(V.plus(a,b))),C.red(p,Nat.add(f(a),f(b))),additive(a,b)) :
        {_ == C.red(p,Nat.add(w,s)) : Nat}
      %Equal.sym(Nat,C.red(p,Nat.add(w,s)),C.red(p,Nat.add(f(a),s)),C.add_left(p,f(a),s)) :
        {C.red(p,Nat.add(f(a),f(b))) == _ : Nat}
      R.add(p,f(a),f(b),f(a),s,{==},increment(~f,~p,~additive,i,xs,j,r,h))

def next(+i: Nat,+xs: V.Vec) -> {pad(1n+i,xs) == pad(i,0n <> xs) : V.Vec}:
  match i:
    case 0n: {==}
    case 1n++j:
      %next(j,xs) : {pad(2n+j,xs) == 0n <> _ : V.Vec}
      {==}

# No normalization hypothesis. Additivity forces zero on each zero
# vector and reconstructs every value from the same sequence of probes.
def classify(~f: @+x:V.Vec -> Nat,~p: B.Bits,
    ~additive: @+x:V.Vec -> @+y:V.Vec -> {C.red(p,f(V.plus(x,y))) == C.red(p,Nat.add(f(x),f(y))) : Nat},
    +xs: V.Vec,+i: Nat) ->
  {C.red(p,f(pad(i,xs))) == C.red(p,V.dot(weights(~f,p,L.width(xs),i),xs)) : Nat}:
  match xs:
    case Nil{}:
      +a = pad(i,[])
      vanish(p,f(a),
        %together(i,[],[]) : {C.red(p,f(_)) == C.red(p,Nat.add(f(a),f(a))) : Nat}
        additive(a,a))
    case +k <> +tail:
      +r = V.dot(weights(~f,p,L.width(tail),1n+i),tail)
      increment(~f,~p,~additive,i,tail,k,r,
        %next(i,tail) : {C.red(p,f(_)) == C.red(p,r) : Nat}
        classify(~f,~p,~additive,tail,1n+i))

def expand(~f: @+x:V.Vec -> Nat,~p: B.Bits,
    ~additive: @+x:V.Vec -> @+y:V.Vec -> {C.red(p,f(V.plus(x,y))) == C.red(p,Nat.add(f(x),f(y))) : Nat},
    +xs: V.Vec) ->
  {C.red(p,f(xs)) == C.red(p,V.dot(weights(~f,p,L.width(xs),0n),xs)) : Nat}:
  classify(~f,~p,~additive,xs,0n)

# Conversely every weight vector gives an additive exponent. Values
# at the basis probes distinguish unequal coordinates modulo N.
def linear(+p: B.Bits,+w: V.Vec,+x: V.Vec,+y: V.Vec) ->
  {C.red(p,V.dot(w,V.plus(x,y))) == C.red(p,Nat.add(V.dot(w,x),V.dot(w,y))) : Nat}:
  Equal.cong(Nat,Nat,t => C.red(p,t),V.dot(w,V.plus(x,y)),Nat.add(V.dot(w,x),V.dot(w,y)),V.right(w,x,y))

def coordinate(w: V.Vec,i: Nat) -> Nat:
  match w i:
    case Nil{} _: 0n
    case a <> _ 0n: a
    case _ <> ws 1n+j: coordinate(ws,j)

def probe(+w: V.Vec,+i: Nat) -> {V.dot(w,pad(i,[1n])) == coordinate(w,i) : Nat}:
  match w i:
    case Nil{} _: {==}
    case +a <> +ws 0n:
      %Equal.sym(Nat,V.dot(ws,[]),0n,V.zero(ws)) : {Nat.add(Nat.mul(a,1n),_) == a : Nat}
      %Equal.sym(Nat,Nat.mul(a,1n),Nat.add(a,0n),A.flip(a,1n)) : {Nat.add(_,0n) == a : Nat}
      %Equal.sym(Nat,Nat.add(a,0n),a,P.zero(a)) : {Nat.add(_,0n) == a : Nat}
      P.zero(a)
    case +a <> +ws 1n++j:
      %Equal.sym(Nat,Nat.mul(a,0n),0n,A.zero(a)) :
        {Nat.add(_,V.dot(ws,pad(j,[1n]))) == coordinate(ws,j) : Nat}
      probe(ws,j)

def unique(+p: B.Bits,+w: V.Vec,+v: V.Vec,+i: Nat,
    eq: {C.red(p,V.dot(w,pad(i,[1n]))) == C.red(p,V.dot(v,pad(i,[1n]))) : Nat}) ->
  {C.red(p,coordinate(w,i)) == C.red(p,coordinate(v,i)) : Nat}:
  %probe(w,i) : {C.red(p,_) == C.red(p,coordinate(v,i)) : Nat}
  %probe(v,i) : {C.red(p,V.dot(w,pad(i,[1n]))) == C.red(p,_) : Nat}
  eq
