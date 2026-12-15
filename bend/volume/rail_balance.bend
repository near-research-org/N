import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/floor.bend as F
import ../math/isqrt.bend as I
import ../math/products.bend as A
import ../math/signed_floor.bend as Q
import ./signed_sum.bend as D
import ./sign_orbit.bend as C
import ../adder/proof.bend as P
import ../math/units.bend as U

def Same(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> Type:
  {Nat.add(a,d) == Nat.add(c,b) : Nat}

def add(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+f: Nat,+g: Nat,+h: Nat,
        x: Same(a,b,c,d),y: Same(e,f,g,h)) ->
  Same(Nat.add(a,e),Nat.add(b,f),Nat.add(c,g),Nat.add(d,h)):
  +l = Nat.add(Nat.add(a,d),Nat.add(e,h))
  %P.interchange(a,d,e,h) : {_ == Nat.add(Nat.add(c,g),Nat.add(b,f)) : Nat}
  %P.interchange(c,b,g,f) : {l == _ : Nat}
  %x : {l == Nat.add(_,Nat.add(g,f)) : Nat}
  %y : {l == Nat.add(Nat.add(a,d),_) : Nat}
  {==}

def scale(+k: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,x: Same(a,b,c,d)) ->
  Same(Nat.mul(k,a),Nat.mul(k,b),Nat.mul(k,c),Nat.mul(k,d)):
  %P.add_right(k,a,d) : {_ == Nat.add(Nat.mul(k,c),Nat.mul(k,b)) : Nat}
  %P.add_right(k,c,b) : {Nat.mul(k,Nat.add(a,d)) == _ : Nat}
  Equal.cong(Nat,Nat,t => Nat.mul(k,t),Nat.add(a,d),Nat.add(c,b),x)

def rotate(+d: Nat,+a: Nat,+f: Nat) ->
  {Nat.add(d,Nat.add(a,f)) == Nat.add(f,Nat.add(a,d)) : Nat}:
  %P.comm(d,a) : {Nat.add(d,Nat.add(a,f)) == Nat.add(f,_) : Nat}
  %P.comm(f,a) : {Nat.add(d,_) == Nat.add(f,Nat.add(d,a)) : Nat}
  P.swap(d,f,a)

def trans(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+f: Nat,
          x: Same(a,b,c,d),y: Same(c,d,e,f)) -> Same(a,b,e,f):
  U.cancel(d,Nat.add(a,f),Nat.add(e,b),
    %rotate(f,a,d) : {_ == Nat.add(d,Nat.add(e,b)) : Nat}
    %rotate(b,e,d) : {Nat.add(f,Nat.add(a,d)) == _ : Nat}
    %y : {Nat.add(f,Nat.add(a,d)) == Nat.add(b,_) : Nat}
    %Equal.sym(Nat,Nat.add(a,d),Nat.add(c,b),x) : {Nat.add(f,_) == Nat.add(b,Nat.add(c,f)) : Nat}
    rotate(f,c,b))

# A common offset cancels in both truncated differences.
def offset(+k: Nat,+a: Nat,+b: Nat) ->
  {D.reduced(Nat.add(k,a),Nat.add(k,b)) == D.reduced(a,b) : C.Atom}:
  match k:
    case 0n: {==}
    case 1n+i: offset(i,a,b)

def normal(+a: Nat,+b: Nat,+c: Nat,+d: Nat,x: Same(a,b,c,d)) ->
  {D.reduced(a,b) == D.reduced(c,d) : C.Atom}:
  %offset(d,a,b) : {_ == D.reduced(c,d) : C.Atom}
  %offset(b,c,d) : {D.reduced(Nat.add(d,a),Nat.add(d,b)) == _ : C.Atom}
  %P.comm(a,d) : {D.reduced(_,Nat.add(d,b)) == D.reduced(Nat.add(b,c),Nat.add(b,d)) : C.Atom}
  %P.comm(c,b) : {D.reduced(Nat.add(a,d),Nat.add(d,b)) == D.reduced(_,Nat.add(b,d)) : C.Atom}
  %P.comm(d,b) : {D.reduced(Nat.add(a,d),Nat.add(d,b)) == D.reduced(Nat.add(c,b),_) : C.Atom}
  Equal.cong(Nat,C.Atom,t => D.reduced(t,Nat.add(d,b)),Nat.add(a,d),Nat.add(c,b),x)

# Exact division of the two components after removing their common
# offset. Without reduction the separate quotients need not be exact.
def unique(+q: Nat,+u: Nat,+t: Nat,h: F.Quotient(q,1n+t,Nat.mul(u,1n+t))) -> {q == u : Nat}:
  match q u:
    case 0n 0n: {==}
    case 1n+i 0n:
      (lo,_) = h
      M.impossible({1n+i == 0n : Nat},lo)
    case 0n 1n+i:
      (_,hi) = h
      +d: Nat = 1n+t
      +a = Nat.mul(i,d)
      M.impossible({0n == 1n+i : Nat},I.cancel(d,1n+a,0n,
        %P.swap(1n,d,a) : M.Le(_,Nat.add(d,0n))
        hi))
    case 1n+i 1n+j:
      (lo,hi) = h
      +d: Nat = 1n+t
      +a = Nat.mul(i,d)
      +b = Nat.mul(j,d)
      Equal.cong(Nat,Nat,v => 1n+v,i,j,unique(i,j,t,
        (I.cancel(d,a,b,lo),I.cancel(d,1n+b,Nat.add(d,a),
          %P.swap(1n,d,b) : M.Le(_,Nat.add(d,Nat.add(d,a)))
          hi))))

def quotient(+x: Nat,+t: Nat) ->
  {Q.div(B.encode(Nat.mul(x,1n+t)),t) == x : Nat}:
  +v = Nat.mul(x,1n+t)
  unique(Q.div(B.encode(v),t),x,t,
    %P.encode(v) : F.Quotient(Q.div(B.encode(v),t),1n+t,_)
    Q.divide(B.encode(v),t))

def divide(+t: Nat,x: C.Atom) -> C.Atom:
  match x:
    case C.Diff{p,n}: C.num(Q.div(p,t),Q.div(n,t))

def exact(+a: Nat,+b: Nat,+t: Nat) ->
  {divide(t,D.reduced(Nat.mul(a,1n+t),Nat.mul(b,1n+t))) == D.reduced(a,b) : C.Atom}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j:
      %quotient(1n+j,t) :
        {C.num(0n,Q.div(B.encode(Nat.mul(1n+j,1n+t)),t)) == C.num(0n,_) : C.Atom}
      {==}
    case 1n+i 0n:
      %quotient(1n+i,t) :
        {C.num(Q.div(B.encode(Nat.mul(1n+i,1n+t)),t),0n) == C.num(_,0n) : C.Atom}
      {==}
    case 1n+i 1n+j:
      +d: Nat = 1n+t
      +x = Nat.mul(i,d)
      +y = Nat.mul(j,d)
      %Equal.sym(C.Atom,D.reduced(Nat.add(d,x),Nat.add(d,y)),D.reduced(x,y),offset(d,x,y)) :
        {divide(t,_) == D.reduced(i,j) : C.Atom}
      exact(i,j,t)

def mean(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+t: Nat,h: Same(a,b,Nat.mul(1n+t,c),Nat.mul(1n+t,d))) ->
  {divide(t,D.reduced(a,b)) == D.reduced(c,d) : C.Atom}:
  +u: Nat = 1n+t
  +x = Nat.mul(u,c)
  +y = Nat.mul(u,d)
  %Equal.sym(C.Atom,D.reduced(a,b),D.reduced(x,y),normal(a,b,x,y,h)) :
    {divide(t,_) == D.reduced(c,d) : C.Atom}
  %A.flip(c,u) : {divide(t,D.reduced(_,y)) == D.reduced(c,d) : C.Atom}
  %A.flip(d,u) : {divide(t,D.reduced(Nat.mul(c,u),_)) == D.reduced(c,d) : C.Atom}
  exact(c,d,t)
