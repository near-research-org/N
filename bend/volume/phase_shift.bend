import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/cyclic.bend as C
import ../math/cyclic_sum.bend as L
import ../math/positive.bend as N
import ../math/weyl_word.bend as Y
import ./phase_correlation.bend as R
import ./phase_energy.bend as E
import ./phase_product.bend as Q
import ./rail_balance.bend as H
import ./sign_orbit.bend as Z
import ./signed_sum.bend as S

# The two blocks rotate by the same amount. Their subtracted
# constants can differ. Isolate every term containing a constant.
type Side is Data:
  Fixed{p: B.Bits,v: E.Block,b: Bool,t: Z.Atom}
def one(+s: Side,+i: Nat) -> Nat:
  match s:
    case Fixed{p,v,b,t}: Q.part(b,E.read(p,v,i),t)
def mixed(+p: B.Bits,v: E.Block,b: Bool,t: Z.Atom,a: Nat,n: Nat) -> Nat:
  L.sum(~Side,~one,p,Fixed{p,v,b,t},a,n)
def extra(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+t: Z.Atom,+u: Z.Atom,+a: Nat,+c: Nat,+n: Nat) -> Nat:
  Nat.add(mixed(p,v,Bool.not(b),u,a,n),
    Nat.add(mixed(p,w,Bool.not(b),t,c,n),Nat.mul(n,Q.part(b,t,u))))

def join(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+f: Nat,+g: Nat,+h: Nat) ->
  {Nat.add(Nat.add(a,Nat.add(b,Nat.add(c,d))),Nat.add(e,Nat.add(f,Nat.add(g,h)))) ==
    Nat.add(Nat.add(a,e),Nat.add(Nat.add(b,f),Nat.add(Nat.add(c,g),Nat.add(d,h)))) : Nat}:
  +l = Nat.add(Nat.add(a,Nat.add(b,Nat.add(c,d))),Nat.add(e,Nat.add(f,Nat.add(g,h))))
  %P.interchange(c,d,g,h) :
    {l == Nat.add(Nat.add(a,e),Nat.add(Nat.add(b,f),_)) : Nat}
  %P.interchange(b,Nat.add(c,d),f,Nat.add(g,h)) : {l == Nat.add(Nat.add(a,e),_) : Nat}
  P.interchange(a,Nat.add(b,Nat.add(c,d)),e,Nat.add(f,Nat.add(g,h)))

def at(+p: B.Bits,+v: E.Block,+a: Nat,+k: Nat,+t: Z.Atom) ->
  {E.sample(p,E.Turn{a,t,v},0n,k) == Z.sub(E.sample(p,v,a,k),t) : Z.Atom}:
  %C.add_right(p,a,k) : {E.sample(p,E.Turn{a,t,v},0n,k) == Z.sub(E.read(p,v,_),t) : Z.Atom}
  {==}
def later(+p: B.Bits,+v: E.Block,+a: Nat,+l: Nat,+k: Nat,+t: Z.Atom) ->
  {E.read(p,E.Turn{a,t,v},C.red(p,Nat.add(l,C.red(p,k)))) ==
   Z.sub(E.read(p,v,C.red(p,Nat.add(l,C.red(p,Nat.add(a,k))))),t) : Z.Atom}:
  +i = C.red(p,Nat.add(a,C.red(p,Nat.add(l,C.red(p,k)))))
  %C.add_right(p,a,k) : {Z.sub(E.read(p,v,i),t) == Z.sub(E.read(p,v,C.red(p,Nat.add(l,_))),t) : Z.Atom}
  %Y.commute(p,a,l,C.red(p,k)) :
    {Z.sub(E.read(p,v,C.red(p,Nat.add(a,C.red(p,Nat.add(l,C.red(p,k)))))),t) == Z.sub(E.read(p,v,_),t) : Z.Atom}
  {==}

def shift(+p: B.Bits,+v: E.Block,+l: Nat,+a: Nat,+k: Nat) ->
  {E.read(p,v,C.red(p,Nat.add(l,C.red(p,Nat.add(a,k))))) == E.sample(p,v,Nat.add(l,a),k) : Z.Atom}:
  +x = E.read(p,v,C.red(p,Nat.add(l,C.red(p,Nat.add(a,k)))))
  %Equal.sym(Nat,Nat.add(Nat.add(l,a),k),Nat.add(l,Nat.add(a,k)),P.assoc(l,a,k)) :
    {x == E.read(p,v,C.red(p,_)) : Z.Atom}
  %C.add_right(p,l,Nat.add(a,k)) : {x == E.read(p,v,_) : Z.Atom}
  {==}

def step(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+l: Nat,+t: Z.Atom,+u: Z.Atom,+a: Nat,+k: Nat) ->
  {R.term(R.At{p,E.Turn{a,t,v},E.Turn{a,u,w},b,l},C.red(p,k)) ==
   Nat.add(R.term(R.At{p,v,w,b,l},C.red(p,Nat.add(a,k))),
     Nat.add(Q.part(Bool.not(b),E.sample(p,v,a,k),u),
       Nat.add(Q.part(Bool.not(b),E.sample(p,w,Nat.add(l,a),k),t),Q.part(b,t,u)))) : Nat}:
  +x = E.sample(p,v,a,k)
  +y = E.read(p,w,C.red(p,Nat.add(l,C.red(p,Nat.add(a,k)))))
  +j = Bool.not(b)
  +z = R.term(R.At{p,E.Turn{a,t,v},E.Turn{a,u,w},b,l},C.red(p,k))
  %shift(p,w,l,a,k) : {z == Nat.add(Q.part(b,x,y),Nat.add(Q.part(j,x,u),Nat.add(Q.part(j,_,t),Q.part(b,t,u)))) : Nat}
  %Q.swap(j,t,y) : {z == Nat.add(Q.part(b,x,y),Nat.add(Q.part(j,x,u),Nat.add(_,Q.part(b,t,u)))) : Nat}
  %Q.expand(b,x,y,t,u) : {z == _ : Nat}
  %at(p,v,a,k,t) : {z == Q.part(b,_,Z.sub(y,u)) : Nat}
  %later(p,w,a,l,k,u) : {z == Q.part(b,E.sample(p,E.Turn{a,t,v},0n,k),_) : Nat}
  {==}

def partial(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+l: Nat,+t: Z.Atom,+u: Z.Atom,+a: Nat,+n: Nat) ->
  {R.window(p,E.Turn{a,t,v},E.Turn{a,u,w},b,l,0n,n) ==
   Nat.add(R.window(p,v,w,b,l,a,n),extra(p,v,w,b,t,u,a,Nat.add(l,a),n)) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +z = R.window(p,E.Turn{a,t,v},E.Turn{a,u,w},b,l,0n,1n+k)
      +j = Bool.not(b)
      +c = Nat.add(l,a)
      +x = R.term(R.At{p,v,w,b,l},C.red(p,Nat.add(a,k)))
      +y = Q.part(j,E.sample(p,v,a,k),u)
      +q = Q.part(j,E.sample(p,w,c,k),t)
      +d = Q.part(b,t,u)
      +r = R.window(p,v,w,b,l,a,k)
      +s = mixed(p,v,j,u,a,k)
      +m = mixed(p,w,j,t,c,k)
      +h = Nat.mul(k,d)
      %join(x,y,q,d,r,s,m,h) : {z == _ : Nat}
      %step(p,v,w,b,l,t,u,a,k) : {z == Nat.add(_,Nat.add(r,extra(p,v,w,b,t,u,a,c,k))) : Nat}
      %partial(p,v,w,b,l,t,u,a,k) :
        {z == Nat.add(R.term(R.At{p,E.Turn{a,t,v},E.Turn{a,u,w},b,l},C.red(p,k)),_) : Nat}
      {==}

def full(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+l: Nat,+t: Z.Atom,+u: Z.Atom,+a: Nat) ->
  {R.component(p,E.Turn{a,t,v},E.Turn{a,u,w},b,l) ==
   Nat.add(R.component(p,v,w,b,l),extra(p,v,w,b,t,u,0n,0n,N.value(p))) : Nat}:
  +j = Bool.not(b)
  +n = N.value(p)
  +z = R.component(p,E.Turn{a,t,v},E.Turn{a,u,w},b,l)
  +x = R.window(p,v,w,b,l,a,n)
  +y = mixed(p,v,j,u,a,n)
  +d = Nat.mul(n,Q.part(b,t,u))
  %L.rotate(~R.Slots,~R.term,p,R.At{p,v,w,b,l},a) :
    {z == Nat.add(_,extra(p,v,w,b,t,u,0n,0n,n)) : Nat}
  %L.rotate(~Side,~one,p,Fixed{p,v,j,u},a) :
    {z == Nat.add(x,Nat.add(_,Nat.add(mixed(p,w,j,t,0n,n),d))) : Nat}
  %L.rotate(~Side,~one,p,Fixed{p,w,j,t},Nat.add(l,a)) :
    {z == Nat.add(x,Nat.add(y,Nat.add(_,d))) : Nat}
  partial(p,v,w,b,l,t,u,a,n)

def amount(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+t: Z.Atom,+u: Z.Atom) -> Nat:
  Nat.add(extra(p,v,w,b,t,u,0n,0n,N.value(p)),extra(p,v,w,Bool.not(b),t,u,0n,0n,N.value(p)))

def common(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+l: Nat,+r: Nat,+t: Z.Atom,+u: Z.Atom,+a: Nat) ->
  {R.rail(p,E.Turn{a,t,v},E.Turn{a,u,w},b,l,r) ==
   Nat.add(amount(p,v,w,b,t,u),R.rail(p,v,w,b,l,r)) : Nat}:
  +k = Bool.not(b)
  +x = R.component(p,v,w,b,l)
  +y = R.component(p,v,w,k,r)
  +c = extra(p,v,w,b,t,u,0n,0n,N.value(p))
  +d = extra(p,v,w,k,t,u,0n,0n,N.value(p))
  +z = R.rail(p,E.Turn{a,t,v},E.Turn{a,u,w},b,l,r)
  %P.comm(Nat.add(x,y),Nat.add(c,d)) : {z == _ : Nat}
  %P.interchange(x,c,y,d) : {z == _ : Nat}
  %full(p,v,w,b,l,t,u,a) : {z == Nat.add(_,Nat.add(y,d)) : Nat}
  %full(p,v,w,k,r,t,u,a) : {z == Nat.add(R.component(p,E.Turn{a,t,v},E.Turn{a,u,w},b,l),_) : Nat}
  {==}

# Every lag gained the same two rails. The reference subtraction
# puts their sum on each rail, so the signed coefficient is unchanged.
def invariant(+p: B.Bits,+v: E.Block,+w: E.Block,+a: Nat,+t: Z.Atom,+u: Z.Atom,+l: Nat,+r: Nat) ->
  {R.coefficient(p,E.Turn{a,t,v},E.Turn{a,u,w},l,r) == R.coefficient(p,v,w,l,r) : Z.Atom}:
  +c = extra(p,v,w,False{},t,u,0n,0n,N.value(p))
  +d = extra(p,v,w,True{},t,u,0n,0n,N.value(p))
  +x = R.rail(p,v,w,False{},l,r)
  +y = R.rail(p,v,w,True{},l,r)
  +z = R.coefficient(p,E.Turn{a,t,v},E.Turn{a,u,w},l,r)
  %H.offset(Nat.add(c,d),x,y) : {z == _ : Z.Atom}
  %P.comm(d,c) : {z == S.reduced(Nat.add(Nat.add(c,d),x),Nat.add(_,y)) : Z.Atom}
  %common(p,v,w,False{},l,r,t,u,a) : {z == S.reduced(_,Nat.add(Nat.add(d,c),y)) : Z.Atom}
  %common(p,v,w,True{},l,r,t,u,a) : {z == S.reduced(R.rail(p,E.Turn{a,t,v},E.Turn{a,u,w},False{},l,r),_) : Z.Atom}
  {==}
