import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/products.bend as A
import ../math/scale_product.bend as L
import ./matrix_linear.bend as G
import ./phase_correlation.bend as R
import ./phase_distance.bend as D
import ./phase_energy.bend as E
import ./phase_polar.bend as Q
import ./phase_product.bend as T
import ./rail_balance.bend as H
import ./sign_orbit.bend as Z
import ./signed_sum.bend as S

# A single square as a difference of two nonnegative products.
def square(+x: Z.Atom) ->
  {T.part(False{},x,x) == Nat.add(D.square(x),T.part(True{},x,x)) : Nat}:
  +a = D.pos(x)
  +b = D.neg(x)
  +l = T.part(False{},x,x)
  %Equal.sym(Nat,T.part(True{},x,x),Nat.add(Nat.mul(a,b),Nat.mul(b,a)),G.mul(True{},x,x)) :
    {l == Nat.add(D.square(x),_) : Nat}
  %A.flip(a,b) : {l == Nat.add(D.square(x),Nat.add(Nat.mul(a,b),_)) : Nat}
  %Equal.sym(Nat,D.square(x),Q.gap(a,b),Q.square(x)) : {l == Nat.add(_,Q.prod(a,b)) : Nat}
  %Equal.sym(Nat,Nat.add(Q.gap(a,b),Q.prod(a,b)),Q.sum(a,b),Q.balance(a,b)) : {l == _ : Nat}
  G.mul(False{},x,x)

def gap(+x: Z.Atom,+y: Z.Atom) -> {D.square(Z.sub(x,y)) == D.distance(x,y) : Nat}:
  +a = Nat.add(D.pos(x),D.neg(y))
  +b = Nat.add(D.neg(x),D.pos(y))
  +l = D.square(Z.sub(x,y))
  %Equal.sym(Nat,S.mag(D.diff(x,y)),S.distance(a,b),S.reduced_ok(a,b)) : {l == Q.sq(_) : Nat}
  %T.sub(False{},x,y) : {l == Q.gap(_,b) : Nat}
  %T.sub(True{},x,y) : {l == Q.gap(D.pos(Z.sub(x,y)),_) : Nat}
  Q.square(Z.sub(x,y))

def arrange(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(a,Nat.add(b,Nat.add(c,d))) == Nat.add(Nat.add(a,d),Nat.add(b,c)) : Nat}:
  +l = Nat.add(a,Nat.add(b,Nat.add(c,d)))
  %Equal.sym(Nat,Nat.add(Nat.add(a,d),Nat.add(b,c)),Nat.add(a,Nat.add(d,Nat.add(b,c))),P.assoc(a,d,Nat.add(b,c))) :
    {l == _ : Nat}
  %P.swap(b,d,c) : {l == Nat.add(a,_) : Nat}
  %P.comm(c,d) : {l == Nat.add(a,Nat.add(b,_)) : Nat}
  {==}
def paired(+b: Bool,+x: Z.Atom,+y: Z.Atom) ->
  {T.part(b,Z.sub(x,y),Z.sub(x,y)) ==
    Nat.add(Nat.add(T.part(b,x,x),T.part(b,y,y)),Nat.add(T.part(Bool.not(b),x,y),T.part(Bool.not(b),y,x))) : Nat}:
  +k = Bool.not(b)
  %arrange(T.part(b,x,x),T.part(k,x,y),T.part(k,y,x),T.part(b,y,y)) :
    {T.part(b,Z.sub(x,y),Z.sub(x,y)) == _ : Nat}
  T.expand(b,x,x,y,y)

def pack(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(a,Nat.add(b,Nat.add(c,Nat.add(d,0n)))) == Nat.add(Nat.add(d,b),Nat.add(c,a)) : Nat}:
  +l = Nat.add(a,Nat.add(b,Nat.add(c,Nat.add(d,0n))))
  %P.comm(b,d) : {l == Nat.add(_,Nat.add(c,a)) : Nat}
  %P.comm(a,c) : {l == Nat.add(Nat.add(b,d),_) : Nat}
  %P.comm(Nat.add(a,c),Nat.add(b,d)) : {l == _ : Nat}
  %P.interchange(a,b,c,d) : {l == _ : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),Nat.add(c,d)),Nat.add(a,Nat.add(b,Nat.add(c,d))),P.assoc(a,b,Nat.add(c,d))) :
    {l == _ : Nat}
  %P.zero(d) : {l == Nat.add(a,Nat.add(b,Nat.add(c,_))) : Nat}
  {==}

# At the fourth root i the real part is c0-c2, the imaginary part c1-c3.
def p() -> B.Bits: B.encode(3n)
def norm(+v: E.Block) -> Nat:
  Nat.add(D.distance(E.read(p(),v,0n),E.read(p(),v,2n)),D.distance(E.read(p(),v,1n),E.read(p(),v,3n)))
def row(+v: E.Block,+b: Bool) ->
  {R.rail(p(),v,v,b,0n,2n) ==
    Nat.add(T.part(b,Z.sub(E.read(p(),v,0n),E.read(p(),v,2n)),Z.sub(E.read(p(),v,0n),E.read(p(),v,2n))),
            T.part(b,Z.sub(E.read(p(),v,1n),E.read(p(),v,3n)),Z.sub(E.read(p(),v,1n),E.read(p(),v,3n)))) : Nat}:
  +a = E.read(p(),v,0n)
  +c = E.read(p(),v,1n)
  +d = E.read(p(),v,2n)
  +e = E.read(p(),v,3n)
  +k = Bool.not(b)
  +x = Nat.add(T.part(b,a,a),T.part(b,d,d))
  +y = Nat.add(T.part(b,c,c),T.part(b,e,e))
  +s = Nat.add(T.part(k,a,d),T.part(k,d,a))
  +t = Nat.add(T.part(k,c,e),T.part(k,e,c))
  +l = R.rail(p(),v,v,b,0n,2n)
  %Equal.sym(Nat,T.part(b,Z.sub(a,d),Z.sub(a,d)),Nat.add(x,s),paired(b,a,d)) :
    {l == Nat.add(_,T.part(b,Z.sub(c,e),Z.sub(c,e))) : Nat}
  %Equal.sym(Nat,T.part(b,Z.sub(c,e),Z.sub(c,e)),Nat.add(y,t),paired(b,c,e)) :
    {l == Nat.add(Nat.add(x,s),_) : Nat}
  %P.interchange(x,y,s,t) : {l == _ : Nat}
  %pack(T.part(b,e,e),T.part(b,d,d),T.part(b,c,c),T.part(b,a,a)) : {l == Nat.add(_,Nat.add(s,t)) : Nat}
  %pack(T.part(k,e,c),T.part(k,d,a),T.part(k,c,e),T.part(k,a,d)) : {l == Nat.add(R.component(p(),v,v,b,0n),_) : Nat}
  {==}

def equal(+v: E.Block) ->
  {R.rail(p(),v,v,False{},0n,2n) == Nat.add(norm(v),R.rail(p(),v,v,True{},0n,2n)) : Nat}:
  +x = E.read(p(),v,0n)
  +y = E.read(p(),v,2n)
  +u = E.read(p(),v,1n)
  +w = E.read(p(),v,3n)
  +a = Z.sub(x,y)
  +b = Z.sub(u,w)
  +s = T.part(True{},a,a)
  +t = T.part(True{},b,b)
  +l = R.rail(p(),v,v,False{},0n,2n)
  %Equal.sym(Nat,R.rail(p(),v,v,True{},0n,2n),Nat.add(s,t),row(v,True{})) : {l == Nat.add(norm(v),_) : Nat}
  %gap(x,y) : {l == Nat.add(Nat.add(_,D.distance(u,w)),Nat.add(s,t)) : Nat}
  %gap(u,w) : {l == Nat.add(Nat.add(D.square(a),_),Nat.add(s,t)) : Nat}
  %P.interchange(D.square(a),s,D.square(b),t) : {l == _ : Nat}
  %square(a) : {l == Nat.add(_,Nat.add(D.square(b),t)) : Nat}
  %square(b) : {l == Nat.add(T.part(False{},a,a),_) : Nat}
  row(v,False{})

def clean(+a: Nat,+b: Nat) ->
  {S.reduced(Nat.add(a,b),b) == Z.num(a,0n) : Z.Atom}:
  %L.remove_zero(a) : {S.reduced(Nat.add(a,b),b) == Z.num(_,0n) : Z.Atom}
  %P.comm(b,a) : {S.reduced(_,b) == S.reduced(a,0n) : Z.Atom}
  %P.zero(b) : {S.reduced(Nat.add(b,a),_) == S.reduced(a,0n) : Z.Atom}
  H.offset(b,a,0n)

def exact(+v: E.Block) ->
  {R.coefficient(p(),v,v,0n,2n) == Z.num(norm(v),0n) : Z.Atom}:
  +k = R.rail(p(),v,v,True{},0n,2n)
  %Equal.sym(Nat,R.rail(p(),v,v,False{},0n,2n),Nat.add(norm(v),k),equal(v)) :
    {S.reduced(_,k) == Z.num(norm(v),0n) : Z.Atom}
  clean(norm(v),k)
