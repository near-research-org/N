import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/cyclic.bend as C
import ../math/pairing.bend as V
import ../math/positive.bend as N
import ./phase_distance.bend as D
import ./phase_energy.bend as E
import ./phase_layout.bend as K
import ./sign_orbit.bend as Z
import ./signed_sum.bend as S
import ./weyl_field.bend as G
import ./weyl_matrix.bend as F

# The omitted coefficient is signed zero. For a moved field both
# binary rails can be nonzero, since we subtract the same value.
def last(+p: B.Bits,v: E.Block) -> Z.Atom: E.sample(p,v,0n,B.value(p))
def self(+x: Z.Atom) -> {D.pos(Z.sub(x,x)) == D.neg(Z.sub(x,x)) : Nat}:
  match x:
    case Z.Diff{+a,+b}:
      %Equal.sym(Nat,B.value(B.add(a,b)),Nat.add(B.value(a),B.value(b)),P.add(a,b)) : {_ == B.value(B.add(b,a)) : Nat}
      %Equal.sym(Nat,B.value(B.add(b,a)),Nat.add(B.value(b),B.value(a)),P.add(b,a)) : {Nat.add(B.value(a),B.value(b)) == _ : Nat}
      P.comm(B.value(a),B.value(b))
def equal(+p: B.Bits,+v: G.Field,+xs: V.Vec) ->
  {D.pos(last(p,G.block(p,v,xs))) == D.neg(last(p,G.block(p,v,xs))) : Nat}:
  match v:
    case G.Plain{+u}:
      +a = B.value(p)
      +b = Nat.mul(G.index(p,xs,0n),a)
      +s: E.Block = E.Start{b,u}
      %Equal.sym(Nat,C.red(p,a),a,C.small(p,a,M.same(a))) :
        {D.pos(E.read(p,s,_)) == D.neg(E.read(p,s,_)) : Nat}
      %Equal.sym(Bool,Nat.is_eq(a,a),True{},E.reflexive(a)) :
        {D.pos(E.slot(_,u,Nat.add(b,a))) == D.neg(E.slot(_,u,Nat.add(b,a))) : Nat}
      {==}
    case G.Moved{+op,+ds,+u}:
      +b = G.block(p,G.Moved{op,ds,u},xs)
      +a = B.value(p)
      %Equal.sym(Nat,C.red(p,a),a,C.small(p,a,M.same(a))) :
        {D.pos(E.read(p,b,_)) == D.neg(E.read(p,b,_)) : Nat}
      +y = G.source(p,ds,xs)
      self(E.offset(p,G.block(p,u,y),G.back(p,F.exponent(op,y))))

def magnitude(+x: Z.Atom) -> {S.mag(x) == S.distance(D.pos(x),D.neg(x)) : Nat}:
  match x:
    case Z.Diff{+a,+b}: S.exact(a,b)
def common(+k: Nat,+a: Nat,+b: Nat) ->
  {S.distance(Nat.add(k,a),Nat.add(k,b)) == S.distance(a,b) : Nat}:
  match k:
    case 0n: {==}
    case 1n+j: common(j,a,b)
def flat(+x: Z.Atom,h: {D.pos(x) == D.neg(x) : Nat}) ->
  {S.mag(x) == 0n : Nat}:
  +a = D.pos(x)
  +b = D.neg(x)
  %Equal.sym(Nat,S.mag(x),S.distance(a,b),magnitude(x)) : {_ == 0n : Nat}
  %h : {S.distance(a,_) == 0n : Nat}
  %P.zero(a) : {S.distance(_,_) == 0n : Nat}
  common(a,0n,0n)
def zero(+p: B.Bits,+v: G.Field,+xs: V.Vec) ->
  {D.square(E.sample(p,G.block(p,v,xs),0n,B.value(p))) == 0n : Nat}:
  +x = last(p,G.block(p,v,xs))
  %Equal.sym(Nat,S.mag(x),0n,flat(x,equal(p,v,xs))) : {Nat.mul(_,_) == 0n : Nat}
  {==}

def right(+x: Z.Atom,+y: Z.Atom,h: {D.pos(y) == D.neg(y) : Nat}) ->
  {S.mag(D.diff(x,y)) == S.mag(x) : Nat}:
  +a = D.pos(x)
  +b = D.neg(x)
  +c = D.pos(y)
  +d = D.neg(y)
  +l = S.mag(D.diff(x,y))
  %Equal.sym(Nat,S.mag(x),S.distance(a,b),magnitude(x)) : {l == _ : Nat}
  %common(c,a,b) : {l == _ : Nat}
  %P.comm(a,c) : {l == S.distance(_,Nat.add(c,b)) : Nat}
  %P.comm(b,c) : {l == S.distance(Nat.add(a,c),_) : Nat}
  %Equal.sym(Nat,c,d,h) : {l == S.distance(Nat.add(a,_),Nat.add(b,c)) : Nat}
  S.reduced_ok(Nat.add(a,d),Nat.add(b,c))
def left(+x: Z.Atom,+y: Z.Atom,h: {D.pos(y) == D.neg(y) : Nat}) ->
  {S.mag(D.diff(y,x)) == S.mag(x) : Nat}:
  +a = D.pos(x)
  +b = D.neg(x)
  +c = D.pos(y)
  +d = D.neg(y)
  +l = S.mag(D.diff(y,x))
  %Equal.sym(Nat,S.mag(x),S.distance(a,b),magnitude(x)) : {l == _ : Nat}
  %P.comm(Nat.sub(b,a),Nat.sub(a,b)) : {l == _ : Nat}
  %common(c,b,a) : {l == _ : Nat}
  %Equal.sym(Nat,c,d,h) : {l == S.distance(Nat.add(c,b),Nat.add(_,a)) : Nat}
  S.reduced_ok(Nat.add(c,b),Nat.add(d,a))

# The last row contributes the entire square sum. In every earlier
# row keep just its last column. These two sets of entries are disjoint.
def row(+p: B.Bits,+s: E.Block,+n: Nat,
        +h: {D.pos(last(p,s)) == D.neg(last(p,s)) : Nat}) ->
  {E.line(p,s,last(p,s),0n,n) == K.norm(p,s,n) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +x = E.sample(p,s,0n,k)
      +y = last(p,s)
      +l = E.line(p,s,y,0n,1n+k)
      %row(p,s,k,h) : {l == Nat.add(D.square(x),_) : Nat}
      %left(x,y,h) : {l == Nat.add(Nat.mul(_,_),E.line(p,s,y,0n,k)) : Nat}
      {==}

def column(+p: B.Bits,+s: E.Block,+n: Nat,
           +h: {D.pos(last(p,s)) == D.neg(last(p,s)) : Nat}) ->
  M.Le(K.norm(p,s,n),E.table(p,s,0n,n)):
  match n:
    case 0n: {==}
    case 1n++k:
      +x = E.sample(p,s,0n,k)
      +y = last(p,s)
      +t = E.line(p,s,x,0n,B.value(p))
      M.sum(D.square(x),E.line(p,s,x,0n,N.value(p)),K.norm(p,s,k),E.table(p,s,0n,k),
        %right(x,y,h) : M.Le(Nat.mul(_,_),E.line(p,s,x,0n,N.value(p)))
        M.append(D.distance(x,y),t),
        column(p,s,k,h))

def lower(+p: B.Bits,+v: G.Field,+xs: V.Vec) ->
  M.Le(Nat.add(K.norm(p,G.block(p,v,xs),B.value(p)),K.norm(p,G.block(p,v,xs),B.value(p))),
       E.energy(p,G.block(p,v,xs))):
  +s = G.block(p,v,xs)
  +n = B.value(p)
  +a = K.norm(p,s,n)
  +r = E.line(p,s,last(p,s),0n,n)
  +z = D.distance(last(p,s),last(p,s))
  M.sum(a,Nat.add(z,r),a,E.table(p,s,0n,n),
    %row(p,s,n,equal(p,v,xs)) : M.Le(_,Nat.add(z,r))
    M.widen(r,r,z,M.same(r)),
    column(p,s,n,equal(p,v,xs)))
