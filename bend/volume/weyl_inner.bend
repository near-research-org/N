import Base
import ../adder/binary.bend as B
import ../math/cyclic.bend as C
import ../math/cyclic_box.bend as Box
import ../math/pairing.bend as V
import ../math/positive.bend as N
import ../math/weyl_word.bend as Y
import ./branch_sum.bend as Sums
import ./lattice.bend as A
import ./inverses.bend as U
import ./matrix_linear.bend as L
import ./phase_adjoint.bend as Adj
import ./phase_correlation.bend as R
import ./phase_match.bend as M
import ./sign_orbit.bend as Z
import ./signed_sum.bend as S
import ./weyl_energy.bend as W
import ./weyl_field.bend as G
import ./weyl_matrix.bend as F

# Sum the same coefficient of conjugate(v) * w over all positions.
# Keep the signs separate until the final addition.
type Query is Data:
  At{v: G.Field,w: G.Field,b: Bool,l: Nat,r: Nat}
def read(+p: B.Bits,+q: Query,+xs: V.Vec) -> Nat:
  match q:
    case At{v,w,b,l,r}: L.rail(b,R.coefficient(p,G.block(p,v,xs),G.block(p,w,xs),l,r))
def total(+p: B.Bits,d: Nat,v: G.Field,w: G.Field,b: Bool,l: Nat,r: Nat) -> Nat:
  Box.total(~Query,~read,p,At{v,w,b,l,r},d,N.value(p),[])
def inner(+p: B.Bits,+d: Nat,+v: G.Field,+w: G.Field,+l: Nat,+r: Nat) -> Z.Atom:
  S.reduced(total(p,d,v,w,False{},l,r),total(p,d,v,w,True{},l,r))

def Linked(+p: B.Bits,+v: G.Field,+w: G.Field,+x: G.Field,+y: G.Field,+b: Bool,+l: Nat,+r: Nat,
           ds: V.Vec,n: Nat,xs: V.Vec,ys: V.Vec) -> Type:
  Box.Corresponds(~Query,~read,p,At{v,w,b,l,r},At{x,y,b,l,r},ds,n,xs,ys)

def linked(+p: B.Bits,+op: Y.Product,+v: G.Field,+w: G.Field,+x: G.Field,+y: G.Field,+b: Bool,+l: Nat,+r: Nat,
           +ds: V.Vec,+n: Nat,+xs: V.Vec,+ys: V.Vec,
           h: {G.check(p,op,v,x,ds,n,xs,ys) == True{} : Bool},
           k: {G.check(p,op,w,y,ds,n,xs,ys) == True{} : Bool}) ->
  Linked(p,v,w,x,y,b,l,r,ds,n,xs,ys):
  match ds:
    case Nil{}:
      +i = G.block(p,v,xs)
      +j = G.block(p,w,xs)
      +u = G.block(p,x,ys)
      +t = G.block(p,y,ys)
      %M.preserve(p,i,j,u,t,G.back(p,F.exponent(op,xs)),l,r,h,k) :
        {L.rail(b,R.coefficient(p,u,t,l,r)) == L.rail(b,_) : Nat}
      {==}
    case +a <> +tail:
      match n:
        case 0n: {==}
        case 1n++s:
          +m = N.value(p)
          +i: V.Vec = C.red(p,s) <> xs
          +j: V.Vec = C.red(p,Nat.add(a,s)) <> ys
          U.both(G.check(p,op,v,x,tail,m,i,j),G.check(p,op,v,x,a <> tail,s,xs,ys),h,
            Linked(p,v,w,x,y,b,l,r,a <> tail,1n+s,xs,ys),first => rest =>
            U.both(G.check(p,op,w,y,tail,m,i,j),G.check(p,op,w,y,a <> tail,s,xs,ys),k,
              Linked(p,v,w,x,y,b,l,r,a <> tail,1n+s,xs,ys),one => more =>
                (linked(p,op,v,w,x,y,b,l,r,tail,m,i,j,first,one),
                 linked(p,op,v,w,x,y,b,l,r,a <> tail,s,xs,ys,rest,more))))

def sum(+p: B.Bits,+op: Y.Product,+v: G.Field,+w: G.Field,+x: G.Field,+y: G.Field,+b: Bool,+l: Nat,+r: Nat,
        h: {G.check(p,op,v,x,G.order(op),N.value(p),[],[]) == True{} : Bool},
        k: {G.check(p,op,w,y,G.order(op),N.value(p),[],[]) == True{} : Bool}) ->
  {total(p,F.rank(op),x,y,b,l,r) == total(p,F.rank(op),v,w,b,l,r) : Nat}:
  +ds = G.order(op)
  %G.size(op) : {total(p,_,x,y,b,l,r) == total(p,_,v,w,b,l,r) : Nat}
  Box.exchange(~Query,~read,p,At{v,w,b,l,r},At{x,y,b,l,r},ds,
    linked(p,op,v,w,x,y,b,l,r,ds,N.value(p),[],[],h,k))

def certified(+p: B.Bits,+op: Y.Product,+v: G.Field,+w: G.Field,+x: G.Field,+y: G.Field,+l: Nat,+r: Nat,
              +h: {G.check(p,op,v,x,G.order(op),N.value(p),[],[]) == True{} : Bool},
              +k: {G.check(p,op,w,y,G.order(op),N.value(p),[],[]) == True{} : Bool}) ->
  {inner(p,F.rank(op),x,y,l,r) == inner(p,F.rank(op),v,w,l,r) : Z.Atom}:
  +d = F.rank(op)
  +u = inner(p,d,x,y,l,r)
  %sum(p,op,v,w,x,y,False{},l,r,h,k) : {u == S.reduced(_,total(p,d,v,w,True{},l,r)) : Z.Atom}
  %sum(p,op,v,w,x,y,True{},l,r,h,k) : {u == S.reduced(total(p,d,x,y,False{},l,r),_) : Z.Atom}
  {==}

# No certificate inputs for the direct action. The two displacements
# and phases are fixed by the same word at the same source position.
def exact(+p: B.Bits,+ms: Y.Moves,+v: G.Field,+w: G.Field,+l: Nat,+r: Nat) ->
  {inner(p,F.rank(Y.collect(ms)),G.apply(ms,v),G.apply(ms,w),l,r) ==
   inner(p,F.rank(Y.collect(ms)),v,w,l,r) : Z.Atom}:
  +op = Y.collect(ms)
  +ds = G.order(op)
  +m = N.value(p)
  certified(p,op,v,w,G.apply(ms,v),G.apply(ms,w),l,r,
    G.built(p,op,v,ds,m,[],[],[],{==}),G.built(p,op,w,ds,m,[],[],[],{==}))

def flip(+p: B.Bits,q: Query) -> Query:
  match q:
    case At{v,w,b,l,r}: At{w,v,b,G.back(p,l),G.back(p,r)}
def swapped(+p: B.Bits,+q: Query,+xs: V.Vec) ->
  {read(p,q,xs) == read(p,flip(p,q),xs) : Nat}:
  match q:
    case At{+v,+w,+b,+l,+r}:
      %Adj.exact(p,G.block(p,v,xs),G.block(p,w,xs),l,r) :
        {read(p,At{v,w,b,l,r},xs) == L.rail(b,_) : Nat}
      {==}
def partial(+p: B.Bits,+q: Query,+d: Nat,+n: Nat,+xs: V.Vec) ->
  {Box.total(~Query,~read,p,q,d,n,xs) == Box.total(~Query,~read,p,flip(p,q),d,n,xs) : Nat}:
  match d:
    case 0n: swapped(p,q,xs)
    case 1n++s:
      match n:
        case 0n: {==}
        case 1n++k:
          +y: V.Vec = C.red(p,k) <> xs
          +z = Box.total(~Query,~read,p,q,1n+s,1n+k,xs)
          %partial(p,q,s,N.value(p),y) :
            {z == Nat.add(_,Box.total(~Query,~read,p,flip(p,q),1n+s,k,xs)) : Nat}
          %partial(p,q,1n+s,k,xs) :
            {z == Nat.add(Box.total(~Query,~read,p,q,s,N.value(p),y),_) : Nat}
          {==}
def adjoint(+p: B.Bits,+d: Nat,+v: G.Field,+w: G.Field,+l: Nat,+r: Nat) ->
  {inner(p,d,v,w,l,r) == inner(p,d,w,v,G.back(p,l),G.back(p,r)) : Z.Atom}:
  +z = inner(p,d,v,w,l,r)
  %partial(p,At{v,w,False{},l,r},d,N.value(p),[]) :
    {z == S.reduced(_,total(p,d,w,v,True{},G.back(p,l),G.back(p,r))) : Z.Atom}
  %partial(p,At{v,w,True{},l,r},d,N.value(p),[]) : {z == S.reduced(total(p,d,v,w,False{},l,r),_) : Z.Atom}
  {==}

# The matrix engine checks each actual coefficient on both paths.
def form(+p: B.Bits,+d: Nat,v: Sums.Vector,w: Sums.Vector,l: Nat,r: Nat) -> Z.Atom:
  inner(p,d,G.Plain{v},G.Plain{w},l,r)
def matrix(+p: B.Bits,+op: Y.Product,+v: Sums.Vector,+w: Sums.Vector,+x: Sums.Vector,+y: Sums.Vector,
           +l: Nat,+r: Nat,h: {W.valid(p,op,v,x) == True{} : Bool},k: {W.valid(p,op,w,y) == True{} : Bool}) ->
  {form(p,F.rank(op),x,y,l,r) == form(p,F.rank(op),v,w,l,r) : Z.Atom}:
  +a = form(p,F.rank(op),x,y,l,r)
  +b = form(p,F.rank(op),v,w,l,r)
  U.both(W.shape(p,op,v,x),W.check(p,op,v,x),h,{a == b : Z.Atom},left => first =>
    U.both(W.shape(p,op,w,y),W.check(p,op,w,y),k,{a == b : Z.Atom},right => last =>
      certified(p,op,G.Plain{v},G.Plain{w},G.Plain{x},G.Plain{y},l,r,first,last)))

def chain(+p: B.Bits,+d: Nat,+ws: W.Words,+v: Sums.Vector,+w: Sums.Vector,+l: Nat,+r: Nat,
          h: {W.accepts(p,d,ws,v) == True{} : Bool},k: {W.accepts(p,d,ws,w) == True{} : Bool}) ->
  {form(p,d,W.run(p,ws,v),W.run(p,ws,w),l,r) == form(p,d,v,w,l,r) : Z.Atom}:
  match ws:
    case Nil{}: {==}
    case +ms <> +rest:
      +op = Y.collect(ms)
      +x = W.apply(p,ms,v)
      +y = W.apply(p,ms,w)
      +t = Nat.is_eq(F.rank(op),d)
      +a = W.valid(p,op,v,x)
      +b = W.valid(p,op,w,y)
      +c = W.accepts(p,d,rest,x)
      +e = W.accepts(p,d,rest,y)
      +u = form(p,d,W.run(p,rest,x),W.run(p,rest,y),l,r)
      +z = form(p,d,v,w,l,r)
      U.both(t,a && c,h,{u == z : Z.Atom},eq => first =>
        U.both(t,b && e,k,{u == z : Z.Atom},other => second =>
          U.both(a,c,first,{u == z : Z.Atom},one => next =>
            U.both(b,e,second,{u == z : Z.Atom},two => later =>
              %Equal.sym(Z.Atom,u,form(p,d,x,y,l,r),chain(p,d,rest,x,y,l,r,next,later)) : {_ == z : Z.Atom}
              %A.equal(F.rank(op),d,eq) : {form(p,_,x,y,l,r) == form(p,_,v,w,l,r) : Z.Atom}
              matrix(p,op,v,w,x,y,l,r,one,two)))))
