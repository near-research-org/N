import Base
import ../adder/binary.bend as B
import ../math/cyclic.bend as C
import ../math/pairing.bend as V
import ../math/weyl.bend as W
import ../math/weyl_word.bend as Y
import ./branch_sum.bend as S
import ./phase_row.bend as F
import ./sign_orbit.bend as Z
import ./weyl_matrix.bend as M

# Independently evaluate each input root at one input position.
def keep(+p: B.Bits,i: Nat,r: Nat,hit: Bool) -> Z.Atom:
  match hit:
    case False{}: Z.num(0n,0n)
    case True{}: F.coord(p,i,r)
def entry(p: B.Bits,y: V.Vec,i: Nat,s: W.State) -> Z.Atom:
  match s:
    case W.At{x,r}: keep(p,i,r,M.same(x,y))
def direct(+p: B.Bits,+ms: Y.Moves,+x: V.Vec,+y: V.Vec,+i: Nat,k: Nat,tail: S.Vector) -> S.Vector:
  match k:
    case 0n: tail
    case 1n++j: direct(p,ms,x,y,i,j,entry(p,y,i,Y.run(p,ms,W.At{x,j})) <> tail)

def shared(+p: B.Bits,+a: Nat,+i: Nat,+hit: Bool,k: Nat,tail: S.Vector) -> S.Vector:
  match k:
    case 0n: tail
    case 1n++j: shared(p,a,i,hit,j,keep(p,i,C.red(p,Nat.add(a,j)),hit) <> tail)
def common(+p: B.Bits,+ms: Y.Moves,+x: V.Vec,+y: V.Vec,+i: Nat,+k: Nat,+tail: S.Vector) ->
  {direct(p,ms,x,y,i,k,tail) ==
    shared(p,M.exponent(Y.collect(ms),x),i,M.same(M.target(p,Y.collect(ms),x),y),k,tail) : S.Vector}:
  match k:
    case 0n: {==}
    case 1n++j:
      +w = Y.collect(ms)
      +a = M.exponent(w,x)
      +h = M.same(M.target(p,w,x),y)
      %M.word(p,ms,x,j) : {direct(p,ms,x,y,i,1n+j,tail) == shared(p,a,i,h,j,entry(p,y,i,_) <> tail) : S.Vector}
      common(p,ms,x,y,i,j,entry(p,y,i,Y.run(p,ms,W.At{x,j})) <> tail)

def active(+p: B.Bits,+a: Nat,+i: Nat,+k: Nat,+tail: S.Vector) ->
  {shared(p,a,i,True{},k,tail) == M.attach(F.row(p,a,i,k),tail) : S.Vector}:
  match k:
    case 0n: {==}
    case 1n++j: active(p,a,i,j,F.entry(p,a,i,j) <> tail)
def blank(+p: B.Bits,+a: Nat,+i: Nat,+k: Nat,+tail: S.Vector) ->
  {shared(p,a,i,False{},k,tail) == M.zeros(k,tail) : S.Vector}:
  match k:
    case 0n: {==}
    case 1n+j: blank(p,a,i,j,Z.num(0n,0n) <> tail)

def block(+p: B.Bits,+w: Y.Product,+x: V.Vec,+i: Nat,+hit: Bool,+tail: S.Vector) ->
  {shared(p,M.exponent(w,x),i,hit,B.value(p),tail) == M.block(p,w,x,i,hit,tail) : S.Vector}:
  match hit:
    case False{}: blank(p,M.exponent(w,x),i,B.value(p),tail)
    case True{}: active(p,M.exponent(w,x),i,B.value(p),tail)

def exact(+p: B.Bits,+ms: Y.Moves,+x: V.Vec,+y: V.Vec,+i: Nat,+tail: S.Vector) ->
  {direct(p,ms,x,y,i,B.value(p),tail) ==
    M.block(p,Y.collect(ms),x,i,M.same(M.target(p,Y.collect(ms),x),y),tail) : S.Vector}:
  +w = Y.collect(ms)
  %block(p,w,x,i,M.same(M.target(p,w,x),y),tail) : {direct(p,ms,x,y,i,B.value(p),tail) == _ : S.Vector}
  common(p,ms,x,y,i,B.value(p),tail)
