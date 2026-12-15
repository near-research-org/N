import Base
import ../adder/binary.bend as B
import ../math/products.bend as A
import ../math/radix.bend as X
import ../math/pairing.bend as V
import ../math/weyl.bend as W
import ./jet_chain.bend as J
import ./split_residue.bend as S
import ./weyl_matrix.bend as F

def column(s: S.Slot) -> V.Vec:
  match s:
    case S.End{}: []
    case S.Cell{a,_,rest}: a <> column(rest)
def row(s: S.Slot) -> V.Vec:
  match s:
    case S.End{}: []
    case S.Cell{_,b,rest}: b <> row(rest)
def move(+s: S.Slot) -> W.Move: W.By{column(s),row(s)}
def translation(s: S.Slot) -> W.Move: W.By{column(s),[]}
def modulation(s: S.Slot) -> W.Move: W.By{[],row(s)}

# Even at different residues the two factors have complementary
# support. Every term in the central pairing therefore vanishes.
def disjoint(+p: B.Bits,+ms: S.Layout,+x: X.Digits,+y: X.Digits) ->
  {V.dot(row(S.split(p,ms,x)),column(S.split(p,ms,y))) == 0n : Nat}:
  match ms x y:
    case Nil{} _ _: {==}
    case _ <> _ Nil{} _: {==}
    case _ <> _ _ <> _ Nil{}: {==}
    case False{} <> +rest _ <> +xs _ <> +ys: disjoint(p,rest,xs,ys)
    case True{} <> +rest +a <> +xs _ <> +ys:
      +b = X.digit(a,p)
      +t = V.dot(row(S.split(p,rest,xs)),column(S.split(p,rest,ys)))
      %Equal.sym(Nat,Nat.mul(b,0n),0n,A.zero(b)) : {Nat.add(_,t) == 0n : Nat}
      disjoint(p,rest,xs,ys)

def sum(+p: B.Bits,+ms: S.Layout,+i: Nat,+j: Nat,+s: W.State) ->
  {W.act(p,move(S.at(p,ms,i)),W.act(p,move(S.at(p,ms,j)),s)) ==
    W.act(p,W.add(move(S.at(p,ms,i)),move(S.at(p,ms,j))),s) : W.State}:
  W.compose(p,move(S.at(p,ms,i)),move(S.at(p,ms,j)),s,
    disjoint(p,ms,X.expand(p,S.width(ms),B.encode(i)),X.expand(p,S.width(ms),B.encode(j))))

def split(+p: B.Bits,+ms: S.Layout,+i: Nat,+s: W.State) ->
  {W.act(p,modulation(S.at(p,ms,i)),W.act(p,translation(S.at(p,ms,i)),s)) ==
    W.act(p,move(S.at(p,ms,i)),s) : W.State}:
  +x = S.at(p,ms,i)
  +z = X.expand(p,S.width(ms),B.encode(i))
  %V.empty(row(x)) :
    {W.act(p,modulation(x),W.act(p,translation(x),s)) == W.act(p,W.By{column(x),_},s) : W.State}
  W.compose(p,modulation(x),translation(x),s,disjoint(p,ms,z,z))

# At N = 2 every nonzero phase acts by the integer sign -1.
def zero(xs: V.Vec) -> Bool:
  match xs:
    case Nil{}: True{}
    case 0n <> tail: zero(tail)
    case _ <> _: False{}
def include(skip: Bool,u: W.Move,tail: J.Steps) -> J.Steps:
  match skip:
    case True{}: tail
    case False{}: J.Jet{1n,F.product(B.encode(1n),[u])} <> tail
def binary(+s: S.Slot) -> J.Steps:
  include(zero(column(s)),translation(s),include(zero(row(s)),modulation(s),[]))
