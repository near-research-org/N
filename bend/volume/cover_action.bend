import Base
import ../adder/monotone.bend as M
import ./combine.bend as C
import ./cut.bend as K
import ./inverses.bend as U
import ./paired_lift.bend as H
import ./paths.bend as Paths
import ./plan_action.bend as P
import ./reindex.bend as R

# A row supplies the representatives covering x and the full list
# of images of x. Multiplicity is computed from the first list.
def point(~hits: Nat -> Nat -> R.Labels,~images: Nat -> Nat -> R.Labels,j: Nat,x: Nat) -> C.Point:
  +i = j
  +y = x
  C.At{y,K.size(hits(i,y)),images(i,y)}
def axis(~move: Nat -> Nat -> Nat,+j: Nat,d: Nat,+xs: R.Labels) -> P.Stage:
  P.At{j,d,xs,K.move(~move,j,xs)}

def rows(~hits: Nat -> Nat -> R.Labels,~shift: Nat -> Nat -> Nat,+j: Nat,xs: R.Labels,ys: R.Labels) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case x <> tail y <> more:
      R.perm(K.move(~shift,j,hits(j,x)),hits(j,y)) && rows(~hits,~shift,j,tail,more)
    case _ _: False{}
def check(~hits: Nat -> Nat -> R.Labels,~shift: Nat -> Nat -> Nat,ls: P.Stages) -> Bool:
  match ls:
    case Nil{}: True{}
    case P.At{+j,_,+xs,+ys} <> rest:
      R.perm(ys,xs) && (rows(~hits,~shift,j,xs,ys) && check(~hits,~shift,rest))

def same(~shift: Nat -> Nat -> Nat,+j: Nat,+xs: R.Labels,+ys: R.Labels,
         h: {R.perm(K.move(~shift,j,xs),ys) == True{} : Bool}) ->
  {Nat.is_eq(K.size(xs),K.size(ys)) == True{} : Bool}:
  %K.bijection(~shift,j,xs,ys,h) : {Nat.is_eq(K.size(xs),_) == True{} : Bool}
  Paths.self_eq(K.size(xs))

def pairs(~hits: Nat -> Nat -> R.Labels,~images: Nat -> Nat -> R.Labels,~shift: Nat -> Nat -> Nat,
          +j: Nat,+xs: R.Labels,+ys: R.Labels,h: {rows(~hits,~shift,j,xs,ys) == True{} : Bool}) ->
  {P.pairs(~(point(~hits,~images)),j,xs,ys) == True{} : Bool}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} _ <> _: M.impossible({False{} == True{} : Bool},h)
    case _ <> _ Nil{}: M.impossible({False{} == True{} : Bool},h)
    case +x <> +tail +y <> +more:
      +a = hits(j,x)
      +b = hits(j,y)
      +u = Nat.is_eq(K.size(a),K.size(b))
      +v = P.pairs(~(point(~hits,~images)),j,tail,more)
      U.both(R.perm(K.move(~shift,j,a),b),rows(~hits,~shift,j,tail,more),h,{(u && v) == True{} : Bool},
        perm => rest => H.both(u,v,same(~shift,j,a,b,perm),pairs(~hits,~images,~shift,j,tail,more,rest)))

def stable(~hits: Nat -> Nat -> R.Labels,~images: Nat -> Nat -> R.Labels,~shift: Nat -> Nat -> Nat,
           +ls: P.Stages,h: {check(~hits,~shift,ls) == True{} : Bool}) ->
  {P.stable(~(point(~hits,~images)),ls) == True{} : Bool}:
  match ls:
    case Nil{}: {==}
    case P.At{+j,_,+xs,+ys} <> +rest:
      +a = R.perm(ys,xs)
      +b = rows(~hits,~shift,j,xs,ys)
      +c = check(~hits,~shift,rest)
      +u = P.pairs(~(point(~hits,~images)),j,xs,ys)
      +v = P.stable(~(point(~hits,~images)),rest)
      U.both(a,b && c,h,{(a && (u && v)) == True{} : Bool},perm => tail =>
        H.both(a,u && v,perm,U.both(b,c,tail,{(u && v) == True{} : Bool},hit => inner =>
          H.both(u,v,pairs(~hits,~images,~shift,j,xs,ys,hit),stable(~hits,~images,~shift,rest,inner)))))
