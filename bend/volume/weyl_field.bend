import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/weyl_loop.bend as Loop
import ../math/cyclic.bend as C
import ../math/cyclic_box.bend as Box
import ../math/pairing.bend as V
import ../math/positive.bend as N
import ../math/weyl.bend as W
import ../math/weyl_word.bend as Y
import ./branch_sum.bend as S
import ./inverses.bend as U
import ./phase_energy.bend as E
import ./weyl_matrix.bend as F

# Position digits arrive least significant first, so at the leaf
# the accumulating list is in the matrix's lexicographic order.
def index(+p: B.Bits,xs: V.Vec,+acc: Nat) -> Nat:
  match xs:
    case Nil{}: acc
    case a <> tail: index(p,tail,Nat.add(Nat.mul(acc,N.value(p)),a))
def back(+p: B.Bits,e: Nat) -> Nat: C.red(p,Nat.mul(B.value(p),e))
def source(+p: B.Bits,ds: V.Vec,ys: V.Vec) -> V.Vec:
  match ds ys:
    case a <> tail i <> more: C.red(p,Nat.add(back(p,a),i)) <> source(p,tail,more)
    case _ _: []

# Store an unevaluated action as the product and its displacement
# in digit order. To read one block, undo the displacement and use
# the recovered input position to compute its phase.
type Field is Data:
  Plain{values: S.Vector}
  Moved{op: Y.Product,delta: V.Vec,input: Field}
def block(+p: B.Bits,v: Field,x: V.Vec) -> E.Block:
  match v:
    case Plain{values}: E.Start{Nat.mul(index(p,x,0n),B.value(p)),values}
    case Moved{op,ds,u}:
      +y = source(p,ds,x)
      E.turn(p,block(p,u,y),back(p,F.exponent(op,y)))
def width(ds: V.Vec) -> Nat: List.length(&2,Nat,ds)
def measure(+p: B.Bits,+v: Field,+xs: V.Vec) -> Nat: E.energy(p,block(p,v,xs))
def total(p: B.Bits,v: Field,d: Nat,n: Nat,xs: V.Vec) -> Nat:
  Box.total(~Field,~measure,p,v,d,n,xs)
def energy(+p: B.Bits,d: Nat,v: Field) -> Nat: total(p,v,d,N.value(p),[])

# Look up the preimage of each coefficient under the phase advance.
def inverse(+p: B.Bits,+e: Nat,+i: Nat) ->
  {C.red(p,Nat.add(e,C.red(p,Nat.add(back(p,e),i)))) == C.red(p,i) : Nat}:
  +a = Nat.mul(B.value(p),e)
  +l = C.red(p,Nat.add(e,C.red(p,Nat.add(back(p,e),i))))
  %Loop.shift(p,e,i) : {l == _ : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(e,a),i),Nat.add(e,Nat.add(a,i)),P.assoc(e,a,i)) : {l == C.red(p,_) : Nat}
  %Equal.sym(Nat,C.red(p,Nat.add(back(p,e),i)),C.red(p,Nat.add(a,i)),C.add_left(p,a,i)) : {C.red(p,Nat.add(e,_)) == C.red(p,Nat.add(e,Nat.add(a,i))) : Nat}
  C.add_right(p,e,Nat.add(a,i))

def local(+p: B.Bits,+v: E.Block,+w: E.Block,+a: Nat) -> Bool:
  E.check(p,v,w,a,E.offset(p,v,a),N.value(p))
def check(+p: B.Bits,+op: Y.Product,+v: Field,+w: Field,ds: V.Vec,n: Nat,+xs: V.Vec,+ys: V.Vec) -> Bool:
  match ds:
    case Nil{}: local(p,block(p,v,xs),block(p,w,ys),back(p,F.exponent(op,xs)))
    case +a <> +tail:
      match n:
        case 0n: True{}
        case 1n++k:
          check(p,op,v,w,tail,N.value(p),C.red(p,k) <> xs,C.red(p,Nat.add(a,k)) <> ys) &&
            check(p,op,v,w,a <> tail,k,xs,ys)

def linked(+p: B.Bits,+op: Y.Product,+v: Field,+w: Field,+ds: V.Vec,+n: Nat,+xs: V.Vec,+ys: V.Vec,
           h: {check(p,op,v,w,ds,n,xs,ys) == True{} : Bool}) ->
  Box.Corresponds(~Field,~measure,p,v,w,ds,n,xs,ys):
  match ds:
    case Nil{}:
      +u = block(p,v,xs)
      +a = back(p,F.exponent(op,xs))
      E.preserve(p,u,block(p,w,ys),a,E.offset(p,u,a),h)
    case +a <> +tail:
      match n:
        case 0n: {==}
        case 1n++k:
          +t = N.value(p)
          +x: V.Vec = C.red(p,k) <> xs
          +y: V.Vec = C.red(p,Nat.add(a,k)) <> ys
          U.both(check(p,op,v,w,tail,t,x,y),check(p,op,v,w,a <> tail,k,xs,ys),h,
            Box.Corresponds(~Field,~measure,p,v,w,a <> tail,1n+k,xs,ys),one => more =>
              (linked(p,op,v,w,tail,t,x,y,one),linked(p,op,v,w,a <> tail,k,xs,ys,more)))

# Pad a short displacement with zeros and reverse it. The frequency
# may use positions beyond the end of the displacement.
def digits(d: Nat,a: V.Vec,tail: V.Vec) -> V.Vec:
  match d:
    case 0n: tail
    case 1n+k:
      match a:
        case Nil{}: digits(k,[],0n <> tail)
        case x <> xs: digits(k,xs,x <> tail)
def count(+d: Nat,+a: V.Vec,+tail: V.Vec) ->
  {width(digits(d,a,tail)) == Nat.add(d,width(tail)) : Nat}:
  match d:
    case 0n: {==}
    case 1n++k:
      match a:
        case Nil{}:
          %P.succ(k,width(tail)) : {width(digits(1n+k,[],tail)) == _ : Nat}
          count(k,[],0n <> tail)
        case +x <> +xs:
          %P.succ(k,width(tail)) : {width(digits(1n+k,x <> xs,tail)) == _ : Nat}
          count(k,xs,x <> tail)
def displacement(op: Y.Product) -> V.Vec:
  match op:
    case Y.At{W.By{a,_},_}: a
def order(+op: Y.Product) -> V.Vec: digits(F.rank(op),displacement(op),[])
def size(+op: Y.Product) -> {width(order(op)) == F.rank(op) : Nat}:
  %P.zero(F.rank(op)) : {width(order(op)) == _ : Nat}
  count(F.rank(op),displacement(op),[])

def certified(+p: B.Bits,+op: Y.Product,+v: Field,+w: Field,
              h: {check(p,op,v,w,order(op),N.value(p),[],[]) == True{} : Bool}) ->
  {energy(p,F.rank(op),w) == energy(p,F.rank(op),v) : Nat}:
  +ds = order(op)
  +t = N.value(p)
  %size(op) : {energy(p,_,w) == energy(p,_,v) : Nat}
  Box.exchange(~Field,~measure,p,v,w,ds,linked(p,op,v,w,ds,t,[],[],h))

def undo(+p: B.Bits,+a: Nat,+k: Nat) ->
  {C.red(p,Nat.add(back(p,a),C.red(p,Nat.add(a,k)))) == C.red(p,k) : Nat}:
  %inverse(p,a,k) : {C.red(p,Nat.add(back(p,a),C.red(p,Nat.add(a,k)))) == _ : Nat}
  Y.commute(p,back(p,a),a,k)

def push(+p: B.Bits,+a: Nat,+k: Nat,+ds: V.Vec,+xs: V.Vec,+ys: V.Vec,
         h: {source(p,ds,ys) == xs : V.Vec}) ->
  {source(p,a <> ds,C.red(p,Nat.add(a,k)) <> ys) == C.red(p,k) <> xs : V.Vec}:
  +l = source(p,a <> ds,C.red(p,Nat.add(a,k)) <> ys)
  %undo(p,a,k) : {l == _ <> xs : V.Vec}
  %h : {l == C.red(p,Nat.add(back(p,a),C.red(p,Nat.add(a,k)))) <> _ : V.Vec}
  {==}

def leaf(+p: B.Bits,+op: Y.Product,+v: Field,+xs: V.Vec,+ys: V.Vec,+ds: V.Vec,
         h: {source(p,ds,ys) == xs : V.Vec}) ->
  {local(p,block(p,v,xs),block(p,Moved{op,ds,v},ys),back(p,F.exponent(op,xs))) == True{} : Bool}:
  +u = block(p,v,xs)
  +a = back(p,F.exponent(op,xs))
  %Equal.sym(V.Vec,source(p,ds,ys),xs,h) :
    {local(p,u,E.turn(p,block(p,v,_),back(p,F.exponent(op,_))),a) == True{} : Bool}
  E.rotated(p,u,a,E.offset(p,u,a),N.value(p))

# The current source and target suffixes are linked by the digits
# already consumed. Reversing the remaining digits onto that suffix
# keeps the full displacement fixed throughout the induction.
def built(+p: B.Bits,+op: Y.Product,+v: Field,+ds: V.Vec,+n: Nat,+us: V.Vec,+xs: V.Vec,+ys: V.Vec,
          +h: {source(p,us,ys) == xs : V.Vec}) ->
  {check(p,op,v,Moved{op,F.reverse(ds,us),v},ds,n,xs,ys) == True{} : Bool}:
  match ds:
    case Nil{}: leaf(p,op,v,xs,ys,us,h)
    case +a <> +tail:
      match n:
        case 0n: {==}
        case 1n++k:
          +w: Field = Moved{op,F.reverse(a <> tail,us),v}
          +x: V.Vec = C.red(p,k) <> xs
          +y: V.Vec = C.red(p,Nat.add(a,k)) <> ys
          +b = check(p,op,v,w,tail,N.value(p),x,y)
          %Equal.sym(Bool,b,True{},built(p,op,v,tail,N.value(p),a <> us,x,y,push(p,a,k,us,xs,ys,h))) :
            {(_ && check(p,op,v,w,a <> tail,k,xs,ys)) == True{} : Bool}
          built(p,op,v,a <> tail,k,us,xs,ys,h)

def move(+op: Y.Product,v: Field) -> Field: Moved{op,F.reverse(order(op),[]),v}
def apply(ms: Y.Moves,v: Field) -> Field: move(Y.collect(ms),v)
def exact(+p: B.Bits,+ms: Y.Moves,+v: Field) ->
  {energy(p,F.rank(Y.collect(ms)),apply(ms,v)) == energy(p,F.rank(Y.collect(ms)),v) : Nat}:
  +op = Y.collect(ms)
  certified(p,op,v,move(op,v),built(p,op,v,order(op),N.value(p),[],[],[],{==}))
