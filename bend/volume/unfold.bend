import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ../math/products.bend as A
import ./cut.bend as K
import ./branch_sum.bend as S
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./inverses.bend as U
import ./lattice.bend as V
import ./reindex.bend as R

# For each representative, the preimages of the covered points
# that land in the cut must visit it exactly once. The forward map
# must return each hit to the same point.
def pull(~back: Nat -> Nat -> Nat,+xs: R.Labels,+k: Nat,ts: R.Labels) -> R.Labels:
  match ts:
    case Nil{}: []
    case t <> tail:
      +x = back(k,t)
      K.keep(R.has(x,xs),x,pull(~back,xs,k,tail))

def returns(hit: Bool,u: Nat,t: Nat) -> Bool:
  match hit:
    case False{}: True{}
    case True{}: Nat.is_eq(u,t)
def undo(~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,+xs: R.Labels,+k: Nat,ts: R.Labels) -> Bool:
  match ts:
    case Nil{}: True{}
    case +t <> tail:
      +x = back(k,t)
      returns(R.has(x,xs),front(k,x),t) && undo(~front,~back,xs,k,tail)

def charts(~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,+xs: R.Labels,+ts: R.Labels,n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n++k:
      R.perm(pull(~back,xs,k,ts),xs) && (undo(~front,~back,xs,k,ts) && charts(~front,~back,xs,ts,k))


type Look is Data:
  At{b: Bool,i: Nat,ks: J.Steps}

def read(~f: Nat -> S.Vector,v: Look,t: Nat) -> Nat:
  match v:
    case At{b,i,ks}: Q.read(b,i,ks,f(t))
def total(~f: Nat -> S.Vector,+v: Look,ts: R.Labels) -> Nat:
  match ts:
    case Nil{}: 0n
    case t <> tail: Nat.add(read(~f,v,t),total(~f,v,tail))

# Two orders of summation. Keep all weights at the final cut
# while including only the first n representatives in each sum.
type Setup is Data:
  On{c: K.Cut,d: Nat,v: Look}
def cost(~back: Nat -> Nat -> Nat,s: Setup,x: Nat) -> Nat:
  match s:
    case On{c,d,_}: B.value(K.cost(~back,c,d,x))
def value(~f: Nat -> S.Vector,s: Setup,t: Nat) -> Nat:
  match s:
    case On{_,_,v}: read(~f,v,t)
def group(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,+s: Setup,+x: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++k: Nat.add(value(~f,s,front(k,x)),group(~f,~front,s,x,k))

def rows(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
         +s: Setup,+n: Nat,xs: R.Labels) -> Nat:
  match xs:
    case Nil{}: 0n
    case +x <> tail:
      Nat.add(Nat.mul(cost(~back,s,x),group(~f,~front,s,x,n)),rows(~f,~front,~back,s,n,tail))

def amount(~back: Nat -> Nat -> Nat,s: Setup,xs: R.Labels,+t: Nat,n: Nat) -> B.Bits:
  match s:
    case On{c,d,_}: K.density(~back,c,d,t,K.select(~back,xs,t,n))

def cols(~f: Nat -> S.Vector,~back: Nat -> Nat -> Nat,+s: Setup,+n: Nat,+xs: R.Labels,ts: R.Labels) -> Nat:
  match ts:
    case Nil{}: 0n
    case +t <> tail:
      Nat.add(Nat.mul(B.value(amount(~back,s,xs,t,n)),value(~f,s,t)),cols(~f,~back,s,n,xs,tail))

type Layer is Data:
  By{s: Setup,k: Nat}
def item(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
         +u: Layer,+b: Bool,+x: Nat) -> Nat:
  match u:
    case By{+s,k}: Nat.mul(cost(~back,s,x),value(~f,s,front(k,x)))

def layer(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
          s: Setup,k: Nat,xs: R.Labels) -> Nat:
  R.sum(~Layer,~(item(~f,~front,~back)),By{s,k},False{},xs)

# Split the new layer from either traversal.
def split(+x: Nat,+y: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,
          h: {x == Nat.add(a,b) : Nat},j: {y == Nat.add(c,d) : Nat}) ->
  {Nat.add(x,y) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  +r = Nat.add(Nat.add(a,c),Nat.add(b,d))
  %Equal.sym(Nat,x,Nat.add(a,b),h) : {Nat.add(_,y) == r : Nat}
  %Equal.sym(Nat,y,Nat.add(c,d),j) : {Nat.add(Nat.add(a,b),_) == r : Nat}
  P.interchange(a,b,c,d)

def row_step(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
             +s: Setup,+k: Nat,+xs: R.Labels) ->
  {rows(~f,~front,~back,s,1n+k,xs) ==
   Nat.add(layer(~f,~front,~back,s,k,xs),rows(~f,~front,~back,s,k,xs)) : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +a = value(~f,s,front(k,x))
      +b = group(~f,~front,s,x,k)
      +w = cost(~back,s,x)
      split(Nat.mul(w,Nat.add(a,b)),rows(~f,~front,~back,s,1n+k,tail),Nat.mul(w,a),Nat.mul(w,b),
        layer(~f,~front,~back,s,k,tail),rows(~f,~front,~back,s,k,tail),
        P.add_right(w,a,b),row_step(~f,~front,~back,s,k,tail))

def expand(+x: B.Bits,+y: B.Bits,+t: Nat) ->
  {Nat.mul(B.value(B.add(x,y)),t) == Nat.add(Nat.mul(B.value(x),t),Nat.mul(B.value(y),t)) : Nat}:
  +a = B.value(x)
  +b = B.value(y)
  +r = Nat.add(Nat.mul(a,t),Nat.mul(b,t))
  %Equal.sym(Nat,B.value(B.add(x,y)),Nat.add(a,b),P.add(x,y)) : {Nat.mul(_,t) == r : Nat}
M.distribute(a,b,t)

def col_head(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
             +c: K.Cut,+d: Nat,+v: Look,+k: Nat,+t: Nat,+js: R.Labels,+ys: R.Labels,+hit: Bool,+u: Nat,+w: Nat,
             h: {returns(hit,front(k,back(k,t)),t) == True{} : Bool},
             rest: {u == Nat.add(layer(~f,~front,~back,On{c,d,v},k,ys),w) : Nat}) ->
  {Nat.add(Nat.mul(B.value(K.density(~back,c,d,t,K.keep(hit,k,js))),read(~f,v,t)),u) ==
    Nat.add(layer(~f,~front,~back,On{c,d,v},k,K.keep(hit,back(k,t),ys)),
      Nat.add(Nat.mul(B.value(K.density(~back,c,d,t,js)),read(~f,v,t)),w)) : Nat}:
  match hit:
    case False{}:
      +b = Nat.mul(B.value(K.density(~back,c,d,t,js)),read(~f,v,t))
      split(b,u,0n,b,layer(~f,~front,~back,On{c,d,v},k,ys),w,{==},rest)
    case True{}:
      +cost = K.density(~back,c,d,t,js)
      +a = read(~f,v,t)
      +b = Nat.mul(B.value(cost),a)
      +p = layer(~f,~front,~back,On{c,d,v},k,ys)
      +x = back(k,t)
      +y = K.cost(~back,c,d,x)
      +l = Nat.add(Nat.mul(B.value(B.add(y,cost)),a),u)
      %Equal.sym(Nat,front(k,x),t,V.equal(front(k,x),t,h)) :
        {l == Nat.add(Nat.add(Nat.mul(B.value(y),read(~f,v,_)),p),Nat.add(b,w)) : Nat}
      split(Nat.mul(B.value(B.add(y,cost)),a),u,Nat.mul(B.value(y),a),b,p,w,expand(y,cost,a),rest)

def col_step(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
             +c: K.Cut,+d: Nat,+v: Look,+k: Nat,+xs: R.Labels,+ts: R.Labels,
             h: {undo(~front,~back,xs,k,ts) == True{} : Bool}) ->
  {cols(~f,~back,On{c,d,v},1n+k,xs,ts) ==
    Nat.add(layer(~f,~front,~back,On{c,d,v},k,pull(~back,xs,k,ts)),cols(~f,~back,On{c,d,v},k,xs,ts)) : Nat}:
  match ts:
    case Nil{}: {==}
    case +t <> +tail:
      +s: Setup = On{c,d,v}
      +x = back(k,t)
      +hit = R.has(x,xs)
      +l = cols(~f,~back,s,1n+k,xs,t <> tail)
      +p = layer(~f,~front,~back,s,k,pull(~back,xs,k,t <> tail))
      U.both(returns(hit,front(k,x),t),undo(~front,~back,xs,k,tail),h,
        {l == Nat.add(p,cols(~f,~back,s,k,xs,t <> tail)) : Nat},head => rest =>
          col_head(~f,~front,~back,c,d,v,k,t,K.select(~back,xs,t,k),pull(~back,xs,k,tail),hit,
            cols(~f,~back,s,1n+k,xs,tail),cols(~f,~back,s,k,xs,tail),head,
            col_step(~f,~front,~back,c,d,v,k,xs,tail,rest)))

def empty_rows(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
               +s: Setup,+xs: R.Labels) -> {rows(~f,~front,~back,s,0n,xs) == 0n : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +w = cost(~back,s,x)
      %Equal.sym(Nat,Nat.mul(w,0n),0n,A.zero(w)) : {Nat.add(_,rows(~f,~front,~back,s,0n,tail)) == 0n : Nat}
      empty_rows(~f,~front,~back,s,tail)
def empty_cols(~f: Nat -> S.Vector,~back: Nat -> Nat -> Nat,+c: K.Cut,+d: Nat,+v: Look,+xs: R.Labels,+ts: R.Labels) ->
  {cols(~f,~back,On{c,d,v},0n,xs,ts) == 0n : Nat}:
  match ts:
    case Nil{}: {==}
    case _ <> +tail: empty_cols(~f,~back,c,d,v,xs,tail)

def transpose(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
              +c: K.Cut,+d: Nat,+v: Look,+n: Nat,+xs: R.Labels,+ts: R.Labels,
              h: {charts(~front,~back,xs,ts,n) == True{} : Bool}) ->
  {rows(~f,~front,~back,On{c,d,v},n,xs) == cols(~f,~back,On{c,d,v},n,xs,ts) : Nat}:
  match n:
    case 0n:
      %Equal.sym(Nat,cols(~f,~back,On{c,d,v},0n,xs,ts),0n,empty_cols(~f,~back,c,d,v,xs,ts)) : {rows(~f,~front,~back,On{c,d,v},0n,xs) == _ : Nat}
      empty_rows(~f,~front,~back,On{c,d,v},xs)
    case 1n++k:
      +s: Setup = On{c,d,v}
      +ys = pull(~back,xs,k,ts)
      +l = rows(~f,~front,~back,s,1n+k,xs)
      +r = cols(~f,~back,s,1n+k,xs,ts)
      +a = layer(~f,~front,~back,s,k,ys)
      +b = cols(~f,~back,s,k,xs,ts)
      +u = undo(~front,~back,xs,k,ts)
      +m = charts(~front,~back,xs,ts,k)
      U.both(R.perm(ys,xs),u && m,h,{l == r : Nat},perm => pair =>
        U.both(u,m,pair,{l == r : Nat},inv => more =>
          %Equal.sym(Nat,r,Nat.add(a,b),col_step(~f,~front,~back,c,d,v,k,xs,ts,inv)) : {l == _ : Nat}
          %Equal.sym(Nat,a,layer(~f,~front,~back,s,k,xs),
            R.exchange(~Layer,~(item(~f,~front,~back)),By{s,k},False{},ys,xs,perm)) : {l == Nat.add(_,b) : Nat}
          %transpose(~f,~front,~back,c,d,v,k,xs,ts,more) : {l == Nat.add(layer(~f,~front,~back,s,k,xs),_) : Nat}
          row_step(~f,~front,~back,s,k,xs)))

def normalize(~f: Nat -> S.Vector,~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,
              +v: Look,+r: Nat,+xs: R.Labels,+d: Nat,+ts: R.Labels,
              h: {K.covered(~back,~shift,K.At{r,xs},d,ts) == True{} : Bool}) ->
  {cols(~f,~back,On{K.At{r,xs},d,v},r,xs,ts) == Nat.mul(d,total(~f,v,ts)) : Nat}:
  match ts:
    case Nil{}: Equal.sym(Nat,Nat.mul(d,0n),0n,A.zero(d))
    case +t <> +tail:
      +c: K.Cut = K.At{r,xs}
      +s: Setup = On{c,d,v}
      +l = cols(~f,~back,s,r,xs,t <> tail)
      +x = read(~f,v,t)
      +y = total(~f,v,tail)
      +w = B.value(K.mass(~back,c,d,t))
      %Equal.sym(Nat,Nat.mul(d,Nat.add(x,y)),Nat.add(Nat.mul(d,x),Nat.mul(d,y)),P.add_right(d,x,y)) :
        {l == _ : Nat}
      U.both(K.check(~back,~shift,c,d,t),K.covered(~back,~shift,c,d,tail),h,
        {l == Nat.add(Nat.mul(d,x),Nat.mul(d,y)) : Nat},head => rest =>
          %K.partition(~back,~shift,c,d,t,head) : {l == Nat.add(Nat.mul(_,x),Nat.mul(d,y)) : Nat}
          %normalize(~f,~back,~shift,v,r,xs,d,tail,rest) : {l == Nat.add(Nat.mul(w,x),_) : Nat}
          {==})
