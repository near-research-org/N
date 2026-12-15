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

def read(~f: Nat -> S.Vector,+v: Look,+t: Nat) -> Nat:
  match v:
    case At{b,i,ks}: Q.read(b,i,ks,f(t))
def sum_over(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,+v: X,ts: R.Labels) -> Nat:
  match ts:
    case Nil{}: 0n
    case t <> tail: Nat.add(f(v,t),sum_over(~X,~f,v,tail))

# Two orders of summation. Keep all weights at the final cut
# while including only the first n representatives in each sum.
type Setup<-X: Data> is Data:
  On{c: K.Cut,d: Nat,v: X}
def cost(~X: Data,~back: Nat -> Nat -> Nat,s: Setup<X>,x: Nat) -> Nat:
  match s:
    case On{c,d,_}: B.value(K.cost(~back,c,d,x))
def value(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,s: Setup<X>,t: Nat) -> Nat:
  match s:
    case On{_,_,v}: f(v,t)
def group(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~front: Nat -> Nat -> Nat,+s: Setup<X>,+x: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++k: Nat.add(value(~X,~f,s,front(k,x)),group(~X,~f,~front,s,x,k))

def rows(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
         +s: Setup<X>,+n: Nat,xs: R.Labels) -> Nat:
  match xs:
    case Nil{}: 0n
    case +x <> tail:
      Nat.add(Nat.mul(cost(~X,~back,s,x),group(~X,~f,~front,s,x,n)),rows(~X,~f,~front,~back,s,n,tail))

def amount(~X: Data,~back: Nat -> Nat -> Nat,s: Setup<X>,xs: R.Labels,+t: Nat,n: Nat) -> B.Bits:
  match s:
    case On{c,d,_}: K.density(~back,c,d,t,K.select(~back,xs,t,n))

def cols(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~back: Nat -> Nat -> Nat,+s: Setup<X>,+n: Nat,+xs: R.Labels,ts: R.Labels) -> Nat:
  match ts:
    case Nil{}: 0n
    case +t <> tail:
      Nat.add(Nat.mul(B.value(amount(~X,~back,s,xs,t,n)),value(~X,~f,s,t)),cols(~X,~f,~back,s,n,xs,tail))

type Layer<-X: Data> is Data:
  By{s: Setup<X>,k: Nat}
def item(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
         +u: Layer<X>,+b: Bool,+x: Nat) -> Nat:
  match u:
    case By{+s,k}: Nat.mul(cost(~X,~back,s,x),value(~X,~f,s,front(k,x)))

def layer(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
          s: Setup<X>,k: Nat,xs: R.Labels) -> Nat:
  R.sum(~Layer<X>,~(item(~X,~f,~front,~back)),By{s,k},False{},xs)

# Split the new layer from either traversal.
def split(+x: Nat,+y: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,
          h: {x == Nat.add(a,b) : Nat},j: {y == Nat.add(c,d) : Nat}) ->
  {Nat.add(x,y) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  +r = Nat.add(Nat.add(a,c),Nat.add(b,d))
  %Equal.sym(Nat,x,Nat.add(a,b),h) : {Nat.add(_,y) == r : Nat}
  %Equal.sym(Nat,y,Nat.add(c,d),j) : {Nat.add(Nat.add(a,b),_) == r : Nat}
  P.interchange(a,b,c,d)

def row_step(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
             +s: Setup<X>,+k: Nat,+xs: R.Labels) ->
  {rows(~X,~f,~front,~back,s,1n+k,xs) ==
   Nat.add(layer(~X,~f,~front,~back,s,k,xs),rows(~X,~f,~front,~back,s,k,xs)) : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +a = value(~X,~f,s,front(k,x))
      +b = group(~X,~f,~front,s,x,k)
      +w = cost(~X,~back,s,x)
      split(Nat.mul(w,Nat.add(a,b)),rows(~X,~f,~front,~back,s,1n+k,tail),Nat.mul(w,a),Nat.mul(w,b),
        layer(~X,~f,~front,~back,s,k,tail),rows(~X,~f,~front,~back,s,k,tail),
        P.add_right(w,a,b),row_step(~X,~f,~front,~back,s,k,tail))

def expand(+x: B.Bits,+y: B.Bits,+t: Nat) ->
  {Nat.mul(B.value(B.add(x,y)),t) == Nat.add(Nat.mul(B.value(x),t),Nat.mul(B.value(y),t)) : Nat}:
  +a = B.value(x)
  +b = B.value(y)
  +r = Nat.add(Nat.mul(a,t),Nat.mul(b,t))
  %Equal.sym(Nat,B.value(B.add(x,y)),Nat.add(a,b),P.add(x,y)) : {Nat.mul(_,t) == r : Nat}
  M.distribute(a,b,t)

def col_head(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
             +c: K.Cut,+d: Nat,+v: X,+k: Nat,+t: Nat,+js: R.Labels,+ys: R.Labels,+hit: Bool,+u: Nat,+w: Nat,
             h: {returns(hit,front(k,back(k,t)),t) == True{} : Bool},
             rest: {u == Nat.add(layer(~X,~f,~front,~back,On{c,d,v},k,ys),w) : Nat}) ->
  {Nat.add(Nat.mul(B.value(K.density(~back,c,d,t,K.keep(hit,k,js))),f(v,t)),u) ==
    Nat.add(layer(~X,~f,~front,~back,On{c,d,v},k,K.keep(hit,back(k,t),ys)),
      Nat.add(Nat.mul(B.value(K.density(~back,c,d,t,js)),f(v,t)),w)) : Nat}:
  match hit:
    case False{}:
      +b = Nat.mul(B.value(K.density(~back,c,d,t,js)),f(v,t))
      split(b,u,0n,b,layer(~X,~f,~front,~back,On{c,d,v},k,ys),w,{==},rest)
    case True{}:
      +cost = K.density(~back,c,d,t,js)
      +a = f(v,t)
      +b = Nat.mul(B.value(cost),a)
      +p = layer(~X,~f,~front,~back,On{c,d,v},k,ys)
      +x = back(k,t)
      +y = K.cost(~back,c,d,x)
      +l = Nat.add(Nat.mul(B.value(B.add(y,cost)),a),u)
      %Equal.sym(Nat,front(k,x),t,V.equal(front(k,x),t,h)) :
        {l == Nat.add(Nat.add(Nat.mul(B.value(y),f(v,_)),p),Nat.add(b,w)) : Nat}
      split(Nat.mul(B.value(B.add(y,cost)),a),u,Nat.mul(B.value(y),a),b,p,w,expand(y,cost,a),rest)

def col_step(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
             +c: K.Cut,+d: Nat,+v: X,+k: Nat,+xs: R.Labels,+ts: R.Labels,
             h: {undo(~front,~back,xs,k,ts) == True{} : Bool}) ->
  {cols(~X,~f,~back,On{c,d,v},1n+k,xs,ts) ==
    Nat.add(layer(~X,~f,~front,~back,On{c,d,v},k,pull(~back,xs,k,ts)),cols(~X,~f,~back,On{c,d,v},k,xs,ts)) : Nat}:
  match ts:
    case Nil{}: {==}
    case +t <> +tail:
      +s: Setup<X> = On{c,d,v}
      +x = back(k,t)
      +hit = R.has(x,xs)
      +l = cols(~X,~f,~back,s,1n+k,xs,t <> tail)
      +p = layer(~X,~f,~front,~back,s,k,pull(~back,xs,k,t <> tail))
      U.both(returns(hit,front(k,x),t),undo(~front,~back,xs,k,tail),h,
        {l == Nat.add(p,cols(~X,~f,~back,s,k,xs,t <> tail)) : Nat},head => rest =>
          col_head(~X,~f,~front,~back,c,d,v,k,t,K.select(~back,xs,t,k),pull(~back,xs,k,tail),hit,
            cols(~X,~f,~back,s,1n+k,xs,tail),cols(~X,~f,~back,s,k,xs,tail),head,
            col_step(~X,~f,~front,~back,c,d,v,k,xs,tail,rest)))

def empty_rows(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
               +s: Setup<X>,+xs: R.Labels) -> {rows(~X,~f,~front,~back,s,0n,xs) == 0n : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +w = cost(~X,~back,s,x)
      %Equal.sym(Nat,Nat.mul(w,0n),0n,A.zero(w)) : {Nat.add(_,rows(~X,~f,~front,~back,s,0n,tail)) == 0n : Nat}
      empty_rows(~X,~f,~front,~back,s,tail)
def empty_cols(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~back: Nat -> Nat -> Nat,+c: K.Cut,+d: Nat,+v: X,+xs: R.Labels,+ts: R.Labels) ->
  {cols(~X,~f,~back,On{c,d,v},0n,xs,ts) == 0n : Nat}:
  match ts:
    case Nil{}: {==}
    case _ <> +tail: empty_cols(~X,~f,~back,c,d,v,xs,tail)

def transpose(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
              +c: K.Cut,+d: Nat,+v: X,+n: Nat,+xs: R.Labels,+ts: R.Labels,
              h: {charts(~front,~back,xs,ts,n) == True{} : Bool}) ->
  {rows(~X,~f,~front,~back,On{c,d,v},n,xs) == cols(~X,~f,~back,On{c,d,v},n,xs,ts) : Nat}:
  match n:
    case 0n:
      %Equal.sym(Nat,cols(~X,~f,~back,On{c,d,v},0n,xs,ts),0n,empty_cols(~X,~f,~back,c,d,v,xs,ts)) : {rows(~X,~f,~front,~back,On{c,d,v},0n,xs) == _ : Nat}
      empty_rows(~X,~f,~front,~back,On{c,d,v},xs)
    case 1n++k:
      +s: Setup<X> = On{c,d,v}
      +ys = pull(~back,xs,k,ts)
      +l = rows(~X,~f,~front,~back,s,1n+k,xs)
      +r = cols(~X,~f,~back,s,1n+k,xs,ts)
      +a = layer(~X,~f,~front,~back,s,k,ys)
      +b = cols(~X,~f,~back,s,k,xs,ts)
      +u = undo(~front,~back,xs,k,ts)
      +m = charts(~front,~back,xs,ts,k)
      U.both(R.perm(ys,xs),u && m,h,{l == r : Nat},perm => pair =>
        U.both(u,m,pair,{l == r : Nat},inv => more =>
          %Equal.sym(Nat,r,Nat.add(a,b),col_step(~X,~f,~front,~back,c,d,v,k,xs,ts,inv)) : {l == _ : Nat}
          %Equal.sym(Nat,a,layer(~X,~f,~front,~back,s,k,xs),
            R.exchange(~Layer<X>,~(item(~X,~f,~front,~back)),By{s,k},False{},ys,xs,perm)) : {l == Nat.add(_,b) : Nat}
          %transpose(~X,~f,~front,~back,c,d,v,k,xs,ts,more) : {l == Nat.add(layer(~X,~f,~front,~back,s,k,xs),_) : Nat}
          row_step(~X,~f,~front,~back,s,k,xs)))

def normalize(~X: Data,~f: @+v:X -> @+t:Nat -> Nat,~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,
              +v: X,+r: Nat,+xs: R.Labels,+d: Nat,+ts: R.Labels,
              h: {K.covered(~back,~shift,K.At{r,xs},d,ts) == True{} : Bool}) ->
  {cols(~X,~f,~back,On{K.At{r,xs},d,v},r,xs,ts) == Nat.mul(d,sum_over(~X,~f,v,ts)) : Nat}:
  match ts:
    case Nil{}: Equal.sym(Nat,Nat.mul(d,0n),0n,A.zero(d))
    case +t <> +tail:
      +c: K.Cut = K.At{r,xs}
      +s: Setup<X> = On{c,d,v}
      +l = cols(~X,~f,~back,s,r,xs,t <> tail)
      +x = f(v,t)
      +y = sum_over(~X,~f,v,tail)
      +w = B.value(K.mass(~back,c,d,t))
      %Equal.sym(Nat,Nat.mul(d,Nat.add(x,y)),Nat.add(Nat.mul(d,x),Nat.mul(d,y)),P.add_right(d,x,y)) :
        {l == _ : Nat}
      U.both(K.check(~back,~shift,c,d,t),K.covered(~back,~shift,c,d,tail),h,
        {l == Nat.add(Nat.mul(d,x),Nat.mul(d,y)) : Nat},head => rest =>
          %K.partition(~back,~shift,c,d,t,head) : {l == Nat.add(Nat.mul(_,x),Nat.mul(d,y)) : Nat}
          %normalize(~X,~f,~back,~shift,v,r,xs,d,tail,rest) : {l == Nat.add(Nat.mul(w,x),_) : Nat}
          {==})

def total(~f: Nat -> S.Vector,+v: Look,ts: R.Labels) -> Nat:
  sum_over(~Look,~(read(~f)),v,ts)
