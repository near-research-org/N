import Base
import ../adder/proof.bend as P
import ../math/products.bend as A
import ../adder/binary.bend as B
import ./branch_sum.bend as S
import ./combine.bend as C
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./matrix_linear.bend as L
import ./reindex.bend as R
import ./unfold.bend as G

# Chosen points are stored newest first. Prepending their images
# recovers the input tuple in the original order of the layers.
def box(ts: R.Labels) -> C.Point: C.At{0n,0n,ts}
def vector(~f: R.Labels -> S.Vector,ps: C.Points,+suffix: R.Labels) -> S.Vector:
  match ps:
    case Nil{}: f(suffix)
    case C.At{_,_,Nil{}} <> _: []
    case C.At{x,m,t <> ts} <> +rest:
      L.mix(L.Sum{},vector(~f,rest,t <> suffix),vector(~f,C.At{x,m,ts} <> rest,suffix))
def leaf(~f: R.Labels -> S.Vector,ps: C.Points) -> S.Vector: vector(~f,ps,[])
def append(ps: C.Points,tail: C.Points) -> C.Points:
  match ps:
    case Nil{}: tail
    case p <> more: p <> append(more,tail)

type Test is Data:
  See{b: Bool,i: Nat,ks: J.Steps}
def read(~f: R.Labels -> S.Vector,v: Test,ps: C.Points,ys: R.Labels) -> Nat:
  match v:
    case See{b,i,ks}: Q.read(b,i,ks,vector(~f,ps,ys))
def empty(~f: R.Labels -> S.Vector,+v: Test,+x: Nat,+m: Nat,+ps: C.Points,+ys: R.Labels) ->
  {read(~f,v,C.At{x,m,[]} <> ps,ys) == 0n : Nat}:
  match v:
    case See{+b,+i,+ks}: L.image(L.Scale{B.End{}},b,i,ks,[],[])

def split(~f: R.Labels -> S.Vector,+v: Test,+x: Nat,+m: Nat,+t: Nat,+ts: R.Labels,+ps: C.Points,+ys: R.Labels) ->
  {read(~f,v,C.At{x,m,t <> ts} <> ps,ys) ==
    Nat.add(read(~f,v,ps,t <> ys),read(~f,v,C.At{x,m,ts} <> ps,ys)) : Nat}:
  match v:
    case See{+b,+i,+ks}: L.image(L.Sum{},b,i,ks,vector(~f,ps,t <> ys),vector(~f,C.At{x,m,ts} <> ps,ys))

# Hold the remaining variables and the linear observation fixed.
# A layer can now use the single-domain theorem with this integrand.
type Context is Data:
  With{v: Test,ps: C.Points,ys: R.Labels}
def term(~f: R.Labels -> S.Vector,+z: Context,+t: Nat) -> Nat:
  match z:
    case With{v,ps,ys}: read(~f,v,ps,t <> ys)
def linear(~f: R.Labels -> S.Vector,+v: Test,+x: Nat,+m: Nat,+ts: R.Labels,+ps: C.Points,+ys: R.Labels) ->
  {read(~f,v,C.At{x,m,ts} <> ps,ys) ==
    G.sum_over(~Context,~(term(~f)),With{v,ps,ys},ts) : Nat}:
  match ts:
    case Nil{}: empty(~f,v,x,m,ps,ys)
    case +t <> +tail:
      +l = read(~f,v,C.At{x,m,t <> tail} <> ps,ys)
      %linear(~f,v,x,m,tail,ps,ys) : {l == Nat.add(read(~f,v,ps,t <> ys),_) : Nat}
      split(~f,v,x,m,t,tail,ps,ys)

def charge(~f: R.Labels -> S.Vector,+v: Test,+d: Nat,+after: C.Points,xs: C.Points,+ps: C.Points,+ys: R.Labels) -> Nat:
  match xs:
    case Nil{}: 0n
    case +x <> tail:
      Nat.add(Nat.mul(B.value(C.weight(d,x)),read(~f,v,append(after,x <> ps),ys)),
        charge(~f,v,d,after,tail,ps,ys))
def Law(~f: R.Labels -> S.Vector,+d: Nat,+xs: C.Points,+ts: R.Labels,+v: Test,+ps: C.Points,+ys: R.Labels) -> Type:
  {charge(~f,v,d,[],xs,ps,ys) == Nat.mul(d,read(~f,v,box(ts) <> ps,ys)) : Nat}

# A layer may sit under any number of sums over later variables.
def blank(~f: R.Labels -> S.Vector,+v: Test,+d: Nat,+ps: C.Points,+ys: R.Labels,
          +a: Nat,+m: Nat,+rest: C.Points,+xs: C.Points) ->
  {charge(~f,v,d,C.At{a,m,[]} <> rest,xs,ps,ys) == 0n : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +w = B.value(C.weight(d,x))
      +q = append(rest,x <> ps)
      +p = charge(~f,v,d,C.At{a,m,[]} <> rest,tail,ps,ys)
      %Equal.sym(Nat,read(~f,v,C.At{a,m,[]} <> q,ys),0n,empty(~f,v,a,m,q,ys)) :
        {Nat.add(Nat.mul(w,_),p) == 0n : Nat}
      %Equal.sym(Nat,Nat.mul(w,0n),0n,A.zero(w)) : {Nat.add(_,p) == 0n : Nat}
      blank(~f,v,d,ps,ys,a,m,rest,tail)

def separate(~f: R.Labels -> S.Vector,+v: Test,+d: Nat,+ps: C.Points,+ys: R.Labels,
             +a: Nat,+m: Nat,+t: Nat,+ts: R.Labels,+rest: C.Points,+xs: C.Points) ->
  {charge(~f,v,d,C.At{a,m,t <> ts} <> rest,xs,ps,ys) ==
    Nat.add(charge(~f,v,d,rest,xs,ps,t <> ys),charge(~f,v,d,C.At{a,m,ts} <> rest,xs,ps,ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +w = B.value(C.weight(d,x))
      +q = append(rest,x <> ps)
      +p = read(~f,v,q,t <> ys)
      +u = read(~f,v,C.At{a,m,ts} <> q,ys)
      +r = read(~f,v,C.At{a,m,t <> ts} <> q,ys)
      +s = charge(~f,v,d,C.At{a,m,t <> ts} <> rest,tail,ps,ys)
      +j = charge(~f,v,d,rest,tail,ps,t <> ys)
      +k = charge(~f,v,d,C.At{a,m,ts} <> rest,tail,ps,ys)
      G.split(Nat.mul(w,r),s,Nat.mul(w,p),Nat.mul(w,u),j,k,
        %Equal.sym(Nat,r,Nat.add(p,u),split(~f,v,a,m,t,ts,q,ys)) :
          {Nat.mul(w,_) == Nat.add(Nat.mul(w,p),Nat.mul(w,u)) : Nat}
        P.add_right(w,p,u),
        separate(~f,v,d,ps,ys,a,m,t,ts,rest,tail))

def extend(~f: R.Labels -> S.Vector,~den: Nat -> Nat,~pts: Nat -> C.Points,~dom: Nat -> R.Labels,
           ~ok: Nat -> Bool,
           ~good: @+j:Nat -> @+v:Test -> @+ps:C.Points -> @+ys:R.Labels -> {ok(j) == True{} : Bool} ->
             Law(~f,den(j),pts(j),dom(j),v,ps,ys),
           +j: Nat,+v: Test,+ps: C.Points,+after: C.Points,+ys: R.Labels,+h: {ok(j) == True{} : Bool}) ->
  {charge(~f,v,den(j),after,pts(j),ps,ys) ==
    Nat.mul(den(j),read(~f,v,append(after,box(dom(j)) <> ps),ys)) : Nat}:
  match after:
    case Nil{}: good(j,v,ps,ys,h)
    case C.At{+a,+m,Nil{}} <> +rest:
      +d = den(j)
      +q = append(rest,box(dom(j)) <> ps)
      +l = charge(~f,v,d,C.At{a,m,[]} <> rest,pts(j),ps,ys)
      %Equal.sym(Nat,read(~f,v,C.At{a,m,[]} <> q,ys),0n,empty(~f,v,a,m,q,ys)) : {l == Nat.mul(d,_) : Nat}
      %Equal.sym(Nat,Nat.mul(d,0n),0n,A.zero(d)) : {l == _ : Nat}
      blank(~f,v,d,ps,ys,a,m,rest,pts(j))
    case C.At{+a,+m,+t <> +ts} <> +rest:
      +d = den(j)
      +xs = pts(j)
      +q = append(rest,box(dom(j)) <> ps)
      +l = charge(~f,v,d,C.At{a,m,t <> ts} <> rest,xs,ps,ys)
      +u = read(~f,v,q,t <> ys)
      +w = read(~f,v,C.At{a,m,ts} <> q,ys)
      %Equal.sym(Nat,read(~f,v,C.At{a,m,t <> ts} <> q,ys),Nat.add(u,w),split(~f,v,a,m,t,ts,q,ys)) :
        {l == Nat.mul(d,_) : Nat}
      %Equal.sym(Nat,Nat.mul(d,Nat.add(u,w)),Nat.add(Nat.mul(d,u),Nat.mul(d,w)),P.add_right(d,u,w)) : {l == _ : Nat}
      %extend(~f,~den,~pts,~dom,~ok,~good,j,v,ps,rest,t <> ys,h) : {l == Nat.add(_,Nat.mul(d,w)) : Nat}
      %extend(~f,~den,~pts,~dom,~ok,~good,j,v,ps,C.At{a,m,ts} <> rest,ys,h) :
        {l == Nat.add(charge(~f,v,d,rest,xs,ps,t <> ys),_) : Nat}
      separate(~f,v,d,ps,ys,a,m,t,ts,rest,xs)
