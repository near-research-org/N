import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./cut.bend as K
import ./fixed_sum.bend as F
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./matrix_linear.bend as L
import ./reindex.bend as R
import ./table_fold.bend as H
import ./unfold.bend as W

# Retain repetitions, including fixed points: one contribution
# for each representative, even when the image labels coincide.
def orbit(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,+n: Nat,+x: Nat) -> S.Vector:
  match n:
    case 0n: []
    case 1n++k: L.mix(L.Sum{},f(front(k,x)),orbit(~f,~front,k,x))

def build(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,+c: K.Cut) -> K.Build:
  match c:
    case K.At{+r,+xs}: K.populate(~back,~(orbit(~f,~front)),r,K.At{r,xs},xs)

def linear(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,+b: Bool,+i: Nat,+ks: J.Steps,
           +c: K.Cut,+d: Nat,+x: Nat,+n: Nat) ->
  {Q.read(b,i,ks,orbit(~f,~front,n,x)) == W.group(~W.Look,~(W.read(~f)),~front,W.On{c,d,W.At{b,i,ks}},x,n) : Nat}:
  match n:
    case 0n: L.image(L.Scale{B.End{}},b,i,ks,[],[])
    case 1n++k:
      +y = f(front(k,x))
      +z = orbit(~f,~front,k,x)
      %linear(~f,~front,b,i,ks,c,d,x,k) :
        {Q.read(b,i,ks,L.mix(L.Sum{},y,z)) == Nat.add(Q.read(b,i,ks,y),_) : Nat}
      L.image(L.Sum{},b,i,ks,y,z)

# Relate a successful table construction to the sum over cut
# points. A failed build cannot supply a table to the final theorem.
def Meaning(+b: Bool,+i: Nat,+ks: J.Steps,+d: Nat,q: K.Build,+z: Nat) -> Type:
  match q:
    case K.NoTable{}: {0n == 0n : Nat}
    case K.Counted{xs}: {H.total(d,xs,b,i,ks) == z : Nat}

def step(+b: Bool,+i: Nat,+ks: J.Steps,+d: Nat,+dup: Bool,+n: Nat,+q: K.Build,
         +v: S.Vector,+x: Nat,+z: Nat,head: {Q.read(b,i,ks,v) == x : Nat},tail: Meaning(b,i,ks,d,q,z)) ->
  Meaning(b,i,ks,d,K.attach(dup,n,v,q),Nat.add(Nat.mul(B.value(K.weight(d,n)),x),z)):
  match dup n q:
    case False{} 1n++p K.Counted{+xs}:
      +w = F.weight(d,p)
      +y = T.value(b,i,ks,T.Seed{w,v})
      +l = Nat.add(y,H.total(d,xs,b,i,ks))
      %tail : {l == Nat.add(Nat.mul(B.value(w),x),_) : Nat}
      %head : {l == Nat.add(Nat.mul(B.value(w),_),H.total(d,xs,b,i,ks)) : Nat}
      %L.image(L.Scale{w},b,i,ks,v,[]) : {l == Nat.add(_,H.total(d,xs,b,i,ks)) : Nat}
      {==}
    case False{} 1n+p K.NoTable{}: {==}
    case False{} 0n _: {==}
    case True{} _ _: {==}

def evaluate(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
             +b: Bool,+i: Nat,+ks: J.Steps,+d: Nat,+c: K.Cut,+n: Nat,+xs: R.Labels) ->
  Meaning(b,i,ks,d,K.populate(~back,~(orbit(~f,~front)),n,c,xs),
    W.rows(~W.Look,~(W.read(~f)),~front,~back,W.On{c,d,W.At{b,i,ks}},n,xs)):
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +s: W.Setup<W.Look> = W.On{c,d,W.At{b,i,ks}}
      step(b,i,ks,d,R.has(x,tail),K.count(~back,c,x),K.populate(~back,~(orbit(~f,~front)),n,c,tail),
        orbit(~f,~front,n,x),W.group(~W.Look,~(W.read(~f)),~front,s,x,n),W.rows(~W.Look,~(W.read(~f)),~front,~back,s,n,tail),
        linear(~f,~front,b,i,ks,c,d,x,n),evaluate(~f,~front,~back,b,i,ks,d,c,n,tail))

def use(+b: Bool,+i: Nat,+ks: J.Steps,+d: Nat,+q: K.Build,+z: Nat,
        h: {K.formed(q) == True{} : Bool},proof: Meaning(b,i,ks,d,q,z)) ->
  {T.value(b,i,ks,F.sum(d,K.take(q,h))) == z : Nat}:
  match q:
    case K.NoTable{}: M.impossible({T.value(b,i,ks,F.sum(d,K.take(K.NoTable{},h))) == z : Nat},h)
    case K.Counted{+xs}:
      %proof : {T.value(b,i,ks,F.sum(d,xs)) == _ : Nat}
      H.fold(d,xs,b,i,ks)

def check(~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,
          +c: K.Cut,+d: Nat,+ts: R.Labels) -> Bool:
  match c:
    case K.At{+r,+xs}:
      Nat.is_le(1n,d) && (W.charts(~front,~back,xs,ts,r) && K.covered(~back,~shift,K.At{r,xs},d,ts))

def unfold(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,
           +c: K.Cut,+d: Nat,+ts: R.Labels,+b: Bool,+i: Nat,+ks: J.Steps,
           h: {check(~front,~back,~shift,c,d,ts) == True{} : Bool},
           ok: {K.formed(build(~f,~front,~back,c)) == True{} : Bool}) ->
  {T.value(b,i,ks,F.sum(d,K.take(build(~f,~front,~back,c),ok))) ==
    Nat.mul(d,W.total(~f,W.At{b,i,ks},ts)) : Nat}:
  match c:
    case K.At{+r,+xs}:
      +v: W.Look = W.At{b,i,ks}
      +a: K.Cut = K.At{r,xs}
      +s: W.Setup<W.Look> = W.On{a,d,v}
      +l = W.rows(~W.Look,~(W.read(~f)),~front,~back,s,r,xs)
      +m = W.cols(~W.Look,~(W.read(~f)),~back,s,r,xs,ts)
      +z = Nat.mul(d,W.total(~f,v,ts))
      +p = W.charts(~front,~back,xs,ts,r)
      +q = K.covered(~back,~shift,a,d,ts)
      %Equal.sym(Nat,T.value(b,i,ks,F.sum(d,K.take(build(~f,~front,~back,a),ok))),l,
        use(b,i,ks,d,build(~f,~front,~back,a),l,ok,evaluate(~f,~front,~back,b,i,ks,d,a,r,xs))) : {_ == z : Nat}
      U.both(Nat.is_le(1n,d),p && q,h,{l == z : Nat},pos => pair =>
        U.both(p,q,pair,{l == z : Nat},order => cover =>
          %W.normalize(~W.Look,~(W.read(~f)),~back,~shift,v,r,xs,d,ts,cover) : {l == _ : Nat}
          W.transpose(~W.Look,~(W.read(~f)),~front,~back,a,d,v,r,xs,ts,order)))
