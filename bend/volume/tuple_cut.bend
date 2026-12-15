import Base
import ../adder/binary.bend as B
import ./branch_sum.bend as S
import ./combine.bend as C
import ./cut.bend as K
import ./inverses.bend as U
import ./reindex.bend as R
import ./tuple.bend as V
import ./unfold.bend as G
import ./unfold_table.bend as W

def group(~f: R.Labels -> S.Vector,~front: Nat -> Nat -> Nat,+v: V.Test,+ps: C.Points,+ys: R.Labels,
          +c: K.Cut,+d: Nat,+x: Nat,+n: Nat) ->
  {G.sum_over(~V.Context,~(V.term(~f)),V.With{v,ps,ys},C.images(~front,x,n)) ==
    G.group(~V.Context,~(V.term(~f)),~front,G.On{c,d,V.With{v,ps,ys}},x,n) : Nat}:
  match n:
    case 0n: {==}
    case 1n++j:
      +a: V.Context = V.With{v,ps,ys}
      +l = G.sum_over(~V.Context,~(V.term(~f)),a,C.images(~front,x,1n+j))
      %group(~f,~front,v,ps,ys,c,d,x,j) : {l == Nat.add(V.term(~f,a,front(j,x)),_) : Nat}
      {==}

def charge(~f: R.Labels -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
           +v: V.Test,+ps: C.Points,+ys: R.Labels,+c: K.Cut,+d: Nat,+r: Nat,+xs: R.Labels) ->
  {V.charge(~f,v,d,[],C.points(~front,~back,c,r,xs),ps,ys) ==
    G.rows(~V.Context,~(V.term(~f)),~front,~back,G.On{c,d,V.With{v,ps,ys}},r,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +a: V.Context = V.With{v,ps,ys}
      +l = V.charge(~f,v,d,[],C.points(~front,~back,c,r,x <> tail),ps,ys)
      +m = K.count(~back,c,x)
      +w = B.value(K.weight(d,m))
      +ts = C.images(~front,x,r)
      +p = V.charge(~f,v,d,[],C.points(~front,~back,c,r,tail),ps,ys)
      +s: G.Setup<V.Context> = G.On{c,d,a}
      %charge(~f,~front,~back,v,ps,ys,c,d,r,tail) :
        {l == Nat.add(Nat.mul(w,G.group(~V.Context,~(V.term(~f)),~front,s,x,r)),_) : Nat}
      %group(~f,~front,v,ps,ys,c,d,x,r) : {l == Nat.add(Nat.mul(w,_),p) : Nat}
      %V.linear(~f,v,x,m,ts,ps,ys) : {l == Nat.add(Nat.mul(w,_),p) : Nat}
      {==}

def checked(~f: R.Labels -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,
        +r: Nat,+xs: R.Labels,+d: Nat,+ts: R.Labels,+v: V.Test,+ps: C.Points,+ys: R.Labels,
        h: {W.check(~front,~back,~shift,K.At{r,xs},d,ts) == True{} : Bool}) ->
  V.Law(~f,d,C.points(~front,~back,K.At{r,xs},r,xs),ts,v,ps,ys):
  +c: K.Cut = K.At{r,xs}
  +a: V.Context = V.With{v,ps,ys}
  +s: G.Setup<V.Context> = G.On{c,d,a}
  +l = G.rows(~V.Context,~(V.term(~f)),~front,~back,s,r,xs)
  +p = G.charts(~front,~back,xs,ts,r)
  +q = K.covered(~back,~shift,c,d,ts)
  +z = Nat.mul(d,G.sum_over(~V.Context,~(V.term(~f)),a,ts))
  %Equal.sym(Nat,V.read(~f,v,V.box(ts) <> ps,ys),G.sum_over(~V.Context,~(V.term(~f)),a,ts),
    V.linear(~f,v,0n,0n,ts,ps,ys)) :
    {V.charge(~f,v,d,[],C.points(~front,~back,c,r,xs),ps,ys) == Nat.mul(d,_) : Nat}
  %Equal.sym(Nat,V.charge(~f,v,d,[],C.points(~front,~back,c,r,xs),ps,ys),l,
    charge(~f,~front,~back,v,ps,ys,c,d,r,xs)) : {_ == z : Nat}
  U.both(Nat.is_le(1n,d),p && q,h,{l == z : Nat},pos => pair =>
    U.both(p,q,pair,{l == z : Nat},charts => cover =>
      %G.normalize(~V.Context,~(V.term(~f)),~back,~shift,a,r,xs,d,ts,cover) : {l == _ : Nat}
      G.transpose(~V.Context,~(V.term(~f)),~front,~back,c,d,a,r,xs,ts,charts)))
