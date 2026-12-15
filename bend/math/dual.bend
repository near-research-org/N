import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./affine_character.bend as A
import ./character.bend as H
import ./character_basis.bend as D
import ./cyclic.bend as C
import ./cyclic_pair.bend as R
import ./fourier.bend as F
import ./pairing.bend as V
import ./products.bend as U
import ./weyl.bend as W
import ./weyl_loop.bend as L
import ./word_log.bend as J

# Pointwise product. Probe j on a difference x-y with local
# weights w by using a Weyl modulation at frequency w*j.
def times(xs: V.Vec,ys: V.Vec) -> V.Vec:
  match xs ys:
    case x <> u y <> v: Nat.mul(x,y) <> times(u,v)
    case _ _: []
def delta(p: B.Bits,x: V.Vec,y: V.Vec) -> V.Vec: V.plus(x,L.inverse(p,y))
def steps(+p: B.Bits,w: V.Vec,x: V.Vec,y: V.Vec) -> V.Vec:
  R.reduce(p,times(w,delta(p,x,y)))
def move(w: V.Vec,j: V.Vec) -> W.Move: L.frequency(times(w,j))

def contract(+w: V.Vec,+j: V.Vec,+x: V.Vec) ->
  {V.dot(times(w,j),x) == V.dot(w,times(j,x)) : Nat}:
  match w j x:
    case Nil{} _ _: {==}
    case _ <> _ Nil{} _: {==}
    case _ <> _ _ <> _ Nil{}: {==}
    case +a <> +u +b <> +v +c <> +s:
      +l = V.dot(times(a <> u,b <> v),c <> s)
      %U.assoc(a,b,c) : {l == Nat.add(_,V.dot(u,times(v,s))) : Nat}
      %contract(u,v,s) : {l == Nat.add(Nat.mul(Nat.mul(a,b),c),_) : Nat}
      {==}

def swap(+w: V.Vec,+j: V.Vec,+x: V.Vec) ->
  {V.dot(times(w,j),x) == V.dot(j,times(w,x)) : Nat}:
  match w j x:
    case Nil{} +v _: Equal.sym(Nat,V.dot(v,[]),0n,V.zero(v))
    case _ <> _ Nil{} _: {==}
    case _ <> _ +v Nil{}: Equal.sym(Nat,V.dot(v,[]),0n,V.zero(v))
    case +a <> +u +b <> +v +c <> +s:
      +l = V.dot(times(a <> u,b <> v),c <> s)
      %U.assoc(b,a,c) : {l == Nat.add(_,V.dot(v,times(u,s))) : Nat}
      %U.flip(a,b) : {l == Nat.add(Nat.mul(_,c),V.dot(v,times(u,s))) : Nat}
      %swap(u,v,s) : {l == Nat.add(Nat.mul(Nat.mul(a,b),c),_) : Nat}
      {==}

def probe(+p: B.Bits,+w: V.Vec,+j: V.Vec,+x: V.Vec,+y: V.Vec,+a: Nat) ->
  {W.act(p,move(w,j),W.At{delta(p,x,y),a}) ==
   W.At{R.reduce(p,delta(p,x,y)),C.red(p,Nat.add(a,V.dot(steps(p,w,x,y),j)))} : W.State}:
  +d = delta(p,x,y)
  +k = steps(p,w,x,y)
  +l = W.act(p,move(w,j),W.At{d,a})
  %V.symmetric(j,k) : {l == W.At{R.reduce(p,d),C.red(p,Nat.add(a,_))} : W.State}
  %P.comm(V.dot(j,k),a) : {l == W.At{R.reduce(p,d),C.red(p,_)} : W.State}
  Equal.cong(Nat,W.State,t => W.At{R.reduce(p,d),t},C.red(p,Nat.add(V.dot(times(w,j),d),a)),
    C.red(p,Nat.add(V.dot(j,k),a)),R.add(p,V.dot(times(w,j),d),a,V.dot(j,k),a,
      %Equal.sym(Nat,V.dot(times(w,j),d),V.dot(j,times(w,d)),swap(w,j,d)) : {C.red(p,_) == C.red(p,V.dot(j,k)) : Nat}
      Equal.sym(Nat,C.red(p,V.dot(j,k)),C.red(p,V.dot(j,times(w,d))),R.dot(p,j,times(w,d))),{==}))

# Realise any additive residue exponent on coordinate products
# with the same Weyl move. No linearity assumption over the ring.
def realise(~f: @+x:V.Vec -> Nat,~p: B.Bits,
    ~additive: @+x:V.Vec -> @+y:V.Vec -> {C.red(p,f(V.plus(x,y))) == C.red(p,Nat.add(f(x),f(y))) : Nat},
    +j: V.Vec,+x: V.Vec,+a: Nat) ->
  {W.act(p,move(D.weights(~f,p,L.width(times(j,x)),0n),j),W.At{x,a}) ==
   W.At{R.reduce(p,x),C.red(p,Nat.add(f(times(j,x)),a))} : W.State}:
  +v = times(j,x)
  +w = D.weights(~f,p,L.width(v),0n)
  %Equal.sym(Nat,V.dot(times(w,j),x),V.dot(w,v),contract(w,j,x)) : {W.At{R.reduce(p,x),C.red(p,Nat.add(_,a))} == W.At{R.reduce(p,x),C.red(p,Nat.add(f(v),a))} : W.State}
  Equal.cong(Nat,W.State,t => W.At{R.reduce(p,x),t},C.red(p,Nat.add(V.dot(w,v),a)),
    C.red(p,Nat.add(f(v),a)),R.add(p,V.dot(w,v),a,f(v),a,
      Equal.sym(Nat,C.red(p,f(v)),C.red(p,V.dot(w,v)),D.expand(~f,~p,~additive,v)),{==}))

# Translation by d preserves the equality indicator of residues.
def shift(+p: B.Bits,+d: Nat,+x: Nat,+y: Nat) ->
  M.Le(H.hit(C.red(p,x),C.red(p,y)),H.hit(C.red(p,Nat.add(d,x)),C.red(p,Nat.add(d,y)))):
  +a = C.red(p,x)
  +b = C.red(p,y)
  %C.add_right(p,d,x) : M.Le(H.hit(a,b),H.hit(_,C.red(p,Nat.add(d,y))))
  %C.add_right(p,d,y) : M.Le(H.hit(a,b),H.hit(C.red(p,Nat.add(d,a)),_))
  %P.zero(a) : M.Le(H.hit(a,b),H.hit(C.red(p,Nat.add(d,_)),C.red(p,Nat.add(d,b))))
  %P.zero(b) : M.Le(H.hit(a,b),H.hit(C.red(p,Nat.add(d,Nat.add(a,0n))),C.red(p,Nat.add(d,_))))
  A.push(p,1n,a,b,d)

def diff(+p: B.Bits,x: Nat,+y: Nat) -> Nat: Nat.add(x,Nat.mul(B.value(p),y))
def subtract(+p: B.Bits,+x: Nat,+y: Nat) ->
  {H.hit(C.red(p,diff(p,x,y)),0n) == H.hit(C.red(p,x),C.red(p,y)) : Nat}:
  +v = Nat.mul(B.value(p),y)
  +d = diff(p,x,y)
  +e = C.red(p,d)
  +s = H.hit(C.red(p,x),C.red(p,y))
  +z = C.small(p,0n,M.zero(B.value(p)))
  J.both(H.hit(e,0n),s,
    %L.shift(p,y,x) : M.Le(H.hit(e,0n),H.hit(_,C.red(p,y)))
    %P.zero(y) : M.Le(H.hit(e,0n),H.hit(C.red(p,Nat.add(Nat.add(y,v),x)),C.red(p,_)))
    %Equal.sym(Nat,Nat.add(Nat.add(y,v),x),Nat.add(y,Nat.add(v,x)),P.assoc(y,v,x)) :
      M.Le(H.hit(e,0n),H.hit(C.red(p,_),C.red(p,Nat.add(y,0n))))
    %P.comm(x,v) : M.Le(H.hit(e,0n),H.hit(C.red(p,Nat.add(y,_)),C.red(p,Nat.add(y,0n))))
    %z : M.Le(H.hit(e,_),H.hit(C.red(p,Nat.add(y,d)),C.red(p,Nat.add(y,0n))))
    shift(p,y,d,0n),
    %z : M.Le(s,H.hit(e,_))
    %L.shift(p,y,0n) : M.Le(s,H.hit(e,_))
    %Equal.sym(Nat,Nat.add(Nat.add(y,v),0n),Nat.add(y,v),P.zero(Nat.add(y,v))) : M.Le(s,H.hit(e,C.red(p,_)))
    %P.comm(v,y) : M.Le(s,H.hit(e,C.red(p,_)))
    %P.comm(v,x) : M.Le(s,H.hit(C.red(p,_),C.red(p,Nat.add(v,y))))
    shift(p,v,x,y))

def scalar(+p: B.Bits,+w: Nat,+x: Nat,+y: Nat,h: {F.unit(p,w) == True{} : Bool}) ->
  {H.hit(C.red(p,Nat.mul(w,diff(p,x,y))),0n) == H.hit(C.red(p,x),C.red(p,y)) : Nat}:
  +u = F.inv(p,w)
  +d = diff(p,x,y)
  +k = C.red(p,d)
  +l = H.hit(C.red(p,Nat.mul(w,d)),0n)
  %subtract(p,x,y) : {l == _ : Nat}
  %C.mul_right(p,w,d) : {H.hit(_,0n) == H.hit(k,0n) : Nat}
  %C.small(p,0n,M.zero(B.value(p))) : {H.hit(C.red(p,Nat.mul(w,k)),_) == H.hit(k,0n) : Nat}
  %U.zero(w) : {H.hit(C.red(p,Nat.mul(w,k)),C.red(p,_)) == H.hit(k,0n) : Nat}
  Equal.sym(Nat,H.hit(k,0n),H.hit(C.red(p,Nat.mul(w,k)),C.red(p,Nat.mul(w,0n))),
    A.preserve(p,u,w,k,0n,
      %U.flip(w,u) : {C.red(p,_) == 1n : Nat}
      F.valid(C.red(p,Nat.mul(w,u)),h),C.bound(p,d),M.zero(B.value(p))))

def fits(+p: B.Bits,w: V.Vec,x: V.Vec,y: V.Vec) -> Bool:
  match w x y:
    case Nil{} Nil{} Nil{}: True{}
    case a <> u _ <> v _ <> s: F.unit(p,a) && fits(p,u,v,s)
    case _ _ _: False{}
def same(+p: B.Bits,x: V.Vec,y: V.Vec) -> Bool:
  match x y:
    case Nil{} Nil{}: True{}
    case a <> u b <> v: F.one_at(H.hit(C.red(p,a),C.red(p,b))) && same(p,u,v)
    case _ _: False{}

def head(+k: Nat,+ks: V.Vec) ->
  {F.silent(k <> ks) == (F.one_at(H.hit(k,0n)) && F.silent(ks)) : Bool}:
  match k:
    case 0n: {==}
    case 1n+_: {==}

def Identifies(+p: B.Bits,+w: V.Vec,+x: V.Vec,+y: V.Vec) -> Type:
  ({F.silent(steps(p,w,x,y)) == same(p,x,y) : Bool} &
   {L.width(steps(p,w,x,y)) == L.width(w) : Nat})

def advance(+p: B.Bits,+a: Nat,+u: V.Vec,+b: Nat,+v: V.Vec,+c: Nat,+s: V.Vec,
            r: {F.unit(p,a) == True{} : Bool},z: Identifies(p,u,v,s)) ->
  Identifies(p,a <> u,b <> v,c <> s):
  (eq,n) = z
  +k = C.red(p,Nat.mul(a,diff(p,b,c)))
  +ks = steps(p,u,v,s)
  (%eq : {F.silent(k <> ks) == (F.one_at(H.hit(C.red(p,b),C.red(p,c))) && _) : Bool}
   %scalar(p,a,b,c,r) : {F.silent(k <> ks) == (F.one_at(_) && F.silent(ks)) : Bool}
   head(k,ks),
   Equal.cong(Nat,Nat,i => 1n+i,L.width(ks),L.width(u),n))

def identifies(+p: B.Bits,+w: V.Vec,+x: V.Vec,+y: V.Vec,h: {fits(p,w,x,y) == True{} : Bool}) ->
  Identifies(p,w,x,y):
  match w x y:
    case Nil{} Nil{} Nil{}: ({==},{==})
    case +a <> +u +b <> +v +c <> +s:
      F.both(F.unit(p,a),fits(p,u,v,s),h,Identifies(p,a <> u,b <> v,c <> s),
        r => t => advance(p,a,u,b,v,c,s,r,identifies(p,u,v,s,t)))
    case Nil{} Nil{} +c <> +w: M.impossible(Identifies(p,[],[],c <> w),h)
    case Nil{} +b <> +v +w: M.impossible(Identifies(p,[],b <> v,w),h)
    case +a <> +u Nil{} +w: M.impossible(Identifies(p,a <> u,[],w),h)
    case +a <> +u +b <> +v Nil{}: M.impossible(Identifies(p,a <> u,b <> v,[]),h)
