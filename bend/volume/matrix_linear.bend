import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./jet_chain.bend as J
import ./sign_orbit.bend as C
import ./signed_sum.bend as D

def rail(b: Bool,x: C.Atom) -> Nat:
  match b x:
    case False{} C.Diff{p,_}: B.value(p)
    case True{} C.Diff{_,n}: B.value(n)

def zero(+b: Bool) -> {rail(b,C.num(0n,0n)) == 0n : Nat}:
  match b:
    case False{}: {==}
    case True{}: {==}

def add(+b: Bool,+x: C.Atom,+y: C.Atom) ->
  {rail(b,D.plus(x,y)) == Nat.add(rail(b,x),rail(b,y)) : Nat}:
  match b x y:
    case False{} C.Diff{+p,_} C.Diff{+q,_}: P.add(p,q)
    case True{} C.Diff{_,+p} C.Diff{_,+q}: P.add(p,q)

def scale(+b: Bool,+w: B.Bits,+x: C.Atom) ->
  {rail(b,D.scale(w,x)) == Nat.mul(B.value(w),rail(b,x)) : Nat}:
  match b x:
    case False{} C.Diff{+p,_}: P.mul(w,p)
    case True{} C.Diff{_,+n}: P.mul(w,n)

def cross(+p: B.Bits,+q: B.Bits,+a: B.Bits,+b: B.Bits) ->
  {B.value(B.add(B.mul(p,a),B.mul(q,b))) ==
    Nat.add(Nat.mul(B.value(p),B.value(a)),Nat.mul(B.value(q),B.value(b))) : Nat}:
  +x = B.value(B.add(B.mul(p,a),B.mul(q,b)))
  %P.mul(p,a) : {x == Nat.add(_,Nat.mul(B.value(q),B.value(b))) : Nat}
  %P.mul(q,b) : {x == Nat.add(B.value(B.mul(p,a)),_) : Nat}
  P.add(B.mul(p,a),B.mul(q,b))

def mul(+b: Bool,+x: C.Atom,+v: C.Atom) ->
  {rail(b,J.mul(x,v)) == Nat.add(Nat.mul(rail(False{},x),rail(b,v)),
                                 Nat.mul(rail(True{},x),rail(Bool.not(b),v))) : Nat}:
  match b x v:
    case False{} C.Diff{+p,+q} C.Diff{+a,+d}: cross(p,q,a,d)
    case True{} C.Diff{+p,+q} C.Diff{+a,+d}: cross(p,q,d,a)


# Only the two binary lengths may differ after regrouping. Record
# both values separately, including any common positive offset.
def clean(+x: C.Atom) -> C.Atom: C.num(rail(False{},x),rail(True{},x))
def view(xs: S.Vector) -> S.Vector:
  match xs:
    case Nil{}: []
    case x <> tail: clean(x) <> view(tail)

def read(+b: Bool,+x: C.Atom) -> {rail(b,clean(x)) == rail(b,x) : Nat}:
  match b:
    case False{}: P.encode(rail(False{},x))
    case True{}: P.encode(rail(True{},x))

def tidy(+x: C.Atom,+y: C.Atom,
         h: {rail(False{},x) == rail(False{},y) : Nat},k: {rail(True{},x) == rail(True{},y) : Nat}) ->
  {clean(x) == clean(y) : C.Atom}:
  %h : {clean(x) == C.num(_,rail(True{},y)) : C.Atom}
  %k : {clean(x) == C.num(rail(False{},x),_) : C.Atom}
  {==}

def neutral(+b: Bool,+a: C.Atom,+x: C.Atom) ->
  {rail(b,J.mul(a,clean(x))) == rail(b,J.mul(a,x)) : Nat}:
  +r = rail(b,J.mul(a,x))
  +p = rail(False{},a)
  +q = rail(True{},a)
  +u = rail(b,clean(x))
  +v = rail(Bool.not(b),clean(x))
  %Equal.sym(Nat,rail(b,J.mul(a,clean(x))),Nat.add(Nat.mul(p,u),Nat.mul(q,v)),mul(b,a,clean(x))) :
    {_ == r : Nat}
  %Equal.sym(Nat,u,rail(b,x),read(b,x)) : {Nat.add(Nat.mul(p,_),Nat.mul(q,v)) == r : Nat}
  %Equal.sym(Nat,v,rail(Bool.not(b),x),read(Bool.not(b),x)) :
    {Nat.add(Nat.mul(p,rail(b,x)),Nat.mul(q,_)) == r : Nat}
  Equal.sym(Nat,r,Nat.add(Nat.mul(p,rail(b,x)),Nat.mul(q,rail(Bool.not(b),x))),mul(b,a,x))

def unchanged(+b: Bool,+row: S.Vector,+xs: S.Vector) ->
  {rail(b,J.dot(row,view(xs))) == rail(b,J.dot(row,xs)) : Nat}:
  match row xs:
    case +a <> +r +x <> +v:
      +m = J.mul(a,x)
      +u = J.mul(a,clean(x))
      +w = J.dot(r,v)
      +y = J.dot(r,view(v))
      +z = rail(b,D.plus(u,y))
      %Equal.sym(Nat,rail(b,D.plus(m,w)),Nat.add(rail(b,m),rail(b,w)),add(b,m,w)) : {z == _ : Nat}
      %neutral(b,a,x) : {z == Nat.add(_,rail(b,w)) : Nat}
      %unchanged(b,r,v) : {z == Nat.add(rail(b,u),_) : Nat}
      add(b,u,y)
    case Nil{} _: {==}
    case _ Nil{}: {==}

def stable(+m: J.Matrix,+v: S.Vector) -> {view(J.apply(m,view(v))) == view(J.apply(m,v)) : S.Vector}:
  match m:
    case Nil{}: {==}
    case +r <> +tail:
      +x = J.dot(r,view(v))
      +y = J.dot(r,v)
      +t = view(J.apply(tail,view(v)))
      %tidy(x,y,unchanged(False{},r,v),unchanged(True{},r,v)) :
        {clean(x) <> t == _ <> view(J.apply(tail,v)) : S.Vector}
      %stable(tail,v) : {clean(x) <> t == clean(x) <> _ : S.Vector}
      {==}

def apply_eq(+m: J.Matrix,+v: S.Vector,+w: S.Vector,h: {view(v) == view(w) : S.Vector}) ->
  {view(J.apply(m,v)) == view(J.apply(m,w)) : S.Vector}:
  %stable(m,v) : {_ == view(J.apply(m,w)) : S.Vector}
  %stable(m,w) : {view(J.apply(m,view(v))) == _ : S.Vector}
  %h : {view(J.apply(m,view(v))) == view(J.apply(m,_)) : S.Vector}
  {==}

def run_eq(+ks: J.Steps,+v: S.Vector,+w: S.Vector,h: {view(v) == view(w) : S.Vector}) ->
  {view(J.run(ks,v)) == view(J.run(ks,w)) : S.Vector}:
  match ks:
    case Nil{}: h
    case J.Jet{_,+m} <> +tail: run_eq(tail,J.apply(m,v),J.apply(m,w),apply_eq(m,v,w,h))

type Op is Data:
  Sum{}
  Scale{w: B.Bits}

def act(f: Op,a: Nat,b: Nat) -> Nat:
  match f:
    case Sum{}: Nat.add(a,b)
    case Scale{w}: Nat.mul(B.value(w),a)

def pair(f: Op,x: C.Atom,y: C.Atom) -> C.Atom:
  match f:
    case Sum{}: D.plus(x,y)
    case Scale{w}: D.scale(w,x)

def basis(+f: Op,+b: Bool,+x: C.Atom,+y: C.Atom) ->
  {rail(b,pair(f,x,y)) == act(f,rail(b,x),rail(b,y)) : Nat}:
  match f:
    case Sum{}: add(b,x,y)
    case Scale{+w}: scale(b,w,x)

def linear(+f: Op,+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(act(f,a,b),act(f,c,d)) == act(f,Nat.add(a,c),Nat.add(b,d)) : Nat}:
  match f:
    case Sum{}: P.interchange(a,b,c,d)
    case Scale{+w}:
      Equal.sym(Nat,Nat.mul(B.value(w),Nat.add(a,c)),Nat.add(Nat.mul(B.value(w),a),Nat.mul(B.value(w),c)),
        P.add_right(B.value(w),a,c))

def factor(+f: Op,+k: Nat,+a: Nat,+b: Nat) ->
  {Nat.mul(k,act(f,a,b)) == act(f,Nat.mul(k,a),Nat.mul(k,b)) : Nat}:
  match f:
    case Sum{}: P.add_right(k,a,b)
    case Scale{+w}: A.swap(k,B.value(w),a)

def origin(+f: Op) -> {act(f,0n,0n) == 0n : Nat}:
  match f:
    case Sum{}: {==}
    case Scale{+w}: A.zero(B.value(w))

def first(v: S.Vector) -> C.Atom:
  match v:
    case Nil{}: C.num(0n,0n)
    case x <> _: x

def rest(v: S.Vector) -> S.Vector:
  match v:
    case Nil{}: []
    case _ <> xs: xs

def mix(+f: Op,x: S.Vector,y: S.Vector) -> S.Vector:
  match x y:
    case Nil{} Nil{}: []
    case Nil{} b <> ys: pair(f,C.num(0n,0n),b) <> mix(f,[],ys)
    case a <> xs Nil{}: pair(f,a,C.num(0n,0n)) <> mix(f,xs,[])
    case a <> xs b <> ys: pair(f,a,b) <> mix(f,xs,ys)

def blank(+f: Op,+b: Bool) ->
  {rail(b,C.num(0n,0n)) == act(f,rail(b,C.num(0n,0n)),rail(b,C.num(0n,0n))) : Nat}:
  %Equal.sym(Nat,rail(b,C.num(0n,0n)),0n,zero(b)) : {_ == act(f,_,_) : Nat}
  Equal.sym(Nat,act(f,0n,0n),0n,origin(f))

def front(+f: Op,+b: Bool,+x: S.Vector,+y: S.Vector) ->
  {rail(b,first(mix(f,x,y))) == act(f,rail(b,first(x)),rail(b,first(y))) : Nat}:
  match x y:
    case Nil{} Nil{}: blank(f,b)
    case Nil{} +a <> _: basis(f,b,C.num(0n,0n),a)
    case +a <> _ Nil{}: basis(f,b,a,C.num(0n,0n))
    case +a <> _ +c <> _: basis(f,b,a,c)

def back(+f: Op,+x: S.Vector,+y: S.Vector) ->
  {rest(mix(f,x,y)) == mix(f,rest(x),rest(y)) : S.Vector}:
  match x y:
    case Nil{} Nil{}: {==}
    case Nil{} _ <> _: {==}
    case _ <> _ Nil{}: {==}
    case _ <> _ _ <> _: {==}

def empty(+b: Bool,+r: S.Vector) -> {rail(b,J.dot(r,[])) == 0n : Nat}:
  match r:
    case Nil{}: zero(b)
    case _ <> _: zero(b)

def start(+b: Bool,+a: C.Atom,+r: S.Vector,+x: S.Vector) ->
  {rail(b,J.dot(a <> r,x)) == Nat.add(rail(b,J.mul(a,first(x))),rail(b,J.dot(r,rest(x)))) : Nat}:
  match x:
    case +t <> +v: add(b,J.mul(a,t),J.dot(r,v))
    case Nil{}:
      +z = C.num(0n,0n)
      +p = rail(False{},a)
      +q = rail(True{},a)
      +w = Nat.add(Nat.mul(p,rail(b,z)),Nat.mul(q,rail(Bool.not(b),z)))
      %Equal.sym(Nat,rail(b,J.dot(r,[])),0n,empty(b,r)) : {rail(b,z) == Nat.add(rail(b,J.mul(a,z)),_) : Nat}
      %Equal.sym(Nat,rail(b,J.mul(a,z)),w,mul(b,a,z)) : {rail(b,z) == Nat.add(_,0n) : Nat}
      %Equal.sym(Nat,rail(b,z),0n,zero(b)) : {_ == Nat.add(Nat.add(Nat.mul(p,_),Nat.mul(q,rail(Bool.not(b),z))),0n) : Nat}
      %Equal.sym(Nat,rail(Bool.not(b),z),0n,zero(Bool.not(b))) :
        {0n == Nat.add(Nat.add(Nat.mul(p,0n),Nat.mul(q,_)),0n) : Nat}
      %Equal.sym(Nat,Nat.mul(p,0n),0n,A.zero(p)) : {0n == Nat.add(Nat.add(_,Nat.mul(q,0n)),0n) : Nat}
      %Equal.sym(Nat,Nat.mul(q,0n),0n,A.zero(q)) : {0n == Nat.add(_,0n) : Nat}
      {==}

def merge(+f: Op,+x: Nat,+y: Nat,+z: Nat,+a: Nat,+b: Nat,+c: Nat,
          h: {x == act(f,y,z) : Nat},k: {a == act(f,b,c) : Nat}) ->
  {Nat.add(x,a) == act(f,Nat.add(y,b),Nat.add(z,c)) : Nat}:
  +t = act(f,Nat.add(y,b),Nat.add(z,c))
  %Equal.sym(Nat,x,act(f,y,z),h) : {Nat.add(_,a) == t : Nat}
  %Equal.sym(Nat,a,act(f,b,c),k) : {Nat.add(act(f,y,z),_) == t : Nat}
  linear(f,y,z,b,c)

def item(+f: Op,+b: Bool,+k: Nat,+x: S.Vector,+y: S.Vector) ->
  {Nat.mul(k,rail(b,first(mix(f,x,y)))) == act(f,Nat.mul(k,rail(b,first(x))),Nat.mul(k,rail(b,first(y)))) : Nat}:
  +p = rail(b,first(x))
  +q = rail(b,first(y))
  %Equal.sym(Nat,rail(b,first(mix(f,x,y))),act(f,p,q),front(f,b,x,y)) :
    {Nat.mul(k,_) == act(f,Nat.mul(k,p),Nat.mul(k,q)) : Nat}
  factor(f,k,p,q)

def product(+f: Op,+b: Bool,+a: C.Atom,+x: S.Vector,+y: S.Vector) ->
  {rail(b,J.mul(a,first(mix(f,x,y)))) == act(f,rail(b,J.mul(a,first(x))),rail(b,J.mul(a,first(y)))) : Nat}:
  +p = rail(False{},a)
  +q = rail(True{},a)
  +c = Bool.not(b)
  +u = first(x)
  +v = first(y)
  +z = first(mix(f,x,y))
  +l = rail(b,J.mul(a,z))
  +r = rail(b,J.mul(a,v))
  +m = Nat.add(Nat.mul(p,rail(b,u)),Nat.mul(q,rail(c,u)))
  +n = Nat.add(Nat.mul(p,rail(b,v)),Nat.mul(q,rail(c,v)))
  %Equal.sym(Nat,rail(b,J.mul(a,u)),m,mul(b,a,u)) : {l == act(f,_,r) : Nat}
  %Equal.sym(Nat,r,n,mul(b,a,v)) : {l == act(f,m,_) : Nat}
  %Equal.sym(Nat,l,Nat.add(Nat.mul(p,rail(b,z)),Nat.mul(q,rail(c,z))),mul(b,a,z)) : {_ == act(f,m,n) : Nat}
  merge(f,Nat.mul(p,rail(b,z)),Nat.mul(p,rail(b,u)),Nat.mul(p,rail(b,v)),
    Nat.mul(q,rail(c,z)),Nat.mul(q,rail(c,u)),Nat.mul(q,rail(c,v)),item(f,b,p,x,y),item(f,c,q,x,y))

def dot(+f: Op,+b: Bool,+row: S.Vector,+x: S.Vector,+y: S.Vector) ->
  {rail(b,J.dot(row,mix(f,x,y))) == act(f,rail(b,J.dot(row,x)),rail(b,J.dot(row,y))) : Nat}:
  match row:
    case Nil{}: blank(f,b)
    case +a <> +r:
      +z = mix(f,x,y)
      +l = rail(b,J.dot(a <> r,z))
      +u = rail(b,J.mul(a,first(x)))
      +v = rail(b,J.mul(a,first(y)))
      +w = rail(b,J.mul(a,first(z)))
      +i = rail(b,J.dot(r,rest(x)))
      +j = rail(b,J.dot(r,rest(y)))
      +k = rail(b,J.dot(r,rest(z)))
      +o = act(f,Nat.add(u,i),Nat.add(v,j))
      %Equal.sym(Nat,rail(b,J.dot(a <> r,x)),Nat.add(u,i),start(b,a,r,x)) :
        {l == act(f,_,rail(b,J.dot(a <> r,y))) : Nat}
      %Equal.sym(Nat,rail(b,J.dot(a <> r,y)),Nat.add(v,j),start(b,a,r,y)) : {l == act(f,Nat.add(u,i),_) : Nat}
      %Equal.sym(Nat,l,Nat.add(w,k),start(b,a,r,z)) : {_ == o : Nat}
      %Equal.sym(S.Vector,rest(z),mix(f,rest(x),rest(y)),back(f,x,y)) : {Nat.add(w,rail(b,J.dot(r,_))) == o : Nat}
      merge(f,w,u,v,rail(b,J.dot(r,mix(f,rest(x),rest(y)))),i,j,product(f,b,a,x,y),dot(f,b,r,rest(x),rest(y)))

def head(+f: Op,+b: Bool,+r: S.Vector,+x: S.Vector,+y: S.Vector) ->
  {rail(b,J.dot(r,mix(f,x,y))) == rail(b,pair(f,J.dot(r,x),J.dot(r,y))) : Nat}:
  +u = J.dot(r,x)
  +v = J.dot(r,y)
  %Equal.sym(Nat,rail(b,pair(f,u,v)),act(f,rail(b,u),rail(b,v)),basis(f,b,u,v)) :
    {rail(b,J.dot(r,mix(f,x,y))) == _ : Nat}
  dot(f,b,r,x,y)

def apply(+f: Op,+m: J.Matrix,+x: S.Vector,+y: S.Vector) ->
  {view(J.apply(m,mix(f,x,y))) == view(mix(f,J.apply(m,x),J.apply(m,y))) : S.Vector}:
  match m:
    case Nil{}: {==}
    case +r <> +t:
      +z = J.dot(r,mix(f,x,y))
      +w = pair(f,J.dot(r,x),J.dot(r,y))
      +v = view(J.apply(t,mix(f,x,y)))
      %tidy(z,w,head(f,False{},r,x,y),head(f,True{},r,x,y)) :
        {clean(z) <> v == _ <> view(mix(f,J.apply(t,x),J.apply(t,y))) : S.Vector}
      %apply(f,t,x,y) : {clean(z) <> v == clean(z) <> _ : S.Vector}
      {==}

def run(+f: Op,+ks: J.Steps,+x: S.Vector,+y: S.Vector) ->
  {view(J.run(ks,mix(f,x,y))) == view(mix(f,J.run(ks,x),J.run(ks,y))) : S.Vector}:
  match ks:
    case Nil{}: {==}
    case J.Jet{_,+m} <> +tail:
      +u = J.apply(m,x)
      +v = J.apply(m,y)
      +z = J.apply(m,mix(f,x,y))
      %run(f,tail,u,v) : {view(J.run(tail,z)) == _ : S.Vector}
      run_eq(tail,z,mix(f,u,v),apply(f,m,x,y))

def at(+b: Bool,+v: S.Vector,+i: Nat) ->
  {rail(b,S.at(view(v),i)) == rail(b,S.at(v,i)) : Nat}:
  match v i:
    case Nil{} _: {==}
    case +x <> _ 0n: read(b,x)
    case _ <> +t 1n+j: at(b,t,j)

def coord(+f: Op,+b: Bool,+x: S.Vector,+y: S.Vector,+i: Nat) ->
  {rail(b,S.at(mix(f,x,y),i)) == act(f,rail(b,S.at(x,i)),rail(b,S.at(y,i))) : Nat}:
  match x y i:
    case Nil{} Nil{} _: blank(f,b)
    case Nil{} +a <> _ 0n: basis(f,b,C.num(0n,0n),a)
    case +a <> _ Nil{} 0n: basis(f,b,a,C.num(0n,0n))
    case +a <> _ +c <> _ 0n: basis(f,b,a,c)
    case Nil{} _ <> +ys 1n+j: coord(f,b,[],ys,j)
    case _ <> +xs Nil{} 1n+j: coord(f,b,xs,[],j)
    case _ <> +xs _ <> +ys 1n+j: coord(f,b,xs,ys,j)

def image(+f: Op,+b: Bool,+i: Nat,+ks: J.Steps,+x: S.Vector,+y: S.Vector) ->
  {rail(b,S.at(J.run(ks,mix(f,x,y)),i)) ==
    act(f,rail(b,S.at(J.run(ks,x),i)),rail(b,S.at(J.run(ks,y),i))) : Nat}:
  +z = J.run(ks,mix(f,x,y))
  +u = J.run(ks,x)
  +v = J.run(ks,y)
  +t = act(f,rail(b,S.at(u,i)),rail(b,S.at(v,i)))
  %at(b,z,i) : {_ == t : Nat}
  %Equal.sym(S.Vector,view(z),view(mix(f,u,v)),run(f,ks,x,y)) : {rail(b,S.at(_,i)) == t : Nat}
  %Equal.sym(Nat,rail(b,S.at(view(mix(f,u,v)),i)),rail(b,S.at(mix(f,u,v),i)),at(b,mix(f,u,v),i)) :
    {_ == t : Nat}
  coord(f,b,u,v,i)
