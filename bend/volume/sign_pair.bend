import Base
import ../adder/binary.bend as B
import ../adder/symmetry.bend as A
import ./branch_sum.bend as S
import ./jet_chain.bend as J
import ./matrix_linear.bend as L
import ./sign_orbit.bend as C
import ./signed_sum.bend as D

def neg(x: C.Atom) -> C.Atom:
  match x:
    case C.Diff{p,n}: C.Diff{n,p}

def opposite(xs: S.Vector) -> S.Vector:
  match xs:
    case Nil{}: []
    case x <> tail: neg(x) <> opposite(tail)

def reverse(rows: J.Matrix) -> J.Matrix:
  match rows:
    case Nil{}: []
    case r <> tail: opposite(r) <> reverse(tail)

def invert(s: J.Step) -> J.Step:
  match s:
    case J.Jet{k,m}: J.Jet{k,reverse(m)}

def back(+x: C.Atom) -> {neg(neg(x)) == x : C.Atom}:
  match x:
    case C.Diff{_,_}: {==}

def sum(+x: C.Atom,+y: C.Atom) -> {D.plus(neg(x),neg(y)) == neg(D.plus(x,y)) : C.Atom}:
  match x y:
    case C.Diff{_,_} C.Diff{_,_}: {==}

def left(+x: C.Atom,+y: C.Atom) -> {J.mul(neg(x),y) == neg(J.mul(x,y)) : C.Atom}:
  match x y:
    case C.Diff{+p,+n} C.Diff{+a,+b}:
      +t = J.mul(neg(C.Diff{p,n}),C.Diff{a,b})
      %A.add(B.mul(n,a),B.mul(p,b)) : {t == C.Diff{_,B.add(B.mul(p,a),B.mul(n,b))} : C.Atom}
      %A.add(B.mul(n,b),B.mul(p,a)) : {t == C.Diff{B.add(B.mul(n,a),B.mul(p,b)),_} : C.Atom}
      {==}

def right(+x: C.Atom,+y: C.Atom) -> {J.mul(x,neg(y)) == neg(J.mul(x,y)) : C.Atom}:
  match x y:
    case C.Diff{_,_} C.Diff{_,_}: {==}

# Each coordinate of the pure tensor is unchanged under the joint
# action, before summing along the intermediate dimension.
def tensor(+x: C.Atom,+y: C.Atom) -> {J.mul(neg(x),neg(y)) == J.mul(x,y) : C.Atom}:
  %back(J.mul(x,y)) : {J.mul(neg(x),neg(y)) == _ : C.Atom}
  %right(x,y) : {J.mul(neg(x),neg(y)) == neg(_) : C.Atom}
  left(x,neg(y))

def row(+r: S.Vector,+v: S.Vector) -> {J.dot(opposite(r),v) == neg(J.dot(r,v)) : C.Atom}:
  match r v:
    case Nil{} _: {==}
    case _ <> _ Nil{}: {==}
    case +a <> +xs +b <> +ys:
      +l = D.plus(J.mul(neg(a),b),J.dot(opposite(xs),ys))
      %sum(J.mul(a,b),J.dot(xs,ys)) : {l == _ : C.Atom}
      %left(a,b) : {l == D.plus(_,neg(J.dot(xs,ys))) : C.Atom}
      %row(xs,ys) : {l == D.plus(J.mul(neg(a),b),_) : C.Atom}
      {==}

def cancel(+r: S.Vector,+v: S.Vector) -> {J.dot(opposite(r),opposite(v)) == J.dot(r,v) : C.Atom}:
  match r v:
    case Nil{} _: {==}
    case _ <> _ Nil{}: {==}
    case +a <> +xs +b <> +ys:
      +l = D.plus(J.mul(neg(a),neg(b)),J.dot(opposite(xs),opposite(ys)))
      %tensor(a,b) : {l == D.plus(_,J.dot(xs,ys)) : C.Atom}
      %cancel(xs,ys) : {l == D.plus(J.mul(neg(a),neg(b)),_) : C.Atom}
      {==}

def into(+m: J.Matrix,+v: S.Vector) -> {J.apply(reverse(m),v) == opposite(J.apply(m,v)) : S.Vector}:
  match m:
    case Nil{}: {==}
    case +r <> +xs:
      +l = J.apply(reverse(r <> xs),v)
      %row(r,v) : {l == _ <> opposite(J.apply(xs,v)) : S.Vector}
      %into(xs,v) : {l == J.dot(opposite(r),v) <> _ : S.Vector}
      {==}

def out(+m: J.Matrix,+v: S.Vector) -> {J.apply(reverse(m),opposite(v)) == J.apply(m,v) : S.Vector}:
  match m:
    case Nil{}: {==}
    case +r <> +xs:
      +l = J.apply(reverse(r <> xs),opposite(v))
      %cancel(r,v) : {l == _ <> J.apply(xs,v) : S.Vector}
      %out(xs,v) : {l == J.dot(opposite(r),opposite(v)) <> _ : S.Vector}
      {==}

def mix(+x: S.Vector,+y: S.Vector) ->
  {L.mix(L.Sum{},opposite(x),opposite(y)) == opposite(L.mix(L.Sum{},x,y)) : S.Vector}:
  match x y:
    case Nil{} Nil{}: {==}
    case Nil{} +a <> +tail:
      +l = L.mix(L.Sum{},[],opposite(a <> tail))
      +z = C.num(0n,0n)
      %sum(z,a) : {l == _ <> opposite(L.mix(L.Sum{},[],tail)) : S.Vector}
      %mix([],tail) : {l == D.plus(z,neg(a)) <> _ : S.Vector}
      {==}
    case +a <> +tail Nil{}:
      +l = L.mix(L.Sum{},opposite(a <> tail),[])
      +z = C.num(0n,0n)
      %sum(a,z) : {l == _ <> opposite(L.mix(L.Sum{},tail,[])) : S.Vector}
      %mix(tail,[]) : {l == D.plus(neg(a),z) <> _ : S.Vector}
      {==}
    case +a <> +xs +b <> +ys:
      +l = L.mix(L.Sum{},opposite(a <> xs),opposite(b <> ys))
      %sum(a,b) : {l == _ <> opposite(L.mix(L.Sum{},xs,ys)) : S.Vector}
      %mix(xs,ys) : {l == D.plus(neg(a),neg(b)) <> _ : S.Vector}
      {==}

def opposite_dot(+r: S.Vector,+v: S.Vector) -> {J.dot(r,opposite(v)) == neg(J.dot(r,v)) : C.Atom}:
  match r v:
    case Nil{} _: {==}
    case _ <> _ Nil{}: {==}
    case +a <> +xs +b <> +ys:
      +l = D.plus(J.mul(a,neg(b)),J.dot(xs,opposite(ys)))
      %sum(J.mul(a,b),J.dot(xs,ys)) : {l == _ : C.Atom}
      %right(a,b) : {l == D.plus(_,neg(J.dot(xs,ys))) : C.Atom}
      %opposite_dot(xs,ys) : {l == D.plus(J.mul(a,neg(b)),_) : C.Atom}
      {==}

def apply(+m: J.Matrix,+v: S.Vector) -> {J.apply(m,opposite(v)) == opposite(J.apply(m,v)) : S.Vector}:
  match m:
    case Nil{}: {==}
    case +r <> +xs:
      +l = J.apply(r <> xs,opposite(v))
      %opposite_dot(r,v) : {l == _ <> opposite(J.apply(xs,v)) : S.Vector}
      %apply(xs,v) : {l == J.dot(r,opposite(v)) <> _ : S.Vector}
      {==}

def run(+ks: J.Steps,+v: S.Vector) -> {J.run(ks,opposite(v)) == opposite(J.run(ks,v)) : S.Vector}:
  match ks:
    case Nil{}: {==}
    case J.Jet{_,+m} <> +tail:
      +u = J.apply(m,v)
      %Equal.sym(S.Vector,J.apply(m,opposite(v)),opposite(u),apply(m,v)) :
        {J.run(tail,_) == opposite(J.run(tail,u)) : S.Vector}
      run(tail,u)

def read(+v: S.Vector,+i: Nat) ->
  {L.rail(False{},S.at(opposite(v),i)) == L.rail(True{},S.at(v,i)) : Nat}:
  match v i:
    case Nil{} _: {==}
    case C.Diff{_,_} <> _ 0n: {==}
    case _ <> +tail 1n+j: read(tail,j)
