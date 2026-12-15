import Base
import ./branch_sum.bend as S
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./lattice.bend as V
import ./matrix_linear.bend as L
import ./rail_balance.bend as D
import ./sign_orbit.bend as C
import ./sign_pair.bend as P
import ../adder/monotone.bend as M

# Equality of signed coordinates allows a common offset on the
# two binary components of any entry. Compare x+(-y) with y+(-x).
def cross(x: S.Vector,y: S.Vector) -> S.Vector: L.mix(L.Sum{},x,P.opposite(y))
def agree(+x: S.Vector,+y: S.Vector) -> Type: {L.view(cross(x,y)) == L.view(cross(y,x)) : S.Vector}
def equal(+x: C.Atom,+y: C.Atom) -> Bool:
  Nat.is_eq(L.rail(False{},x),L.rail(False{},y)) && Nat.is_eq(L.rail(True{},x),L.rail(True{},y))
def same(x: S.Vector,y: S.Vector) -> Bool:
  match x y:
    case Nil{} Nil{}: True{}
    case a <> xs b <> ys: equal(a,b) && same(xs,ys)
    case _ _: False{}

def check(+x: S.Vector,+y: S.Vector) -> Bool: same(cross(x,y),cross(y,x))

def atom(+x: C.Atom,+y: C.Atom,h: {equal(x,y) == True{} : Bool}) ->
  {L.clean(x) == L.clean(y) : C.Atom}:
  +p = L.rail(False{},x)
  +q = L.rail(False{},y)
  +r = L.rail(True{},x)
  +s = L.rail(True{},y)
  U.both(Nat.is_eq(p,q),Nat.is_eq(r,s),h,{L.clean(x) == L.clean(y) : C.Atom},l => m =>
    L.tidy(x,y,V.equal(p,q,l),V.equal(r,s,m)))

def certify(+x: S.Vector,+y: S.Vector,h: {same(x,y) == True{} : Bool}) ->
  {L.view(x) == L.view(y) : S.Vector}:
  match x y:
    case Nil{} Nil{}: {==}
    case Nil{} +a <> +xs: M.impossible({[] == L.view(a <> xs) : S.Vector},h)
    case +a <> +xs Nil{}: M.impossible({L.view(a <> xs) == [] : S.Vector},h)
    case +a <> +xs +b <> +ys:
      +l = L.view(a <> xs)
      U.both(equal(a,b),same(xs,ys),h,{l == L.view(b <> ys) : S.Vector},one => more =>
        %atom(a,b,one) : {l == _ <> L.view(ys) : S.Vector}
        %certify(xs,ys,more) : {l == L.clean(a) <> _ : S.Vector}
        {==})

def read(b: Bool,i: Nat,ks: J.Steps,x: S.Vector) -> Nat: L.rail(b,S.at(J.run(ks,x),i))

def sum(+i: Nat,+ks: J.Steps,+x: S.Vector,+y: S.Vector) ->
  {read(False{},i,ks,cross(x,y)) == Nat.add(read(False{},i,ks,x),read(True{},i,ks,y)) : Nat}:
  +l = read(False{},i,ks,cross(x,y))
  +p = read(False{},i,ks,x)
  %P.read(J.run(ks,y),i) : {l == Nat.add(p,_) : Nat}
  %P.run(ks,y) : {l == Nat.add(p,L.rail(False{},S.at(_,i))) : Nat}
  L.image(L.Sum{},False{},i,ks,x,P.opposite(y))

def test(+i: Nat,+ks: J.Steps,+x: S.Vector,+y: S.Vector,h: agree(x,y)) ->
  D.Same(read(False{},i,ks,x),read(True{},i,ks,x),read(False{},i,ks,y),read(True{},i,ks,y)):
  +u = cross(x,y)
  +v = cross(y,x)
  +p = J.run(ks,u)
  +q = J.run(ks,v)
  %sum(i,ks,x,y) : {_ == Nat.add(read(False{},i,ks,y),read(True{},i,ks,x)) : Nat}
  %sum(i,ks,y,x) : {read(False{},i,ks,u) == _ : Nat}
  %L.at(False{},p,i) : {_ == read(False{},i,ks,v) : Nat}
  %L.at(False{},q,i) : {L.rail(False{},S.at(L.view(p),i)) == _ : Nat}
  %L.run_eq(ks,u,v,h) : {L.rail(False{},S.at(L.view(p),i)) == L.rail(False{},S.at(_,i)) : Nat}
  {==}
