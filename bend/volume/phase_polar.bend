import Base
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ../math/products.bend as A
import ../math/units.bend as U
import ./phase_distance.bend as D
import ./sign_orbit.bend as Z
import ./signed_sum.bend as S

def twice(+x: Nat) -> Nat: Nat.add(x,x)
def cross(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> Nat: twice(Nat.add(Nat.mul(a,c),Nat.mul(b,d)))
def sq(+a: Nat) -> Nat: Nat.mul(a,a)
def sum(+a: Nat,+b: Nat) -> Nat: Nat.add(sq(a),sq(b))
def gap(+a: Nat,+b: Nat) -> Nat: sq(S.distance(a,b))
def prod(+a: Nat,+b: Nat) -> Nat: twice(Nat.mul(a,b))

def inc(+a: Nat,+b: Nat) ->
  {Nat.mul(1n+a,1n+b) == Nat.add(1n+Nat.add(b,a),Nat.mul(a,b)) : Nat}:
  %Equal.sym(Nat,Nat.mul(a,1n+b),Nat.add(a,Nat.mul(a,b)),P.mul_succ(a,b)) :
    {1n+Nat.add(b,_) == Nat.add(1n+Nat.add(b,a),Nat.mul(a,b)) : Nat}
  Equal.sym(Nat,Nat.add(1n+Nat.add(b,a),Nat.mul(a,b)),1n+Nat.add(b,Nat.add(a,Nat.mul(a,b))),P.assoc(1n+b,a,Nat.mul(a,b)))

def combine(+a: Nat,+b: Nat) ->
  {Nat.add(1n+twice(a),1n+twice(b)) == twice(1n+Nat.add(b,a)) : Nat}:
  %P.comm(1n+twice(b),1n+twice(a)) : {_ == twice(1n+Nat.add(b,a)) : Nat}
  %Equal.sym(Nat,Nat.add(twice(b),1n+twice(a)),1n+Nat.add(twice(b),twice(a)),P.succ(twice(b),twice(a))) : {1n+_ == twice(1n+Nat.add(b,a)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(b,a),1n+Nat.add(b,a)),1n+twice(Nat.add(b,a)),P.succ(Nat.add(b,a),Nat.add(b,a))) : {2n+Nat.add(twice(b),twice(a)) == 1n+_ : Nat}
  Equal.cong(Nat,Nat,z => 2n+z,Nat.add(twice(b),twice(a)),twice(Nat.add(b,a)),P.interchange(b,b,a,a))

def grow(+a: Nat,+b: Nat) ->
  {sum(1n+a,1n+b) == Nat.add(twice(1n+Nat.add(b,a)),sum(a,b)) : Nat}:
  +l = sum(1n+a,1n+b)
  %combine(a,b) : {l == Nat.add(_,sum(a,b)) : Nat}
  %P.interchange(1n+twice(a),sq(a),1n+twice(b),sq(b)) : {l == _ : Nat}
  %inc(a,a) : {l == Nat.add(_,Nat.add(1n+twice(b),sq(b))) : Nat}
  %inc(b,b) : {l == Nat.add(sq(1n+a),_) : Nat}
  {==}

def balance(+a: Nat,+b: Nat) -> {Nat.add(gap(a,b),prod(a,b)) == sum(a,b) : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+k: P.zero(sq(1n+k))
    case 1n++k 0n:
      %Equal.sym(Nat,Nat.add(1n+k,0n),1n+k,P.zero(1n+k)) : {Nat.add(sq(_),prod(1n+k,0n)) == sum(1n+k,0n) : Nat}
      %Equal.sym(Nat,Nat.mul(1n+k,0n),0n,A.zero(1n+k)) : {Nat.add(sq(1n+k),twice(_)) == sum(1n+k,0n) : Nat}
      {==}
    case 1n++i 1n++j:
      +u: Nat = 1n+Nat.add(j,i)
      +l = Nat.add(gap(i,j),prod(1n+i,1n+j))
      %Equal.sym(Nat,sum(1n+i,1n+j),Nat.add(twice(u),sum(i,j)),grow(i,j)) : {l == _ : Nat}
      %balance(i,j) : {l == Nat.add(twice(u),_) : Nat}
      %P.swap(gap(i,j),twice(u),prod(i,j)) : {l == _ : Nat}
      %P.interchange(u,Nat.mul(i,j),u,Nat.mul(i,j)) : {l == Nat.add(gap(i,j),_) : Nat}
      %inc(i,j) : {l == Nat.add(gap(i,j),twice(_)) : Nat}
      {==}

def diagonal(+a: Nat,+b: Nat) ->
  {cross(a,b,a,b) == Nat.add(twice(gap(a,b)),cross(a,b,b,a)) : Nat}:
  %balance(a,b) : {twice(_) == Nat.add(twice(gap(a,b)),cross(a,b,b,a)) : Nat}
  %A.flip(a,b) : {twice(Nat.add(gap(a,b),prod(a,b))) == Nat.add(twice(gap(a,b)),twice(Nat.add(Nat.mul(a,b),_))) : Nat}
  P.interchange(gap(a,b),prod(a,b),gap(a,b),prod(a,b))

def times(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.mul(Nat.add(a,d),Nat.add(b,c)) ==
    Nat.add(Nat.add(Nat.mul(a,b),Nat.mul(c,d)),Nat.add(Nat.mul(a,c),Nat.mul(b,d))) : Nat}:
  +l = Nat.mul(Nat.add(a,d),Nat.add(b,c))
  %A.flip(d,c) : {l == Nat.add(Nat.add(Nat.mul(a,b),_),Nat.add(Nat.mul(a,c),Nat.mul(b,d))) : Nat}
  %A.flip(d,b) : {l == Nat.add(Nat.add(Nat.mul(a,b),Nat.mul(d,c)),Nat.add(Nat.mul(a,c),_)) : Nat}
  %P.interchange(Nat.mul(a,b),Nat.mul(a,c),Nat.mul(d,c),Nat.mul(d,b)) : {l == _ : Nat}
  %P.add_right(a,b,c) : {l == Nat.add(_,Nat.add(Nat.mul(d,c),Nat.mul(d,b))) : Nat}
  %P.comm(Nat.mul(d,b),Nat.mul(d,c)) : {l == Nat.add(Nat.mul(a,Nat.add(b,c)),_) : Nat}
  %P.add_right(d,b,c) : {l == Nat.add(Nat.mul(a,Nat.add(b,c)),_) : Nat}
  M.distribute(a,d,Nat.add(b,c))

def split(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {prod(Nat.add(a,d),Nat.add(b,c)) == Nat.add(cross(a,c,b,d),cross(a,b,c,d)) : Nat}:
  +x = Nat.add(Nat.mul(a,b),Nat.mul(c,d))
  +y = Nat.add(Nat.mul(a,c),Nat.mul(b,d))
  %P.interchange(x,y,x,y) : {prod(Nat.add(a,d),Nat.add(b,c)) == _ : Nat}
  %times(a,b,c,d) : {prod(Nat.add(a,d),Nat.add(b,c)) == twice(_) : Nat}
  {==}

def sums(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {sum(Nat.add(a,d),Nat.add(b,c)) == Nat.add(Nat.add(sum(a,b),sum(c,d)),cross(a,b,d,c)) : Nat}:
  +l = sum(Nat.add(a,d),Nat.add(b,c))
  +x = Nat.mul(a,d)
  +y = Nat.mul(b,c)
  %P.comm(sq(d),sq(c)) : {l == Nat.add(Nat.add(sum(a,b),_),cross(a,b,d,c)) : Nat}
  %P.interchange(sq(a),sq(d),sq(b),sq(c)) : {l == Nat.add(_,cross(a,b,d,c)) : Nat}
  %P.interchange(x,x,y,y) : {l == Nat.add(Nat.add(sum(a,d),sum(b,c)),_) : Nat}
  %P.interchange(sum(a,d),prod(a,d),sum(b,c),prod(b,c)) : {l == _ : Nat}
  %times(a,a,d,d) : {l == Nat.add(_,Nat.add(sum(b,c),prod(b,c))) : Nat}
  %times(b,b,c,c) : {l == Nat.add(sq(Nat.add(a,d)),_) : Nat}
  {==}

def separate(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(sum(a,b),sum(c,d)) == Nat.add(cross(a,c,b,d),Nat.add(gap(a,b),gap(c,d))) : Nat}:
  +l = Nat.add(sum(a,b),sum(c,d))
  +x = Nat.mul(a,b)
  +y = Nat.mul(c,d)
  %P.interchange(x,x,y,y) : {l == Nat.add(_,Nat.add(gap(a,b),gap(c,d))) : Nat}
  %P.comm(Nat.add(gap(a,b),gap(c,d)),Nat.add(prod(a,b),prod(c,d))) : {l == _ : Nat}
  %P.interchange(gap(a,b),prod(a,b),gap(c,d),prod(c,d)) : {l == _ : Nat}
  %Equal.sym(Nat,Nat.add(gap(a,b),prod(a,b)),sum(a,b),balance(a,b)) :
    {l == Nat.add(_,Nat.add(gap(c,d),prod(c,d))) : Nat}
  Equal.cong(Nat,Nat,z => Nat.add(sum(a,b),z),sum(c,d),Nat.add(gap(c,d),prod(c,d)),
    Equal.sym(Nat,Nat.add(gap(c,d),prod(c,d)),sum(c,d),balance(c,d)))

# Cancel the two within-entry products, leaving the mixed terms.
def rails(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(gap(Nat.add(a,d),Nat.add(b,c)),cross(a,b,c,d)) ==
    Nat.add(Nat.add(gap(a,b),gap(c,d)),cross(a,b,d,c)) : Nat}:
  +e = cross(a,c,b,d)
  +g = gap(Nat.add(a,d),Nat.add(b,c))
  +k = cross(a,b,c,d)
  +j = cross(a,b,d,c)
  +t = Nat.add(gap(a,b),gap(c,d))
  U.cancel(e,Nat.add(g,k),Nat.add(t,j),
    %P.swap(g,e,k) : {_ == Nat.add(e,Nat.add(t,j)) : Nat}
    %split(a,b,c,d) : {Nat.add(g,_) == Nat.add(e,Nat.add(t,j)) : Nat}
    %P.assoc(e,t,j) : {Nat.add(g,prod(Nat.add(a,d),Nat.add(b,c))) == _ : Nat}
    %separate(a,b,c,d) : {Nat.add(g,prod(Nat.add(a,d),Nat.add(b,c))) == Nat.add(_,j) : Nat}
    %sums(a,b,c,d) : {Nat.add(g,prod(Nat.add(a,d),Nat.add(b,c))) == _ : Nat}
    balance(Nat.add(a,d),Nat.add(b,c)))

def square(+x: Z.Atom) -> {D.square(x) == gap(D.pos(x),D.neg(x)) : Nat}:
  match x:
    case Z.Diff{+a,+b}:
      %S.exact(a,b) : {D.square(Z.Diff{a,b}) == sq(_) : Nat}
      {==}
def expand(+x: Z.Atom,+y: Z.Atom) ->
  {Nat.add(D.distance(x,y),cross(D.pos(x),D.neg(x),D.pos(y),D.neg(y))) ==
    Nat.add(Nat.add(D.square(x),D.square(y)),cross(D.pos(x),D.neg(x),D.neg(y),D.pos(y))) : Nat}:
  +a = D.pos(x)
  +b = D.neg(x)
  +c = D.pos(y)
  +d = D.neg(y)
  +l = Nat.add(D.distance(x,y),cross(a,b,c,d))
  +j = cross(a,b,d,c)
  %Equal.sym(Nat,D.square(x),gap(a,b),square(x)) : {l == Nat.add(Nat.add(_,D.square(y)),j) : Nat}
  %Equal.sym(Nat,D.square(y),gap(c,d),square(y)) : {l == Nat.add(Nat.add(gap(a,b),_),j) : Nat}
  %rails(a,b,c,d) : {l == _ : Nat}
  %S.reduced_ok(Nat.add(a,d),Nat.add(b,c)) : {l == Nat.add(sq(_),cross(a,b,c,d)) : Nat}
  {==}
