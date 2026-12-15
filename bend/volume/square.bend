import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ../adder/peak.bend as K
import ./average.bend as A

# Two lists of nonnegative coordinates stored together. A signed entry
# can be split into positive and negative parts on separate rows.
def pair(a: Nat,b: Nat) -> Nat: Nat.mul(a,b)
def sq(+a: Nat) -> Nat: pair(a,a)
def twice(+a: Nat,+b: Nat) -> Nat: Nat.add(pair(a,b),pair(b,a))
def limit(+a: Nat,+b: Nat) -> Nat: Nat.add(sq(a),sq(b))

def ordered(+a: Nat,+b: Nat,+d: Nat,h: M.Le(a,b),eq: {Nat.add(a,d) == b : Nat}) ->
  M.Le(twice(a,b),limit(a,b)):
  +aa = sq(a)
  +ad = pair(a,d)
  +ba = pair(b,a)
  +bd = pair(b,d)
  %eq : M.Le(Nat.add(pair(a,_),ba),Nat.add(aa,pair(b,_)))
  %Equal.sym(Nat,pair(a,Nat.add(a,d)),Nat.add(aa,ad),P.add_right(a,a,d)) :
    M.Le(Nat.add(_,ba),Nat.add(aa,pair(b,Nat.add(a,d))))
  %Equal.sym(Nat,pair(b,Nat.add(a,d)),Nat.add(ba,bd),P.add_right(b,a,d)) :
    M.Le(Nat.add(Nat.add(aa,ad),ba),Nat.add(aa,_))
  %Equal.sym(Nat,Nat.add(Nat.add(aa,ad),ba),Nat.add(aa,Nat.add(ad,ba)),P.assoc(aa,ad,ba)) :
    M.Le(_,Nat.add(aa,Nat.add(ba,bd)))
  %P.comm(ba,ad) : M.Le(Nat.add(aa,_),Nat.add(aa,Nat.add(ba,bd)))
  M.sum(aa,aa,Nat.add(ba,ad),Nat.add(ba,bd),M.same(aa),
    M.sum(ba,ba,ad,bd,M.same(ba),M.product(a,b,d,d,h,M.same(d))))

def low(+a: Nat,+b: Nat,h: M.Le(a,b)) -> M.Le(twice(a,b),limit(a,b)):
  M.twice(Nat.is_le(a,b),h,M.Le(twice(a,b),limit(a,b)),p => q =>
    ordered(a,b,Nat.sub(b,a),p,K.restore(a,b,q)))

def cases(+a: Nat,+b: Nat,+test: Bool,h: {Nat.is_le(a,b) == test : Bool}) ->
  M.Le(twice(a,b),limit(a,b)):
  match test:
    case True{}: low(a,b,h)
    case False{}:
      %P.comm(pair(b,a),pair(a,b)) : M.Le(_,limit(a,b))
      %P.comm(sq(b),sq(a)) : M.Le(twice(b,a),_)
      low(b,a,K.reverse(a,b,h))

def young(+a: Nat,+b: Nat) -> M.Le(twice(a,b),limit(a,b)):
  cases(a,b,Nat.is_le(a,b),{==})

def cross(+a: B.Bits,+b: B.Bits) -> B.Bits:
  B.add(B.mul(a,b),B.mul(b,a))

def norm(+a: B.Bits) -> B.Bits: B.mul(a,a)

def mixed(rows: A.Rows) -> B.Bits:
  match rows:
    case A.Last{a,b}: cross(a,b)
    case A.More{a,b,r}: B.add(cross(a,b),mixed(r))

def squares(rows: A.Rows) -> A.Rows:
  match rows:
    case A.Last{a,b}: A.Last{norm(a),norm(b)}
    case A.More{a,b,r}: A.More{norm(a),norm(b),squares(r)}

def energy(r: A.Rows) -> Nat: A.left(squares(r))
def mass(r: A.Rows) -> Nat: A.right(squares(r))
def overlap(r: A.Rows) -> Nat: B.value(mixed(r))

def single(+a: B.Bits,+b: B.Bits) ->
  M.Le(B.value(cross(a,b)),Nat.add(B.value(norm(a)),B.value(norm(b)))):
  +z = B.value(cross(a,b))
  +x = B.value(a)
  +y = B.value(b)
  %Equal.sym(Nat,B.value(norm(a)),sq(x),P.mul(a,a)) : M.Le(z,Nat.add(_,B.value(norm(b))))
  %Equal.sym(Nat,B.value(norm(b)),sq(y),P.mul(b,b)) : M.Le(z,Nat.add(sq(x),_))
  %Equal.sym(Nat,z,Nat.add(B.value(B.mul(a,b)),B.value(B.mul(b,a))),P.add(B.mul(a,b),B.mul(b,a))) :
    M.Le(_,limit(x,y))
  %Equal.sym(Nat,B.value(B.mul(a,b)),pair(x,y),P.mul(a,b)) :
    M.Le(Nat.add(_,B.value(B.mul(b,a))),limit(x,y))
  %Equal.sym(Nat,B.value(B.mul(b,a)),pair(y,x),P.mul(b,a)) :
    M.Le(Nat.add(pair(x,y),_),limit(x,y))
  young(x,y)

def bound(+r: A.Rows) -> M.Le(overlap(r),Nat.add(energy(r),mass(r))):
  match r:
    case A.Last{+a,+b}: single(a,b)
    case A.More{+a,+b,+rest}:
      +rows : A.Rows = A.More{a,b,rest}
      +s = squares(rest)
      +a2 = B.value(norm(a))
      +b2 = B.value(norm(b))
      +c = B.value(cross(a,b))
      +u = energy(rest)
      +v = mass(rest)
      +w = overlap(rest)
      %Equal.sym(Nat,overlap(rows),Nat.add(c,w),P.add(cross(a,b),mixed(rest))) :
        M.Le(_,Nat.add(energy(rows),mass(rows)))
      %Equal.sym(Nat,energy(rows),Nat.add(a2,u),P.add(norm(a),A.sum_left(s))) :
        M.Le(Nat.add(c,w),Nat.add(_,mass(rows)))
      %Equal.sym(Nat,mass(rows),Nat.add(b2,v),P.add(norm(b),A.sum_right(s))) :
        M.Le(Nat.add(c,w),Nat.add(Nat.add(a2,u),_))
      %P.interchange(a2,b2,u,v) : M.Le(Nat.add(c,w),_)
      M.sum(c,Nat.add(a2,b2),w,Nat.add(u,v),single(a,b),bound(rest))
