import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/peak.bend as K
import ../adder/proof.bend as P
import ../math/isqrt.bend as I
import ../math/products.bend as A
import ../math/sums.bend as T
import ./gram.bend as G
import ./inverses.bend as U
import ./lattice.bend as V
import ./square.bend as S

# One orbit stores y = g P x and z = g x together. The entries
# are split into real coordinates, including imaginary components.
# Only relative signs matter. The desired translate is placed first.
def Orbit() -> Data: List<&2,G.Paired>
def Row() -> Data: List<&2,Orbit>
def Family() -> Data: List<&2,Row>
def output(+v: G.Paired) -> Nat: S.energy(G.split(False{},v))
def input(+v: G.Paired) -> Nat: S.mass(G.split(False{},v))
def plus(+v: G.Paired) -> Nat: S.overlap(G.split(False{},v))
def minus(+v: G.Paired) -> Nat: S.overlap(G.split(True{},v))

def norm(xs: Orbit) -> Nat: T.total(~G.Paired,~output,xs)
def before(xs: Orbit) -> Nat: T.total(~G.Paired,~input,xs)
def positive(xs: Orbit) -> Nat: T.total(~G.Paired,~plus,xs)
def negative(xs: Orbit) -> Nat: T.total(~G.Paired,~minus,xs)

# For an orthogonal projection, <y,z> = <y,y>. Check the weaker
# data requirement of that exact identity on this orbit alone.
def Orthogonal(+xs: Orbit) -> Type:
  {Nat.add(Nat.add(norm(xs),norm(xs)),negative(xs)) == positive(xs) : Nat}

def young(+xs: Orbit) -> M.Le(positive(xs),Nat.add(norm(xs),before(xs))):
  match xs:
    case Nil{}: {==}
    case +v <> +tail:
      %P.interchange(output(v),input(v),norm(tail),before(tail)) :
        M.Le(positive(v <> tail),_)
      M.sum(plus(v),Nat.add(output(v),input(v)),positive(tail),Nat.add(norm(tail),before(tail)),
        S.bound(G.split(False{},v)),young(tail))

def contraction(+xs: Orbit,h: Orthogonal(xs)) -> M.Le(norm(xs),before(xs)):
  +n = norm(xs)
  +s = Nat.add(n,n)
  I.cancel(n,n,before(xs),
    M.trans(s,positive(xs),Nat.add(n,before(xs)),
      %h : M.Le(s,_) M.append(s,negative(xs)),young(xs)))

def selected(+xs: Orbit) -> Nat:
  match xs:
    case Nil{}: 0n
    case v <> _: output(v)

def coordinate(+xs: Orbit) -> M.Le(selected(xs),norm(xs)):
  match xs:
    case Nil{}: {==}
    case +v <> +tail: M.append(output(v),norm(tail))

# At most g translates in each orbit and c classes per row.
def Within(xs: Orbit,+b: Nat) -> Type:
  match xs:
    case Nil{}: {0n == 0n : Nat}
    case v <> tail: (M.Le(input(v),b) & Within(tail,b))

def charge(+xs: Orbit,+b: Nat,h: Within(xs,b)) ->
  M.Le(before(xs),Nat.mul(List.length(&2,G.Paired,xs),b)):
  match xs:
    case Nil{}: {==}
    case +v <> +tail:
      (one,more) = h
      M.sum(input(v),b,before(tail),Nat.mul(List.length(&2,G.Paired,tail),b),one,charge(tail,b,more))

def Clears(+xs: Orbit,+g: Nat,b: Nat) -> Type:
  (Orthogonal(xs) & (M.Le(List.length(&2,G.Paired,xs),g) & Within(xs,Nat.mul(S.sq(g),b))))

def factor(+g: Nat) -> Nat: Nat.mul(g,S.sq(g))
def allowance(c: Nat,g: Nat) -> Nat: Nat.mul(c,factor(g))

def one(+xs: Orbit,+g: Nat,+b: Nat,h: Clears(xs,g,b)) ->
  M.Le(selected(xs),Nat.mul(factor(g),b)):
  (eq,pair) = h
  (length,values) = pair
  +n = List.length(&2,G.Paired,xs)
  +v = Nat.mul(S.sq(g),b)
  %Equal.sym(Nat,Nat.mul(factor(g),b),Nat.mul(g,v),A.assoc(g,S.sq(g),b)) : M.Le(selected(xs),_)
  M.trans(selected(xs),before(xs),Nat.mul(g,v),
    M.trans(selected(xs),norm(xs),before(xs),coordinate(xs),contraction(xs,eq)),
    M.trans(before(xs),Nat.mul(n,v),Nat.mul(g,v),charge(xs,v,values),A.right(n,g,v,length)))

def size(row: Row) -> Nat: T.total(~Orbit,~selected,row)
def Orbits(row: Row,+g: Nat,+b: Nat) -> Type:
  match row:
    case Nil{}: {0n == 0n : Nat}
    case xs <> rest: (Clears(xs,g,b) & Orbits(rest,g,b))

def classes(+row: Row,+g: Nat,+b: Nat,h: Orbits(row,g,b)) ->
  M.Le(size(row),Nat.mul(List.length(&2,Orbit,row),Nat.mul(factor(g),b))):
  match row:
    case Nil{}: {==}
    case +xs <> +rest:
      (first,more) = h
      +u = Nat.mul(factor(g),b)
      M.sum(selected(xs),u,size(rest),Nat.mul(List.length(&2,Orbit,rest),u),
        one(xs,g,b,first),classes(rest,g,b,more))

def Fits(+row: Row,c: Nat,g: Nat,b: Nat) -> Type:
  (M.Le(List.length(&2,Orbit,row),c) & Orbits(row,g,b))

def project(+row: Row,+c: Nat,+g: Nat,+b: Nat,h: Fits(row,c,g,b)) ->
  M.Le(size(row),Nat.mul(allowance(c,g),b)):
  (length,proof) = h
  +n = List.length(&2,Orbit,row)
  +v = Nat.mul(factor(g),b)
  %Equal.sym(Nat,Nat.mul(allowance(c,g),b),Nat.mul(c,v),A.assoc(c,factor(g),b)) : M.Le(size(row),_)
  M.trans(size(row),Nat.mul(n,v),Nat.mul(c,v),classes(row,g,b,proof),A.right(n,c,v,length))

# The distinguished 1 keeps the logarithm defined even for zero rows.
def values(rows: Family) -> List<&2,B.Bits>:
  match rows:
    case Nil{}: []
    case row <> tail: B.encode(size(row)) <> values(tail)

def peak(rows: Family) -> Nat: B.value(K.peak(B.encode(1n) <> values(rows)))

def head(+xs: List<&2,B.Bits>,+x: B.Bits) -> M.Below(x,K.peak(x <> xs)):
  match xs:
    case Nil{}: M.same(B.value(x))
    case +y <> +tail: K.bound(y <> tail,x,0n)

def nonzero(+rows: Family) -> M.Le(1n,peak(rows)):
  %P.encode(1n) : M.Le(_,peak(rows))
  head(values(rows),B.encode(1n))

def Checked(+c: Nat,+g: Nat,+b: Nat,rows: Family) -> Type:
  match rows:
    case Nil{}: {0n == 0n : Nat}
    case row <> tail: (Fits(row,c,g,b) & Checked(c,g,b,tail))

def lookup(+c: Nat,+g: Nat,+b: Nat,+rows: Family,+x: B.Bits,+i: Nat,
           first: M.Le(B.value(x),Nat.mul(allowance(c,g),b)),h: Checked(c,g,b,rows)) ->
  M.Le(B.value(K.at(values(rows),x,i)),Nat.mul(allowance(c,g),b)):
  match rows i:
    case Nil{} _: first
    case _ <> _ 0n: first
    case +row <> +tail 1n+j:
      (item,later) = h
      lookup(c,g,b,tail,B.encode(size(row)),j,
        %Equal.sym(Nat,B.value(B.encode(size(row))),size(row),P.encode(size(row))) :
          M.Le(_,Nat.mul(allowance(c,g),b))
        project(row,c,g,b,item),later)

def bound(+c: Nat,+g: Nat,+b: Nat,+rows: Family,
          pos: M.Le(1n,Nat.mul(allowance(c,g),b)),h: Checked(c,g,b,rows)) ->
  M.Le(peak(rows),Nat.mul(allowance(c,g),b)):
  +x = B.encode(1n)
  %K.attained(values(rows),x) : M.Le(B.value(_),Nat.mul(allowance(c,g),b))
  lookup(c,g,b,rows,x,K.index(values(rows),x),
    %Equal.sym(Nat,B.value(x),1n,P.encode(1n)) : M.Le(_,Nat.mul(allowance(c,g),b)) pos,h)

# The executable check reads the same signs, coordinates and lengths
# as the proof. It imposes no test on the desired output bound.
def within(xs: Orbit,+b: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case v <> tail: Nat.is_le(input(v),b) && within(tail,b)

def inputs(+xs: Orbit,+b: Nat,h: {within(xs,b) == True{} : Bool}) -> Within(xs,b):
  match xs:
    case Nil{}: {==}
    case +v <> +tail:
      U.both(Nat.is_le(input(v),b),within(tail,b),h,Within(v <> tail,b),
        first => more => (first,inputs(tail,b,more)))

def check(+xs: Orbit,+g: Nat,b: Nat) -> Bool:
  Nat.is_eq(Nat.add(Nat.add(norm(xs),norm(xs)),negative(xs)),positive(xs)) &&
    (Nat.is_le(List.length(&2,G.Paired,xs),g) && within(xs,Nat.mul(S.sq(g),b)))

def certify(+xs: Orbit,+g: Nat,+b: Nat,h: {check(xs,g,b) == True{} : Bool}) -> Clears(xs,g,b):
  +x = Nat.add(Nat.add(norm(xs),norm(xs)),negative(xs))
  +y = positive(xs)
  +shape = Nat.is_le(List.length(&2,G.Paired,xs),g)
  +u = Nat.mul(S.sq(g),b)
  U.both(Nat.is_eq(x,y),shape && within(xs,u),h,Clears(xs,g,b),eq => more =>
    U.both(shape,within(xs,u),more,Clears(xs,g,b),size_ok => data =>
      (V.equal(x,y,eq),(size_ok,inputs(xs,u,data)))))
