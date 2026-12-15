import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/local.bend as L
import ../math/quad_order.bend as O
import ../math/rational.bend as Q
import ../math/units.bend as U
import ../volume/power_basis.bend as P
import ../volume/determinant.bend as D
import ./embeddings.bend as E
import ./group.bend as G
import ./height.bend as V
import ./pairings.bend as J
import ./places.bend as Z
import ./reference_gram.bend as H

# s² = -2, A = 1+s. Coordinates are constant first.
def a() -> P.Row: [Q.natural(1n),Q.natural(1n)]
def conjugate() -> P.Row: [Q.natural(1n),Q.neg(Q.natural(1n))]
def aux() -> P.Row: [Q.unit(3n),Q.frac(0n,11n,3n)]
def lift() -> P.Row: [Q.frac(0n,2n,53n),Q.frac(5n,0n,53n)]
def scale() -> P.Row: [Q.frac(0n,8n,2n),Q.frac(0n,8n,2n)]
def det() -> P.Row: [Q.unit(2n),Q.natural(0n)]

def times(x: P.Row,y: P.Row) -> P.Row: P.mul(P.quad(),x,y)
def norm(x: P.Row) -> Q.Q: P.norm(P.quad(),x)
def generators() ->
  (Q.same(norm(P.root()),Q.natural(2n)) & Q.same(norm(a()),Q.natural(3n))): ({==},{==})

# H = A^5/4, K = 1/(s A³), W = -8/conj(A), D = 1/3.
def third() -> P.Row: [Q.frac(0n,5n,0n),Q.natural(1n)]
def cube() -> P.Same(times(times(a(),a()),a()),third()): ({==},({==},{==}))
def fifth() -> P.Same(times(third(),times(a(),a())),times(aux(),[Q.natural(4n),Q.natural(0n)])):
  ({==},({==},{==}))
def inverse() -> P.Same(times(times(P.root(),third()),lift()),[Q.natural(1n),Q.natural(0n)]):
  ({==},({==},{==}))
def factor() -> P.Same(times(scale(),conjugate()),[Q.frac(0n,8n,0n),Q.natural(0n)]):
  ({==},({==},{==}))
def target() -> P.Same(times(det(),times(a(),conjugate())),[Q.natural(1n),Q.natural(0n)]):
  ({==},({==},{==}))

def aux_norm() -> Q.same(norm(aux()),H.norm()): {==}
def lift_norm() -> Q.same(norm(lift()),J.lift()): {==}
def scale_norm() -> Q.same(norm(scale()),J.scale()): {==}
def det_norm() -> Q.same(norm(det()),D.run(J.base(),D.det(2n))): {==}

# Multiply before taking the norm. Reduce coordinates between steps.
def hk() -> P.Row: [Q.unit(1n),Q.unit(7n)]
def hkk() -> P.Row: [Q.frac(0n,1n,23n),Q.unit(23n)]
def first() -> P.Same(times(aux(),lift()),hk()): ({==},({==},{==}))
def second() -> P.Same(times(hk(),lift()),hkk()): ({==},({==},{==}))
def third_step() -> P.Same(times(hkk(),scale()),det()): ({==},({==},{==}))

# With w the weight at p, t is w*ord_p(s²) and u is w*ord_p(A).
# Reduction of A at the indicated residue detects a unit or one
# factor of 3. Norm(A)=3 rules out a second factor.
def atom(+t: Nat,+u: Nat,c: Nat,e: Nat) -> Z.Place:
  Z.At{Z.Diff{0n,Nat.add(t,Nat.mul(6n,u))},Z.Diff{Nat.mul(3n,t),c},
       Z.Diff{Nat.mul(2n,t),Nat.mul(5n,u)},e}

def residue(+r: Nat,+w: Nat,s: Nat,other: Nat,e: Nat) -> Z.Place:
  atom(Nat.mul(w,L.order(B.encode(2n),r)),Nat.mul(w,L.order(B.encode(1n+s),r)),
       Nat.mul(w,L.order(B.encode(1n+other),r)),e)

def root_mod(+r: Nat,+s: Nat) -> Type:
  M.Le(1n,L.order(B.encode(Nat.add(Nat.mul(s,s),2n)),r))
def roots() -> (root_mod(0n,0n) & (root_mod(1n,2n) & root_mod(1n,1n))): ({==},({==},{==}))

def above_two() -> Z.Place: residue(0n,1n,0n,0n,0n)
def minus(e: Nat) -> Z.Place: residue(1n,2n,2n,1n,e)
def plus(e: Nat) -> Z.Place: residue(1n,2n,1n,2n,e)
def groups(a: Nat,b: Nat) -> G.Groups:
  [[above_two(),above_two()],[minus(a),plus(b)]]

def measured() -> {G.totals(groups(1n,1n)) == J.readings(0n,2n) : V.Rows}: {==}

# Putting the entire fee on the first image above 3 is invisible
# to every aggregate test, including the table indexed by prime.
def invisible() -> {G.totals(groups(2n,0n)) == G.totals(groups(1n,1n)) : V.Rows}: {==}

def rejected(-T: Type,h: G.Fits(2n,groups(2n,0n))) -> T:
  (_,more) = h
  (_,next) = more
  (_,both) = next
  (at_three,_) = both
  (_,second_image) = at_three
  (bad,_) = second_image
  M.impossible(T,bad)

def free(o: Z.Signed) -> E.Contribution: E.At{o,Z.Diff{0n,0n}}
def exact(+o: Z.Signed) -> E.Contribution: E.At{o,o}


def h(x: Z.Place) -> Z.Signed: V.opposite(Z.j(x))
def two(~read: @x:Z.Place -> Z.Signed) -> E.View: [free(read(above_two())),free(read(above_two()))]
def three(~read: @x:Z.Place -> Z.Signed) -> E.View: [free(read(minus(1n))),free(read(plus(1n)))]
def conjugates(+o: Z.Signed) -> E.View: [exact(o),exact(o)]

def aux_sites() -> E.All(~Z.jm,~Z.jp,J.sites(),groups(1n,1n),J.free(),H.norm(),1n):
  ((two(~h),(({==},{==}),(({==},({==},{==})),({==},{==})))),
   ((three(~h),(({==},{==}),(({==},({==},{==})),({==},{==})))),{==}))

def lift_sites() -> E.All(~Z.vp,~Z.vm,J.sites(),groups(1n,1n),J.free(),J.lift(),2n):
  ((two(~Z.v),(({==},{==}),(({==},({==},{==})),({==},{==})))),
   ((three(~Z.v),(({==},{==}),(({==},({==},{==})),({==},{==})))),{==}))

def scale_sites() -> E.All(~Z.wp,~Z.wm,J.sites(),groups(1n,1n),J.free(),J.scale(),1n):
  ((two(~Z.w),(({==},{==}),(({==},({==},{==})),({==},{==})))),
   ((three(~Z.w),(({==},{==}),(({==},({==},{==})),({==},{==})))),{==}))

# Both infinite images have the same size in this imaginary quadratic
# example. The weights here are 1 and 2, in formal log units.
def auxiliary() -> E.Witness(~Z.jm,~Z.jp,P.quad(),J.sites(),groups(1n,1n),0n,6n):
  (aux(),H.norm(),1n,[0n,5n],[4n,0n],J.free(),
    (({==},aux_norm()),
     ((({==},({==},((1n,121n,{==}),(U.one(3n),{==})))),
       ({==},({==},(U.one(2n),((1n,5n,{==}),{==}))))),
      (aux_sites(),(({==},{==}),
        (conjugates(Z.Diff{3n,0n}),({==},((({==},({==},{==})),{==}),{==}))))))))

def stages() -> E.Witness(~Z.vp,~Z.vm,P.quad(),J.sites(),groups(1n,1n),26n,12n):
  (lift(),J.lift(),2n,[0n,0n],[1n,3n],J.free(),
    (({==},lift_norm()),
     ((({==},({==},(U.one(2n),(U.one(3n),{==})))),
       ({==},({==},((1n,13n,{==}),((2n,1n,{==}),{==}))))),
      (lift_sites(),(({==},{==}),
        (conjugates(Z.Diff{0n,7n}),({==},((({==},({==},{==})),{==}),{==}))))))))

def normalization() -> E.Witness(~Z.wp,~Z.wm,P.quad(),J.sites(),groups(1n,1n),0n,4n):
  (scale(),J.scale(),1n,[6n,0n],[0n,1n],J.free(),
    (({==},scale_norm()),
     ((({==},({==},(U.one(2n),((1n,21n,{==}),{==})))),
       ({==},({==},((1n,1n,{==}),(U.one(3n),{==}))))),
      (scale_sites(),(({==},{==}),
        (conjugates(Z.Diff{2n,0n}),({==},((({==},({==},{==})),{==}),{==}))))))))

def projected(local: G.Fits(P.degree(P.quad()),groups(1n,1n))) ->
  E.Bounds(J.sites(),J.readings(0n,2n),2n,2n,0n,2n,4n,3n,10n,2n):
  %measured() : E.Bounds(J.sites(),_,2n,2n,0n,2n,4n,3n,10n,2n)
  E.bounds(P.quad(),J.sites(),groups(1n,1n),2n,2n,0n,2n,4n,3n,10n,2n,
    (local,(auxiliary(),(stages(),normalization()))))

# Independent check on the coordinates. The two roots modulo 3^6
# are represented by ±221. Positive 221 reduces to -1 modulo 3.
def precision() -> O.Root(2n,1n,221n,6n): ({==},({==},({==},({==},{==}))))
def ramified() -> O.Ramifies(2n,0n): {==}

def AtTwo(row: P.Row,k: Nat,+z: Z.Signed) -> Type:
  O.Twice(row,0n,k,Nat.double(Z.pos(z)),Nat.double(Z.neg(z)))

def AtThree(row: P.Row,k: Nat,negative: Bool,+z: Z.Signed) -> Type:
  O.Split(row,1n,221n,negative,6n,Nat.double(k),Z.pos(z),Z.neg(z))

def two_aux() -> AtTwo(aux(),1n,h(above_two())): {==}
def two_lift() -> AtTwo(lift(),2n,Z.v(above_two())): {==}
def two_scale() -> AtTwo(scale(),1n,Z.w(above_two())): {==}

def minus_aux() -> AtThree(aux(),1n,False{},h(minus(1n))): ({==},({==},{==}))
def plus_aux() -> AtThree(aux(),1n,True{},h(plus(1n))): ({==},({==},{==}))
def minus_lift() -> AtThree(lift(),2n,False{},Z.v(minus(1n))): ({==},({==},{==}))
def plus_lift() -> AtThree(lift(),2n,True{},Z.v(plus(1n))): ({==},({==},{==}))
def minus_scale() -> AtThree(scale(),1n,False{},Z.w(minus(1n))): ({==},({==},{==}))
def plus_scale() -> AtThree(scale(),1n,True{},Z.w(plus(1n))): ({==},({==},{==}))

def det_order(+row: Z.Place) -> Z.Signed:
  Z.Diff{Nat.add(Z.ym(row),Z.jm(row)),Nat.add(Z.yp(row),Z.jp(row))}

def two_det() -> AtTwo(det(),1n,det_order(above_two())): {==}
def minus_det() -> AtThree(det(),1n,False{},det_order(minus(1n))): ({==},({==},{==}))
def plus_det() -> AtThree(det(),1n,True{},det_order(plus(1n))): ({==},({==},{==}))

# 5 is also a simple root modulo 27. Its observed order for H is 3,
# exactly at the error threshold. Even a matching report must fail.
def shallow_root() -> O.Root(2n,1n,5n,3n): ({==},({==},({==},({==},{==}))))
def shallow_measurement() ->
  O.Matches(2n,O.up(O.evaluate(Q.unit(3n),Q.frac(0n,11n,3n),5n,False{}),1n),
            O.down(O.evaluate(Q.unit(3n),Q.frac(0n,11n,3n),5n,False{}),1n),6n,0n): {==}
def shallow_rejected(-T: Type,attempt: O.Split(aux(),1n,5n,False{},3n,2n,6n,0n)) -> T:
  (_,rest) = attempt
  (too_close,_) = rest
  M.impossible(T,too_close)

# Require the checks for all four elements in the selected example.
def Coordinates() -> Type:
  ((O.Ramifies(2n,0n) & O.Root(2n,1n,221n,6n)) &
   (((AtTwo(aux(),1n,h(above_two())) &
      (AtThree(aux(),1n,False{},h(minus(1n))) & AtThree(aux(),1n,True{},h(plus(1n))))) &
     (AtTwo(lift(),2n,Z.v(above_two())) &
      (AtThree(lift(),2n,False{},Z.v(minus(1n))) & AtThree(lift(),2n,True{},Z.v(plus(1n)))))) &
    ((AtTwo(scale(),1n,Z.w(above_two())) &
      (AtThree(scale(),1n,False{},Z.w(minus(1n))) & AtThree(scale(),1n,True{},Z.w(plus(1n))))) &
     (AtTwo(det(),1n,det_order(above_two())) &
      (AtThree(det(),1n,False{},det_order(minus(1n))) & AtThree(det(),1n,True{},det_order(plus(1n))))))))

def coordinates() -> Coordinates:
  ((ramified(),precision()),
   (((two_aux(),(minus_aux(),plus_aux())),(two_lift(),(minus_lift(),plus_lift()))),
    ((two_scale(),(minus_scale(),plus_scale())),(two_det(),(minus_det(),plus_det())))))

def bounds(local: G.Fits(P.degree(P.quad()),groups(1n,1n))) ->
  (Coordinates & E.Bounds(J.sites(),J.readings(0n,2n),2n,2n,0n,2n,4n,3n,10n,2n)):
  (coordinates(),projected(local))

# For the constant family 1 use the same H and pay -ord(H) on
# each image. The finite prices 4 and -10 cancel the 6 at infinity.
def offset(+x: Z.Place) -> E.Contribution: E.At{h(x),Z.j(x)}
def offsets() -> V.Fees: [Z.Diff{4n,0n},Z.Diff{0n,10n}]

def unit_sites() -> E.All(~Z.vp,~Z.vp,J.sites(),groups(1n,1n),offsets(),H.norm(),1n):
  (([offset(above_two()),offset(above_two())],(({==},{==}),(({==},({==},{==})),({==},{==})))),
   (([offset(minus(1n)),offset(plus(1n))],(({==},{==}),(({==},({==},{==})),({==},{==})))),{==}))

def unit() -> E.Witness(~Z.vp,~Z.vp,P.quad(),J.sites(),groups(1n,1n),0n,0n):
  (aux(),H.norm(),1n,[0n,5n],[4n,0n],offsets(),
    (({==},aux_norm()),
     ((({==},({==},((1n,121n,{==}),(U.one(3n),{==})))),
       ({==},({==},(U.one(2n),((1n,5n,{==}),{==}))))),
      (unit_sites(),(({==},{==}),
        (conjugates(Z.Diff{3n,0n}),({==},((({==},({==},{==})),{==}),{==}))))))))

def sharp() -> M.Le(0n,0n):
  E.nonnegative(~Z.vp,P.quad(),J.sites(),groups(1n,1n),0n,0n,unit())
