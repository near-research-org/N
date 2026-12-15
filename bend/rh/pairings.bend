import Base
import ../math/rational.bend as Q
import ../math/complex.bend as C
import ../math/units.bend as U
import ../math/profile.bend as F
import ../volume/axes.bend as A
import ../volume/mixed.bend as G
import ../volume/determinant.bend as D
import ./places.bend as Z
import ./recombine.bend as R
import ./reference_gram.bend as H
import ./height.bend as V

# The selected i and e2 directions with the first length divided by
# three. All entries of the Gram matrix are real.
def real_part(z: C.C) -> Q.Q:
  match z:
    case C.Plane{x,_}: x

def inner(i: Bool,j: Bool) -> Q.Q:
  real_part(C.inner(A.axis(i),A.axis(j)))

def base() -> G.Matrix:
  [[Q.mul(Q.unit(8n),inner(False{},False{})),inner(False{},True{})],
   [inner(True{},False{}),inner(True{},True{})]]

def shear(c: Nat,k: Nat) -> G.Matrix:
  [[Q.natural(c),Q.natural(k)],[Q.natural(0n),Q.natural(1n)]]

def mixed(+c: Nat) -> G.Matrix: G.gram(shear(c,1n),base(),shear(c,2n))

def values() ->
  (Q.same(D.run(base(),D.det(2n)),Q.unit(8n)) &
    (Q.same(D.run(mixed(1n),D.det(2n)),Q.unit(8n)) &
     Q.same(D.run(mixed(3n),D.det(2n)),Q.natural(1n)))):
  ({==},({==},{==}))

def sites() -> F.Sites: [F.At{0n,1n},F.At{1n,2n}]
def lift() -> Q.Q: Q.unit(53n)
def scale() -> Q.Q: Q.frac(64n,0n,2n)

def place(+r: Nat,+w: Nat,e: Nat) -> Z.Place:
  Z.At{V.reading(lift(),2n,r,w),V.reading(scale(),1n,r,w),
       V.opposite(V.reading(H.norm(),1n,r,w)),e}

# Share the reduced forms across the selector, determinant, and
# rejection checks. Both equalities reduce the actual orders.
def first(a: Nat) -> Z.Place:
  Z.At{Z.Diff{0n,2n},Z.Diff{6n,0n},Z.Diff{4n,0n},a}

def second(b: Nat) -> Z.Place:
  Z.At{Z.Diff{0n,12n},Z.Diff{0n,2n},Z.Diff{0n,10n},b}

def readings(a: Nat,b: Nat) -> List<&2,Z.Place>: [first(a),second(b)]

def at_two() -> R.AtSite(2n,first(0n),0n,1n):
  R.basis_at(2n,0n,1n,first(0n),base(),shear(1n,1n),shear(1n,2n),
    ({==},({==},{==})),({==},({==},{==})),({==},({==},{==})),{==},{==},
    ((({==},({==},{==})),{==}),
     ((((1n,4n,{==}),(U.one(2n),{==})),((U.one(2n),(U.one(2n),{==})),{==})),
     ({==},({==},({==},{==}))))))

def at_three() -> R.AtSite(2n,second(2n),1n,2n):
  R.basis_at(2n,1n,2n,second(2n),base(),shear(3n,1n),shear(3n,2n),
    ({==},({==},{==})),({==},({==},{==})),({==},({==},{==})),{==},{==},
    ((({==},({==},{==})),{==}),
     (((U.one(3n),(U.one(3n),{==})),((U.one(3n),(U.one(3n),{==})),{==})),
     ({==},({==},({==},{==}))))))

def family() -> R.Indexed(2n,sites(),readings(0n,2n)): (at_two(),(at_three(),{==}))

# The denominator of 3/3 has no inverse modulo 3. Its exact
# positive log is zero after counting the numerator as well.
def cancelled() -> R.OnePlace(first(0n)):
  R.checked(R.AtPrime{1n,1n,[[Q.frac(3n,0n,2n)]]},1n,first(0n),
    Z.Diff{0n,0n},Z.Diff{0n,0n},{==},{==},({==},(({==},({==},{==})),{==})),{==})

def pole() -> {R.defect(R.AtPrime{1n,1n,[[Q.unit(2n)]]},D.det(1n)) == 1n : Nat}: {==}

# Cross-check the same identity before taking any orders. The
# twisted determinant is the reference determinant times both
# repeated lift factors and the normalization.
def ratio() ->
  Q.same(D.run(base(),D.det(2n)),Q.mul(H.norm(),Q.mul(Q.pow(2n,lift()),scale()))):
  {==}

def free() -> V.Fees: [Z.Diff{0n,0n},Z.Diff{0n,0n}]

def auxiliary() -> V.Arch(sites(),readings(0n,2n),2n,0n,3n,4n):
  (H.norm(),1n,[0n,5n],[4n,0n],free(),
    (({==},({==},((1n,121n,{==}),(U.one(3n),{==})))),
     (({==},({==},(U.one(2n),((1n,5n,{==}),{==})))),
      (({==},({==},{==})),{==}))))

def stages() -> V.Lift(sites(),readings(0n,2n),2n,3n,2n,10n,2n):
  (lift(),2n,[0n,0n],[1n,3n],free(),
    (({==},({==},(U.one(2n),(U.one(3n),{==})))),
     (({==},({==},((1n,13n,{==}),((2n,1n,{==}),{==})))),
      (({==},({==},{==})),{==}))))

def normalization() -> V.Normal(sites(),readings(0n,2n),2n,2n):
  (scale(),1n,[6n,0n],[0n,1n],free(),
    (({==},({==},(U.one(2n),((1n,21n,{==}),{==})))),
     (({==},({==},((1n,1n,{==}),(U.one(3n),{==})))),
      (({==},({==},{==})),{==}))))

def read_lift_two() -> {V.reading(lift(),2n,0n,1n) == Z.Diff{0n,2n} : Z.Signed}: {==}
def read_lift_three() -> {V.reading(lift(),2n,1n,2n) == Z.Diff{0n,12n} : Z.Signed}: {==}
def read_scale_two() -> {V.reading(scale(),1n,0n,1n) == Z.Diff{6n,0n} : Z.Signed}: {==}
def read_scale_three() -> {V.reading(scale(),1n,1n,2n) == Z.Diff{0n,2n} : Z.Signed}: {==}
def read_gram_two() -> {V.reading(H.norm(),1n,0n,1n) == Z.Diff{0n,4n} : Z.Signed}: {==}
def read_gram_three() -> {V.reading(H.norm(),1n,1n,2n) == Z.Diff{10n,0n} : Z.Signed}: {==}

def measured(+v: Z.Signed,+w: Z.Signed,+j: Z.Signed,+e: Nat,
             +a: Z.Signed,+b: Z.Signed,+c: Z.Signed,
             l: {v == a : Z.Signed},n: {w == b : Z.Signed},h: {j == c : Z.Signed}) ->
  {Z.At{v,w,V.opposite(j),e} == Z.At{a,b,V.opposite(c),e} : Z.Place}:
  %l : {Z.At{v,w,V.opposite(j),e} == Z.At{_,b,V.opposite(c),e} : Z.Place}
  %n : {Z.At{v,w,V.opposite(j),e} == Z.At{v,_,V.opposite(c),e} : Z.Place}
  %h : {Z.At{v,w,V.opposite(j),e} == Z.At{v,w,V.opposite(_),e} : Z.Place}
  {==}

def read_first(+e: Nat) -> {place(0n,1n,e) == first(e) : Z.Place}:
  measured(V.reading(lift(),2n,0n,1n),V.reading(scale(),1n,0n,1n),V.reading(H.norm(),1n,0n,1n),
    e,Z.Diff{0n,2n},Z.Diff{6n,0n},Z.Diff{0n,4n},read_lift_two(),read_scale_two(),read_gram_two())

def read_second(+e: Nat) -> {place(1n,2n,e) == second(e) : Z.Place}:
  measured(V.reading(lift(),2n,1n,2n),V.reading(scale(),1n,1n,2n),V.reading(H.norm(),1n,1n,2n),
    e,Z.Diff{0n,12n},Z.Diff{0n,2n},Z.Diff{10n,0n},read_lift_three(),read_scale_three(),read_gram_three())
