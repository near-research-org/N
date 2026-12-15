import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/local.bend as L
import ../math/products.bend as A
import ../math/profile.bend as F
import ../math/rational.bend as Q
import ../math/sums.bend as S
import ../volume/determinant.bend as D
import ../volume/integral.bend as I
import ../volume/mixed.bend as G
import ./places.bend as Z

# Log loss of each change of basis relative to its completion scalar.
# A gain is allowed on either side. They need not be equal.
def loss(+a: Z.Signed,e: Nat) -> Type: M.Le(Z.pos(a),Nat.add(Z.neg(a),e))
def plus(a: Z.Signed,b: Z.Signed) -> Nat: Nat.add(Z.pos(a),Z.pos(b))
def minus(a: Z.Signed,b: Z.Signed) -> Nat: Nat.add(Z.neg(a),Z.neg(b))
def upper(+x: Z.Place) -> Nat: Nat.add(Z.yp(x),Z.jp(x))
def lower(+x: Z.Place) -> Nat: Nat.add(Z.ym(x),Z.jm(x))

def OnePlace(+x: Z.Place) -> Type:
  M.Le(upper(x),Nat.add(Z.ym(x),Z.allow(x)))

def pair(+a: Z.Signed,+b: Z.Signed,+e: Nat,l: loss(a,e),r: loss(b,e)) ->
  M.Le(plus(a,b),Nat.add(minus(a,b),Nat.add(e,e))):
  %P.interchange(Z.neg(a),e,Z.neg(b),e) : M.Le(plus(a,b),_)
  M.sum(Z.pos(a),Nat.add(Z.neg(a),e),Z.pos(b),Nat.add(Z.neg(b),e),l,r)

# The mixed log determinant is Y+J-a-b. An upper bound of zero
# on it and the two individual losses give the local inequality.
def Change(+x: Z.Place,+a: Z.Signed,+b: Z.Signed,h: Nat) -> Type:
  M.Le(Nat.add(upper(x),minus(a,b)),Nat.add(lower(x),Nat.add(plus(a,b),h)))

def close(+x: Z.Place,+a: Z.Signed,+b: Z.Signed,+h: Nat,
          l: loss(a,Z.fee(x)),r: loss(b,Z.fee(x)),mix: Change(x,a,b,h),
          integral: {h == 0n : Nat}) -> OnePlace(x):
  +e = Z.pair(x)
  %P.assoc(Z.ym(x),Z.jm(x),e) : M.Le(upper(x),_)
  %P.zero(e) : M.Le(upper(x),Nat.add(lower(x),_))
  %integral : M.Le(upper(x),Nat.add(lower(x),Nat.add(e,_)))
  S.transfer(upper(x),lower(x),minus(a,b),plus(a,b),e,h,
    mix,pair(a,b,Z.fee(x),l,r))

# A certificate in integer units of log p, with a common place weight.
# No log of zero is used. Both orders are read from the computed determinant.
def power(q: Q.Q,r: Nat,w: Nat) -> Nat: Nat.mul(w,L.order(L.denominator(q),r))
def down(q: Q.Q,r: Nat,w: Nat) -> Nat: Nat.mul(w,L.order(L.numerator(q),r))

def Link(+x: Z.Place,+a: Z.Signed,+b: Z.Signed,+q: Q.Q,+r: Nat,+w: Nat) -> Type:
  {Nat.add(Nat.add(upper(x),minus(a,b)),down(q,r,w)) ==
   Nat.add(lower(x),Nat.add(plus(a,b),power(q,r,w))) : Nat}

def Mixed(+d: Nat,+x: Z.Place,+a: Z.Signed,+b: Z.Signed,+r: Nat,+w: Nat,
          +rows: List<&2,List<&2,Q.Q>>) -> Type:
  ((I.Shape(rows,d,d) & M.Le(1n,w)) & (I.Matrix(rows,2n+r) &
    ({Q.zero_test(D.run(rows,D.det(d))) == False{} : Bool} &
     (loss(a,Z.fee(x)) & (loss(b,Z.fee(x)) &
       Link(x,a,b,D.run(rows,D.det(d)),r,w))))))

def rational(+d: Nat,+x: Z.Place,+a: Z.Signed,+b: Z.Signed,+r: Nat,+w: Nat,
             +rows: List<&2,List<&2,Q.Q>>,h: Mixed(d,x,a,b,r,w,rows)) -> OnePlace(x):
  (_,first) = h
  (entries,second) = first
  (_,both) = second
  (l,rest) = both
  (right,eq) = rest
  +q = D.run(rows,D.det(d))
  +u = Nat.add(upper(x),minus(a,b))
  close(x,a,b,power(q,r,w),l,right,
    %eq : M.Le(u,_)
    M.append(u,down(q,r,w)),
    %Equal.sym(Nat,L.order(L.denominator(q),r),0n,I.regular(rows,r,D.det(d),entries)) :
      {Nat.mul(w,_) == 0n : Nat}
    A.zero(w))

def AtSite(d: Nat,x: Z.Place,r: Nat,w: Nat) -> Type:
  &a:Z.Signed -> &b:Z.Signed -> &rows:List<&2,List<&2,Q.Q>> ->
    Mixed(d,x,a,b,r,w,rows)

def DataAt(+d: Nat,+x: Z.Place) -> Type:
  &a:Z.Signed -> &b:Z.Signed -> &r:Nat -> &w:Nat -> &rows:List<&2,List<&2,Q.Q>> ->
    Mixed(d,x,a,b,r,w,rows)

def forget(+d: Nat,+x: Z.Place,+r: Nat,+w: Nat,h: AtSite(d,x,r,w)) -> DataAt(d,x):
  (+a,i) = h
  (+b,j) = i
  (+rows,info) = j
  (a,b,r,w,rows,info)

def Family(+d: Nat,xs: List<&2,Z.Place>) -> Type:
  match xs:
    case Nil{}: {0n == 0n : Nat}
    case x <> rest: (DataAt(d,x) & Family(d,rest))

# When a norm is read on this family, keep the site indices until
# the same list has been used for all three height certificates.
def Indexed(+d: Nat,sites: F.Sites,xs: List<&2,Z.Place>) -> Type:
  match sites xs:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case F.At{r,w} <> tail x <> rest: (AtSite(d,x,r,w) & Indexed(d,tail,rest))
    case _ _: {False{} == True{} : Bool}

def family(+d: Nat,+sites: F.Sites,+xs: List<&2,Z.Place>,h: Indexed(d,sites,xs)) ->
  Family(d,xs):
  match sites xs:
    case Nil{} Nil{}: h
    case Nil{} +x <> +rest: M.impossible(Family(d,x <> rest),h)
    case F.At{_,_} <> _ Nil{}: M.impossible(Family(d,[]),h)
    case F.At{+r,+w} <> +tail +x <> +rest:
      (one,later) = h
      (forget(d,x,r,w,one),family(d,tail,rest,later))

def collect(+d: Nat,+xs: List<&2,Z.Place>,h: Family(d,xs)) -> Z.Local(xs):
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      (first,rest) = h
      (+a,i) = first
      (+b,j) = i
      (+r,k) = j
      (+w,l) = k
      (+rows,data) = l
      (rational(d,x,a,b,r,w,rows,data),collect(d,tail,rest))

# For a basis without completion, the two losses can be read off the
# change matrices themselves. Each is the negative of its log norm.
def change(+d: Nat,+r: Nat,+w: Nat,m: G.Matrix) -> Z.Signed:
  +q = D.run(m,D.det(d))
  Z.Diff{down(q,r,w),power(q,r,w)}

def basis_at(+d: Nat,+r: Nat,+w: Nat,+x: Z.Place,+g: G.Matrix,+left: G.Matrix,+right: G.Matrix,
          base: I.Shape(g,d,d),a: I.Shape(left,d,d),b: I.Shape(right,d,d),
          nz1: {Q.zero_test(D.run(left,D.det(d))) == False{} : Bool},
          nz2: {Q.zero_test(D.run(right,D.det(d))) == False{} : Bool},
          h: Mixed(d,x,change(d,r,w,left),change(d,r,w,right),r,w,G.gram(left,g,right))) ->
  AtSite(d,x,r,w):
  (change(d,r,w,left),change(d,r,w,right),G.gram(left,g,right),h)

# A second entry point for places in extension fields. f is a
# nonnegative bound in the same units as the loss on a change of basis.
# Only entry bounds and the two valuation rules on the expansion are used.
def valued(~A: Data,~f: @+m:A -> @+t:D.Term -> Nat,+m: A,+d: Nat,
           +x: Z.Place,+a: Z.Signed,+b: Z.Signed,
           l: loss(a,Z.fee(x)),r: loss(b,Z.fee(x)),
           rules: D.Rules(~A,~f,m,D.det(d)),link: Change(x,a,b,f(m,D.det(d)))) ->
  OnePlace(x):
  close(x,a,b,f(m,D.det(d)),l,r,link,D.integral(~A,~f,m,D.det(d),rules))

# A rational interpretation for the valuation rules when a supplied
# fraction has a common factor with the modulus on both sides.
type Reading is Data:
  AtPrime{r: Nat,w: Nat,rows: G.Matrix}

def log_up(zero: Bool,+q: Q.Q,+r: Nat,+w: Nat) -> Nat:
  match zero:
    case True{}: 0n
    case False{}: Nat.sub(power(q,r,w),down(q,r,w))

def defect(+m: Reading,+t: D.Term) -> Nat:
  match m:
    case AtPrime{+r,+w,+rows}:
      +q = D.run(rows,t)
      log_up(Q.zero_test(q),q,r,w)

def checked(+m: Reading,+d: Nat,+x: Z.Place,+a: Z.Signed,+b: Z.Signed,
            l: loss(a,Z.fee(x)),r: loss(b,Z.fee(x)),
            h: D.Rules(~Reading,~defect,m,D.det(d)),link: Change(x,a,b,defect(m,D.det(d)))) ->
  OnePlace(x):
  valued(~Reading,~defect,m,d,x,a,b,l,r,h,link)

def basis(+d: Nat,+r: Nat,+w: Nat,+x: Z.Place,+g: G.Matrix,+left: G.Matrix,+right: G.Matrix,
          base: I.Shape(g,d,d),a: I.Shape(left,d,d),b: I.Shape(right,d,d),
          nz1: {Q.zero_test(D.run(left,D.det(d))) == False{} : Bool},
          nz2: {Q.zero_test(D.run(right,D.det(d))) == False{} : Bool},
          h: Mixed(d,x,change(d,r,w,left),change(d,r,w,right),r,w,G.gram(left,g,right))) ->
  DataAt(d,x):
  forget(d,x,r,w,basis_at(d,r,w,x,g,left,right,base,a,b,nz1,nz2,h))
