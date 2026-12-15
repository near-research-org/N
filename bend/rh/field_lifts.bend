import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../volume/mixed.bend as G
import ../math/polynomial_place.bend as H
import ../math/profile.bend as Profile
import ../math/rational.bend as Q
import ../volume/field_gram.bend as F
import ../volume/power_lattice.bend as L
import ../volume/power_basis.bend as B
import ./places.bend as Z
import ./recombine.bend as R
import ./group.bend as Groups
import ./lift_index.bend as J

# Apply the left and right changes independently. In a Hermitian
# pairing the second family is the conjugate of the first.
type Form is Data:
  Pairing{a: F.Family,b: F.Family}

def left(cs: Form) -> F.Family:
  match cs:
    case Pairing{a,_}: a

def right(cs: Form) -> F.Family:
  match cs:
    case Pairing{_,b}: b

# Each lattice checks the dimensions within its columns. The pairing
# also needs both inputs to have the same number of coordinates.
def aligned(+cs: Form) -> Bool:
  Nat.is_eq(List.length(&2,G.Matrix,left(cs)),List.length(&2,G.Matrix,right(cs)))

def Compatible(cs: Form) -> Type: {aligned(cs) == True{} : Bool}

def determinant(+f: B.Row,d: Nat,+cs: Form,u: G.Matrix,y: G.Matrix) -> B.Row:
  F.det(f,d,F.pairs(f,F.change(left(cs),u),F.change(right(cs),y)))

def charge(+d: Nat,+r: Nat,+w: Nat,u: G.Matrix,y: G.Matrix) -> Nat:
  Nat.add(J.cost(d,r,w,u),J.cost(d,r,w,y))

# j is the nonnegative order of the new determinant. The two
# changes together pay twice the tabulated fee for this embedding.
def Balance(+x: Z.Place,a: Nat,w: Nat,j: Nat) -> Type:
  {Nat.add(R.upper(x),Nat.mul(w,j)) == Nat.add(R.lower(x),a) : Nat}

def compare(+x: Z.Place,+a: Nat,+w: Nat,+j: Nat,
            fee: {Z.pair(x) == a : Nat},link: Balance(x,a,w,j)) -> R.OnePlace(x):
  %P.assoc(Z.ym(x),Z.jm(x),Z.pair(x)) : M.Le(R.upper(x),_)
  %Equal.sym(Nat,Z.pair(x),a,fee) : M.Le(R.upper(x),Nat.add(R.lower(x),_))
  %link : M.Le(R.upper(x),_)
  M.append(R.upper(x),Nat.mul(w,j))

def Chosen(+f: B.Row,+d: Nat,+cs: F.Family,+r: Nat,+v: L.View,+u: G.Matrix) -> Type:
  &k:Nat -> ({L.run(f,r,v,d,cs) == u : G.Matrix} & L.Solution(f,r,v,d,cs,u,k))

def AtImage(+f: B.Row,+d: Nat,+cs: Form,+r: Nat,+v: L.View,+w: Nat,+x: Z.Place) -> Type:
  &u:G.Matrix -> &y:G.Matrix -> &j:Nat ->
    (Compatible(cs) & (Chosen(f,d,left(cs),r,v,u) & (Chosen(f,d,right(cs),r,v,y) &
     ({L.order(f,r,v,determinant(f,d,cs,u,y),j) == True{} : Bool} &
      (M.Le(1n,w) & ({Z.pair(x) == charge(d,r,w,u,y) : Nat} &
       Balance(x,charge(d,r,w,u,y),w,j)))))))

def submit(+f: B.Row,+d: Nat,+cs: Form,+r: Nat,+v: L.View,+w: Nat,+x: Z.Place,
           +u: G.Matrix,+y: G.Matrix,+j: Nat,+a: B.Row,
           first: Chosen(f,d,left(cs),r,v,u),second: Chosen(f,d,right(cs),r,v,y),
           computed: {determinant(f,d,cs,u,y) == a : B.Row},
           compatible: Compatible(cs),
           read: {L.order(f,r,v,a,j) == True{} : Bool},positive: M.Le(1n,w),
           fee: {Z.pair(x) == charge(d,r,w,u,y) : Nat},eq: Balance(x,charge(d,r,w,u,y),w,j)) ->
  AtImage(f,d,cs,r,v,w,x):
  (u,y,j,(compatible,(first,(second,(%Equal.sym(B.Row,determinant(f,d,cs,u,y),a,computed) :
      {L.order(f,r,v,_,j) == True{} : Bool} read,(positive,(fee,eq)))))))

def local(+f: B.Row,+d: Nat,+cs: Form,+r: Nat,+v: L.View,+w: Nat,+x: Z.Place,
          h: AtImage(f,d,cs,r,v,w,x)) -> R.OnePlace(x):
  (+u,one) = h
  (+y,two) = one
  (+j,all) = two
  (_,witnesses) = all
  (_,other) = witnesses
  (_,rest) = other
  (_,checked) = rest
  (_,pair) = checked
  (fee,link) = pair
  compare(x,charge(d,r,w,u,y),w,j,fee,link)

def Views() -> Data: List<&2,L.View>
def Schedule() -> Data: List<&2,Views>

# Distinct simple roots give distinct embeddings. A coefficient
# check covers every embedding at once and may be repeated by degree.
def separate(r: Nat,v: L.View,u: L.View) -> Bool:
  match v u:
    case L.Coefficients{} L.Coefficients{}: True{}
    case L.RootAt{a,_} L.RootAt{b,_}: H.unit(Q.sub(a,b),r)
    case _ _: False{}

def apart(+r: Nat,+v: L.View,vs: Views) -> Bool:
  match vs:
    case Nil{}: True{}
    case u <> tail: separate(r,v,u) && apart(r,v,tail)

def distinct(+r: Nat,vs: Views) -> Bool:
  match vs:
    case Nil{}: True{}
    case +u <> +tail: apart(r,u,tail) && distinct(r,tail)

def Family(+f: B.Row,+d: Nat,+cs: Form,+r: Nat,+w: Nat,vs: Views,xs: List<&2,Z.Place>) -> Type:
  match vs xs:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case v <> more x <> tail: (AtImage(f,d,cs,r,v,w,x) & Family(f,d,cs,r,w,more,tail))
    case _ _: {False{} == True{} : Bool}

def collect(+f: B.Row,+d: Nat,+cs: Form,+r: Nat,+w: Nat,+vs: Views,+xs: List<&2,Z.Place>,
            h: Family(f,d,cs,r,w,vs,xs)) -> Z.Local(xs):
  match vs xs:
    case Nil{} Nil{}: h
    case Nil{} +x <> +tail: M.impossible(Z.Local(x <> tail),h)
    case _ <> _ Nil{}: M.impossible(Z.Local([]),h)
    case +v <> +later +x <> +tail:
      (first,more) = h
      (local(f,d,cs,r,v,w,x,first),collect(f,d,cs,r,w,later,tail,more))

def Sources(+f: B.Row,+d: Nat,+cs: Form,sites: Profile.Sites,views: Schedule,groups: Groups.Groups) -> Type:
  match sites views groups:
    case Nil{} Nil{} Nil{}: {0n == 0n : Nat}
    case Profile.At{+r,w} <> ps +vs <> more +xs <> tail:
      ({List.length(&2,Z.Place,xs) == B.degree(f) : Nat} &
       ({distinct(r,vs) == True{} : Bool} &
        (Family(f,d,cs,r,w,vs,xs) & Sources(f,d,cs,ps,more,tail))))
    case _ _ _: {False{} == True{} : Bool}

def fits(+f: B.Row,+d: Nat,+cs: Form,+sites: Profile.Sites,+views: Schedule,+groups: Groups.Groups,
         data: Sources(f,d,cs,sites,views,groups)) -> Groups.Fits(B.degree(f),groups):
  match sites views groups:
    case Nil{} Nil{} Nil{}: data
    case Nil{} Nil{} +xs <> +tail: M.impossible(Groups.Fits(B.degree(f),xs <> tail),data)
    case Nil{} _ <> _ _: M.impossible(Groups.Fits(B.degree(f),groups),data)
    case Profile.At{_,_} <> _ Nil{} _: M.impossible(Groups.Fits(B.degree(f),groups),data)
    case Profile.At{_,_} <> _ _ <> _ Nil{}: M.impossible(Groups.Fits(B.degree(f),[]),data)
    case Profile.At{+r,+w} <> +ps +vs <> +more +xs <> +tail:
      (count,rest) = data
      (_,both) = rest
      (one,later) = both
      (count,(collect(f,d,cs,r,w,vs,xs,one),fits(f,d,cs,ps,more,tail,later)))

def pick(+f: B.Row,+d: Nat,+cs: F.Family,+r: Nat,+v: L.View,+u: G.Matrix,+k: Nat,
         h: {L.run(f,r,v,d,cs) == u : G.Matrix},proof: L.Solution(f,r,v,d,cs,u,k)) ->
  Chosen(f,d,cs,r,v,u):
  (k,(h,proof))
