import Base
import ../adder/monotone.bend as M
import ../math/positive.bend as A
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./jet_chain.bend as J
import ./table_mass.bend as Mass
import ./unfold.bend as G
import ./cut.bend as K
import ./fixed_sum.bend as F
import ./inverses.bend as U
import ./reindex.bend as R
import ./unfold_table.bend as W

# Starting with candidate points, keep the first point of each
# uncovered orbit. Include its subgroup images. back indexes the
# inverse coset representatives and side indexes the subgroup.
def insert(dup: Bool,x: Nat,xs: R.Labels) -> R.Labels:
  match dup:
    case True{}: xs
    case False{}: x <> xs
def close(~side: Nat -> Nat -> Nat,+t: Nat,h: Nat,+xs: R.Labels) -> R.Labels:
  match h:
    case 0n: xs
    case 1n++j:
      +x = side(j,t)
      close(~side,t,j,insert(R.has(x,xs),x,xs))
def choose(~side: Nat -> Nat -> Nat,n: Nat,h: Nat,t: Nat,xs: R.Labels) -> R.Labels:
  match n:
    case 0n: close(~side,t,h,xs)
    case 1n+j: xs
def scan(~back: Nat -> Nat -> Nat,~side: Nat -> Nat -> Nat,+r: Nat,+h: Nat,ts: R.Labels,+xs: R.Labels) -> R.Labels:
  match ts:
    case Nil{}: xs
    case +t <> tail:
      +m = K.count(~back,K.At{r,xs},t)
      scan(~back,~side,r,h,tail,choose(~side,m,h,t,xs))
def cut(~back: Nat -> Nat -> Nat,~side: Nat -> Nat -> Nat,+r: Nat,h: Nat,ts: R.Labels) -> K.Cut:
  K.At{r,scan(~back,~side,r,h,ts,[])}

def stable(~side: Nat -> Nat -> Nat,+xs: R.Labels,h: Nat) -> Bool:
  match h:
    case 0n: True{}
    case 1n++j: R.perm(K.move(~side,j,xs),xs) && stable(~side,xs,j)

def fits(dup: Bool,m: Nat,d: Nat) -> Bool:
  match dup m:
    case False{} 1n+p: F.exact(d,p)
    case _ _: False{}
def priced(~back: Nat -> Nat -> Nat,+c: K.Cut,+d: Nat,xs: R.Labels) -> Bool:
  match xs:
    case Nil{}: Nat.is_le(1n,d)
    case +x <> +tail: fits(R.has(x,tail),K.count(~back,c,x),d) && priced(~back,c,d,tail)
def pays(~back: Nat -> Nat -> Nat,+c: K.Cut,d: Nat) -> Bool:
  match c:
    case K.At{r,+xs}: priced(~back,K.At{r,xs},d,xs)

# Try successive powers of the level norm. A result at the search
# limit must still pass the exact division check. A failed search
# gives no obstruction beyond the specified exponent range.
def next(ok: Bool,j: Nat,other: Nat) -> Nat:
  match ok:
    case True{}: j
    case False{}: other
def search(~back: Nat -> Nat -> Nat,+c: K.Cut,+q: Nat,fuel: Nat,+j: Nat) -> Nat:
  match fuel:
    case 0n: j
    case 1n+k: next(pays(~back,c,A.repeat(q,j)),j,search(~back,c,q,k,1n+j))
def denominator(~back: Nat -> Nat -> Nat,+c: K.Cut,+q: Nat,fuel: Nat) -> Nat:
  A.repeat(q,search(~back,c,q,fuel,0n))

# The tests for an entire stage use only labels and integer parameters.
def check(~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,~side: Nat -> Nat -> Nat,
          +c: K.Cut,+h: Nat,+d: Nat,+ts: R.Labels) -> Bool:
  match c:
    case K.At{+r,+xs}:
      +a: K.Cut = K.At{r,xs}
      stable(~side,xs,h) && (pays(~back,a,d) && W.check(~front,~back,~shift,a,d,ts))


def Ready(+d: Nat,+n: Nat,q: K.Build) -> Type:
  match q:
    case K.NoTable{}: {False{} == True{} : Bool}
    case K.Counted{+ys}: ({List.length(&2,F.Entry,ys) == n : Nat} & {F.cleared(d,ys) == True{} : Bool})

def attach(+d: Nat,+n: Nat,+dup: Bool,+m: Nat,+v: S.Vector,+rest: K.Build,
           h: {fits(dup,m,d) == True{} : Bool},tail: Ready(d,n,rest)) ->
  Ready(d,1n+n,K.attach(dup,m,v,rest)):
  match dup m rest:
    case False{} 1n++p K.Counted{+xs}:
      (len,ok) = tail
      (Equal.cong(Nat,Nat,j => 1n+j,List.length(&2,F.Entry,xs),n,len),
        %Equal.sym(Bool,F.exact(d,p),True{},h) : {(_ && F.cleared(d,xs)) == True{} : Bool}
        ok)
    case False{} 1n+p K.NoTable{}: tail
    case False{} 0n _: h
    case True{} _ _: h

def fill(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
         +c: K.Cut,+d: Nat,+r: Nat,+xs: R.Labels,h: {priced(~back,c,d,xs) == True{} : Bool}) ->
  Ready(d,List.length(&2,Nat,xs),K.populate(~back,~(W.orbit(~f,~front)),r,c,xs)):
  match xs:
    case Nil{}: ({==},h)
    case +x <> +tail:
      +n = K.count(~back,c,x)
      +dup = R.has(x,tail)
      +q = K.populate(~back,~(W.orbit(~f,~front)),r,c,tail)
      +v = W.orbit(~f,~front,r,x)
      +l = List.length(&2,Nat,tail)
      U.both(fits(dup,n,d),priced(~back,c,d,tail),h,Ready(d,1n+l,K.attach(dup,n,v,q)),one => more =>
        attach(d,l,dup,n,v,q,one,fill(~f,~front,~back,c,d,r,tail,more)))

def size(c: K.Cut) -> Nat:
  match c:
    case K.At{_,xs}: List.length(&2,Nat,xs)

def prepare(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
            +c: K.Cut,+d: Nat,h: {pays(~back,c,d) == True{} : Bool}) ->
  Ready(d,size(c),W.build(~f,~front,~back,c)):
  match c:
    case K.At{+r,+xs}: fill(~f,~front,~back,K.At{r,xs},d,r,xs,h)

def Unfolded(+b: Bool,+i: Nat,+ks: J.Steps,+d: Nat,+n: Nat,q: K.Build,+z: Nat) -> Type:
  match q:
    case K.NoTable{}: {False{} == True{} : Bool}
    case K.Counted{+ys}:
      ({T.value(b,i,ks,F.sum(d,ys)) == z : Nat} &
        (F.Weights(d,ys) &
          ({List.length(&2,J.Path,T.paths(F.sum(d,ys))) == n : Nat} &
            M.Le(J.weight(T.paths(F.sum(d,ys))),Nat.mul(n,d)))))

def finish(+b: Bool,+i: Nat,+ks: J.Steps,+d: Nat,+n: Nat,+q: K.Build,+z: Nat,
           h: Ready(d,n,q),measure: @ok:{K.formed(q) == True{} : Bool} ->
             {T.value(b,i,ks,F.sum(d,K.take(q,ok))) == z : Nat}) ->
  Unfolded(b,i,ks,d,n,q,z):
  match q:
    case K.NoTable{}: h
    case K.Counted{+ys}:
      (len,cleared) = h
      +m = List.length(&2,F.Entry,ys)
      %len : Unfolded(b,i,ks,d,_,K.Counted{ys},z)
      M.twice(F.cleared(d,ys),cleared,Unfolded(b,i,ks,d,m,K.Counted{ys},z),one => two =>
        (measure({==}),(F.weights(d,ys,one),(Mass.count(d,ys),Mass.bound(d,ys,F.weights(d,ys,two))))))

# The certificate is independent of both the integrand and the test.
# Extraction gives one path per cut point and controls the sum of
# the absolute coefficients after clearing the common denominator.
def stage(~f: Nat -> S.Vector,~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,
          ~shift: Nat -> Nat -> Nat,~side: Nat -> Nat -> Nat,
          +c: K.Cut,+h: Nat,+d: Nat,+ts: R.Labels,+b: Bool,+i: Nat,+ks: J.Steps,
          ok: {check(~front,~back,~shift,~side,c,h,d,ts) == True{} : Bool}) ->
  Unfolded(b,i,ks,d,size(c),W.build(~f,~front,~back,c),Nat.mul(d,G.total(~f,G.At{b,i,ks},ts))):
  match c:
    case K.At{+r,+xs}:
      +a: K.Cut = K.At{r,xs}
      +q = W.build(~f,~front,~back,a)
      +z = Nat.mul(d,G.total(~f,G.At{b,i,ks},ts))
      +p = pays(~back,a,d)
      +u = W.check(~front,~back,~shift,a,d,ts)
      U.both(stable(~side,xs,h),p && u,ok,Unfolded(b,i,ks,d,size(a),q,z),fixed => pair =>
        U.both(p,u,pair,Unfolded(b,i,ks,d,size(a),q,z),weights => cover =>
          finish(b,i,ks,d,size(a),q,z,prepare(~f,~front,~back,a,d,weights),
            formed => W.unfold(~f,~front,~back,~shift,a,d,ts,b,i,ks,cover,formed))))
