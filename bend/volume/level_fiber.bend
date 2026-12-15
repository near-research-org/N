import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/radix.bend as X
import ./combine.bend as C
import ./inverses.bend as U
import ./lattice.bend as V
import ./paths.bend as P
import ./level_section.bend as S
import ./reindex.bend as R

def Lifts() -> Data: List<&2,X.Digits>

def keys(~action: Nat -> R.Labels -> Nat,+p: B.Bits,+j: Nat,rs: Lifts) -> R.Labels:
  match rs:
    case Nil{}: []
    case w <> tail: S.key(~action,p,j,w) <> keys(~action,p,j,tail)

def valid(+d: Nat,rs: Lifts) -> Bool:
  match rs:
    case Nil{}: True{}
    case +w <> tail: Nat.is_eq(X.width(w),d) && valid(d,tail)

def pick(hit: Bool,w: X.Digits,rest: X.Digits) -> X.Digits:
  match hit:
    case True{}: w
    case False{}: rest

def find(~action: Nat -> R.Labels -> Nat,+p: B.Bits,+j: Nat,+x: Nat,rs: Lifts) -> X.Digits:
  match rs:
    case Nil{}: []
    case +w <> tail:
      pick(Nat.is_eq(x,S.key(~action,p,j,w)),w,find(~action,p,j,x,tail))

def matrix(~source: Nat -> Lifts,~action: Nat -> R.Labels -> Nat,~p: B.Bits,j: Nat,x: Nat) -> X.Digits:
  +k = j
  find(~action,p,k,x,source(k))

# A failed search cannot be used as an empty representative.
# A membership proof is required even when the rank is zero.
def choose(~action: Nat -> R.Labels -> Nat,+p: B.Bits,+j: Nat,+d: Nat,+x: Nat,+w: X.Digits,
           +rest: X.Digits,+hit: Bool,+later: Bool,e: {Nat.is_eq(x,S.key(~action,p,j,w)) == hit : Bool},
           ok: {Nat.is_eq(X.width(w),d) == True{} : Bool},h: {(hit || later) == True{} : Bool},
           k: {later == True{} : Bool} -> {S.fits(~action,p,j,d,x,rest) == True{} : Bool}) ->
  {S.fits(~action,p,j,d,x,pick(hit,w,rest)) == True{} : Bool}:
  match hit:
    case False{}: k(h)
    case True{}:
      +a = S.key(~action,p,j,w)
      S.join(Nat.is_eq(X.width(w),d),Nat.is_eq(a,x),ok,
        %Equal.sym(Nat,x,a,V.equal(x,a,e)) : {Nat.is_eq(a,_) == True{} : Bool}
        P.self_eq(a))

def found(~action: Nat -> R.Labels -> Nat,+p: B.Bits,+j: Nat,+d: Nat,+x: Nat,+rs: Lifts,
          ok: {valid(d,rs) == True{} : Bool},
          h: {R.has(x,keys(~action,p,j,rs)) == True{} : Bool}) ->
  {S.fits(~action,p,j,d,x,find(~action,p,j,x,rs)) == True{} : Bool}:
  match rs:
    case Nil{}: M.impossible({S.fits(~action,p,j,d,x,[]) == True{} : Bool},h)
    case +w <> +tail:
      +z = find(~action,p,j,x,tail)
      +hit = Nat.is_eq(x,S.key(~action,p,j,w))
      +later = R.has(x,keys(~action,p,j,tail))
      U.both(Nat.is_eq(X.width(w),d),valid(d,tail),ok,
        {S.fits(~action,p,j,d,x,pick(hit,w,z)) == True{} : Bool},a => rest =>
        choose(~action,p,j,d,x,w,z,hit,later,{==},a,h,
          b => found(~action,p,j,d,x,tail,rest,b)))

def inside(+ys: R.Labels,xs: R.Labels) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> tail: R.has(x,ys) && inside(ys,tail)

def section(~source: Nat -> Lifts,~action: Nat -> R.Labels -> Nat,~p: B.Bits,+j: Nat,+d: Nat,+xs: C.Points,
            +ok: {valid(d,source(j)) == True{} : Bool},
            h: {inside(keys(~action,p,j,source(j)),S.labels(xs)) == True{} : Bool}) ->
  {S.section(~(matrix(~source,~action,~p)),~action,p,j,d,xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case C.At{+x,_,_} <> +tail:
      +ys = keys(~action,p,j,source(j))
      +a = S.fits(~action,p,j,d,x,matrix(~source,~action,~p,j,x))
      +b = S.section(~(matrix(~source,~action,~p)),~action,p,j,d,tail)
      U.both(R.has(x,ys),inside(ys,S.labels(tail)),h,{(a && b) == True{} : Bool},head => rest =>
        S.join(a,b,found(~action,p,j,d,x,source(j),ok,head),
          section(~source,~action,~p,j,d,tail,ok,rest)))
