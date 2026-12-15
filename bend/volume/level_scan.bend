import Base
import ../adder/binary.bend as B
import ./combine.bend as C
import ./cut.bend as K
import ./inverses.bend as U
import ./level_fiber.bend as F
import ./plan_bound.bend as H
import ./level_rank.bend as D
import ./level_section.bend as S
import ./reindex.bend as R
import ./scan_unique.bend as A
import ./stage_cut.bend as T
import ./unique.bend as V

# Before running a scan, check where the subgroup sends the
# candidates. No comparison of representatives is required.
def orbit(~side: Nat -> Nat -> Nat,+ys: R.Labels,+t: Nat,h: Nat) -> Bool:
  match h:
    case 0n: True{}
    case 1n++j: R.has(side(j,t),ys) && orbit(~side,ys,t,j)
def stays(~side: Nat -> Nat -> Nat,+ys: R.Labels,+h: Nat,ts: R.Labels) -> Bool:
  match ts:
    case Nil{}: True{}
    case t <> tail: orbit(~side,ys,t,h) && stays(~side,ys,h,tail)

def insert(+dup: Bool,+ys: R.Labels,+x: Nat,+xs: R.Labels,
           a: {R.has(x,ys) == True{} : Bool},b: {F.inside(ys,xs) == True{} : Bool}) ->
  {F.inside(ys,T.insert(dup,x,xs)) == True{} : Bool}:
  match dup:
    case True{}: b
    case False{}: S.join(R.has(x,ys),F.inside(ys,xs),a,b)

def close(~side: Nat -> Nat -> Nat,+ys: R.Labels,+t: Nat,+h: Nat,+xs: R.Labels,
          a: {orbit(~side,ys,t,h) == True{} : Bool},b: {F.inside(ys,xs) == True{} : Bool}) ->
  {F.inside(ys,T.close(~side,t,h,xs)) == True{} : Bool}:
  match h:
    case 0n: b
    case 1n++j:
      +x = side(j,t)
      +dup = R.has(x,xs)
      +next = T.insert(dup,x,xs)
      U.both(R.has(x,ys),orbit(~side,ys,t,j),a,{F.inside(ys,T.close(~side,t,j,next)) == True{} : Bool},
        one => rest => close(~side,ys,t,j,next,rest,insert(dup,ys,x,xs,one,b)))

def choose(~side: Nat -> Nat -> Nat,+ys: R.Labels,+n: Nat,+t: Nat,+h: Nat,+xs: R.Labels,
           a: {orbit(~side,ys,t,h) == True{} : Bool},b: {F.inside(ys,xs) == True{} : Bool}) ->
  {F.inside(ys,T.choose(~side,n,h,t,xs)) == True{} : Bool}:
  match n:
    case 0n: close(~side,ys,t,h,xs,a,b)
    case 1n+_: b

def scan(~back: Nat -> Nat -> Nat,~side: Nat -> Nat -> Nat,
         +ys: R.Labels,+r: Nat,+h: Nat,+ts: R.Labels,+xs: R.Labels,
         a: {stays(~side,ys,h,ts) == True{} : Bool},b: {F.inside(ys,xs) == True{} : Bool}) ->
  {F.inside(ys,T.scan(~back,~side,r,h,ts,xs)) == True{} : Bool}:
  match ts:
    case Nil{}: b
    case +t <> +tail:
      +n = K.count(~back,K.At{r,xs},t)
      +next = T.choose(~side,n,h,t,xs)
      U.both(orbit(~side,ys,t,h),stays(~side,ys,h,tail),a,
        {F.inside(ys,T.scan(~back,~side,r,h,tail,next)) == True{} : Bool},one => rest =>
        scan(~back,~side,ys,r,h,tail,next,rest,choose(~side,ys,n,t,h,xs,one,b)))

def labels(~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,+c: K.Cut,+r: Nat,+xs: R.Labels) ->
  {S.labels(C.points(~front,~back,c,r,xs)) == xs : R.Labels}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      %labels(~front,~back,c,r,tail) :
        {S.labels(C.points(~front,~back,c,r,x <> tail)) == x <> _ : R.Labels}
      {==}

def points(~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,~side: Nat -> Nat -> Nat,
           +r: Nat,h: Nat,ts: R.Labels) -> C.Points:
  +xs = T.scan(~back,~side,r,h,ts,[])
  C.points(~front,~back,K.At{r,xs},r,xs)

def ready(~source: Nat -> F.Lifts,~action: Nat -> R.Labels -> Nat,~side: Nat -> Nat -> Nat,
          p: B.Bits,+j: Nat,n: Nat,h: Nat,ts: R.Labels) -> Bool:
  +rs = source(j)
  F.valid(D.square(n),rs) && stays(~side,F.keys(~action,p,j,rs),h,ts)

# A new stage can use different maps from those of the earlier scans.
# Its position in the plan determines the size of its matrices.
def extend(~source: Nat -> F.Lifts,~action: Nat -> R.Labels -> Nat,~p: B.Bits,
           ~front: Nat -> Nat -> Nat,~back: Nat -> Nat -> Nat,~side: Nat -> Nat -> Nat,
           +initial: Nat,+block: Nat,+r: Nat,+h: Nat,+ts: R.Labels,+den: Nat,+ls: C.Plan,
           ok: {ready(~source,~action,~side,p,H.depth(ls),D.rank(initial,block,H.depth(ls)),h,ts) == True{} : Bool},
           tail: {S.valid(~(F.matrix(~source,~action,~p)),~action,p,initial,block,ls) == True{} : Bool}) ->
  {S.valid(~(F.matrix(~source,~action,~p)),~action,p,initial,block,
           C.Cut{den,points(~front,~back,~side,r,h,ts)} <> ls) == True{} : Bool}:
  +j = H.depth(ls)
  +d = D.square(D.rank(initial,block,j))
  +ys = F.keys(~action,p,j,source(j))
  +xs = T.scan(~back,~side,r,h,ts,[])
  +ps = points(~front,~back,~side,r,h,ts)
  +a = S.section(~(F.matrix(~source,~action,~p)),~action,p,j,d,ps)
  +b = V.unique(S.labels(ps))
  +c = S.valid(~(F.matrix(~source,~action,~p)),~action,p,initial,block,ls)
  U.both(F.valid(d,source(j)),stays(~side,ys,h,ts),ok,
    {(a && (b && c)) == True{} : Bool},dim => closed =>
    S.join(a,b && c,
      F.section(~source,~action,~p,j,d,ps,dim,
        %Equal.sym(R.Labels,S.labels(ps),xs,labels(~front,~back,K.At{r,xs},r,xs)) :
          {F.inside(ys,_) == True{} : Bool}
        scan(~back,~side,ys,r,h,ts,[],closed,{==})),
      S.join(b,c,
        %Equal.sym(R.Labels,S.labels(ps),xs,labels(~front,~back,K.At{r,xs},r,xs)) :
          {V.unique(_) == True{} : Bool}
        A.selected(~back,~side,r,h,ts),tail)))
