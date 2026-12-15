import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./cut.bend as K
import ./fixed_sum.bend as F
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./lattice.bend as V
import ./layer_exchange.bend as E
import ./layer_lift.bend as L
import ./reindex.bend as R
import ./sign_orbit.bend as Z

# Each stage pairs its cut labels with their proposed images.
# Stage numbers index the supplied point data.
type Stage is Data:
  At{j: Nat,d: Nat,src: R.Labels,dst: R.Labels}
def Stages() -> Data: List<&2,Stage>
def plan(~point: Nat -> Nat -> C.Point,ls: Stages) -> C.Plan:
  match ls:
    case Nil{}: []
    case At{j,d,xs,_} <> rest: E.layer(~point,j,d,xs) <> plan(~point,rest)
def source(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,ls: Stages,ps: C.Points) -> T.Tree:
  C.build(~f,plan(~point,ls),True{},ps)
def tree(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,ls: Stages) -> T.Tree:
  source(~f,~point,ls,[])

# Only the outermost stage is still in image order here. The
# induction restores the original order inside each branch.
def target(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,ls: Stages,ps: C.Points) -> T.Tree:
  match ls:
    case Nil{}: source(~f,~point,[],ps)
    case At{j,d,_,ys} <> rest:
      C.build(~f,E.layer(~point,j,d,ys) <> plan(~point,rest),True{},ps)

def multiplicity(x: C.Point) -> Nat:
  match x:
    case C.At{_,m,_}: m
def weights(+x: C.Point,+y: C.Point,+d: Nat,
            h: {Nat.is_eq(multiplicity(x),multiplicity(y)) == True{} : Bool}) ->
  {C.weight(d,x) == C.weight(d,y) : B.Bits}:
  match x y:
    case C.At{_,+a,_} C.At{_,+b,_}:
      Equal.cong(Nat,B.Bits,n => K.weight(d,n),a,b,V.equal(a,b,h))

def pairs(~point: Nat -> Nat -> C.Point,+j: Nat,xs: R.Labels,ys: R.Labels) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case x <> tail y <> more:
      Nat.is_eq(multiplicity(point(j,x)),multiplicity(point(j,y))) && pairs(~point,j,tail,more)
    case _ _: False{}
def stable(~point: Nat -> Nat -> C.Point,ls: Stages) -> Bool:
  match ls:
    case Nil{}: True{}
    case At{j,_,+xs,+ys} <> rest: R.perm(ys,xs) && (pairs(~point,j,xs,ys) && stable(~point,rest))

# The action is tested on each full joint input. No coordinate,
# further matrix chain or final sum enters this test.
def leaves(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,+k: J.Step,
           ls: Stages,+ps: C.Points,+qs: C.Points) -> Bool:
  match ls:
    case Nil{}: L.test(k,f(ps),f(qs))
    case At{_,_,Nil{},Nil{}} <> _: True{}
    case At{+j,d,x <> xs,y <> ys} <> +rest:
      leaves(~f,~point,k,rest,point(j,x) <> ps,point(j,y) <> qs) &&
        leaves(~f,~point,k,At{j,d,xs,ys} <> rest,ps,qs)
    case _: False{}
def ready(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,k: J.Step,+ls: Stages) -> Bool:
  C.valid(plan(~point,ls)) && (stable(~point,ls) && leaves(~f,~point,k,ls,[],[]))

def tail_ok(~point: Nat -> Nat -> C.Point,ls: Stages) -> Bool:
  match ls:
    case Nil{}: True{}
    case At{j,_,xs,ys} <> rest: pairs(~point,j,xs,ys) && stable(~point,rest)

def restore(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,+ls: Stages,+qs: C.Points,
            +b: Bool,+i: Nat,+ks: J.Steps,h: {stable(~point,ls) == True{} : Bool}) ->
  {T.value(b,i,ks,target(~f,~point,ls,qs)) == T.value(b,i,ks,source(~f,~point,ls,qs)) : Nat}:
  match ls:
    case Nil{}: {==}
    case At{+j,+d,+xs,+ys} <> +rest:
      +st: Stages = At{j,d,xs,ys} <> rest
      +a = T.value(b,i,ks,target(~f,~point,st,qs))
      +c = T.value(b,i,ks,source(~f,~point,st,qs))
      U.both(R.perm(ys,xs),tail_ok(~point,st),h,{a == c : Nat},perm => _ =>
        E.exchange(~f,~point,j,d,ys,xs,plan(~point,rest),qs,b,i,ks,perm))

def tail(~point: Nat -> Nat -> C.Point,+ls: Stages,h: {stable(~point,ls) == True{} : Bool}) ->
  {tail_ok(~point,ls) == True{} : Bool}:
  match ls:
    case Nil{}: {==}
    case At{+j,+d,+xs,+ys} <> +rest:
      +a = tail_ok(~point,At{j,d,xs,ys} <> rest)
      U.both(R.perm(ys,xs),a,h,{a == True{} : Bool},_ => ok => ok)

def finish(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,
           +ls: Stages,+ps: C.Points,+qs: C.Points,+i: Nat,+k: J.Step,+ks: J.Steps,
           +h: {stable(~point,ls) == True{} : Bool},
           match_rows: F.Related(i,k,ks,source(~f,~point,ls,ps),target(~f,~point,ls,qs))) ->
  F.Related(i,k,ks,source(~f,~point,ls,ps),source(~f,~point,ls,qs)):
  +x = source(~f,~point,ls,ps)
  +y = source(~f,~point,ls,qs)
  +z = target(~f,~point,ls,qs)
  +a = T.value(False{},i,k <> ks,x)
  +b = T.value(True{},i,k <> ks,x)
  %restore(~f,~point,ls,qs,False{},i,ks,h) :
    {Nat.add(a,T.value(True{},i,ks,y)) == Nat.add(_,b) : Nat}
  %restore(~f,~point,ls,qs,True{},i,ks,h) :
    {Nat.add(a,_) == Nat.add(T.value(False{},i,ks,z),b) : Nat}
  match_rows

def Match(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,
          +ls: Stages,ps: C.Points,qs: C.Points,i: Nat,k: J.Step,ks: J.Steps) -> Type:
  F.Related(i,k,ks,source(~f,~point,ls,ps),target(~f,~point,ls,qs))

def step(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,
         +ls: Stages,+ps: C.Points,+qs: C.Points,+i: Nat,+k: J.Step,+ks: J.Steps,
         h: {tail_ok(~point,ls) == True{} : Bool},ok: {leaves(~f,~point,k,ls,ps,qs) == True{} : Bool}) ->
  Match(~f,~point,ls,ps,qs,i,k,ks):
  match ls:
    case Nil{}: L.leaf(i,k,ks,f(ps),f(qs),ok)
    case At{_,_,Nil{},Nil{}} <> _: L.empty(i,k,ks)
    case At{+j,+d,Nil{},+y <> +ys} <> +rest:
      M.impossible(Match(~f,~point,At{j,d,[],y <> ys} <> rest,ps,qs,i,k,ks),ok)
    case At{+j,+d,+x <> +xs,Nil{}} <> +rest:
      M.impossible(Match(~f,~point,At{j,d,x <> xs,[]} <> rest,ps,qs,i,k,ks),ok)
    case At{+j,+d,+x <> +xs,+y <> +ys} <> +rest:
      +st: Stages = At{j,d,x <> xs,y <> ys} <> rest
      +later: Stages = At{j,d,xs,ys} <> rest
      +a = point(j,x)
      +b = point(j,y)
      +p: C.Points = a <> ps
      +q: C.Points = b <> qs
      +g = leaves(~f,~point,k,rest,p,q)
      +r = leaves(~f,~point,k,later,ps,qs)
      +u = Nat.is_eq(multiplicity(a),multiplicity(b))
      +v = pairs(~point,j,xs,ys)
      +w = stable(~point,rest)
      U.both(u && v,w,h,Match(~f,~point,st,ps,qs,i,k,ks),axes => whole =>
        U.both(u,v,axes,Match(~f,~point,st,ps,qs,i,k,ks),eq => rem =>
        U.both(g,r,ok,Match(~f,~point,st,ps,qs,i,k,ks),child => row =>
        M.twice(w,whole,Match(~f,~point,st,ps,qs,i,k,ks),left => right =>
        M.twice(w,left,Match(~f,~point,st,ps,qs,i,k,ks),perm => inner =>
          L.join(i,k,ks,C.weight(d,a),C.weight(d,b),
            source(~f,~point,rest,p),source(~f,~point,rest,q),
            source(~f,~point,later,ps),target(~f,~point,later,qs),
            weights(a,b,d,eq),
            finish(~f,~point,rest,p,q,i,k,ks,perm,
              step(~f,~point,rest,p,q,i,k,ks,tail(~point,rest,inner),child)),
            step(~f,~point,later,ps,qs,i,k,ks,
              %Equal.sym(Bool,v,True{},rem) : {(_ && w) == True{} : Bool} right,row)))))))

def fixed(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,
          +ls: Stages,+i: Nat,+k: J.Step,+ks: J.Steps,
          +stable_all: {stable(~point,ls) == True{} : Bool},
          ok: {leaves(~f,~point,k,ls,[],[]) == True{} : Bool}) ->
  F.Related(i,k,ks,tree(~f,~point,ls),tree(~f,~point,ls)):
  finish(~f,~point,ls,[],[],i,k,ks,stable_all,
    step(~f,~point,ls,[],[],i,k,ks,tail(~point,ls,stable_all),ok))

def checked(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,
            +ls: Stages,+i: Nat,+k: J.Step,+ks: J.Steps,h: {ready(~f,~point,k,ls) == True{} : Bool}) ->
  F.Related(i,k,ks,tree(~f,~point,ls),tree(~f,~point,ls)):
  +t = tree(~f,~point,ls)
  +a = stable(~point,ls)
  +b = leaves(~f,~point,k,ls,[],[])
  U.both(C.valid(plan(~point,ls)),a && b,h,F.Related(i,k,ks,t,t),_ => certificate =>
    U.both(a,b,certificate,F.Related(i,k,ks,t,t),perm => ok => fixed(~f,~point,ls,i,k,ks,perm,ok)))

def invariant(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,
              +ls: Stages,+i: Nat,+k: J.Step,+ks: J.Steps,h: {ready(~f,~point,k,ls) == True{} : Bool}) ->
  {F.observe(i,k <> ks,tree(~f,~point,ls)) == F.observe(i,ks,tree(~f,~point,ls)) : Z.Atom}:
  F.unchanged(i,k,ks,tree(~f,~point,ls),checked(~f,~point,ls,i,k,ks,h))
