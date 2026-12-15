import Base
import ../adder/binary.bend as B
import ./action_word.bend as W
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_slice.bend as G
import ./combine.bend as C
import ./jet_chain.bend as J
import ./plan_action.bend as P
import ./rail_balance.bend as D
import ./split_residue.bend as R
import ./vacuum.bend as V

# A generator certificate contains a stage list and two checked
# equalities. Reuse it at each translation, with a different suffix.
def copy(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,
         +ls: C.Plan,+k: J.Step,+us: J.Steps,+ps: P.Stages,
         +same: {P.plan(~point,ps) == ls : C.Plan},+ok: {P.ready(~f,~point,k,ps) == True{} : Bool},
         x: W.Valid(~f,~point,ls,us),y: W.Valid(~f,~point,ls,us),-A: Type,
         next: W.Valid(~f,~point,ls,k <> us) -> W.Valid(~f,~point,ls,k <> us) -> A) -> A:
  next((ps,(same,(ok,x))),(ps,(same,(ok,y))))

def fork(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,+ls: C.Plan,+us: J.Steps,
         h: W.Valid(~f,~point,ls,us),-A: Type,
         next: W.Valid(~f,~point,ls,us) -> W.Valid(~f,~point,ls,us) -> A) -> A:
  match us:
    case Nil{}: next({==},{==})
    case +k <> +tail:
      (+ps,pair) = h
      (same,rest) = pair
      (ok,more) = rest
      fork(~f,~point,ls,tail,more,A,x => y => copy(~f,~point,ls,k,tail,ps,same,ok,x,y,A,next))

def value(+b: Bool,+i: Nat,+ks: J.Steps,+us: J.Steps,+t: T.Tree) ->
  {T.value(b,i,ks,V.lift(us,t)) == T.value(b,i,W.prepend(us,ks),t) : Nat}:
  match us:
    case Nil{}: {==}
    case J.Jet{+m,+a} <> +tail: value(b,i,ks,tail,T.Lift{J.Jet{m,a},t})

def Same(+i: Nat,+ks: J.Steps,+x: T.Tree,+y: T.Tree) -> Type:
  D.Same(T.value(False{},i,ks,x),T.value(True{},i,ks,x),T.value(False{},i,ks,y),T.value(True{},i,ks,y))

def before(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,+ls: C.Plan,+us: J.Steps,
           +i: Nat,+ks: J.Steps,h: W.Valid(~f,~point,ls,us)) ->
  Same(i,ks,V.lift(us,C.flat(~f,ls)),C.flat(~f,ls)):
  +t = C.flat(~f,ls)
  +x = V.lift(us,t)
  +vs = W.prepend(us,ks)
  %Equal.sym(Nat,T.value(False{},i,ks,x),T.value(False{},i,vs,t),value(False{},i,ks,us,t)) :
    D.Same(_,T.value(True{},i,ks,x),T.value(False{},i,ks,t),T.value(True{},i,ks,t))
  %Equal.sym(Nat,T.value(True{},i,ks,x),T.value(True{},i,vs,t),value(True{},i,ks,us,t)) :
    D.Same(T.value(False{},i,vs,t),_,T.value(False{},i,ks,t),T.value(True{},i,ks,t))
  W.fixed(~f,~point,ls,us,i,ks,h)

def carry(+i: Nat,+ks: J.Steps,+x: T.Tree,+y: T.Tree,+vs: J.Steps,h: Same(i,W.prepend(vs,ks),x,y)) ->
  Same(i,ks,V.lift(vs,x),V.lift(vs,y)):
  +ws = W.prepend(vs,ks)
  +u = V.lift(vs,x)
  +v = V.lift(vs,y)
  +a = T.value(False{},i,ws,x)
  +b = T.value(True{},i,ws,x)
  +c = T.value(False{},i,ws,y)
  +d = T.value(True{},i,ws,y)
  %Equal.sym(Nat,T.value(False{},i,ks,u),a,value(False{},i,ks,vs,x)) :
    D.Same(_,T.value(True{},i,ks,u),T.value(False{},i,ks,v),T.value(True{},i,ks,v))
  %Equal.sym(Nat,T.value(True{},i,ks,u),b,value(True{},i,ks,vs,x)) :
    D.Same(a,_,T.value(False{},i,ks,v),T.value(True{},i,ks,v))
  %Equal.sym(Nat,T.value(False{},i,ks,v),c,value(False{},i,ks,vs,y)) : D.Same(a,b,_,T.value(True{},i,ks,v))
  %Equal.sym(Nat,T.value(True{},i,ks,v),d,value(True{},i,ks,vs,y)) : D.Same(a,b,c,_)
  h

def pair(+i: Nat,+ks: J.Steps,+x: T.Tree,+y: T.Tree,+u: T.Tree,+v: T.Tree,
         h: Same(i,ks,x,y),g: Same(i,ks,u,v)) -> Same(i,ks,T.Sum{x,u},T.Sum{y,v}):
  +a = T.value(False{},i,ks,x)
  +b = T.value(True{},i,ks,x)
  +c = T.value(False{},i,ks,y)
  +d = T.value(True{},i,ks,y)
  +e = T.value(False{},i,ks,u)
  +f = T.value(True{},i,ks,u)
  +l = T.value(False{},i,ks,v)
  +r = T.value(True{},i,ks,v)
  +s = T.value(True{},i,ks,T.Sum{x,u})
  +t = T.value(False{},i,ks,T.Sum{y,v})
  +z = T.value(True{},i,ks,T.Sum{y,v})
  %Equal.sym(Nat,T.value(False{},i,ks,T.Sum{x,u}),Nat.add(a,e),G.plus(False{},i,ks,x,u)) : D.Same(_,s,t,z)
  %Equal.sym(Nat,s,Nat.add(b,f),G.plus(True{},i,ks,x,u)) : D.Same(Nat.add(a,e),_,t,z)
  %Equal.sym(Nat,t,Nat.add(c,l),G.plus(False{},i,ks,y,v)) : D.Same(Nat.add(a,e),Nat.add(b,f),_,z)
  %Equal.sym(Nat,z,Nat.add(d,r),G.plus(True{},i,ks,y,v)) : D.Same(Nat.add(a,e),Nat.add(b,f),Nat.add(c,l),_)
  D.add(a,b,c,d,e,f,l,r,h,g)

# The word acts on the input to every translation. Its matrices
# need not commute with the residue-dependent matrices.
def all(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,~ops: Nat -> J.Steps,
        +p: B.Bits,+ms: R.Layout,+ls: C.Plan,+us: J.Steps,+i: Nat,+ks: J.Steps,+n: Nat,
        h: W.Valid(~f,~point,ls,us)) ->
  Same(i,ks,V.part(~ops,p,ms,V.lift(us,C.flat(~f,ls)),n),V.part(~ops,p,ms,C.flat(~f,ls),n)):
  match n:
    case 0n: {==}
    case 1n++j:
      +y = C.flat(~f,ls)
      +x = V.lift(us,y)
      +u = V.part(~ops,p,ms,x,j)
      +v = V.part(~ops,p,ms,y,j)
      +z = V.lift(ops(j),x)
      +w = V.lift(ops(j),y)
      fork(~f,~point,ls,us,h,Same(i,ks,T.Sum{z,u},T.Sum{w,v}),one => more =>
        pair(i,ks,z,w,u,v,
          carry(i,ks,x,y,ops(j),before(~f,~point,ls,us,i,W.prepend(ops(j),ks),one)),
          all(~f,~point,~ops,p,ms,ls,us,i,ks,j,more)))
