import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./jet_chain.bend as J
import ./matrix_linear.bend as L

# Separate a single intermediate class, keeping both neighboring
# matrices and all other levels. The latest level is first.
def levels(out: T.Levels,n: Nat,pre: T.Levels) -> T.Levels:
  match out:
    case Nil{}: n <> pre
    case k <> rest: k <> levels(rest,n,pre)

def depth(+out: T.Levels,+n: Nat,+pre: T.Levels) ->
  {T.depth(levels(out,1n+n,pre)) == T.depth(levels(out,n,pre)) : Nat}:
  match out:
    case Nil{}: {==}
    case _ <> +rest:
      Equal.cong(Nat,Nat,z => 1n+z,T.depth(levels(rest,1n+n,pre)),T.depth(levels(rest,n,pre)),depth(rest,n,pre))

def slice(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
          +out: T.Levels,+g: Nat,+pre: T.Levels,+x: Nat,+w: B.Bits,+h: Nat) -> T.Tree:
  match out:
    case Nil{}: T.Lift{kernel(x,T.depth(pre),g,h),T.column(~seed,~kernel,pre,x,w,g)}
    case 0n <> _: T.Empty{}
    case (1n++p) <> +rest:
      +k = kernel(x,T.depth(levels(rest,g,pre)),p,h)
      T.Sum{T.Lift{k,slice(~seed,~kernel,rest,g,pre,x,w,p)},slice(~seed,~kernel,p <> rest,g,pre,x,w,h)}

def fixed(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
          +out: T.Levels,+g: Nat,+pre: T.Levels,ws: T.Support,+x: Nat,+h: Nat) -> T.Tree:
  match ws:
    case Nil{}: T.Empty{}
    case w <> tail:
      T.Sum{slice(~seed,~kernel,out,g,pre,x,w,h),fixed(~seed,~kernel,out,g,pre,tail,1n+x,h)}

# These laws hold under an arbitrary remaining sequence of lifts.
def empty(+b: Bool,+i: Nat,+ks: J.Steps) -> {T.value(b,i,ks,T.Empty{}) == 0n : Nat}:
  L.image(L.Scale{B.End{}},b,i,ks,[],[])

def plus(+b: Bool,+i: Nat,+ks: J.Steps,+a: T.Tree,+c: T.Tree) ->
  {T.value(b,i,ks,T.Sum{a,c}) == Nat.add(T.value(b,i,ks,a),T.value(b,i,ks,c)) : Nat}:
  L.image(L.Sum{},b,i,ks,T.direct(a),T.direct(c))

def Split(+b: Bool,+i: Nat,+ks: J.Steps,a: T.Tree,c: T.Tree,d: T.Tree) -> Type:
  {T.value(b,i,ks,a) == Nat.add(T.value(b,i,ks,c),T.value(b,i,ks,d)) : Nat}

def join(+b: Bool,+i: Nat,+ks: J.Steps,+t: T.Tree,+a: T.Tree,+c: T.Tree,+u: T.Tree,+d: T.Tree,+e: T.Tree,
         l: Split(b,i,ks,t,a,c),r: Split(b,i,ks,u,d,e)) ->
  Split(b,i,ks,T.Sum{t,u},T.Sum{a,d},T.Sum{c,e}):
  +x = T.value(b,i,ks,a)
  +y = T.value(b,i,ks,c)
  +z = T.value(b,i,ks,d)
  +w = T.value(b,i,ks,e)
  +p = T.value(b,i,ks,t)
  +q = T.value(b,i,ks,u)
  +s = T.value(b,i,ks,T.Sum{t,u})
  +end = Nat.add(Nat.add(x,z),Nat.add(y,w))
  %Equal.sym(Nat,T.value(b,i,ks,T.Sum{a,d}),Nat.add(x,z),plus(b,i,ks,a,d)) :
    {s == Nat.add(_,T.value(b,i,ks,T.Sum{c,e})) : Nat}
  %Equal.sym(Nat,T.value(b,i,ks,T.Sum{c,e}),Nat.add(y,w),plus(b,i,ks,c,e)) :
    {s == Nat.add(Nat.add(x,z),_) : Nat}
  %Equal.sym(Nat,s,Nat.add(p,q),plus(b,i,ks,t,u)) : {_ == end : Nat}
  %Equal.sym(Nat,p,Nat.add(x,y),l) : {Nat.add(_,q) == end : Nat}
  %Equal.sym(Nat,q,Nat.add(z,w),r) : {Nat.add(Nat.add(x,y),_) == end : Nat}
  P.interchange(x,y,z,w)

def raised(+b: Bool,+i: Nat,+ks: J.Steps,+k: J.Step,+t: T.Tree,+a: T.Tree,+c: T.Tree,
           h: Split(b,i,k <> ks,t,a,c)) ->
  Split(b,i,ks,T.Lift{k,t},T.Lift{k,a},T.Lift{k,c}):
  match k:
    case J.Jet{_,_}: h

def blank(+b: Bool,+i: Nat,+ks: J.Steps) -> Split(b,i,ks,T.Empty{},T.Empty{},T.Empty{}):
  %Equal.sym(Nat,T.value(b,i,ks,T.Empty{}),0n,empty(b,i,ks)) : {_ == Nat.add(_,_) : Nat}
  {==}

def branch(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
           +b: Bool,+i: Nat,+out: T.Levels,+ks: J.Steps,+g: Nat,+pre: T.Levels,+x: Nat,+w: B.Bits,+h: Nat) ->
  Split(b,i,ks,T.column(~seed,~kernel,levels(out,1n+g,pre),x,w,h),
    slice(~seed,~kernel,out,g,pre,x,w,h),T.column(~seed,~kernel,levels(out,g,pre),x,w,h)):
  match out:
    case Nil{}:
      plus(b,i,ks,slice(~seed,~kernel,[],g,pre,x,w,h),T.column(~seed,~kernel,g <> pre,x,w,h))
    case 0n <> _: blank(b,i,ks)
    case (1n++p) <> +rest:
      +ns = levels(rest,1n+g,pre)
      +ms = levels(rest,g,pre)
      +k = kernel(x,T.depth(ms),p,h)
      +t = T.column(~seed,~kernel,ns,x,w,p)
      +a = slice(~seed,~kernel,rest,g,pre,x,w,p)
      +c = T.column(~seed,~kernel,ms,x,w,p)
      +u = T.column(~seed,~kernel,p <> ns,x,w,h)
      +d = slice(~seed,~kernel,p <> rest,g,pre,x,w,h)
      +e = T.column(~seed,~kernel,p <> ms,x,w,h)
      %Equal.sym(Nat,T.depth(ns),T.depth(ms),depth(rest,g,pre)) :
        Split(b,i,ks,T.Sum{T.Lift{kernel(x,_,p,h),t},u},T.Sum{T.Lift{k,a},d},T.Sum{T.Lift{k,c},e})
      join(b,i,ks,T.Lift{k,t},T.Lift{k,a},T.Lift{k,c},u,d,e,
        raised(b,i,ks,k,t,a,c,branch(~seed,~kernel,b,i,rest,k <> ks,g,pre,x,w,p)),
        branch(~seed,~kernel,b,i,p <> rest,ks,g,pre,x,w,h))

def peel(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
         +b: Bool,+i: Nat,+out: T.Levels,+g: Nat,+pre: T.Levels,+ws: T.Support,+x: Nat,+h: Nat) ->
  Split(b,i,[],T.build(~seed,~kernel,levels(out,1n+g,pre),ws,x,h),
    fixed(~seed,~kernel,out,g,pre,ws,x,h),T.build(~seed,~kernel,levels(out,g,pre),ws,x,h)):
  match ws:
    case Nil{}: blank(b,i,[])
    case +w <> +tail:
      +ns = levels(out,1n+g,pre)
      +ms = levels(out,g,pre)
      join(b,i,[],T.column(~seed,~kernel,ns,x,w,h),slice(~seed,~kernel,out,g,pre,x,w,h),
        T.column(~seed,~kernel,ms,x,w,h),T.build(~seed,~kernel,ns,tail,1n+x,h),
        fixed(~seed,~kernel,out,g,pre,tail,1n+x,h),T.build(~seed,~kernel,ms,tail,1n+x,h),
        branch(~seed,~kernel,b,i,out,[],g,pre,x,w,h),peel(~seed,~kernel,b,i,out,g,pre,tail,1n+x,h))

def vanish(+b: Bool,+i: Nat,+ks: J.Steps,+a: T.Tree,+c: T.Tree,
           h: {T.value(b,i,ks,a) == 0n : Nat},k: {T.value(b,i,ks,c) == 0n : Nat}) ->
  {T.value(b,i,ks,T.Sum{a,c}) == 0n : Nat}:
  +s = T.value(b,i,ks,T.Sum{a,c})
  %h : {s == Nat.add(_,0n) : Nat}
  %k : {s == Nat.add(T.value(b,i,ks,a),_) : Nat}
  plus(b,i,ks,a,c)

def lift_zero(+b: Bool,+i: Nat,+ks: J.Steps,+k: J.Step,+v: T.Tree,h: {T.value(b,i,k <> ks,v) == 0n : Nat}) ->
  {T.value(b,i,ks,T.Lift{k,v}) == 0n : Nat}:
  match k:
    case J.Jet{_,_}: h

def no_path(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
            +b: Bool,+i: Nat,+out: T.Levels,+ks: J.Steps,+pre: T.Levels,+x: Nat,+w: B.Bits,+h: Nat) ->
  {T.value(b,i,ks,T.column(~seed,~kernel,levels(out,0n,pre),x,w,h)) == 0n : Nat}:
  match out:
    case Nil{}: empty(b,i,ks)
    case 0n <> _: empty(b,i,ks)
    case (1n++p) <> +rest:
      +ns = levels(rest,0n,pre)
      +k = kernel(x,T.depth(ns),p,h)
      +v = T.column(~seed,~kernel,ns,x,w,p)
      vanish(b,i,ks,T.Lift{k,v},T.column(~seed,~kernel,p <> ns,x,w,h),
        lift_zero(b,i,ks,k,v,no_path(~seed,~kernel,b,i,rest,k <> ks,pre,x,w,p)),
        no_path(~seed,~kernel,b,i,p <> rest,ks,pre,x,w,h))

def zero(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
         +b: Bool,+i: Nat,+out: T.Levels,+pre: T.Levels,+ws: T.Support,+x: Nat,+h: Nat) ->
  {T.value(b,i,[],T.build(~seed,~kernel,levels(out,0n,pre),ws,x,h)) == 0n : Nat}:
  match ws:
    case Nil{}: empty(b,i,[])
    case +w <> +tail:
      +ns = levels(out,0n,pre)
      vanish(b,i,[],T.column(~seed,~kernel,ns,x,w,h),T.build(~seed,~kernel,ns,tail,1n+x,h),
        no_path(~seed,~kernel,b,i,out,[],pre,x,w,h),zero(~seed,~kernel,b,i,out,pre,tail,1n+x,h))
