import Base
import ../adder/binary.bend as B
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_descent.bend as E
import ./class_mean.bend as H
import ./paths.bend as N
import ./class_slice.bend as G
import ./jet_chain.bend as J
import ./matrix_linear.bend as L
import ./sign_pair.bend as P

# Two lifts can be compared before choosing the input or the test.
def enter(+k: J.Step,+v: T.Tree) ->
  {T.direct(T.Lift{P.invert(k),v}) == P.opposite(T.direct(T.Lift{k,v})) : S.Vector}:
  match k:
    case J.Jet{_,+m}: P.into(m,T.direct(v))

def leave(+k: J.Step,+u: T.Tree,+v: T.Tree,eq: {T.direct(u) == P.opposite(T.direct(v)) : S.Vector}) ->
  {T.direct(T.Lift{P.invert(k),u}) == T.direct(T.Lift{k,v}) : S.Vector}:
  match k:
    case J.Jet{_,+m}:
      %Equal.sym(S.Vector,T.direct(u),P.opposite(T.direct(v)),eq) :
        {J.apply(P.reverse(m),_) == J.apply(m,T.direct(v)) : S.Vector}
      P.out(m,T.direct(v))

def merge(+u: T.Tree,+v: T.Tree,+x: T.Tree,+y: T.Tree,
          first: {T.direct(u) == T.direct(v) : S.Vector},second: {T.direct(x) == T.direct(y) : S.Vector}) ->
  {T.direct(T.Sum{u,x}) == T.direct(T.Sum{v,y}) : S.Vector}:
  +z = T.direct(T.Sum{u,x})
  %first : {z == L.mix(L.Sum{},_,T.direct(y)) : S.Vector}
  %second : {z == L.mix(L.Sum{},T.direct(u),_) : S.Vector}
  {==}

def push(+k: J.Step,+u: T.Tree,+v: T.Tree,h: {T.direct(u) == T.direct(v) : S.Vector}) ->
  {T.direct(T.Lift{k,u}) == T.direct(T.Lift{k,v}) : S.Vector}:
  match k:
    case J.Jet{_,+m}: Equal.cong(S.Vector,S.Vector,x => J.apply(m,x),T.direct(u),T.direct(v),h)

# Use the same action on every matrix entering the chosen level.
# The certificate mentions only the two families of matrices.
def Incoming(~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,+j: Nat,n: Nat,+x: Nat,+p: Nat,+g: Nat) -> Type:
  match n:
    case 0n: {0n == 0n : Nat}
    case 1n++s:
      ({kernel(x,j,s,p) == P.invert(kernel(x,j,s,g)) : J.Step} & Incoming(~kernel,j,s,x,p,g))

def column(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
           +n: Nat,+pre: T.Levels,+x: Nat,+w: B.Bits,+p: Nat,+g: Nat,ok: Incoming(~kernel,T.depth(pre),n,x,p,g)) ->
  {T.direct(T.column(~seed,~kernel,n <> pre,x,w,p)) ==
    P.opposite(T.direct(T.column(~seed,~kernel,n <> pre,x,w,g))) : S.Vector}:
  match n:
    case 0n: {==}
    case 1n++s:
      (now,rest) = ok
      +k = kernel(x,T.depth(pre),s,g)
      +a = T.column(~seed,~kernel,pre,x,w,s)
      +c = T.column(~seed,~kernel,s <> pre,x,w,p)
      +d = T.column(~seed,~kernel,s <> pre,x,w,g)
      +u = T.direct(T.Lift{k,a})
      +z = P.opposite(L.mix(L.Sum{},u,T.direct(d)))
      +l = T.direct(T.Lift{P.invert(k),a})
      %Equal.sym(J.Step,kernel(x,T.depth(pre),s,p),P.invert(k),now) :
        {L.mix(L.Sum{},T.direct(T.Lift{_,a}),T.direct(c)) == z : S.Vector}
      %P.mix(u,T.direct(d)) : {L.mix(L.Sum{},l,T.direct(c)) == _ : S.Vector}
      %enter(k,a) : {L.mix(L.Sum{},l,T.direct(c)) == L.mix(L.Sum{},_,P.opposite(T.direct(d))) : S.Vector}
      %column(~seed,~kernel,s,pre,x,w,p,g,rest) :
        {L.mix(L.Sum{},l,T.direct(c)) == L.mix(L.Sum{},l,_) : S.Vector}
      {==}

# At the next level, pair each incoming family with its outgoing
# matrix. Subsequent levels may have arbitrary dimensions and kernels.
def Paired(~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
           out: T.Levels,+n: Nat,+j: Nat,+x: Nat,+p: Nat,+g: Nat,h: Nat) -> Type:
  match out:
    case Nil{}:
      (Incoming(~kernel,j,n,x,p,g) & {kernel(x,1n+j,p,h) == P.invert(kernel(x,1n+j,g,h)) : J.Step})
    case 0n <> _: {0n == 0n : Nat}
    case (1n++s) <> +rest:
      (Paired(~kernel,rest,n,j,x,p,g,s) & Paired(~kernel,s <> rest,n,j,x,p,g,h))

def depth(+out: T.Levels,+p: Nat,+g: Nat,+pre: T.Levels) ->
  {T.depth(G.levels(out,p,pre)) == T.depth(G.levels(out,g,pre)) : Nat}:
  match out:
    case Nil{}: {==}
    case _ <> +rest:
      Equal.cong(Nat,Nat,z => 1n+z,T.depth(G.levels(rest,p,pre)),T.depth(G.levels(rest,g,pre)),
        depth(rest,p,g,pre))

def slice(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
          +out: T.Levels,+n: Nat,+pre: T.Levels,+x: Nat,+w: B.Bits,+p: Nat,+g: Nat,+h: Nat,
          ok: Paired(~kernel,out,n,T.depth(pre),x,p,g,h)) ->
  {T.direct(G.slice(~seed,~kernel,out,p,n <> pre,x,w,h)) ==
    T.direct(G.slice(~seed,~kernel,out,g,n <> pre,x,w,h)) : S.Vector}:
  match out:
    case Nil{}:
      (incoming,next) = ok
      +j: Nat = 1n+T.depth(pre)
      +k = kernel(x,j,g,h)
      +u = T.column(~seed,~kernel,n <> pre,x,w,p)
      +v = T.column(~seed,~kernel,n <> pre,x,w,g)
      %Equal.sym(J.Step,kernel(x,j,p,h),P.invert(k),next) :
        {T.direct(T.Lift{_,u}) == T.direct(T.Lift{k,v}) : S.Vector}
      leave(k,u,v,column(~seed,~kernel,n,pre,x,w,p,g,incoming))
    case 0n <> _: {==}
    case (1n++s) <> +rest:
      (above,later) = ok
      +a = T.depth(G.levels(rest,p,n <> pre))
      +b = T.depth(G.levels(rest,g,n <> pre))
      +k = kernel(x,b,s,h)
      +u = G.slice(~seed,~kernel,rest,p,n <> pre,x,w,s)
      +v = G.slice(~seed,~kernel,rest,g,n <> pre,x,w,s)
      +y = G.slice(~seed,~kernel,s <> rest,p,n <> pre,x,w,h)
      +z = G.slice(~seed,~kernel,s <> rest,g,n <> pre,x,w,h)
      %Equal.sym(Nat,a,b,depth(rest,p,g,n <> pre)) :
        {T.direct(T.Sum{T.Lift{kernel(x,_,s,h),u},y}) == T.direct(T.Sum{T.Lift{k,v},z}) : S.Vector}
      merge(T.Lift{k,u},T.Lift{k,v},y,z,
        push(k,u,v,slice(~seed,~kernel,rest,n,pre,x,w,p,g,s,above)),
        slice(~seed,~kernel,s <> rest,n,pre,x,w,p,g,h,later))

# All translations. Their weights enter the calculation but no
# constraint on those weights enters this sign argument.
def All(~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
        +out: T.Levels,+n: Nat,+j: Nat,len: Nat,+x: Nat,+p: Nat,+g: Nat,+h: Nat) -> Type:
  match len:
    case 0n: {0n == 0n : Nat}
    case 1n+d: (Paired(~kernel,out,n,j,x,p,g,h) & All(~kernel,out,n,j,d,1n+x,p,g,h))

def size(ws: T.Support) -> Nat: List.length(&2,B.Bits,ws)

def fixed(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
          +out: T.Levels,+n: Nat,+pre: T.Levels,+ws: T.Support,+x: Nat,+p: Nat,+g: Nat,+h: Nat,
          ok: All(~kernel,out,n,T.depth(pre),size(ws),x,p,g,h)) ->
  {T.direct(G.fixed(~seed,~kernel,out,p,n <> pre,ws,x,h)) ==
    T.direct(G.fixed(~seed,~kernel,out,g,n <> pre,ws,x,h)) : S.Vector}:
  match ws:
    case Nil{}: {==}
    case +w <> +tail:
      (now,rest) = ok
      merge(G.slice(~seed,~kernel,out,p,n <> pre,x,w,h),G.slice(~seed,~kernel,out,g,n <> pre,x,w,h),
        G.fixed(~seed,~kernel,out,p,n <> pre,tail,1n+x,h),G.fixed(~seed,~kernel,out,g,n <> pre,tail,1n+x,h),
        slice(~seed,~kernel,out,n,pre,x,w,p,g,h,now),
        fixed(~seed,~kernel,out,n,pre,tail,1n+x,p,g,h,rest))

def both(+a: Bool,+b: Bool,h: {a == True{} : Bool},k: {b == True{} : Bool}) ->
  {(a && b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},h) : {(_ && b) == True{} : Bool}
  k

def equal(+i: Nat,+u: S.Vector,+v: S.Vector,h: {u == v : S.Vector}) ->
  {H.equal(L.rail(False{},S.at(u,i)),L.rail(True{},S.at(u,i)),L.rail(False{},S.at(v,i)),L.rail(True{},S.at(v,i))) ==
    True{} : Bool}:
  %h : {H.equal(L.rail(False{},S.at(u,i)),L.rail(True{},S.at(u,i)),L.rail(False{},S.at(_,i)),L.rail(True{},S.at(_,i))) == True{} : Bool}
  N.self_eq(Nat.add(L.rail(False{},S.at(u,i)),L.rail(True{},S.at(u,i))))

# A certificate for a family of pairs. It is independent of the
# input function, translation weights and requested coordinate.
def Family(~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,~a: @+k:Nat -> @+g:Nat -> Nat,
           +out: T.Levels,+n: Nat,+j: Nat,+len: Nat,+h: Nat,r: Nat) -> Type:
  match r:
    case 0n: {0n == 0n : Nat}
    case 1n++g:
      ({a(0n,g) == g : Nat} & (All(~kernel,out,n,j,len,0n,a(1n,g),g,h) &
        Family(~kernel,~a,out,n,j,len,h,g)))

def test(+i: Nat,+u: S.Vector,+v: S.Vector) -> Bool:
  H.equal(L.rail(False{},S.at(u,i)),L.rail(True{},S.at(u,i)),L.rail(False{},S.at(v,i)),L.rail(True{},S.at(v,i)))

def joint(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,~a: @+k:Nat -> @+g:Nat -> Nat,
          +out: T.Levels,+n: Nat,+pre: T.Levels,+ws: T.Support,+h: Nat,+i: Nat,+r: Nat,
          ok: Family(~kernel,~a,out,n,T.depth(pre),size(ws),h,r)) ->
  {E.stable(~seed,~kernel,~a,E.At{out,n <> pre,ws,h,i},2n,r) == True{} : Bool}:
  match r:
    case 0n: {==}
    case 1n++g:
      (id,part) = ok
      (now,later) = part
      +u = T.direct(G.fixed(~seed,~kernel,out,a(1n,g),n <> pre,ws,0n,h))
      +v = T.direct(G.fixed(~seed,~kernel,out,g,n <> pre,ws,0n,h))
      +rest = E.stable(~seed,~kernel,~a,E.At{out,n <> pre,ws,h,i},2n,g)
      +l = test(i,u,v)
      +m = test(i,v,v)
      %Equal.sym(Nat,a(0n,g),g,id) :
        {(Nat.is_eq(_,g) && ((l && (test(i,T.direct(G.fixed(~seed,~kernel,out,_,n <> pre,ws,0n,h)),v) && True{})) && rest)) ==
          True{} : Bool}
      both(Nat.is_eq(g,g),(l && (m && True{})) && rest,N.self_eq(g),
        both(l && (m && True{}),rest,
          both(l,m && True{},equal(i,u,v,fixed(~seed,~kernel,out,n,pre,ws,0n,a(1n,g),g,h,now)),
            both(m,True{},equal(i,v,v,{==}),{==})),
          joint(~seed,~kernel,~a,out,n,pre,ws,h,i,g,later)))
