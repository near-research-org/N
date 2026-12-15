import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/positive.bend as N
import ../math/radix.bend as X
import ../math/reduce_again.bend as A
import ../primes/euclid.bend as E
import ./class_chain.bend as T
import ./jet_chain.bend as J
import ./split_residue.bend as S
import ./translated.bend as U
import ./vacuum.bend as V

# Test local lattice membership by dividing the actual numerator
# r + k*N. Every position and either side can use its own offset.
def numerator(+p: B.Bits,k: Nat,r: Nat) -> B.Bits:
  B.encode(Nat.add(r,Nat.mul(k,N.value(p))))
def residue(+p: B.Bits,k: Nat,r: Nat) -> Nat:
  X.digit(numerator(p,k,r),p)
def digit(+p: B.Bits,+k: Nat,+r: Nat,h: M.Le(r,B.value(p))) ->
  {residue(p,k,r) == r : Nat}:
  +z = numerator(p,k,r)
  +x = X.digit(z,p)
  +q = B.value(X.quotient(z,p))
  +n = N.value(p)
  A.first(x,r,q,k,X.split(B.value(p),q,k,x,r,E.remainder_bound(z,p),h,
    %P.encode(Nat.add(r,Nat.mul(k,n))) : {Nat.add(x,Nat.mul(q,n)) == _ : Nat}
    E.exact(z,p)))

def reduce(~base: Nat -> Bool -> Nat,+p: B.Bits,s: S.Slot,+j: Nat) -> S.Slot:
  match s:
    case S.End{}: S.End{}
    case S.Cell{a,b,xs}:
      S.Cell{residue(p,base(j,False{}),a),residue(p,base(j,True{}),b),reduce(~base,p,xs,1n+j)}
def identity(~base: Nat -> Bool -> Nat,+p: B.Bits,+ms: S.Layout,+xs: X.Digits,+j: Nat) ->
  {reduce(~base,p,S.split(p,ms,xs),j) == S.split(p,ms,xs) : S.Slot}:
  match ms xs:
    case Nil{} _: {==}
    case _ <> _ Nil{}: {==}
    case False{} <> +tail +x <> +rest:
      +s = S.split(p,tail,rest)
      +a = X.digit(x,p)
      +l = reduce(~base,p,S.Cell{a,0n,s},j)
      %digit(p,base(j,False{}),a,E.remainder_bound(x,p)) : {l == S.Cell{_,0n,s} : S.Slot}
      %digit(p,base(j,True{}),0n,M.zero(B.value(p))) : {l == S.Cell{residue(p,base(j,False{}),a),_,s} : S.Slot}
      %identity(~base,p,tail,rest,1n+j) :
        {l == S.Cell{residue(p,base(j,False{}),a),residue(p,base(j,True{}),0n),_} : S.Slot}
      {==}
    case True{} <> +tail +x <> +rest:
      +s = S.split(p,tail,rest)
      +a = X.digit(x,p)
      +l = reduce(~base,p,S.Cell{0n,a,s},j)
      %digit(p,base(j,False{}),0n,M.zero(B.value(p))) : {l == S.Cell{_,a,s} : S.Slot}
      %digit(p,base(j,True{}),a,E.remainder_bound(x,p)) : {l == S.Cell{residue(p,base(j,False{}),0n),_,s} : S.Slot}
      %identity(~base,p,tail,rest,1n+j) :
        {l == S.Cell{residue(p,base(j,False{}),0n),residue(p,base(j,True{}),a),_} : S.Slot}
      {==}

def project(~base: Nat -> Bool -> Nat,+p: B.Bits,+target: S.Slot,ts: U.Terms) -> T.Tree:
  match ts:
    case Nil{}: T.Empty{}
    case U.At{s,x} <> tail:
      U.add(S.same(reduce(~base,p,s,0n),target),x,project(~base,p,target,tail))
def same(~base: Nat -> Bool -> Nat,~f: @+v:T.Tree -> @+i:Nat -> T.Tree,+p: B.Bits,
         +ms: S.Layout,+t: T.Tree,+target: S.Slot,+n: Nat) ->
  {project(~base,p,target,U.build(~f,p,ms,t,n)) == U.project(target,U.build(~f,p,ms,t,n)) : T.Tree}:
  match n:
    case 0n: {==}
    case 1n++i:
      +l = project(~base,p,target,U.build(~f,p,ms,t,1n+i))
      +r = U.project(target,U.build(~f,p,ms,t,i))
      +s = S.at(p,ms,i)
      %identity(~base,p,ms,X.expand(p,S.width(ms),B.encode(i)),0n) :
        {l == U.add(S.same(_,target),f(t,i),r) : T.Tree}
      %same(~base,~f,p,ms,t,target,i) :
        {l == U.add(S.same(reduce(~base,p,s,0n),target),f(t,i),_) : T.Tree}
      {==}

def vacuum(~base: Nat -> Bool -> Nat,~ops: Nat -> J.Steps,+p: B.Bits,+ms: S.Layout,+t: T.Tree,
           h: {ops(0n) == [] : J.Steps}) ->
  {project(~base,p,S.origin(ms),V.expand(~ops,p,ms,t)) == t : T.Tree}:
  +ts = V.expand(~ops,p,ms,t)
  %V.recover(~ops,p,ms,t,h) : {project(~base,p,S.origin(ms),ts) == _ : T.Tree}
  same(~base,~(V.term(~ops)),p,ms,t,S.origin(ms),S.count(p,ms))
