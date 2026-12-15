import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/positive.bend as N
import ./class_chain.bend as T
import ./jet_chain.bend as J
import ./reindex.bend as R
import ./split_residue.bend as S
import ./translate_rank.bend as Z
import ./translated.bend as U

# Keep the residue labels until a projection or a linear sum is requested.
# Each residue may carry a different chain of signed linear maps.
def lift(ks: J.Steps,t: T.Tree) -> T.Tree:
  match ks:
    case Nil{}: t
    case k <> tail: lift(tail,T.Lift{k,t})
def term(~ops: Nat -> J.Steps,+t: T.Tree,+i: Nat) -> T.Tree:
  lift(ops(i),t)
def expand(~ops: Nat -> J.Steps,p: B.Bits,ms: S.Layout,t: T.Tree) -> U.Terms:
  U.expand(~(term(~ops)),p,ms,t)
def project(ms: S.Layout,ts: U.Terms) -> T.Tree:
  U.project(S.origin(ms),ts)
def restore(~ops: Nat -> J.Steps,p: B.Bits,+ms: S.Layout,ts: U.Terms) -> U.Terms:
  expand(~ops,p,ms,project(ms,ts))
def recover(~ops: Nat -> J.Steps,+p: B.Bits,+ms: S.Layout,+t: T.Tree,h: {ops(0n) == [] : J.Steps}) ->
  {project(ms,expand(~ops,p,ms,t)) == t : T.Tree}:
  %h : {project(ms,expand(~ops,p,ms,t)) == lift(_,t) : T.Tree}
  U.vacuum(~(term(~ops)),p,ms,t)
def fixed(~ops: Nat -> J.Steps,+p: B.Bits,+ms: S.Layout,+t: T.Tree,h: {ops(0n) == [] : J.Steps}) ->
  {restore(~ops,p,ms,expand(~ops,p,ms,t)) == expand(~ops,p,ms,t) : U.Terms}:
  %recover(~ops,p,ms,t,h) :
    {restore(~ops,p,ms,expand(~ops,p,ms,t)) == expand(~ops,p,ms,_) : U.Terms}
  {==}
def idempotent(~ops: Nat -> J.Steps,+p: B.Bits,+ms: S.Layout,+ts: U.Terms,h: {ops(0n) == [] : J.Steps}) ->
  {restore(~ops,p,ms,restore(~ops,p,ms,ts)) == restore(~ops,p,ms,ts) : U.Terms}:
  fixed(~ops,p,ms,project(ms,ts),h)

# Collapse the labelled sum into an ordinary tree of matrix paths.
def sum(ts: U.Terms) -> T.Tree:
  match ts:
    case Nil{}: T.Empty{}
    case U.At{_,x} <> tail: T.Sum{x,sum(tail)}
def part(~ops: Nat -> J.Steps,p: B.Bits,ms: S.Layout,t: T.Tree,n: Nat) -> T.Tree:
  sum(U.build(~(term(~ops)),p,ms,t,n))

def cost(+b: Bool,+ks: J.Steps,+t: T.Tree) -> {T.total(b,lift(ks,t)) == T.total(b,t) : Nat}:
  match ks:
    case Nil{}: {==}
    case +k <> +tail: cost(b,tail,T.Lift{k,t})
def total(~ops: Nat -> J.Steps,+p: B.Bits,+ms: S.Layout,+t: T.Tree,+n: Nat,+b: Bool) ->
  {T.total(b,part(~ops,p,ms,t,n)) == Nat.mul(n,T.total(b,t)) : Nat}:
  match n:
    case 0n: {==}
    case 1n++j:
      +l = T.total(b,part(~ops,p,ms,t,1n+j))
      +x = T.total(b,term(~ops,t,j))
      %cost(b,ops(j),t) : {l == Nat.add(_,Nat.mul(j,T.total(b,t))) : Nat}
      %total(~ops,p,ms,t,j,b) : {l == Nat.add(x,_) : Nat}
      {==}

def paths(+b: Bool,+t: T.Tree) -> {T.amount(b,T.paths(t)) == T.total(b,t) : Nat}:
  match b:
    case False{}:
      %P.zero(T.total(False{},t)) : {T.amount(False{},T.paths(t)) == _ : Nat}
      T.added(t,False{},[],[])
    case True{}:
      %P.zero(T.total(True{},t)) : {T.amount(True{},T.paths(t)) == _ : Nat}
      T.added(t,True{},[],[])

def exact(~ops: Nat -> J.Steps,+p: B.Bits,+ms: S.Layout,+t: T.Tree,+b: Bool) ->
  {T.amount(b,T.paths(sum(expand(~ops,p,ms,t)))) == Nat.mul(S.count(p,ms),T.amount(b,T.paths(t))) : Nat}:
  +n = S.count(p,ms)
  +u = sum(expand(~ops,p,ms,t))
  %Equal.sym(Nat,T.amount(b,T.paths(t)),T.total(b,t),paths(b,t)) :
    {T.amount(b,T.paths(u)) == Nat.mul(n,_) : Nat}
  %total(~ops,p,ms,t,n,b) :
    {T.amount(b,T.paths(u)) == _ : Nat}
  paths(b,u)

def limit(~ops: Nat -> J.Steps,+p: B.Bits,+places: S.Layout,+rs: R.Labels,+cap: Nat,+t: T.Tree,+b: Bool,
          h: {Z.fits(cap,rs) == True{} : Bool}) ->
  M.Le(T.amount(b,T.paths(sum(expand(~ops,p,Z.layout(places,rs),t)))),
    Nat.mul(N.repeat(N.repeat(N.value(p),Nat.mul(S.width(places),cap)),Z.length(rs)),T.amount(b,T.paths(t)))):
  +ms = Z.layout(places,rs)
  +a = T.amount(b,T.paths(t))
  +n = S.count(p,ms)
  +u = N.repeat(N.repeat(N.value(p),Nat.mul(S.width(places),cap)),Z.length(rs))
  +v = T.amount(b,T.paths(sum(expand(~ops,p,ms,t))))
  %Equal.sym(Nat,v,Nat.mul(n,a),exact(~ops,p,ms,t,b)) : M.Le(_,Nat.mul(u,a))
  M.product(n,u,a,a,Z.bound(p,places,rs,cap,h),M.same(a))
