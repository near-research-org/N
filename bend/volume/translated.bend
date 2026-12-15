import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./class_chain.bend as T
import ./lattice.bend as V
import ./split_residue.bend as S
import ./unique.bend as U

# A sparse sum with a paired residue label on each term.
# The term itself may include signed matrices, weights and sums.
type Term is Data:
  At{where_: S.Slot,term: T.Tree}
def Terms() -> Data: List<&2,Term>
def build(~f: @+v:T.Tree -> @+i:Nat -> T.Tree,+p: B.Bits,+ms: S.Layout,+v: T.Tree,n: Nat) -> Terms:
  match n:
    case 0n: []
    case 1n++i: At{S.at(p,ms,i),f(v,i)} <> build(~f,p,ms,v,i)
def expand(~f: @+v:T.Tree -> @+i:Nat -> T.Tree,+p: B.Bits,+ms: S.Layout,v: T.Tree) -> Terms:
  build(~f,p,ms,v,S.count(p,ms))

# Select by the two visible coordinates. If the input happens to
# contain duplicates their contributions add, even at zero.
def add(keep: Bool,x: T.Tree,rest: T.Tree) -> T.Tree:
  match keep rest:
    case False{} t: t
    case True{} T.Empty{}: x
    case True{} t: T.Sum{x,t}
def project(+slot: S.Slot,ts: Terms) -> T.Tree:
  match ts:
    case Nil{}: T.Empty{}
    case At{s,x} <> tail: add(S.same(s,slot),x,project(slot,tail))

def size(~f: @+v:T.Tree -> @+i:Nat -> T.Tree,+p: B.Bits,+ms: S.Layout,+v: T.Tree,+n: Nat) ->
  {List.length(&2,Term,build(~f,p,ms,v,n)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+i: Equal.cong(Nat,Nat,x => 1n+x,List.length(&2,Term,build(~f,p,ms,v,i)),i,size(~f,p,ms,v,i))

def below(+x: Nat,+y: Nat,+z: Nat,h: M.Le(1n+x,y),k: M.Le(y,z)) -> M.Le(x,z):
  M.trans(x,1n+x,z,M.more(x,x,M.same(x)),M.trans(1n+x,y,z,h,k))

def miss(~f: @+v:T.Tree -> @+i:Nat -> T.Tree,+p: B.Bits,+ms: S.Layout,+v: T.Tree,+n: Nat,+j: Nat,
         +h: {Nat.is_le(n,j) == True{} : Bool},+b: {Nat.is_le(1n+j,S.count(p,ms)) == True{} : Bool}) ->
  {project(S.at(p,ms,j),build(~f,p,ms,v,n)) == T.Empty{} : T.Tree}:
  match n:
    case 0n: {==}
    case 1n++i:
      +m = S.count(p,ms)
      +u = S.same(S.at(p,ms,i),S.at(p,ms,j))
      +r = project(S.at(p,ms,j),build(~f,p,ms,v,i))
      a = M.trans(1n+i,1n+j,m,M.more(1n+i,j,h),b)
      %Equal.sym(Bool,u,False{},S.apart(p,ms,i,j,a,b,S.less(i,j,h))) : {add(_,f(v,i),r) == T.Empty{} : T.Tree}
      miss(~f,p,ms,v,i,j,below(i,j,j,h,M.same(j)),b)

def top(~f: @+v:T.Tree -> @+i:Nat -> T.Tree,+p: B.Bits,+ms: S.Layout,+v: T.Tree,+i: Nat,
        h: M.Le(1n+i,S.count(p,ms))) ->
  {project(S.at(p,ms,i),build(~f,p,ms,v,1n+i)) == f(v,i) : T.Tree}:
  +a = S.at(p,ms,i)
  +r = project(a,build(~f,p,ms,v,i))
  %Equal.sym(Bool,S.same(a,a),True{},S.self(a)) : {add(_,f(v,i),r) == f(v,i) : T.Tree}
  %Equal.sym(T.Tree,r,T.Empty{},miss(~f,p,ms,v,i,i,M.same(i),h)) : {add(True{},f(v,i),_) == f(v,i) : T.Tree}
  {==}

def earlier(+i: Nat,+j: Nat,h: M.Le(j,i),+ne: {Nat.is_eq(i,j) == False{} : Bool},
            -T: Type,k: {Nat.is_eq(i,j) == False{} : Bool} -> M.Le(1n+j,i) -> T) -> T:
  k(ne,U.sharpen(i,j,h,%Equal.sym(Bool,Nat.is_eq(i,j),False{},ne) : {Bool.not(_) == True{} : Bool} {==}))

def hit(~f: @+v:T.Tree -> @+i:Nat -> T.Tree,+p: B.Bits,+ms: S.Layout,+v: T.Tree,+n: Nat,+j: Nat,
        +h: {Nat.is_le(1n+j,n) == True{} : Bool},+b: {Nat.is_le(n,S.count(p,ms)) == True{} : Bool}) ->
  {project(S.at(p,ms,j),build(~f,p,ms,v,n)) == f(v,j) : T.Tree}:
  match n:
    case 0n: M.impossible({T.Empty{} == f(v,j) : T.Tree},h)
    case 1n++i:
      +m = S.count(p,ms)
      +u = S.same(S.at(p,ms,i),S.at(p,ms,j))
      +r = project(S.at(p,ms,j),build(~f,p,ms,v,i))
      S.decide(Nat.is_eq(i,j),{add(u,f(v,i),r) == f(v,j) : T.Tree},eq =>
        %V.equal(i,j,eq) : {project(S.at(p,ms,_),build(~f,p,ms,v,1n+i)) == f(v,_) : T.Tree}
        top(~f,p,ms,v,i,b),
        no =>
          earlier(i,j,h,no,{add(u,f(v,i),r) == f(v,j) : T.Tree},ne => smaller =>
          %Equal.sym(Bool,u,False{},S.apart(p,ms,i,j,b,M.trans(1n+j,1n+i,m,h,b),ne)) :
            {add(_,f(v,i),r) == f(v,j) : T.Tree}
          hit(~f,p,ms,v,i,j,smaller,below(i,m,m,b,M.same(m)))))

def coefficient(~f: @+v:T.Tree -> @+i:Nat -> T.Tree,+p: B.Bits,+ms: S.Layout,+v: T.Tree,+j: Nat,
                h: M.Le(1n+j,S.count(p,ms))) ->
  {project(S.at(p,ms,j),expand(~f,p,ms,v)) == f(v,j) : T.Tree}:
  hit(~f,p,ms,v,S.count(p,ms),j,h,M.same(S.count(p,ms)))

def vacuum(~f: @+v:T.Tree -> @+i:Nat -> T.Tree,+p: B.Bits,+ms: S.Layout,+v: T.Tree) ->
  {project(S.origin(ms),expand(~f,p,ms,v)) == f(v,0n) : T.Tree}:
  %S.zero(p,ms) : {project(_,expand(~f,p,ms,v)) == f(v,0n) : T.Tree}
  coefficient(~f,p,ms,v,0n,S.positive(p,ms))
