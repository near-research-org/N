import Base
import ../adder/binary.bend as B
import ../adder/check.bend as A

# A word is an ordered sequence of variable IDs. Constants use the empty word.
# Keeping the order proves identities even for noncommuting variables.
type Terms is Data:
  End{}
  Term{word: List<&2,Nat>, count: Nat, rest: Terms}

type Poly is Data:
  Diff{plus: Terms, minus: Terms}

def x(i: Nat) -> Poly:
  Diff{Term{[i],1n,End{}},End{}}

def k(n: Nat) -> Poly:
  Diff{Term{[],n,End{}},End{}}

def first(c: Cmp, rest: Cmp) -> Cmp:
  match c:
    case EQ{}: rest
    case o: o

def cmp(a: List<&2,Nat>, b: List<&2,Nat>) -> Cmp:
  match a b:
    case Nil{} Nil{}: EQ{}
    case Nil{} _ : LT{}
    case _ Nil{}: GT{}
    case i <> u j <> v:
      first(Nat.cmp(i,j),cmp(u,v))

def place(c: Cmp, w: List<&2,Nat>, m: Nat, v: List<&2,Nat>, n: Nat, vs: Terms, more: Terms) -> Terms:
  match c:
    case LT{}: Term{w,m,Term{v,n,vs}}
    case EQ{}: Term{w,B.value(B.add(B.encode(m),B.encode(n))),vs}
    case GT{}: Term{v,n,more}

def insert(+w: List<&2,Nat>, +m: Nat, +ts: Terms) -> Terms:
  match ts:
    case End{}: Term{w,m,End{}}
    case Term{v,n,vs}:
      place(cmp(w,v),w,m,v,n,vs,insert(w,m,vs))

def merge(a: Terms, b: Terms) -> Terms:
  match a:
    case End{}: b
    case Term{w,m,ws}: insert(w,m,merge(ws,b))

def row(+w: List<&2,Nat>, +m: Nat, b: Terms) -> Terms:
  match b:
    case End{}: End{}
    case Term{v,n,vs}:
      Term{List.append(&2,Nat,w,v),B.value(B.mul(B.encode(m),B.encode(n))),row(w,m,vs)}

def cross(a: Terms, +b: Terms) -> Terms:
  match a:
    case End{}: End{}
    case Term{w,m,ws}: merge(row(w,m,b),cross(ws,b))

def add(a: Poly, b: Poly) -> Poly:
  match a b:
    case Diff{u,v} Diff{p,q}: Diff{merge(u,p),merge(v,q)}

def sub(a: Poly, b: Poly) -> Poly:
  match a b:
    case Diff{u,v} Diff{p,q}: Diff{merge(u,q),merge(v,p)}

def mul(+a: Poly, +b: Poly) -> Poly:
  match a b:
    case Diff{u,v} Diff{p,q}:
      Diff{merge(cross(u,p),cross(v,q)),merge(cross(u,q),cross(v,p))}

def Closed(p: Poly) -> Type:
  match p:
    case Diff{u,v}: {u == v : Terms}
