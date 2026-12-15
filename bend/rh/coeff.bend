import Base
import ./words.bend as P
import ./equal.bend as E
import ../adder/binary.bend as B
import ../adder/proof.bend as N
import ../adder/check.bend as A

def Letters() -> Data: List<&2,Nat>

# The reader does not use the sort order. It counts a single ordered
# sequence of letters, including all duplicates, in an arbitrary list.
def matches(z: Letters, w: Letters) -> Bool:
  match z w:
    case Nil{} Nil{}: True{}
    case Nil{} _: False{}
    case _ Nil{}: False{}
    case i <> x j <> y: Nat.is_eq(i,j) && matches(x,y)

def own_index(i: Nat) -> {Nat.is_eq(i,i) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+k: own_index(k)

def own_word(+z: Letters) -> {matches(z,z) == True{} : Bool}:
  match z:
    case Nil{}: {==}
    case i <> x:
      %own_word(x) : {matches(i <> x,i <> x) == _ : Bool}
      %own_index(i) : {matches(i <> x,i <> x) == (_ && matches(x,x)) : Bool}
      {==}

def impossible(b: Bool,T: Type) -> Type:
  match b:
    case False{}: {0n == 0n : Nat}
    case True{}: T

def no_match(-T: Type, h: {False{} == True{} : Bool}) -> T:
  %h : impossible(_,T)
  {==}

def both(c: Cmp, b: Bool, h: {(Cmp.is_eq(c) && b) == True{} : Bool}, -T: Type,
         k: {c == EQ{} : Cmp} -> {b == True{} : Bool} -> T) -> T:
  match c:
    case EQ{}: k({==},h)
    case LT{}: no_match(T,h)
    case GT{}: no_match(T,h)

def unique(+z: Letters,+w: Letters,h: {matches(z,w) == True{} : Bool}) -> {z == w : Letters}:
  match z w:
    case Nil{} Nil{}: {==}
    case Nil{} j <> y: no_match({[] == j <> y : Letters},h)
    case i <> x Nil{}: no_match({i <> x == [] : Letters},h)
    case i <> x j <> y:
      both(Nat.cmp(i,j),matches(x,y),h,{i <> x == j <> y : Letters},a => b =>
        %E.index(i,j,a) : {i <> x == _ <> y : Letters}
        %unique(x,y,b) : {i <> x == i <> _ : Letters}
        {==})

def take(hit: Bool, count: Nat) -> Nat:
  match hit:
    case True{}: count
    case False{}: 0n

def part(z: Letters, w: Letters, m: Nat) -> Nat: take(matches(z,w),m)

def read(+z: Letters, x: P.Terms) -> Nat:
  match x:
    case P.End{}: 0n
    case P.Term{w,m,r}: Nat.add(part(z,w,m),read(z,r))

def comm(+x: Nat, +y: Nat) -> {Nat.add(x,y) == Nat.add(y,x) : Nat}:
  match x:
    case 0n: Equal.sym(Nat,Nat.add(y,0n),y,N.zero(y))
    case 1n+p:
      %Equal.sym(Nat,Nat.add(y,1n+p),1n+Nat.add(y,p),N.succ(y,p)) :
        {1n+Nat.add(p,y) == _ : Nat}
      %comm(p,y) : {1n+Nat.add(p,y) == 1n+_ : Nat}
      {==}

def swap(+x: Nat,+y: Nat,+z: Nat) ->
  {Nat.add(x,Nat.add(y,z)) == Nat.add(y,Nat.add(x,z)) : Nat}:
  %N.assoc(y,x,z) : {Nat.add(x,Nat.add(y,z)) == _ : Nat}
  %comm(x,y) : {Nat.add(x,Nat.add(y,z)) == Nat.add(_,z) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(x,y),z),Nat.add(x,Nat.add(y,z)),N.assoc(x,y,z))

def combined(+hit: Bool,+m: Nat,+n: Nat,+r: Nat) ->
  {Nat.add(take(hit,B.value(B.add(B.encode(m),B.encode(n)))),r) ==
   Nat.add(take(hit,m),Nat.add(take(hit,n),r)) : Nat}:
  match hit:
    case False{}: {==}
    case True{}:
      %N.assoc(m,n,r) : {Nat.add(B.value(B.add(B.encode(m),B.encode(n))),r) == _ : Nat}
      %A.plus(m,n) : {Nat.add(B.value(B.add(B.encode(m),B.encode(n))),r) == Nat.add(_,r) : Nat}
      {==}

def placed(c: Cmp,+z: Letters,+w: Letters,+m: Nat,+v: Letters,+n: Nat,+vs: P.Terms,+more: P.Terms,
           order: {P.cmp(w,v) == c : Cmp},
           tail: {read(z,more) == Nat.add(part(z,w,m),read(z,vs)) : Nat}) ->
  {read(z,P.place(c,w,m,v,n,vs,more)) == Nat.add(part(z,w,m),read(z,P.Term{v,n,vs})) : Nat}:
  match c:
    case LT{}: {==}
    case EQ{}:
      %E.equal(w,v,order) :
        {read(z,P.place(EQ{},w,m,v,n,vs,more)) == Nat.add(part(z,w,m),read(z,P.Term{_,n,vs})) : Nat}
      combined(matches(z,w),m,n,read(z,vs))
    case GT{}:
      %swap(part(z,v,n),part(z,w,m),read(z,vs)) :
        {Nat.add(part(z,v,n),read(z,more)) == _ : Nat}
      %tail : {Nat.add(part(z,v,n),read(z,more)) == Nat.add(part(z,v,n),_) : Nat}
      {==}

def insert(+z: Letters,+w: Letters,+m: Nat,+ts: P.Terms) ->
  {read(z,P.insert(w,m,ts)) == Nat.add(part(z,w,m),read(z,ts)) : Nat}:
  match ts:
    case P.End{}: {==}
    case P.Term{+v,+n,+vs}:
      placed(P.cmp(w,v),z,w,m,v,n,vs,P.insert(w,m,vs),{==},insert(z,w,m,vs))

def merge(+z: Letters,+x: P.Terms,+y: P.Terms) ->
  {read(z,P.merge(x,y)) == Nat.add(read(z,x),read(z,y)) : Nat}:
  match x:
    case P.End{}: {==}
    case P.Term{+w,+m,+r}:
      %Equal.sym(Nat,Nat.add(Nat.add(part(z,w,m),read(z,r)),read(z,y)),
        Nat.add(part(z,w,m),Nat.add(read(z,r),read(z,y))),N.assoc(part(z,w,m),read(z,r),read(z,y))) :
        {read(z,P.merge(P.Term{w,m,r},y)) == _ : Nat}
      %merge(z,r,y) :
        {read(z,P.merge(P.Term{w,m,r},y)) == Nat.add(part(z,w,m),_) : Nat}
      insert(z,w,m,P.merge(r,y))

# A reference product enumerates pairs without sorting. The left
# factor is always the prefix. No commutation of letters is permitted.
def line(+z: Letters,+w: Letters,+m: Nat,b: P.Terms) -> Nat:
  match b:
    case P.End{}: 0n
    case P.Term{v,n,r}:
      Nat.add(part(z,List.append(&2,Nat,w,v),Nat.mul(m,n)),line(z,w,m,r))

def pairs(+z: Letters,a: P.Terms,+b: P.Terms) -> Nat:
  match a:
    case P.End{}: 0n
    case P.Term{w,m,r}: Nat.add(line(z,w,m,b),pairs(z,r,b))

def row(+z: Letters,+w: Letters,+m: Nat,+b: P.Terms) ->
  {read(z,P.row(w,m,b)) == line(z,w,m,b) : Nat}:
  match b:
    case P.End{}: {==}
    case P.Term{+v,+n,+r}:
      %row(z,w,m,r) : {read(z,P.row(w,m,P.Term{v,n,r})) ==
        Nat.add(part(z,List.append(&2,Nat,w,v),Nat.mul(m,n)),_) : Nat}
      %A.times(m,n) : {read(z,P.row(w,m,P.Term{v,n,r})) ==
        Nat.add(part(z,List.append(&2,Nat,w,v),_),read(z,P.row(w,m,r))) : Nat}
      {==}

def cross(+z: Letters,+a: P.Terms,+b: P.Terms) ->
  {read(z,P.cross(a,b)) == pairs(z,a,b) : Nat}:
  match a:
    case P.End{}: {==}
    case P.Term{+w,+m,+r}:
      %row(z,w,m,b) :
        {read(z,P.cross(P.Term{w,m,r},b)) == Nat.add(_,pairs(z,r,b)) : Nat}
      %cross(z,r,b) :
        {read(z,P.cross(P.Term{w,m,r},b)) == Nat.add(read(z,P.row(w,m,b)),_) : Nat}
      merge(z,P.row(w,m,b),P.cross(r,b))

def products(+z: Letters,+a: P.Terms,+b: P.Terms,+c: P.Terms,+d: P.Terms) ->
  {read(z,P.merge(P.cross(a,b),P.cross(c,d))) == Nat.add(pairs(z,a,b),pairs(z,c,d)) : Nat}:
  %cross(z,a,b) : {read(z,P.merge(P.cross(a,b),P.cross(c,d))) == Nat.add(_,pairs(z,c,d)) : Nat}
  %cross(z,c,d) :
    {read(z,P.merge(P.cross(a,b),P.cross(c,d))) == Nat.add(read(z,P.cross(a,b)),_) : Nat}
  merge(z,P.cross(a,b),P.cross(c,d))

def pos(x: P.Poly) -> P.Terms:
  match x:
    case P.Diff{a,_}: a

def neg(x: P.Poly) -> P.Terms:
  match x:
    case P.Diff{_,b}: b

def add_pos(+z: Letters,+x: P.Poly,+y: P.Poly) ->
  {read(z,pos(P.add(x,y))) == Nat.add(read(z,pos(x)),read(z,pos(y))) : Nat}:
  match x y:
    case P.Diff{a,b} P.Diff{c,d}: merge(z,a,c)

def add_neg(+z: Letters,+x: P.Poly,+y: P.Poly) ->
  {read(z,neg(P.add(x,y))) == Nat.add(read(z,neg(x)),read(z,neg(y))) : Nat}:
  match x y:
    case P.Diff{a,b} P.Diff{c,d}: merge(z,b,d)

def sub_pos(+z: Letters,+x: P.Poly,+y: P.Poly) ->
  {read(z,pos(P.sub(x,y))) == Nat.add(read(z,pos(x)),read(z,neg(y))) : Nat}:
  match x y:
    case P.Diff{a,b} P.Diff{c,d}: merge(z,a,d)

def sub_neg(+z: Letters,+x: P.Poly,+y: P.Poly) ->
  {read(z,neg(P.sub(x,y))) == Nat.add(read(z,neg(x)),read(z,pos(y))) : Nat}:
  match x y:
    case P.Diff{a,b} P.Diff{c,d}: merge(z,b,c)

def mul_pos(+z: Letters,+x: P.Poly,+y: P.Poly) ->
  {read(z,pos(P.mul(x,y))) == Nat.add(pairs(z,pos(x),pos(y)),pairs(z,neg(x),neg(y))) : Nat}:
  match x y:
    case P.Diff{a,b} P.Diff{c,d}: products(z,a,c,b,d)

def mul_neg(+z: Letters,+x: P.Poly,+y: P.Poly) ->
  {read(z,neg(P.mul(x,y))) == Nat.add(pairs(z,pos(x),neg(y)),pairs(z,neg(x),pos(y))) : Nat}:
  match x y:
    case P.Diff{a,b} P.Diff{c,d}: products(z,a,d,b,c)

def same_rails(+x: P.Poly, h: P.Closed(x)) -> {pos(x) == neg(x) : P.Terms}:
  match x:
    case P.Diff{a,b}: h

def EqualAt(+z: Letters,+x: P.Poly,+y: P.Poly) -> Type:
  {Nat.add(read(z,pos(x)),read(z,neg(y))) == Nat.add(read(z,neg(x)),read(z,pos(y))) : Nat}

def balanced(+z: Letters,+x: P.Poly,+y: P.Poly, h: P.Closed(P.sub(x,y))) -> EqualAt(z,x,y):
  %sub_pos(z,x,y) :
    {_ == Nat.add(read(z,neg(x)),read(z,pos(y))) : Nat}
  %sub_neg(z,x,y) : {read(z,pos(P.sub(x,y))) == _ : Nat}
  Equal.cong(P.Terms,Nat,t => read(z,t),pos(P.sub(x,y)),neg(P.sub(x,y)),same_rails(P.sub(x,y),h))

def Same(+x: P.Poly,+y: P.Poly) -> Type: @z:Letters -> EqualAt(z,x,y)

def agree(+x: P.Poly,+y: P.Poly,h: P.Closed(P.sub(x,y))) -> Same(x,y):
  z => balanced(z,x,y,h)
