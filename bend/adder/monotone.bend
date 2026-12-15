import Base
import ./binary.bend as B
import ./order.bend as O
import ./proof.bend as P

def Le(a: Nat,b: Nat) -> Type: {Nat.is_le(a,b) == True{} : Bool}

def zero(+b: Nat) -> Le(0n,b):
  match b:
    case 0n: {==}
    case 1n+k: {==}

def same(+a: Nat) -> Le(a,a):
  match a:
    case 0n: {==}
    case 1n+k: same(k)

def absurd(b: Bool,T: Type) -> Type:
  match b:
    case False{}: {0n == 0n : Nat}
    case True{}: T

def impossible(-T: Type,h: {False{} == True{} : Bool}) -> T:
  %h : absurd(_,T)
  {==}

def more(+a: Nat,+b: Nat,h: Le(a,b)) -> Le(a,1n+b):
  match a b:
    case 0n _: {==}
    case 1n+k 0n: impossible(Le(k,0n),h)
    case 1n+k 1n+j: more(k,j,h)

def widen(+a: Nat,+b: Nat,+c: Nat,h: Le(a,b)) -> Le(a,Nat.add(c,b)):
  match c:
    case 0n: h
    case 1n+k: more(a,Nat.add(k,b),widen(a,b,k,h))

def sum(+a: Nat,+b: Nat,+c: Nat,+d: Nat,h: Le(a,b),j: Le(c,d)) ->
  Le(Nat.add(a,c),Nat.add(b,d)):
  match a b:
    case 0n _: widen(c,d,b,j)
    case 1n+k 0n: impossible(Le(Nat.add(1n+k,c),d),h)
    case 1n+k 1n+l: sum(k,l,c,d,h,j)

def twice(+b: Bool,h: {b == True{} : Bool},-T: Type,
          k: {b == True{} : Bool} -> {b == True{} : Bool} -> T) -> T:
  match b:
    case True{}: k({==},{==})
    case False{}: impossible(T,h)

def product(+a: Nat,+b: Nat,+c: Nat,+d: Nat,h: Le(a,b),j: Le(c,d)) ->
  Le(Nat.mul(a,c),Nat.mul(b,d)):
  match a b:
    case 0n _: zero(Nat.mul(b,d))
    case 1n+k 0n: impossible(Le(Nat.mul(1n+k,c),0n),h)
    case 1n+k 1n+l:
      twice(Nat.is_le(c,d),j,Le(Nat.mul(1n+k,c),Nat.mul(1n+l,d)),
        p => q => sum(c,d,Nat.mul(k,c),Nat.mul(l,d),p,product(k,l,c,d,h,q)))

def trim(+a: Nat,+b: Nat) -> Le(Nat.sub(a,b),a):
  match a b:
    case 0n _: {==}
    case 1n+k 0n: same(k)
    case 1n+k 1n+j: more(Nat.sub(k,j),k,trim(k,j))

def distribute(+a: Nat,+b: Nat,+c: Nat) ->
  {Nat.mul(Nat.add(a,b),c) == Nat.add(Nat.mul(a,c),Nat.mul(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Nat,Nat.add(Nat.add(c,Nat.mul(k,c)),Nat.mul(b,c)),
        Nat.add(c,Nat.add(Nat.mul(k,c),Nat.mul(b,c))),P.assoc(c,Nat.mul(k,c),Nat.mul(b,c))) :
        {Nat.add(c,Nat.mul(Nat.add(k,b),c)) == _ : Nat}
      Equal.cong(Nat,Nat,t => Nat.add(c,t),Nat.mul(Nat.add(k,b),c),Nat.add(Nat.mul(k,c),Nat.mul(b,c)),distribute(k,b,c))

def Below(a: B.Bits,b: B.Bits) -> Type: Le(B.value(a),B.value(b))

def scale(+a: B.Bits,+b: B.Bits,+c: B.Bits,+d: B.Bits,h: Below(a,b),j: Below(c,d)) ->
  Below(B.mul(a,c),B.mul(b,d)):
  %Equal.sym(Nat,B.value(B.mul(a,c)),Nat.mul(B.value(a),B.value(c)),P.mul(a,c)) :
    Le(_,B.value(B.mul(b,d)))
  %Equal.sym(Nat,B.value(B.mul(b,d)),Nat.mul(B.value(b),B.value(d)),P.mul(b,d)) :
    Le(Nat.mul(B.value(a),B.value(c)),_)
  product(B.value(a),B.value(b),B.value(c),B.value(d),h,j)

def keep(+a: B.Bits,+b: B.Bits) -> Below(O.sub(a,b),a):
  %Equal.sym(Nat,B.value(O.sub(a,b)),Nat.sub(B.value(a),B.value(b)),O.sub_ok(a,b)) :
    Le(_,B.value(a))
  trim(B.value(a),B.value(b))

def trans(+a: Nat,+b: Nat,+c: Nat,h: Le(a,b),j: Le(b,c)) -> Le(a,c):
  match a b c:
    case 0n _ _: zero(c)
    case 1n+k 0n _: impossible(Le(1n+k,c),h)
    case 1n+k 1n+l 0n: impossible(Le(1n+k,0n),j)
    case 1n+k 1n+l 1n+m: trans(k,l,m,h,j)

def append(+a: Nat,+b: Nat) -> Le(a,Nat.add(a,b)):
  match a:
    case 0n: zero(b)
    case 1n+k: append(k,b)
