import Base
import ../adder/monotone.bend as M

# F is a family of any fixed dimension, C its allowed square changes.
# S(0) is the integral target. S(i+1) adds the translated summand H(i).
def Cert(F: Data,C: Data,act: C -> F -> F,idx: C -> Nat,S: Nat -> F -> Type,x: F,b: Nat) -> Type:
  @-T:Type -> (@+m:C -> M.Le(idx(m),b) -> S(0n,act(m,x)) -> T) -> T

# Each summand supplies its own decomposition and one-component bound.
def Steps(F: Data,C: Data,act: C -> F -> F,idx: C -> Nat,add: F -> F -> F,
          S: Nat -> F -> Type,H: Nat -> F -> Type,b: Nat,n: Nat) -> Type:
  match n:
    case 0n: {0n == 0n : Nat}
    case 1n+i:
      ((@+x:F -> S(1n+i,x) -> @-T:Type ->
        (@+y:F -> @+z:F -> {x == add(y,z) : F} -> H(i,y) -> S(i,z) -> T) -> T) &
       ((@+y:F -> H(i,y) -> Cert(F,C,act,idx,S,y,b)) & Steps(F,C,act,idx,add,S,H,b,i)))

# First change the head into S(0), absorb it in the changed remainder,
# then compose with the recursively obtained change for that remainder.
def sup(~F: Data,~C: Data,~act: C -> F -> F,~idx: C -> Nat,~add: F -> F -> F,
        ~S: Nat -> F -> Type,~H: Nat -> F -> Type,~mul: C -> C -> C,
        ~det: @+a:C -> @+c:C -> {idx(mul(c,a)) == Nat.add(idx(a),idx(c)) : Nat},
        ~comp: @+a:C -> @+c:C -> @+x:F -> {act(mul(c,a),x) == act(c,act(a,x)) : F},
        ~linear: @+a:C -> @+y:F -> @+z:F -> {act(a,add(y,z)) == add(act(a,y),act(a,z)) : F},
        ~stable: @+i:Nat -> @+a:C -> @+z:F -> S(i,z) -> S(i,act(a,z)),
        ~close: @+i:Nat -> @+y:F -> @+z:F -> S(0n,y) -> S(i,z) -> S(i,add(y,z)),
        +id: C,unit: {idx(id) == 0n : Nat},identity: @+x:F -> {act(id,x) == x : F},
        +b: Nat,+n: Nat,+x: F,h: S(n,x),steps: Steps(F,C,act,idx,add,S,H,b,n)) ->
        Cert(F,C,act,idx,S,x,Nat.mul(n,b)):
  match n:
    case 0n:
      T => k => k(id,
        %Equal.sym(Nat,idx(id),0n,unit) : M.Le(_,0n) {==},
        %Equal.sym(F,act(id,x),x,identity(x)) : S(0n,_) h)
    case 1n+i:
      (split,rest) = steps
      (one,tail) = rest
      T => k => split(x,h,T,y => z => eq => head => rem =>
        one(y,head,T,a => u => good =>
          sup(~F,~C,~act,~idx,~add,~S,~H,~mul,~det,~comp,~linear,
            ~stable,~close,id,unit,identity,b,i,act(a,x),
            %Equal.sym(F,x,add(y,z),eq) : S(i,act(a,_))
            %Equal.sym(F,act(a,add(y,z)),add(act(a,y),act(a,z)),linear(a,y,z)) : S(i,_)
            close(i,act(a,y),act(a,z),good,stable(i,a,z,rem)),tail,T,
            c => v => done =>
            k(mul(c,a),
              %Equal.sym(Nat,idx(mul(c,a)),Nat.add(idx(a),idx(c)),det(a,c)) : M.Le(_,Nat.mul(1n+i,b))
              M.sum(idx(a),b,idx(c),Nat.mul(i,b),u,v),
              %Equal.sym(F,act(mul(c,a),x),act(c,act(a,x)),comp(a,c,x)) : S(0n,_) done))))
