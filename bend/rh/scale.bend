import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/rational.bend as Q
import ../math/products.bend as A
import ../volume/batches.bend as J
import ../volume/cost.bend as K
import ../volume/cost_proof.bend as C
import ../volume/threshold.bend as T
import ../volume/selection.bend as S
import ./selection_cost.bend as U

def inverse(p: B.Bits,e: B.Bits) -> Q.Q: Q.Ratio{p,B.End{},e}

def below(+x: Q.Q,+k: Nat) ->
  {K.within(x,B.encode(k)) == C.ceiling(x,k) : Bool}:
  %P.encode(k) : {K.within(x,B.encode(k)) == C.ceiling(x,_) : Bool}
  C.price(x,B.encode(k))

# A failing inclusive power test establishes strict room for one
# additional step. At 1+P/E = 2^u this rule must not apply.
def strict(+x: Q.Q,+k: Nat,+u: Nat,+b: Bool,test: {Nat.is_le(1n+k,u) == b : Bool},
           lower: {K.within(x,B.encode(k)) == True{} : Bool},
           upper: {K.within(x,B.encode(u)) == False{} : Bool}) -> M.Le(1n+k,u):
  match b:
    case True{}: test
    case False{}:
      M.impossible(M.Le(1n+k,u),
        %upper : {_ == True{} : Bool}
        %Equal.sym(Bool,K.within(x,B.encode(u)),C.ceiling(x,u),below(x,u)) : {_ == True{} : Bool}
        J.cheaper(x,u,k,S.greater(1n+k,u,test),
          %below(x,k) : {_ == True{} : Bool}
          lower))

def Room(p: B.Bits,e: B.Bits,a: Nat) -> Type:
  {K.within(inverse(p,e),B.encode(Nat.mul(3n,a))) == False{} : Bool}

def price(+p: B.Bits,+e: B.Bits,+a: Nat,+b: Nat,+l: Nat,
          cheap: M.Le(Nat.mul(a,b),l),room: Room(p,e,a)) ->
  M.Le(Nat.mul(U.tight(p,e),b),Nat.mul(6n,l)):
  +k: Nat = 1n+T.index(p,e)
  +x = Nat.mul(3n,a)
  +t = Nat.mul(2n,x)
  +v = Nat.mul(U.tight(p,e),b)
  +z = Nat.mul(6n,l)
  M.trans(v,Nat.mul(t,b),z,
    A.right(U.tight(p,e),t,b,A.left(2n,k,x,
      strict(inverse(p,e),T.index(p,e),x,Nat.is_le(k,x),{==},T.lower(p,e),room))),
    %A.assoc(2n,3n,a) : M.Le(Nat.mul(_,b),z)
    %Equal.sym(Nat,Nat.mul(Nat.mul(6n,a),b),Nat.mul(6n,Nat.mul(a,b)),A.assoc(6n,a,b)) :
      M.Le(_,z)
    A.left(6n,Nat.mul(a,b),l,cheap))

def fit(+p: B.Bits,+e: B.Bits,+a: Nat,+b: Nat,+l: Nat,+x: Nat,
        pos: M.Le(1n,B.value(p)),room: Room(p,e,a),cheap: M.Le(Nat.mul(a,b),l),
        rows: M.Le(Nat.mul(U.four(e),x),Nat.mul(l,B.value(p)))) ->
  U.Scale(p,e,l,b,x,1n,6n,U.tight(p,e)):
  (pos,(%Equal.sym(Nat,Nat.mul(1n,l),l,P.zero(l)) : M.Le(Nat.mul(U.four(e),x),Nat.mul(_,B.value(p)))
        rows,price(p,e,a,b,l,cheap,room)))

def six() -> Room(B.encode(6n),B.End{},1n): {==}
def seven() ->
  {K.within(inverse(B.encode(7n),B.End{}),B.encode(3n)) == True{} : Bool}: {==}
