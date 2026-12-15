import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/products.bend as A
import ./places.bend as Z

# Losses include the same log weights and embedding factors as the fees.
# Matching lists enforces exactly one allowance for each place.
def Fits(xs: List<&2,Z.Place>,losses: List<&2,Nat>,+z: Nat) -> Type:
  match xs losses:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case x <> tail a <> rest:
      (M.Le(Z.fee(x),Nat.mul(z,a)) & Fits(tail,rest,z))
    case _ _: {False{} == True{} : Bool}

def total(losses: List<&2,Nat>) -> Nat:
  match losses:
    case Nil{}: 0n
    case a <> rest: Nat.add(a,total(rest))

def local(+xs: List<&2,Z.Place>,+losses: List<&2,Nat>,+z: Nat,h: Fits(xs,losses,z)) ->
  M.Le(Z.delta(xs),Nat.mul(z,total(losses))):
  match xs losses:
    case Nil{} Nil{}: M.zero(Nat.mul(z,0n))
    case +x <> +tail +a <> +rest:
      (one,more) = h
      %Equal.sym(Nat,Nat.mul(z,Nat.add(a,total(rest))),Nat.add(Nat.mul(z,a),Nat.mul(z,total(rest))),
        P.add_right(z,a,total(rest))) : M.Le(Z.delta(x <> tail),_)
      M.sum(Z.fee(x),Nat.mul(z,a),Z.delta(tail),Nat.mul(z,total(rest)),one,local(tail,rest,z,more))
    case Nil{} +a <> +rest:
      M.impossible(M.Le(0n,Nat.mul(z,total(a <> rest))),h)
    case +x <> +tail Nil{}:
      M.impossible(M.Le(Z.delta(x <> tail),Nat.mul(z,0n)),h)

def bound(+xs: List<&2,Z.Place>,+losses: List<&2,Nat>,+z: Nat,+b: Nat,
          h: Fits(xs,losses,z),budget: M.Le(total(losses),b)) ->
  M.Le(Z.delta(xs),Nat.mul(z,b)):
  M.trans(Z.delta(xs),Nat.mul(z,total(losses)),Nat.mul(z,b),
    local(xs,losses,z,h),A.left(z,total(losses),b,budget))
