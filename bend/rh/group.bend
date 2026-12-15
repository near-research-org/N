import Base
import ../adder/monotone.bend as M
import ../math/sums.bend as S
import ./places.bend as Z
import ./recombine.bend as R

# Each group contains the readings of all embeddings above one prime.
# Keep sums on both rails so that no averaging division loses a unit.
def Groups() -> Data: List<&2,List<&2,Z.Place>>

def sum(+xs: List<&2,Z.Place>) -> Z.Place:
  Z.At{Z.Diff{S.total(~Z.Place,~Z.vp,xs),S.total(~Z.Place,~Z.vm,xs)},
       Z.Diff{S.total(~Z.Place,~Z.wp,xs),S.total(~Z.Place,~Z.wm,xs)},
       Z.Diff{S.total(~Z.Place,~Z.jp,xs),S.total(~Z.Place,~Z.jm,xs)},Z.delta(xs)}

def local(+xs: List<&2,Z.Place>,h: Z.Local(xs)) -> R.OnePlace(sum(xs)):
  +x = sum(xs)
  %S.split(~Z.Place,~Z.vm,~Z.wm,~Z.yp,~Z.yp_eq,xs) :
    M.Le(Nat.add(_,Z.jp(x)),Nat.add(Z.ym(x),Z.allow(x)))
  %S.split(~Z.Place,~Z.vp,~Z.wp,~Z.ym,~Z.ym_eq,xs) :
    M.Le(Nat.add(Z.plus(xs),Z.jp(x)),Nat.add(_,Z.allow(x)))
  Z.collected(xs,h)

def totals(groups: Groups) -> List<&2,Z.Place>:
  match groups:
    case Nil{}: []
    case xs <> tail: sum(xs) <> totals(tail)

def Fits(+degree: Nat,groups: Groups) -> Type:
  match groups:
    case Nil{}: {0n == 0n : Nat}
    case +xs <> tail:
      ({List.length(&2,Z.Place,xs) == degree : Nat} & (Z.Local(xs) & Fits(degree,tail)))

def collect(+degree: Nat,+groups: Groups,h: Fits(degree,groups)) -> Z.Local(totals(groups)):
  match groups:
    case Nil{}: h
    case +xs <> +tail:
      (_,both) = h
      (one,rest) = both
      (local(xs,one),collect(degree,tail,rest))
