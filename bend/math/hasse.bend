import Base
import ./rational.bend as Q

# For s=1-d, (k+1)^(1-s) is a polynomial of degree d.
# Repeatedly take the difference of adjacent samples on the same row.
def powers(n: Nat, +d: Nat, +x: Q.Q) -> List<&2,Q.Q>:
  match n:
    case 0n: []
    case 1n+k: Q.pow(d,x) <> powers(k,d,Q.add(x,Q.natural(1n)))

def difference(row: List<&2,Q.Q>) -> List<&2,Q.Q>:
  match row:
    case Nil{}: []
    case _ <> Nil{}: []
    case a <> +b <> xs: Q.sub(a,b) <> difference(b <> xs)

def collect(n: Nat, +j: Nat, row: List<&2,Q.Q>) -> Q.Q:
  match n row:
    case 0n _: Q.natural(0n)
    case _ Nil{}: Q.natural(0n)
    case 1n+k +x <> xs:
      Q.add(Q.mul(x,Q.unit(j)),collect(k,1n+j,difference(x <> xs)))

# The pole has been removed. d=0 returns the residue at s=1.
def regular(+d: Nat) -> Q.Q:
  collect(1n+d,0n,powers(1n+d,d,Q.natural(1n)))

# zeta(-k) = regular(k+1) / -(k+1)
def zeta(+k: Nat) -> Q.Q:
  Q.neg(Q.mul(regular(1n+k),Q.unit(k)))
