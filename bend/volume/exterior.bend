import Base
import ../math/rational.bend as Q
import ../math/complex.bend as C

# One coordinate per subset of the axes. The left branch omits the
# current axis, the right includes it. Omitted trailing axes are empty.
type Form is Data:
  Blank{}
  Scalar{z: C.C}
  Split{absent: Form, present: Form}

def left(s: Form) -> Form:
  match s:
    case Split{p,_}: p
    case x: x

def right(s: Form) -> Form:
  match s:
    case Split{_,q}: q
    case _: Blank{}

def add(s: Form, t: Form) -> Form:
  match s t:
    case Blank{} x: x
    case x Blank{}: x
    case Scalar{x} Scalar{y}: Scalar{C.add(x,y)}
    case Scalar{x} Split{a,b}: Split{add(Scalar{x},a),b}
    case Split{p,q} Scalar{y}: Split{add(p,Scalar{y}),q}
    case Split{p,q} Split{a,b}: Split{add(p,a),add(q,b)}

def scale(s: Form, +z: C.C) -> Form:
  match s:
    case Blank{}: Blank{}
    case Scalar{a}: Scalar{C.mul(z,a)}
    case Split{p,q}: Split{scale(p,z),scale(q,z)}

# Exterior multiplication plus its adjoint. The same input twice
# restores the entire form up to one scalar, including the lower grades.
def act(+v: List<&2,C.C>, +s: Form) -> Form:
  match v s:
    case Nil{} _: Blank{}
    case _ Blank{}: Blank{}
    case z <> w _:
      +p = left(s)
      +q = right(s)
      Split{add(act(w,p),scale(q,C.conj(z))),
            add(scale(p,z),scale(act(w,q),C.neg(C.one())))}

def evolve(columns: List<&2,List<&2,C.C>>, s: Form) -> Form:
  match columns:
    case Nil{}: s
    case v <> vs: evolve(vs,act(v,s))

def weight(s: Form, +degree: Nat) -> Q.Q:
  match s degree:
    case Blank{} _: Q.natural(0n)
    case Scalar{z} 0n: C.norm(z)
    case Scalar{_} _: Q.natural(0n)
    case Split{a,_} 0n: weight(a,0n)
    case Split{a,b} 1n+k: Q.add(weight(a,degree),weight(b,k))

def total(s: Form) -> Q.Q:
  match s:
    case Blank{}: Q.natural(0n)
    case Scalar{z}: C.norm(z)
    case Split{a,b}: Q.add(total(a),total(b))

def gram(+columns: List<&2,List<&2,C.C>>) -> Q.Q:
  weight(evolve(columns,Scalar{C.one()}),List.length(&2,List<&2,C.C>,columns))
