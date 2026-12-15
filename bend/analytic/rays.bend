import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/monotone.bend as M
import ../math/rational.bend as Q
import ../math/complex.bend as Z
import ../math/cuts.bend as C
import ../math/tails.bend as T

# Give each term a complex amplitude. Its square is the directed term.
# Reading both squares with the same sign gives its radial mass.
def square(+x: B.Bits) -> B.Bits: B.mul(x,x)
def power(x: Q.Q) -> Q.Q:
  match x:
    case Q.Ratio{+a,+b,+d}:
      mag = B.add(O.sub(a,b),O.sub(b,a))
      Q.Ratio{square(mag),B.End{},Q.both(d,d)}

def term(z: Z.C) -> Q.Q:
  match z:
    case Z.Plane{x,y}: Q.sub(power(x),power(y))

def mass(z: Z.C) -> Q.Q:
  match z:
    case Z.Plane{x,y}: Q.add(power(x),power(y))

# Normalize the steps only when needed to interpret a particular series.
# The order theorem holds even for a zero or nonunit step.
type Wave is Data:
  Series{initial: Z.C, step: Z.C, amplitudes: List<&2,Q.Q>}

def select(observe: Bool,z: Z.C) -> Q.Q:
  match observe:
    case False{}: term(z)
    case True{}: mass(z)

def sum(a: List<&2,Q.Q>,+start: Z.C,+step: Z.C,+observe: Bool) -> Q.Q:
  match a:
    case Nil{}: Q.natural(0n)
    case x <> xs:
      pulse = Z.mul(Z.real(x),start)
      Q.add(select(observe,pulse),sum(xs,Z.mul(start,step),step,observe))

def projected(w: Wave) -> Q.Q:
  match w:
    case Series{z,r,a}: sum(a,z,r,False{})

def radial(w: Wave) -> Q.Q:
  match w:
    case Series{z,r,a}: sum(a,z,r,True{})

def reflexive(+x: Q.Q) -> C.Rails(x,x):
  match x:
    case Q.Ratio{p,n,_}: ({==},(M.same(B.value(p)),M.same(B.value(n))))

def reflect(+y: Q.Q) -> C.Rails(Q.neg(power(y)),power(y)):
  match y:
    case Q.Ratio{+a,+b,d}:
      +v = B.value(square(B.add(O.sub(a,b),O.sub(b,a))))
      ({==},(M.zero(v),M.zero(v)))

def one(+z: Z.C) -> C.Rails(term(z),mass(z)):
  match z:
    case Z.Plane{+x,+y}:
      C.add(power(x),power(x),Q.neg(power(y)),power(y),reflexive(power(x)),reflect(y))

def finite(+a: List<&2,Q.Q>,+start: Z.C,+step: Z.C) ->
  C.Rails(sum(a,start,step,False{}),sum(a,start,step,True{})):
  match a:
    case Nil{}: reflexive(Q.natural(0n))
    case x <> +xs:
      +z = Z.mul(Z.real(x),start)
      +next = Z.mul(start,step)
      C.add(term(z),mass(z),sum(xs,next,step,False{}),sum(xs,next,step,True{}),
        one(z),finite(xs,next,step))

def paired(+w: Wave) -> C.Rails(projected(w),radial(w)):
  match w:
    case Series{z,r,a}: finite(a,z,r)

def cut(+w: Wave,+q: Q.Q,low: C.Below(radial(w),q),high: C.Above(projected(w),q)) ->
  T.Cannot():
  C.disjoint(projected(w),q,C.transfer(projected(w),radial(w),q,paired(w),low),high)

# At a nearest pole take the two readings with the same scaling.
# The radial reading cannot have a nonpositive limit while a rotated
# projection has a positive limit. Each precision can use a new wave.
def no_pole(f: Nat -> Wave,low: T.Nonpositive(i => radial(f(i))),
            high: T.Positive(i => projected(f(i)))) -> T.Cannot():
  T.exclude(Wave,projected,radial,f,cut,low,high)
