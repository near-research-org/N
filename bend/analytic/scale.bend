import Base
import ../adder/binary.bend as B
import ../math/rational.bend as Q
import ../math/complex.bend as Z
import ../math/positive.bend as D
import ../math/comparison.bend as C
import ./rays.bend as R

# Cross multiplication for both signed coordinates, with no reduction.
type Counts is Data:
  Values{a: Nat, b: Nat, den_x: Nat, p: Nat, n: Nat, den_y: Nat}

def observe(x: Z.C) -> Counts:
  match x:
    case Z.Plane{Q.Ratio{a,b,d},Q.Ratio{p,n,e}}:
      Values{B.value(a),B.value(b),D.value(d),B.value(p),B.value(n),D.value(e)}

def expected(x: Z.C) -> Counts:
  match x:
    case Z.Plane{Q.Ratio{a,b,+d},Q.Ratio{p,n,+e}}:
      Values{C.scale(a,e),C.scale(b,e),1n,C.scale(p,d),C.scale(n,d),1n}

def cleared(+x: Z.C) -> {observe(Z.clear(x)) == expected(x) : Counts}:
  match x:
    case Z.Plane{Q.Ratio{+a,+b,+d},Q.Ratio{+p,+n,+e}}:
      +v = observe(Z.clear(Z.Plane{Q.Ratio{a,b,d},Q.Ratio{p,n,e}}))
      %C.scale_ok(a,e) : {v == Values{_,C.scale(b,e),1n,C.scale(p,d),C.scale(n,d),1n} : Counts}
      %C.scale_ok(b,e) : {v == Values{B.value(B.mul(a,Q.den(e))),_,1n,C.scale(p,d),C.scale(n,d),1n} : Counts}
      %C.scale_ok(p,d) : {v == Values{B.value(B.mul(a,Q.den(e))),B.value(B.mul(b,Q.den(e))),1n,_,C.scale(n,d),1n} : Counts}
      %C.scale_ok(n,d) : {v == Values{B.value(B.mul(a,Q.den(e))),B.value(B.mul(b,Q.den(e))),1n,B.value(B.mul(p,Q.den(d))),_,1n} : Counts}
      {==}

def common(x: Z.C) -> Nat:
  match x:
    case Z.Plane{Q.Ratio{_,_,d},Q.Ratio{_,_,e}}: Nat.mul(D.value(d),D.value(e))

def exact(+x: Z.C) -> {D.value(Z.divisor(x)) == common(x) : Nat}:
  match x:
    case Z.Plane{Q.Ratio{_,_,d},Q.Ratio{_,_,e}}: D.both(d,e)

def square(+x: Z.C) -> {D.value(R.divisor2(x)) == Nat.mul(common(x),common(x)) : Nat}:
  %exact(x) : {D.value(R.divisor2(x)) == Nat.mul(_,common(x)) : Nat}
  %exact(x) : {D.value(R.divisor2(x)) == Nat.mul(D.value(Z.divisor(x)),_) : Nat}
  D.both(Z.divisor(x),Z.divisor(x))

def denominator(x: Q.Q) -> Nat:
  match x:
    case Q.Ratio{_,_,d}: D.value(d)

def shift(+a: Q.Q,+x: Z.C) ->
  {denominator(Q.divide(a,R.divisor2(x))) == Nat.mul(denominator(a),Nat.mul(common(x),common(x))) : Nat}:
  match a:
    case Q.Ratio{+p,+n,+d}:
      %square(x) : {denominator(Q.divide(Q.Ratio{p,n,d},R.divisor2(x))) == Nat.mul(D.value(d),_) : Nat}
      D.both(d,R.divisor2(x))

# Characterize a plane with unit denominators by erasing its denominators.
def integer(z: Z.C) -> Z.C:
  match z:
    case Z.Plane{Q.Ratio{a,b,_},Q.Ratio{p,n,_}}:
      Z.Plane{Q.Ratio{a,b,B.End{}},Q.Ratio{p,n,B.End{}}}

def clear_int(+z: Z.C) -> {integer(Z.clear(z)) == Z.clear(z) : Z.C}:
  match z:
    case Z.Plane{Q.Ratio{a,b,d},Q.Ratio{p,n,e}}: {==}

def advance(+z: Z.C,+r: Z.C) ->
  {integer(Z.mul(integer(z),integer(r))) == Z.mul(integer(z),integer(r)) : Z.C}:
  match z r:
    case Z.Plane{Q.Ratio{a,b,d},Q.Ratio{p,n,e}} Z.Plane{Q.Ratio{u,v,f},Q.Ratio{x,y,g}}: {==}

def times(+a: Q.Q,+b: Q.Q) ->
  {denominator(Q.add(a,b)) == Nat.mul(denominator(a),denominator(b)) : Nat}:
  match a b:
    case Q.Ratio{_,_,d} Q.Ratio{_,_,e}: D.both(d,e)

def quotient(+a: Q.Q,+d: B.Bits) ->
  {denominator(Q.divide(a,d)) == Nat.mul(denominator(a),D.value(d)) : Nat}:
  match a:
    case Q.Ratio{_,_,k}: D.both(k,d)

def sq(+n: Nat) -> Nat: Nat.mul(n,n)

def fourth(+d: B.Bits) ->
  {D.value(Q.both(Q.both(d,d),Q.both(d,d))) == sq(sq(D.value(d))) : Nat}:
  %D.both(d,d) : {D.value(Q.both(Q.both(d,d),Q.both(d,d))) == sq(_) : Nat}
  D.both(Q.both(d,d),Q.both(d,d))

def pulse(+x: Q.Q,+z: Z.C,+b: Bool) ->
  {denominator(R.select(b,Z.mul(Z.real(x),integer(z)))) ==
     sq(sq(denominator(x))) : Nat}:
  match x z b:
    case Q.Ratio{p,n,+d} Z.Plane{Q.Ratio{u,v,i},Q.Ratio{a,c,j}} False{}:
      fourth(d)
    case Q.Ratio{p,n,+d} Z.Plane{Q.Ratio{u,v,i},Q.Ratio{a,c,j}} True{}:
      fourth(d)

# Per term the denominator contributes A^4, plus the squared step
# denominator whenever a subsequent term exists.
def factor(xs: List<&2,Q.Q>,step: Z.C) -> Nat:
  match xs:
    case Nil{}: 1n
    case _ <> _: sq(common(step))

def factor_ok(+xs: List<&2,Q.Q>,+step: Z.C) ->
  {D.value(R.remaining(xs,R.divisor2(step))) == factor(xs,step) : Nat}:
  match xs:
    case Nil{}: {==}
    case _ <> _: square(step)

def accumulated(a: List<&2,Q.Q>,+step: Z.C) -> Nat:
  match a:
    case Nil{}: 1n
    case x <> +xs:
      Nat.mul(sq(sq(denominator(x))),Nat.mul(accumulated(xs,step),factor(xs,step)))

def run_scale(+a: List<&2,Q.Q>,+z: Z.C,+r: Z.C,+step: Z.C,+b: Bool) ->
  {denominator(R.run(a,integer(z),integer(r),R.divisor2(step),b)) == accumulated(a,step) : Nat}:
  match a:
    case Nil{}: {==}
    case +x <> +xs:
      +head = R.select(b,Z.mul(Z.real(x),integer(z)))
      +next = Z.mul(integer(z),integer(r))
      +rest = R.run(xs,next,integer(r),R.divisor2(step),b)
      +d = R.remaining(xs,R.divisor2(step))
      +v = denominator(Q.add(head,Q.divide(rest,d)))
      %pulse(x,z,b) : {v == Nat.mul(_,Nat.mul(accumulated(xs,step),factor(xs,step))) : Nat}
      %factor_ok(xs,step) : {v == Nat.mul(denominator(head),Nat.mul(accumulated(xs,step),_)) : Nat}
      %run_scale(xs,next,r,step,b) : {v == Nat.mul(denominator(head),Nat.mul(_,D.value(d))) : Nat}
      %Equal.sym(Z.C,integer(next),next,advance(z,r)) :
        {v == Nat.mul(denominator(head),Nat.mul(denominator(R.run(xs,_,integer(r),R.divisor2(step),b)),D.value(d))) : Nat}
      %quotient(rest,d) : {v == Nat.mul(denominator(head),_) : Nat}
      times(head,Q.divide(rest,d))

def total(+a: List<&2,Q.Q>,+h: Z.C,+r: Z.C,+b: Bool) ->
  {denominator(R.sum(a,h,r,b)) == Nat.mul(accumulated(a,r),sq(common(h))) : Nat}:
  +v = denominator(R.sum(a,h,r,b))
  %run_scale(a,Z.clear(h),Z.clear(r),r,b) : {v == Nat.mul(_,sq(common(h))) : Nat}
  %Equal.sym(Z.C,integer(Z.clear(h)),Z.clear(h),clear_int(h)) :
    {v == Nat.mul(denominator(R.run(a,_,integer(Z.clear(r)),R.divisor2(r),b)),sq(common(h))) : Nat}
  %Equal.sym(Z.C,integer(Z.clear(r)),Z.clear(r),clear_int(r)) :
    {v == Nat.mul(denominator(R.run(a,Z.clear(h),_,R.divisor2(r),b)),sq(common(h))) : Nat}
  shift(R.run(a,Z.clear(h),Z.clear(r),R.divisor2(r),b),h)
