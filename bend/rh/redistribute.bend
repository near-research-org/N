import Base
import ../adder/monotone.bend as M
import ../math/rational.bend as Q
import ../math/units.bend as U
import ../volume/determinant.bend as D
import ./height.bend as V
import ./pairings.bend as J
import ./reference_gram.bend as H
import ./places.bend as Z

# This substitution preserves the determinant and both total prices.
# The two sites see different losses. The original fees cannot be reused.
def lift() -> Q.Q: Q.frac(2n,0n,80n)
def scale() -> Q.Q: Q.natural(12n)
def ratio() -> Q.same(D.run(J.base(),D.det(2n)),Q.mul(H.norm(),Q.mul(Q.pow(2n,lift()),scale()))): {==}

def reject(-T: Type,+b: Bool,h: {b == True{} : Bool},bad: {b == False{} : Bool}) -> T:
  M.impossible(T,%bad : {_ == True{} : Bool} h)

def at_three() -> Bool: V.accepts(~Z.vp,~Z.vm,J.second(2n),Z.Diff{0n,0n},lift(),2n,1n,2n)
def at_two() -> Bool: V.accepts(~Z.wp,~Z.wm,J.first(0n),Z.Diff{0n,0n},scale(),1n,0n,1n)
def three() -> {at_three() == False{} : Bool}: {==}
def two() -> {at_two() == False{} : Bool}: {==}

def lift_fails(-T: Type,+q: Q.Q,
               bad: {V.accepts(~Z.vp,~Z.vm,J.second(2n),Z.Diff{0n,0n},q,2n,1n,2n) == False{} : Bool},
               h: V.Local(~Z.vp,~Z.vm,J.sites(),J.readings(0n,2n),J.free(),q,2n)) -> T:
  (_,rest) = h
  (second,_) = rest
  reject(T,V.accepts(~Z.vp,~Z.vm,J.second(2n),Z.Diff{0n,0n},q,2n,1n,2n),second,bad)

def scale_fails(-T: Type,+q: Q.Q,
                bad: {V.accepts(~Z.wp,~Z.wm,J.first(0n),Z.Diff{0n,0n},q,1n,0n,1n) == False{} : Bool},
                h: V.Local(~Z.wp,~Z.wm,J.sites(),J.readings(0n,2n),J.free(),q,1n)) -> T:
  (first,_) = h
  reject(T,V.accepts(~Z.wp,~Z.wm,J.first(0n),Z.Diff{0n,0n},q,1n,0n,1n),first,bad)

def stages() -> V.Lift(J.sites(),J.readings(0n,2n),2n,3n,2n,10n,2n):
  (lift(),2n,[1n,0n],[0n,4n],[Z.Diff{0n,4n},Z.Diff{4n,0n}],
    (({==},({==},(U.one(2n),((2n,1n,{==}),{==})))),
     (({==},({==},((1n,40n,{==}),(U.one(3n),{==})))),
      (({==},({==},{==})),{==}))))

def normalization() -> V.Normal(J.sites(),J.readings(0n,2n),2n,2n):
  (scale(),1n,[2n,1n],[0n,0n],[Z.Diff{4n,0n},Z.Diff{0n,4n}],
    (({==},({==},((1n,1n,{==}),((1n,1n,{==}),{==})))),
     (({==},({==},(U.one(2n),(U.one(3n),{==})))),
      (({==},({==},{==})),{==}))))
