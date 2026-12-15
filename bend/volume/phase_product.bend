import Base
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ../math/products.bend as A
import ./matrix_linear.bend as G
import ./jet_chain.bend as J
import ./phase_distance.bend as D
import ./rail_balance.bend as H
import ./sign_orbit.bend as Z

def part(+b: Bool,+x: Z.Atom,+y: Z.Atom) -> Nat: G.rail(b,J.mul(x,y))

def sub(+b: Bool,+x: Z.Atom,+t: Z.Atom) ->
  {G.rail(b,Z.sub(x,t)) == Nat.add(G.rail(b,x),G.rail(Bool.not(b),t)) : Nat}:
  match b x t:
    case False{} Z.Diff{+p,_} Z.Diff{_,+m}: P.add(p,m)
    case True{} Z.Diff{_,+n} Z.Diff{+q,_}: P.add(n,q)

def swap(+b: Bool,+x: Z.Atom,+y: Z.Atom) ->
  {part(b,x,y) == part(b,y,x) : Nat}:
  match b:
    case False{}:
      +l = part(False{},x,y)
      %Equal.sym(Nat,part(False{},y,x),Nat.add(Nat.mul(D.pos(y),D.pos(x)),Nat.mul(D.neg(y),D.neg(x))),G.mul(False{},y,x)) :
        {l == _ : Nat}
      %A.flip(D.pos(x),D.pos(y)) : {l == Nat.add(_,Nat.mul(D.neg(y),D.neg(x))) : Nat}
      %A.flip(D.neg(x),D.neg(y)) : {l == Nat.add(Nat.mul(D.pos(x),D.pos(y)),_) : Nat}
      G.mul(False{},x,y)
    case True{}:
      +l = part(True{},x,y)
      +a = Nat.mul(D.pos(y),D.neg(x))
      +c = Nat.mul(D.neg(y),D.pos(x))
      %Equal.sym(Nat,part(True{},y,x),Nat.add(a,c),G.mul(True{},y,x)) : {l == _ : Nat}
      %P.comm(c,a) : {l == _ : Nat}
      %A.flip(D.pos(x),D.neg(y)) : {l == Nat.add(_,a) : Nat}
      %A.flip(D.neg(x),D.pos(y)) : {l == Nat.add(Nat.mul(D.pos(x),D.neg(y)),_) : Nat}
      G.mul(True{},x,y)

def undo(+b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def right(+b: Bool,+x: Z.Atom,+y: Z.Atom,+u: Z.Atom) ->
  {part(b,x,Z.sub(y,u)) == Nat.add(part(b,x,y),part(Bool.not(b),x,u)) : Nat}:
  +k = Bool.not(b)
  +a = D.pos(x)
  +c = D.neg(x)
  +l = part(b,x,Z.sub(y,u))
  +m = Nat.mul(a,G.rail(b,y))
  +n = Nat.mul(c,G.rail(k,y))
  +s = Nat.mul(a,G.rail(k,u))
  +t = Nat.mul(c,G.rail(Bool.not(k),u))
  %Equal.sym(Nat,part(b,x,y),Nat.add(m,n),G.mul(b,x,y)) : {l == Nat.add(_,part(k,x,u)) : Nat}
  %Equal.sym(Nat,part(k,x,u),Nat.add(s,t),G.mul(k,x,u)) : {l == Nat.add(Nat.add(m,n),_) : Nat}
  %P.interchange(m,s,n,t) : {l == _ : Nat}
  %P.add_right(a,G.rail(b,y),G.rail(k,u)) : {l == Nat.add(_,Nat.add(n,t)) : Nat}
  %P.add_right(c,G.rail(k,y),G.rail(Bool.not(k),u)) : {l == Nat.add(Nat.mul(a,Nat.add(G.rail(b,y),G.rail(k,u))),_) : Nat}
  %sub(b,y,u) : {l == Nat.add(Nat.mul(a,_),Nat.mul(c,Nat.add(G.rail(k,y),G.rail(Bool.not(k),u)))) : Nat}
  %sub(k,y,u) : {l == Nat.add(Nat.mul(a,G.rail(b,Z.sub(y,u))),Nat.mul(c,_)) : Nat}
  G.mul(b,x,Z.sub(y,u))

def left(+b: Bool,+x: Z.Atom,+y: Z.Atom,+t: Z.Atom) ->
  {part(b,Z.sub(x,t),y) == Nat.add(part(b,x,y),part(Bool.not(b),t,y)) : Nat}:
  +k = Bool.not(b)
  +l = part(b,y,Z.sub(x,t))
  %swap(b,y,Z.sub(x,t)) : {_ == Nat.add(part(b,x,y),part(k,t,y)) : Nat}
  %swap(b,y,x) : {l == Nat.add(_,part(k,t,y)) : Nat}
  %swap(k,y,t) : {l == Nat.add(part(b,y,x),_) : Nat}
  right(b,y,x,t)

# Preserve the two rails while exposing all four products.
def expand(+b: Bool,+x: Z.Atom,+y: Z.Atom,+t: Z.Atom,+u: Z.Atom) ->
  {part(b,Z.sub(x,t),Z.sub(y,u)) ==
    Nat.add(part(b,x,y),Nat.add(part(Bool.not(b),x,u),Nat.add(part(Bool.not(b),t,y),part(b,t,u)))) : Nat}:
  +k = Bool.not(b)
  +v = Z.sub(y,u)
  +l = part(b,Z.sub(x,t),v)
  +a = part(b,x,y)
  +c = part(k,x,u)
  +d = part(k,t,y)
  %P.assoc(a,c,Nat.add(d,part(b,t,u))) : {l == _ : Nat}
  %right(b,x,y,u) : {l == Nat.add(_,Nat.add(d,part(b,t,u))) : Nat}
  %undo(b) : {l == Nat.add(part(b,x,v),Nat.add(d,part(_,t,u))) : Nat}
  %right(k,t,y,u) : {l == Nat.add(part(b,x,v),_) : Nat}
  left(b,x,v,t)

def fix(+x: Z.Atom,+y: Z.Atom,+w: Z.Atom,+h: {D.same(y,w) == True{} : Bool}) ->
  H.Same(part(False{},x,y),part(True{},x,y),part(False{},x,w),part(True{},x,w)):
  +a = D.pos(x)
  +b = D.neg(x)
  +c = D.pos(y)
  +d = D.neg(y)
  +e = D.pos(w)
  +f = D.neg(w)
  +l = Nat.add(Nat.mul(a,c),Nat.mul(b,d))
  +m = Nat.add(Nat.mul(a,d),Nat.mul(b,c))
  +r = Nat.add(Nat.mul(a,e),Nat.mul(b,f))
  %Equal.sym(Nat,part(False{},x,y),l,G.mul(False{},x,y)) :
    H.Same(_,part(True{},x,y),part(False{},x,w),part(True{},x,w))
  %Equal.sym(Nat,part(True{},x,y),m,G.mul(True{},x,y)) : H.Same(l,_,part(False{},x,w),part(True{},x,w))
  %Equal.sym(Nat,part(False{},x,w),r,G.mul(False{},x,w)) : H.Same(l,m,_,part(True{},x,w))
  %Equal.sym(Nat,part(True{},x,w),Nat.add(Nat.mul(a,f),Nat.mul(b,e)),G.mul(True{},x,w)) : H.Same(l,m,r,_)
  H.add(Nat.mul(a,c),Nat.mul(a,d),Nat.mul(a,e),Nat.mul(a,f),
        Nat.mul(b,d),Nat.mul(b,c),Nat.mul(b,f),Nat.mul(b,e),
        H.scale(a,c,d,e,f,D.read(y,w,h)),H.scale(b,d,c,f,e,D.reverse(y,w,h)))

def change(+x: Z.Atom,+v: Z.Atom,+w: Z.Atom,h: {D.same(x,v) == True{} : Bool}) ->
  H.Same(part(False{},x,w),part(True{},x,w),part(False{},v,w),part(True{},v,w)):
  %swap(False{},w,x) : H.Same(_,part(True{},x,w),part(False{},v,w),part(True{},v,w))
  %swap(True{},w,x) : H.Same(part(False{},w,x),_,part(False{},v,w),part(True{},v,w))
  %swap(False{},w,v) : H.Same(part(False{},w,x),part(True{},w,x),_,part(True{},v,w))
  %swap(True{},w,v) : H.Same(part(False{},w,x),part(True{},w,x),part(False{},w,v),_)
  fix(w,x,v,h)

def congruent(+x: Z.Atom,+y: Z.Atom,+v: Z.Atom,+w: Z.Atom,
              h: {D.same(x,v) == True{} : Bool},k: {D.same(y,w) == True{} : Bool}) ->
  H.Same(part(False{},x,y),part(True{},x,y),part(False{},v,w),part(True{},v,w)):
  H.trans(part(False{},x,y),part(True{},x,y),part(False{},x,w),part(True{},x,w),
          part(False{},v,w),part(True{},v,w),fix(x,y,w,k),change(x,v,w,h))
