import Base
import ./N.bend as n
import ./LAWS.bend as L

def L.Iso.exists(t):
  match t:
    case 0n:
      Unit{}
    case 1n+p:
      (L.Iso.exists(p), {==})

def L.Iso.is_run(r, h):
  match r:
    case n.BigBang{}:
      {==}
    case n.Tick{+b, +x}:
      (hb, hx) = h
      %Equal.sym(n.Isomorph, x, n.Run.next(b), hx) : {n.Tick{b, _} == n.Run.at(n.Run.len(n.Tick{b, x})) : n.Run}
      %L.Iso.is_run(b, hb) : {n.Tick{b, n.Run.next(b)} == n.Tick{_, n.Run.next(_)} : n.Run}
      {==}

def L.Iso.unique(r, s, hr, hs, e):
  %Equal.sym(n.Run, r, n.Run.at(n.Run.len(r)), L.Iso.is_run(r, hr)) : {_ == s : n.Run}
  %Equal.sym(n.Run, s, n.Run.at(n.Run.len(s)), L.Iso.is_run(s, hs)) : {n.Run.at(n.Run.len(r)) == _ : n.Run}
  %e : {n.Run.at(n.Run.len(r)) == n.Run.at(_) : n.Run}
  {==}

def Spin.up_not(s: n.Spin) -> Type:
  match s:
    case n.Up{}:
      Empty
    case n.Down{}:
      Unit
    case n.Still{}:
      Unit

def Isomorph.up_not(i: n.Isomorph) -> Type:
  match i:
    case n.I{_, s, _, _}:
      Spin.up_not(s)

def L.Iso.not_everything(h):
  (_, hx) = h
  %hx : Isomorph.up_not(_)
  Unit{}

def L.Dir.whole_turn(d):
  match d:
    case n.Q0{}:
      {==}
    case n.Q1{}:
      {==}
    case n.Q2{}:
      {==}
    case n.Q3{}:
      {==}

def L.Dir.second_reversed(d):
  match d:
    case n.Q0{}:
      {==}
    case n.Q1{}:
      {==}
    case n.Q2{}:
      {==}
    case n.Q3{}:
      {==}

def Dir.is(a: n.Dir, b: n.Dir) -> Type:
  match a b:
    case n.Q0{} n.Q0{}:
      Unit
    case n.Q1{} n.Q1{}:
      Unit
    case n.Q2{} n.Q2{}:
      Unit
    case n.Q3{} n.Q3{}:
      Unit
    case _ _:
      Empty

def Dir.is_refl(d: n.Dir) -> Dir.is(d, d):
  match d:
    case n.Q0{}:
      Unit{}
    case n.Q1{}:
      Unit{}
    case n.Q2{}:
      Unit{}
    case n.Q3{}:
      Unit{}

def L.Dir.right_angle(d, e):
  match d:
    case n.Q0{}:
      %e : Dir.is(_, n.Q1{})
      Unit{}
    case n.Q1{}:
      %e : Dir.is(_, n.Q2{})
      Unit{}
    case n.Q2{}:
      %e : Dir.is(_, n.Q3{})
      Unit{}
    case n.Q3{}:
      %e : Dir.is(_, n.Q0{})
      Unit{}

def L.Dir.not_reversed(d, e):
  match d:
    case n.Q0{}:
      %e : Dir.is(_, n.Q1{})
      Unit{}
    case n.Q1{}:
      %e : Dir.is(_, n.Q2{})
      Unit{}
    case n.Q2{}:
      %e : Dir.is(_, n.Q3{})
      Unit{}
    case n.Q3{}:
      %e : Dir.is(_, n.Q0{})
      Unit{}

law Spin.is_balls.of:
  for +t: Nat
  for +bs: List<&2, Nat>
  for +d: n.Dir
  {n.Spin.of(t, bs) == n.Balls.sign(n.Balls.of(t, bs, d)) : n.Spin}

def Spin.is_balls.of(t, bs, d):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(n.Spin, n.Spin.of(t, rest), n.Balls.sign(n.Balls.of(t, rest, n.Dir.turn(d))), Spin.is_balls.of(t, rest, n.Dir.turn(d))) : {n.Spin.mul(n.Local(t, b), _) == n.Balls.sign(n.Balls.of(t, Con{b, rest}, d)) : n.Spin}
      {==}

def L.Spin.is_balls(t):
  Spin.is_balls.of(t, n.Births(t), n.Q0{})
