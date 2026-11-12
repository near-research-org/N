import Base
import bend-lawful-stdlib@0.1.0.0/src/nat.bend as NatLaw
import bend-lawful-stdlib@0.1.0.0/src/sorted.bend as Sorted
import ./FTN.bend as ftn
import ./LAWS.bend as L

def L.Iso.exists(t):
  match t:
    case 0n:
      Unit{}
    case 1n+p:
      (L.Iso.exists(p), {==})

def L.Iso.is_run(r, h):
  match r:
    case ftn.BigBang{}:
      {==}
    case ftn.Tick{+b, +x}:
      (hb, hx) = h
      %Equal.sym(ftn.Isomorph, x, ftn.Run.next(b), hx) : {ftn.Tick{b, _} == ftn.Run.at(ftn.Run.len(ftn.Tick{b, x})) : ftn.Run}
      %L.Iso.is_run(b, hb) : {ftn.Tick{b, ftn.Run.next(b)} == ftn.Tick{_, ftn.Run.next(_)} : ftn.Run}
      {==}

def L.Iso.unique(r, s, hr, hs, e):
  %Equal.sym(ftn.Run, r, ftn.Run.at(ftn.Run.len(r)), L.Iso.is_run(r, hr)) : {_ == s : ftn.Run}
  %Equal.sym(ftn.Run, s, ftn.Run.at(ftn.Run.len(s)), L.Iso.is_run(s, hs)) : {ftn.Run.at(ftn.Run.len(r)) == _ : ftn.Run}
  %e : {ftn.Run.at(ftn.Run.len(r)) == ftn.Run.at(_) : ftn.Run}
  {==}

def Spin.up_not(s: ftn.Spin) -> Type:
  match s:
    case ftn.Up{}:
      Empty
    case ftn.Down{}:
      Unit
    case ftn.Still{}:
      Unit

def Isomorph.up_not(i: ftn.Isomorph) -> Type:
  match i:
    case ftn.I{_, s, _, _}:
      Spin.up_not(s)

def L.Iso.not_everything(h):
  (_, hx) = h
  %hx : Isomorph.up_not(_)
  Unit{}

def L.Dir.whole_turn(d):
  match d:
    case ftn.Q0{}:
      {==}
    case ftn.Q1{}:
      {==}
    case ftn.Q2{}:
      {==}
    case ftn.Q3{}:
      {==}

def L.Dir.second_reversed(d):
  match d:
    case ftn.Q0{}:
      {==}
    case ftn.Q1{}:
      {==}
    case ftn.Q2{}:
      {==}
    case ftn.Q3{}:
      {==}

def Dir.is(a: ftn.Dir, b: ftn.Dir) -> Type:
  match a b:
    case ftn.Q0{} ftn.Q0{}:
      Unit
    case ftn.Q1{} ftn.Q1{}:
      Unit
    case ftn.Q2{} ftn.Q2{}:
      Unit
    case ftn.Q3{} ftn.Q3{}:
      Unit
    case _ _:
      Empty

def L.Dir.right_angle(d, e):
  match d:
    case ftn.Q0{}:
      %e : Dir.is(_, ftn.Q1{})
      Unit{}
    case ftn.Q1{}:
      %e : Dir.is(_, ftn.Q2{})
      Unit{}
    case ftn.Q2{}:
      %e : Dir.is(_, ftn.Q3{})
      Unit{}
    case ftn.Q3{}:
      %e : Dir.is(_, ftn.Q0{})
      Unit{}

def L.Spin.is_balls.of(bs, t, d):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(ftn.Spin, ftn.Spin.of(rest, t), ftn.Balls.sign(ftn.Balls.of(rest, t, ftn.Dir.turn(d))), L.Spin.is_balls.of(rest, t, ftn.Dir.turn(d))) : {ftn.Spin.mul(ftn.Local(t, b), _) == ftn.Balls.sign(ftn.Balls.of(Con{b, rest}, t, d)) : ftn.Spin}
      {==}

def L.Spin.is_balls(t):
  L.Spin.is_balls.of(ftn.Births(t), t, ftn.Q1{})

def L.Vars.merge_sorted(xs, ys):
  Sorted.sort_sorted(~Nat, ~NatLaw.ord(), List.append(&2, Nat, xs, ys))

def L.Prime.one_rejected():
  {==}

def L.Prime.two_accepted():
  {==}

def L.Prime.four_rejected():
  {==}

def L.Arrow.flip_involution(a):
  match a:
    case ftn.UpA{}:
      {==}
    case ftn.DownA{}:
      {==}

def L.Power.two_tau_isomorphism():
  {==}

def L.Power.two_tau_retains_base():
  {==}

def L.EqStmt.cancel_up_down():
  {==}

def L.Block.stepwise_doubling_holds():
  {==}

def L.Block.vacuous_premise_rejected():
  {==}

def L.Tally.spin2_at_10():
  {==}

def L.Tally.spin23_at_10():
  {==}
