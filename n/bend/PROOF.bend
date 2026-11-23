import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-lawful-stdlib@0.1.0.0/src/nat.bend as NatLaw
import bend-lawful-stdlib@0.1.0.0/src/sorted.bend as Sorted
import ./FTN.bend as ftn
import ./Read.bend as read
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

def L.SInt.neg_involution(x):
  match x:
    case ftn.Pos{0n}:
      {==}
    case ftn.Pos{1n+_}:
      {==}
    case ftn.NegS{_}:
      {==}

def L.Poly.neg_involution(p):
  match p:
    case Nil{}:
      {==}
    case Con{ftn.M{+c, +vs}, +rest}:
      %Equal.sym(ftn.SInt, ftn.SInt.neg(ftn.SInt.neg(c)), c, L.SInt.neg_involution(c)) : {Con{ftn.M{_, vs}, ftn.Poly.neg(ftn.Poly.neg(rest))} == Con{ftn.M{c, vs}, rest} : List<&2, ftn.Mono>}
      %Equal.sym(List<&2, ftn.Mono>, ftn.Poly.neg(ftn.Poly.neg(rest)), rest, L.Poly.neg_involution(rest)) : {Con{ftn.M{c, vs}, _} == Con{ftn.M{c, vs}, rest} : List<&2, ftn.Mono>}
      {==}

def L.Cross3D.flip_involution(c):
  match c:
    case ftn.CrossStill{}:
      {==}
    case ftn.CrossPos{_}:
      {==}
    case ftn.CrossNeg{_}:
      {==}

def L.Axis.cross_self_still(a):
  match a:
    case ftn.Ax0{}:
      {==}
    case ftn.Ax1{}:
      {==}
    case ftn.Ax2{}:
      {==}

def L.Axis.cross_anticomm(a, b):
  match a b:
    case ftn.Ax0{} ftn.Ax0{}:
      {==}
    case ftn.Ax0{} ftn.Ax1{}:
      {==}
    case ftn.Ax0{} ftn.Ax2{}:
      {==}
    case ftn.Ax1{} ftn.Ax0{}:
      {==}
    case ftn.Ax1{} ftn.Ax1{}:
      {==}
    case ftn.Ax1{} ftn.Ax2{}:
      {==}
    case ftn.Ax2{} ftn.Ax0{}:
      {==}
    case ftn.Ax2{} ftn.Ax1{}:
      {==}
    case ftn.Ax2{} ftn.Ax2{}:
      {==}

def L.Parse.rejects_empty_and_utf8_text():
  {==}

def L.Parse.rejects_bad_magic_and_version():
  {==}

def L.Parse.rejects_noncanonical_and_overflow_varint():
  {==}

def L.Parse.rejects_bad_axis_and_trailing_byte():
  {==}

def L.Parse.rejects_zero_counts():
  {==}

def L.Parse.accepts_minimal_binary_n3d():
  {==}

def L.Step3D.unit_base_cross():
  {==}

def L.Step3D.distinct_axis_rejected():
  {==}

def L.Step3D.retains_lhs_tag():
  {==}

def L.Step3D.caste_free_symmetry():
  {==}

def L.TickIso.stillness_from_self_axis():
  {==}

def L.TickIso.stillness_without_zero():
  {==}

def L.TickIso.coaxial_commutativity_holds():
  {==}

def L.TickIso.orthogonal_noncommutativity_rejected():
  {==}

def L.TickIso.excursion_undoing_holds():
  {==}

def L.Run3D.entailed_excursion_collapses():
  {==}

def L.Run3D.vacuous_cross_axis_premise_rejected():
  {==}

def L.Cert.zero_w_rejected(q, ns, ps):
  {==}

def L.Cert.neg_head_w_rejected(n, vs, rest, q, ns, ps):
  {==}

def Cert.validate_sound_bool(v: Bool, +w: List<&2, ftn.Mono>, +ms: List<&2, List<&2, ftn.Mono>>, +q: List<&2, ftn.Mono>, +ps: List<&2, List<&2, ftn.Mono>>, e: {ftn.Cert.verify(w, q, ms, ps) == v : Bool}) -> {ftn.Cert.valid_option(Bool.pick(Maybe<&2, ftn.Cert>, v, Some{ftn.Cert{w, ms}}, None{}), q, ps) == True{} : Bool}:
  match v:
    case False{}:
      {==}
    case True{}:
      e

def L.Cert.validate_sound(c, q, ps):
  match c:
    case ftn.Cert{+w, +ms}:
      Cert.validate_sound_bool(ftn.Cert.verify(w, q, ms, ps), w, ms, q, ps, {==})

def L.Run3D.distributivity_holds():
  {==}

def L.Run3D.lorentz_schwarzschild_holds():
  {==}

def L.Run3D.emergent_spin_norm_holds():
  {==}

def L.Run3D.emergent_invariant_axis_holds():
  {==}

def L.Run3D.log_tick_relativity_holds():
  {==}

def L.Run3D.scope_half_turn_holds():
  {==}

def L.Run3D.shared_turn_cancels():
  {==}

def L.Run3D.reciprocal_power_chain_holds():
  {==}

def L.Run3D.friedmann_scaling_holds():
  {==}

def L.Run3D.vacuous_premise_rejected():
  {==}

def L.Run3D.contradictory_bases_rejected():
  {==}

def L.Run3D.vacuous_irrat_singular_rejected():
  {==}

def L.Tally.spin2_at_10():
  {==}

def L.Tally.spin23_at_10():
  {==}
