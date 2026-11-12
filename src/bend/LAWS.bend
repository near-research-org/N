import Base
import bend-lawful-stdlib@0.1.0.0/src/nat.bend as NatLaw
import bend-lawful-stdlib@0.1.0.0/src/sorted.bend as Sorted
import ./FTN.bend as ftn

law Iso.exists:
  for +t: Nat
  ftn.Iso(ftn.Run.at(t))

law Iso.is_run:
  for +r: ftn.Run
  for h: ftn.Iso(r)
  {r == ftn.Run.at(ftn.Run.len(r)) : ftn.Run}

law Iso.unique:
  for +r: ftn.Run
  for +s: ftn.Run
  for hr: ftn.Iso(r)
  for hs: ftn.Iso(s)
  for e: {ftn.Run.len(r) == ftn.Run.len(s) : Nat}
  {r == s : ftn.Run}

law Iso.not_everything:
  for h: ftn.Iso(ftn.Tick{ftn.BigBang{}, ftn.I{1n, ftn.Down{}, ftn.NegS{0n}, []}})
  Empty

law Dir.whole_turn:
  for +d: ftn.Dir
  {ftn.Dir.turn(ftn.Dir.turn(ftn.Dir.turn(ftn.Dir.turn(d)))) == d : ftn.Dir}

law Dir.second_reversed:
  for +d: ftn.Dir
  {ftn.Dir.turn(ftn.Dir.turn(d)) == ftn.Dir.opp(d) : ftn.Dir}

law Dir.right_angle:
  for +d: ftn.Dir
  for e: {ftn.Dir.turn(d) == d : ftn.Dir}
  Empty

law Spin.is_balls.of:
  for +bs: List<&2, Nat>
  for +t: Nat
  for +d: ftn.Dir
  {ftn.Spin.of(bs, t) == ftn.Balls.sign(ftn.Balls.of(bs, t, d)) : ftn.Spin}

law Spin.is_balls:
  for +t: Nat
  {ftn.Spin.at(t) == ftn.Balls.sign(ftn.Balls.at(t)) : ftn.Spin}

law Vars.merge_sorted:
  for xs: List<&2, Nat>
  for ys: List<&2, Nat>
  Sorted.Sorted(~Nat, ~NatLaw.ord(), ftn.Vars.merge(xs, ys))

law Prime.one_rejected:
  {ftn.Prime.check(1n) == False{} : Bool}

law Prime.two_accepted:
  {ftn.Prime.check(2n) == True{} : Bool}

law Prime.four_rejected:
  {ftn.Prime.check(4n) == False{} : Bool}

law Arrow.flip_involution:
  for +a: ftn.Arrow
  {ftn.Arrow.flip(ftn.Arrow.flip(a)) == a : ftn.Arrow}

law Power.two_tau_isomorphism:
  {ftn.Power.dist_eq(
    ftn.Pow{ftn.PrimeLitB{2n}, ftn.UpA{}, ftn.BareTau{}},
    ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.AtomTau{ftn.NumAmt{2n}}}) == True{} : Bool}

law Power.two_tau_retains_base:
  {ftn.Base.same_tag(
    ftn.Power.base_of(ftn.Pow{ftn.PrimeLitB{2n}, ftn.UpA{}, ftn.BareTau{}}),
    ftn.Power.base_of(ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.AtomTau{ftn.NumAmt{2n}}})) == False{} : Bool}

law EqStmt.cancel_up_down:
  {ftn.EqStmt.check_single(
    ftn.EqS{
      [ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.BareTau{}}, ftn.Pow{ftn.EpsB{}, ftn.DownA{}, ftn.BareTau{}}],
      [ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.AtomTau{ftn.NumAmt{0n}}}]}) == True{} : Bool}

law Block.stepwise_doubling_holds:
  {Maybe.is_some(&2, ftn.CheckedBlock,
    ftn.Block.check_multi(1n, 3n,
      [ftn.EqS{[ftn.Pow{ftn.PrimeLitB{2n}, ftn.UpA{}, ftn.AtomTau{ftn.VarAmt{ftn.SV_T{}}}}],
               [ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.AtomTau{ftn.VarAmt{ftn.SV_U{}}}}]},
       ftn.EqS{[ftn.Pow{ftn.PrimeLitB{2n}, ftn.UpA{}, ftn.AtomTau{ftn.VarAmt{ftn.SV_U{}}}}],
               [ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.AtomTau{ftn.VarAmt{ftn.SV_V{}}}}]}],
      ftn.EqS{[ftn.Pow{ftn.PrimeLitB{2n}, ftn.UpA{}, ftn.AtomTau{ftn.VarAmt{ftn.SV_T{}}}},
               ftn.Pow{ftn.PrimeLitB{2n}, ftn.UpA{}, ftn.AtomTau{ftn.VarAmt{ftn.SV_T{}}}}],
              [ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.AtomTau{ftn.VarAmt{ftn.SV_V{}}}}]})) == True{} : Bool}

law Block.vacuous_premise_rejected:
  {ftn.Block.check_multi(1n, 2n,
    [ftn.EqS{[ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.AtomTau{ftn.VarAmt{ftn.SV_T{}}}}],
             [ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.AtomTau{ftn.NumAmt{0n}}}]}],
    ftn.EqS{[ftn.Pow{ftn.PrimeLitB{2n}, ftn.UpA{}, ftn.AtomTau{ftn.VarAmt{ftn.SV_T{}}}}],
            [ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.AtomTau{ftn.NumAmt{0n}}}]}) == None{} : Maybe<&2, ftn.CheckedBlock>}

law Tally.spin2_at_10:
  {ftn.Tally(10n, [2n]) == ftn.Pos{2n} : ftn.SInt}

law Tally.spin23_at_10:
  {ftn.Tally(10n, [2n, 3n]) == ftn.Pos{1n} : ftn.SInt}
