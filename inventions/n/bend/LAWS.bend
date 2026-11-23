import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-lawful-stdlib@0.1.0.0/src/nat.bend as NatLaw
import bend-lawful-stdlib@0.1.0.0/src/sorted.bend as Sorted
import ./FTN.bend as ftn
import ./Read.bend as read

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

law SInt.neg_involution:
  for +x: ftn.SInt
  {ftn.SInt.neg(ftn.SInt.neg(x)) == x : ftn.SInt}

law Poly.neg_involution:
  for +p: List<&2, ftn.Mono>
  {ftn.Poly.neg(ftn.Poly.neg(p)) == p : List<&2, ftn.Mono>}

law Cross3D.flip_involution:
  for +c: ftn.Cross3D
  {ftn.Cross3D.flip(ftn.Cross3D.flip(c)) == c : ftn.Cross3D}

law Axis.cross_self_still:
  for +a: ftn.Axis
  {ftn.Axis.cross(a, a) == ftn.CrossStill{} : ftn.Cross3D}

law Axis.cross_anticomm:
  for +a: ftn.Axis
  for +b: ftn.Axis
  {ftn.Axis.cross(b, a) == ftn.Cross3D.flip(ftn.Axis.cross(a, b)) : ftn.Cross3D}

law Parse.rejects_empty_and_utf8_text:
  {Bool.and(
    Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.bytes(Bytes.new(0))),
    Bool.and(
      Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.bytes(Bytes.from_string("a = b\n"))),
      Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.bytes(Bytes.from_string("{\"runs\":[]}"))))) == True{} : Bool}

law Parse.rejects_bad_magic_and_version:
  {Bool.and(
    Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("884e334401010101010200000101020000")),
    Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e334402010101010200000101020000"))) == True{} : Bool}

law Parse.rejects_noncanonical_and_overflow_varint:
  {Bool.and(
    Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e33440181000101010200000101020000")),
    Bool.and(
      Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e33440101010101028000000101020000")),
      Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e33440101010101028080808001000101020000")))) == True{} : Bool}

law Parse.rejects_bad_axis_and_trailing_byte:
  {Bool.and(
    Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e334401010101030200000101020000")),
    Bool.and(
      Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e334401010101010300000101020000")),
      Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e33440101010101020000010102000000")))) == True{} : Bool}

law Parse.rejects_zero_counts:
  {Bool.and(
    Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e33440100")),
    Bool.and(
      Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e3344010100")),
      Bool.and(
        Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e3344010101000101020000")),
        Maybe.is_none(&2, List<&2, ftn.Run3D>, read.Parse.hex("894e3344010101010102000000"))))) == True{} : Bool}

law Parse.accepts_minimal_binary_n3d:
  {read.Parse.hex("894e334401010101010201000101020001") ==
    Some{[ftn.Run3D{[ftn.TickIso{
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}}],
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{1n}}]}]}]} : Maybe<&2, List<&2, ftn.Run3D>>}

law Step3D.unit_base_cross:
  {ftn.Step3D.dist_eq(
    ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}},
    ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{1n}}) == True{} : Bool}

law Step3D.distinct_axis_rejected:
  {ftn.Step3D.dist_eq(
    ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}},
    ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{1n}, ftn.Eps{}}) == False{} : Bool}

law Step3D.retains_lhs_tag:
  {ftn.Atom.same_tag(
    ftn.Step3D.lhs_of(ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}}),
    ftn.Step3D.lhs_of(ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{1n}})) == False{} : Bool}

law Step3D.caste_free_symmetry:
  {ftn.Step3D.dist_eq(
    ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{1n}, ftn.Mint{2n}},
    ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{2n}, ftn.Mint{1n}}) == True{} : Bool}

law TickIso.stillness_from_self_axis:
  {ftn.TickIso.check_single(
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{1n}, ftn.Mint{2n}},
       ftn.Step3D{ftn.Ax1{}, ftn.Ax0{}, ftn.Mint{1n}, ftn.Mint{2n}}],
      [ftn.Step3D{ftn.Ax0{}, ftn.Ax0{}, ftn.Eps{}, ftn.Eps{}}]}) == True{} : Bool}

law TickIso.stillness_without_zero:
  {ftn.TickIso.check_single(
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{2n}},
       ftn.Step3D{ftn.Ax2{}, ftn.Ax1{}, ftn.Mint{1n}, ftn.Mint{2n}}],
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Eps{}},
       ftn.Step3D{ftn.Ax0{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]}) == True{} : Bool}

law TickIso.coaxial_commutativity_holds:
  {ftn.TickIso.check_single(
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{1n}, ftn.Mint{2n}},
       ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{1n}, ftn.Mint{3n}}],
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{1n}, ftn.Mint{3n}},
       ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{1n}, ftn.Mint{2n}}]}) == True{} : Bool}

law TickIso.orthogonal_noncommutativity_rejected:
  {ftn.TickIso.check_single(
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{2n}},
       ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{3n}, ftn.Mint{4n}}],
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{3n}, ftn.Mint{4n}},
       ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{2n}}]}) == False{} : Bool}

law TickIso.excursion_undoing_holds:
  {ftn.TickIso.check_single(
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}},
       ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{2n}, ftn.Mint{3n}},
       ftn.Step3D{ftn.Ax0{}, ftn.Ax2{}, ftn.Mint{2n}, ftn.Mint{3n}},
       ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{4n}, ftn.Eps{}}],
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{1n}},
       ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{4n}}]}) == True{} : Bool}

law Run3D.entailed_excursion_collapses:
  {Maybe.is_some(&2, ftn.CheckedRun,
    ftn.Run3D.check(1n, ftn.Run3D{[
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{2n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{3n}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}},
         ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{2n}, ftn.Eps{}},
         ftn.Step3D{ftn.Ax0{}, ftn.Ax2{}, ftn.Mint{3n}, ftn.Eps{}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{4n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{1n}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{4n}}]}]})) == True{} : Bool}

law Run3D.vacuous_cross_axis_premise_rejected:
  {ftn.Run3D.check(1n, ftn.Run3D{[
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}}],
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{2n}, ftn.Eps{}}]},
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{3n}, ftn.Eps{}}],
      [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{4n}, ftn.Eps{}}]}]}) == None{} : Maybe<&2, ftn.CheckedRun>}

law Cert.zero_w_rejected:
  for +q: List<&2, ftn.Mono>
  for +ns: List<&2, List<&2, ftn.Mono>>
  for +ps: List<&2, List<&2, ftn.Mono>>
  {ftn.Cert.verify(Nil{}, q, ns, ps) == False{} : Bool}

law Cert.neg_head_w_rejected:
  for +n: Nat
  for +vs: List<&2, Nat>
  for +rest: List<&2, ftn.Mono>
  for +q: List<&2, ftn.Mono>
  for +ns: List<&2, List<&2, ftn.Mono>>
  for +ps: List<&2, List<&2, ftn.Mono>>
  {ftn.Cert.verify(Con{ftn.M{ftn.NegS{n}, vs}, rest}, q, ns, ps) == False{} : Bool}

law Cert.validate_sound:
  for +c: ftn.Cert
  for +q: List<&2, ftn.Mono>
  for +ps: List<&2, List<&2, ftn.Mono>>
  {ftn.Cert.valid_option(ftn.Cert.validate(c, q, ps), q, ps) == True{} : Bool}

law Run3D.distributivity_holds:
  {Maybe.is_some(&2, ftn.CheckedRun,
    ftn.Run3D.check(1n, ftn.Run3D{[
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{1n}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{2n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{3n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{4n}, ftn.Mint{3n}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{4n}, ftn.Mint{1n}},
         ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{4n}, ftn.Mint{2n}}]}]})) == True{} : Bool}

law Run3D.lorentz_schwarzschild_holds:
  {Maybe.is_some(&2, ftn.CheckedRun,
    ftn.Run3D.check(1n, ftn.Run3D{[
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{1n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{2n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{3n}, ftn.Mint{3n}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Mint{4n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{2n}, ftn.Eps{}},
         ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{5n}, ftn.Mint{5n}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Eps{}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{5n}, ftn.Mint{3n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{2n}, ftn.Mint{4n}},
         ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Mint{4n}}]}]})) == True{} : Bool}

law Run3D.emergent_spin_norm_holds:
  {Maybe.is_some(&2, ftn.CheckedRun,
    ftn.Run3D.check(1n, ftn.Run3D{[
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{4n}, ftn.Mint{4n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{1n}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{2n}, ftn.Mint{2n}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{3n}, ftn.Mint{3n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{6n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{5n}, ftn.Mint{1n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{7n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{5n}, ftn.Mint{2n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{8n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{5n}, ftn.Mint{3n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{9n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{5n}, ftn.Mint{4n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{9n}, ftn.Mint{9n}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{6n}, ftn.Mint{6n}},
         ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{7n}, ftn.Mint{7n}},
         ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{8n}, ftn.Mint{8n}}]}]})) == True{} : Bool}

law Run3D.emergent_invariant_axis_holds:
  {Maybe.is_some(&2, ftn.CheckedRun,
    ftn.Run3D.check(1n, ftn.Run3D{[
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{5n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{4n}, ftn.Mint{1n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{6n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{4n}, ftn.Mint{2n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{7n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{4n}, ftn.Mint{3n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{9n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{8n}, ftn.Mint{1n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{10n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{8n}, ftn.Mint{2n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{11n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{8n}, ftn.Mint{3n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{6n}, ftn.Mint{11n}},
         ftn.Step3D{ftn.Ax2{}, ftn.Ax1{}, ftn.Mint{7n}, ftn.Mint{10n}},
         ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{7n}, ftn.Mint{9n}},
         ftn.Step3D{ftn.Ax0{}, ftn.Ax2{}, ftn.Mint{5n}, ftn.Mint{11n}},
         ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{5n}, ftn.Mint{10n}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax0{}, ftn.Mint{6n}, ftn.Mint{9n}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax0{}, ftn.Eps{}, ftn.Eps{}}]}]})) == True{} : Bool}

law Run3D.log_tick_relativity_holds:
  {Maybe.is_some(&2, ftn.CheckedRun,
    ftn.Run3D.check(1n, ftn.Run3D{[
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{2n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{3n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{3n}, ftn.Mint{4n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{2n}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{3n}, ftn.Mint{5n}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{2n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{6n}, ftn.Mint{4n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{5n}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{7n}, ftn.Mint{4n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{6n}, ftn.Mint{6n}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{7n}, ftn.Mint{7n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]}]})) == True{} : Bool}

law Run3D.scope_half_turn_holds:
  {Maybe.is_some(&2, ftn.CheckedRun,
    ftn.Run3D.check(1n, ftn.Run3D{[
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{1n}, ftn.Mint{2n}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{1n}, ftn.Mint{2n}},
         ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{1n}, ftn.Mint{2n}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{1n}, ftn.Eps{}}]}]})) == True{} : Bool}

law Run3D.shared_turn_cancels:
  {Maybe.is_some(&2, ftn.CheckedRun,
    ftn.Run3D.check(1n, ftn.Run3D{[
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{3n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{2n}, ftn.Mint{3n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{1n}, ftn.Eps{}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{2n}, ftn.Eps{}}]}]})) == True{} : Bool}

law Run3D.reciprocal_power_chain_holds:
  {Maybe.is_some(&2, ftn.CheckedRun,
    ftn.Run3D.check(1n, ftn.Run3D{[
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{2n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{2n}, ftn.Mint{2n}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Mint{3n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{2n}, ftn.Mint{3n}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Eps{}, ftn.Mint{4n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{4n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{3n}}]}]})) == True{} : Bool}

law Run3D.friedmann_scaling_holds:
  {Maybe.is_some(&2, ftn.CheckedRun,
    ftn.Run3D.check(1n, ftn.Run3D{[
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{2n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{2n}, ftn.Mint{2n}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Mint{3n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{2n}, ftn.Mint{3n}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Eps{}, ftn.Mint{4n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{2n}, ftn.Mint{4n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{5n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{6n}, ftn.Mint{6n}}],
        [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{7n}, ftn.Mint{4n}},
         ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{8n}, ftn.Mint{5n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{1n}, ftn.Mint{6n}}],
        [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Eps{}, ftn.Mint{9n}}]},
      ftn.TickIso{
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{9n}, ftn.Mint{9n}}],
        [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{7n}, ftn.Mint{2n}},
         ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{8n}, ftn.Mint{3n}}]}]})) == True{} : Bool}

law Run3D.vacuous_premise_rejected:
  {ftn.Run3D.check(1n, ftn.Run3D{[
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{1n}}],
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{1n}},
       ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Mint{1n}}]},
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{2n}, ftn.Eps{}}],
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{3n}, ftn.Eps{}}]}]}) == None{} : Maybe<&2, ftn.CheckedRun>}

law Run3D.contradictory_bases_rejected:
  {ftn.Run3D.check(1n, ftn.Run3D{[
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Eps{}}],
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}},
       ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]},
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{1n}, ftn.Eps{}}],
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Eps{}},
       ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Eps{}},
       ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Eps{}}]},
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Eps{}, ftn.Eps{}}],
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax0{}, ftn.Eps{}, ftn.Eps{}}]}]}) == None{} : Maybe<&2, ftn.CheckedRun>}

law Run3D.vacuous_irrat_singular_rejected:
  {ftn.Run3D.check(1n, ftn.Run3D{[
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{1n}, ftn.Mint{1n}}],
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}},
       ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Eps{}, ftn.Eps{}}]},
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{1n}, ftn.Mint{2n}},
       ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Mint{5n}}],
      [ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Mint{1n}, ftn.Mint{3n}},
       ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Mint{4n}},
       ftn.Step3D{ftn.Ax2{}, ftn.Ax0{}, ftn.Eps{}, ftn.Eps{}}]},
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Eps{}, ftn.Mint{2n}},
       ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Eps{}, ftn.Mint{2n}},
       ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{1n}, ftn.Mint{5n}}],
      [ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Eps{}, ftn.Mint{3n}},
       ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Eps{}, ftn.Mint{3n}},
       ftn.Step3D{ftn.Ax0{}, ftn.Ax1{}, ftn.Mint{1n}, ftn.Mint{4n}}]},
    ftn.TickIso{
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{6n}, ftn.Eps{}}],
      [ftn.Step3D{ftn.Ax1{}, ftn.Ax2{}, ftn.Mint{7n}, ftn.Eps{}}]}]}) == None{} : Maybe<&2, ftn.CheckedRun>}

law Tally.spin2_at_10:
  {ftn.Tally(10n, [2n]) == ftn.Pos{2n} : ftn.SInt}

law Tally.spin23_at_10:
  {ftn.Tally(10n, [2n, 3n]) == ftn.Pos{1n} : ftn.SInt}
