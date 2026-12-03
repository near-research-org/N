import Base
import ./rationals.bend as B
import bend-kit-files@0.2.0.0/files.bend as Fs

# ============================================================================
# Theory of N (`ToN`) - Category Island: Bend 2 Proof Source Emitter &
# `bend --check-only` Certificate Runner (`categories/emitter.bend`)
#
# Built directly on `Base` (`File.*`, `Process.run`), `categories/rationals.bend`,
# and `bend-kit-files` (`Fs.path.parent`) in 100% pure constructive Bend 2:
# ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory
# termination.
#
# Provides:
#   1. Exact binary `Pos` arithmetic (decimal rendering, subtraction, exact
#      binary division, binary GCD) and lowest-terms rational normalization
#   2. Total Bend 2 literal emitters (`emit_nat`, `emit_pos`, `emit_z`,
#      `emit_q`, `emit_hq`) and human-readable formatter (`emit_q_pretty`)
#   3. Universal mitosis birth-threshold proof synthesizer (`CutSpec`,
#      `emit_birth_proof`) certifying `∀β: graph is β-prime iff β >= beta_star`
#   4. Standalone zero-axiom verification certificate emitters
#      (`emit_four_axis_cert`, `emit_two_prime_fusion_cert`)
#   5. Certificate writer & `bend --check-only` runner (`CertResult`,
#      `write_and_verify`)
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Control-Flow & String Helpers
# ----------------------------------------------------------------------------

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}: t(Unit{})
    case False{}: e(Unit{})

def sanitize_comment_char(+c: Char) -> Char:
  if_b(Char, Bool.or(Char.is_eq(c, '\n'), Char.is_eq(c, '\r')),
    _ => ' ',
    _ => c)

def sanitize_comment(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{c, rest}: SCon{sanitize_comment_char(c), sanitize_comment(rest)}

def err_pair_msg(err: U32 & String) -> String:
  (code, msg) = err
  msg ++ " (errno " ++ U32.show(code) ++ ")"

def combine_output(+out_s: String, +err_s: String) -> String:
  +t_out = String.trim(out_s)
  +t_err = String.trim(err_s)
  if_b(String, String.is_empty(t_err),
    _ => t_out,
    _ => if_b(String, String.is_empty(t_out),
      _ => t_err,
      _ => t_out ++ "\n" ++ t_err))

# ----------------------------------------------------------------------------
# 1. Exact Arbitrary-Precision `B.Pos` / `B.Q` Decimal & GCD Normalization
# ----------------------------------------------------------------------------

def pos_bits(p: B.Pos) -> Nat:
  match p:
    case B.P1{}: 1n
    case B.P0{q}: 1n+pos_bits(q)
    case B.PI{q}: 1n+pos_bits(q)

def bnat_double(k: B.BNat) -> B.BNat:
  match k:
    case B.BZ{}: B.BZ{}
    case B.BP{p}: B.BP{B.P0{p}}

def bnat_succ_double(k: B.BNat) -> B.BNat:
  match k:
    case B.BZ{}: B.BP{B.P1{}}
    case B.BP{p}: B.BP{B.PI{p}}

def bnat_pred_double(k: B.BNat) -> B.BNat:
  match k:
    case B.BZ{}: B.BZ{}
    case B.BP{p}: B.BP{B.Pos.pred_double(p)}

def pos_sub_pi_p0(c: Cmp, +d: B.BNat) -> B.BNat:
  match c:
    case LT{}: B.BZ{}
    case EQ{}: B.BP{B.P1{}}
    case GT{}: bnat_succ_double(d)

# Truncated subtraction on `B.Pos`: returns `max(a - b, 0)` as `B.BNat`.
def pos_sub(a: B.Pos, b: B.Pos) -> B.BNat:
  match a b:
    case B.P1{} _: B.BZ{}
    case B.P0{p} B.P1{}: B.BP{B.Pos.pred_double(p)}
    case B.PI{p} B.P1{}: B.BP{B.P0{p}}
    case B.P0{p} B.P0{q}: bnat_double(pos_sub(p, q))
    case B.PI{p} B.PI{q}: bnat_double(pos_sub(p, q))
    case B.PI{+p} B.P0{+q}: pos_sub_pi_p0(B.Pos.cmp(p, q), pos_sub(p, q))
    case B.P0{p} B.PI{q}: bnat_pred_double(pos_sub(p, q))

def bnat_sub_pos(r: B.BNat, +d: B.Pos) -> B.BNat:
  match r:
    case B.BZ{}: B.BZ{}
    case B.BP{p}: pos_sub(p, d)

def pos_divmod_base(d: B.Pos) -> B.BNat & B.BNat:
  match d:
    case B.P1{}: (B.BP{B.P1{}}, B.BZ{})
    case _: (B.BZ{}, B.BP{B.P1{}})

def pos_divmod_step(+q: B.BNat, +r2: B.BNat, +d: B.Pos, ge: Bool) -> B.BNat & B.BNat:
  match ge:
    case True{}: (bnat_succ_double(q), bnat_sub_pos(r2, d))
    case False{}: (bnat_double(q), r2)

def pos_divmod_p0(qr: B.BNat & B.BNat, +d: B.Pos) -> B.BNat & B.BNat:
  (+q, +r) = qr
  +r2 = bnat_double(r)
  pos_divmod_step(q, r2, d, B.BNat.dec_le(B.BP{d}, r2))

def pos_divmod_pi(qr: B.BNat & B.BNat, +d: B.Pos) -> B.BNat & B.BNat:
  (+q, +r) = qr
  +r2 = bnat_succ_double(r)
  pos_divmod_step(q, r2, d, B.BNat.dec_le(B.BP{d}, r2))

# Exact binary long division of `a` by `d`, structurally recursive on `a`.
def pos_divmod(a: B.Pos, +d: B.Pos) -> B.BNat & B.BNat:
  match a:
    case B.P1{}:
      pos_divmod_base(d)
    case B.P0{p}:
      pos_divmod_p0(pos_divmod(p, d), d)
    case B.PI{p}:
      pos_divmod_pi(pos_divmod(p, d), d)

def pos_div_exact_fin(qr: B.BNat & B.BNat) -> B.Pos:
  (q, _) = qr
  match q:
    case B.BP{p}: p
    case B.BZ{}: B.P1{}

def pos_div_exact(a: B.Pos, d: B.Pos) -> B.Pos:
  +d1 = d
  pos_div_exact_fin(pos_divmod(a, d1))

# Binary Stein GCD on `B.Pos` (every step strictly reduces `pos_bits(a) + pos_bits(b)`).
type GcdStep is Data:
  GcdDone{v: B.Pos}
  GcdNext{a: B.Pos, b: B.Pos}
  GcdDouble{a: B.Pos, b: B.Pos}

def pos_gcd_sub_r(+p: B.Pos, d: B.BNat) -> GcdStep:
  match d:
    case B.BP{k}: GcdNext{B.PI{p}, k}
    case B.BZ{}: GcdDone{B.PI{p}}

def pos_gcd_sub_l(+q: B.Pos, d: B.BNat) -> GcdStep:
  match d:
    case B.BP{k}: GcdNext{k, B.PI{q}}
    case B.BZ{}: GcdDone{B.PI{q}}

def pos_gcd_pi(+p: B.Pos, +q: B.Pos, c: Cmp) -> GcdStep:
  match c:
    case EQ{}: GcdDone{B.PI{p}}
    case LT{}: pos_gcd_sub_r(p, pos_sub(q, p))
    case GT{}: pos_gcd_sub_l(q, pos_sub(p, q))

def pos_gcd_step(a: B.Pos, b: B.Pos) -> GcdStep:
  match a b:
    case B.P0{p} B.P0{q}: GcdDouble{p, q}
    case B.P0{_} B.P1{}: GcdDone{B.P1{}}
    case B.P0{p} B.PI{q}: GcdNext{p, B.PI{q}}
    case B.P1{} B.P0{_}: GcdDone{B.P1{}}
    case B.PI{p} B.P0{q}: GcdNext{B.PI{p}, q}
    case B.P1{} B.P1{}: GcdDone{B.P1{}}
    case B.P1{} B.PI{_}: GcdDone{B.P1{}}
    case B.PI{_} B.P1{}: GcdDone{B.P1{}}
    case B.PI{+p} B.PI{+q}: pos_gcd_pi(p, q, B.Pos.cmp(p, q))

def pos_gcd_go(fuel: Nat, st: GcdStep) -> B.Pos:
  match fuel st:
    case 0n GcdDone{v}: v
    case 0n _: B.P1{}
    case 1n+_ GcdDone{v}: v
    case 1n+f GcdNext{a, b}: pos_gcd_go(f, pos_gcd_step(a, b))
    case 1n+f GcdDouble{a, b}: B.P0{pos_gcd_go(f, pos_gcd_step(a, b))}

def pos_gcd(a: B.Pos, b: B.Pos) -> B.Pos:
  +a1 = a
  +b1 = b
  pos_gcd_go(1n+Nat.add(pos_bits(a1), pos_bits(b1)), GcdNext{a1, b1})

# Base-10 decimal digits (LSB-first) via exact binary double-and-add.
def dec_double(ds: List<&2, U32>, +carry: U32) -> List<&2, U32>:
  match ds:
    case Nil{}:
      if_b(List<&2, U32>, U32.is_zero(carry),
        _ => Nil{},
        _ => Con{carry, Nil{}})
    case Con{+d, +rest}:
      +v = U32.add(U32.add(d, d), carry)
      if_b(List<&2, U32>, U32.is_ge(v, 10),
        _ => Con{U32.sub(v, 10), dec_double(rest, 1)},
        _ => Con{v, dec_double(rest, 0)})

def pos_to_dec(p: B.Pos) -> List<&2, U32>:
  match p:
    case B.P1{}: Con{1, Nil{}}
    case B.P0{q}: dec_double(pos_to_dec(q), 0)
    case B.PI{q}: dec_double(pos_to_dec(q), 1)

def dec_digits_to_str(ds: List<&2, U32>, acc: String) -> String:
  match ds:
    case Nil{}: acc
    case Con{d, rest}: dec_digits_to_str(rest, SCon{Chr{U32.add(48, d)}, acc})

def pos_show_dec(p: B.Pos) -> String:
  dec_digits_to_str(pos_to_dec(p), SNil{})

# Canonical lowest-terms reduction of `B.Q`.
def q_reduce_pos(+p: B.Pos, +d: B.Pos) -> B.Q:
  +g = pos_gcd(p, d)
  B.Q{B.Z.of_pos(pos_div_exact(p, g)), pos_div_exact(d, g)}

def q_reduce_neg(+n: B.Pos, +d: B.Pos) -> B.Q:
  +g = pos_gcd(n, d)
  B.Q{B.Z.neg(B.Z.of_pos(pos_div_exact(n, g))), pos_div_exact(d, g)}

def q_reduce_z(z: B.Z, +den: B.Pos) -> B.Q:
  match z:
    case B.Z{B.BZ{}, B.BZ{}}: B.Q.zero()
    case B.Z{B.BP{p}, B.BZ{}}: q_reduce_pos(p, den)
    case B.Z{B.BZ{}, B.BP{n}}: q_reduce_neg(n, den)
    case B.Z{B.BP{p}, B.BP{n}}: B.Q{B.Z{B.BP{p}, B.BP{n}}, den}

def q_reduce(q: B.Q) -> B.Q:
  match q:
    case B.Q{num, den}:
      q_reduce_z(B.Z.norm(num), den)

def q_eq_b(a: B.Q, b: B.Q) -> Bool:
  +a1 = a
  +b1 = b
  Bool.and(B.Q.dec_le(a1, b1), B.Q.dec_le(b1, a1))

# ----------------------------------------------------------------------------
# 2. Bend 2 Constructor Literal Emitters & Pretty Printer
# ----------------------------------------------------------------------------

def emit_nat(n: Nat) -> String:
  Nat.show(n) ++ "n"

def emit_pos(p: B.Pos) -> String:
  match p:
    case B.P1{}: "B.P1{}"
    case B.P0{q}: "B.P0{" ++ emit_pos(q) ++ "}"
    case B.PI{q}: "B.PI{" ++ emit_pos(q) ++ "}"

def emit_z_norm(z: B.Z) -> String:
  match z:
    case B.Z{B.BZ{}, B.BZ{}}:
      "B.Z.zero()"
    case B.Z{B.BP{+p}, B.BZ{}}:
      if_b(String, B.Pos.is_eq(p, B.Pos.one()),
        _ => "B.Z.one()",
        _ => "B.Z.of_pos(" ++ emit_pos(p) ++ ")")
    case B.Z{B.BZ{}, B.BP{+n}}:
      if_b(String, B.Pos.is_eq(n, B.Pos.one()),
        _ => "B.Z.neg(B.Z.one())",
        _ => "B.Z.neg(B.Z.of_pos(" ++ emit_pos(n) ++ "))")
    case B.Z{B.BP{p}, B.BP{n}}:
      "B.Z{B.BP{" ++ emit_pos(p) ++ "}, B.BP{" ++ emit_pos(n) ++ "}}"

def emit_z(z: B.Z) -> String:
  emit_z_norm(B.Z.norm(z))

def emit_q_pos_int(+p: B.Pos) -> String:
  if_b(String, B.Pos.is_eq(p, B.Pos.one()), _ => "B.Q.one()",
  _ => if_b(String, B.Pos.is_eq(p, B.Pos.two()), _ => "B.Q.two()",
  _ => if_b(String, B.Pos.is_eq(p, B.Pos.three()), _ => "B.Q.three()",
  _ => if_b(String, B.Pos.is_eq(p, B.Pos.four()), _ => "B.Q.four()",
  _ => if_b(String, B.Pos.is_eq(p, B.Pos.five()), _ => "B.Q.five()",
  _ => "B.Q.of_pos(" ++ emit_pos(p) ++ ")")))))

def emit_q_pos(+p: B.Pos, +d: B.Pos) -> String:
  if_b(String, B.Pos.is_eq(d, B.Pos.one()),
    _ => emit_q_pos_int(p),
    _ => if_b(String, Bool.and(B.Pos.is_eq(p, B.Pos.one()), B.Pos.is_eq(d, B.Pos.two())),
      _ => "B.Q.half()",
      _ => "B.Q{B.Z.of_pos(" ++ emit_pos(p) ++ "), " ++ emit_pos(d) ++ "}"))

def emit_q_neg_int(+n: B.Pos) -> String:
  if_b(String, B.Pos.is_eq(n, B.Pos.one()), _ => "B.Q.neg_one()",
  _ => if_b(String, B.Pos.is_eq(n, B.Pos.two()), _ => "B.Q.neg_two()",
  _ => if_b(String, B.Pos.is_eq(n, B.Pos.four()), _ => "B.Q.neg_four()",
  _ => "B.Q.neg(" ++ emit_q_pos_int(n) ++ ")")))

def emit_q_neg(+n: B.Pos, +d: B.Pos) -> String:
  if_b(String, B.Pos.is_eq(d, B.Pos.one()),
    _ => emit_q_neg_int(n),
    _ => "B.Q{B.Z.neg(B.Z.of_pos(" ++ emit_pos(n) ++ ")), " ++ emit_pos(d) ++ "}")

def emit_q_norm(q: B.Q) -> String:
  match q:
    case B.Q{num, +den}:
      match num:
        case B.Z{B.BZ{}, B.BZ{}}:
          "B.Q.zero()"
        case B.Z{B.BP{p}, B.BZ{}}:
          emit_q_pos(p, den)
        case B.Z{B.BZ{}, B.BP{n}}:
          emit_q_neg(n, den)
        case B.Z{B.BP{p}, B.BP{n}}:
          "B.Q{B.Z{B.BP{" ++ emit_pos(p) ++ "}, B.BP{" ++ emit_pos(n) ++ "}}, " ++ emit_pos(den) ++ "}"

def emit_q(q: B.Q) -> String:
  emit_q_norm(q_reduce(q))

def emit_hq(q: B.HQ) -> String:
  match q:
    case B.HQ{w, x, y, z}:
      "B.HQ{" ++ emit_q(w) ++ ", " ++ emit_q(x) ++ ", " ++ emit_q(y) ++ ", " ++ emit_q(z) ++ "}"

def emit_q_pretty_norm(q: B.Q) -> String:
  match q:
    case B.Q{num, +den}:
      match num:
        case B.Z{B.BZ{}, B.BZ{}}:
          "0"
        case B.Z{B.BP{+p}, B.BZ{}}:
          if_b(String, B.Pos.is_eq(den, B.Pos.one()),
            _ => pos_show_dec(p),
            _ => pos_show_dec(p) ++ "/" ++ pos_show_dec(den))
        case B.Z{B.BZ{}, B.BP{+n}}:
          if_b(String, B.Pos.is_eq(den, B.Pos.one()),
            _ => "-" ++ pos_show_dec(n),
            _ => "-" ++ pos_show_dec(n) ++ "/" ++ pos_show_dec(den))
        case B.Z{B.BP{p}, B.BP{n}}:
          "(" ++ pos_show_dec(p) ++ "-" ++ pos_show_dec(n) ++ ")/" ++ pos_show_dec(den)

def emit_q_pretty(q: B.Q) -> String:
  emit_q_pretty_norm(q_reduce(q))

# ----------------------------------------------------------------------------
# 3. Universal Mitosis Birth-Threshold Proof Synthesizer
# ----------------------------------------------------------------------------

type CutSpec is Data:
  CutSpec{vA: B.Q, vB: B.Q, wCut: B.Q, betaCrit: B.Q}

def CutSpec.vA(c: CutSpec) -> B.Q:
  CutSpec{vA, _, _, _} = c
  vA

def CutSpec.vB(c: CutSpec) -> B.Q:
  CutSpec{_, vB, _, _} = c
  vB

def CutSpec.wCut(c: CutSpec) -> B.Q:
  CutSpec{_, _, wCut, _} = c
  wCut

def CutSpec.betaCrit(c: CutSpec) -> B.Q:
  CutSpec{_, _, _, betaCrit} = c
  betaCrit

def cut_spec_eq(a: CutSpec, b: CutSpec) -> Bool:
  match a b:
    case CutSpec{aA, aB, aW, aC} CutSpec{bA, bB, bW, bC}:
      Bool.and(q_eq_b(aA, bA),
        Bool.and(q_eq_b(aB, bB),
          Bool.and(q_eq_b(aW, bW), q_eq_b(aC, bC))))

def cut_in_list(+c: CutSpec, xs: List<&2, CutSpec>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{h, +t}:
      if_b(Bool, cut_spec_eq(c, h),
        _ => True{},
        _ => cut_in_list(c, t))

def dedup_cuts_go(xs: List<&2, CutSpec>, +seen: List<&2, CutSpec>) -> List<&2, CutSpec>:
  match xs:
    case Nil{}: List.reverse(&2, CutSpec, seen)
    case Con{+c, +rest}:
      if_b(List<&2, CutSpec>, cut_in_list(c, seen),
        _ => dedup_cuts_go(rest, seen),
        _ => dedup_cuts_go(rest, Con{c, seen}))

def dedup_cuts(xs: List<&2, CutSpec>) -> List<&2, CutSpec>:
  dedup_cuts_go(xs, Nil{})

def emit_mitosis_helpers() -> String:
  String.join([
    "# Universal helper: if `wCut > 0` and `bc * (vA+vB)^2 * wCut == 3 * vA * vB * (vA+vB)`,",
    "# then `unified <= mitosis` for EVERY `beta >= bc`.",
    "def unified_le_mitosis_of_ge_crit(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +bc: B.Q, +beta: B.Q,",
    "  hcoeff_nn: B.Q.nonneg(B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)),",
    "  hcrit: B.Q.eq(B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),",
    "                B.Q.mul(bc, B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut))),",
    "  hge: B.Q.le(bc, beta)) ->",
    "  B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)):",
    "  +c = B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)",
    "  +ns = B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))",
    "  +hnn = B.Q.mul_nonneg(B.Q.sub(beta, bc), c, B.Q.nonneg_sub_of_le(bc, beta, hge), hcoeff_nn)",
    "  +hsub = R.Ring.q_eq_ideal(",
    "    {Con{M.spatial_unified_cost(vA, vB), Con{M.spatial_mitosis_cost(vA, vB, wCut, beta), Con{ns, Con{c, Con{beta, Con{bc, Nil{}}}}}}} : R.QEnv()},",
    "    R.QSub{R.QV{1}, R.QV{0}},",
    "    R.QMul{R.QSub{R.QV{4}, R.QV{5}}, R.QV{3}},",
    "    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QSub{R.QV{0}, R.QV{1}},",
    "      R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{4}, R.QV{3}}},",
    "      M.spatial_mitosis_exact_laplacian(vA, vB, wCut, beta)},",
    "    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{5}, R.QV{3}}, hcrit}, Nil{}}}, {==})",
    "  B.Q.le_of_nonneg_sub(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta),",
    "    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.sub(beta, bc), c),",
    "      B.Q.sub(M.spatial_mitosis_cost(vA, vB, wCut, beta), M.spatial_unified_cost(vA, vB)),",
    "      B.Q.eq_refl(B.Q.zero()),",
    "      B.Q.eq_sym(B.Q.sub(M.spatial_mitosis_cost(vA, vB, wCut, beta), M.spatial_unified_cost(vA, vB)),",
    "        B.Q.mul(B.Q.sub(beta, bc), c), hsub), hnn))",
    "",
    "# Universal helper: for EVERY `beta < bc`, `mitosis < unified` strictly.",
    "def mitosis_lt_unified_of_lt_crit(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +bc: B.Q, +beta: B.Q,",
    "  hcoeff_pos: B.Q.pos(B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)),",
    "  hcrit: B.Q.eq(B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),",
    "                B.Q.mul(bc, B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut))),",
    "  hlt: B.Q.lt(beta, bc)) ->",
    "  B.Q.lt(M.spatial_mitosis_cost(vA, vB, wCut, beta), M.spatial_unified_cost(vA, vB)):",
    "  +c = B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)",
    "  +ns = B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))",
    "  +hpos = B.Q.pos_mul_pos(B.Q.sub(bc, beta), c, B.Q.pos_sub_of_lt(beta, bc, hlt), hcoeff_pos)",
    "  +hsub = R.Ring.q_eq_ideal(",
    "    {Con{M.spatial_unified_cost(vA, vB), Con{M.spatial_mitosis_cost(vA, vB, wCut, beta), Con{ns, Con{c, Con{beta, Con{bc, Nil{}}}}}}} : R.QEnv()},",
    "    R.QSub{R.QV{0}, R.QV{1}},",
    "    R.QMul{R.QSub{R.QV{5}, R.QV{4}}, R.QV{3}},",
    "    Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}},",
    "      R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{4}, R.QV{3}}},",
    "      M.spatial_mitosis_exact_laplacian(vA, vB, wCut, beta)},",
    "    Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{5}, R.QV{3}}, hcrit}, Nil{}}}, {==})",
    "  B.Q.lt_of_pos_sub(M.spatial_mitosis_cost(vA, vB, wCut, beta), M.spatial_unified_cost(vA, vB),",
    "    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.sub(bc, beta), c),",
    "      B.Q.sub(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)),",
    "      B.Q.eq_refl(B.Q.zero()),",
    "      B.Q.eq_sym(B.Q.sub(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)),",
    "        B.Q.mul(B.Q.sub(bc, beta), c), hsub), hpos))"
  ], "\n")

def emit_cut_lemma(+idx: Nat, +bs_s: String, cut: CutSpec) -> String:
  CutSpec{vA, vB, wCut, betaCrit} = cut
  +vA_s = emit_q(vA)
  +vB_s = emit_q(vB)
  +wC_s = emit_q(wCut)
  +bc_s = emit_q(betaCrit)
  +idx_s = Nat.show(idx)
  String.join([
    "def cut_" ++ idx_s ++ "_stable(+beta: B.Q, hge: B.Q.le(" ++ bs_s ++ ", beta)) ->",
    "  B.Q.le(M.spatial_unified_cost(" ++ vA_s ++ ", " ++ vB_s ++ "),",
    "         M.spatial_mitosis_cost(" ++ vA_s ++ ", " ++ vB_s ++ ", " ++ wC_s ++ ", beta)):",
    "  unified_le_mitosis_of_ge_crit(" ++ vA_s ++ ", " ++ vB_s ++ ", " ++ wC_s ++ ", " ++ bc_s ++ ", beta,",
    "    B.Q.le_of_dec(B.Q.zero(), B.Q.mul(B.Q.sq(B.Q.add(" ++ vA_s ++ ", " ++ vB_s ++ ")), " ++ wC_s ++ "), {==}),",
    "    {==},",
    "    B.Q.le_trans(" ++ bc_s ++ ", " ++ bs_s ++ ", beta,",
    "      B.Q.le_of_dec(" ++ bc_s ++ ", " ++ bs_s ++ ", {==}), hge))"
  ], "\n")

def emit_cut_lemmas(cuts: List<&2, CutSpec>, +idx: Nat, +bs_s: String) -> List<&2, String>:
  match cuts:
    case Nil{}: Nil{}
    case Con{c, rest}:
      Con{emit_cut_lemma(idx, bs_s, c), emit_cut_lemmas(rest, 1n+idx, bs_s)}

def emit_cut_fields(cuts: List<&2, CutSpec>, +idx: Nat) -> List<&2, String>:
  match cuts:
    case Nil{}: Nil{}
    case Con{CutSpec{vA, vB, wCut, _}, rest}:
      +vA_s = emit_q(vA)
      +vB_s = emit_q(vB)
      +wC_s = emit_q(wCut)
      +fld = "    cut_" ++ Nat.show(idx)
        ++ ": B.Q.le(M.spatial_unified_cost(" ++ vA_s ++ ", " ++ vB_s ++ "), M.spatial_mitosis_cost("
        ++ vA_s ++ ", " ++ vB_s ++ ", " ++ wC_s ++ ", beta))"
      Con{fld, emit_cut_fields(rest, 1n+idx)}

def emit_cut_calls(cuts: List<&2, CutSpec>, +idx: Nat) -> List<&2, String>:
  match cuts:
    case Nil{}: Nil{}
    case Con{_, rest}:
      +call = "    cut_" ++ Nat.show(idx) ++ "_stable(beta, hge)"
      Con{call, emit_cut_calls(rest, 1n+idx)}

def emit_all_cuts_record(fields: List<&2, String>) -> String:
  match fields:
    case Nil{}:
      "type AllCutsStable<beta: B.Q> is Data:\n  AllCutsStable{}"
    case Con{h, t}:
      "type AllCutsStable<beta: B.Q> is Data:\n  AllCutsStable{\n"
        ++ String.join(Con{h, t}, ",\n")
        ++ "\n  }"

def emit_prime_above_def(+bs_s: String, calls: List<&2, String>) -> String:
  match calls:
    case Nil{}:
      "def graph_is_prime_above_birth(+beta: B.Q, +hge: B.Q.le(" ++ bs_s ++ ", beta)) -> AllCutsStable<beta>:\n  AllCutsStable{}"
    case Con{h, t}:
      "def graph_is_prime_above_birth(+beta: B.Q, +hge: B.Q.le(" ++ bs_s ++ ", beta)) -> AllCutsStable<beta>:\n  AllCutsStable{\n"
        ++ String.join(Con{h, t}, ",\n")
        ++ "\n  }"

def emit_birth_proof(
  graph_name: String,
  beta_star: B.Q,
  best_cut: CutSpec,
  all_cuts: List<&2, CutSpec>
) -> String:
  CutSpec{bvA, bvB, bwCut, _} = best_cut
  +gname = sanitize_comment(graph_name)
  +bs = beta_star
  +bs_s = emit_q(bs)
  +bs_p = emit_q_pretty(bs)
  +bvA_s = emit_q(bvA)
  +bvB_s = emit_q(bvB)
  +bwC_s = emit_q(bwCut)
  +uniq = dedup_cuts(all_cuts)
  +lemmas = emit_cut_lemmas(uniq, 0n, bs_s)
  +fields = emit_cut_fields(uniq, 0n)
  +calls = emit_cut_calls(uniq, 0n)
  +header = String.join([
    "import Base",
    "import ../../categories/rationals.bend as B",
    "import ../../categories/polynomials.bend as R",
    "import ../../categories/mitosis.bend as M",
    "",
    "# ============================================================================",
    "# Auto-synthesized by Theory of N Proof Emitter (`categories/emitter.bend`)",
    "#",
    "# EXACT RATIONAL BIRTH THRESHOLD FOR `" ++ gname ++ "`:",
    "#   beta*(" ++ gname ++ ") == " ++ bs_p,
    "# Proves UNIVERSALLY over ALL rational `beta`:",
    "#   1. For EVERY `beta >= " ++ bs_p ++ "`, EVERY bipartition cut has `unified <= mitosis` (beta-PRIME)",
    "#   2. For EVERY `beta <  " ++ bs_p ++ "`, the critical cut strictly splits (`mitosis < unified`, COMPOSITE)",
    "# ZERO axioms. ZERO `?TODO`. ZERO `@unsafe`.",
    "# ============================================================================"
  ], "\n")
  +helpers = emit_mitosis_helpers()
  +lemmas_blk = String.join(lemmas, "\n\n")
  +rec_blk = emit_all_cuts_record(fields)
  +above_blk = emit_prime_above_def(bs_s, calls)
  +below_blk = String.join([
    "def graph_splits_below_birth(+beta: B.Q, hlt: B.Q.lt(beta, " ++ bs_s ++ ")) ->",
    "  B.Q.lt(M.spatial_mitosis_cost(" ++ bvA_s ++ ", " ++ bvB_s ++ ", " ++ bwC_s ++ ", beta),",
    "         M.spatial_unified_cost(" ++ bvA_s ++ ", " ++ bvB_s ++ ")):",
    "  mitosis_lt_unified_of_lt_crit(" ++ bvA_s ++ ", " ++ bvB_s ++ ", " ++ bwC_s ++ ", " ++ bs_s ++ ", beta,",
    "    B.Q.lt_of_dec(B.Q.zero(), B.Q.mul(B.Q.sq(B.Q.add(" ++ bvA_s ++ ", " ++ bvB_s ++ ")), " ++ bwC_s ++ "), {==}),",
    "    {==}, hlt)",
    "",
    "def graph_not_prime_below_birth(+beta: B.Q, hlt: B.Q.lt(beta, " ++ bs_s ++ "),",
    "  hprime: B.Q.le(M.spatial_unified_cost(" ++ bvA_s ++ ", " ++ bvB_s ++ "),",
    "                 M.spatial_mitosis_cost(" ++ bvA_s ++ ", " ++ bvB_s ++ ", " ++ bwC_s ++ ", beta))) -> Empty:",
    "  B.Q.lt_not_le(",
    "    M.spatial_mitosis_cost(" ++ bvA_s ++ ", " ++ bvB_s ++ ", " ++ bwC_s ++ ", beta),",
    "    M.spatial_unified_cost(" ++ bvA_s ++ ", " ++ bvB_s ++ "),",
    "    graph_splits_below_birth(beta, hlt),",
    "    hprime)"
  ], "\n")
  if_b(String, String.is_empty(lemmas_blk),
    _ => String.join([header, helpers, rec_blk, above_blk, below_blk], "\n\n") ++ "\n",
    _ => String.join([header, helpers, lemmas_blk, rec_blk, above_blk, below_blk], "\n\n") ++ "\n")

# ----------------------------------------------------------------------------
# 4. Standalone Zero-Axiom Verification Certificates
# ----------------------------------------------------------------------------

def emit_four_axis_cert() -> String:
  String.join([
    "import Base",
    "import ../../categories/rationals.bend as B",
    "import ../../categories/polynomials.bend as R",
    "import ../../categories/primes.bend as P",
    "import ../../categories/shells.bend as S",
    "",
    "# ============================================================================",
    "# Auto-synthesized by Theory of N Proof Emitter (`categories/emitter.bend`)",
    "#",
    "# THEOREM (4D -> 1+3 SPACETIME SYMMETRY BREAKING / 4-AXIS CANCELLATION):",
    "# For EVERY quaternion `q = (w, x, y, z)` and EVERY positive norm `p`:",
    "#   1. `eig_num(w,x,y,z) + eig_num(x,y,z,w) + eig_num(y,z,w,x) + eig_num(z,w,x,y) == 0`",
    "#   2. `lambda(w,x,y,z) + lambda(x,y,z,w) + lambda(y,z,w,x) + lambda(z,w,x,y) == 0`",
    "#   3. On ANY pure spin `v`, the 4-axis averaged shell equals `0`:",
    "#        `T_{wxyz}(v) + T_{xyzw}(v) + T_{yzwx}(v) + T_{zwxy}(v) == 0`",
    "# ZERO axioms. ZERO `?TODO`. ZERO `@unsafe`.",
    "# ============================================================================",
    "",
    "def rot_x(+q: B.HQ) -> B.HQ:",
    "  match q:",
    "    case B.HQ{+w, +x, +y, +z}: B.HQ{x, y, z, w}",
    "",
    "def rot_y(+q: B.HQ) -> B.HQ:",
    "  match q:",
    "    case B.HQ{+w, +x, +y, +z}: B.HQ{y, z, w, x}",
    "",
    "def rot_z(+q: B.HQ) -> B.HQ:",
    "  match q:",
    "    case B.HQ{+w, +x, +y, +z}: B.HQ{z, w, x, y}",
    "",
    "def four_axis_eig_num_sum(+q: B.HQ) -> B.Q:",
    "  B.Q.add(",
    "    B.Q.add(S.compass_eig_num(q), S.compass_eig_num(rot_x(q))),",
    "    B.Q.add(S.compass_eig_num(rot_y(q)), S.compass_eig_num(rot_z(q))))",
    "",
    "def four_axis_eig_sum(+q: B.HQ, +p: B.PosQ) -> B.Q:",
    "  B.Q.add(",
    "    B.Q.add(S.compass_eig(q, p), S.compass_eig(rot_x(q), p)),",
    "    B.Q.add(S.compass_eig(rot_y(q), p), S.compass_eig(rot_z(q), p)))",
    "",
    "def four_axis_shell_sum(+q: B.HQ, +p: B.PosQ, +v: B.HQ) -> B.HQ:",
    "  B.HQ.add(",
    "    B.HQ.add(S.compass_shell(q, p, v), S.compass_shell(rot_x(q), p, v)),",
    "    B.HQ.add(S.compass_shell(rot_y(q), p, v), S.compass_shell(rot_z(q), p, v)))",
    "",
    "def h_eig_num(+eq: R.HExpr) -> R.QExpr:",
    "  R.QSub{R.QMul{R.QC{S.qFour()}, R.QExpr.sq(R.HExpr.w(eq))}, R.HExpr.norm_sq(eq)}",
    "",
    "def four_axis_eig_num_zero(+q: B.HQ) -> B.Q.eq(four_axis_eig_num_sum(q), B.Q.zero()):",
    "  match q:",
    "    case B.HQ{+w, +x, +y, +z}:",
    "      +env = P.h_env1(B.HQ{w, x, y, z})",
    "      +e0 = R.HExpr.vars(0, 1, 2, 3)",
    "      +e1 = R.HExpr.vars(1, 2, 3, 0)",
    "      +e2 = R.HExpr.vars(2, 3, 0, 1)",
    "      +e3 = R.HExpr.vars(3, 0, 1, 2)",
    "      +lhs = {R.QAdd{R.QAdd{h_eig_num(e0), h_eig_num(e1)}, R.QAdd{h_eig_num(e2), h_eig_num(e3)}} : R.QExpr}",
    "      R.Ring.q_eq(env, lhs, R.QC{B.Q.zero()}, {==})",
    "",
    "def four_axis_eig_zero(+q: B.HQ, +p: B.PosQ) -> B.Q.eq(four_axis_eig_sum(q, p), B.Q.zero()):",
    "  +i3 = B.Q.inv_posq(B.PosQ.mul(S.qThreePos(), p))",
    "  +n0 = S.compass_eig_num(q)",
    "  +n1 = S.compass_eig_num(rot_x(q))",
    "  +n2 = S.compass_eig_num(rot_y(q))",
    "  +n3 = S.compass_eig_num(rot_z(q))",
    "  +h0 = four_axis_eig_num_zero(q)",
    "  +env = {Con{n0, Con{n1, Con{n2, Con{n3, Con{i3, Nil{}}}}}} : R.QEnv()}",
    "  +lhs = {R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QV{4}}, R.QMul{R.QV{1}, R.QV{4}}},",
    "                 R.QAdd{R.QMul{R.QV{2}, R.QV{4}}, R.QMul{R.QV{3}, R.QV{4}}}} : R.QExpr}",
    "  +sumN = {R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{2}, R.QV{3}}} : R.QExpr}",
    "  R.Ring.q_eq_ideal(env, lhs, R.QC{B.Q.zero()},",
    "    Con{R.EqHyp{R.QV{4}, sumN, R.QC{B.Q.zero()}, h0}, Nil{}}, {==})",
    "",
    "def hq_scale_add_dist(+a: B.Q, +b: B.Q, +v: B.HQ) ->",
    "  B.HQ.eq(B.HQ.add(B.HQ.scale(a, v), B.HQ.scale(b, v)), B.HQ.scale(B.Q.add(a, b), v)):",
    "  match v:",
    "    case B.HQ{+vw, +vx, +vy, +vz}:",
    "      +env = {Con{a, Con{b, P.h_env1(B.HQ{vw, vx, vy, vz})}} : R.QEnv()}",
    "      +ev = R.HExpr.vars(2, 3, 4, 5)",
    "      P.h_eq_pure(env,",
    "        R.HExpr.add(R.HExpr.scale(R.QV{0}, ev), R.HExpr.scale(R.QV{1}, ev)),",
    "        R.HExpr.scale(R.QAdd{R.QV{0}, R.QV{1}}, ev),",
    "        {==}, {==}, {==}, {==})",
    "",
    "def hq_scale_zero(+v: B.HQ) -> B.HQ.eq(B.HQ.scale(B.Q.zero(), v), B.HQ.zero()):",
    "  match v:",
    "    case B.HQ{+vw, +vx, +vy, +vz}:",
    "      +env = P.h_env1(B.HQ{vw, vx, vy, vz})",
    "      P.h_eq_pure(env, R.HExpr.scale(R.QC{B.Q.zero()}, P.h_v0()), R.HExpr.zero(), {==}, {==}, {==}, {==})",
    "",
    "def four_axis_shell_annihilates_pure_spin(+q: B.HQ, +p: B.PosQ, +v: B.HQ, +hv: B.HQ.is_pure(v)) ->",
    "  B.HQ.eq(four_axis_shell_sum(q, p, v), B.HQ.zero()):",
    "  +l0 = S.compass_eig(q, p)",
    "  +l1 = S.compass_eig(rot_x(q), p)",
    "  +l2 = S.compass_eig(rot_y(q), p)",
    "  +l3 = S.compass_eig(rot_z(q), p)",
    "  +h01 = P.hAdd_congr(S.compass_shell(q, p, v), B.HQ.scale(l0, v),",
    "    S.compass_shell(rot_x(q), p, v), B.HQ.scale(l1, v),",
    "    S.compass_shell_exact_eigenvalue(q, p, v, hv),",
    "    S.compass_shell_exact_eigenvalue(rot_x(q), p, v, hv))",
    "  +h23 = P.hAdd_congr(S.compass_shell(rot_y(q), p, v), B.HQ.scale(l2, v),",
    "    S.compass_shell(rot_z(q), p, v), B.HQ.scale(l3, v),",
    "    S.compass_shell_exact_eigenvalue(rot_y(q), p, v, hv),",
    "    S.compass_shell_exact_eigenvalue(rot_z(q), p, v, hv))",
    "  +h01s = B.HQ.eq_trans(",
    "    B.HQ.add(S.compass_shell(q, p, v), S.compass_shell(rot_x(q), p, v)),",
    "    B.HQ.add(B.HQ.scale(l0, v), B.HQ.scale(l1, v)),",
    "    B.HQ.scale(B.Q.add(l0, l1), v),",
    "    h01, hq_scale_add_dist(l0, l1, v))",
    "  +h23s = B.HQ.eq_trans(",
    "    B.HQ.add(S.compass_shell(rot_y(q), p, v), S.compass_shell(rot_z(q), p, v)),",
    "    B.HQ.add(B.HQ.scale(l2, v), B.HQ.scale(l3, v)),",
    "    B.HQ.scale(B.Q.add(l2, l3), v),",
    "    h23, hq_scale_add_dist(l2, l3, v))",
    "  +hsum = B.HQ.eq_trans(",
    "    four_axis_shell_sum(q, p, v),",
    "    B.HQ.add(B.HQ.scale(B.Q.add(l0, l1), v), B.HQ.scale(B.Q.add(l2, l3), v)),",
    "    B.HQ.scale(four_axis_eig_sum(q, p), v),",
    "    P.hAdd_congr(",
    "      B.HQ.add(S.compass_shell(q, p, v), S.compass_shell(rot_x(q), p, v)),",
    "      B.HQ.scale(B.Q.add(l0, l1), v),",
    "      B.HQ.add(S.compass_shell(rot_y(q), p, v), S.compass_shell(rot_z(q), p, v)),",
    "      B.HQ.scale(B.Q.add(l2, l3), v),",
    "      h01s, h23s),",
    "    hq_scale_add_dist(B.Q.add(l0, l1), B.Q.add(l2, l3), v))",
    "  B.HQ.eq_trans(",
    "    four_axis_shell_sum(q, p, v),",
    "    B.HQ.scale(four_axis_eig_sum(q, p), v),",
    "    B.HQ.zero(),",
    "    hsum,",
    "    B.HQ.eq_trans(",
    "      B.HQ.scale(four_axis_eig_sum(q, p), v),",
    "      B.HQ.scale(B.Q.zero(), v),",
    "      B.HQ.zero(),",
    "      P.hScale_congr(four_axis_eig_sum(q, p), B.Q.zero(), v, v, four_axis_eig_zero(q, p), B.HQ.eq_refl(v)),",
    "      hq_scale_zero(v)))"
  ], "\n") ++ "\n"

def emit_two_prime_fusion_cert() -> String:
  String.join([
    "import Base",
    "import ../../categories/rationals.bend as B",
    "import ../../categories/polynomials.bend as R",
    "import ../../categories/mitosis.bend as M",
    "",
    "# ============================================================================",
    "# Auto-synthesized by Theory of N Proof Emitter (`categories/emitter.bend`)",
    "#",
    "# THEOREM (UNIVERSAL TWO-PRIME FUSION BOUNDARY `A ⊗_g B`):",
    "# When two equal-volume prime subsystems (volume `V > 0` each) are coupled",
    "# across bridge weight `g > 0` at inverse temperature `beta`:",
    "#   `(2V)^3 - (V^3 + V^3 + beta * (2V)^2 * g) == 2 * V^2 * (3*V - 2*beta*g)`",
    "# Therefore UNIVERSALLY over ALL `V > 0`, `g > 0`, `beta`:",
    "#   1. If `2 * beta * g >= 3 * V`, the bridge holds (`unified <= mitosis`, FUSED).",
    "#   2. If `2 * beta * g <  3 * V`, the bridge breaks (`mitosis < unified`, SPLITS).",
    "# ZERO axioms. ZERO `?TODO`. ZERO `@unsafe`.",
    "# ============================================================================",
    "",
    "def two_prime_fusion_exact(+V: B.Q, +g: B.Q, +beta: B.Q) ->",
    "  B.Q.eq(",
    "    B.Q.sub(M.spatial_unified_cost(V, V), M.spatial_mitosis_cost(V, V, g, beta)),",
    "    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(V)), B.Q.sub(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))))):",
    "  R.Ring.q_eq({Con{V, Con{g, Con{beta, Nil{}}}} : R.QEnv()},",
    "    R.QSub{R.QMul{R.QAdd{R.QV{0}, R.QV{0}}, R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{0}})},",
    "           R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QV{0})}, R.QMul{R.QV{0}, R.QExpr.sq(R.QV{0})}},",
    "                  R.QMul{R.QV{2}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{0}}), R.QV{1}}}}},",
    "    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(R.QV{0})},",
    "           R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{2}, R.QV{1}}}}}, {==})",
    "",
    "def two_prime_fuses_above_boundary(+V: B.Q, +g: B.Q, +beta: B.Q,",
    "  hfuse: B.Q.le(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))) ->",
    "  B.Q.le(M.spatial_unified_cost(V, V), M.spatial_mitosis_cost(V, V, g, beta)):",
    "  +hnn = B.Q.mul_nonneg(B.Q.mul(B.Q.two(), B.Q.sq(V)),",
    "    B.Q.sub(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), V)),",
    "    B.Q.mul_nonneg(B.Q.two(), B.Q.sq(V), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), B.Q.sq_nonneg(V)),",
    "    B.Q.nonneg_sub_of_le(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), hfuse))",
    "  +hsub = R.Ring.q_eq_ideal(",
    "    {Con{M.spatial_unified_cost(V, V), Con{M.spatial_mitosis_cost(V, V, g, beta), Con{V, Con{g, Con{beta, Nil{}}}}}} : R.QEnv()},",
    "    R.QSub{R.QV{1}, R.QV{0}},",
    "    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(R.QV{2})},",
    "           R.QSub{R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{4}, R.QV{3}}}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}}},",
    "    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QSub{R.QV{0}, R.QV{1}},",
    "      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(R.QV{2})},",
    "             R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{4}, R.QV{3}}}}},",
    "      two_prime_fusion_exact(V, g, beta)}, Nil{}}, {==})",
    "  B.Q.le_of_nonneg_sub(M.spatial_unified_cost(V, V), M.spatial_mitosis_cost(V, V, g, beta),",
    "    B.Q.le_rw(B.Q.zero(), B.Q.zero(),",
    "      B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(V)), B.Q.sub(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), V))),",
    "      B.Q.sub(M.spatial_mitosis_cost(V, V, g, beta), M.spatial_unified_cost(V, V)),",
    "      B.Q.eq_refl(B.Q.zero()),",
    "      B.Q.eq_sym(B.Q.sub(M.spatial_mitosis_cost(V, V, g, beta), M.spatial_unified_cost(V, V)),",
    "        B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(V)), B.Q.sub(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), V))), hsub), hnn))",
    "",
    "def two_prime_splits_below_boundary(+V: B.Q, +g: B.Q, +beta: B.Q,",
    "  hV: B.Q.pos(V),",
    "  hsplit: B.Q.lt(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), V))) ->",
    "  B.Q.lt(M.spatial_mitosis_cost(V, V, g, beta), M.spatial_unified_cost(V, V)):",
    "  +hpos = B.Q.pos_mul_pos(B.Q.mul(B.Q.two(), B.Q.sq(V)),",
    "    B.Q.sub(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),",
    "    B.Q.pos_mul_pos(B.Q.two(), B.Q.sq(V), B.Q.lt_of_dec(B.Q.zero(), B.Q.two(), {==}), B.Q.pos_sq(V, hV)),",
    "    B.Q.pos_sub_of_lt(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), V), hsplit))",
    "  B.Q.lt_of_pos_sub(M.spatial_mitosis_cost(V, V, g, beta), M.spatial_unified_cost(V, V),",
    "    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),",
    "      B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(V)), B.Q.sub(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))),",
    "      B.Q.sub(M.spatial_unified_cost(V, V), M.spatial_mitosis_cost(V, V, g, beta)),",
    "      B.Q.eq_refl(B.Q.zero()),",
    "      B.Q.eq_sym(B.Q.sub(M.spatial_unified_cost(V, V), M.spatial_mitosis_cost(V, V, g, beta)),",
    "        B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(V)), B.Q.sub(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))),",
    "        two_prime_fusion_exact(V, g, beta)), hpos))"
  ], "\n") ++ "\n"

# ----------------------------------------------------------------------------
# 5. Certificate File Writer & `bend --check-only` Runner
# ----------------------------------------------------------------------------

type CertResult is Data:
  CertResult{name: String, path: String, ok: Bool, output: String}

def CertResult.name(r: CertResult) -> String:
  CertResult{name, _, _, _} = r
  name

def CertResult.path(r: CertResult) -> String:
  CertResult{_, path, _, _} = r
  path

def CertResult.ok(r: CertResult) -> Bool:
  CertResult{_, _, ok, _} = r
  ok

def CertResult.output(r: CertResult) -> String:
  CertResult{_, _, _, output} = r
  output

def close_and_return_write(pair: File & Result<&1, &1, U32 & String, Unit>) -> IO(Result<&2, &2, String, Unit>):
  (f, res) = pair
  match res:
    case Done{_}:
      IO.bind(Unit, Result<&2, &2, String, Unit>, File.close(f),
        _ => IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}}))
    case Fail{err}:
      IO.bind(Unit, Result<&2, &2, String, Unit>, File.close(f),
        _ => IO.pure(Result<&2, &2, String, Unit>, Fail{err_pair_msg(err)}))

def on_open_write(+content: String, res: Result<&1, &1, U32 & String, File>) -> IO(Result<&2, &2, String, Unit>):
  match res:
    case Fail{err}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{err_pair_msg(err)})
    case Done{f}:
      IO.bind(File & Result<&1, &1, U32 & String, Unit>, Result<&2, &2, String, Unit>,
        File.write(f, content),
        close_and_return_write)

def write_file_source(+path: String, +content: String) -> IO(Result<&2, &2, String, Unit>):
  IO.bind(Result<&1, &1, U32 & String, File>, Result<&2, &2, String, Unit>,
    File.open(path, "w"),
    r => on_open_write(content, r))

def handle_mkdir_out(+dir: String, +code: U32, +err_s: String) -> IO(Result<&2, &2, String, Unit>):
  if_b(IO(Result<&2, &2, String, Unit>), U32.is_eq(code, 0),
    _ => IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}}),
    _ => IO.pure(Result<&2, &2, String, Unit>, Fail{"mkdir -p " ++ dir ++ " exited " ++ U32.show(code) ++ ": " ++ err_s}))

def on_mkdir_done(+dir: String, res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(Result<&2, &2, String, Unit>):
  match res:
    case Fail{err}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{"mkdir -p " ++ dir ++ " failed: " ++ err_pair_msg(err)})
    case Done{(code, (_, err_s))}:
      handle_mkdir_out(dir, code, err_s)

def ensure_parent_dir(+path: String) -> IO(Result<&2, &2, String, Unit>):
  +dir = Fs.path.parent(path)
  if_b(IO(Result<&2, &2, String, Unit>),
    Bool.or(String.is_empty(dir), Bool.or(String.eq(dir, "."), String.eq(dir, "/"))),
    _ => IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}}),
    _ => IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, Result<&2, &2, String, Unit>,
      Process.run("mkdir", Con{"-p", Con{dir, Nil{}}}, "", 4096, 10000),
      r => on_mkdir_done(dir, r)))

def eval_bend_check_done(
  +name: String,
  +path: String,
  +code: U32,
  +out_s: String,
  +err_s: String
) -> CertResult:
  +combined = combine_output(out_s, err_s)
  +has_ok = Bool.or(
    String.contains(out_s, "All terms check."),
    String.contains(err_s, "All terms check."))
  +ok = Bool.and(U32.is_eq(code, 0), has_ok)
  CertResult{name, path, ok, combined}

def eval_bend_check(
  +bend_bin: String,
  +name: String,
  +path: String,
  res: Result<&1, &1, U32 & String, U32 & (String & String)>
) -> CertResult:
  match res:
    case Fail{err}:
      CertResult{name, path, False{}, "failed to run " ++ bend_bin ++ ": " ++ err_pair_msg(err)}
    case Done{(code, (out_s, err_s))}:
      eval_bend_check_done(name, path, code, out_s, err_s)

def run_bend_check_only(+bend_bin: String, +name: String, +path: String) -> IO(CertResult):
  IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, CertResult,
    Process.run(bend_bin, Con{path, Con{"--check-only", Nil{}}}, "", 262144, 180000),
    r => IO.pure(CertResult, eval_bend_check(bend_bin, name, path, r)))

def on_write_done(
  +bend_bin: String,
  +name: String,
  +path: String,
  res: Result<&2, &2, String, Unit>
) -> IO(CertResult):
  match res:
    case Fail{err}:
      IO.pure(CertResult, CertResult{name, path, False{}, "failed to write " ++ path ++ ": " ++ err})
    case Done{_}:
      run_bend_check_only(bend_bin, name, path)

def on_parent_ready(
  +bend_bin: String,
  +name: String,
  +path: String,
  +source: String,
  res: Result<&2, &2, String, Unit>
) -> IO(CertResult):
  match res:
    case Fail{err}:
      IO.pure(CertResult, CertResult{name, path, False{}, err})
    case Done{_}:
      IO.bind(Result<&2, &2, String, Unit>, CertResult,
        write_file_source(path, source),
        r => on_write_done(bend_bin, name, path, r))

def write_and_verify(bend_bin: String, name: String, path: String, source: String) -> IO(CertResult):
  +bb = bend_bin
  +nm = name
  +pth = path
  +src = source
  IO.bind(Result<&2, &2, String, Unit>, CertResult,
    ensure_parent_dir(pth),
    r => on_parent_ready(bb, nm, pth, src, r))
