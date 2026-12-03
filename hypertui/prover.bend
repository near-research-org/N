import Base
import ../kernel/rationals.bend as B
import ./ast.bend as Ast
import ./parser.bend as Parser
import ./vacuity.bend as Vacuity
import ./env.bend as Env
import ./emit.bend as Emit

# ============================================================================
# Theory of N (`ToN`) - HyperTUI Live Proof Synthesizer, Purity Auditor &
# Bend 2 Certificate Engine (`hypertui/prover.bend`)
#
# Upgraded from `tools/emitter.bend` in 100% pure constructive Bend 2:
# ZERO axioms, ZERO holes, ZERO unsafe escapes, mandatory structural
# termination.
#
# Provides:
#   1. Exact arbitrary-precision binary `B.Pos` / `B.Q` arithmetic, decimal
#      rendering, Stein binary GCD, and lowest-terms rational normalization
#   2. Total Bend 2 literal emitters (`emit_nat`, `emit_pos`, `emit_z`,
#      `emit_q`, `emit_hq`) and human-readable formatter (`emit_q_pretty`)
#   3. Pure Bend 2 zero-axiom purity auditor (`audit_bend_purity`) with
#      compile-time `{==}` self-checks
#   4. Universal mitosis birth-threshold proof synthesizer (`CutSpec`,
#      `emit_birth_proof`) with `.hypertui-certs/`-relative imports
#   5. Standalone zero-axiom verification certificate emitters:
#      - `emit_four_axis_cert` (4D -> 1+3 spacetime cancellation)
#      - `emit_two_prime_fusion_cert` (two-prime fusion boundary)
#      - `emit_hurwitz_plaquette_cert` (P3/P5 Wilson prime plaquette holonomy)
#      - `emit_forcing_woodin_cert` (Woodin Omega-logic & SplitPoset separation)
#   6. Live Bend 2 file & snippet verifiers (`verify_existing_file`,
#      `verify_bend_snippet`, `write_and_verify`)
#   7. Pure in-memory `.n` proof synthesizer (`synthesize_n`) via direct
#      `./{ast,parser,vacuity,env,emit}.bend` imports + Bend 2 verifier
#      (`SynthResult`, `synthesize_and_verify_n`) — ZERO `.n` disk files
#   8. High-level certificate runners (`certify_4axis`, `certify_birth`,
#      `certify_fusion`, `certify_hurwitz_plaquette`, `certify_forcing_woodin`)
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Control-Flow, String, Path & Preview Helpers
# ----------------------------------------------------------------------------

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}: t(Unit{})
    case False{}: e(Unit{})

def on_maybe(-A: Data, -R: Type, m: Maybe<&2, A>, on_some: @+x: A -> R, on_none: Unit -> R) -> R:
  match m:
    case Some{+x}: on_some(x)
    case None{}: on_none(Unit{})

def on_result(-E: Data, -A: Data, -R: Type, r: Result<&2, &2, E, A>, on_done: @+x: A -> R, on_fail: @+e: E -> R) -> R:
  match r:
    case Done{+x}: on_done(x)
    case Fail{+e}: on_fail(e)

def sanitize_comment_char(+c: Char) -> Char:
  if_b(Char, Bool.or(Char.is_eq(c, '\n'), Char.is_eq(c, '\r')),
    _ => ' ',
    _ => c)

def sanitize_comment(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{c, rest}: SCon{sanitize_comment_char(c), sanitize_comment(rest)}

def is_alnum_char(+c: Char) -> Bool:
  Bool.or(Char.is_alpha(c), Char.is_digit(c))

def sanitize_filename_chars(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{+c, rest}:
      +out_c = if_b(Char, Bool.or(is_alnum_char(c), Char.is_eq(c, '_')),
                 _ => c,
                 _ => '_')
      SCon{out_c, sanitize_filename_chars(rest)}

def sanitize_filename(+s: String) -> String:
  +cleaned = sanitize_filename_chars(String.trim(s))
  if_b(String, String.is_empty(cleaned),
    _ => "cert",
    _ => cleaned)

def basename_of.go(s: String, +cur: String) -> String:
  match s:
    case SNil{}: String.reverse(cur)
    case SCon{+c, +rest}:
      if_b(String, Char.is_eq(c, '/'),
        _ => basename_of.go(rest, SNil{}),
        _ => basename_of.go(rest, SCon{c, cur}))

def basename_of(s: String) -> String:
  basename_of.go(s, SNil{})

def drop_after_last_slash.rev(rev: String) -> String:
  match rev:
    case SNil{}: "."
    case SCon{+c, +rest}:
      if_b(String, Char.is_eq(c, '/'),
        _ =>
          +out = String.reverse(rest)
          if_b(String, String.is_empty(out), _ => ".", _ => out),
        _ => drop_after_last_slash.rev(rest))

def parent_dir(+path: String) -> String:
  drop_after_last_slash.rev(String.reverse(path))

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

def first_nonempty_line(lines: List<&2, String>) -> String:
  match lines:
    case Nil{}: ""
    case Con{+l, rest}:
      +tl = String.trim(l)
      if_b(String, String.is_empty(tl),
        _ => first_nonempty_line(rest),
        _ => tl)

def take_preview_go(s: String, n: Nat, acc: String) -> String:
  match s n:
    case SNil{} _: String.reverse(acc)
    case SCon{_, _} 0n: String.reverse(acc) ++ "\n... (truncated)"
    case SCon{c, rest} 1n+k: take_preview_go(rest, k, SCon{c, acc})

def make_source_preview(+src: String) -> String:
  take_preview_go(src, 1600n, SNil{})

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
# 3. Pure Bend 2 Zero-Axiom Purity Auditor & Compile-Time `{==}` Self-Checks
# ----------------------------------------------------------------------------

# Constructed by parts so this module itself never contains raw forbidden tokens.
def tok_todo() -> String: "?" ++ "TODO"
def tok_unsafe() -> String: "@" ++ "unsafe"
def tok_axiom() -> String: "ax" ++ "iom"
def tok_classical() -> String: "Clas" ++ "sical"
def tok_propext() -> String: "prop" ++ "ext"
def tok_sorry() -> String: "sor" ++ "ry"
def tok_admit() -> String: "ad" ++ "mit"

type AuditState is Data:
  AsCode{}
  AsComment{}
  AsStr{}
  AsStrEsc{}
  AsCharStart{}
  AsCharEsc{}
  AsCharEnd{}

def is_word_char(+c: Char) -> Bool:
  Bool.or(Char.is_alpha(c), Bool.or(Char.is_digit(c), Char.is_eq(c, '_')))

def is_forbidden_tok(+tok: String) -> Bool:
  Bool.or(String.eq(tok, tok_todo()),
  Bool.or(String.eq(tok, tok_unsafe()),
  Bool.or(String.eq(tok, tok_axiom()),
  Bool.or(String.eq(tok, tok_classical()),
  Bool.or(String.eq(tok, tok_propext()),
  Bool.or(String.eq(tok, tok_sorry()),
          String.eq(tok, tok_admit())))))))

def flush_tok(+rev_tok: String) -> Maybe<&2, String>:
  if_b(Maybe<&2, String>, String.is_empty(rev_tok),
    _ => None{},
    _ =>
      +tok = String.reverse(rev_tok)
      if_b(Maybe<&2, String>, is_forbidden_tok(tok),
        _ => Some{tok},
        _ => None{}))

def check_eof_tok(+line_no: Nat, +rev_tok: String) -> Maybe<&2, String>:
  on_maybe(String, Maybe<&2, String>, flush_tok(rev_tok),
    +bad => Some{"Purity violation on line " ++ Nat.show(line_no) ++ ": forbidden token `" ++ bad ++ "`"},
    _ => None{})

type AuditAcc is Data:
  AuditAcc{err: Maybe<&2, String>, st: AuditState, line_no: Nat, rev_tok: String}

# Non-recursive single-character transition for the O(1)-stack purity auditor.
# Strips `#` comments, string literals, and char literals on the fly while
# checking standalone word boundaries and prefixed hole/escape tokens.
def audit_step(+c: Char, st: AuditState, +line_no: Nat, +rev_tok: String) -> AuditAcc:
  match st:
    case AsComment{}:
      if_b(AuditAcc, Char.is_eq(c, '\n'),
        _ => AuditAcc{None{}, AsCode{}, 1n+line_no, SNil{}},
        _ => AuditAcc{None{}, AsComment{}, line_no, SNil{}})
    case AsStr{}:
      if_b(AuditAcc, Char.is_eq(c, '\n'),
        _ => AuditAcc{None{}, AsCode{}, 1n+line_no, SNil{}},
        _ => if_b(AuditAcc, Char.is_eq(c, '\\'),
          _ => AuditAcc{None{}, AsStrEsc{}, line_no, SNil{}},
          _ => if_b(AuditAcc, Char.is_eq(c, '"'),
            _ => AuditAcc{None{}, AsCode{}, line_no, SNil{}},
            _ => AuditAcc{None{}, AsStr{}, line_no, SNil{}})))
    case AsStrEsc{}:
      if_b(AuditAcc, Char.is_eq(c, '\n'),
        _ => AuditAcc{None{}, AsCode{}, 1n+line_no, SNil{}},
        _ => AuditAcc{None{}, AsStr{}, line_no, SNil{}})
    case AsCharStart{}:
      if_b(AuditAcc, Char.is_eq(c, '\n'),
        _ => AuditAcc{None{}, AsCode{}, 1n+line_no, SNil{}},
        _ => if_b(AuditAcc, Char.is_eq(c, '\\'),
          _ => AuditAcc{None{}, AsCharEsc{}, line_no, SNil{}},
          _ => if_b(AuditAcc, Char.is_eq(c, '\''),
            _ => AuditAcc{None{}, AsCode{}, line_no, SNil{}},
            _ => AuditAcc{None{}, AsCharEnd{}, line_no, SNil{}})))
    case AsCharEsc{}:
      if_b(AuditAcc, Char.is_eq(c, '\n'),
        _ => AuditAcc{None{}, AsCode{}, 1n+line_no, SNil{}},
        _ => AuditAcc{None{}, AsCharEnd{}, line_no, SNil{}})
    case AsCharEnd{}:
      if_b(AuditAcc, Char.is_eq(c, '\n'),
        _ => AuditAcc{None{}, AsCode{}, 1n+line_no, SNil{}},
        _ => if_b(AuditAcc, Char.is_eq(c, '\''),
          _ => AuditAcc{None{}, AsCode{}, line_no, SNil{}},
          _ => if_b(AuditAcc, Char.is_eq(c, '#'),
            _ => AuditAcc{None{}, AsComment{}, line_no, SNil{}},
            _ => if_b(AuditAcc, Char.is_eq(c, '"'),
              _ => AuditAcc{None{}, AsStr{}, line_no, SNil{}},
              _ => if_b(AuditAcc, is_word_char(c),
                _ => AuditAcc{None{}, AsCode{}, line_no, SCon{c, SNil{}}},
                _ => if_b(AuditAcc, Bool.or(Char.is_eq(c, '?'), Char.is_eq(c, '@')),
                  _ => AuditAcc{None{}, AsCode{}, line_no, SCon{c, SNil{}}},
                  _ => AuditAcc{None{}, AsCode{}, line_no, SNil{}}))))))
    case AsCode{}:
      if_b(AuditAcc, is_word_char(c),
        _ => AuditAcc{None{}, AsCode{}, line_no, SCon{c, rev_tok}},
        _ =>
          on_maybe(String, AuditAcc, flush_tok(rev_tok),
            +bad => AuditAcc{Some{"Purity violation on line " ++ Nat.show(line_no) ++ ": forbidden token `" ++ bad ++ "`"}, AsCode{}, line_no, SNil{}},
            _ => if_b(AuditAcc, Char.is_eq(c, '\n'),
              _ => AuditAcc{None{}, AsCode{}, 1n+line_no, SNil{}},
              _ => if_b(AuditAcc, Char.is_eq(c, '#'),
                _ => AuditAcc{None{}, AsComment{}, line_no, SNil{}},
                _ => if_b(AuditAcc, Char.is_eq(c, '"'),
                  _ => AuditAcc{None{}, AsStr{}, line_no, SNil{}},
                  _ => if_b(AuditAcc, Char.is_eq(c, '\''),
                    _ => AuditAcc{None{}, AsCharStart{}, line_no, SNil{}},
                    _ => if_b(AuditAcc, Bool.or(Char.is_eq(c, '?'), Char.is_eq(c, '@')),
                      _ => AuditAcc{None{}, AsCode{}, line_no, SCon{c, SNil{}}},
                      _ => AuditAcc{None{}, AsCode{}, line_no, SNil{}})))))))

# Direct self-tail-recursive scanner (O(1) stack space on arbitrary-size files).
def audit_go(s: String, acc: AuditAcc) -> Maybe<&2, String>:
  match s acc:
    case _ AuditAcc{Some{msg}, _, _, _}: Some{msg}
    case SNil{} AuditAcc{None{}, _, line_no, rev_tok}:
      check_eof_tok(line_no, rev_tok)
    case SCon{c, rest} AuditAcc{None{}, st, line_no, rev_tok}:
      audit_go(rest, audit_step(c, st, line_no, rev_tok))

def audit_bend_purity(src: String) -> Maybe<&2, String>:
  audit_go(src, AuditAcc{None{}, AsCode{}, 1n, SNil{}})

# Compile-time `{==}` self-checks proving the purity auditor ignores comments
# and safe identifier substrings while catching every real forbidden token.
def audit_self_check_comment_ignored() ->
  {audit_bend_purity("# " ++ tok_todo() ++ " " ++ tok_unsafe() ++ " " ++ tok_axiom() ++ "\ndef ok() -> Unit: Unit{}") == None{} : Maybe<&2, String>}:
  {==}

def audit_self_check_inline_comment_ignored() ->
  {audit_bend_purity("def ok() -> Unit: Unit{} # " ++ tok_sorry() ++ " " ++ tok_classical()) == None{} : Maybe<&2, String>}:
  {==}

def audit_self_check_ident_substring_ok() ->
  {audit_bend_purity("def zero_axiom_cert() -> Unit: Unit{}\ndef IsClassicalProp() -> Data: Unit") == None{} : Maybe<&2, String>}:
  {==}

def audit_self_check_catches_todo() ->
  {Maybe.is_some(&2, String, audit_bend_purity("def bad() -> Unit: " ++ tok_todo())) == True{} : Bool}:
  {==}

def audit_self_check_catches_unsafe() ->
  {Maybe.is_some(&2, String, audit_bend_purity(tok_unsafe() ++ " def bad() -> Unit: Unit{}")) == True{} : Bool}:
  {==}

def audit_self_check_catches_axiom() ->
  {Maybe.is_some(&2, String, audit_bend_purity(tok_axiom() ++ " bad : Empty")) == True{} : Bool}:
  {==}

def audit_self_check_catches_classical() ->
  {Maybe.is_some(&2, String, audit_bend_purity("def bad() -> Unit: " ++ tok_classical() ++ ".em")) == True{} : Bool}:
  {==}

def audit_self_check_catches_propext() ->
  {Maybe.is_some(&2, String, audit_bend_purity("def bad() -> Unit: " ++ tok_propext())) == True{} : Bool}:
  {==}

def audit_self_check_catches_sorry() ->
  {Maybe.is_some(&2, String, audit_bend_purity("def bad() -> Unit: " ++ tok_sorry())) == True{} : Bool}:
  {==}

def audit_self_check_catches_admit() ->
  {Maybe.is_some(&2, String, audit_bend_purity("def bad() -> Unit: " ++ tok_admit())) == True{} : Bool}:
  {==}

# ----------------------------------------------------------------------------
# 4. Universal Mitosis Birth-Threshold Proof Synthesizer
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
    "import ../kernel/rationals.bend as B",
    "import ../kernel/polynomials.bend as R",
    "import ../kernel/mitosis.bend as M",
    "",
    "# ============================================================================",
    "# Auto-synthesized by Theory of N Prover (`hypertui/prover.bend`)",
    "#",
    "# EXACT RATIONAL BIRTH THRESHOLD FOR `" ++ gname ++ "`:",
    "#   beta*(" ++ gname ++ ") == " ++ bs_p,
    "# Proves UNIVERSALLY over ALL rational `beta`:",
    "#   1. For EVERY `beta >= " ++ bs_p ++ "`, EVERY bipartition cut has `unified <= mitosis` (beta-PRIME)",
    "#   2. For EVERY `beta <  " ++ bs_p ++ "`, the critical cut strictly splits (`mitosis < unified`, COMPOSITE)",
    "# ZERO axioms. ZERO holes. ZERO unsafe escapes.",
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
# 5. Standalone Zero-Axiom Verification Certificate Emitters
# ----------------------------------------------------------------------------

def emit_four_axis_cert() -> String:
  String.join([
    "import Base",
    "import ../kernel/rationals.bend as B",
    "import ../kernel/polynomials.bend as R",
    "import ../kernel/primes.bend as P",
    "import ../kernel/shells.bend as S",
    "",
    "# ============================================================================",
    "# Auto-synthesized by Theory of N Prover (`hypertui/prover.bend`)",
    "#",
    "# THEOREM (4D -> 1+3 SPACETIME SYMMETRY BREAKING / 4-AXIS CANCELLATION):",
    "# For EVERY quaternion `q = (w, x, y, z)` and EVERY positive norm `p`:",
    "#   1. `eig_num(w,x,y,z) + eig_num(x,y,z,w) + eig_num(y,z,w,x) + eig_num(z,w,x,y) == 0`",
    "#   2. `lambda(w,x,y,z) + lambda(x,y,z,w) + lambda(y,z,w,x) + lambda(z,w,x,y) == 0`",
    "#   3. On ANY pure spin `v`, the 4-axis averaged shell equals `0`:",
    "#        `T_{wxyz}(v) + T_{xyzw}(v) + T_{yzwx}(v) + T_{zwxy}(v) == 0`",
    "# ZERO axioms. ZERO holes. ZERO unsafe escapes.",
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
    "import ../kernel/rationals.bend as B",
    "import ../kernel/polynomials.bend as R",
    "import ../kernel/mitosis.bend as M",
    "",
    "# ============================================================================",
    "# Auto-synthesized by Theory of N Prover (`hypertui/prover.bend`)",
    "#",
    "# THEOREM (UNIVERSAL TWO-PRIME FUSION BOUNDARY `A ⊗_g B`):",
    "# When two equal-volume prime subsystems (volume `V > 0` each) are coupled",
    "# across bridge weight `g > 0` at inverse temperature `beta`:",
    "#   `(2V)^3 - (V^3 + V^3 + beta * (2V)^2 * g) == 2 * V^2 * (3*V - 2*beta*g)`",
    "# Therefore UNIVERSALLY over ALL `V > 0`, `g > 0`, `beta`:",
    "#   1. If `2 * beta * g >= 3 * V`, the bridge holds (`unified <= mitosis`, FUSED).",
    "#   2. If `2 * beta * g <  3 * V`, the bridge breaks (`mitosis < unified`, SPLITS).",
    "# ZERO axioms. ZERO holes. ZERO unsafe escapes.",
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

def emit_hurwitz_plaquette_cert() -> String:
  String.join([
    "import Base",
    "import ../kernel/rationals.bend as B",
    "",
    "# ============================================================================",
    "# Auto-synthesized by Theory of N Prover (`hypertui/prover.bend`)",
    "#",
    "# THEOREM (4D HURWITZ WILSON PRIME PLAQUETTE HOLONOMY & NON-COMMUTATIVITY):",
    "# For Hurwitz primes `P3 = (0, 1, 1, 1)` and `P5 = (1, 2, 0, 0)`, define the",
    "# Wilson prime plaquette `W = P3 * P5 * P3* * P5*` and its conjugate `W*`:",
    "#   1. `norm(P3) == 3`, `norm(P5) == 5`, `norm(W) == 225`",
    "#   2. Exact holonomy `W == (-1, -8, -4, 12)`",
    "#   3. `W != W*` (pure-spin non-commutativity witness: `x(W) = -8 < 8 = x(W*)`)",
    "# ZERO axioms. ZERO holes. ZERO unsafe escapes.",
    "# ============================================================================",
    "",
    "def P3() -> B.HQ:",
    "  B.HQ{B.Q.zero(), B.Q.one(), B.Q.one(), B.Q.one()}",
    "",
    "def P5() -> B.HQ:",
    "  B.HQ{B.Q.one(), B.Q.two(), B.Q.zero(), B.Q.zero()}",
    "",
    "def W() -> B.HQ:",
    "  B.HQ.mul(B.HQ.mul(P3(), P5()), B.HQ.mul(B.HQ.conj(P3()), B.HQ.conj(P5())))",
    "",
    "def W_conj() -> B.HQ:",
    "  B.HQ.conj(W())",
    "",
    "def W_expected() -> B.HQ:",
    "  B.HQ{",
    "    B.Q.neg_one(),",
    "    B.Q.neg(B.Q.of_pos(B.Pos.eight())),",
    "    B.Q.neg_four(),",
    "    B.Q.of_pos(B.Pos.twelve())",
    "  }",
    "",
    "def q225() -> B.Q:",
    "  B.Q.of_pos(B.Pos.mul(B.Pos.fifteen(), B.Pos.fifteen()))",
    "",
    "def norm_P3_eq_3() -> B.Q.eq(B.HQ.norm_sq(P3()), B.Q.three()):",
    "  {==}",
    "",
    "def norm_P5_eq_5() -> B.Q.eq(B.HQ.norm_sq(P5()), B.Q.five()):",
    "  {==}",
    "",
    "def norm_W_eq_225() -> B.Q.eq(B.HQ.norm_sq(W()), q225()):",
    "  {==}",
    "",
    "def wilson_plaquette_exact() -> B.HQ.eq(W(), W_expected()):",
    "  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}",
    "",
    "def plaquette_x_lt_conj_x() -> B.Q.lt(B.HQ.x(W()), B.HQ.x(W_conj())):",
    "  B.Q.lt_of_dec(B.HQ.x(W()), B.HQ.x(W_conj()), {==})",
    "",
    "def plaquette_ne_conj(h: B.HQ.eq(W(), W_conj())) -> Empty:",
    "  B.Q.lt_not_le(",
    "    B.HQ.x(W()),",
    "    B.HQ.x(W_conj()),",
    "    plaquette_x_lt_conj_x(),",
    "    B.Q.le_of_eq(",
    "      B.HQ.x(W_conj()),",
    "      B.HQ.x(W()),",
    "      B.Q.eq_sym(B.HQ.x(W()), B.HQ.x(W_conj()), B.HQ.eq_x(W(), W_conj(), h))))",
    "",
    "def plaquette_noncommutative() -> B.Not(B.HQ.eq(W(), W_conj())):",
    "  h => plaquette_ne_conj(h)",
    "",
    "type HurwitzPlaquetteCert is Type:",
    "  MkHurwitzPlaquetteCert{",
    "    p3_norm: B.Q.eq(B.HQ.norm_sq(P3()), B.Q.three()),",
    "    p5_norm: B.Q.eq(B.HQ.norm_sq(P5()), B.Q.five()),",
    "    w_norm: B.Q.eq(B.HQ.norm_sq(W()), q225()),",
    "    w_holonomy: B.HQ.eq(W(), W_expected()),",
    "    w_ne_conj: B.Not(B.HQ.eq(W(), W_conj()))",
    "  }",
    "",
    "def hurwitz_plaquette_cert() -> HurwitzPlaquetteCert:",
    "  MkHurwitzPlaquetteCert{",
    "    norm_P3_eq_3(),",
    "    norm_P5_eq_5(),",
    "    norm_W_eq_225(),",
    "    wilson_plaquette_exact(),",
    "    plaquette_noncommutative()",
    "  }"
  ], "\n") ++ "\n"

def emit_forcing_woodin_cert() -> String:
  String.join([
    "import Base",
    "import ../kernel/rationals.bend as B",
    "import ../kernel/syntactic_forcing.bend as SF",
    "import ../stdlib/product_forcing.bend as PF",
    "import ../stdlib/woodin_omega_logic.bend as WO",
    "import ../stdlib/shoenfield_absoluteness.bend as SA",
    "",
    "# ============================================================================",
    "# Auto-synthesized by Theory of N Prover (`hypertui/prover.bend`)",
    "#",
    "# THEOREM (WOODIN OMEGA-LOGIC & SPLITPOSET BOOLEAN-VS-KRIPKE SEPARATION):",
    "#   1. Instantiates the master zero-axiom certificate `SA.ton_woodin_omega_logic()`",
    "#   2. Instantiates product forcing `PF.ProdPoset(~SF.SplitPoset(), ~SF.SplitPoset())`",
    "#      with its canonical forcing projection `PF.proj1_forcing_projection`",
    "#   3. Proves explicit Boolean-vs-Kripke forcing separation at `SF.Root{}`:",
    "#      - Kripke forcing REFUTES `Root ||- G \\/ ~G` (`-> Empty`)",
    "#      - Cohen Boolean forcing PROVES `Root ||-* G \\/ ~G` (`SF.BForces`)",
    "#   4. Certifies Woodin Omega-Logic sharp separation: `G \\/ ~G` is Omega-valid,",
    "#      while neither `G` nor `~G` is Omega-valid over `SF.SplitFrame()`.",
    "# ZERO axioms. ZERO holes. ZERO unsafe escapes.",
    "# ============================================================================",
    "",
    "def split_root_not_kripke_lem(",
    "  h: SF.Forces(SF.SplitFrame(), SF.Root{}, SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())})",
    ") -> Empty:",
    "  match h:",
    "    case B.OrL{hg}: SF.root_not_forces_G()(hg)",
    "    case B.OrR{hng}: SF.root_not_forces_not_G()(hng)",
    "",
    "type ForcingWoodinCert is Type:",
    "  MkForcingWoodinCert{",
    "    woodin_master: SA.WoodinOmegaLogicCert,",
    "    split_poset: SF.ForcingPoset,",
    "    split_prod_poset: SF.ForcingPoset,",
    "    split_prod_proj1: PF.ForcingProjection<PF.ProdPoset(~SF.SplitPoset(), ~SF.SplitPoset()), SF.SplitPoset()>,",
    "    kripke_refutes_lem_at_root:",
    "      B.Not(SF.Forces(SF.SplitFrame(), SF.Root{}, SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())})),",
    "    boolean_forces_lem_at_root:",
    "      SF.BForces(SF.SplitFrame(), SF.Root{}, SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())}),",
    "    omega_valid_lem:",
    "      WO.OmegaValidOver(~SF.SplitFrame(), SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())}),",
    "    omega_not_valid_G:",
    "      B.Not(WO.OmegaValidOver(~SF.SplitFrame(), SF.G_prop())),",
    "    omega_not_valid_notG:",
    "      B.Not(WO.OmegaValidOver(~SF.SplitFrame(), SF.FNeg(SF.G_prop()))),",
    "    coexisting_worlds: SF.CoexistingForcingWorldsCert",
    "  }",
    "",
    "def forcing_woodin_cert() -> ForcingWoodinCert:",
    "  MkForcingWoodinCert{",
    "    SA.ton_woodin_omega_logic(),",
    "    SF.SplitPoset(),",
    "    PF.ProdPoset(~SF.SplitPoset(), ~SF.SplitPoset()),",
    "    PF.proj1_forcing_projection(~SF.SplitPoset(), ~SF.SplitPoset()),",
    "    h => split_root_not_kripke_lem(h),",
    "    SF.split_root_bforces_lem_G(),",
    "    WO.split_lem_G_is_omega_valid(),",
    "    hv => WO.split_G_not_omega_valid(hv),",
    "    hv => WO.split_notG_not_omega_valid(hv),",
    "    SF.coexisting_independent_forcing_worlds()",
    "  }"
  ], "\n") ++ "\n"

# ----------------------------------------------------------------------------
# 6. Result Types, Paths, File/Process IO & Live Bend 2 Verifier
# ----------------------------------------------------------------------------

def bend_bin_path() -> String:
  "/Users/pedroantoniovillanuevajuarez/.bend/bin/bend"

def certs_dir() -> String:
  ".hypertui-certs"

type CertResult is Data:
  CertResult{
    name: String,
    path: String,
    passed: Bool,
    summary: String,
    source_preview: String
  }

def CertResult.name(r: CertResult) -> String:
  CertResult{name, _, _, _, _} = r
  name

def CertResult.path(r: CertResult) -> String:
  CertResult{_, path, _, _, _} = r
  path

def CertResult.passed(r: CertResult) -> Bool:
  CertResult{_, _, passed, _, _} = r
  passed

def CertResult.summary(r: CertResult) -> String:
  CertResult{_, _, _, summary, _} = r
  summary

def CertResult.source_preview(r: CertResult) -> String:
  CertResult{_, _, _, _, source_preview} = r
  source_preview

# Compatibility accessors matching `tools/emitter.bend`.
def CertResult.ok(r: CertResult) -> Bool:
  CertResult.passed(r)

def CertResult.output(r: CertResult) -> String:
  CertResult.summary(r)

type SynthResult is Data:
  SynthResult{
    cert: CertResult,
    n_source: String,
    bend_source: String,
    synth_log: String
  }

def SynthResult.cert(r: SynthResult) -> CertResult:
  SynthResult{cert, _, _, _} = r
  cert

def SynthResult.n_source(r: SynthResult) -> String:
  SynthResult{_, n_source, _, _} = r
  n_source

def SynthResult.bend_source(r: SynthResult) -> String:
  SynthResult{_, _, bend_source, _} = r
  bend_source

def SynthResult.synth_log(r: SynthResult) -> String:
  SynthResult{_, _, _, synth_log} = r
  synth_log

def close_and_return_read(pair: File & Result<&1, &1, U32 & String, String>) -> IO(Result<&2, &2, String, String>):
  (f, res) = pair
  match res:
    case Done{txt}:
      IO.bind(Unit, Result<&2, &2, String, String>, File.close(f),
        _ => IO.pure(Result<&2, &2, String, String>, Done{txt}))
    case Fail{err}:
      IO.bind(Unit, Result<&2, &2, String, String>, File.close(f),
        _ => IO.pure(Result<&2, &2, String, String>, Fail{err_pair_msg(err)}))

def on_open_read(res: Result<&1, &1, U32 & String, File>) -> IO(Result<&2, &2, String, String>):
  match res:
    case Fail{err}:
      IO.pure(Result<&2, &2, String, String>, Fail{err_pair_msg(err)})
    case Done{f}:
      IO.bind(File & Result<&1, &1, U32 & String, String>, Result<&2, &2, String, String>,
        File.read(f, 2097152),
        close_and_return_read)

def read_file_all(+path: String) -> IO(Result<&2, &2, String, String>):
  IO.bind(Result<&1, &1, U32 & String, File>, Result<&2, &2, String, String>,
    File.open(path, "r"),
    on_open_read)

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
    _ => IO.pure(Result<&2, &2, String, Unit>, Fail{"/bin/mkdir -p " ++ dir ++ " exited " ++ U32.show(code) ++ ": " ++ err_s}))

def on_mkdir_done(+dir: String, res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(Result<&2, &2, String, Unit>):
  match res:
    case Fail{err}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{"/bin/mkdir -p " ++ dir ++ " failed: " ++ err_pair_msg(err)})
    case Done{(code, (_, err_s))}:
      handle_mkdir_out(dir, code, err_s)

def ensure_dir(+dir: String) -> IO(Result<&2, &2, String, Unit>):
  if_b(IO(Result<&2, &2, String, Unit>),
    Bool.or(String.is_empty(dir), Bool.or(String.eq(dir, "."), String.eq(dir, "/"))),
    _ => IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}}),
    _ => IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, Result<&2, &2, String, Unit>,
      Process.run("/bin/mkdir", Con{"-p", Con{dir, Nil{}}}, "", 4096, 10000),
      r => on_mkdir_done(dir, r)))

def ensure_parent_dir(+path: String) -> IO(Result<&2, &2, String, Unit>):
  ensure_dir(parent_dir(path))

def eval_bend_check_done(
  +name: String,
  +path: String,
  +preview: String,
  +purity: Maybe<&2, String>,
  +code: U32,
  +out_s: String,
  +err_s: String
) -> CertResult:
  +combined = combine_output(out_s, err_s)
  +has_ok = Bool.or(
    String.contains(out_s, "All terms check."),
    String.contains(err_s, "All terms check."))
  +bend_ok = Bool.and(U32.is_eq(code, 0), has_ok)
  on_maybe(String, CertResult, purity,
    +vmsg => (
      +full_msg = if_b(String, String.is_empty(combined),
                    _ => "PURITY VIOLATION: " ++ vmsg,
                    _ => "PURITY VIOLATION: " ++ vmsg ++ "\n" ++ combined)
      CertResult{name, path, False{}, full_msg, preview}
    ),
    _ => CertResult{name, path, bend_ok, combined, preview})

def eval_bend_check(
  +bend_bin: String,
  +name: String,
  +path: String,
  +preview: String,
  +purity: Maybe<&2, String>,
  res: Result<&1, &1, U32 & String, U32 & (String & String)>
) -> CertResult:
  match res:
    case Fail{err}:
      CertResult{name, path, False{}, "failed to run " ++ bend_bin ++ ": " ++ err_pair_msg(err), preview}
    case Done{(code, (out_s, err_s))}:
      eval_bend_check_done(name, path, preview, purity, code, out_s, err_s)

def run_bend_check_only(
  +bend_bin: String,
  +name: String,
  +path: String,
  +preview: String,
  +purity: Maybe<&2, String>,
  +timeout_ms: U32
) -> IO(CertResult):
  IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, CertResult,
    Process.run(bend_bin, Con{path, Con{"--check-only", Nil{}}}, "", 65536, timeout_ms),
    r => IO.pure(CertResult, eval_bend_check(bend_bin, name, path, preview, purity, r)))

def on_write_done(
  +bend_bin: String,
  +name: String,
  +path: String,
  +preview: String,
  res: Result<&2, &2, String, Unit>
) -> IO(CertResult):
  match res:
    case Fail{err}:
      IO.pure(CertResult, CertResult{name, path, False{}, "failed to write " ++ path ++ ": " ++ err, preview})
    case Done{_}:
      run_bend_check_only(bend_bin, name, path, preview, None{}, 45000)

def on_parent_ready(
  +bend_bin: String,
  +name: String,
  +path: String,
  +source: String,
  +preview: String,
  res: Result<&2, &2, String, Unit>
) -> IO(CertResult):
  match res:
    case Fail{err}:
      IO.pure(CertResult, CertResult{name, path, False{}, err, preview})
    case Done{_}:
      IO.bind(Result<&2, &2, String, Unit>, CertResult,
        write_file_source(path, source),
        r => on_write_done(bend_bin, name, path, preview, r))

def write_and_verify(bend_bin: String, name: String, path: String, source: String) -> IO(CertResult):
  +bb = bend_bin
  +nm = name
  +pth = path
  +src = source
  +preview = make_source_preview(src)
  on_maybe(String, IO(CertResult), audit_bend_purity(src),
    +vmsg => IO.pure(CertResult, CertResult{nm, pth, False{}, "PURITY REJECTED: " ++ vmsg, preview}),
    _ => IO.bind(Result<&2, &2, String, Unit>, CertResult,
      ensure_parent_dir(pth),
      r => on_parent_ready(bb, nm, pth, src, preview, r)))

def on_existing_file_read(+rel_path: String, res: Result<&2, &2, String, String>) -> IO(CertResult):
  match res:
    case Fail{err}:
      +nm = basename_of(rel_path)
      IO.pure(CertResult, CertResult{nm, rel_path, False{}, "cannot read " ++ rel_path ++ ": " ++ err, ""})
    case Done{+src}:
      +nm = basename_of(rel_path)
      +purity = audit_bend_purity(src)
      +preview = make_source_preview(src)
      run_bend_check_only(bend_bin_path(), nm, rel_path, preview, purity, 45000)

def verify_existing_file(+rel_path: String) -> IO(CertResult):
  IO.bind(Result<&2, &2, String, String>, CertResult,
    read_file_all(rel_path),
    r => on_existing_file_read(rel_path, r))

def verify_bend_snippet(+name: String, +code: String) -> IO(CertResult):
  +safe = sanitize_filename(name)
  +path = certs_dir() ++ "/" ++ safe ++ ".bend"
  +preview = make_source_preview(code)
  on_maybe(String, IO(CertResult), audit_bend_purity(code),
    +vmsg => IO.pure(CertResult, CertResult{name, path, False{}, "PURITY REJECTED: " ++ vmsg, preview}),
    _ => write_and_verify(bend_bin_path(), name, path, code))

# ----------------------------------------------------------------------------
# 7. Pure In-Memory `.n` Proof Synthesizer (`synthesize_n` & `synthesize_and_verify_n`)
# ----------------------------------------------------------------------------

# Pure in-memory `.n` -> Bend 2 proof synthesizer: parses `n_src`, runs the
# anti-vacuity gate, builds the kernel environment, invokes `Emit.emit_module`
# (which runs `Engine` to synthesize zero-axiom Bend 2 proofs), and verifies
# purity — all IN MEMORY with ZERO `.n` files written to disk!
def synthesize_n(+name: String, +n_src: String) -> Result<&2, &2, String, String>:
  +mod_name = sanitize_filename(name)
  on_result(String, Ast.Module, Result<&2, &2, String, String>,
    Parser.parse_module(n_src),
    +m => on_result(String, Unit, Result<&2, &2, String, String>,
      Vacuity.check_module(m),
      +_ => on_result(String, String, Result<&2, &2, String, String>,
        Emit.emit_module(Env.Env.with_kernel(), mod_name, m),
        +bend_src => on_maybe(String, Result<&2, &2, String, String>,
          audit_bend_purity(bend_src),
          +vmsg => Fail{"PURITY REJECTED: " ++ vmsg},
          _ => Done{bend_src}),
        +eerr => Fail{"proof/emit error: " ++ eerr}),
      +verr => Fail{"anti-vacuity check failed: " ++ verr}),
    +perr => Fail{"parse error: " ++ perr})

def on_synth_verified(
  +n_src: String,
  +bend_src: String,
  +synth_log: String,
  +cert: CertResult
) -> IO(SynthResult):
  +full_log = synth_log ++ "\n[bend --check-only] " ++ CertResult.summary(cert)
  IO.pure(SynthResult, SynthResult{cert, n_src, bend_src, full_log})

# Synthesizes a zero-axiom Bend 2 proof from `.n` source purely in memory (no
# `.n` scratch files on disk), then verifies the emitted `.bend` proof via
# `verify_bend_snippet` (`bend --check-only`).
def synthesize_and_verify_n(+name: String, +n_src: String) -> IO(SynthResult):
  +safe = sanitize_filename(name)
  +bend_path = certs_dir() ++ "/" ++ safe ++ ".bend"
  on_result(String, String, IO(SynthResult),
    synthesize_n(name, n_src),
    +bend_src =>
      IO.bind(CertResult, SynthResult,
        verify_bend_snippet(name, bend_src),
        cert => on_synth_verified(
          n_src,
          bend_src,
          "In-memory .n synthesis OK (parse -> anti-vacuity -> engine -> emit -> purity audit)",
          cert)),
    +err =>
      IO.pure(SynthResult,
        SynthResult{
          CertResult{name, bend_path, False{}, err, make_source_preview(n_src)},
          n_src,
          "",
          "In-memory .n synthesis failed: " ++ err
        }))

# ----------------------------------------------------------------------------
# 8. Upgraded High-Level Certificate Runners
# ----------------------------------------------------------------------------

def certify_4axis() -> IO(CertResult):
  write_and_verify(
    bend_bin_path(),
    "four_axis_cancellation",
    certs_dir() ++ "/four_axis.bend",
    emit_four_axis_cert())

def certify_birth(
  +graph_name: String,
  +beta_star: B.Q,
  +best_cut: CutSpec,
  +all_cuts: List<&2, CutSpec>
) -> IO(CertResult):
  +safe = sanitize_filename(graph_name)
  write_and_verify(
    bend_bin_path(),
    "birth_" ++ safe,
    certs_dir() ++ "/birth_" ++ safe ++ ".bend",
    emit_birth_proof(graph_name, beta_star, best_cut, all_cuts))

def certify_fusion() -> IO(CertResult):
  write_and_verify(
    bend_bin_path(),
    "two_prime_fusion",
    certs_dir() ++ "/two_prime_fusion.bend",
    emit_two_prime_fusion_cert())

def certify_hurwitz_plaquette() -> IO(CertResult):
  write_and_verify(
    bend_bin_path(),
    "hurwitz_plaquette",
    certs_dir() ++ "/hurwitz_plaquette.bend",
    emit_hurwitz_plaquette_cert())

def certify_forcing_woodin() -> IO(CertResult):
  write_and_verify(
    bend_bin_path(),
    "forcing_woodin",
    certs_dir() ++ "/forcing_woodin.bend",
    emit_forcing_woodin_cert())
