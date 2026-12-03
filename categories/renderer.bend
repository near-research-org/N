import Base
import ./rationals.bend as B

# ============================================================================
# Theory of N (`ToN`) — Pure Zero-Axiom Bend 2 Visual Renderer & Base64 Codec
# (`categories/renderer.bend`)
#
# Built directly on `Base` and `categories/rationals.bend` (`B`):
#   ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory
#   structural termination.
#
# Provides:
#   1. RFC 4648 Base64 encoding over full UTF-8 (`base64_encode`) so HyperTUI
#      `ImageBlock{"image/svg+xml", base64_encode(svg)}` works natively with
#      zero external Python dependencies.
#   2. XML/SVG escaping (`svg_escape`) and exact arbitrary-precision rational
#      formatting (`u32_to_str`, `nat_to_str`, `pos_to_str`, `bnat_to_str`,
#      `z_to_str`, `q_to_str` with automatic binary-GCD reduction).
#   3. Dark-studio SVG frame renderers:
#        - `render_spin_svg`       (960x540 isometric Bloch sphere & HUD)
#        - `render_four_axis_svg`  (960x500 4-axis symmetry breaking & 0 bar)
#        - `render_graph_svg`      (960x540 mitosis cut & phase-transition HUD)
#        - `render_confluence_svg` (960x520 side-by-side spatial FTA obstruction)
#   4. Self-contained phone-friendly dark-studio HTML wrapper
#      (`render_interactive_html`) for live browser inspection.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Core Control-Flow & List Utilities
# ----------------------------------------------------------------------------

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})

def u32_sub_clamp(+a: U32, +b: U32) -> U32:
  if_b(U32, U32.is_ge(a, b), _ => U32.sub(a, b), _ => 0)

def u32_sub_floor(+a: U32, +b: U32, +lo: U32) -> U32:
  U32.max(u32_sub_clamp(a, b), lo)

def list_rev_go(-A: Data, xs: List<&2, A>, acc: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      list_rev_go(A, t, Con{h, acc})

def list_rev(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  list_rev_go(A, xs, Nil{})

# ----------------------------------------------------------------------------
# 2. Pure Bend 2 UTF-8 + RFC 4648 Base64 Encoder
# ----------------------------------------------------------------------------

def utf8_push_code(+c: U32, +rest: List<&2, U32>) -> List<&2, U32>:
  if_b(List<&2, U32>, U32.is_lt(c, 128),
    _ => Con{c, rest},
    _ => if_b(List<&2, U32>, U32.is_lt(c, 2048),
      _ =>
        b0 = U32.or(192, U32.and(U32.shrn(c, 6n), 31))
        b1 = U32.or(128, U32.and(c, 63))
        Con{b0, Con{b1, rest}},
      _ => if_b(List<&2, U32>, U32.is_lt(c, 65536),
        _ =>
          b0 = U32.or(224, U32.and(U32.shrn(c, 12n), 15))
          b1 = U32.or(128, U32.and(U32.shrn(c, 6n), 63))
          b2 = U32.or(128, U32.and(c, 63))
          Con{b0, Con{b1, Con{b2, rest}}},
        _ =>
          b0 = U32.or(240, U32.and(U32.shrn(c, 18n), 7))
          b1 = U32.or(128, U32.and(U32.shrn(c, 12n), 63))
          b2 = U32.or(128, U32.and(U32.shrn(c, 6n), 63))
          b3 = U32.or(128, U32.and(c, 63))
          Con{b0, Con{b1, Con{b2, Con{b3, rest}}}})))

def string_to_utf8_bytes(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{c, t}:
      utf8_push_code(Char.to_u32(c), string_to_utf8_bytes(t))

def b64_char(+idx: U32) -> Char:
  if_b(Char, U32.is_lt(idx, 26),
    _ => Chr{U32.add(65, idx)},
    _ => if_b(Char, U32.is_lt(idx, 52),
      _ => Chr{U32.add(71, idx)},
      _ => if_b(Char, U32.is_lt(idx, 62),
        _ => Chr{U32.sub(idx, 4)},
        _ => if_b(Char, U32.is_eq(idx, 62),
          _ => Chr{43},
          _ => Chr{47}))))

def base64_encode_bytes(bs: List<&2, U32>) -> String:
  match bs:
    case Nil{}:
      SNil{}
    case Con{+b0, Nil{}}:
      c0 = U32.and(U32.shrn(b0, 2n), 63)
      c1 = U32.and(U32.shln(b0, 4n), 63)
      SCon{b64_char(c0), SCon{b64_char(c1), SCon{'=', SCon{'=', SNil{}}}}}
    case Con{+b0, Con{+b1, Nil{}}}:
      c0 = U32.and(U32.shrn(b0, 2n), 63)
      c1 = U32.and(U32.or(U32.shln(U32.and(b0, 3), 4n), U32.shrn(b1, 4n)), 63)
      c2 = U32.and(U32.shln(U32.and(b1, 15), 2n), 63)
      SCon{b64_char(c0), SCon{b64_char(c1), SCon{b64_char(c2), SCon{'=', SNil{}}}}}
    case Con{+b0, Con{+b1, Con{+b2, rest}}}:
      c0 = U32.and(U32.shrn(b0, 2n), 63)
      c1 = U32.and(U32.or(U32.shln(U32.and(b0, 3), 4n), U32.shrn(b1, 4n)), 63)
      c2 = U32.and(U32.or(U32.shln(U32.and(b1, 15), 2n), U32.shrn(b2, 6n)), 63)
      c3 = U32.and(b2, 63)
      SCon{b64_char(c0), SCon{b64_char(c1), SCon{b64_char(c2), SCon{b64_char(c3), base64_encode_bytes(rest)}}}}

def base64_encode(s: String) -> String:
  base64_encode_bytes(string_to_utf8_bytes(s))

# ----------------------------------------------------------------------------
# 3. XML/SVG Escaping & Exact Rational Formatting Helpers
# ----------------------------------------------------------------------------

def svg_escape_char(+c: Char, +rest: String) -> String:
  +code = Char.to_u32(c)
  if_b(String, U32.is_eq(code, 38), _ => "&amp;" ++ rest, _ =>
  if_b(String, U32.is_eq(code, 60), _ => "&lt;" ++ rest, _ =>
  if_b(String, U32.is_eq(code, 62), _ => "&gt;" ++ rest, _ =>
  if_b(String, U32.is_eq(code, 34), _ => "&quot;" ++ rest, _ =>
  if_b(String, U32.is_eq(code, 39), _ => "&#39;" ++ rest, _ =>
  SCon{c, rest})))))

def svg_escape(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{c, t}:
      svg_escape_char(c, svg_escape(t))

def u32_to_str(n: U32) -> String:
  U32.show(n)

def nat_to_str(n: Nat) -> String:
  Nat.show(n)

# Arbitrary-precision binary `B.Pos` -> decimal string (zero U32 overflow)

def dec_double_add(ds: List<&2, U32>, +carry: U32) -> List<&2, U32>:
  match ds:
    case Nil{}:
      if_b(List<&2, U32>, U32.is_zero(carry), _ => Nil{}, _ => Con{carry, Nil{}})
    case Con{+d, +rest}:
      +s = U32.add(U32.add(d, d), carry)
      if_b(List<&2, U32>, U32.is_ge(s, 10),
        _ => Con{U32.sub(s, 10), dec_double_add(rest, 1)},
        _ => Con{s, dec_double_add(rest, 0)})

def pos_to_dec(p: B.Pos) -> List<&2, U32>:
  match p:
    case B.P1{}:
      Con{1, Nil{}}
    case B.P0{q}:
      dec_double_add(pos_to_dec(q), 0)
    case B.PI{q}:
      dec_double_add(pos_to_dec(q), 1)

def dec_to_str(ds: List<&2, U32>, acc: String) -> String:
  match ds:
    case Nil{}:
      acc
    case Con{d, rest}:
      dec_to_str(rest, SCon{Chr{U32.add(48, d)}, acc})

def pos_to_str(p: B.Pos) -> String:
  dec_to_str(pos_to_dec(p), SNil{})

def bnat_to_str(k: B.BNat) -> String:
  match k:
    case B.BZ{}:
      "0"
    case B.BP{p}:
      pos_to_str(p)

# Exact `B.Pos` / `B.BNat` computational subtraction, binary GCD, and division
# for reduced rational display in `q_to_str`.

def pos_bitlen(p: B.Pos) -> Nat:
  match p:
    case B.P1{}:
      1n
    case B.P0{q}:
      1n+pos_bitlen(q)
    case B.PI{q}:
      1n+pos_bitlen(q)

def bnat_double(k: B.BNat) -> B.BNat:
  match k:
    case B.BZ{}:
      B.BZ{}
    case B.BP{p}:
      B.BP{B.P0{p}}

def bnat_double_inc(k: B.BNat) -> B.BNat:
  match k:
    case B.BZ{}:
      B.BP{B.P1{}}
    case B.BP{p}:
      B.BP{B.PI{p}}

def pos_pred_bnat(p: B.Pos) -> B.BNat:
  match p:
    case B.P1{}:
      B.BZ{}
    case B.P0{q}:
      B.BP{B.Pos.pred_double(q)}
    case B.PI{q}:
      B.BP{B.P0{q}}

def bnat_pred(k: B.BNat) -> B.BNat:
  match k:
    case B.BZ{}:
      B.BZ{}
    case B.BP{p}:
      pos_pred_bnat(p)

def pos_sub(a: B.Pos, b: B.Pos) -> B.BNat:
  match a b:
    case B.P1{} _:
      B.BZ{}
    case B.P0{p} B.P1{}:
      B.BP{B.Pos.pred_double(p)}
    case B.PI{p} B.P1{}:
      B.BP{B.P0{p}}
    case B.P0{p} B.P0{q}:
      bnat_double(pos_sub(p, q))
    case B.PI{p} B.PI{q}:
      bnat_double(pos_sub(p, q))
    case B.P0{p} B.PI{q}:
      bnat_pred(bnat_double(pos_sub(p, q)))
    case B.PI{+p} B.P0{+q}:
      if_b(B.BNat, Cmp.is_ge(B.Pos.cmp(p, q)),
        _ => bnat_double_inc(pos_sub(p, q)),
        _ => B.BZ{})

def bnat_sub(a: B.BNat, b: B.BNat) -> B.BNat:
  match a b:
    case B.BZ{} _:
      B.BZ{}
    case B.BP{p} B.BZ{}:
      B.BP{p}
    case B.BP{p} B.BP{q}:
      pos_sub(p, q)

def bnat_cmp(a: B.BNat, b: B.BNat) -> Cmp:
  match a b:
    case B.BZ{} B.BZ{}:
      EQ{}
    case B.BZ{} B.BP{_}:
      LT{}
    case B.BP{_} B.BZ{}:
      GT{}
    case B.BP{p} B.BP{q}:
      B.Pos.cmp(p, q)

def bnat_to_pos_or_one(k: B.BNat) -> B.Pos:
  match k:
    case B.BZ{}:
      B.P1{}
    case B.BP{d}:
      d

def pos_sub_to_pos(a: B.Pos, b: B.Pos) -> B.Pos:
  bnat_to_pos_or_one(pos_sub(a, b))

def pos_gcd_step(f: Nat, a: B.Pos, b: B.Pos, c: Cmp) -> B.Pos:
  match f:
    case 0n:
      B.P1{}
    case 1n+g:
      match a b:
        case B.P1{} _:
          B.P1{}
        case _ B.P1{}:
          B.P1{}
        case B.P0{+p} B.P0{+q}:
          B.P0{pos_gcd_step(g, p, q, B.Pos.cmp(p, q))}
        case B.P0{+p} B.PI{q}:
          +q2 = {B.PI{q} : B.Pos}
          pos_gcd_step(g, p, q2, B.Pos.cmp(p, q2))
        case B.PI{p} B.P0{+q}:
          +p2 = {B.PI{p} : B.Pos}
          pos_gcd_step(g, p2, q, B.Pos.cmp(p2, q))
        case B.PI{+p} B.PI{+q}:
          match c:
            case EQ{}:
              B.PI{p}
            case GT{}:
              +d = pos_sub_to_pos(p, q)
              +q2 = {B.PI{q} : B.Pos}
              pos_gcd_step(g, d, q2, B.Pos.cmp(d, q2))
            case LT{}:
              +d = pos_sub_to_pos(q, p)
              +p2 = {B.PI{p} : B.Pos}
              pos_gcd_step(g, p2, d, B.Pos.cmp(p2, d))

def pos_gcd(+a: B.Pos, +b: B.Pos) -> B.Pos:
  +fuel = Nat.add(pos_bitlen(a), pos_bitlen(b))
  pos_gcd_step(fuel, a, b, B.Pos.cmp(a, b))

def pos_divmod_bit(+b: B.Pos, qr: B.BNat & B.BNat, bit: Bool) -> B.BNat & B.BNat:
  (q, r) = qr
  +r0 = r
  +r2 = if_b(B.BNat, bit, _ => bnat_double_inc(r0), _ => bnat_double(r0))
  +q2 = q
  if_b(B.BNat & B.BNat, Cmp.is_ge(bnat_cmp(r2, B.BP{b})),
    _ => (bnat_double_inc(q2), bnat_sub(r2, B.BP{b})),
    _ => (bnat_double(q2), r2))

def pos_divmod(a: B.Pos, +b: B.Pos) -> B.BNat & B.BNat:
  match a:
    case B.P1{}:
      if_b(B.BNat & B.BNat, B.Pos.is_eq(b, B.P1{}),
        _ => (B.BP{B.P1{}}, B.BZ{}),
        _ => (B.BZ{}, B.BP{B.P1{}}))
    case B.P0{p}:
      pos_divmod_bit(b, pos_divmod(p, b), False{})
    case B.PI{p}:
      pos_divmod_bit(b, pos_divmod(p, b), True{})

def pos_div_fst(qr: B.BNat & B.BNat) -> B.Pos:
  (q, _) = qr
  bnat_to_pos_or_one(q)

def pos_div_exact(a: B.Pos, b: B.Pos) -> B.Pos:
  pos_div_fst(pos_divmod(a, b))

def bnat_sub_to_pos(a: B.BNat, b: B.BNat) -> B.Pos:
  bnat_to_pos_or_one(bnat_sub(a, b))

def z_to_str_cmp(c: Cmp, zp: B.BNat, zn: B.BNat) -> String:
  match c:
    case EQ{}:
      "0"
    case GT{}:
      pos_to_str(bnat_sub_to_pos(zp, zn))
    case LT{}:
      "-" ++ pos_to_str(bnat_sub_to_pos(zn, zp))

def z_to_str(z: B.Z) -> String:
  B.Z{+zp, +zn} = z
  z_to_str_cmp(bnat_cmp(zp, zn), zp, zn)

def format_reduced_pos_ratio(+num: B.Pos, +den: B.Pos, +neg: Bool) -> String:
  +g = pos_gcd(num, den)
  rn = pos_div_exact(num, g)
  +rd = pos_div_exact(den, g)
  +pfx = if_b(String, neg, _ => "-", _ => "")
  +ns = pos_to_str(rn)
  if_b(String, B.Pos.is_eq(rd, B.P1{}),
    _ => pfx ++ ns,
    _ => pfx ++ ns ++ "/" ++ pos_to_str(rd))

def q_to_str_cmp(c: Cmp, zp: B.BNat, zn: B.BNat, den: B.Pos) -> String:
  match c:
    case EQ{}:
      "0"
    case GT{}:
      format_reduced_pos_ratio(bnat_sub_to_pos(zp, zn), den, False{})
    case LT{}:
      format_reduced_pos_ratio(bnat_sub_to_pos(zn, zp), den, True{})

def q_to_str(q: B.Q) -> String:
  B.Q{B.Z{+zp, +zn}, den} = q
  q_to_str_cmp(bnat_cmp(zp, zn), zp, zn, den)

# ----------------------------------------------------------------------------
# 4. Shared Dark-Studio SVG Theme & Text Wrapping Primitives
# ----------------------------------------------------------------------------

def font_sans() -> String:
  "SF Pro Display, -apple-system, BlinkMacSystemFont, Helvetica, sans-serif"

def font_mono() -> String:
  "SF Mono, Menlo, Monaco, Consolas, monospace"

def step_color(idx: U32) -> String:
  +m = U32.mod(idx, 6)
  if_b(String, U32.is_eq(m, 0), _ => "#38bdf8", _ =>
  if_b(String, U32.is_eq(m, 1), _ => "#a78bfa", _ =>
  if_b(String, U32.is_eq(m, 2), _ => "#34d399", _ =>
  if_b(String, U32.is_eq(m, 3), _ => "#fb7185", _ =>
  if_b(String, U32.is_eq(m, 4), _ => "#facc15", _ =>
  "#2dd4bf")))))

def render_badge(+x: U32, +y: U32, +certified: Bool, +uncert_fill: String, +uncert_stroke: String, +uncert_label: String) -> String:
  +fill = if_b(String, certified, _ => "#238636", _ => uncert_fill)
  +stroke = if_b(String, certified, _ => "#2ea043", _ => uncert_stroke)
  +label = if_b(String, certified, _ => "ZERO-AXIOM BEND 2 CERTIFIED", _ => uncert_label)
  +cx = U32.add(x, 124)
  +ty = U32.add(y, 19)
  String.concat([
    "<rect x=\"", u32_to_str(x), "\" y=\"", u32_to_str(y),
    "\" width=\"248\" height=\"30\" rx=\"15\" fill=\"", fill,
    "\" stroke=\"", stroke, "\" stroke-width=\"1\"/>\n",
    "<text x=\"", u32_to_str(cx), "\" y=\"", u32_to_str(ty),
    "\" text-anchor=\"middle\" fill=\"#ffffff\" font-family=\"", font_mono(),
    "\" font-size=\"11\" font-weight=\"700\">", svg_escape(label), "</text>\n"
  ])

def wrap_lines_go(
  s: String,
  +col: U32,
  +soft_lim: U32,
  +hard_lim: U32,
  +cur_rev: String,
  +acc: List<&2, String>
) -> List<&2, String>:
  match s:
    case SNil{}:
      list_rev(String, Con{String.reverse(cur_rev), acc})
    case SCon{+c, +rest}:
      +code = Char.to_u32(c)
      if_b(List<&2, String>, U32.is_eq(code, 10),
        _ => wrap_lines_go(rest, 0, soft_lim, hard_lim, SNil{}, Con{String.reverse(cur_rev), acc}),
        _ => if_b(List<&2, String>, Bool.and(U32.is_eq(code, 32), U32.is_ge(col, soft_lim)),
          _ => wrap_lines_go(rest, 0, soft_lim, hard_lim, SNil{}, Con{String.reverse(cur_rev), acc}),
          _ => if_b(List<&2, String>, U32.is_ge(col, hard_lim),
            _ => wrap_lines_go(rest, 1, soft_lim, hard_lim, SCon{c, SNil{}}, Con{String.reverse(cur_rev), acc}),
            _ => wrap_lines_go(rest, U32.add(col, 1), soft_lim, hard_lim, SCon{c, cur_rev}, acc))))

def wrap_lines(s: String, soft_lim: U32, hard_lim: U32) -> List<&2, String>:
  wrap_lines_go(s, 0, soft_lim, hard_lim, SNil{}, Nil{})

def render_text_lines(
  lines: List<&2, String>,
  +x: U32,
  +y: U32,
  +dy: U32,
  max_lines: Nat,
  +fill: String,
  +font_size: U32
) -> String:
  match lines max_lines:
    case Nil{} _:
      SNil{}
    case _ 0n:
      SNil{}
    case Con{line, rest} 1n+rem:
      +elem = String.concat([
        "<text x=\"", u32_to_str(x), "\" y=\"", u32_to_str(y),
        "\" fill=\"", fill, "\" font-family=\"", font_mono(),
        "\" font-size=\"", u32_to_str(font_size), "\">",
        svg_escape(line), "</text>\n"
      ])
      elem ++ render_text_lines(rest, x, U32.add(y, dy), dy, rem, fill, font_size)

# ----------------------------------------------------------------------------
# 5. Bloch Spin & A_4 Shell Trajectory Renderer (960x540 Dark Studio)
# ----------------------------------------------------------------------------

type SpinFrameStep is Data:
  SpinFrameStep{label: String, x_str: String, y_str: String, z_str: String, px: U32, py: U32}

def spin_origin_x() -> U32: 265
def spin_origin_y() -> U32: 290
def spin_sphere_r() -> U32: 175

def spin_steps_len(xs: List<&2, SpinFrameStep>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, t}:
      1n+spin_steps_len(t)

def spin_steps_drop(xs: List<&2, SpinFrameStep>, n: Nat) -> List<&2, SpinFrameStep>:
  match xs n:
    case Nil{} _:
      Nil{}
    case Con{h, t} 0n:
      Con{h, t}
    case Con{_, t} 1n+p:
      spin_steps_drop(t, p)

def render_spin_vectors(steps: List<&2, SpinFrameStep>, +idx: U32) -> String:
  match steps:
    case Nil{}:
      SNil{}
    case Con{SpinFrameStep{_, _, _, _, +px, +py}, rest}:
      +col = step_color(idx)
      +lx = U32.add(px, 9)
      +ly = u32_sub_floor(py, 6, 84)
      +elem = String.concat([
        "<line x1=\"265\" y1=\"290\" x2=\"", u32_to_str(px), "\" y2=\"", u32_to_str(py),
        "\" stroke=\"", col, "\" stroke-width=\"2.6\" stroke-linecap=\"round\"/>\n",
        "<circle cx=\"", u32_to_str(px), "\" cy=\"", u32_to_str(py),
        "\" r=\"6\" fill=\"", col, "\" stroke=\"#0b0f17\" stroke-width=\"1.5\"/>\n",
        "<text x=\"", u32_to_str(lx), "\" y=\"", u32_to_str(ly),
        "\" fill=\"", col, "\" font-family=\"", font_mono(),
        "\" font-size=\"12\" font-weight=\"700\">s", u32_to_str(idx), "</text>\n"
      ])
      elem ++ render_spin_vectors(rest, U32.add(idx, 1))

def render_spin_path_from(steps: List<&2, SpinFrameStep>, +x0: U32, +y0: U32) -> String:
  match steps:
    case Nil{}:
      SNil{}
    case Con{SpinFrameStep{_, _, _, _, +x1, +y1}, rest}:
      +seg = String.concat([
        "<line x1=\"", u32_to_str(x0), "\" y1=\"", u32_to_str(y0),
        "\" x2=\"", u32_to_str(x1), "\" y2=\"", u32_to_str(y1),
        "\" stroke=\"#e2e8f0\" stroke-width=\"1.6\" stroke-dasharray=\"4,3\" opacity=\"0.85\"/>\n"
      ])
      seg ++ render_spin_path_from(rest, x1, y1)

def render_spin_path(steps: List<&2, SpinFrameStep>) -> String:
  match steps:
    case Nil{}:
      SNil{}
    case Con{SpinFrameStep{_, _, _, _, px, py}, rest}:
      render_spin_path_from(rest, px, py)

def render_spin_hud_rows(steps: List<&2, SpinFrameStep>, +idx: U32, +y: U32) -> String:
  match steps:
    case Nil{}:
      SNil{}
    case Con{SpinFrameStep{label, x_str, y_str, z_str, _, _}, rest}:
      +col = step_color(idx)
      +row = String.concat([
        "<circle cx=\"542\" cy=\"", u32_to_str(u32_sub_clamp(y, 4)), "\" r=\"4\" fill=\"", col, "\"/>\n",
        "<text x=\"554\" y=\"", u32_to_str(y), "\" fill=\"", col,
        "\" font-family=\"", font_mono(), "\" font-size=\"12\" font-weight=\"700\">s",
        u32_to_str(idx), ": ", svg_escape(label), "</text>\n",
        "<text x=\"554\" y=\"", u32_to_str(U32.add(y, 18)),
        "\" fill=\"#cbd5e1\" font-family=\"", font_mono(), "\" font-size=\"11\">bloch = (",
        svg_escape(x_str), ", ", svg_escape(y_str), ", ", svg_escape(z_str), ")</text>\n",
        "<line x1=\"540\" y1=\"", u32_to_str(U32.add(y, 30)),
        "\" x2=\"912\" y2=\"", u32_to_str(U32.add(y, 30)),
        "\" stroke=\"#1e293b\" stroke-width=\"1\"/>\n"
      ])
      row ++ render_spin_hud_rows(rest, U32.add(idx, 1), U32.add(y, 50))

def render_spin_svg(title: String, certified: Bool, steps: List<&2, SpinFrameStep>) -> String:
  +steps_p = steps
  +total_n = spin_steps_len(steps_p)
  +skip_n = if_b(Nat, Nat.is_gt(total_n, 7n), _ => Nat.sub(total_n, 7n), _ => 0n)
  +hud_steps = spin_steps_drop(steps_p, skip_n)
  +hud_body = if_b(String, Nat.is_eq(total_n, 0n),
    _ => "<text x=\"540\" y=\"144\" fill=\"#64748b\" font-family=\"" ++ font_mono() ++ "\" font-size=\"12\">No spin steps recorded yet.</text>\n",
    _ => render_spin_hud_rows(hud_steps, U32.from_nat(skip_n), 136))
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"960\" height=\"540\" viewBox=\"0 0 960 540\">\n",
    "<defs>\n",
    "  <radialGradient id=\"blochSphere\" cx=\"38%\" cy=\"32%\" r=\"68%\">\n",
    "    <stop offset=\"0%\" stop-color=\"#1e293b\"/>\n",
    "    <stop offset=\"65%\" stop-color=\"#0f172a\"/>\n",
    "    <stop offset=\"100%\" stop-color=\"#080d17\"/>\n",
    "  </radialGradient>\n",
    "</defs>\n",
    "<rect width=\"960\" height=\"540\" rx=\"14\" fill=\"#0b0f17\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"40\" fill=\"#e6edf3\" font-family=\"", font_sans(),
    "\" font-size=\"19\" font-weight=\"700\">", svg_escape(title), "</text>\n",
    render_badge(684, 18, certified, "#1f6feb", "#58a6ff", "EXACT RATIONAL SIMULATION"),
    # Left Bloch sphere stage
    "<rect x=\"28\" y=\"68\" width=\"474\" height=\"444\" rx=\"12\" fill=\"#0f172a\" stroke=\"#263244\" stroke-width=\"1.5\"/>\n",
    "<text x=\"46\" y=\"94\" fill=\"#93c5fd\" font-family=\"", font_mono(),
    "\" font-size=\"12\" font-weight=\"700\">ISOMETRIC BLOCH BALL &amp; A4 TRAJECTORY</text>\n",
    # Wireframe sphere, equator, meridians
    "<circle cx=\"265\" cy=\"290\" r=\"175\" fill=\"url(#blochSphere)\" stroke=\"#334155\" stroke-width=\"2\"/>\n",
    "<ellipse cx=\"265\" cy=\"290\" rx=\"175\" ry=\"63\" fill=\"none\" stroke=\"#263244\" stroke-width=\"1.5\" stroke-dasharray=\"5,4\"/>\n",
    "<ellipse cx=\"265\" cy=\"290\" rx=\"148\" ry=\"164\" transform=\"rotate(-14 265 290)\" fill=\"none\" stroke=\"#1e293b\" stroke-width=\"1.2\" stroke-dasharray=\"4,4\"/>\n",
    "<ellipse cx=\"265\" cy=\"290\" rx=\"94\" ry=\"164\" transform=\"rotate(14 265 290)\" fill=\"none\" stroke=\"#1e293b\" stroke-width=\"1.2\" stroke-dasharray=\"4,4\"/>\n",
    # Isometric 3D axes (x, y, z)
    "<line x1=\"131\" y1=\"320\" x2=\"431\" y2=\"253\" stroke=\"#64748b\" stroke-width=\"1.2\" opacity=\"0.72\"/>\n",
    "<text x=\"438\" y=\"257\" fill=\"#94a3b8\" font-family=\"", font_mono(), "\" font-size=\"12\">x</text>\n",
    "<line x1=\"348\" y1=\"338\" x2=\"161\" y2=\"230\" stroke=\"#64748b\" stroke-width=\"1.2\" opacity=\"0.72\"/>\n",
    "<text x=\"148\" y=\"227\" fill=\"#94a3b8\" font-family=\"", font_mono(), "\" font-size=\"12\">y</text>\n",
    "<line x1=\"265\" y1=\"435\" x2=\"265\" y2=\"110\" stroke=\"#64748b\" stroke-width=\"1.2\" opacity=\"0.72\"/>\n",
    "<text x=\"251\" y=\"107\" fill=\"#94a3b8\" font-family=\"", font_mono(), "\" font-size=\"12\">z</text>\n",
    # Trajectory dashed path and spin vectors
    render_spin_path(steps_p),
    render_spin_vectors(steps_p, 0),
    # Heat-death origin marker
    "<circle cx=\"265\" cy=\"290\" r=\"8\" fill=\"none\" stroke=\"#ef4444\" stroke-width=\"1.2\" opacity=\"0.45\"/>\n",
    "<circle cx=\"265\" cy=\"290\" r=\"4.5\" fill=\"#ef4444\"/>\n",
    "<text x=\"276\" y=\"305\" fill=\"#fca5a5\" font-family=\"", font_mono(),
    "\" font-size=\"11\">0 (heat death)</text>\n",
    "<text x=\"46\" y=\"498\" fill=\"#64748b\" font-family=\"", font_mono(),
    "\" font-size=\"11\">Pure Bend 2 Bloch projection  |  |v| &lt;= 1</text>\n",
    # Right-hand rational coordinate HUD
    "<rect x=\"520\" y=\"68\" width=\"412\" height=\"444\" rx=\"12\" fill=\"#111827\" stroke=\"#263244\" stroke-width=\"1.5\"/>\n",
    "<text x=\"540\" y=\"96\" fill=\"#93c5fd\" font-family=\"", font_mono(),
    "\" font-size=\"13\" font-weight=\"700\">EXACT RATIONAL COORDINATE HUD</text>\n",
    "<line x1=\"540\" y1=\"108\" x2=\"912\" y2=\"108\" stroke=\"#1e293b\" stroke-width=\"1.2\"/>\n",
    hud_body,
    "<text x=\"540\" y=\"498\" fill=\"#64748b\" font-family=\"", font_mono(),
    "\" font-size=\"11\">Total states: ", nat_to_str(total_n),
    "  |  Zero floating-point drift</text>\n",
    "</svg>"
  ])

# ----------------------------------------------------------------------------
# 6. Four-Axis Time-Symmetry Breaking Renderer (960x500 Dark Studio)
# ----------------------------------------------------------------------------

type AxisBar is Data:
  AxisBar{label: String, q_str: String, lam_str: String, bar_y: U32, bar_h: U32, positive: Bool}

def render_axis_bars(bars: List<&2, AxisBar>, +idx: U32) -> String:
  match bars:
    case Nil{}:
      SNil{}
    case Con{AxisBar{label, q_str, lam_str, +bar_y, +bar_h, +positive}, rest}:
      +bx = U32.add(114, U32.mul(idx, 156))
      +cx = U32.add(bx, 57)
      +h = U32.max(bar_h, 3)
      +col = step_color(idx)
      +ty = if_b(U32, positive,
              _ => u32_sub_floor(bar_y, 10, 108),
              _ => U32.add(U32.add(bar_y, h), 18))
      +elem = String.concat([
        "<rect x=\"", u32_to_str(bx), "\" y=\"", u32_to_str(bar_y),
        "\" width=\"114\" height=\"", u32_to_str(h), "\" rx=\"6\" fill=\"", col, "\" opacity=\"0.88\"/>\n",
        "<text x=\"", u32_to_str(cx), "\" y=\"", u32_to_str(ty),
        "\" text-anchor=\"middle\" fill=\"", col, "\" font-family=\"", font_mono(),
        "\" font-size=\"13\" font-weight=\"700\">λ = ", svg_escape(lam_str), "</text>\n",
        "<text x=\"", u32_to_str(cx), "\" y=\"434\" text-anchor=\"middle\" fill=\"#e2e8f0\" font-family=\"",
        font_mono(), "\" font-size=\"12\" font-weight=\"700\">", svg_escape(label), "</text>\n",
        "<text x=\"", u32_to_str(cx), "\" y=\"454\" text-anchor=\"middle\" fill=\"#94a3b8\" font-family=\"",
        font_mono(), "\" font-size=\"10\">", svg_escape(q_str), "</text>\n"
      ])
      elem ++ render_axis_bars(rest, U32.add(idx, 1))

def render_four_axis_svg(q_label: String, certified: Bool, bars: List<&2, AxisBar>) -> String:
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"960\" height=\"500\" viewBox=\"0 0 960 500\">\n",
    "<rect width=\"960\" height=\"500\" rx=\"14\" fill=\"#0b0f17\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"40\" fill=\"#e6edf3\" font-family=\"", font_sans(),
    "\" font-size=\"19\" font-weight=\"700\">4D → 1+3 Time-Axis Symmetry Breaking  (q = ",
    svg_escape(q_label), ")</text>\n",
    render_badge(684, 18, certified, "#1f6feb", "#58a6ff", "EXACT RATIONAL PROBE"),
    "<text x=\"28\" y=\"68\" fill=\"#94a3b8\" font-family=\"", font_sans(),
    "\" font-size=\"13\">Averaging all 4 cyclic spacetime axes cancels identically to 0 (instant amnesia). Picking ONE time axis preserves memory λ(q).</text>\n",
    # Chart frame
    "<rect x=\"28\" y=\"86\" width=\"904\" height=\"388\" rx=\"12\" fill=\"#111827\" stroke=\"#263244\" stroke-width=\"1.5\"/>\n",
    # Horizontal gridlines (+1, +1/2, 0, -1/3)
    "<line x1=\"82\" y1=\"136\" x2=\"904\" y2=\"136\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"4,4\"/>\n",
    "<text x=\"72\" y=\"140\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"11\">+1</text>\n",
    "<line x1=\"82\" y1=\"216\" x2=\"904\" y2=\"216\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"4,4\"/>\n",
    "<text x=\"72\" y=\"220\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"11\">+1/2</text>\n",
    "<line x1=\"82\" y1=\"349\" x2=\"904\" y2=\"349\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"4,4\"/>\n",
    "<text x=\"72\" y=\"353\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"11\">-1/3</text>\n",
    "<line x1=\"82\" y1=\"296\" x2=\"904\" y2=\"296\" stroke=\"#475569\" stroke-width=\"2\"/>\n",
    "<text x=\"72\" y=\"300\" text-anchor=\"end\" fill=\"#94a3b8\" font-family=\"", font_mono(), "\" font-size=\"12\" font-weight=\"700\">0</text>\n",
    # 4 cyclic time-axis eigenvalue bars
    render_axis_bars(bars, 0),
    # 5th slot: red 0 cancellation bar
    "<rect x=\"728\" y=\"106\" width=\"134\" height=\"356\" rx=\"10\" fill=\"#7f1d1d\" opacity=\"0.16\" stroke=\"#ef4444\" stroke-width=\"1.2\" stroke-dasharray=\"4,3\"/>\n",
    "<rect x=\"738\" y=\"293\" width=\"114\" height=\"6\" rx=\"3\" fill=\"#ef4444\"/>\n",
    "<text x=\"795\" y=\"278\" text-anchor=\"middle\" fill=\"#f87171\" font-family=\"", font_mono(),
    "\" font-size=\"15\" font-weight=\"700\">Σ/4 = 0</text>\n",
    "<text x=\"795\" y=\"434\" text-anchor=\"middle\" fill=\"#fca5a5\" font-family=\"", font_mono(),
    "\" font-size=\"12\" font-weight=\"700\">4D O(4) avg</text>\n",
    "<text x=\"795\" y=\"454\" text-anchor=\"middle\" fill=\"#94a3b8\" font-family=\"", font_mono(),
    "\" font-size=\"10\">total amnesia</text>\n",
    "</svg>"
  ])

# ----------------------------------------------------------------------------
# 7. Spatial Mitosis Graph & Phase-Transition Renderer (960x540 Dark Studio)
# ----------------------------------------------------------------------------

type GraphNodeVis is Data:
  GraphNodeVis{id: Nat, label: String, px: U32, py: U32, in_a: Bool}

type GraphEdgeVis is Data:
  GraphEdgeVis{x1: U32, y1: U32, x2: U32, y2: U32, weight_str: String, is_cut: Bool}

def count_nodes(xs: List<&2, GraphNodeVis>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{_, t}:
      U32.add(1, count_nodes(t))

def count_edges(xs: List<&2, GraphEdgeVis>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{_, t}:
      U32.add(1, count_edges(t))

def count_cut_edges(xs: List<&2, GraphEdgeVis>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{GraphEdgeVis{_, _, _, _, _, is_cut}, t}:
      +rest_n = count_cut_edges(t)
      if_b(U32, is_cut, _ => U32.add(1, rest_n), _ => rest_n)

def render_graph_edges(edges: List<&2, GraphEdgeVis>) -> String:
  match edges:
    case Nil{}:
      SNil{}
    case Con{GraphEdgeVis{+x1, +y1, +x2, +y2, +w_str, +is_cut}, rest}:
      +col = if_b(String, is_cut, _ => "#f43f5e", _ => "#475569")
      +sw = if_b(String, is_cut, _ => "2.8", _ => "2.0")
      +dash = if_b(String, is_cut, _ => " stroke-dasharray=\"6,4\"", _ => "")
      +show_w = Bool.and(Bool.not(String.is_empty(w_str)), Bool.not(String.eq(w_str, "1")))
      +mx = U32.div(U32.add(x1, x2), 2)
      +my = u32_sub_floor(U32.div(U32.add(y1, y2), 2), 6, 98)
      +w_elem = if_b(String, show_w,
        _ => String.concat([
          "<text x=\"", u32_to_str(mx), "\" y=\"", u32_to_str(my),
          "\" text-anchor=\"middle\" fill=\"#fbbf24\" font-family=\"", font_mono(),
          "\" font-size=\"11\" font-weight=\"700\">", svg_escape(w_str), "</text>\n"
        ]),
        _ => SNil{})
      +line = String.concat([
        "<line x1=\"", u32_to_str(x1), "\" y1=\"", u32_to_str(y1),
        "\" x2=\"", u32_to_str(x2), "\" y2=\"", u32_to_str(y2),
        "\" stroke=\"", col, "\" stroke-width=\"", sw, "\"", dash, "/>\n",
        w_elem
      ])
      line ++ render_graph_edges(rest)

def render_graph_nodes(nodes: List<&2, GraphNodeVis>) -> String:
  match nodes:
    case Nil{}:
      SNil{}
    case Con{GraphNodeVis{id, +label, +px, +py, +in_a}, rest}:
      +fill = if_b(String, in_a, _ => "#38bdf8", _ => "#a78bfa")
      +ring = if_b(String, in_a, _ => "#0284c7", _ => "#7c3aed")
      +lbl_elem = if_b(String, String.is_empty(label),
        _ => SNil{},
        _ => String.concat([
          "<text x=\"", u32_to_str(px), "\" y=\"", u32_to_str(U32.add(py, 34)),
          "\" text-anchor=\"middle\" fill=\"#94a3b8\" font-family=\"", font_mono(),
          "\" font-size=\"10\">", svg_escape(label), "</text>\n"
        ]))
      +elem = String.concat([
        "<circle cx=\"", u32_to_str(px), "\" cy=\"", u32_to_str(py),
        "\" r=\"21\" fill=\"none\" stroke=\"", ring, "\" stroke-width=\"1.4\" opacity=\"0.55\"/>\n",
        "<circle cx=\"", u32_to_str(px), "\" cy=\"", u32_to_str(py),
        "\" r=\"18\" fill=\"", fill, "\" stroke=\"#0b0f17\" stroke-width=\"2.4\"/>\n",
        "<text x=\"", u32_to_str(px), "\" y=\"", u32_to_str(U32.add(py, 5)),
        "\" text-anchor=\"middle\" fill=\"#0b0f17\" font-family=\"", font_mono(),
        "\" font-size=\"13\" font-weight=\"700\">", nat_to_str(id), "</text>\n",
        lbl_elem
      ])
      elem ++ render_graph_nodes(rest)

def render_graph_svg(
  title: String,
  beta_star_str: String,
  cut_summary: String,
  certified: Bool,
  nodes: List<&2, GraphNodeVis>,
  edges: List<&2, GraphEdgeVis>
) -> String:
  +nodes_p = nodes
  +edges_p = edges
  +bstar_esc = svg_escape(beta_star_str)
  +n_cnt = count_nodes(nodes_p)
  +e_cnt = count_edges(edges_p)
  +c_cnt = count_cut_edges(edges_p)
  +cut_lines = wrap_lines(cut_summary, 36, 46)
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"960\" height=\"540\" viewBox=\"0 0 960 540\">\n",
    "<rect width=\"960\" height=\"540\" rx=\"14\" fill=\"#0b0f17\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"40\" fill=\"#e6edf3\" font-family=\"", font_sans(),
    "\" font-size=\"19\" font-weight=\"700\">", svg_escape(title), "</text>\n",
    render_badge(684, 18, certified, "#1f6feb", "#58a6ff", "EXACT RATIONAL MITOSIS"),
    # Left panel: graph topology with A/B cut coloring & crimson dashed cut edges
    "<rect x=\"28\" y=\"68\" width=\"466\" height=\"444\" rx=\"12\" fill=\"#111827\" stroke=\"#263244\" stroke-width=\"1.5\"/>\n",
    "<text x=\"46\" y=\"94\" fill=\"#93c5fd\" font-family=\"", font_mono(),
    "\" font-size=\"12\" font-weight=\"700\">CRITICAL MITOSIS CUT</text>\n",
    # Legend pills
    "<circle cx=\"294\" cy=\"90\" r=\"5\" fill=\"#38bdf8\"/>\n",
    "<text x=\"304\" y=\"94\" fill=\"#cbd5e1\" font-family=\"", font_mono(), "\" font-size=\"11\">A</text>\n",
    "<circle cx=\"334\" cy=\"90\" r=\"5\" fill=\"#a78bfa\"/>\n",
    "<text x=\"344\" y=\"94\" fill=\"#cbd5e1\" font-family=\"", font_mono(), "\" font-size=\"11\">B</text>\n",
    "<line x1=\"372\" y1=\"90\" x2=\"396\" y2=\"90\" stroke=\"#f43f5e\" stroke-width=\"2.6\" stroke-dasharray=\"5,3\"/>\n",
    "<text x=\"403\" y=\"94\" fill=\"#fda4af\" font-family=\"", font_mono(), "\" font-size=\"11\">cut edge</text>\n",
    render_graph_edges(edges_p),
    render_graph_nodes(nodes_p),
    "<text x=\"46\" y=\"498\" fill=\"#64748b\" font-family=\"", font_mono(),
    "\" font-size=\"11\">Nodes: ", u32_to_str(n_cnt),
    "  |  Edges: ", u32_to_str(e_cnt),
    "  |  Cut edges: ", u32_to_str(c_cnt), "</text>\n",
    # Right panel: phase-transition badge & diagram
    "<rect x=\"514\" y=\"68\" width=\"418\" height=\"444\" rx=\"12\" fill=\"#111827\" stroke=\"#263244\" stroke-width=\"1.5\"/>\n",
    "<text x=\"534\" y=\"94\" fill=\"#93c5fd\" font-family=\"", font_mono(),
    "\" font-size=\"12\" font-weight=\"700\">PHASE TRANSITION: COMPOSITE vs β-PRIME</text>\n",
    # Phase-transition threshold badge card
    "<rect x=\"534\" y=\"110\" width=\"378\" height=\"74\" rx=\"10\" fill=\"#0f172a\" stroke=\"#facc15\" stroke-width=\"1.4\"/>\n",
    "<text x=\"552\" y=\"132\" fill=\"#94a3b8\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">EXACT BIRTH THRESHOLD</text>\n",
    "<text x=\"552\" y=\"166\" fill=\"#facc15\" font-family=\"", font_mono(),
    "\" font-size=\"22\" font-weight=\"700\">β* = ", bstar_esc, "</text>\n",
    "<rect x=\"772\" y=\"128\" width=\"124\" height=\"26\" rx=\"13\" fill=\"#422006\" stroke=\"#facc15\" stroke-width=\"1\"/>\n",
    "<text x=\"834\" y=\"145\" text-anchor=\"middle\" fill=\"#fde047\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">PHASE BOUNDARY</text>\n",
    # Schematic phase diagram: Unified vs Mitosis cost crossing at beta*
    "<rect x=\"546\" y=\"204\" width=\"176\" height=\"164\" fill=\"#7f1d1d\" opacity=\"0.22\"/>\n",
    "<rect x=\"722\" y=\"204\" width=\"176\" height=\"164\" fill=\"#14532d\" opacity=\"0.24\"/>\n",
    "<text x=\"634\" y=\"224\" text-anchor=\"middle\" fill=\"#fca5a5\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">COMPOSITE (SPLITS)</text>\n",
    "<text x=\"810\" y=\"224\" text-anchor=\"middle\" fill=\"#86efac\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">β-PRIME (FUSED)</text>\n",
    # Axes
    "<line x1=\"546\" y1=\"368\" x2=\"898\" y2=\"368\" stroke=\"#64748b\" stroke-width=\"1.5\"/>\n",
    "<line x1=\"546\" y1=\"368\" x2=\"546\" y2=\"204\" stroke=\"#64748b\" stroke-width=\"1.5\"/>\n",
    # Unified energy line (constant in beta)
    "<line x1=\"546\" y1=\"274\" x2=\"898\" y2=\"274\" stroke=\"#38bdf8\" stroke-width=\"2.4\"/>\n",
    "<text x=\"892\" y=\"266\" text-anchor=\"end\" fill=\"#38bdf8\" font-family=\"", font_mono(),
    "\" font-size=\"10\">Unified (vA+vB)³</text>\n",
    # Mitosis energy line (linearly increasing in beta, crossing at x=722, y=274)
    "<line x1=\"546\" y1=\"340\" x2=\"898\" y2=\"208\" stroke=\"#f43f5e\" stroke-width=\"2.4\"/>\n",
    "<text x=\"556\" y=\"357\" fill=\"#fb7185\" font-family=\"", font_mono(),
    "\" font-size=\"10\">Mitosis cut E(β)</text>\n",
    # Intersection marker at beta*
    "<line x1=\"722\" y1=\"368\" x2=\"722\" y2=\"274\" stroke=\"#facc15\" stroke-width=\"1.8\" stroke-dasharray=\"4,3\"/>\n",
    "<circle cx=\"722\" cy=\"274\" r=\"6\" fill=\"#facc15\" stroke=\"#0b0f17\" stroke-width=\"1.5\"/>\n",
    "<text x=\"722\" y=\"386\" text-anchor=\"middle\" fill=\"#facc15\" font-family=\"", font_mono(),
    "\" font-size=\"11\" font-weight=\"700\">β* = ", bstar_esc, "</text>\n",
    # Critical cut summary card
    "<rect x=\"534\" y=\"404\" width=\"378\" height=\"92\" rx=\"8\" fill=\"#0b1220\" stroke=\"#1e293b\" stroke-width=\"1.2\"/>\n",
    "<text x=\"548\" y=\"424\" fill=\"#93c5fd\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">CRITICAL CUT SUMMARY</text>\n",
    render_text_lines(cut_lines, 548, 444, 16, 2n, "#e2e8f0", 11),
    "<text x=\"548\" y=\"484\" fill=\"#64748b\" font-family=\"", font_mono(),
    "\" font-size=\"10\">β* = 3·vA·vB / ((vA+vB)·wCut)</text>\n",
    "</svg>"
  ])

# ----------------------------------------------------------------------------
# 8. Spatial FTA Obstruction / Confluence Renderer (960x520 Dark Studio)
# ----------------------------------------------------------------------------

def render_confluence_svg(
  graph_name: String,
  beta_str: String,
  branch1_summary: String,
  branch2_summary: String,
  certified: Bool
) -> String:
  +g_esc = svg_escape(graph_name)
  +b_esc = svg_escape(beta_str)
  +b1_lines = wrap_lines(branch1_summary, 42, 50)
  +b2_lines = wrap_lines(branch2_summary, 42, 50)
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"960\" height=\"520\" viewBox=\"0 0 960 520\">\n",
    "<rect width=\"960\" height=\"520\" rx=\"14\" fill=\"#0b0f17\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"40\" fill=\"#e6edf3\" font-family=\"", font_sans(),
    "\" font-size=\"18\" font-weight=\"700\">Spatial FTA Obstruction — ",
    g_esc, " at β = ", b_esc, "</text>\n",
    render_badge(684, 18, certified, "#d97706", "#fbbf24", "CONFLUENCE COUNTEREXAMPLE"),
    # Root graph pill at top center
    "<rect x=\"255\" y=\"62\" width=\"450\" height=\"54\" rx=\"10\" fill=\"#1e293b\" stroke=\"#facc15\" stroke-width=\"1.6\"/>\n",
    "<text x=\"480\" y=\"84\" text-anchor=\"middle\" fill=\"#f8fafc\" font-family=\"", font_mono(),
    "\" font-size=\"13\" font-weight=\"700\">G = ", g_esc, "   @   β = ", b_esc, "</text>\n",
    "<text x=\"480\" y=\"103\" text-anchor=\"middle\" fill=\"#fbbf24\" font-family=\"", font_mono(),
    "\" font-size=\"10\">Two strict mitosis derivations yield distinct β-prime multisets</text>\n",
    # Fork connectors from root to Branch 1 & Branch 2
    "<path d=\"M 410 116 C 350 132, 270 132, 236 154\" fill=\"none\" stroke=\"#38bdf8\" stroke-width=\"2\"/>\n",
    "<path d=\"M 550 116 C 610 132, 690 132, 724 154\" fill=\"none\" stroke=\"#f43f5e\" stroke-width=\"2\"/>\n",
    # Branch 1 card (Left — Sky)
    "<rect x=\"28\" y=\"154\" width=\"416\" height=\"326\" rx=\"12\" fill=\"#111827\" stroke=\"#38bdf8\" stroke-width=\"1.6\"/>\n",
    "<text x=\"48\" y=\"182\" fill=\"#38bdf8\" font-family=\"", font_mono(),
    "\" font-size=\"13\" font-weight=\"700\">BRANCH 1  →  β-PRIME MULTISET</text>\n",
    # Schematic split tree for Branch 1
    "<rect x=\"156\" y=\"198\" width=\"160\" height=\"34\" rx=\"8\" fill=\"#1e293b\" stroke=\"#38bdf8\" stroke-width=\"1.4\"/>\n",
    "<text x=\"236\" y=\"219\" text-anchor=\"middle\" fill=\"#e2e8f0\" font-family=\"", font_mono(),
    "\" font-size=\"11\" font-weight=\"700\">Strict Cut Path 1</text>\n",
    "<line x1=\"204\" y1=\"232\" x2=\"136\" y2=\"268\" stroke=\"#38bdf8\" stroke-width=\"1.6\"/>\n",
    "<line x1=\"268\" y1=\"232\" x2=\"336\" y2=\"268\" stroke=\"#38bdf8\" stroke-width=\"1.6\"/>\n",
    "<rect x=\"64\" y=\"268\" width=\"144\" height=\"36\" rx=\"8\" fill=\"#14532d\" stroke=\"#22c55e\" stroke-width=\"1.5\"/>\n",
    "<text x=\"136\" y=\"290\" text-anchor=\"middle\" fill=\"#dcfce7\" font-family=\"", font_mono(),
    "\" font-size=\"11\" font-weight=\"700\">β-PRIME FACTOR 1A</text>\n",
    "<rect x=\"264\" y=\"268\" width=\"144\" height=\"36\" rx=\"8\" fill=\"#14532d\" stroke=\"#22c55e\" stroke-width=\"1.5\"/>\n",
    "<text x=\"336\" y=\"290\" text-anchor=\"middle\" fill=\"#dcfce7\" font-family=\"", font_mono(),
    "\" font-size=\"11\" font-weight=\"700\">β-PRIME FACTOR 1B</text>\n",
    # Branch 1 summary box
    "<rect x=\"48\" y=\"322\" width=\"376\" height=\"138\" rx=\"8\" fill=\"#0b1220\" stroke=\"#1e293b\" stroke-width=\"1.2\"/>\n",
    "<text x=\"62\" y=\"342\" fill=\"#7dd3fc\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">BRANCH 1 DERIVATION &amp; MULTISET</text>\n",
    render_text_lines(b1_lines, 62, 362, 17, 5n, "#e2e8f0", 11),
    # Central non-equality obstruction emblem
    "<circle cx=\"480\" cy=\"312\" r=\"24\" fill=\"#450a0a\" stroke=\"#f43f5e\" stroke-width=\"2\"/>\n",
    "<text x=\"480\" y=\"320\" text-anchor=\"middle\" fill=\"#fca5a5\" font-family=\"", font_mono(),
    "\" font-size=\"24\" font-weight=\"700\">≠</text>\n",
    "<text x=\"480\" y=\"354\" text-anchor=\"middle\" fill=\"#f87171\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">FTA FAILS</text>\n",
    # Branch 2 card (Right — Crimson)
    "<rect x=\"516\" y=\"154\" width=\"416\" height=\"326\" rx=\"12\" fill=\"#111827\" stroke=\"#f43f5e\" stroke-width=\"1.6\"/>\n",
    "<text x=\"536\" y=\"182\" fill=\"#fb7185\" font-family=\"", font_mono(),
    "\" font-size=\"13\" font-weight=\"700\">BRANCH 2  →  β-PRIME MULTISET</text>\n",
    # Schematic split tree for Branch 2
    "<rect x=\"644\" y=\"198\" width=\"160\" height=\"34\" rx=\"8\" fill=\"#1e293b\" stroke=\"#f43f5e\" stroke-width=\"1.4\"/>\n",
    "<text x=\"724\" y=\"219\" text-anchor=\"middle\" fill=\"#e2e8f0\" font-family=\"", font_mono(),
    "\" font-size=\"11\" font-weight=\"700\">Strict Cut Path 2</text>\n",
    "<line x1=\"688\" y1=\"232\" x2=\"610\" y2=\"268\" stroke=\"#f43f5e\" stroke-width=\"1.6\"/>\n",
    "<line x1=\"724\" y1=\"232\" x2=\"724\" y2=\"268\" stroke=\"#f43f5e\" stroke-width=\"1.6\"/>\n",
    "<line x1=\"760\" y1=\"232\" x2=\"838\" y2=\"268\" stroke=\"#f43f5e\" stroke-width=\"1.6\"/>\n",
    "<rect x=\"554\" y=\"268\" width=\"110\" height=\"36\" rx=\"8\" fill=\"#14532d\" stroke=\"#22c55e\" stroke-width=\"1.5\"/>\n",
    "<text x=\"609\" y=\"290\" text-anchor=\"middle\" fill=\"#dcfce7\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">β-PRIME 2A</text>\n",
    "<rect x=\"672\" y=\"268\" width=\"104\" height=\"36\" rx=\"8\" fill=\"#14532d\" stroke=\"#22c55e\" stroke-width=\"1.5\"/>\n",
    "<text x=\"724\" y=\"290\" text-anchor=\"middle\" fill=\"#dcfce7\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">β-PRIME 2B</text>\n",
    "<rect x=\"784\" y=\"268\" width=\"110\" height=\"36\" rx=\"8\" fill=\"#14532d\" stroke=\"#22c55e\" stroke-width=\"1.5\"/>\n",
    "<text x=\"839\" y=\"290\" text-anchor=\"middle\" fill=\"#dcfce7\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">β-PRIME 2C</text>\n",
    # Branch 2 summary box
    "<rect x=\"536\" y=\"322\" width=\"376\" height=\"138\" rx=\"8\" fill=\"#0b1220\" stroke=\"#1e293b\" stroke-width=\"1.2\"/>\n",
    "<text x=\"550\" y=\"342\" fill=\"#fda4af\" font-family=\"", font_mono(),
    "\" font-size=\"10\" font-weight=\"700\">BRANCH 2 DERIVATION &amp; MULTISET</text>\n",
    render_text_lines(b2_lines, 550, 362, 17, 5n, "#e2e8f0", 11),
    # Footer
    "<text x=\"480\" y=\"504\" text-anchor=\"middle\" fill=\"#64748b\" font-family=\"", font_mono(),
    "\" font-size=\"11\">Non-confluent cubic mitosis at β = ", b_esc,
    "  |  Pure Zero-Axiom Bend 2 Frame</text>\n",
    "</svg>"
  ])

# ----------------------------------------------------------------------------
# 9. Phone-Friendly Dark-Studio Interactive HTML Wrapper
# ----------------------------------------------------------------------------

def render_interactive_html(
  title: String,
  svg: String,
  state_json: String,
  actions_html: String
) -> String:
  +t_esc = svg_escape(title)
  String.concat([
    "<!DOCTYPE html>\n",
    "<html lang=\"en\">\n",
    "<head>\n",
    "<meta charset=\"utf-8\">\n",
    "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1, viewport-fit=cover\">\n",
    "<title>", t_esc, "</title>\n",
    "<style>\n",
    "  :root { color-scheme: dark; --bg: #060910; --panel: #0b0f17; --card: #111827; --border: #263244; --text: #e6edf3; --muted: #94a3b8; --accent: #38bdf8; --green: #238636; }\n",
    "  * { box-sizing: border-box; }\n",
    "  body { margin: 0; background: var(--bg); color: var(--text); font-family: ", font_sans(), "; -webkit-font-smoothing: antialiased; }\n",
    "  .wrap { max-width: 1020px; margin: 0 auto; padding: 14px 14px 36px; display: flex; flex-direction: column; gap: 14px; }\n",
    "  header { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px; padding: 12px 16px; background: var(--panel); border: 1px solid var(--border); border-radius: 14px; }\n",
    "  header h1 { margin: 0; font-size: clamp(16px, 4.2vw, 21px); font-weight: 700; letter-spacing: -0.01em; }\n",
    "  .pill { font-family: ", font_mono(), "; font-size: 11px; font-weight: 700; padding: 5px 11px; border-radius: 999px; background: rgba(35, 134, 54, 0.22); border: 1px solid var(--green); color: #86efac; }\n",
    "  .frame-card { background: var(--panel); border: 1px solid var(--border); border-radius: 14px; padding: 10px; overflow: hidden; box-shadow: 0 12px 32px rgba(0, 0, 0, 0.45); }\n",
    "  .frame-card svg { width: 100%; height: auto; display: block; border-radius: 10px; }\n",
    "  .actions-card { background: var(--panel); border: 1px solid var(--border); border-radius: 14px; padding: 14px; display: flex; flex-wrap: wrap; gap: 10px; align-items: center; }\n",
    "  .actions-card a, .actions-card button { display: inline-flex; align-items: center; justify-content: center; min-height: 44px; padding: 10px 16px; border-radius: 10px; border: 1px solid var(--border); background: var(--card); color: var(--text); text-decoration: none; font-family: ", font_mono(), "; font-size: 13px; font-weight: 600; cursor: pointer; transition: border-color 0.15s, background 0.15s; }\n",
    "  .actions-card a:hover, .actions-card button:hover { border-color: var(--accent); background: #162033; }\n",
    "  .actions-card form { display: inline-flex; flex-wrap: wrap; gap: 8px; align-items: center; }\n",
    "  .actions-card input, .actions-card select { min-height: 44px; padding: 8px 12px; border-radius: 10px; border: 1px solid var(--border); background: #060910; color: var(--text); font-family: ", font_mono(), "; font-size: 13px; }\n",
    "  details.state-card { background: var(--panel); border: 1px solid var(--border); border-radius: 14px; padding: 12px 16px; }\n",
    "  details.state-card summary { cursor: pointer; font-family: ", font_mono(), "; font-size: 12px; font-weight: 700; color: var(--accent); list-style: none; }\n",
    "  details.state-card pre { margin: 12px 0 0; padding: 12px; background: #060910; border: 1px solid #1e293b; border-radius: 10px; overflow-x: auto; font-family: ", font_mono(), "; font-size: 12px; line-height: 1.5; color: #cbd5e1; }\n",
    "  footer { text-align: center; font-family: ", font_mono(), "; font-size: 11px; color: var(--muted); padding-top: 4px; }\n",
    "</style>\n",
    "</head>\n",
    "<body>\n",
    "<main class=\"wrap\">\n",
    "  <header>\n",
    "    <h1>", t_esc, "</h1>\n",
    "    <span class=\"pill\">PURE BEND 2 · LIVE</span>\n",
    "  </header>\n",
    "  <section class=\"frame-card\">\n",
    svg, "\n",
    "  </section>\n",
    "  <section class=\"actions-card\">\n",
    actions_html, "\n",
    "  </section>\n",
    "  <details class=\"state-card\">\n",
    "    <summary>EXACT RATIONAL STATE (JSON)</summary>\n",
    "    <pre><code>", svg_escape(state_json), "</code></pre>\n",
    "  </details>\n",
    "  <footer>Theory of N · Pure Zero-Axiom Bend 2 Renderer</footer>\n",
    "</main>\n",
    "</body>\n",
    "</html>\n"
  ])
