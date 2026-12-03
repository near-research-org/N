import Base
import ../kernel/rationals.bend as B

# ============================================================================
# Theory of N (`ToN`) — Pure Zero-Axiom Bend 2 Visual Renderer & PNG Rasterizer
# (`hypertui/visuals.bend`)
#
# Built directly on `Base` and `kernel/rationals.bend` (`B`):
#   100% pure constructive zero-postulate Bend 2 with mandatory structural
#   termination.
#
# Provides:
#   1. RFC 4648 Base64 codec (`base64_encode`, `base64_encode_bytes`) and live
#      macOS PNG rasterization (`svg_to_png_b64`) via `File.*` + `Process.run`
#      (`/bin/mkdir`, `/usr/bin/qlmanage`, `/usr/bin/base64`) -> `IO(Maybe<&2, String>)`.
#   2. XML/SVG escaper (`svg_escape`) and exact arbitrary-precision rational
#      formatter (`u32_to_str`, `nat_to_str`, `pos_to_str`, `bnat_to_str`,
#      `z_to_str`, `q_to_str` with binary-GCD reduction).
#   3. 4 preserved dark-studio physics SVGs (`render_spin_svg`,
#      `render_four_axis_svg`, `render_graph_svg`, `render_confluence_svg`).
#   4. 5 new 960x540 dark-obsidian scientific SVGs (`render_spine_svg`,
#      `render_forcing_svg`, `render_scales_svg`, `render_connections_svg`,
#      `render_sm_plaquette_svg`).
#   5. Modernized dark-studio HTML wrapper (`render_interactive_html`) with
#      8-route active nav bar, SVG stage, markdown/pre block, and forms.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Core Control-Flow, Arithmetic & Collection Utilities
# ----------------------------------------------------------------------------

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}: t(Unit{})
    case False{}: e(Unit{})

def u32_min(+a: U32, +b: U32) -> U32:
  if_b(U32, U32.is_lt(a, b), _ => a, _ => b)

def u32_sub_clamp(+a: U32, +b: U32) -> U32:
  if_b(U32, U32.is_ge(a, b), _ => U32.sub(a, b), _ => 0)

def u32_sub_floor(+a: U32, +b: U32, +lo: U32) -> U32:
  U32.max(u32_sub_clamp(a, b), lo)

def u32_ratio_px(+num: U32, +den: U32, +max_px: U32) -> U32:
  if_b(U32, U32.is_zero(den), _ => 0, _ =>
  if_b(U32, U32.is_ge(num, den), _ => max_px, _ =>
  if_b(U32, U32.is_ge(den, 1000000),
    _ => U32.div(U32.mul(U32.div(num, 1000), max_px), U32.max(U32.div(den, 1000), 1)),
    _ => U32.div(U32.mul(num, max_px), den))))

def str_len_go(s: String, +acc: U32) -> U32:
  match s:
    case SNil{}: acc
    case SCon{_, t}: str_len_go(t, U32.add(acc, 1))

def str_len_u32(s: String) -> U32: str_len_go(s, 0)

def list_rev_go(-A: Data, xs: List<&2, A>, acc: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}: acc
    case Con{h, t}: list_rev_go(A, t, Con{h, acc})

def list_rev(-A: Data, xs: List<&2, A>) -> List<&2, A>: list_rev_go(A, xs, Nil{})

# ----------------------------------------------------------------------------
# 2. Pure Bend 2 UTF-8 + RFC 4648 Base64 Codec & Live PNG Rasterizer
# ----------------------------------------------------------------------------

def utf8_push_code(+c: U32, +rest: List<&2, U32>) -> List<&2, U32>:
  if_b(List<&2, U32>, U32.is_lt(c, 128), _ => Con{c, rest}, _ =>
  if_b(List<&2, U32>, U32.is_lt(c, 2048),
    _ => Con{U32.or(192, U32.and(U32.shrn(c, 6n), 31)), Con{U32.or(128, U32.and(c, 63)), rest}},
    _ => if_b(List<&2, U32>, U32.is_lt(c, 65536),
      _ => Con{U32.or(224, U32.and(U32.shrn(c, 12n), 15)), Con{U32.or(128, U32.and(U32.shrn(c, 6n), 63)), Con{U32.or(128, U32.and(c, 63)), rest}}},
      _ => Con{U32.or(240, U32.and(U32.shrn(c, 18n), 7)), Con{U32.or(128, U32.and(U32.shrn(c, 12n), 63)), Con{U32.or(128, U32.and(U32.shrn(c, 6n), 63)), Con{U32.or(128, U32.and(c, 63)), rest}}}})))

def string_to_utf8_bytes(s: String) -> List<&2, U32>:
  match s:
    case SNil{}: Nil{}
    case SCon{c, t}: utf8_push_code(Char.to_u32(c), string_to_utf8_bytes(t))

def b64_char(+idx: U32) -> Char:
  if_b(Char, U32.is_lt(idx, 26), _ => Chr{U32.add(65, idx)}, _ =>
  if_b(Char, U32.is_lt(idx, 52), _ => Chr{U32.add(71, idx)}, _ =>
  if_b(Char, U32.is_lt(idx, 62), _ => Chr{U32.sub(idx, 4)}, _ =>
  if_b(Char, U32.is_eq(idx, 62), _ => Chr{43}, _ => Chr{47}))))

def base64_encode_bytes(bs: List<&2, U32>) -> String:
  match bs:
    case Nil{}: SNil{}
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

def base64_encode(s: String) -> String: base64_encode_bytes(string_to_utf8_bytes(s))

def is_safe_tag_code(+c: U32) -> Bool:
  Bool.or(Bool.and(U32.is_ge(c, 48), U32.is_lt(c, 58)),
  Bool.or(Bool.and(U32.is_ge(c, 65), U32.is_lt(c, 91)),
  Bool.or(Bool.and(U32.is_ge(c, 97), U32.is_lt(c, 123)),
  Bool.or(U32.is_eq(c, 45), U32.is_eq(c, 95)))))

def sanitize_tag_go(s: String, acc: String) -> String:
  match s:
    case SNil{}: String.reverse(acc)
    case SCon{+c, rest}:
      +ch = if_b(Char, is_safe_tag_code(Char.to_u32(c)), _ => c, _ => '_')
      sanitize_tag_go(rest, SCon{ch, acc})

def sanitize_tag(s: String) -> String:
  +clean = sanitize_tag_go(s, SNil{})
  if_b(String, String.is_empty(clean), _ => "frame", _ => clean)

def strip_newlines_go(s: String, +acc: String) -> String:
  match s:
    case SNil{}: String.reverse(acc)
    case SCon{+c, +rest}:
      +code = Char.to_u32(c)
      if_b(String, Bool.or(U32.is_eq(code, 10), U32.is_eq(code, 13)),
        _ => strip_newlines_go(rest, acc),
        _ => strip_newlines_go(rest, SCon{c, acc}))

def strip_newlines(s: String) -> String: strip_newlines_go(s, SNil{})

def png_tmp_dir() -> String: "/tmp/ton-hypertui-img"

def png_close_after_write(pair: File & Result<&1, &1, U32 & String, Unit>) -> IO(Bool):
  (f, res) = pair
  match res:
    case Done{_}: IO.bind(Unit, Bool, File.close(f), _ => IO.pure(Bool, True{}))
    case Fail{_}: IO.bind(Unit, Bool, File.close(f), _ => IO.pure(Bool, False{}))

def png_on_open_write(+svg: String, res: Result<&1, &1, U32 & String, File>) -> IO(Bool):
  match res:
    case Fail{_}: IO.pure(Bool, False{})
    case Done{f}: IO.bind(File & Result<&1, &1, U32 & String, Unit>, Bool, File.write(f, svg), png_close_after_write)

def png_write_svg(+path: String, +svg: String) -> IO(Bool):
  IO.bind(Result<&1, &1, U32 & String, File>, Bool, File.open(path, "w"), r => png_on_open_write(svg, r))

def png_on_b64_done(res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(Maybe<&2, String>):
  match res:
    case Fail{_}: IO.pure(Maybe<&2, String>, None{})
    case Done{(+code, (+out_s, _))}:
      if_b(IO(Maybe<&2, String>), U32.is_eq(code, 0),
        _ =>
          +clean = strip_newlines(out_s)
          if_b(IO(Maybe<&2, String>), String.is_empty(clean),
            _ => IO.pure(Maybe<&2, String>, None{}),
            _ => IO.pure(Maybe<&2, String>, Some{clean})),
        _ => IO.pure(Maybe<&2, String>, None{}))

def png_on_ql_done(+png_path: String, res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(Maybe<&2, String>):
  match res:
    case Fail{_}: IO.pure(Maybe<&2, String>, None{})
    case Done{(+code, (_, _))}:
      if_b(IO(Maybe<&2, String>), U32.is_eq(code, 0),
        _ => IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, Maybe<&2, String>,
          Process.run("/usr/bin/base64", Con{"-i", Con{png_path, Nil{}}}, "", 4000000, 5000), png_on_b64_done),
        _ => IO.pure(Maybe<&2, String>, None{}))

def png_on_write_done(+dir: String, +svg_path: String, ok: Bool) -> IO(Maybe<&2, String>):
  if_b(IO(Maybe<&2, String>), ok,
    _ => IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, Maybe<&2, String>,
      Process.run("/usr/bin/qlmanage", Con{"-t", Con{"-s", Con{"960", Con{"-o", Con{dir, Con{svg_path, Nil{}}}}}}}, "", 65536, 10000),
      r => png_on_ql_done(svg_path ++ ".png", r)),
    _ => IO.pure(Maybe<&2, String>, None{}))

def png_on_mkdir_done(+dir: String, +svg_path: String, +svg: String, res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(Maybe<&2, String>):
  match res:
    case Fail{_}: IO.pure(Maybe<&2, String>, None{})
    case Done{(+code, (_, _))}:
      if_b(IO(Maybe<&2, String>), U32.is_eq(code, 0),
        _ => IO.bind(Bool, Maybe<&2, String>, png_write_svg(svg_path, svg), ok => png_on_write_done(dir, svg_path, ok)),
        _ => IO.pure(Maybe<&2, String>, None{}))

def svg_to_png_b64(+tag: String, +svg: String) -> IO(Maybe<&2, String>):
  +dir = png_tmp_dir()
  +svg_path = dir ++ "/" ++ sanitize_tag(tag) ++ ".svg"
  IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, Maybe<&2, String>,
    Process.run("/bin/mkdir", Con{"-p", Con{dir, Nil{}}}, "", 1024, 5000),
    r => png_on_mkdir_done(dir, svg_path, svg, r))

# ----------------------------------------------------------------------------
# 3. XML/SVG Escaping & Exact Arbitrary-Precision Rational Formatting
# ----------------------------------------------------------------------------

def svg_escape_char(+c: Char, +rest: String) -> String:
  +code = Char.to_u32(c)
  if_b(String, U32.is_eq(code, 38), _ => "&amp;" ++ rest, _ =>
  if_b(String, U32.is_eq(code, 60), _ => "&lt;" ++ rest, _ =>
  if_b(String, U32.is_eq(code, 62), _ => "&gt;" ++ rest, _ =>
  if_b(String, U32.is_eq(code, 34), _ => "&quot;" ++ rest, _ =>
  if_b(String, U32.is_eq(code, 39), _ => "&#39;" ++ rest, _ => SCon{c, rest})))))

def svg_escape(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{c, t}: svg_escape_char(c, svg_escape(t))

def u32_to_str(n: U32) -> String: U32.show(n)
def nat_to_str(n: Nat) -> String: Nat.show(n)

def dec_double_add(ds: List<&2, U32>, +carry: U32) -> List<&2, U32>:
  match ds:
    case Nil{}: if_b(List<&2, U32>, U32.is_zero(carry), _ => Nil{}, _ => Con{carry, Nil{}})
    case Con{+d, +rest}:
      +s = U32.add(U32.add(d, d), carry)
      if_b(List<&2, U32>, U32.is_ge(s, 10), _ => Con{U32.sub(s, 10), dec_double_add(rest, 1)}, _ => Con{s, dec_double_add(rest, 0)})

def pos_to_dec(p: B.Pos) -> List<&2, U32>:
  match p:
    case B.P1{}: Con{1, Nil{}}
    case B.P0{q}: dec_double_add(pos_to_dec(q), 0)
    case B.PI{q}: dec_double_add(pos_to_dec(q), 1)

def dec_to_str(ds: List<&2, U32>, acc: String) -> String:
  match ds:
    case Nil{}: acc
    case Con{d, rest}: dec_to_str(rest, SCon{Chr{U32.add(48, d)}, acc})

def pos_to_str(p: B.Pos) -> String: dec_to_str(pos_to_dec(p), SNil{})

def bnat_to_str(k: B.BNat) -> String:
  match k:
    case B.BZ{}: "0"
    case B.BP{p}: pos_to_str(p)

def pos_bitlen(p: B.Pos) -> Nat:
  match p:
    case B.P1{}: 1n
    case B.P0{q}: 1n+pos_bitlen(q)
    case B.PI{q}: 1n+pos_bitlen(q)

def bnat_double(k: B.BNat) -> B.BNat:
  match k:
    case B.BZ{}: B.BZ{}
    case B.BP{p}: B.BP{B.P0{p}}

def bnat_double_inc(k: B.BNat) -> B.BNat:
  match k:
    case B.BZ{}: B.BP{B.P1{}}
    case B.BP{p}: B.BP{B.PI{p}}

def pos_pred_bnat(p: B.Pos) -> B.BNat:
  match p:
    case B.P1{}: B.BZ{}
    case B.P0{q}: B.BP{B.Pos.pred_double(q)}
    case B.PI{q}: B.BP{B.P0{q}}

def bnat_pred(k: B.BNat) -> B.BNat:
  match k:
    case B.BZ{}: B.BZ{}
    case B.BP{p}: pos_pred_bnat(p)

def pos_sub(a: B.Pos, b: B.Pos) -> B.BNat:
  match a b:
    case B.P1{} _: B.BZ{}
    case B.P0{p} B.P1{}: B.BP{B.Pos.pred_double(p)}
    case B.PI{p} B.P1{}: B.BP{B.P0{p}}
    case B.P0{p} B.P0{q}: bnat_double(pos_sub(p, q))
    case B.PI{p} B.PI{q}: bnat_double(pos_sub(p, q))
    case B.P0{p} B.PI{q}: bnat_pred(bnat_double(pos_sub(p, q)))
    case B.PI{+p} B.P0{+q}: if_b(B.BNat, Cmp.is_ge(B.Pos.cmp(p, q)), _ => bnat_double_inc(pos_sub(p, q)), _ => B.BZ{})

def bnat_sub(a: B.BNat, b: B.BNat) -> B.BNat:
  match a b:
    case B.BZ{} _: B.BZ{}
    case B.BP{p} B.BZ{}: B.BP{p}
    case B.BP{p} B.BP{q}: pos_sub(p, q)

def bnat_cmp(a: B.BNat, b: B.BNat) -> Cmp:
  match a b:
    case B.BZ{} B.BZ{}: EQ{}
    case B.BZ{} B.BP{_}: LT{}
    case B.BP{_} B.BZ{}: GT{}
    case B.BP{p} B.BP{q}: B.Pos.cmp(p, q)

def bnat_to_pos_or_one(k: B.BNat) -> B.Pos:
  match k:
    case B.BZ{}: B.P1{}
    case B.BP{d}: d

def pos_sub_to_pos(a: B.Pos, b: B.Pos) -> B.Pos: bnat_to_pos_or_one(pos_sub(a, b))

def pos_gcd_step(f: Nat, a: B.Pos, b: B.Pos, c: Cmp) -> B.Pos:
  match f:
    case 0n: B.P1{}
    case 1n+g:
      match a b:
        case B.P1{} _: B.P1{}
        case _ B.P1{}: B.P1{}
        case B.P0{+p} B.P0{+q}: B.P0{pos_gcd_step(g, p, q, B.Pos.cmp(p, q))}
        case B.P0{+p} B.PI{q}:
          +q2 = {B.PI{q} : B.Pos}
          pos_gcd_step(g, p, q2, B.Pos.cmp(p, q2))
        case B.PI{p} B.P0{+q}:
          +p2 = {B.PI{p} : B.Pos}
          pos_gcd_step(g, p2, q, B.Pos.cmp(p2, q))
        case B.PI{+p} B.PI{+q}:
          match c:
            case EQ{}: B.PI{p}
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
      if_b(B.BNat & B.BNat, B.Pos.is_eq(b, B.P1{}), _ => (B.BP{B.P1{}}, B.BZ{}), _ => (B.BZ{}, B.BP{B.P1{}}))
    case B.P0{p}: pos_divmod_bit(b, pos_divmod(p, b), False{})
    case B.PI{p}: pos_divmod_bit(b, pos_divmod(p, b), True{})

def pos_div_fst(qr: B.BNat & B.BNat) -> B.Pos:
  (q, _) = qr
  bnat_to_pos_or_one(q)

def pos_div_exact(a: B.Pos, b: B.Pos) -> B.Pos: pos_div_fst(pos_divmod(a, b))
def bnat_sub_to_pos(a: B.BNat, b: B.BNat) -> B.Pos: bnat_to_pos_or_one(bnat_sub(a, b))

def z_to_str_cmp(c: Cmp, zp: B.BNat, zn: B.BNat) -> String:
  match c:
    case EQ{}: "0"
    case GT{}: pos_to_str(bnat_sub_to_pos(zp, zn))
    case LT{}: "-" ++ pos_to_str(bnat_sub_to_pos(zn, zp))

def z_to_str(z: B.Z) -> String:
  B.Z{+zp, +zn} = z
  z_to_str_cmp(bnat_cmp(zp, zn), zp, zn)

def format_reduced_pos_ratio(+num: B.Pos, +den: B.Pos, +neg: Bool) -> String:
  +g = pos_gcd(num, den)
  rn = pos_div_exact(num, g)
  +rd = pos_div_exact(den, g)
  +pfx = if_b(String, neg, _ => "-", _ => "")
  +ns = pos_to_str(rn)
  if_b(String, B.Pos.is_eq(rd, B.P1{}), _ => pfx ++ ns, _ => pfx ++ ns ++ "/" ++ pos_to_str(rd))

def q_to_str_cmp(c: Cmp, zp: B.BNat, zn: B.BNat, den: B.Pos) -> String:
  match c:
    case EQ{}: "0"
    case GT{}: format_reduced_pos_ratio(bnat_sub_to_pos(zp, zn), den, False{})
    case LT{}: format_reduced_pos_ratio(bnat_sub_to_pos(zn, zp), den, True{})

def q_to_str(q: B.Q) -> String:
  B.Q{B.Z{+zp, +zn}, den} = q
  q_to_str_cmp(bnat_cmp(zp, zn), zp, zn, den)

# ----------------------------------------------------------------------------
# 4. Shared Dark-Studio SVG Theme, Primitives & Text Wrapping
# ----------------------------------------------------------------------------

def font_sans() -> String: "SF Pro Display, -apple-system, BlinkMacSystemFont, Helvetica, sans-serif"
def font_mono() -> String: "SF Mono, Menlo, Monaco, Consolas, monospace"

def step_color(idx: U32) -> String:
  +m = U32.mod(idx, 6)
  if_b(String, U32.is_eq(m, 0), _ => "#38bdf8", _ =>
  if_b(String, U32.is_eq(m, 1), _ => "#a78bfa", _ =>
  if_b(String, U32.is_eq(m, 2), _ => "#34d399", _ =>
  if_b(String, U32.is_eq(m, 3), _ => "#fb7185", _ =>
  if_b(String, U32.is_eq(m, 4), _ => "#fbbf24", _ => "#2dd4bf")))))

def layer_color(+layer: String) -> String:
  if_b(String, String.eq(layer, "kernel"), _ => "#38bdf8", _ =>
  if_b(String, String.eq(layer, "stdlib"), _ => "#a78bfa", _ =>
  if_b(String, String.eq(layer, "ToE"), _ => "#34d399", _ =>
  if_b(String, String.eq(layer, "riemann"), _ => "#fbbf24", _ =>
  if_b(String, String.eq(layer, "n"), _ => "#fb7185", _ =>
  if_b(String, String.eq(layer, "hypertui"), _ => "#2dd4bf", _ => "#94a3b8"))))))

def render_badge(+x: U32, +y: U32, +certified: Bool, +uncert_fill: String, +uncert_stroke: String, +uncert_label: String) -> String:
  +fill = if_b(String, certified, _ => "#065f46", _ => uncert_fill)
  +stroke = if_b(String, certified, _ => "#34d399", _ => uncert_stroke)
  +label = if_b(String, certified, _ => "ZERO-AXIOM BEND 2 CERTIFIED", _ => uncert_label)
  String.concat([
    "<rect x=\"", u32_to_str(x), "\" y=\"", u32_to_str(y), "\" width=\"248\" height=\"30\" rx=\"15\" fill=\"", fill, "\" stroke=\"", stroke, "\" stroke-width=\"1.2\"/>\n",
    "<text x=\"", u32_to_str(U32.add(x, 124)), "\" y=\"", u32_to_str(U32.add(y, 19)), "\" text-anchor=\"middle\" fill=\"#f8fafc\" font-family=\"", font_mono(), "\" font-size=\"11\" font-weight=\"700\">", svg_escape(label), "</text>\n"
  ])

def svg_card(+x: U32, +y: U32, +w: U32, +h: U32, +rx: U32, +fill: String, +stroke: String) -> String:
  String.concat(["<rect x=\"", u32_to_str(x), "\" y=\"", u32_to_str(y), "\" width=\"", u32_to_str(w), "\" height=\"", u32_to_str(h), "\" rx=\"", u32_to_str(rx), "\" fill=\"", fill, "\" stroke=\"", stroke, "\" stroke-width=\"1.4\"/>\n"])

def svg_pill(+x: U32, +y: U32, +w: U32, +h: U32, +fill: String, +stroke: String, +fg: String, +txt: String) -> String:
  String.concat([
    "<rect x=\"", u32_to_str(x), "\" y=\"", u32_to_str(y), "\" width=\"", u32_to_str(w), "\" height=\"", u32_to_str(h), "\" rx=\"", u32_to_str(U32.div(h, 2)), "\" fill=\"", fill, "\" stroke=\"", stroke, "\" stroke-width=\"1.2\"/>\n",
    "<text x=\"", u32_to_str(U32.add(x, U32.div(w, 2))), "\" y=\"", u32_to_str(U32.add(y, U32.add(U32.div(h, 2), 4))), "\" text-anchor=\"middle\" fill=\"", fg, "\" font-family=\"", font_mono(), "\" font-size=\"10.5\" font-weight=\"700\">", svg_escape(txt), "</text>\n"
  ])

def svg_mtxt(+x: U32, +y: U32, +sz: U32, +fill: String, +bold: Bool, +txt: String) -> String:
  +w = if_b(String, bold, _ => " font-weight=\"700\"", _ => "")
  String.concat(["<text x=\"", u32_to_str(x), "\" y=\"", u32_to_str(y), "\" fill=\"", fill, "\" font-family=\"", font_mono(), "\" font-size=\"", u32_to_str(sz), "\"", w, ">", svg_escape(txt), "</text>\n"])

def svg_ctxt(+x: U32, +y: U32, +sz: U32, +fill: String, +bold: Bool, +txt: String) -> String:
  +w = if_b(String, bold, _ => " font-weight=\"700\"", _ => "")
  String.concat(["<text x=\"", u32_to_str(x), "\" y=\"", u32_to_str(y), "\" text-anchor=\"middle\" fill=\"", fill, "\" font-family=\"", font_mono(), "\" font-size=\"", u32_to_str(sz), "\"", w, ">", svg_escape(txt), "</text>\n"])

def wrap_lines_go(s: String, +col: U32, +soft_lim: U32, +hard_lim: U32, +cur_rev: String, +acc: List<&2, String>) -> List<&2, String>:
  match s:
    case SNil{}: list_rev(String, Con{String.reverse(cur_rev), acc})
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

def render_text_lines(lines: List<&2, String>, +x: U32, +y: U32, +dy: U32, max_lines: Nat, +fill: String, +font_size: U32) -> String:
  match lines max_lines:
    case Nil{} _: SNil{}
    case _ 0n: SNil{}
    case Con{line, rest} 1n+rem:
      svg_mtxt(x, y, font_size, fill, False{}, line) ++ render_text_lines(rest, x, U32.add(y, dy), dy, rem, fill, font_size)

# ----------------------------------------------------------------------------
# 5. Preserved Physics SVGs (Bloch Spin, 4-Axis, Mitosis Graph, Confluence)
# ----------------------------------------------------------------------------

type SpinFrameStep is Data:
  SpinFrameStep{label: String, x_str: String, y_str: String, z_str: String, px: U32, py: U32}

def spin_origin_x() -> U32: 265
def spin_origin_y() -> U32: 290
def spin_sphere_r() -> U32: 175

def spin_steps_len(xs: List<&2, SpinFrameStep>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_, t}: 1n+spin_steps_len(t)

def spin_steps_drop(xs: List<&2, SpinFrameStep>, n: Nat) -> List<&2, SpinFrameStep>:
  match xs n:
    case Nil{} _: Nil{}
    case Con{h, t} 0n: Con{h, t}
    case Con{_, t} 1n+p: spin_steps_drop(t, p)

def render_spin_vectors(steps: List<&2, SpinFrameStep>, +idx: U32) -> String:
  match steps:
    case Nil{}: SNil{}
    case Con{SpinFrameStep{_, _, _, _, +px, +py}, rest}:
      +col = step_color(idx)
      String.concat([
        "<line x1=\"265\" y1=\"290\" x2=\"", u32_to_str(px), "\" y2=\"", u32_to_str(py), "\" stroke=\"", col, "\" stroke-width=\"2.6\" stroke-linecap=\"round\"/>\n",
        "<circle cx=\"", u32_to_str(px), "\" cy=\"", u32_to_str(py), "\" r=\"6\" fill=\"", col, "\" stroke=\"#090d16\" stroke-width=\"1.5\"/>\n",
        svg_mtxt(U32.add(px, 9), u32_sub_floor(py, 6, 84), 12, col, True{}, "s" ++ u32_to_str(idx)),
        render_spin_vectors(rest, U32.add(idx, 1))
      ])

def render_spin_path_from(steps: List<&2, SpinFrameStep>, +x0: U32, +y0: U32) -> String:
  match steps:
    case Nil{}: SNil{}
    case Con{SpinFrameStep{_, _, _, _, +x1, +y1}, rest}:
      String.concat([
        "<line x1=\"", u32_to_str(x0), "\" y1=\"", u32_to_str(y0), "\" x2=\"", u32_to_str(x1), "\" y2=\"", u32_to_str(y1), "\" stroke=\"#e2e8f0\" stroke-width=\"1.6\" stroke-dasharray=\"4,3\" opacity=\"0.85\"/>\n",
        render_spin_path_from(rest, x1, y1)
      ])

def render_spin_path(steps: List<&2, SpinFrameStep>) -> String:
  match steps:
    case Nil{}: SNil{}
    case Con{SpinFrameStep{_, _, _, _, px, py}, rest}: render_spin_path_from(rest, px, py)

def render_spin_hud_rows(steps: List<&2, SpinFrameStep>, +idx: U32, +y: U32) -> String:
  match steps:
    case Nil{}: SNil{}
    case Con{SpinFrameStep{label, x_str, y_str, z_str, _, _}, rest}:
      +col = step_color(idx)
      String.concat([
        "<circle cx=\"542\" cy=\"", u32_to_str(u32_sub_clamp(y, 4)), "\" r=\"4\" fill=\"", col, "\"/>\n",
        svg_mtxt(554, y, 12, col, True{}, "s" ++ u32_to_str(idx) ++ ": " ++ label),
        svg_mtxt(554, U32.add(y, 18), 11, "#cbd5e1", False{}, "bloch = (" ++ x_str ++ ", " ++ y_str ++ ", " ++ z_str ++ ")"),
        "<line x1=\"540\" y1=\"", u32_to_str(U32.add(y, 30)), "\" x2=\"912\" y2=\"", u32_to_str(U32.add(y, 30)), "\" stroke=\"#1e293b\" stroke-width=\"1\"/>\n",
        render_spin_hud_rows(rest, U32.add(idx, 1), U32.add(y, 50))
      ])

def render_spin_svg(title: String, certified: Bool, steps: List<&2, SpinFrameStep>) -> String:
  +steps_p = steps
  +total_n = spin_steps_len(steps_p)
  +skip_n = if_b(Nat, Nat.is_gt(total_n, 7n), _ => Nat.sub(total_n, 7n), _ => 0n)
  +hud_steps = spin_steps_drop(steps_p, skip_n)
  +hud_body = if_b(String, Nat.is_eq(total_n, 0n),
    _ => svg_mtxt(540, 144, 12, "#64748b", False{}, "No spin steps recorded yet."),
    _ => render_spin_hud_rows(hud_steps, U32.from_nat(skip_n), 136))
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 540\">\n",
    "<defs><radialGradient id=\"blochSphere\" cx=\"38%\" cy=\"32%\" r=\"68%\"><stop offset=\"0%\" stop-color=\"#1e293b\"/><stop offset=\"65%\" stop-color=\"#0f172a\"/><stop offset=\"100%\" stop-color=\"#080d17\"/></radialGradient></defs>\n",
    "<rect width=\"960\" height=\"540\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"40\" fill=\"#e6edf3\" font-family=\"", font_sans(), "\" font-size=\"19\" font-weight=\"700\">", svg_escape(title), "</text>\n",
    render_badge(684, 18, certified, "#1f6feb", "#58a6ff", "EXACT RATIONAL SIMULATION"),
    svg_card(28, 68, 474, 444, 12, "#0f172a", "#263244"),
    svg_mtxt(46, 94, 12, "#93c5fd", True{}, "ISOMETRIC BLOCH BALL & A4 TRAJECTORY"),
    "<circle cx=\"265\" cy=\"290\" r=\"175\" fill=\"url(#blochSphere)\" stroke=\"#334155\" stroke-width=\"2\"/>\n",
    "<ellipse cx=\"265\" cy=\"290\" rx=\"175\" ry=\"63\" fill=\"none\" stroke=\"#263244\" stroke-width=\"1.5\" stroke-dasharray=\"5,4\"/>\n",
    "<ellipse cx=\"265\" cy=\"290\" rx=\"148\" ry=\"164\" transform=\"rotate(-14 265 290)\" fill=\"none\" stroke=\"#1e293b\" stroke-width=\"1.2\" stroke-dasharray=\"4,4\"/>\n",
    "<ellipse cx=\"265\" cy=\"290\" rx=\"94\" ry=\"164\" transform=\"rotate(14 265 290)\" fill=\"none\" stroke=\"#1e293b\" stroke-width=\"1.2\" stroke-dasharray=\"4,4\"/>\n",
    "<line x1=\"131\" y1=\"320\" x2=\"431\" y2=\"253\" stroke=\"#64748b\" stroke-width=\"1.2\" opacity=\"0.72\"/>", svg_mtxt(438, 257, 12, "#94a3b8", False{}, "x"),
    "<line x1=\"348\" y1=\"338\" x2=\"161\" y2=\"230\" stroke=\"#64748b\" stroke-width=\"1.2\" opacity=\"0.72\"/>", svg_mtxt(148, 227, 12, "#94a3b8", False{}, "y"),
    "<line x1=\"265\" y1=\"435\" x2=\"265\" y2=\"110\" stroke=\"#64748b\" stroke-width=\"1.2\" opacity=\"0.72\"/>", svg_mtxt(251, 107, 12, "#94a3b8", False{}, "z"),
    render_spin_path(steps_p), render_spin_vectors(steps_p, 0),
    "<circle cx=\"265\" cy=\"290\" r=\"8\" fill=\"none\" stroke=\"#ef4444\" stroke-width=\"1.2\" opacity=\"0.45\"/><circle cx=\"265\" cy=\"290\" r=\"4.5\" fill=\"#ef4444\"/>\n",
    svg_mtxt(276, 305, 11, "#fca5a5", False{}, "0 (heat death)"),
    svg_mtxt(46, 498, 11, "#64748b", False{}, "Pure Bend 2 Bloch projection  |  |v| <= 1"),
    svg_card(520, 68, 412, 444, 12, "#111827", "#263244"),
    svg_mtxt(540, 96, 13, "#93c5fd", True{}, "EXACT RATIONAL COORDINATE HUD"),
    "<line x1=\"540\" y1=\"108\" x2=\"912\" y2=\"108\" stroke=\"#1e293b\" stroke-width=\"1.2\"/>\n",
    hud_body,
    svg_mtxt(540, 498, 11, "#64748b", False{}, "Total states: " ++ nat_to_str(total_n) ++ "  |  Zero floating-point drift"),
    "</svg>"
  ])

type AxisBar is Data:
  AxisBar{label: String, q_str: String, lam_str: String, bar_y: U32, bar_h: U32, positive: Bool}

def render_axis_bars(bars: List<&2, AxisBar>, +idx: U32) -> String:
  match bars:
    case Nil{}: SNil{}
    case Con{AxisBar{label, q_str, lam_str, +bar_y, +bar_h, +positive}, rest}:
      +bx = U32.add(114, U32.mul(idx, 156))
      +cx = U32.add(bx, 57)
      +h = U32.max(bar_h, 3)
      +col = step_color(idx)
      +ty = if_b(U32, positive, _ => u32_sub_floor(bar_y, 10, 108), _ => U32.add(U32.add(bar_y, h), 18))
      String.concat([
        "<rect x=\"", u32_to_str(bx), "\" y=\"", u32_to_str(bar_y), "\" width=\"114\" height=\"", u32_to_str(h), "\" rx=\"6\" fill=\"", col, "\" opacity=\"0.88\"/>\n",
        svg_ctxt(cx, ty, 13, col, True{}, "λ = " ++ lam_str),
        svg_ctxt(cx, 434, 12, "#e2e8f0", True{}, label),
        svg_ctxt(cx, 454, 10, "#94a3b8", False{}, q_str),
        render_axis_bars(rest, U32.add(idx, 1))
      ])

def render_four_axis_svg(q_label: String, certified: Bool, bars: List<&2, AxisBar>) -> String:
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 500\">\n",
    "<rect width=\"960\" height=\"500\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"40\" fill=\"#e6edf3\" font-family=\"", font_sans(), "\" font-size=\"19\" font-weight=\"700\">4D → 1+3 Time-Axis Symmetry Breaking  (q = ", svg_escape(q_label), ")</text>\n",
    render_badge(684, 18, certified, "#1f6feb", "#58a6ff", "EXACT RATIONAL PROBE"),
    "<text x=\"28\" y=\"68\" fill=\"#94a3b8\" font-family=\"", font_sans(), "\" font-size=\"13\">Averaging all 4 cyclic spacetime axes cancels identically to 0 (instant amnesia). Picking ONE time axis preserves memory λ(q).</text>\n",
    svg_card(28, 86, 904, 388, 12, "#111827", "#263244"),
    "<line x1=\"82\" y1=\"136\" x2=\"904\" y2=\"136\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"4,4\"/><text x=\"72\" y=\"140\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"11\">+1</text>\n",
    "<line x1=\"82\" y1=\"216\" x2=\"904\" y2=\"216\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"4,4\"/><text x=\"72\" y=\"220\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"11\">+1/2</text>\n",
    "<line x1=\"82\" y1=\"349\" x2=\"904\" y2=\"349\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"4,4\"/><text x=\"72\" y=\"353\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"11\">-1/3</text>\n",
    "<line x1=\"82\" y1=\"296\" x2=\"904\" y2=\"296\" stroke=\"#475569\" stroke-width=\"2\"/><text x=\"72\" y=\"300\" text-anchor=\"end\" fill=\"#94a3b8\" font-family=\"", font_mono(), "\" font-size=\"12\" font-weight=\"700\">0</text>\n",
    render_axis_bars(bars, 0),
    "<rect x=\"728\" y=\"106\" width=\"134\" height=\"356\" rx=\"10\" fill=\"#7f1d1d\" opacity=\"0.16\" stroke=\"#ef4444\" stroke-width=\"1.2\" stroke-dasharray=\"4,3\"/>\n",
    "<rect x=\"738\" y=\"293\" width=\"114\" height=\"6\" rx=\"3\" fill=\"#ef4444\"/>\n",
    svg_ctxt(795, 278, 15, "#f87171", True{}, "Σ/4 = 0"),
    svg_ctxt(795, 434, 12, "#fca5a5", True{}, "4D O(4) avg"),
    svg_ctxt(795, 454, 10, "#94a3b8", False{}, "total amnesia"),
    "</svg>"
  ])

type GraphNodeVis is Data:
  GraphNodeVis{id: Nat, label: String, px: U32, py: U32, in_a: Bool}

type GraphEdgeVis is Data:
  GraphEdgeVis{x1: U32, y1: U32, x2: U32, y2: U32, weight_str: String, is_cut: Bool}

def count_nodes(xs: List<&2, GraphNodeVis>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{_, t}: U32.add(1, count_nodes(t))

def count_edges(xs: List<&2, GraphEdgeVis>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{_, t}: U32.add(1, count_edges(t))

def count_cut_edges(xs: List<&2, GraphEdgeVis>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{GraphEdgeVis{_, _, _, _, _, is_cut}, t}:
      +r = count_cut_edges(t)
      if_b(U32, is_cut, _ => U32.add(1, r), _ => r)

def render_graph_edges(edges: List<&2, GraphEdgeVis>) -> String:
  match edges:
    case Nil{}: SNil{}
    case Con{GraphEdgeVis{+x1, +y1, +x2, +y2, +w_str, +is_cut}, rest}:
      +col = if_b(String, is_cut, _ => "#f43f5e", _ => "#475569")
      +sw = if_b(String, is_cut, _ => "2.8", _ => "2.0")
      +dash = if_b(String, is_cut, _ => " stroke-dasharray=\"6,4\"", _ => "")
      +show_w = Bool.and(Bool.not(String.is_empty(w_str)), Bool.not(String.eq(w_str, "1")))
      +w_elem = if_b(String, show_w,
        _ => svg_ctxt(U32.div(U32.add(x1, x2), 2), u32_sub_floor(U32.div(U32.add(y1, y2), 2), 6, 98), 11, "#fbbf24", True{}, w_str),
        _ => SNil{})
      String.concat([
        "<line x1=\"", u32_to_str(x1), "\" y1=\"", u32_to_str(y1), "\" x2=\"", u32_to_str(x2), "\" y2=\"", u32_to_str(y2), "\" stroke=\"", col, "\" stroke-width=\"", sw, "\"", dash, "/>\n",
        w_elem, render_graph_edges(rest)
      ])

def render_graph_nodes(nodes: List<&2, GraphNodeVis>) -> String:
  match nodes:
    case Nil{}: SNil{}
    case Con{GraphNodeVis{id, +label, +px, +py, +in_a}, rest}:
      +fill = if_b(String, in_a, _ => "#38bdf8", _ => "#a78bfa")
      +ring = if_b(String, in_a, _ => "#0284c7", _ => "#7c3aed")
      +lbl_elem = if_b(String, String.is_empty(label), _ => SNil{}, _ => svg_ctxt(px, U32.add(py, 34), 10, "#94a3b8", False{}, label))
      String.concat([
        "<circle cx=\"", u32_to_str(px), "\" cy=\"", u32_to_str(py), "\" r=\"21\" fill=\"none\" stroke=\"", ring, "\" stroke-width=\"1.4\" opacity=\"0.55\"/>\n",
        "<circle cx=\"", u32_to_str(px), "\" cy=\"", u32_to_str(py), "\" r=\"18\" fill=\"", fill, "\" stroke=\"#090d16\" stroke-width=\"2.4\"/>\n",
        svg_ctxt(px, U32.add(py, 5), 13, "#090d16", True{}, nat_to_str(id)),
        lbl_elem, render_graph_nodes(rest)
      ])

def render_graph_svg(title: String, beta_star_str: String, cut_summary: String, certified: Bool, nodes: List<&2, GraphNodeVis>, edges: List<&2, GraphEdgeVis>) -> String:
  +nodes_p = nodes
  +edges_p = edges
  +bstar = beta_star_str
  +cut_lines = wrap_lines(cut_summary, 36, 46)
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 540\">\n",
    "<rect width=\"960\" height=\"540\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"40\" fill=\"#e6edf3\" font-family=\"", font_sans(), "\" font-size=\"19\" font-weight=\"700\">", svg_escape(title), "</text>\n",
    render_badge(684, 18, certified, "#1f6feb", "#58a6ff", "EXACT RATIONAL MITOSIS"),
    svg_card(28, 68, 466, 444, 12, "#111827", "#263244"),
    svg_mtxt(46, 94, 12, "#93c5fd", True{}, "CRITICAL MITOSIS CUT"),
    "<circle cx=\"294\" cy=\"90\" r=\"5\" fill=\"#38bdf8\"/>", svg_mtxt(304, 94, 11, "#cbd5e1", False{}, "A"),
    "<circle cx=\"334\" cy=\"90\" r=\"5\" fill=\"#a78bfa\"/>", svg_mtxt(344, 94, 11, "#cbd5e1", False{}, "B"),
    "<line x1=\"372\" y1=\"90\" x2=\"396\" y2=\"90\" stroke=\"#f43f5e\" stroke-width=\"2.6\" stroke-dasharray=\"5,3\"/>", svg_mtxt(403, 94, 11, "#fda4af", False{}, "cut edge"),
    render_graph_edges(edges_p), render_graph_nodes(nodes_p),
    svg_mtxt(46, 498, 11, "#64748b", False{}, "Nodes: " ++ u32_to_str(count_nodes(nodes_p)) ++ "  |  Edges: " ++ u32_to_str(count_edges(edges_p)) ++ "  |  Cut edges: " ++ u32_to_str(count_cut_edges(edges_p))),
    svg_card(514, 68, 418, 444, 12, "#111827", "#263244"),
    svg_mtxt(534, 94, 12, "#93c5fd", True{}, "PHASE TRANSITION: COMPOSITE vs β-PRIME"),
    svg_card(534, 110, 378, 74, 10, "#0f172a", "#fbbf24"),
    svg_mtxt(552, 132, 10, "#94a3b8", True{}, "EXACT BIRTH THRESHOLD"),
    svg_mtxt(552, 166, 22, "#fbbf24", True{}, "β* = " ++ bstar),
    svg_pill(772, 128, 124, 26, "#422006", "#fbbf24", "#fde047", "PHASE BOUNDARY"),
    "<rect x=\"546\" y=\"204\" width=\"176\" height=\"164\" fill=\"#7f1d1d\" opacity=\"0.22\"/><rect x=\"722\" y=\"204\" width=\"176\" height=\"164\" fill=\"#14532d\" opacity=\"0.24\"/>\n",
    svg_ctxt(634, 224, 10, "#fca5a5", True{}, "COMPOSITE (SPLITS)"),
    svg_ctxt(810, 224, 10, "#86efac", True{}, "β-PRIME (FUSED)"),
    "<line x1=\"546\" y1=\"368\" x2=\"898\" y2=\"368\" stroke=\"#64748b\" stroke-width=\"1.5\"/><line x1=\"546\" y1=\"368\" x2=\"546\" y2=\"204\" stroke=\"#64748b\" stroke-width=\"1.5\"/>\n",
    "<line x1=\"546\" y1=\"274\" x2=\"898\" y2=\"274\" stroke=\"#38bdf8\" stroke-width=\"2.4\"/><text x=\"892\" y=\"266\" text-anchor=\"end\" fill=\"#38bdf8\" font-family=\"", font_mono(), "\" font-size=\"10\">Unified (vA+vB)³</text>\n",
    "<line x1=\"546\" y1=\"340\" x2=\"898\" y2=\"208\" stroke=\"#f43f5e\" stroke-width=\"2.4\"/>", svg_mtxt(556, 357, 10, "#fb7185", False{}, "Mitosis cut E(β)"),
    "<line x1=\"722\" y1=\"368\" x2=\"722\" y2=\"274\" stroke=\"#fbbf24\" stroke-width=\"1.8\" stroke-dasharray=\"4,3\"/><circle cx=\"722\" cy=\"274\" r=\"6\" fill=\"#fbbf24\" stroke=\"#090d16\" stroke-width=\"1.5\"/>\n",
    svg_ctxt(722, 386, 11, "#fbbf24", True{}, "β* = " ++ bstar),
    svg_card(534, 404, 378, 92, 8, "#0b1220", "#1e293b"),
    svg_mtxt(548, 424, 10, "#93c5fd", True{}, "CRITICAL CUT SUMMARY"),
    render_text_lines(cut_lines, 548, 444, 16, 2n, "#e2e8f0", 11),
    svg_mtxt(548, 484, 10, "#64748b", False{}, "β* = 3·vA·vB / ((vA+vB)·wCut)"),
    "</svg>"
  ])

def render_confluence_svg(graph_name: String, beta_str: String, branch1_summary: String, branch2_summary: String, certified: Bool) -> String:
  +gn = graph_name
  +bs = beta_str
  +b1_lines = wrap_lines(branch1_summary, 42, 50)
  +b2_lines = wrap_lines(branch2_summary, 42, 50)
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 520\">\n",
    "<rect width=\"960\" height=\"520\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"40\" fill=\"#e6edf3\" font-family=\"", font_sans(), "\" font-size=\"18\" font-weight=\"700\">Spatial FTA Obstruction — ", svg_escape(gn), " at β = ", svg_escape(bs), "</text>\n",
    render_badge(684, 18, certified, "#d97706", "#fbbf24", "CONFLUENCE COUNTEREXAMPLE"),
    svg_card(255, 62, 450, 54, 10, "#1e293b", "#fbbf24"),
    svg_ctxt(480, 84, 13, "#f8fafc", True{}, "G = " ++ gn ++ "   @   β = " ++ bs),
    svg_ctxt(480, 103, 10, "#fbbf24", False{}, "Two strict mitosis derivations yield distinct β-prime multisets"),
    "<path d=\"M 410 116 C 350 132, 270 132, 236 154\" fill=\"none\" stroke=\"#38bdf8\" stroke-width=\"2\"/><path d=\"M 550 116 C 610 132, 690 132, 724 154\" fill=\"none\" stroke=\"#f43f5e\" stroke-width=\"2\"/>\n",
    svg_card(28, 154, 416, 326, 12, "#111827", "#38bdf8"),
    svg_mtxt(48, 182, 13, "#38bdf8", True{}, "BRANCH 1  →  β-PRIME MULTISET"),
    svg_card(156, 198, 160, 34, 8, "#1e293b", "#38bdf8"), svg_ctxt(236, 219, 11, "#e2e8f0", True{}, "Strict Cut Path 1"),
    "<line x1=\"204\" y1=\"232\" x2=\"136\" y2=\"268\" stroke=\"#38bdf8\" stroke-width=\"1.6\"/><line x1=\"268\" y1=\"232\" x2=\"336\" y2=\"268\" stroke=\"#38bdf8\" stroke-width=\"1.6\"/>\n",
    svg_card(64, 268, 144, 36, 8, "#14532d", "#34d399"), svg_ctxt(136, 290, 11, "#dcfce7", True{}, "β-PRIME FACTOR 1A"),
    svg_card(264, 268, 144, 36, 8, "#14532d", "#34d399"), svg_ctxt(336, 290, 11, "#dcfce7", True{}, "β-PRIME FACTOR 1B"),
    svg_card(48, 322, 376, 138, 8, "#0b1220", "#1e293b"), svg_mtxt(62, 342, 10, "#7dd3fc", True{}, "BRANCH 1 DERIVATION & MULTISET"),
    render_text_lines(b1_lines, 62, 362, 17, 5n, "#e2e8f0", 11),
    "<circle cx=\"480\" cy=\"312\" r=\"24\" fill=\"#450a0a\" stroke=\"#f43f5e\" stroke-width=\"2\"/>", svg_ctxt(480, 320, 24, "#fca5a5", True{}, "≠"), svg_ctxt(480, 354, 10, "#f87171", True{}, "FTA FAILS"),
    svg_card(516, 154, 416, 326, 12, "#111827", "#f43f5e"),
    svg_mtxt(536, 182, 13, "#fb7185", True{}, "BRANCH 2  →  β-PRIME MULTISET"),
    svg_card(644, 198, 160, 34, 8, "#1e293b", "#f43f5e"), svg_ctxt(724, 219, 11, "#e2e8f0", True{}, "Strict Cut Path 2"),
    "<line x1=\"688\" y1=\"232\" x2=\"610\" y2=\"268\" stroke=\"#f43f5e\" stroke-width=\"1.6\"/><line x1=\"724\" y1=\"232\" x2=\"724\" y2=\"268\" stroke=\"#f43f5e\" stroke-width=\"1.6\"/><line x1=\"760\" y1=\"232\" x2=\"838\" y2=\"268\" stroke=\"#f43f5e\" stroke-width=\"1.6\"/>\n",
    svg_card(554, 268, 110, 36, 8, "#14532d", "#34d399"), svg_ctxt(609, 290, 10, "#dcfce7", True{}, "β-PRIME 2A"),
    svg_card(672, 268, 104, 36, 8, "#14532d", "#34d399"), svg_ctxt(724, 290, 10, "#dcfce7", True{}, "β-PRIME 2B"),
    svg_card(784, 268, 110, 36, 8, "#14532d", "#34d399"), svg_ctxt(839, 290, 10, "#dcfce7", True{}, "β-PRIME 2C"),
    svg_card(536, 322, 376, 138, 8, "#0b1220", "#1e293b"), svg_mtxt(550, 342, 10, "#fda4af", True{}, "BRANCH 2 DERIVATION & MULTISET"),
    render_text_lines(b2_lines, 550, 362, 17, 5n, "#e2e8f0", 11),
    svg_ctxt(480, 504, 11, "#64748b", False{}, "Non-confluent cubic mitosis at β = " ++ bs ++ "  |  Pure Zero-Axiom Bend 2 Frame"),
    "</svg>"
  ])

# ----------------------------------------------------------------------------
# 6. New 960x540 Dark-Studio Scientific SVG Renderers (5 Workbenches)
# ----------------------------------------------------------------------------

# --- 6A. Theory of N Architecture Pyramid & 7-Step DeductiveForcingSpine ---

def render_spine_tier(+y: U32, +w: U32, +stroke: String, +fill: String, +title: String, +sub: String) -> String:
  +x = u32_sub_clamp(302, U32.div(w, 2))
  String.concat([
    svg_card(x, y, w, 34, 8, fill, stroke),
    svg_ctxt(302, U32.add(y, 15), 11, stroke, True{}, title),
    svg_ctxt(302, U32.add(y, 28), 9, "#cbd5e1", False{}, sub)
  ])

def render_spine_arrow(+y_bot: U32, +col: String) -> String:
  +y_top = u32_sub_clamp(y_bot, 11)
  String.concat([
    "<line x1=\"302\" y1=\"", u32_to_str(y_bot), "\" x2=\"302\" y2=\"", u32_to_str(y_top), "\" stroke=\"", col, "\" stroke-width=\"1.6\"/>",
    "<polygon points=\"302,", u32_to_str(y_top), " 297,", u32_to_str(U32.add(y_top, 6)), " 307,", u32_to_str(U32.add(y_top, 6)), "\" fill=\"", col, "\"/>\n"
  ])

def render_spine_svg(kernel_files: U32, stdlib_files: U32, toe_files: U32, ledger_pass: U32, ledger_total: U32) -> String:
  +kf = kernel_files
  +sf = stdlib_files
  +tf = toe_files
  +lp = ledger_pass
  +lt = ledger_total
  +tot_mods = U32.add(U32.add(kf, sf), tf)
  +bar_w = u32_ratio_px(lp, lt, 296)
  +bar_col = if_b(String, Bool.and(U32.is_ge(lp, lt), Bool.not(U32.is_zero(lt))), _ => "#34d399", _ => "#fbbf24")
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 540\">\n",
    "<rect width=\"960\" height=\"540\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"38\" fill=\"#f8fafc\" font-family=\"", font_sans(), "\" font-size=\"19\" font-weight=\"700\">Theory of N — DeductiveForcingSpine &amp; Architecture Pyramid</text>\n",
    svg_mtxt(28, 58, 11, "#94a3b8", False{}, "7-step constructive forcing chain from prime splitting to 4D spacetime, topos & Ω-logic"),
    render_badge(684, 18, True{}, "#1f6feb", "#58a6ff", "ZERO-AXIOM"),
    svg_card(28, 72, 548, 366, 12, "#0f172a", "#263244"),
    svg_mtxt(44, 93, 11, "#38bdf8", True{}, "7-STEP DEDUCTIVE FORCING SPINE (BASE → APEX)"),
    render_spine_tier(104, 210, "#34d399", "#052e16", "7. ToN", "Master Unification (ToN.bend)"),
    render_spine_arrow(150, "#34d399"),
    render_spine_tier(150, 260, "#38bdf8", "#0c2238", "6. HurwitzOmega", "4D Q-Sphere & Peano Absoluteness"),
    render_spine_arrow(196, "#38bdf8"),
    render_spine_tier(196, 310, "#a78bfa", "#1e1338", "5. SyntacticForcing", "Kripke + Cohen BForces (¬¬-closed)"),
    render_spine_arrow(242, "#a78bfa"),
    render_spine_tier(242, 360, "#38bdf8", "#0c2238", "4. FullTopos", "Yoneda Embedding & Subobject Classifier"),
    render_spine_arrow(288, "#fbbf24"),
    render_spine_tier(288, 410, "#fbbf24", "#2a1b06", "3. Russell", "Diagonal Boundary & Obstruction"),
    render_spine_arrow(334, "#a78bfa"),
    render_spine_tier(334, 460, "#a78bfa", "#1e1338", "2. OmegaMax", "Ω-Completeness & Maximality Pillar"),
    render_spine_arrow(380, "#34d399"),
    render_spine_tier(380, 512, "#34d399", "#052e16", "1. FTN (Fundamental Theorem of N)", "Prime Split → 4D Hurwitz → 1+3 Split → Bochner → RG"),
    svg_card(592, 72, 340, 140, 12, "#0f172a", "#263244"),
    svg_mtxt(610, 94, 11, "#93c5fd", True{}, "LIVE VERIFIED MODULE CORPUS"),
    svg_card(610, 104, 94, 52, 8, "#0b1220", "#38bdf8"), svg_ctxt(657, 127, 18, "#38bdf8", True{}, u32_to_str(kf)), svg_ctxt(657, 146, 10, "#94a3b8", False{}, "kernel/"),
    svg_card(714, 104, 94, 52, 8, "#0b1220", "#a78bfa"), svg_ctxt(761, 127, 18, "#a78bfa", True{}, u32_to_str(sf)), svg_ctxt(761, 146, 10, "#94a3b8", False{}, "stdlib/"),
    svg_card(818, 104, 96, 52, 8, "#0b1220", "#34d399"), svg_ctxt(866, 127, 18, "#34d399", True{}, u32_to_str(tf)), svg_ctxt(866, 146, 10, "#94a3b8", False{}, "ToE/"),
    svg_mtxt(610, 177, 11, "#cbd5e1", True{}, "LEDGER: " ++ u32_to_str(lp) ++ " / " ++ u32_to_str(lt) ++ " PASS"),
    "<text x=\"912\" y=\"177\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"10\">", u32_to_str(tot_mods), " total</text>\n",
    "<rect x=\"610\" y=\"186\" width=\"304\" height=\"12\" rx=\"6\" fill=\"#1e293b\"/><rect x=\"614\" y=\"189\" width=\"", u32_to_str(bar_w), "\" height=\"6\" rx=\"3\" fill=\"", bar_col, "\"/>\n",
    svg_card(592, 224, 340, 100, 12, "#131029", "#a78bfa"),
    svg_mtxt(610, 247, 12, "#a78bfa", True{}, "WOODIN Ω-LOGIC EXTENSION"),
    svg_mtxt(610, 268, 11, "#e2e8f0", False{}, "∀Q: P×Q ⊩_B φ  |  Generic Absoluteness"),
    svg_mtxt(610, 287, 10, "#cbd5e1", False{}, "Shoenfield Π¹₂ + 4D Hurwitz + UB Trees"),
    svg_mtxt(610, 308, 10, "#94a3b8", False{}, "woodin_omega_logic · stationary_tower"),
    svg_card(592, 336, 340, 102, 12, "#0b1a2a", "#38bdf8"),
    svg_mtxt(610, 359, 12, "#38bdf8", True{}, "SCALE-REFLECTION EXTENSION"),
    svg_mtxt(610, 380, 11, "#e2e8f0", False{}, "IsScaleReflecting: ∃μ₀>0 ∀k, gap(k) ≥ μ₀"),
    svg_mtxt(610, 399, 10, "#cbd5e1", False{}, "Lambek 1 + N ≅ N  |  Zoom Determinacy"),
    svg_mtxt(610, 420, 10, "#94a3b8", False{}, "scale_reflection · continuous_collapse"),
    svg_card(28, 450, 904, 68, 10, "#0f172a", "#1e293b"),
    svg_ctxt(480, 477, 12, "#e2e8f0", True{}, "FTN → OmegaMax → Russell → FullTopos → SyntacticForcing → HurwitzOmega → ToN"),
    svg_ctxt(480, 501, 11, "#34d399", False{}, "Pure Constructive Bend 2 · Zero-Postulate Kernel · Mandatory Structural Termination"),
    "</svg>"
  ])

# --- 6B. Interactive Kripke / Cohen Forcing & Woodin Omega-Logic Workbench ---

def render_forcing_badge_card(+y: U32, +title: String, +sub: String, +holds: Bool, +ok_lbl: String, +no_lbl: String, +ok_col: String) -> String:
  +stroke = if_b(String, holds, _ => ok_col, _ => "#fb7185")
  +p_fill = if_b(String, holds, _ => "#052e16", _ => "#3f0d19")
  +p_lbl = if_b(String, holds, _ => ok_lbl, _ => no_lbl)
  String.concat([
    svg_card(544, y, 388, 74, 10, "#0f172a", stroke),
    svg_mtxt(560, U32.add(y, 26), 11, "#f8fafc", True{}, title),
    svg_mtxt(560, U32.add(y, 48), 9, "#94a3b8", False{}, sub),
    svg_pill(792, U32.add(y, 21), 126, 30, p_fill, stroke, stroke, p_lbl)
  ])

def render_forcing_node(+cx: U32, +cy: U32, +w: U32, +stroke: String, +fill: String, +lbl: String, +sub: String, +active: Bool) -> String:
  +x = u32_sub_clamp(cx, U32.div(w, 2))
  +y = u32_sub_clamp(cy, 24)
  +halo = if_b(String, active,
    _ => "<rect x=\"" ++ u32_to_str(u32_sub_clamp(x, 6)) ++ "\" y=\"" ++ u32_to_str(u32_sub_clamp(y, 6)) ++ "\" width=\"" ++ u32_to_str(U32.add(w, 12)) ++ "\" height=\"60\" rx=\"16\" fill=\"none\" stroke=\"" ++ stroke ++ "\" stroke-width=\"3\" opacity=\"0.42\"/>\n" ++
         "<rect x=\"" ++ u32_to_str(u32_sub_clamp(x, 11)) ++ "\" y=\"" ++ u32_to_str(u32_sub_clamp(y, 11)) ++ "\" width=\"" ++ u32_to_str(U32.add(w, 22)) ++ "\" height=\"70\" rx=\"20\" fill=\"none\" stroke=\"" ++ stroke ++ "\" stroke-width=\"1.4\" stroke-dasharray=\"5,3\" opacity=\"0.7\"/>\n",
    _ => SNil{})
  String.concat([halo, svg_card(x, y, w, 48, 12, fill, stroke), svg_ctxt(cx, u32_sub_clamp(cy, 3), 12, "#f8fafc", True{}, lbl), svg_ctxt(cx, U32.add(cy, 15), 10, stroke, False{}, sub)])

def render_forcing_svg(poset_label: String, active_cond: String, formula_label: String, kripke_holds: Bool, bool_holds: Bool, woodin_valid: Bool) -> String:
  +ac = active_cond
  +fl = formula_label
  +is_left = Bool.or(String.contains(ac, "Left"), String.contains(ac, "left"))
  +is_right = Bool.or(String.contains(ac, "Right"), String.contains(ac, "right"))
  +is_root = Bool.and(Bool.not(is_left), Bool.not(is_right))
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 540\">\n",
    "<rect width=\"960\" height=\"540\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"38\" fill=\"#f8fafc\" font-family=\"", font_sans(), "\" font-size=\"19\" font-weight=\"700\">Kripke / Cohen Forcing &amp; Woodin Ω-Logic Workbench</text>\n",
    svg_mtxt(28, 58, 11, "#94a3b8", False{}, "Poset: " ++ poset_label ++ "  |  Active p = " ++ ac ++ "  |  φ = " ++ fl),
    render_badge(684, 18, True{}, "#1f6feb", "#58a6ff", "FORCING ENGINE"),
    svg_card(28, 74, 498, 444, 12, "#0f172a", "#263244"),
    svg_mtxt(46, 98, 12, "#38bdf8", True{}, "SPLITPOSET & PRODUCT FORCING TREE (P × Q)"),
    "<path d=\"M 250 184 C 210 218, 176 232, 162 272\" fill=\"none\" stroke=\"#34d399\" stroke-width=\"2.2\"/>\n",
    "<path d=\"M 304 184 C 344 218, 378 232, 392 272\" fill=\"none\" stroke=\"#fb7185\" stroke-width=\"2.2\"/>\n",
    svg_mtxt(106, 224, 10, "#34d399", True{}, "Left ≤ Root"),
    svg_mtxt(368, 224, 10, "#fb7185", True{}, "Right ≤ Root"),
    "<line x1=\"244\" y1=\"298\" x2=\"310\" y2=\"298\" stroke=\"#fbbf24\" stroke-width=\"1.5\" stroke-dasharray=\"4,3\"/>", svg_ctxt(277, 291, 9, "#fbbf24", True{}, "¬¬-cover"),
    "<line x1=\"162\" y1=\"322\" x2=\"162\" y2=\"382\" stroke=\"#a78bfa\" stroke-width=\"1.8\" stroke-dasharray=\"5,4\"/><line x1=\"392\" y1=\"322\" x2=\"392\" y2=\"382\" stroke=\"#a78bfa\" stroke-width=\"1.8\" stroke-dasharray=\"5,4\"/>\n",
    render_forcing_node(277, 160, 210, "#38bdf8", "#0c2238", "Root (p₀)", "undecides G | ⊩_B (G ∨ ¬G)", is_root),
    render_forcing_node(162, 298, 164, "#34d399", "#052e16", "Left ⊩ G", "forces generic bit = 1", is_left),
    render_forcing_node(392, 298, 164, "#fb7185", "#3f0d19", "Right ⊩ ¬G", "forces generic bit = 0", is_right),
    svg_card(72, 382, 180, 48, 10, "#15112c", "#a78bfa"), svg_ctxt(162, 403, 11, "#e2e8f0", True{}, "(Left, q) ∈ P × Q"), svg_ctxt(162, 420, 9, "#a78bfa", False{}, "generic extension ∀Q"),
    svg_card(302, 382, 180, 48, 10, "#15112c", "#a78bfa"), svg_ctxt(392, 403, 11, "#e2e8f0", True{}, "(Right, q) ∈ P × Q"), svg_ctxt(392, 420, 9, "#a78bfa", False{}, "generic extension ∀Q"),
    svg_card(46, 448, 462, 52, 8, "#0b1220", "#1e293b"),
    svg_mtxt(62, 470, 11, "#cbd5e1", False{}, "Active node: " ++ ac ++ "  |  Formula: " ++ fl),
    svg_mtxt(62, 489, 10, "#64748b", False{}, "SplitPoset embeds faithfully in PSh(SplitPoset) via Yoneda"),
    render_forcing_badge_card(74, "KRIPKE FORCES: p ⊩ φ", "Hereditary intuitionistic truth ≤", kripke_holds, "HOLDS (TRUE)", "UNDECIDED", "#34d399"),
    render_forcing_badge_card(162, "BOOLEAN BFORCES: p ⊩_B φ", "Cohen double-negation ¬¬ closure", bool_holds, "¬¬-CLOSED", "FALSE", "#38bdf8"),
    render_forcing_badge_card(250, "WOODIN Ω-VALID: ∀Q", "Invariant across all P×Q extensions", woodin_valid, "Ω-VALID", "CONTINGENT", "#a78bfa"),
    svg_card(544, 340, 388, 178, 12, "#0f172a", "#263244"),
    svg_mtxt(562, 365, 12, "#fbbf24", True{}, "GENERIC ABSOLUTENESS STATUS"),
    "<line x1=\"562\" y1=\"376\" x2=\"914\" y2=\"376\" stroke=\"#1e293b\" stroke-width=\"1\"/>\n",
    "<circle cx=\"570\" cy=\"398\" r=\"4.5\" fill=\"#34d399\"/>", svg_mtxt(584, 402, 11, "#e2e8f0", True{}, "Shoenfield Peano Π¹₂ Absoluteness"), svg_mtxt(584, 418, 10, "#94a3b8", False{}, "stdlib/shoenfield_absoluteness · VERIFIED"),
    "<circle cx=\"570\" cy=\"446\" r=\"4.5\" fill=\"#38bdf8\"/>", svg_mtxt(584, 450, 11, "#e2e8f0", True{}, "4D Hurwitz Quaternion Absoluteness"), svg_mtxt(584, 466, 10, "#94a3b8", False{}, "kernel/hurwitz_omega.bend · VERIFIED"),
    "<circle cx=\"570\" cy=\"494\" r=\"4.5\" fill=\"#a78bfa\"/>", svg_mtxt(584, 498, 10, "#cbd5e1", False{}, "Product forcing preserves Peano & 4D norms"),
    "</svg>"
  ])

# --- 6C. Multi-Scale Spectral Gap & Scale-Reflection Tower Renderer ---

type ScaleBar is Data:
  ScaleBar{depth: U32, gap_num: U32, gap_den: U32, label: String}

def scale_bar_h(+gn: U32, +gd: U32) -> U32: u32_ratio_px(gn, gd, 270)

def scale_bars_count(xs: List<&2, ScaleBar>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{_, t}: U32.add(1, scale_bars_count(t))

def scale_min_h(xs: List<&2, ScaleBar>, +acc: U32) -> U32:
  match xs:
    case Nil{}: acc
    case Con{ScaleBar{_, gn, gd, _}, t}: scale_min_h(t, u32_min(acc, scale_bar_h(gn, gd)))

def scale_find_zoom_slot(xs: List<&2, ScaleBar>, +zshift: U32, +slot: U32) -> U32:
  match xs:
    case Nil{}: 0
    case Con{ScaleBar{+d, _, _, _}, +t}:
      if_b(U32, U32.is_ge(d, zshift), _ => slot, _ => scale_find_zoom_slot(t, zshift, U32.add(slot, 1)))

def render_scale_bars(xs: List<&2, ScaleBar>, +slot: U32, +reflecting: Bool, +zshift: U32) -> String:
  match xs:
    case Nil{}: SNil{}
    case Con{ScaleBar{+d, +gn, +gd, +lbl}, +t}:
      if_b(String, U32.is_ge(slot, 11), _ => SNil{}, _ =>
        +bx = U32.add(104, U32.mul(slot, 50))
        +cx = U32.add(bx, 17)
        +h = U32.max(scale_bar_h(gn, gd), 4)
        +by = u32_sub_clamp(412, h)
        +in_win = Bool.and(U32.is_ge(d, zshift), U32.is_lt(d, U32.add(zshift, 4)))
        +fill = if_b(String, reflecting, _ => "#34d399", _ => "#fb7185")
        +stroke = if_b(String, in_win, _ => "#38bdf8", _ => fill)
        +top_lbl = if_b(String, String.is_empty(lbl), _ => u32_to_str(gn) ++ "/" ++ u32_to_str(gd), _ => lbl)
        String.concat([
          "<rect x=\"", u32_to_str(bx), "\" y=\"", u32_to_str(by), "\" width=\"34\" height=\"", u32_to_str(h), "\" rx=\"5\" fill=\"", fill, "\" opacity=\"0.86\" stroke=\"", stroke, "\" stroke-width=\"1.4\"/>\n",
          svg_ctxt(cx, u32_sub_floor(by, 6, 126), 9, fill, True{}, top_lbl),
          svg_ctxt(cx, 430, 10, "#cbd5e1", False{}, "k=" ++ u32_to_str(d)),
          render_scale_bars(t, U32.add(slot, 1), reflecting, zshift)
        ]))

def render_scales_svg(tower_name: String, zoom_shift: U32, reflecting: Bool, mu_floor_label: String, bars: List<&2, ScaleBar>) -> String:
  +tn = tower_name
  +mf = mu_floor_label
  +bs = bars
  +zs = zoom_shift
  +refl = reflecting
  +n_raw = scale_bars_count(bs)
  +n_plot = u32_min(n_raw, 11)
  +z_slot_raw = scale_find_zoom_slot(bs, zs, 0)
  +z_slot = if_b(U32, U32.is_zero(n_plot), _ => 0, _ => u32_min(z_slot_raw, u32_sub_clamp(n_plot, 1)))
  +win_slots = U32.max(u32_min(u32_sub_clamp(n_plot, z_slot), 4), 1)
  +win_x = u32_sub_clamp(U32.add(104, U32.mul(z_slot, 50)), 7)
  +win_w = u32_min(U32.add(U32.mul(win_slots, 50), 2), u32_sub_clamp(662, win_x))
  +min_h = if_b(U32, U32.is_zero(n_raw), _ => 90, _ => scale_min_h(bs, 270))
  +mu_y = if_b(U32, refl, _ => u32_sub_clamp(412, U32.max(u32_min(min_h, 250), 26)), _ => 400)
  +mu_col = if_b(String, refl, _ => "#38bdf8", _ => "#fb7185")
  +verdict_col = if_b(String, refl, _ => "#34d399", _ => "#fb7185")
  +verdict_fill = if_b(String, refl, _ => "#052e16", _ => "#3f0d19")
  +verdict_lbl = if_b(String, refl, _ => "SCALE-REFLECTING (μ₀>0)", _ => "COLLAPSING (BARRIER 3)")
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 540\">\n",
    "<rect width=\"960\" height=\"540\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"38\" fill=\"#f8fafc\" font-family=\"", font_sans(), "\" font-size=\"18\" font-weight=\"700\">Scale-Reflection &amp; Spectral Gap Tower — ", svg_escape(tn), "</text>\n",
    svg_mtxt(28, 58, 11, "#94a3b8", False{}, "Continuum floor μ₀ = " ++ mf ++ "  |  Zoom shift s = " ++ u32_to_str(zs) ++ "  |  Depths k = 0..10"),
    render_badge(684, 18, refl, "#7f1d1d", "#fb7185", "BARRIER 3: GAP COLLAPSES"),
    svg_card(28, 74, 650, 404, 12, "#0f172a", "#263244"),
    svg_mtxt(46, 98, 11, "#93c5fd", True{}, "EXACT SPECTRAL GAP SPECTRUM ACROSS SCALE DEPTHS"),
    svg_pill(526, 83, 136, 22, "#090d16", mu_col, mu_col, "--- μ₀ = " ++ mf),
    "<rect x=\"", u32_to_str(win_x), "\" y=\"114\" width=\"", u32_to_str(win_w), "\" height=\"304\" rx=\"8\" fill=\"#38bdf8\" opacity=\"0.10\" stroke=\"#38bdf8\" stroke-width=\"1.2\" stroke-dasharray=\"5,3\"/>\n",
    svg_mtxt(U32.add(win_x, 6), 128, 9, "#38bdf8", True{}, "ZOOM [" ++ u32_to_str(zs) ++ ", " ++ u32_to_str(U32.add(zs, win_slots)) ++ "]"),
    "<line x1=\"90\" y1=\"142\" x2=\"662\" y2=\"142\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"3,4\"/><text x=\"82\" y=\"146\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"10\">1</text>\n",
    "<line x1=\"90\" y1=\"210\" x2=\"662\" y2=\"210\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"3,4\"/><text x=\"82\" y=\"214\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"10\">3/4</text>\n",
    "<line x1=\"90\" y1=\"277\" x2=\"662\" y2=\"277\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"3,4\"/><text x=\"82\" y=\"281\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"10\">1/2</text>\n",
    "<line x1=\"90\" y1=\"345\" x2=\"662\" y2=\"345\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"3,4\"/><text x=\"82\" y=\"349\" text-anchor=\"end\" fill=\"#64748b\" font-family=\"", font_mono(), "\" font-size=\"10\">1/4</text>\n",
    "<line x1=\"90\" y1=\"412\" x2=\"662\" y2=\"412\" stroke=\"#475569\" stroke-width=\"1.8\"/><text x=\"82\" y=\"416\" text-anchor=\"end\" fill=\"#94a3b8\" font-family=\"", font_mono(), "\" font-size=\"10\" font-weight=\"700\">0</text>\n",
    render_scale_bars(bs, 0, refl, zs),
    "<line x1=\"90\" y1=\"", u32_to_str(mu_y), "\" x2=\"662\" y2=\"", u32_to_str(mu_y), "\" stroke=\"", mu_col, "\" stroke-width=\"2.2\" stroke-dasharray=\"7,4\"/>\n",
    svg_mtxt(46, 462, 10, "#64748b", False{}, "Emerald when IsScaleReflecting holds; rose under Barrier 3 decay 1/(k+1)."),
    svg_card(692, 74, 240, 142, 12, "#0f172a", verdict_col),
    svg_mtxt(708, 98, 10, "#94a3b8", True{}, "TOWER VERDICT"),
    svg_pill(708, 108, 208, 28, verdict_fill, verdict_col, verdict_col, verdict_lbl),
    svg_mtxt(708, 158, 10, "#e2e8f0", False{}, "Tower: " ++ tn),
    svg_mtxt(708, 178, 11, "#38bdf8", True{}, "Floor μ₀ = " ++ mf),
    svg_mtxt(708, 198, 10, "#94a3b8", False{}, "Window shift s = " ++ u32_to_str(zs)),
    svg_card(692, 228, 240, 152, 12, "#15112c", "#a78bfa"),
    svg_mtxt(708, 252, 11, "#a78bfa", True{}, "LAMBEK FIXED POINT"),
    svg_ctxt(812, 292, 22, "#f8fafc", True{}, "1 + N ≅ N"),
    svg_mtxt(708, 322, 10, "#cbd5e1", False{}, "Zoom shift S(T) preserves"),
    svg_mtxt(708, 339, 10, "#cbd5e1", False{}, "spectral gap across all k."),
    svg_mtxt(708, 362, 10, "#34d399", True{}, "∀k ≥ s: gap(k) ≥ μ₀ > 0"),
    svg_card(692, 392, 240, 86, 12, "#0f172a", "#1e293b"),
    "<circle cx=\"710\" cy=\"420\" r=\"4.5\" fill=\"#34d399\"/>", svg_mtxt(722, 424, 10, "#cbd5e1", False{}, "Ramanujan: uniform μ₀"),
    "<circle cx=\"710\" cy=\"448\" r=\"4.5\" fill=\"#fb7185\"/>", svg_mtxt(722, 452, 10, "#cbd5e1", False{}, "Barrier 3 (1/(k+1)): 0"),
    svg_ctxt(480, 512, 11, "#64748b", False{}, "Theory of N Scale-Reflection & Zoom Determinacy · Zero-Axiom Bend 2"),
    "</svg>"
  ])

# --- 6D. Live Cross-Category Connection Graph Renderer ---

type ConnNode is Data:
  ConnNode{id: String, label: String, layer: String, x: U32, y: U32, highlight: Bool}

type ConnEdge is Data:
  ConnEdge{x1: U32, y1: U32, x2: U32, y2: U32, kind: String, label: String}

def count_conn_nodes(xs: List<&2, ConnNode>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{_, t}: U32.add(1, count_conn_nodes(t))

def count_conn_kind(xs: List<&2, ConnEdge>, +target: String) -> U32:
  match xs:
    case Nil{}: 0
    case Con{ConnEdge{_, _, _, _, kind, _}, t}:
      +r = count_conn_kind(t, target)
      if_b(U32, String.eq(kind, target), _ => U32.add(1, r), _ => r)

def render_conn_edges(edges: List<&2, ConnEdge>) -> String:
  match edges:
    case Nil{}: SNil{}
    case Con{ConnEdge{+x1, +y1, +x2, +y2, +kind, +label}, rest}:
      +is_bridge = String.eq(kind, "bridge")
      +qx = U32.div(U32.add(x1, U32.add(x2, x2)), 3)
      +qy = U32.div(U32.add(y1, U32.add(y2, y2)), 3)
      +mx = U32.div(U32.add(x1, x2), 2)
      +my = u32_sub_floor(U32.div(U32.add(y1, y2), 2), 9, 114)
      +path_d = "M " ++ u32_to_str(x1) ++ " " ++ u32_to_str(y1) ++ " L " ++ u32_to_str(qx) ++ " " ++ u32_to_str(qy) ++ " L " ++ u32_to_str(x2) ++ " " ++ u32_to_str(y2)
      +glow = if_b(String, is_bridge, _ => "<path d=\"" ++ path_d ++ "\" fill=\"none\" stroke=\"#fbbf24\" stroke-width=\"6\" opacity=\"0.20\"/>\n", _ => SNil{})
      +stroke = if_b(String, is_bridge, _ => "#fbbf24", _ => "#38bdf8")
      +sw = if_b(String, is_bridge, _ => "2.4", _ => "1.5")
      +dash = if_b(String, is_bridge, _ => " stroke-dasharray=\"7,4\"", _ => " opacity=\"0.65\"")
      +mk = if_b(String, is_bridge, _ => "url(#arrowBridge)", _ => "url(#arrowImport)")
      +lbl_svg = if_b(String, String.is_empty(label), _ => SNil{},
        _ => if_b(String, is_bridge,
          _ =>
            +lw = u32_min(U32.max(U32.add(U32.mul(str_len_u32(label), 6), 16), 56), 164)
            svg_pill(u32_sub_clamp(mx, U32.div(lw, 2)), u32_sub_floor(my, 11, 108), lw, 18, "#2a1b06", "#fbbf24", "#fde68a", label),
          _ => svg_ctxt(mx, my, 9, "#94a3b8", False{}, label)))
      String.concat([glow, "<path d=\"", path_d, "\" fill=\"none\" stroke=\"", stroke, "\" stroke-width=\"", sw, "\"", dash, " marker-mid=\"", mk, "\"/>\n", lbl_svg, render_conn_edges(rest)])

def render_conn_nodes(nodes: List<&2, ConnNode>) -> String:
  match nodes:
    case Nil{}: SNil{}
    case Con{ConnNode{+id, +label, +layer, +x, +y, +hi}, rest}:
      +col = layer_color(layer)
      +txt = if_b(String, String.is_empty(label), _ => id, _ => label)
      +w = u32_min(U32.max(U32.add(U32.mul(str_len_u32(txt), 7), 30), 86), 186)
      +px = u32_sub_clamp(x, U32.div(w, 2))
      +py = u32_sub_clamp(y, 16)
      +halo = if_b(String, hi, _ => "<rect x=\"" ++ u32_to_str(u32_sub_clamp(px, 4)) ++ "\" y=\"" ++ u32_to_str(u32_sub_clamp(py, 4)) ++ "\" width=\"" ++ u32_to_str(U32.add(w, 8)) ++ "\" height=\"40\" rx=\"20\" fill=\"none\" stroke=\"" ++ col ++ "\" stroke-width=\"2.6\" opacity=\"0.42\"/>\n", _ => SNil{})
      +bg = if_b(String, hi, _ => "#172554", _ => "#0f172a")
      +fg = if_b(String, hi, _ => "#ffffff", _ => "#e2e8f0")
      String.concat([
        halo,
        "<rect x=\"", u32_to_str(px), "\" y=\"", u32_to_str(py), "\" width=\"", u32_to_str(w), "\" height=\"32\" rx=\"16\" fill=\"", bg, "\" stroke=\"", col, "\" stroke-width=\"1.8\"/>\n",
        "<circle cx=\"", u32_to_str(U32.add(px, 13)), "\" cy=\"", u32_to_str(y), "\" r=\"4\" fill=\"", col, "\"/>\n",
        svg_ctxt(U32.add(px, U32.add(U32.div(w, 2), 5)), U32.add(y, 4), 11, fg, True{}, txt),
        render_conn_nodes(rest)
      ])

def render_connections_svg(focus_title: String, nodes: List<&2, ConnNode>, edges: List<&2, ConnEdge>) -> String:
  +ns = nodes
  +es = edges
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 540\">\n",
    "<defs><marker id=\"arrowImport\" viewBox=\"0 0 10 10\" refX=\"6\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto\"><path d=\"M 0 1 L 10 5 L 0 9 z\" fill=\"#38bdf8\"/></marker>",
    "<marker id=\"arrowBridge\" viewBox=\"0 0 10 10\" refX=\"6\" refY=\"5\" markerWidth=\"8\" markerHeight=\"8\" orient=\"auto\"><path d=\"M 0 1 L 10 5 L 0 9 z\" fill=\"#fbbf24\"/></marker></defs>\n",
    "<rect width=\"960\" height=\"540\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"38\" fill=\"#f8fafc\" font-family=\"", font_sans(), "\" font-size=\"19\" font-weight=\"700\">Cross-Category Connection Graph — ", svg_escape(focus_title), "</text>\n",
    render_badge(684, 18, True{}, "#1f6feb", "#58a6ff", "LIVE GRAPH"),
    svg_card(28, 56, 904, 34, 8, "#0f172a", "#1e293b"),
    "<circle cx=\"46\" cy=\"73\" r=\"4.5\" fill=\"#38bdf8\"/>", svg_mtxt(56, 77, 10, "#cbd5e1", False{}, "kernel"),
    "<circle cx=\"116\" cy=\"73\" r=\"4.5\" fill=\"#a78bfa\"/>", svg_mtxt(126, 77, 10, "#cbd5e1", False{}, "stdlib"),
    "<circle cx=\"186\" cy=\"73\" r=\"4.5\" fill=\"#34d399\"/>", svg_mtxt(196, 77, 10, "#cbd5e1", False{}, "ToE"),
    "<circle cx=\"238\" cy=\"73\" r=\"4.5\" fill=\"#fbbf24\"/>", svg_mtxt(248, 77, 10, "#cbd5e1", False{}, "riemann"),
    "<circle cx=\"314\" cy=\"73\" r=\"4.5\" fill=\"#fb7185\"/>", svg_mtxt(324, 77, 10, "#cbd5e1", False{}, "n"),
    "<circle cx=\"352\" cy=\"73\" r=\"4.5\" fill=\"#2dd4bf\"/>", svg_mtxt(362, 77, 10, "#cbd5e1", False{}, "hypertui"),
    "<line x1=\"648\" y1=\"73\" x2=\"680\" y2=\"73\" stroke=\"#38bdf8\" stroke-width=\"1.8\"/>", svg_mtxt(688, 77, 10, "#94a3b8", False{}, "import"),
    "<line x1=\"754\" y1=\"73\" x2=\"790\" y2=\"73\" stroke=\"#fbbf24\" stroke-width=\"2.4\" stroke-dasharray=\"6,3\"/>", svg_mtxt(798, 77, 10, "#fde68a", True{}, "bridge arrow"),
    svg_card(28, 100, 904, 398, 12, "#0b1120", "#263244"),
    render_conn_edges(es), render_conn_nodes(ns),
    svg_ctxt(480, 522, 11, "#64748b", False{}, "Nodes: " ++ u32_to_str(count_conn_nodes(ns)) ++ "  |  Imports: " ++ u32_to_str(count_conn_kind(es, "import")) ++ "  |  Discovered Bridges: " ++ u32_to_str(count_conn_kind(es, "bridge")) ++ "  |  Zero-Axiom Bend 2"),
    "</svg>"
  ])

# --- 6E. 4D Hurwitz Wilson Plaquette & Standard Model Honest Scorecard ---

def render_sm_plaquette_svg(plaquette_label: String, holonomy_str: String, norm_str: String, passed_rungs: U32, total_rungs: U32) -> String:
  +pr = passed_rungs
  +tr = total_rungs
  +bar_w = u32_ratio_px(pr, tr, 356)
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 540\">\n",
    "<defs><marker id=\"plaqCyan\" viewBox=\"0 0 10 10\" refX=\"6\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto\"><path d=\"M 0 1 L 10 5 L 0 9 z\" fill=\"#38bdf8\"/></marker>",
    "<marker id=\"plaqViolet\" viewBox=\"0 0 10 10\" refX=\"6\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto\"><path d=\"M 0 1 L 10 5 L 0 9 z\" fill=\"#a78bfa\"/></marker></defs>\n",
    "<rect width=\"960\" height=\"540\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"38\" fill=\"#f8fafc\" font-family=\"", font_sans(), "\" font-size=\"19\" font-weight=\"700\">4D Hurwitz Wilson Plaquette &amp; Standard Model Scorecard</text>\n",
    svg_mtxt(28, 58, 11, "#94a3b8", False{}, "Plaquette: " ++ plaquette_label ++ "  |  Non-Abelian Quaternionic Holonomy & Honest Physics Ledger"),
    render_badge(684, 18, True{}, "#1f6feb", "#58a6ff", "HONEST PHYSICS LEDGER"),
    svg_card(28, 74, 464, 444, 12, "#0f172a", "#263244"),
    svg_mtxt(46, 98, 12, "#38bdf8", True{}, "HURWITZ PRIME WILSON PLAQUETTE CYCLE"),
    svg_card(46, 110, 206, 62, 8, "#0c2238", "#38bdf8"), svg_mtxt(58, 130, 12, "#38bdf8", True{}, "P₃ = i + j + k"), svg_mtxt(58, 147, 10, "#cbd5e1", False{}, "Order-2 involution (N=3)"), svg_mtxt(58, 162, 9, "#94a3b8", False{}, "P₃ · P₃* = 3 · 1"),
    svg_card(266, 110, 208, 62, 8, "#1e1338", "#a78bfa"), svg_mtxt(278, 130, 12, "#a78bfa", True{}, "P₅ = 1 + 2i"), svg_mtxt(278, 147, 10, "#cbd5e1", False{}, "Directed 4-cycle (N=5)"), svg_mtxt(278, 162, 9, "#94a3b8", False{}, "Non-commuting: P₃P₅ ≠ P₅P₃"),
    svg_card(46, 184, 428, 214, 10, "#0b1120", "#1e293b"),
    "<path d=\"M 122 356 L 260 356 L 398 356\" fill=\"none\" stroke=\"#38bdf8\" stroke-width=\"2.6\" marker-mid=\"url(#plaqCyan)\"/>\n",
    "<path d=\"M 398 356 L 398 291 L 398 226\" fill=\"none\" stroke=\"#a78bfa\" stroke-width=\"2.6\" marker-mid=\"url(#plaqViolet)\"/>\n",
    "<path d=\"M 398 226 L 260 226 L 122 226\" fill=\"none\" stroke=\"#38bdf8\" stroke-width=\"2.4\" stroke-dasharray=\"6,3\" marker-mid=\"url(#plaqCyan)\"/>\n",
    "<path d=\"M 122 226 L 122 291 L 122 356\" fill=\"none\" stroke=\"#a78bfa\" stroke-width=\"2.4\" stroke-dasharray=\"6,3\" marker-mid=\"url(#plaqViolet)\"/>\n",
    "<circle cx=\"122\" cy=\"356\" r=\"9\" fill=\"#34d399\" stroke=\"#090d16\" stroke-width=\"2\"/>", svg_mtxt(102, 376, 10, "#34d399", True{}, "v₀"),
    "<circle cx=\"398\" cy=\"356\" r=\"8\" fill=\"#38bdf8\" stroke=\"#090d16\" stroke-width=\"2\"/>", svg_mtxt(408, 376, 10, "#38bdf8", False{}, "v₁"),
    "<circle cx=\"398\" cy=\"226\" r=\"8\" fill=\"#a78bfa\" stroke=\"#090d16\" stroke-width=\"2\"/>", svg_mtxt(408, 218, 10, "#a78bfa", False{}, "v₂"),
    "<circle cx=\"122\" cy=\"226\" r=\"8\" fill=\"#fbbf24\" stroke=\"#090d16\" stroke-width=\"2\"/>", svg_mtxt(102, 218, 10, "#fbbf24", False{}, "v₃"),
    svg_ctxt(260, 379, 11, "#38bdf8", True{}, "P₃ = i+j+k  →"), svg_mtxt(414, 295, 11, "#a78bfa", True{}, "P₅ ↑"),
    svg_ctxt(260, 212, 11, "#7dd3fc", True{}, "←  P₃* = -i-j-k"), svg_mtxt(74, 295, 11, "#c4b5fd", True{}, "↓ P₅*"),
    svg_card(162, 260, 196, 62, 10, "#171f33", "#fbbf24"), svg_ctxt(260, 284, 12, "#fbbf24", True{}, "W = P₃·P₅·P₃*·P₅*"), svg_ctxt(260, 306, 10, "#e2e8f0", False{}, "NON-ABELIAN CURVATURE"),
    svg_card(46, 408, 428, 94, 10, "#0b1220", "#34d399"),
    svg_mtxt(62, 430, 10, "#94a3b8", True{}, "EXACT QUATERNION SPIN HOLONOMY"),
    svg_mtxt(62, 454, 14, "#34d399", True{}, "W = " ++ holonomy_str),
    svg_mtxt(62, 482, 12, "#fbbf24", True{}, "Exact Norm N(W) = " ++ norm_str),
    svg_card(508, 74, 424, 444, 12, "#0f172a", "#263244"),
    svg_mtxt(526, 98, 12, "#34d399", True{}, "18-RUNG STANDARD MODEL HONEST SCORECARD"),
    svg_card(526, 110, 388, 72, 10, "#0b1220", "#34d399"),
    svg_mtxt(542, 135, 16, "#f8fafc", True{}, u32_to_str(pr) ++ " / " ++ u32_to_str(tr) ++ " RUNGS VERIFIED"),
    svg_pill(802, 118, 98, 22, "#052e16", "#34d399", "#34d399", "0 AXIOMS"),
    "<rect x=\"542\" y=\"152\" width=\"356\" height=\"14\" rx=\"7\" fill=\"#1e293b\"/><rect x=\"542\" y=\"152\" width=\"", u32_to_str(bar_w), "\" height=\"14\" rx=\"7\" fill=\"#34d399\"/>\n",
    svg_card(526, 194, 188, 86, 10, "#0b1220", "#34d399"), svg_mtxt(542, 216, 10, "#94a3b8", True{}, "PARTICLES"), svg_mtxt(542, 245, 22, "#34d399", True{}, "17 / 17"), svg_mtxt(542, 267, 10, "#cbd5e1", False{}, "6q · 6l · 4 gauge · 1 H"),
    svg_card(726, 194, 188, 86, 10, "#0b1220", "#38bdf8"), svg_mtxt(742, 216, 10, "#94a3b8", True{}, "GAUGE FORCES"), svg_mtxt(742, 245, 22, "#38bdf8", True{}, "3 / 3"), svg_mtxt(742, 267, 10, "#cbd5e1", False{}, "U(1)_Y × SU(2)_L × SU(3)_c"),
    svg_card(526, 292, 388, 86, 10, "#0b1220", "#1e293b"),
    svg_mtxt(542, 314, 10, "#93c5fd", True{}, "CHECKED STRUCTURAL RUNGS"),
    svg_mtxt(542, 336, 11, "#34d399", False{}, "✓ Chirality & Anomaly Cancel   ✓ Higgs SSB"),
    svg_mtxt(542, 358, 11, "#34d399", False{}, "✓ 3 Generations · C/P/T        ✓ QED/EW/QCD"),
    svg_card(526, 390, 388, 112, 10, "#2a1b06", "#fbbf24"),
    svg_mtxt(542, 414, 11, "#fbbf24", True{}, "OPEN GAPS (HONESTLY UNPROVED)"),
    svg_mtxt(542, 440, 11, "#fde68a", False{}, "• 4D SU(3) Yang-Mills Continuum Mass Gap"),
    svg_mtxt(542, 462, 11, "#fde68a", False{}, "• 23 Free Parameters (Yukawa / CKM / PMNS)"),
    svg_mtxt(542, 488, 10, "#d97706", False{}, "No hidden axioms — open physics stays explicit."),
    "</svg>"
  ])

# ----------------------------------------------------------------------------
# 7. Modernized Interactive Dark-Studio HTML Wrapper
# ----------------------------------------------------------------------------

def render_nav_link(+active: String, +href: String, +label: String) -> String:
  +cls = if_b(String, String.eq(active, href), _ => "nav-link active", _ => "nav-link")
  "<a class=\"" ++ cls ++ "\" href=\"" ++ href ++ "\">" ++ svg_escape(label) ++ "</a>\n"

def render_nav_bar(+active_route: String) -> String:
  String.concat([
    "<nav class=\"top-nav\" aria-label=\"Theory of N Navigation\">\n",
    render_nav_link(active_route, "/home", "Home"),
    render_nav_link(active_route, "/foundation", "Foundation"),
    render_nav_link(active_route, "/scales", "Scales"),
    render_nav_link(active_route, "/atlas", "Atlas"),
    render_nav_link(active_route, "/connections", "Connections"),
    render_nav_link(active_route, "/prover", "Prover"),
    render_nav_link(active_route, "/physics", "Physics"),
    render_nav_link(active_route, "/ledger", "Ledger"),
    "</nav>\n"
  ])

def render_interactive_html(active_route: String, title: String, svg: String, body_md: String, actions_html: String, state_json: String) -> String:
  +t_esc = svg_escape(title)
  +svg_p = svg
  +md_p = body_md
  +act_p = actions_html
  +st_p = state_json
  +svg_sec = if_b(String, String.is_empty(svg_p), _ => SNil{}, _ => "  <section class=\"frame-card\">\n" ++ svg_p ++ "\n  </section>\n")
  +md_sec = if_b(String, String.is_empty(md_p), _ => SNil{}, _ => "  <section class=\"body-card\"><pre class=\"md-pre\">" ++ svg_escape(md_p) ++ "</pre></section>\n")
  +act_sec = if_b(String, String.is_empty(act_p), _ => SNil{}, _ => "  <section class=\"actions-card\">\n" ++ act_p ++ "\n  </section>\n")
  +st_sec = if_b(String, String.is_empty(st_p), _ => SNil{}, _ => "  <details class=\"state-card\"><summary>EXACT STATE (JSON)</summary><pre><code>" ++ svg_escape(st_p) ++ "</code></pre></details>\n")
  String.concat([
    "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n",
    "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1, viewport-fit=cover\">\n",
    "<title>", t_esc, "</title>\n<style>\n",
    "  :root { color-scheme: dark; --bg: #050810; --panel: #090d16; --card: #0f172a; --border: #1e293b; --text: #e6edf3; --muted: #94a3b8; --cyan: #38bdf8; --violet: #a78bfa; --emerald: #34d399; --amber: #fbbf24; }\n",
    "  * { box-sizing: border-box; }\n",
    "  body { margin: 0; background: var(--bg); color: var(--text); font-family: ", font_sans(), "; -webkit-font-smoothing: antialiased; }\n",
    "  .wrap { max-width: 1040px; margin: 0 auto; padding: 14px 14px 40px; display: flex; flex-direction: column; gap: 14px; }\n",
    "  .top-nav { display: flex; flex-wrap: wrap; gap: 6px; padding: 8px 10px; background: var(--panel); border: 1px solid var(--border); border-radius: 14px; }\n",
    "  .nav-link { padding: 8px 13px; border-radius: 9px; text-decoration: none; color: var(--muted); font-family: ", font_mono(), "; font-size: 12px; font-weight: 700; border: 1px solid transparent; transition: all 0.15s; }\n",
    "  .nav-link:hover { color: var(--text); background: var(--card); border-color: var(--border); }\n",
    "  .nav-link.active { color: var(--cyan); background: rgba(56, 189, 248, 0.14); border-color: var(--cyan); }\n",
    "  header { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px; padding: 12px 16px; background: var(--panel); border: 1px solid var(--border); border-radius: 14px; }\n",
    "  header h1 { margin: 0; font-size: clamp(16px, 4vw, 21px); font-weight: 700; }\n",
    "  .pill { font-family: ", font_mono(), "; font-size: 11px; font-weight: 700; padding: 5px 11px; border-radius: 999px; background: rgba(52, 211, 153, 0.14); border: 1px solid var(--emerald); color: var(--emerald); }\n",
    "  .frame-card { background: var(--panel); border: 1px solid var(--border); border-radius: 14px; padding: 10px; overflow: hidden; box-shadow: 0 12px 32px rgba(0,0,0,0.5); }\n",
    "  .frame-card svg { width: 100%; height: auto; display: block; border-radius: 10px; }\n",
    "  .body-card { background: var(--panel); border: 1px solid var(--border); border-radius: 14px; padding: 14px 16px; }\n",
    "  .md-pre { margin: 0; white-space: pre-wrap; word-break: break-word; font-family: ", font_mono(), "; font-size: 12.5px; line-height: 1.55; color: #cbd5e1; }\n",
    "  .actions-card { background: var(--panel); border: 1px solid var(--border); border-radius: 14px; padding: 14px; display: flex; flex-wrap: wrap; gap: 10px; align-items: center; }\n",
    "  .actions-card form { display: inline-flex; flex-wrap: wrap; gap: 8px; align-items: center; padding: 6px 8px; border-radius: 10px; background: var(--card); border: 1px solid var(--border); }\n",
    "  .actions-card form[method=\"get\"] { border-color: rgba(56, 189, 248, 0.45); }\n",
    "  .actions-card form[method=\"post\"] { border-color: rgba(52, 211, 153, 0.45); }\n",
    "  .actions-card a, .actions-card button { display: inline-flex; align-items: center; justify-content: center; min-height: 40px; padding: 8px 14px; border-radius: 9px; border: 1px solid var(--border); background: #162033; color: var(--text); text-decoration: none; font-family: ", font_mono(), "; font-size: 12px; font-weight: 700; cursor: pointer; }\n",
    "  .actions-card form[method=\"get\"] button { border-color: var(--cyan); color: var(--cyan); }\n",
    "  .actions-card form[method=\"post\"] button { border-color: var(--emerald); color: var(--emerald); }\n",
    "  .actions-card a:hover, .actions-card button:hover { filter: brightness(1.18); }\n",
    "  .actions-card input, .actions-card select { min-height: 40px; padding: 7px 11px; border-radius: 9px; border: 1px solid var(--border); background: #050810; color: var(--text); font-family: ", font_mono(), "; font-size: 12px; }\n",
    "  details.state-card { background: var(--panel); border: 1px solid var(--border); border-radius: 14px; padding: 12px 16px; }\n",
    "  details.state-card summary { cursor: pointer; font-family: ", font_mono(), "; font-size: 12px; font-weight: 700; color: var(--cyan); list-style: none; }\n",
    "  details.state-card pre { margin: 10px 0 0; padding: 12px; background: #050810; border: 1px solid var(--border); border-radius: 10px; overflow-x: auto; font-family: ", font_mono(), "; font-size: 11.5px; line-height: 1.45; color: #cbd5e1; }\n",
    "  footer { text-align: center; font-family: ", font_mono(), "; font-size: 11px; color: var(--muted); padding-top: 4px; }\n",
    "</style>\n</head>\n<body>\n<main class=\"wrap\">\n",
    render_nav_bar(active_route),
    "  <header><h1>", t_esc, "</h1><span class=\"pill\">PURE BEND 2 · ZERO AXIOMS</span></header>\n",
    svg_sec, md_sec, act_sec, st_sec,
    "  <footer>Theory of N · Pure Zero-Axiom Bend 2 HyperTUI Studio</footer>\n",
    "</main>\n</body>\n</html>\n"
  ])
