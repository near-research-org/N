import Base
import ../kernel/rationals.bend as B
import ../kernel/naturals.bend as N
import ../kernel/shells.bend as S
import ../kernel/graphs.bend as Gr
import ../stdlib/graph_mitosis.bend as GM
import ../stdlib/rewrites.bend as RW
import ./emitter.bend as Em
import ./renderer.bend as Renderer
import ./hypertui.bend as HT
import ./http.bend as Http

# ============================================================================
# Theory of N (`ToN`) — Pure Zero-Axiom Bend 2 HyperTUI Physics Inspector &
# Live Prover Plugin (`tools/hypertui_main.bend`)
#
# Built strictly on `Base`, `../kernel/*.bend`, `../stdlib/*.bend`, and `./*.bend`:
#   ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory
#   termination.
#
# Serves all 6 HyperTUI 0.2 worlds over dual content negotiation
# (`application/vnd.hypertui+json` for `hypertui-mcp` / Vim clients, and
# dark-studio interactive HTML + inline SVG for browsers/phones):
#   1. `n://home`      (`/`, `/home`)     — live overview, world links, ledger count
#   2. `n://spin`      (`/spin`)          — exact Bloch ball + 12-term A_4 shells
#   3. `n://spacetime` (`/spacetime`)     — 4D -> 1+3 cyclic eigenvalues + live cert
#   4. `n://graph`     (`/graph`)         — weighted graphs, coupling, β*(G) + cert
#   5. `n://category`  (`/category`)      — spatial FTA non-confluence + RW solver
#   6. `n://ledger`    (`/ledger`)        — session zero-axiom Bend 2 proof ledger
#
# CLI (`main`):
#   --serve <port> [max_reqs]  start loopback HTTP/1.1 stateful HyperTUI server
#   --vim <cmd>                run a single Vim command (`:o n://graph`, etc.)
#   (no args)                  print `n://home` HyperTUI page & CLI usage
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Core Control-Flow, String & Exact Rational Utilities
# ----------------------------------------------------------------------------

def if_b(-R: Type, cond: Bool, on_t: Unit -> R, on_f: Unit -> R) -> R:
  match cond:
    case True{}:
      on_t(Unit{})
    case False{}:
      on_f(Unit{})

def bend_bin_path() -> String:
  "/Users/pedroantoniovillanuevajuarez/.bend/bin/bend"

def hq_reduce(q: B.HQ) -> B.HQ:
  match q:
    case B.HQ{w, x, y, z}:
      B.HQ{GM.q_reduce(w), GM.q_reduce(x), GM.q_reduce(y), GM.q_reduce(z)}

def hq_pretty(q: B.HQ) -> String:
  match q:
    case B.HQ{w, x, y, z}:
      "(" ++ Renderer.q_to_str(w) ++ ", "
        ++ Renderer.q_to_str(x) ++ ", "
        ++ Renderer.q_to_str(y) ++ ", "
        ++ Renderer.q_to_str(z) ++ ")"

def bloch_pretty(v: B.HQ) -> String:
  match v:
    case B.HQ{_, x, y, z}:
      "(" ++ Renderer.q_to_str(x) ++ ", "
        ++ Renderer.q_to_str(y) ++ ", "
        ++ Renderer.q_to_str(z) ++ ")"

def posq_to_str(p: B.PosQ) -> String:
  Renderer.q_to_str(B.Q.of_posq(p))

def q_of_pos_nat(n: Nat) -> Maybe<&2, B.Pos>:
  match n:
    case 0n:
      None{}
    case 1n+p:
      Some{B.Pos.of_nat_succ(p)}

def parse_q_frac_den(+neg: Bool, n: Nat, mdp: Maybe<&2, B.Pos>) -> Maybe<&2, B.Q>:
  match mdp:
    case None{}:
      None{}
    case Some{dp}:
      +raw = {B.Q{B.Q.num(N.q_of_nat(n)), dp} : B.Q}
      +signed = if_b(B.Q, neg, _ => B.Q.neg(raw), _ => raw)
      Some{GM.q_reduce(signed)}

def parse_q_frac_pair(+neg: Bool, mn: Maybe<&2, Nat>, md: Maybe<&2, Nat>) -> Maybe<&2, B.Q>:
  match mn md:
    case Some{n} Some{d}:
      parse_q_frac_den(neg, n, q_of_pos_nat(d))
    case _ _:
      None{}

def parse_q_int(+neg: Bool, mn: Maybe<&2, Nat>) -> Maybe<&2, B.Q>:
  match mn:
    case None{}:
      None{}
    case Some{n}:
      +raw = N.q_of_nat(n)
      Some{if_b(B.Q, neg, _ => B.Q.neg(raw), _ => raw)}

def parse_q_unsigned_on(+neg: Bool, +body: String, sp: Maybe<&1, String & String>) -> Maybe<&2, B.Q>:
  match sp:
    case Some{(ns, ds)}:
      parse_q_frac_pair(neg, Nat.read(String.trim(ns)), Nat.read(String.trim(ds)))
    case None{}:
      parse_q_int(neg, Nat.read(body))

def parse_q_unsigned(+neg: Bool, +body: String) -> Maybe<&2, B.Q>:
  parse_q_unsigned_on(neg, body, Http.split_first_char(body, 47))

def parse_q(raw: String) -> Maybe<&2, B.Q>:
  +s = String.trim(raw)
  if_b(Maybe<&2, B.Q>, String.is_empty(s),
    _ => None{},
    _ => if_b(Maybe<&2, B.Q>, String.starts_with(s, "-"),
      _ => parse_q_unsigned(True{}, String.trim(String.drop(s, 1n))),
      _ => if_b(Maybe<&2, B.Q>, String.starts_with(s, "+"),
        _ => parse_q_unsigned(False{}, String.trim(String.drop(s, 1n))),
        _ => parse_q_unsigned(False{}, s))))

def q_to_posq_norm(q: B.Q) -> Maybe<&2, B.PosQ>:
  match q:
    case B.Q{B.Z{B.BP{p}, B.BZ{}}, d}:
      Some{B.PosQ{p, d}}
    case _:
      None{}

def q_to_posq(q: B.Q) -> Maybe<&2, B.PosQ>:
  q_to_posq_norm(GM.q_reduce(q))

# Arbitrary-precision `B.Pos` -> `U32` saturated at `cap` (overflow-proof).
def pos_to_u32_cap(p: B.Pos, +cap: U32) -> U32:
  match p:
    case B.P1{}:
      U32.min(1, cap)
    case B.P0{q}:
      +sub = pos_to_u32_cap(q, cap)
      if_b(U32, U32.is_ge(sub, cap),
        _ => cap,
        _ => U32.min(U32.add(sub, sub), cap))
    case B.PI{q}:
      +sub = pos_to_u32_cap(q, cap)
      if_b(U32, U32.is_ge(sub, cap),
        _ => cap,
        _ => U32.min(U32.add(U32.add(sub, sub), 1), cap))

def bnat_to_u32_cap(k: B.BNat, +cap: U32) -> U32:
  match k:
    case B.BZ{}:
      0
    case B.BP{p}:
      pos_to_u32_cap(p, cap)

def q_to_u32_clamped_norm(q: B.Q, +lo: U32, +hi: U32) -> U32:
  match q:
    case B.Q{B.Z{B.BP{p}, B.BZ{}}, d}:
      HT.with_pair(B.BNat, B.BNat, U32, Renderer.pos_divmod(p, d),
        quot => _rem => U32.max(lo, bnat_to_u32_cap(quot, hi)))
    case _:
      lo

def q_to_u32_clamped(q: B.Q, +lo: U32, +hi: U32) -> U32:
  q_to_u32_clamped_norm(GM.q_reduce(q), lo, hi)

# Rewrites `import ../../kernel/` emitted by `tools/emitter.bend`
# into `import ../kernel/` so certificates written under `hypertui_proofs/`
# resolve directly to `./kernel/*.bend` when checked by `bend --check-only`.
def rewrite_cert_import_line(+line: String) -> String:
  if_b(String, String.starts_with(line, "import ../../kernel/"),
    _ => "import ../kernel/" ++ String.drop(line, 20n),
    _ => line)

def rewrite_cert_import_lines(ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{rewrite_cert_import_line(h), rewrite_cert_import_lines(t)}

def rewrite_cert_imports(src: String) -> String:
  String.join(rewrite_cert_import_lines(String.lines(src)), "\n") ++ "\n"

def is_alnum_char(+c: Char) -> Bool:
  +u = Char.to_u32(c)
  Bool.or(
    Bool.and(U32.is_ge(u, 97), U32.is_le(u, 122)),
    Bool.or(
      Bool.and(U32.is_ge(u, 65), U32.is_le(u, 90)),
      Bool.and(U32.is_ge(u, 48), U32.is_le(u, 57))))

def sanitize_filename(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+c, t}:
      +out_c = if_b(Char, is_alnum_char(c), _ => c, _ => '_')
      SCon{out_c, sanitize_filename(t)}

def json_escape_char(+c: Char, +rest: String) -> String:
  +u = Char.to_u32(c)
  if_b(String, U32.is_eq(u, 34), _ => "\\\"" ++ rest, _ =>
  if_b(String, U32.is_eq(u, 92), _ => "\\\\" ++ rest, _ =>
  if_b(String, U32.is_eq(u, 10), _ => "\\n" ++ rest, _ =>
  if_b(String, U32.is_eq(u, 13), _ => "\\r" ++ rest, _ =>
  if_b(String, U32.is_eq(u, 9),  _ => "\\t" ++ rest, _ =>
  SCon{c, rest})))))

def json_escape(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{c, t}:
      json_escape_char(c, json_escape(t))

def json_str_lit(s: String) -> String:
  "\"" ++ json_escape(s) ++ "\""

# ----------------------------------------------------------------------------
# 2. Shell & Graph Preset Parsers
# ----------------------------------------------------------------------------

type ShellSpec is Data:
  ShellSpec{name: String, q: B.HQ, norm: B.PosQ}

def parse_breaker_nat(mn: Maybe<&2, Nat>) -> Maybe<&2, ShellSpec>:
  match mn:
    case None{}:
      None{}
    case Some{+m}:
      +q = {B.HQ{N.q_of_nat(m), B.Q.one(), B.Q.zero(), B.Q.zero()} : B.HQ}
      +p = B.PosQ.of_pos(B.Pos.of_nat_succ(Nat.mul(m, m)))
      Some{ShellSpec{"breaker(" ++ Nat.show(m) ++ ")", q, p}}

def parse_quad_hq_finish(+q: B.HQ, mp: Maybe<&2, B.PosQ>) -> Maybe<&2, ShellSpec>:
  match mp:
    case None{}:
      None{}
    case Some{p}:
      Some{ShellSpec{hq_pretty(q), q, p}}

def parse_quad_hq_vals(
  mw: Maybe<&2, B.Q>,
  mx: Maybe<&2, B.Q>,
  my: Maybe<&2, B.Q>,
  mz: Maybe<&2, B.Q>
) -> Maybe<&2, ShellSpec>:
  match mw mx my mz:
    case Some{w} Some{x} Some{y} Some{z}:
      +q = {B.HQ{w, x, y, z} : B.HQ}
      parse_quad_hq_finish(q, q_to_posq(B.HQ.norm_sq(q)))
    case _ _ _ _:
      None{}

def parse_quad_hq(parts: List<&2, String>) -> Maybe<&2, ShellSpec>:
  match parts:
    case Con{sw, Con{sx, Con{sy, Con{sz, Nil{}}}}}:
      parse_quad_hq_vals(parse_q(sw), parse_q(sx), parse_q(sy), parse_q(sz))
    case _:
      None{}

def parse_shell(raw: String) -> Maybe<&2, ShellSpec>:
  +s = String.trim(raw)
  +low = String.to_lower(s)
  if_b(Maybe<&2, ShellSpec>, String.eq(low, "t3"),
    _ => Some{ShellSpec{"T3", S.q_prime3(), S.p_three()}},
  _ => if_b(Maybe<&2, ShellSpec>, String.eq(low, "t5"),
    _ => Some{ShellSpec{"T5", S.q_prime5(), S.p_five()}},
  _ => if_b(Maybe<&2, ShellSpec>, String.eq(low, "t5b"),
    _ => Some{ShellSpec{"T5b", B.HQ{B.Q.two(), B.Q.one(), B.Q.zero(), B.Q.zero()}, S.p_five()}},
  _ => if_b(Maybe<&2, ShellSpec>, String.eq(low, "t7"),
    _ => Some{ShellSpec{"T7", S.q_prime7(), S.p_seven()}},
  _ => if_b(Maybe<&2, ShellSpec>, String.eq(low, "t11"),
    _ => Some{ShellSpec{"T11", B.HQ{B.Q.three(), B.Q.one(), B.Q.one(), B.Q.zero()}, B.PosQ.of_pos(B.Pos.of_nat_succ(10n))}},
  _ => if_b(Maybe<&2, ShellSpec>, String.eq(low, "t13"),
    _ => Some{ShellSpec{"T13", B.HQ{B.Q.three(), B.Q.two(), B.Q.zero(), B.Q.zero()}, B.PosQ.of_pos(B.Pos.of_nat_succ(12n))}},
  _ => if_b(Maybe<&2, ShellSpec>, Bool.and(String.starts_with(low, "breaker("), String.ends_with(low, ")")),
    _ =>
      +inner = String.drop(low, 8n)
      +digits = String.reverse(String.drop(String.reverse(inner), 1n))
      parse_breaker_nat(Nat.read(String.trim(digits))),
  _ => parse_quad_hq(String.split(s, ',')))))))))

def parse_volume_mode(raw: String) -> Maybe<&2, Gr.VolumeMode>:
  +low = String.to_lower(String.trim(raw))
  if_b(Maybe<&2, Gr.VolumeMode>, Bool.or(String.is_empty(low), String.eq(low, "degree")),
    _ => Some{Gr.VolDegree{}},
  _ => if_b(Maybe<&2, Gr.VolumeMode>, String.eq(low, "unit"),
    _ => Some{Gr.VolUnit{}},
    _ => None{}))

def volume_mode_str(m: Gr.VolumeMode) -> String:
  match m:
    case Gr.VolDegree{}:
      "degree"
    case Gr.VolUnit{}:
      "unit"

def parse_bridge_mode(raw: String) -> Maybe<&2, GM.BridgeMode>:
  +low = String.to_lower(String.trim(raw))
  if_b(Maybe<&2, GM.BridgeMode>, Bool.or(String.is_empty(low), String.eq(low, "matching")),
    _ => Some{GM.BridgeMatching{}},
  _ => if_b(Maybe<&2, GM.BridgeMode>, String.eq(low, "single"),
    _ => Some{GM.BridgeSingle{}},
  _ => if_b(Maybe<&2, GM.BridgeMode>, String.eq(low, "all"),
    _ => Some{GM.BridgeAll{}},
    _ => None{})))

def parse_family_n(mn: Maybe<&2, Nat>, +min_n: Nat, +max_n: Nat) -> Maybe<&2, Nat>:
  match mn:
    case None{}:
      None{}
    case Some{+n}:
      if_b(Maybe<&2, Nat>, Bool.and(Nat.is_ge(n, min_n), Nat.is_le(n, max_n)),
        _ => Some{n},
        _ => None{})

def build_K_opt(mn: Maybe<&2, Nat>, mode: Gr.VolumeMode) -> Maybe<&2, Gr.Graph>:
  match mn:
    case None{}: None{}
    case Some{n}: Some{Gr.graph_K(n, mode)}

def build_C_opt(mn: Maybe<&2, Nat>, mode: Gr.VolumeMode) -> Maybe<&2, Gr.Graph>:
  match mn:
    case None{}: None{}
    case Some{n}: Some{Gr.graph_C(n, mode)}

def build_P_opt(mn: Maybe<&2, Nat>, mode: Gr.VolumeMode) -> Maybe<&2, Gr.Graph>:
  match mn:
    case None{}: None{}
    case Some{n}: Some{Gr.graph_P(n, mode)}

def parse_preset_graph(raw: String, +mode: Gr.VolumeMode) -> Maybe<&2, Gr.Graph>:
  +low = String.to_lower(String.trim(raw))
  if_b(Maybe<&2, Gr.Graph>, String.eq(low, "barbell3"),
    _ => Some{Gr.graph_barbell3(mode)},
  _ => if_b(Maybe<&2, Gr.Graph>, String.eq(low, "diamond"),
    _ => Some{Gr.graph_diamond(mode)},
  _ => if_b(Maybe<&2, Gr.Graph>, String.eq(low, "paw"),
    _ => Some{Gr.graph_paw(mode)},
  _ => if_b(Maybe<&2, Gr.Graph>, String.starts_with(low, "k"),
    _ => build_K_opt(parse_family_n(Nat.read(String.drop(low, 1n)), 2n, 10n), mode),
  _ => if_b(Maybe<&2, Gr.Graph>, String.starts_with(low, "c"),
    _ => build_C_opt(parse_family_n(Nat.read(String.drop(low, 1n)), 3n, 10n), mode),
  _ => if_b(Maybe<&2, Gr.Graph>, String.starts_with(low, "p"),
    _ => build_P_opt(parse_family_n(Nat.read(String.drop(low, 1n)), 2n, 10n), mode),
    _ => None{}))))))

# ----------------------------------------------------------------------------
# 3. Live Stateful Physics Engine State (`SpinRecord`, `WorldState`)
# ----------------------------------------------------------------------------

type SpinRecord is Data:
  SpinRecord{action: String, bloch: B.HQ}

type WorldState is Data:
  WorldState{
    spin_steps: List<&2, SpinRecord>,
    spacetime_q: B.HQ,
    spacetime_norm: B.PosQ,
    active_graph: Gr.Graph,
    last_notice: String,
    ledger: List<&2, Em.CertResult>
  }

def initial_bloch() -> B.HQ:
  B.HQ{B.Q.zero(), B.Q.zero(), B.Q.zero(), B.Q.one()}

def initial_world_state() -> WorldState:
  WorldState{
    [SpinRecord{"init spin(0, 0, 1)", initial_bloch()}],
    S.q_prime7(),
    S.p_seven(),
    Gr.graph_K(4n, Gr.VolDegree{}),
    "",
    Nil{}
  }

def spin_last_go(rest: List<&2, SpinRecord>, cur: SpinRecord) -> SpinRecord:
  match rest:
    case Nil{}:
      cur
    case Con{h, t}:
      spin_last_go(t, h)

def current_spin_record(steps: List<&2, SpinRecord>) -> SpinRecord:
  match steps:
    case Nil{}:
      SpinRecord{"init spin(0, 0, 1)", initial_bloch()}
    case Con{h, t}:
      spin_last_go(t, h)

def spin_record_bloch(rec: SpinRecord) -> B.HQ:
  SpinRecord{_, v} = rec
  v

def current_bloch(st: WorldState) -> B.HQ:
  WorldState{steps, _, _, _, _, _} = st
  spin_record_bloch(current_spin_record(steps))

def world_with_notice(st: WorldState, notice: String) -> WorldState:
  WorldState{steps, sq, sp, g, _, ledger} = st
  WorldState{steps, sq, sp, g, notice, ledger}

def world_set_spin(st: WorldState, steps2: List<&2, SpinRecord>, notice: String) -> WorldState:
  WorldState{_, sq, sp, g, _, ledger} = st
  WorldState{steps2, sq, sp, g, notice, ledger}

def world_append_spin(st: WorldState, rec: SpinRecord, notice: String) -> WorldState:
  WorldState{steps, sq, sp, g, _, ledger} = st
  WorldState{List.append(&2, SpinRecord, steps, [rec]), sq, sp, g, notice, ledger}

def world_set_spacetime(st: WorldState, q: B.HQ, p: B.PosQ, notice: String) -> WorldState:
  WorldState{steps, _, _, g, _, ledger} = st
  WorldState{steps, q, p, g, notice, ledger}

def world_set_graph(st: WorldState, g2: Gr.Graph, notice: String) -> WorldState:
  WorldState{steps, sq, sp, _, _, ledger} = st
  WorldState{steps, sq, sp, g2, notice, ledger}

def ledger_pass_count(xs: List<&2, Em.CertResult>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Em.CertResult{_, _, True{}, _}, t}:
      1n+ledger_pass_count(t)
    case Con{Em.CertResult{_, _, False{}, _}, t}:
      ledger_pass_count(t)

def ledger_has_pass(xs: List<&2, Em.CertResult>, +target: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Em.CertResult{name, _, ok, _}, t}:
      if_b(Bool, Bool.and(ok, String.eq(name, target)),
        _ => True{},
        _ => ledger_has_pass(t, target))

def ledger_filter_out(xs: List<&2, Em.CertResult>, +target: String) -> List<&2, Em.CertResult>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Em.CertResult{+name, path, ok, out}, +t}:
      if_b(List<&2, Em.CertResult>, String.eq(name, target),
        _ => ledger_filter_out(t, target),
        _ => Con{Em.CertResult{name, path, ok, out}, ledger_filter_out(t, target)})

def ledger_record(xs: List<&2, Em.CertResult>, +cert: Em.CertResult) -> List<&2, Em.CertResult>:
  +kept = ledger_filter_out(xs, Em.CertResult.name(cert))
  List.append(&2, Em.CertResult, kept, [cert])

# ----------------------------------------------------------------------------
# 4. Exact Rational Visual Projections (Bloch, 4-Axis, Graph, Confluence)
# ----------------------------------------------------------------------------

# Exact rational isometric projection matching `Renderer.render_spin_svg` axes:
#   origin = (265, 290), R = 175:
#     px = 265 + 148*x - 93*y
#     py = 290 - 161*z - 33*x - 53*y
def project_bloch_px(v: B.HQ) -> U32 & U32:
  B.HQ{_, +x, +y, +z} = v
  +px_q = B.Q.sub(
    B.Q.add(N.q_of_nat(265n), B.Q.mul(N.q_of_nat(148n), x)),
    B.Q.mul(N.q_of_nat(93n), y))
  +py_q = B.Q.sub(
    B.Q.sub(
      B.Q.sub(N.q_of_nat(290n), B.Q.mul(N.q_of_nat(161n), z)),
      B.Q.mul(N.q_of_nat(33n), x)),
    B.Q.mul(N.q_of_nat(53n), y))
  (q_to_u32_clamped(px_q, 90, 440), q_to_u32_clamped(py_q, 105, 475))

def spin_record_to_frame(rec: SpinRecord) -> Renderer.SpinFrameStep:
  SpinRecord{label, +v} = rec
  B.HQ{_, x, y, z} = v
  HT.with_pair(U32, U32, Renderer.SpinFrameStep, project_bloch_px(v),
    px => py => Renderer.SpinFrameStep{
      label,
      Renderer.q_to_str(x),
      Renderer.q_to_str(y),
      Renderer.q_to_str(z),
      px,
      py
    })

def spin_records_to_frames(rs: List<&2, SpinRecord>) -> List<&2, Renderer.SpinFrameStep>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{spin_record_to_frame(h), spin_records_to_frames(t)}

# Exact `AxisBar` builder for `Renderer.render_four_axis_svg` (`y_zero = 296`, `scale = 160`).
def make_axis_bar(label: String, +qi: B.HQ, +p: B.PosQ) -> Renderer.AxisBar:
  +lam = GM.q_reduce(S.compass_eig(qi, p))
  +pos = B.Q.dec_le(B.Q.zero(), lam)
  +mag = if_b(B.Q, pos, _ => lam, _ => B.Q.neg(lam))
  +h = q_to_u32_clamped(B.Q.mul(mag, N.q_of_nat(160n)), 3, 160)
  +by = if_b(U32, pos, _ => Renderer.u32_sub_clamp(296, h), _ => 296)
  Renderer.AxisBar{label, hq_pretty(qi), Renderer.q_to_str(lam), by, h, pos}

def four_axis_bars(+q: B.HQ, +p: B.PosQ) -> List<&2, Renderer.AxisBar>:
  [
    make_axis_bar("w-time", q, p),
    make_axis_bar("x-time", S.rot_x(q), p),
    make_axis_bar("y-time", S.rot_y(q), p),
    make_axis_bar("z-time", S.rot_z(q), p)
  ]

# Exact 24-point circle lookup centered at (261, 296), radius 135 (left graph panel).
def circle24_pt(+slot: U32) -> U32 & U32:
  +s = U32.mod(slot, 24)
  if_b(U32 & U32, U32.is_eq(s, 0),  _ => (396, 296), _ =>
  if_b(U32 & U32, U32.is_eq(s, 1),  _ => (391, 331), _ =>
  if_b(U32 & U32, U32.is_eq(s, 2),  _ => (378, 364), _ =>
  if_b(U32 & U32, U32.is_eq(s, 3),  _ => (356, 391), _ =>
  if_b(U32 & U32, U32.is_eq(s, 4),  _ => (329, 413), _ =>
  if_b(U32 & U32, U32.is_eq(s, 5),  _ => (296, 426), _ =>
  if_b(U32 & U32, U32.is_eq(s, 6),  _ => (261, 431), _ =>
  if_b(U32 & U32, U32.is_eq(s, 7),  _ => (226, 426), _ =>
  if_b(U32 & U32, U32.is_eq(s, 8),  _ => (193, 413), _ =>
  if_b(U32 & U32, U32.is_eq(s, 9),  _ => (166, 391), _ =>
  if_b(U32 & U32, U32.is_eq(s, 10), _ => (144, 364), _ =>
  if_b(U32 & U32, U32.is_eq(s, 11), _ => (131, 331), _ =>
  if_b(U32 & U32, U32.is_eq(s, 12), _ => (126, 296), _ =>
  if_b(U32 & U32, U32.is_eq(s, 13), _ => (131, 261), _ =>
  if_b(U32 & U32, U32.is_eq(s, 14), _ => (144, 228), _ =>
  if_b(U32 & U32, U32.is_eq(s, 15), _ => (166, 201), _ =>
  if_b(U32 & U32, U32.is_eq(s, 16), _ => (193, 179), _ =>
  if_b(U32 & U32, U32.is_eq(s, 17), _ => (226, 166), _ =>
  if_b(U32 & U32, U32.is_eq(s, 18), _ => (261, 161), _ =>
  if_b(U32 & U32, U32.is_eq(s, 19), _ => (296, 166), _ =>
  if_b(U32 & U32, U32.is_eq(s, 20), _ => (329, 179), _ =>
  if_b(U32 & U32, U32.is_eq(s, 21), _ => (356, 201), _ =>
  if_b(U32 & U32, U32.is_eq(s, 22), _ => (378, 228), _ =>
  (391, 261))))))))))))))))))))))))

def graph_node_pos(+i: Nat, +n: Nat) -> U32 & U32:
  if_b(U32 & U32, Nat.is_le(n, 1n),
    _ => (261, 296),
  _ => if_b(U32 & U32, Nat.is_eq(n, 2n),
    _ => if_b(U32 & U32, Nat.is_eq(i, 0n), _ => (144, 296), _ => (378, 296)),
  _ =>
    +nu = U32.from_nat(n)
    +iu = U32.from_nat(i)
    +slot = U32.add(15, U32.div(U32.mul(iu, 24), nu))
    circle24_pt(slot)))

def build_graph_nodes_go(
  vols: List<&2, B.Q>,
  +idx: Nat,
  +n: Nat,
  +mask: Nat
) -> List<&2, Renderer.GraphNodeVis>:
  match vols:
    case Nil{}:
      Nil{}
    case Con{vol, rest}:
      HT.with_pair(U32, U32, List<&2, Renderer.GraphNodeVis>, graph_node_pos(idx, n),
        px => py => Con{
          Renderer.GraphNodeVis{
            idx,
            "v=" ++ Renderer.q_to_str(vol),
            px,
            py,
            N.nat_bit(idx, mask)
          },
          build_graph_nodes_go(rest, 1n+idx, n, mask)
        })

def build_graph_edges_go(
  edges: List<&2, Gr.Edge>,
  +n: Nat,
  +mask: Nat
) -> List<&2, Renderer.GraphEdgeVis>:
  match edges:
    case Nil{}:
      Nil{}
    case Con{Gr.Edge{+u, +v, w}, rest}:
      HT.with_pair(U32, U32, List<&2, Renderer.GraphEdgeVis>, graph_node_pos(u, n),
        x1 => y1 => HT.with_pair(U32, U32, List<&2, Renderer.GraphEdgeVis>, graph_node_pos(v, n),
          x2 => y2 =>
            +is_cut = Bool.xor(N.nat_bit(u, mask), N.nat_bit(v, mask))
            Con{
              Renderer.GraphEdgeVis{x1, y1, x2, y2, Renderer.q_to_str(w), is_cut},
              build_graph_edges_go(rest, n, mask)
            }))

def nat_list_str_go(xs: List<&2, Nat>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{Nat.show(h), nat_list_str_go(t)}

def format_nat_list(xs: List<&2, Nat>) -> String:
  "[" ++ String.join(nat_list_str_go(xs), ", ") ++ "]"

def format_multiset_list_go(xss: List<&2, List<&2, Nat>>) -> List<&2, String>:
  match xss:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{format_nat_list(h), format_multiset_list_go(t)}

def format_multiset_list(xss: List<&2, List<&2, Nat>>) -> String:
  "[" ++ String.join(format_multiset_list_go(xss), ", ") ++ "]"

def nth_multiset_str(xss: List<&2, List<&2, Nat>>, idx: Nat) -> String:
  match xss idx:
    case Nil{} _:
      "[]"
    case Con{h, _} 0n:
      format_nat_list(h)
    case Con{_, t} 1n+p:
      nth_multiset_str(t, p)

def render_summary_banner_svg(
  title: String,
  subtitle: String,
  line1: String,
  line2: String,
  line3: String,
  certified: Bool
) -> String:
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"960\" height=\"260\" viewBox=\"0 0 960 260\">\n",
    "<rect width=\"960\" height=\"260\" rx=\"14\" fill=\"#0b0f17\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"42\" fill=\"#e6edf3\" font-family=\"", Renderer.font_sans(),
    "\" font-size=\"20\" font-weight=\"700\">", Renderer.svg_escape(title), "</text>\n",
    Renderer.render_badge(684, 18, certified, "#1f6feb", "#58a6ff", "ZERO-AXIOM BEND 2 ENGINE"),
    "<text x=\"28\" y=\"72\" fill=\"#94a3b8\" font-family=\"", Renderer.font_sans(),
    "\" font-size=\"13\">", Renderer.svg_escape(subtitle), "</text>\n",
    "<rect x=\"28\" y=\"96\" width=\"904\" height=\"136\" rx=\"12\" fill=\"#111827\" stroke=\"#263244\" stroke-width=\"1.5\"/>\n",
    "<text x=\"48\" y=\"132\" fill=\"#38bdf8\" font-family=\"", Renderer.font_mono(),
    "\" font-size=\"13\" font-weight=\"700\">", Renderer.svg_escape(line1), "</text>\n",
    "<text x=\"48\" y=\"166\" fill=\"#a78bfa\" font-family=\"", Renderer.font_mono(),
    "\" font-size=\"13\" font-weight=\"700\">", Renderer.svg_escape(line2), "</text>\n",
    "<text x=\"48\" y=\"200\" fill=\"#34d399\" font-family=\"", Renderer.font_mono(),
    "\" font-size=\"13\" font-weight=\"700\">", Renderer.svg_escape(line3), "</text>\n",
    "</svg>"
  ])

# ----------------------------------------------------------------------------
# 5. Canonical Action Specs & World Page Builders (All 6 HyperTUI Worlds)
# ----------------------------------------------------------------------------

def home_actions() -> List<&2, HT.ActionSpec>:
  [
    HT.ActionSpec{
      "reset_session",
      "Reset live Theory of N HyperTUI state to defaults",
      "/action/home/reset_session",
      Nil{}
    }
  ]

def spin_actions() -> List<&2, HT.ActionSpec>:
  [
    HT.ActionSpec{
      "kick",
      "Apply exact 12-term A_4 Hurwitz compass shell kick (S.compass_shell)",
      "/action/spin/kick",
      [
        HT.FieldSchema{"shell", "string", "Shell: T3, T5, T5b, T7, T11, T13, breaker(M), or w,x,y,z", True{}}
      ]
    },
    HT.ActionSpec{
      "reset",
      "Reset Bloch spin vector (defaults to (0, 0, 1))",
      "/action/spin/reset",
      [
        HT.FieldSchema{"x", "string", "Optional rational x coordinate (default 0)", False{}},
        HT.FieldSchema{"y", "string", "Optional rational y coordinate (default 0)", False{}},
        HT.FieldSchema{"z", "string", "Optional rational z coordinate (default 1)", False{}}
      ]
    }
  ]

def spacetime_actions() -> List<&2, HT.ActionSpec>:
  [
    HT.ActionSpec{
      "probe",
      "Probe 4D -> 1+3 cyclic time-axis eigenvalues for a quaternion shell",
      "/action/spacetime/probe",
      [
        HT.FieldSchema{"shell", "string", "Shell: T3, T5, T7, breaker(M), or w,x,y,z", True{}}
      ]
    },
    HT.ActionSpec{
      "certify_4axis",
      "Synthesize hypertui_proofs/four_axis.bend and verify live with bend --check-only",
      "/action/spacetime/certify_4axis",
      Nil{}
    }
  ]

def graph_actions() -> List<&2, HT.ActionSpec>:
  [
    HT.ActionSpec{
      "load",
      "Load a preset graph into the spatial mitosis lab",
      "/action/graph/load",
      [
        HT.FieldSchema{"name", "string", "Preset: K2..K6, C4..C6, P2..P6, barbell3, diamond, paw", True{}},
        HT.FieldSchema{"mode", "string", "Volume mode: degree (default) or unit", False{}}
      ]
    },
    HT.ActionSpec{
      "couple",
      "Couple two preset graphs across a weighted bridge",
      "/action/graph/couple",
      [
        HT.FieldSchema{"g1", "string", "First preset graph (e.g. K2, K3, K4, C4, P4, diamond, paw)", True{}},
        HT.FieldSchema{"g2", "string", "Second preset graph", True{}},
        HT.FieldSchema{"weight", "string", "Exact rational bridge weight (default 1, e.g. 1/2, 2)", False{}},
        HT.FieldSchema{"bridge", "string", "Bridge topology: matching (default), single, or all", False{}},
        HT.FieldSchema{"mode", "string", "Volume mode: degree (default) or unit", False{}}
      ]
    },
    HT.ActionSpec{
      "certify_birth",
      "Synthesize and verify universal ∀β Bend 2 proof of β*(G)",
      "/action/graph/certify_birth",
      Nil{}
    }
  ]

def category_actions() -> List<&2, HT.ActionSpec>:
  [
    HT.ActionSpec{
      "certify_fusion",
      "Synthesize and verify universal two-prime fusion Bend 2 proof",
      "/action/category/certify_fusion",
      Nil{}
    }
  ]

def ledger_actions() -> List<&2, HT.ActionSpec>:
  Nil{}

def world_actions_for(+world: String) -> List<&2, HT.ActionSpec>:
  if_b(List<&2, HT.ActionSpec>, String.eq(world, "home"), _ => home_actions(), _ =>
  if_b(List<&2, HT.ActionSpec>, String.eq(world, "spin"), _ => spin_actions(), _ =>
  if_b(List<&2, HT.ActionSpec>, String.eq(world, "spacetime"), _ => spacetime_actions(), _ =>
  if_b(List<&2, HT.ActionSpec>, String.eq(world, "graph"), _ => graph_actions(), _ =>
  if_b(List<&2, HT.ActionSpec>, String.eq(world, "category"), _ => category_actions(), _ =>
  if_b(List<&2, HT.ActionSpec>, String.eq(world, "ledger"), _ => ledger_actions(), _ =>
  Nil{}))))))

def lookup_action_spec(+world: String, +action: String) -> Maybe<&2, HT.ActionSpec>:
  HT.find_action_in_list(world_actions_for(world), action)

type PageWithVisual is Data:
  PageWithVisual{page: HT.Page, svg: String}

def pv_page(pv: PageWithVisual) -> HT.Page:
  PageWithVisual{page, _} = pv
  page

def notice_prefix(+notice: String) -> String:
  if_b(String, String.is_empty(notice), _ => "", _ => "Notice: " ++ notice ++ "\n\n")

def format_beta_opt(mb: Maybe<&2, B.Q>) -> String:
  match mb:
    case None{}:
      "+inf (disconnected)"
    case Some{b}:
      Renderer.q_to_str(b)

def format_spin_lines(rs: List<&2, SpinRecord>, +idx: Nat) -> List<&2, String>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{SpinRecord{act, v}, t}:
      +row = "  s" ++ Nat.show(idx) ++ ": " ++ act ++ " -> " ++ bloch_pretty(v)
      Con{row, format_spin_lines(t, 1n+idx)}

def format_axis_line(label: String, +qi: B.HQ, +p: B.PosQ) -> String:
  +lam = GM.q_reduce(S.compass_eig(qi, p))
  +gap = GM.q_reduce(S.compass_gap(qi, p))
  "  " ++ label ++ ": q=" ++ hq_pretty(qi)
    ++ " -> λ = " ++ Renderer.q_to_str(lam)
    ++ "  (gap μ = " ++ Renderer.q_to_str(gap) ++ ")"

def format_cut_summary(+n: Nat, mc: Maybe<&2, GM.CutInfo>) -> String:
  match mc:
    case None{}:
      "No nontrivial bipartition (n < 2)"
    case Some{GM.CutInfo{+mask, vA, vB, wCut, _}}:
      +a_str = format_nat_list(GM.mask_verts_A(n, mask))
      +b_str = format_nat_list(GM.mask_verts_B(n, mask))
      "A=" ++ a_str ++ " | B=" ++ b_str
        ++ " (vA=" ++ Renderer.q_to_str(vA)
        ++ ", vB=" ++ Renderer.q_to_str(vB)
        ++ ", wCut=" ++ Renderer.q_to_str(wCut) ++ ")"

def cut_mask_or_one(mc: Maybe<&2, GM.CutInfo>) -> Nat:
  match mc:
    case None{}:
      1n
    case Some{GM.CutInfo{mask, _, _, _, _}}:
      mask

def first_line_head(ls: List<&2, String>) -> String:
  match ls:
    case Nil{}:
      ""
    case Con{h, _}:
      String.trim(h)

def first_line_trim(s: String) -> String:
  first_line_head(String.lines(String.trim(s)))

def format_ledger_entries(xs: List<&2, Em.CertResult>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Em.CertResult{name, path, ok, out}, t}:
      +tag = if_b(String, ok, _ => "PASS", _ => "FAIL")
      +row = "  [" ++ tag ++ "] " ++ name ++ "\n         file: " ++ path
        ++ "\n         check: " ++ first_line_trim(out)
      Con{row, format_ledger_entries(t)}

# 1. `n://home`
def render_home_world(+st: WorldState) -> PageWithVisual:
  WorldState{+steps, +sq, +sp, +g, +notice, +ledger} = st
  +v = current_bloch(st)
  +step_count = Nat.sub(List.length(&2, SpinRecord, steps), 1n)
  +gname = Gr.graph_name(g)
  +gmode = volume_mode_str(Gr.graph_mode(g))
  +bstr = format_beta_opt(GM.birth_beta(g))
  +passed = ledger_pass_count(ledger)
  +total = List.length(&2, Em.CertResult, ledger)
  +text = notice_prefix(notice) ++ String.join([
    "Pure Zero-Axiom Bend 2 HyperTUI Physics Inspector & Live Prover",
    "Spin kicks: " ++ Nat.show(step_count) ++ " | Current Bloch: " ++ bloch_pretty(v),
    "Spacetime probe: q = " ++ hq_pretty(sq) ++ " (N(q) = " ++ posq_to_str(sp) ++ ")",
    "Active graph: " ++ gname ++ " (" ++ gmode ++ ") | Exact β*(G) = " ++ bstr,
    "Certified Bend 2 proofs: " ++ Nat.show(passed) ++ "/" ++ Nat.show(total),
    "",
    "WORLDS:",
    "  n://home       — live state overview, world directory, ledger pass count",
    "  n://spin       — 3D Bloch spin ball & exact 12-term A_4 Hurwitz shell kicks",
    "  n://spacetime  — 4D -> 1+3 cyclic time-axis symmetry breaking & live cert",
    "  n://graph      — spatial cubic mitosis, graph coupling, exact β*(G) & cert",
    "  n://category   — spatial FTA non-confluence (P4@3/2, paw@2) & rewrite prover",
    "  n://ledger     — session zero-axiom Bend 2 certificate ledger"
  ], "\n")
  +svg = render_summary_banner_svg(
    "Theory of N — HyperTUI Physics Inspector & Prover",
    "100% pure zero-axiom Bend 2 kernel, visual SVG renderer, and live certificate engine",
    "SPIN: Bloch = " ++ bloch_pretty(v) ++ "  (" ++ Nat.show(step_count) ++ " kicks)",
    "SPACETIME: q = " ++ hq_pretty(sq) ++ "  N(q) = " ++ posq_to_str(sp) ++ "  Σλ = 0",
    "GRAPH: " ++ gname ++ " (" ++ gmode ++ ")  β* = " ++ bstr ++ "  |  LEDGER: " ++ Nat.show(passed) ++ "/" ++ Nat.show(total) ++ " PASS",
    Nat.is_gt(passed, 0n))
  PageWithVisual{
    HT.Page{
      "n://home",
      "Theory of N — HyperTUI Physics Engine",
      [HT.TextBlock{text}],
      home_actions()
    },
    svg
  }

# 2. `n://spin`
def render_spin_world(+st: WorldState) -> PageWithVisual:
  WorldState{+steps, _, _, _, +notice, _} = st
  +v = current_bloch(st)
  +nsq = GM.q_reduce(S.pure_norm_sq(v))
  +n_states = List.length(&2, SpinRecord, steps)
  +svg = Renderer.render_spin_svg(
    "Theory of N — 3D Bloch Spin & A_4 Hurwitz Shell Trajectory",
    True{},
    spin_records_to_frames(steps))
  +text = notice_prefix(notice) ++ String.join([
    "Spin World (states=" ++ Nat.show(n_states) ++ ")",
    "Current Bloch vector: " ++ bloch_pretty(v) ++ "  |v|^2 = " ++ Renderer.q_to_str(nsq),
    "Exact rational trajectory:"
  ], "\n") ++ "\n" ++ String.join(format_spin_lines(steps, 0n), "\n")
  PageWithVisual{
    HT.Page{
      "n://spin",
      "Spin World — 3D Bloch Ball & A_4 Shells",
      [
        HT.TextBlock{text},
        HT.ImageBlock{"image/svg+xml", Renderer.base64_encode(svg)}
      ],
      spin_actions()
    },
    svg
  }

# 3. `n://spacetime`
def render_spacetime_world(+st: WorldState) -> PageWithVisual:
  WorldState{_, +q, +p, _, +notice, +ledger} = st
  +cert_ok = ledger_has_pass(ledger, "four_axis_cancellation")
  +sum4 = GM.q_reduce(S.four_axis_eig_sum(q, p))
  +svg = Renderer.render_four_axis_svg(hq_pretty(q), cert_ok, four_axis_bars(q, p))
  +cert_line = if_b(String, cert_ok,
    _ => "Bend 2 certificate: PASS (hypertui_proofs/four_axis.bend)",
    _ => "Bend 2 certificate: not yet run in this session (invoke certify_4axis)")
  +text = notice_prefix(notice) ++ String.join([
    "4D -> 1+3 Spacetime Symmetry-Breaking Lab",
    "Quaternion probe q = " ++ hq_pretty(q) ++ "  N(q) = " ++ posq_to_str(p),
    format_axis_line("w-time", q, p),
    format_axis_line("x-time", S.rot_x(q), p),
    format_axis_line("y-time", S.rot_y(q), p),
    format_axis_line("z-time", S.rot_z(q), p),
    "4-axis eigenvalue sum Σλ = " ++ Renderer.q_to_str(sum4) ++ " (full 4D O(4) average = 0 -> instant amnesia)",
    cert_line
  ], "\n")
  PageWithVisual{
    HT.Page{
      "n://spacetime",
      "Spacetime World — 4D -> 1+3 Symmetry Breaking",
      [
        HT.TextBlock{text},
        HT.ImageBlock{"image/svg+xml", Renderer.base64_encode(svg)}
      ],
      spacetime_actions()
    },
    svg
  }

# 4. `n://graph`
def render_graph_world_on(
  +g: Gr.Graph,
  +notice: String,
  +ledger: List<&2, Em.CertResult>,
  +mb: Maybe<&2, B.Q>,
  +mcut: Maybe<&2, GM.CutInfo>
) -> PageWithVisual:
  +gname = Gr.graph_name(g)
  +gn = Gr.graph_n(g)
  +gedges = Gr.graph_edges(g)
  +gmode = volume_mode_str(Gr.graph_mode(g))
  +edge_cnt = List.length(&2, Gr.Edge, gedges)
  +bstr = format_beta_opt(mb)
  +cut_sum = format_cut_summary(gn, mcut)
  +mask = cut_mask_or_one(mcut)
  +cert_name = "birth_" ++ sanitize_filename(gname)
  +cert_ok = ledger_has_pass(ledger, cert_name)
  +nodes = build_graph_nodes_go(Gr.vertex_volumes(g), 0n, gn, mask)
  +evis = build_graph_edges_go(gedges, gn, mask)
  +svg = Renderer.render_graph_svg(
    "Spatial Mitosis Lab — G = " ++ gname ++ " (" ++ gmode ++ ")",
    bstr,
    cut_sum,
    cert_ok,
    nodes,
    evis)
  +text = notice_prefix(notice) ++ String.join([
    "Spatial Mitosis Lab — G = " ++ gname
      ++ " (n=" ++ Nat.show(gn)
      ++ ", edges=" ++ Nat.show(edge_cnt)
      ++ ", mode=" ++ gmode ++ ")",
    "Exact birth threshold β*(G) = " ++ bstr,
    "Critical cut: " ++ cut_sum
  ], "\n")
  PageWithVisual{
    HT.Page{
      "n://graph",
      "Graph World — Spatial Mitosis & Birth Threshold β*(G)",
      [
        HT.TextBlock{text},
        HT.ImageBlock{"image/svg+xml", Renderer.base64_encode(svg)}
      ],
      graph_actions()
    },
    svg
  }

def render_graph_world(+st: WorldState) -> PageWithVisual:
  WorldState{_, _, _, +g, +notice, +ledger} = st
  HT.with_pair(Maybe<&2, B.Q>, Maybe<&2, GM.CutInfo>, PageWithVisual, GM.birth_threshold(g),
    mb => mcut => render_graph_world_on(g, notice, ledger, mb, mcut))

# 5. `n://category`
def solve_fusion_boundary_live() -> RW.SolveOutcome:
  RW.solve_goal(
    [
      RW.GoalLe{RW.IEConst{B.Q.zero()}, RW.IEVar{0n}},
      RW.GoalLe{
        RW.IEMul{RW.IEConst{B.Q.three()}, RW.IEVar{0n}},
        RW.IEMul{RW.IEConst{B.Q.two()}, RW.IEMul{RW.IEVar{2n}, RW.IEVar{1n}}}
      }
    ],
    RW.GoalLe{
      RW.IEMitosisDiff{RW.IEVar{0n}, RW.IEVar{0n}, RW.IEVar{1n}, RW.IEVar{2n}},
      RW.IEConst{B.Q.zero()}
    })

def solve_four_axis_live() -> RW.SolveOutcome:
  RW.solve_goal(
    Nil{},
    RW.GoalEq{
      RW.IEFourAxisSum{RW.IEVar{0n}, RW.IEVar{1n}, RW.IEVar{2n}, RW.IEVar{3n}},
      RW.IEConst{B.Q.zero()}
    })

def solve_vacuity_gate_live() -> RW.SolveOutcome:
  RW.solve_goal(
    [
      RW.GoalLe{RW.IEVar{0n}, RW.IEConst{B.Q.zero()}},
      RW.GoalLe{RW.IEConst{B.Q.one()}, RW.IEVar{0n}}
    ],
    RW.GoalEq{RW.IEVar{0n}, RW.IEVar{1n}})

def render_category_world(+st: WorldState) -> PageWithVisual:
  WorldState{_, _, _, _, +notice, +ledger} = st
  +p4_branches = GM.mitosis_branch_sizes(4n, Gr.graph_P(4n, Gr.VolDegree{}), GM.q_three_halves())
  +paw_branches = GM.mitosis_branch_sizes(4n, Gr.graph_paw(Gr.VolDegree{}), B.Q.two())
  +p4_str = format_multiset_list(p4_branches)
  +paw_str = format_multiset_list(paw_branches)
  +out_fusion = solve_fusion_boundary_live()
  +out_4axis = solve_four_axis_live()
  +out_vac = solve_vacuity_gate_live()
  +cert_ok = ledger_has_pass(ledger, "two_prime_fusion")
  +b1 = "P4 @ β=3/2 leaf sizes: " ++ nth_multiset_str(p4_branches, 0n)
    ++ " (3 β-prime leaves). Also paw @ β=2 yields "
    ++ Nat.show(List.length(&2, List<&2, Nat>, paw_branches))
    ++ " distinct multisets: " ++ paw_str
  +b2 = "P4 @ β=3/2 leaf sizes: " ++ nth_multiset_str(p4_branches, 1n)
    ++ " (2 β-prime K2 leaves via greedy bisection). Distinct prime factorizations prove non-confluence!"
  +svg = Renderer.render_confluence_svg("P4 (degree) & paw (degree)", "3/2 (P4) | 2 (paw)", b1, b2, cert_ok)
  +text = notice_prefix(notice) ++ String.join([
    "Category Discovery Lab — Spatial FTA Obstruction & Rewrite Prover",
    "",
    "1. Live Spatial FTA Non-Confluence (`GM.mitosis_branch_sizes`):",
    "   P4 (degree) at β = 3/2 -> " ++ p4_str ++ " (" ++ Nat.show(List.length(&2, List<&2, Nat>, p4_branches)) ++ " distinct β-prime multisets)",
    "   paw (degree) at β = 2  -> " ++ paw_str ++ " (" ++ Nat.show(List.length(&2, List<&2, Nat>, paw_branches)) ++ " distinct β-prime multisets)",
    "",
    "2. Live Rewrite + Anti-Vacuity + Positivstellensatz Solver (`RW.solve_goal`):",
    "   [Two-Prime Fusion] 0 <= V, 3*V <= 2*β*g |- MitosisDiff(V,V,g,β) <= 0",
    "     => " ++ RW.SolveOutcome.show(out_fusion),
    "   [4-Axis Symmetry]  |- FourAxisSum(w,x,y,z) == 0",
    "     => " ++ RW.SolveOutcome.show(out_4axis),
    "   [Anti-Vacuity Gate] x <= 0, 1 <= x |- x == y",
    "     => " ++ RW.SolveOutcome.show(out_vac)
  ], "\n")
  PageWithVisual{
    HT.Page{
      "n://category",
      "Category World — Spatial FTA & Rewrite Prover",
      [
        HT.TextBlock{text},
        HT.ImageBlock{"image/svg+xml", Renderer.base64_encode(svg)}
      ],
      category_actions()
    },
    svg
  }

# 6. `n://ledger`
def render_ledger_world(+st: WorldState) -> PageWithVisual:
  WorldState{_, _, _, _, +notice, +ledger} = st
  +passed = ledger_pass_count(ledger)
  +total = List.length(&2, Em.CertResult, ledger)
  +body = if_b(String, Nat.is_eq(total, 0n),
    _ => "No Bend 2 certificates verified in this session yet.\nInvoke certify_4axis (n://spacetime), certify_birth (n://graph), or certify_fusion (n://category).",
    _ => String.join(format_ledger_entries(ledger), "\n"))
  +text = notice_prefix(notice) ++ String.join([
    "Zero-Axiom Bend 2 Certificate Ledger (" ++ Nat.show(passed) ++ "/" ++ Nat.show(total) ++ " passed)",
    "",
    body
  ], "\n")
  +svg = render_summary_banner_svg(
    "Zero-Axiom Bend 2 Certificate Ledger",
    "Every certificate below was synthesized in pure Bend 2 and checked live by bend --check-only",
    "PASSED: " ++ Nat.show(passed) ++ " / " ++ Nat.show(total) ++ " certificates",
    "VERIFIER: " ++ bend_bin_path() ++ " --check-only",
    "TARGETS: hypertui_proofs/four_axis.bend · birth_<G>.bend · two_prime_fusion.bend",
    Bool.and(Nat.is_gt(total, 0n), Nat.is_eq(passed, total)))
  PageWithVisual{
    HT.Page{
      "n://ledger",
      "Certificate Ledger — Zero-Axiom Bend 2 Proofs",
      [HT.TextBlock{text}],
      ledger_actions()
    },
    svg
  }

def render_world(st: WorldState, route: HT.Route) -> PageWithVisual:
  match route:
    case HT.RouteHome{}:
      render_home_world(st)
    case HT.RouteSpin{}:
      render_spin_world(st)
    case HT.RouteSpacetime{}:
      render_spacetime_world(st)
    case HT.RouteGraph{}:
      render_graph_world(st)
    case HT.RouteCategory{}:
      render_category_world(st)
    case HT.RouteLedger{}:
      render_ledger_world(st)
    case _:
      render_home_world(st)

# ----------------------------------------------------------------------------
# 6. Live State Transitions & Proof Synthesis Actions (Pure + IO)
# ----------------------------------------------------------------------------

def cut_infos_to_specs(cs: List<&2, GM.CutInfo>) -> List<&2, Em.CutSpec>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{GM.CutInfo{_, vA, vB, wCut, Some{bc}}, t}:
      Con{Em.CutSpec{vA, vB, wCut, bc}, cut_infos_to_specs(t)}
    case Con{GM.CutInfo{_, _, _, _, None{}}, t}:
      cut_infos_to_specs(t)

def record_cert_and_redirect(
  +st: WorldState,
  +next_uri: String,
  +cert: Em.CertResult
) -> WorldState & HT.ActionReply:
  WorldState{steps, sq, sp, g, _, ledger} = st
  +tag = if_b(String, Em.CertResult.ok(cert), _ => "PASS", _ => "FAIL")
  +msg = "Bend 2 cert [" ++ tag ++ "] " ++ Em.CertResult.name(cert)
    ++ " (" ++ Em.CertResult.path(cert) ++ "): "
    ++ first_line_trim(Em.CertResult.output(cert))
  (WorldState{steps, sq, sp, g, msg, ledger_record(ledger, cert)}, HT.RedirectTo{next_uri})

def action_spin_kick_on(
  +st: WorldState,
  +shell_raw: String,
  ms: Maybe<&2, ShellSpec>
) -> IO(WorldState & HT.ActionReply):
  match ms:
    case None{}:
      IO.pure(WorldState & HT.ActionReply,
        (st, HT.ActionError{"Unknown shell '" ++ shell_raw ++ "'. Use T3, T5, T5b, T7, T11, T13, breaker(M), or w,x,y,z."}))
    case Some{ShellSpec{+sname, +q, +p}}:
      +cur = current_bloch(st)
      +nxt = hq_reduce(S.compass_shell(q, p, cur))
      +eig = GM.q_reduce(S.compass_eig(q, p))
      +gap = GM.q_reduce(S.compass_gap(q, p))
      +label = "kick " ++ sname ++ " (λ=" ++ Renderer.q_to_str(eig) ++ ")"
      +notice = "Applied 12-term A_4 shell " ++ sname ++ " = " ++ hq_pretty(q)
        ++ ": λ = " ++ Renderer.q_to_str(eig)
        ++ ", gap μ = " ++ Renderer.q_to_str(gap)
        ++ " -> Bloch " ++ bloch_pretty(nxt)
      +st2 = world_append_spin(st, SpinRecord{label, nxt}, notice)
      IO.pure(WorldState & HT.ActionReply, (st2, HT.RedirectTo{"n://spin"}))

def action_spin_kick(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +shell_raw = HT.map_get_str(args, "shell", "")
  action_spin_kick_on(st, shell_raw, parse_shell(shell_raw))

def parse_opt_q(+args: Map<&2, String>, +key: String, +default_q: B.Q) -> Maybe<&2, B.Q>:
  if_b(Maybe<&2, B.Q>, HT.map_has_str(args, key),
    _ =>
      +raw = String.trim(HT.map_get_str(args, key, ""))
      if_b(Maybe<&2, B.Q>, String.is_empty(raw),
        _ => Some{default_q},
        _ => parse_q(raw)),
    _ => Some{default_q})

def action_spin_reset_coords(
  +st: WorldState,
  mx: Maybe<&2, B.Q>,
  my: Maybe<&2, B.Q>,
  mz: Maybe<&2, B.Q>
) -> IO(WorldState & HT.ActionReply):
  match mx my mz:
    case Some{+x} Some{+y} Some{+z}:
      +v = hq_reduce(B.HQ{B.Q.zero(), x, y, z})
      +st2 = world_set_spin(st, [SpinRecord{"init spin" ++ bloch_pretty(v), v}], "Reset Bloch spin to " ++ bloch_pretty(v))
      IO.pure(WorldState & HT.ActionReply, (st2, HT.RedirectTo{"n://spin"}))
    case _ _ _:
      IO.pure(WorldState & HT.ActionReply,
        (st, HT.ActionError{"Invalid rational coordinate in reset; expected integers or fractions like 0, 1, -1/3."}))

def action_spin_reset(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  action_spin_reset_coords(
    st,
    parse_opt_q(args, "x", B.Q.zero()),
    parse_opt_q(args, "y", B.Q.zero()),
    parse_opt_q(args, "z", B.Q.one()))

def action_spacetime_probe_on(
  +st: WorldState,
  +shell_raw: String,
  ms: Maybe<&2, ShellSpec>
) -> IO(WorldState & HT.ActionReply):
  match ms:
    case None{}:
      IO.pure(WorldState & HT.ActionReply,
        (st, HT.ActionError{"Unknown shell '" ++ shell_raw ++ "'. Use T3, T5, T7, breaker(M), or w,x,y,z."}))
    case Some{ShellSpec{+sname, +q, +p}}:
      +notice = "Probing 4-axis symmetry breaking for " ++ sname ++ " = " ++ hq_pretty(q) ++ " (N(q) = " ++ posq_to_str(p) ++ ")"
      +st2 = world_set_spacetime(st, q, p, notice)
      IO.pure(WorldState & HT.ActionReply, (st2, HT.RedirectTo{"n://spacetime"}))

def action_spacetime_probe(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +shell_raw = HT.map_get_str(args, "shell", "")
  action_spacetime_probe_on(st, shell_raw, parse_shell(shell_raw))

def action_spacetime_certify(+st: WorldState) -> IO(WorldState & HT.ActionReply):
  +src = rewrite_cert_imports(Em.emit_four_axis_cert())
  IO.bind(Em.CertResult, WorldState & HT.ActionReply,
    Em.write_and_verify(bend_bin_path(), "four_axis_cancellation", "hypertui_proofs/four_axis.bend", src),
    cert => IO.pure(WorldState & HT.ActionReply, record_cert_and_redirect(st, "n://spacetime", cert)))

def action_graph_load_on(
  +st: WorldState,
  +name: String,
  +mode: Gr.VolumeMode,
  mg: Maybe<&2, Gr.Graph>
) -> IO(WorldState & HT.ActionReply):
  match mg:
    case None{}:
      IO.pure(WorldState & HT.ActionReply,
        (st, HT.ActionError{"Unknown graph '" ++ name ++ "'. Use K2..K6, C4..C6, P2..P6, barbell3, diamond, or paw."}))
    case Some{+g2}:
      +notice = "Loaded graph " ++ Gr.graph_name(g2) ++ " (mode=" ++ volume_mode_str(mode) ++ ")"
      +st2 = world_set_graph(st, g2, notice)
      IO.pure(WorldState & HT.ActionReply, (st2, HT.RedirectTo{"n://graph"}))

def action_graph_load_with_mode(
  +st: WorldState,
  +name: String,
  mm: Maybe<&2, Gr.VolumeMode>
) -> IO(WorldState & HT.ActionReply):
  match mm:
    case None{}:
      IO.pure(WorldState & HT.ActionReply,
        (st, HT.ActionError{"Invalid volume mode; expected 'degree' or 'unit'."}))
    case Some{+mode}:
      action_graph_load_on(st, name, mode, parse_preset_graph(name, mode))

def action_graph_load(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +name = HT.map_get_str(args, "name", "")
  +mode_raw = HT.map_get_str(args, "mode", "degree")
  action_graph_load_with_mode(st, name, parse_volume_mode(mode_raw))

def action_graph_couple_vals(
  +st: WorldState,
  mg1: Maybe<&2, Gr.Graph>,
  mg2: Maybe<&2, Gr.Graph>,
  mw: Maybe<&2, B.Q>,
  mb: Maybe<&2, GM.BridgeMode>
) -> IO(WorldState & HT.ActionReply):
  match mg1 mg2 mw mb:
    case Some{g1} Some{g2} Some{+w} Some{+bm}:
      +gc = GM.couple_graphs(g1, g2, w, bm)
      +notice = "Coupled " ++ Gr.graph_name(gc) ++ " (weight=" ++ Renderer.q_to_str(w) ++ ", bridge=" ++ GM.bridge_mode_label(bm) ++ ")"
      +st2 = world_set_graph(st, gc, notice)
      IO.pure(WorldState & HT.ActionReply, (st2, HT.RedirectTo{"n://graph"}))
    case None{} _ _ _:
      IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Unknown first graph g1."}))
    case _ None{} _ _:
      IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Unknown second graph g2."}))
    case _ _ None{} _:
      IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid rational bridge weight."}))
    case _ _ _ None{}:
      IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid bridge mode; use matching, single, or all."}))

def action_graph_couple_with_mode(
  +st: WorldState,
  +args: Map<&2, String>,
  mm: Maybe<&2, Gr.VolumeMode>
) -> IO(WorldState & HT.ActionReply):
  match mm:
    case None{}:
      IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid volume mode; use degree or unit."}))
    case Some{+mode}:
      +g1_raw = HT.map_get_str(args, "g1", "")
      +g2_raw = HT.map_get_str(args, "g2", "")
      +w_raw = HT.map_get_str(args, "weight", "1")
      +w_str = if_b(String, String.is_empty(String.trim(w_raw)), _ => "1", _ => w_raw)
      +b_raw = HT.map_get_str(args, "bridge", "matching")
      action_graph_couple_vals(
        st,
        parse_preset_graph(g1_raw, mode),
        parse_preset_graph(g2_raw, mode),
        parse_q(w_str),
        parse_bridge_mode(b_raw))

def action_graph_couple(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +mode_raw = HT.map_get_str(args, "mode", "degree")
  action_graph_couple_with_mode(st, args, parse_volume_mode(mode_raw))

def action_graph_certify_birth_on(
  +st: WorldState,
  +gname: String,
  +safe: String,
  +cuts: List<&2, GM.CutInfo>,
  mb: Maybe<&2, B.Q>,
  mcut: Maybe<&2, GM.CutInfo>
) -> IO(WorldState & HT.ActionReply):
  match mb mcut:
    case Some{+bs} Some{GM.CutInfo{_, vA, vB, wCut, Some{bc}}}:
      +all_specs = cut_infos_to_specs(cuts)
      +src = rewrite_cert_imports(Em.emit_birth_proof(gname, bs, Em.CutSpec{vA, vB, wCut, bc}, all_specs))
      +cert_name = "birth_" ++ safe
      +path = "hypertui_proofs/birth_" ++ safe ++ ".bend"
      IO.bind(Em.CertResult, WorldState & HT.ActionReply,
        Em.write_and_verify(bend_bin_path(), cert_name, path, src),
        cert => IO.pure(WorldState & HT.ActionReply, record_cert_and_redirect(st, "n://graph", cert)))
    case _ _:
      IO.pure(WorldState & HT.ActionReply,
        (st, HT.ActionError{"Graph " ++ gname ++ " is disconnected (β* = +inf) or has < 2 vertices; cannot synthesize finite birth threshold proof."}))

def action_graph_certify_birth(+st: WorldState) -> IO(WorldState & HT.ActionReply):
  WorldState{_, _, _, +g, _, _} = st
  +gname = Gr.graph_name(g)
  +safe = sanitize_filename(gname)
  +cuts = GM.all_cuts(g)
  HT.with_pair(Maybe<&2, B.Q>, Maybe<&2, GM.CutInfo>, IO(WorldState & HT.ActionReply),
    GM.birth_threshold_from_cuts(cuts),
    mb => mcut => action_graph_certify_birth_on(st, gname, safe, cuts, mb, mcut))

def action_category_certify_fusion(+st: WorldState) -> IO(WorldState & HT.ActionReply):
  +src = rewrite_cert_imports(Em.emit_two_prime_fusion_cert())
  IO.bind(Em.CertResult, WorldState & HT.ActionReply,
    Em.write_and_verify(bend_bin_path(), "two_prime_fusion", "hypertui_proofs/two_prime_fusion.bend", src),
    cert => IO.pure(WorldState & HT.ActionReply, record_cert_and_redirect(st, "n://category", cert)))

def exec_action(
  +st: WorldState,
  +world: String,
  +action: String,
  +args: Map<&2, String>
) -> IO(WorldState & HT.ActionReply):
  if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "home"), String.eq(action, "reset_session")),
    _ => IO.pure(WorldState & HT.ActionReply,
      (world_with_notice(initial_world_state(), "Reset session state to defaults."), HT.RedirectTo{"n://home"})),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "spin"), String.eq(action, "kick")),
    _ => action_spin_kick(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "spin"), String.eq(action, "reset")),
    _ => action_spin_reset(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "spacetime"), String.eq(action, "probe")),
    _ => action_spacetime_probe(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "spacetime"), String.eq(action, "certify_4axis")),
    _ => action_spacetime_certify(st),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "graph"), String.eq(action, "load")),
    _ => action_graph_load(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "graph"), String.eq(action, "couple")),
    _ => action_graph_couple(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "graph"), String.eq(action, "certify_birth")),
    _ => action_graph_certify_birth(st),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "category"), String.eq(action, "certify_fusion")),
    _ => action_category_certify_fusion(st),
    _ => IO.pure(WorldState & HT.ActionReply,
      (st, HT.ActionError{"Unsupported action /action/" ++ world ++ "/" ++ action})))))))))))

# ----------------------------------------------------------------------------
# 7. Interactive Browser HTML Controls & Compact State JSON
# ----------------------------------------------------------------------------

def state_summary_json(+st: WorldState, +uri: String) -> String:
  WorldState{steps, sq, sp, +g, notice, +ledger} = st
  +v = current_bloch(st)
  +bstr = format_beta_opt(GM.birth_beta(g))
  String.concat([
    "{\n",
    "  \"uri\": ", json_str_lit(uri), ",\n",
    "  \"bloch\": ", json_str_lit(bloch_pretty(v)), ",\n",
    "  \"spin_steps\": ", Nat.show(List.length(&2, SpinRecord, steps)), ",\n",
    "  \"spacetime_q\": ", json_str_lit(hq_pretty(sq)), ",\n",
    "  \"spacetime_norm\": ", json_str_lit(posq_to_str(sp)), ",\n",
    "  \"graph\": ", json_str_lit(Gr.graph_name(g)), ",\n",
    "  \"graph_mode\": ", json_str_lit(volume_mode_str(Gr.graph_mode(g))), ",\n",
    "  \"beta_star\": ", json_str_lit(bstr), ",\n",
    "  \"ledger_passed\": ", Nat.show(ledger_pass_count(ledger)), ",\n",
    "  \"ledger_total\": ", Nat.show(List.length(&2, Em.CertResult, ledger)), ",\n",
    "  \"last_notice\": ", json_str_lit(notice), "\n",
    "}"
  ])

def nav_link_html(+href: String, +label: String, +active_uri: String, +target_uri: String) -> String:
  +style = if_b(String, String.eq(active_uri, target_uri),
    _ => " style=\"border-color:#38bdf8;color:#38bdf8;background:#162033;\"",
    _ => "")
  "<a href=\"" ++ href ++ "\"" ++ style ++ ">" ++ Renderer.svg_escape(label) ++ "</a>"

def render_nav_html(+active_uri: String) -> String:
  String.join([
    nav_link_html("/home", "n://home", active_uri, "n://home"),
    nav_link_html("/spin", "n://spin", active_uri, "n://spin"),
    nav_link_html("/spacetime", "n://spacetime", active_uri, "n://spacetime"),
    nav_link_html("/graph", "n://graph", active_uri, "n://graph"),
    nav_link_html("/category", "n://category", active_uri, "n://category"),
    nav_link_html("/ledger", "n://ledger", active_uri, "n://ledger")
  ], "\n")

def field_placeholder(+name: String) -> String:
  if_b(String, String.eq(name, "shell"), _ => "T3 | T5 | T7 | breaker(5)", _ =>
  if_b(String, String.eq(name, "name"),  _ => "K4 | C4 | P4 | paw | barbell3", _ =>
  if_b(String, String.eq(name, "mode"),  _ => "degree | unit", _ =>
  if_b(String, String.eq(name, "g1"),    _ => "K2", _ =>
  if_b(String, String.eq(name, "g2"),    _ => "K2", _ =>
  if_b(String, String.eq(name, "weight"), _ => "1/2", _ =>
  if_b(String, String.eq(name, "bridge"), _ => "matching | single | all", _ =>
  name)))))))

def render_form_inputs_html(fs: List<&2, HT.FieldSchema>) -> String:
  match fs:
    case Nil{}:
      ""
    case Con{HT.FieldSchema{+name, _, +desc, +req}, t}:
      +req_attr = if_b(String, req, _ => " required", _ => "")
      +inp = "<input name=\"" ++ Renderer.svg_escape(name)
        ++ "\" placeholder=\"" ++ Renderer.svg_escape(name ++ ": " ++ field_placeholder(name))
        ++ "\" title=\"" ++ Renderer.svg_escape(desc) ++ "\"" ++ req_attr ++ ">"
      inp ++ "\n" ++ render_form_inputs_html(t)

def render_action_forms_html(acts: List<&2, HT.ActionSpec>) -> String:
  match acts:
    case Nil{}:
      ""
    case Con{HT.ActionSpec{+name, +desc, +href, fields}, t}:
      +frm = String.concat([
        "<form class=\"htui-action\" method=\"post\" action=\"", Renderer.svg_escape(href),
        "\" title=\"", Renderer.svg_escape(desc), "\">\n",
        render_form_inputs_html(fields),
        "<button type=\"submit\">:", Renderer.svg_escape(name), "</button>\n",
        "</form>\n"
      ])
      frm ++ render_action_forms_html(t)

def action_submit_script() -> String:
  String.join([
    "<script>",
    "document.querySelectorAll('form.htui-action').forEach(function(f){",
    "  f.addEventListener('submit', async function(e){",
    "    e.preventDefault();",
    "    const data = {};",
    "    for (const [k, v] of new FormData(f).entries()) { if (v !== '') data[k] = v; }",
    "    const r = await fetch(f.action, {method:'POST', headers:{'Content-Type':'application/json','Accept':'application/vnd.hypertui+json'}, body:JSON.stringify(data)});",
    "    const j = await r.json();",
    "    if (j.redirect) { window.location.href = j.redirect.replace(/^n:\\/\\//, '/'); }",
    "    else if (j.error) { alert('HyperTUI Error: ' + j.error); }",
    "  });",
    "});",
    "</script>"
  ], "\n")

def render_page_html(+st: WorldState, pv: PageWithVisual) -> String:
  PageWithVisual{HT.Page{+uri, title, _, actions}, svg} = pv
  +controls = String.concat([
    render_nav_html(uri), "\n",
    render_action_forms_html(actions), "\n",
    action_submit_script()
  ])
  Renderer.render_interactive_html(title, svg, state_summary_json(st, uri), controls)

# ----------------------------------------------------------------------------
# 8. Dual-Format HTTP/1.1 Request Handler (`application/vnd.hypertui+json` | HTML)
# ----------------------------------------------------------------------------

def reply_world_get(+st: WorldState, +req: Http.HttpReq, route: HT.Route) -> IO(WorldState & Http.HttpRes):
  +pv = render_world(st, route)
  +res = if_b(Http.HttpRes, Http.wants_html(req),
    _ => Http.res_html(render_page_html(st, pv)),
    _ => Http.res_hypertui(HT.encode_page_json(pv_page(pv))))
  IO.pure(WorldState & Http.HttpRes, (st, res))

def handle_get_route(+st: WorldState, +req: Http.HttpReq, route: HT.Route) -> IO(WorldState & Http.HttpRes):
  match route:
    case HT.RouteHome{}:
      reply_world_get(st, req, HT.RouteHome{})
    case HT.RouteSpin{}:
      reply_world_get(st, req, HT.RouteSpin{})
    case HT.RouteSpacetime{}:
      reply_world_get(st, req, HT.RouteSpacetime{})
    case HT.RouteGraph{}:
      reply_world_get(st, req, HT.RouteGraph{})
    case HT.RouteCategory{}:
      reply_world_get(st, req, HT.RouteCategory{})
    case HT.RouteLedger{}:
      reply_world_get(st, req, HT.RouteLedger{})
    case HT.RouteAction{_, _}:
      IO.pure(WorldState & Http.HttpRes, (st, Http.res_text(405, "Use POST for /action/<world>/<name>")))
    case HT.RouteUnknown{raw}:
      IO.pure(WorldState & Http.HttpRes, (st, Http.res_not_found("Unknown HyperTUI route: " ++ raw)))

def finish_action_http(out: WorldState & HT.ActionReply) -> IO(WorldState & Http.HttpRes):
  (st2, reply) = out
  match reply:
    case HT.RedirectTo{uri}:
      IO.pure(WorldState & Http.HttpRes, (st2, Http.res_hypertui(HT.encode_redirect_json(uri))))
    case HT.ActionError{msg}:
      IO.pure(WorldState & Http.HttpRes, (st2, Http.res_json(400, HT.encode_error_json(msg))))

def handle_post_action_validated(
  +st: WorldState,
  +world: String,
  +action: String,
  res: Result<&2, &2, String, Map<&2, String>>
) -> IO(WorldState & Http.HttpRes):
  match res:
    case Fail{err}:
      IO.pure(WorldState & Http.HttpRes, (st, Http.res_json(400, HT.encode_error_json(err))))
    case Done{args}:
      IO.bind(WorldState & HT.ActionReply, WorldState & Http.HttpRes,
        exec_action(st, world, action, args),
        finish_action_http)

def handle_post_action_spec(
  +st: WorldState,
  +world: String,
  +action: String,
  +body: String,
  ms: Maybe<&2, HT.ActionSpec>
) -> IO(WorldState & Http.HttpRes):
  match ms:
    case None{}:
      IO.pure(WorldState & Http.HttpRes,
        (st, Http.res_json(404, HT.encode_error_json("Unknown action: /action/" ++ world ++ "/" ++ action))))
    case Some{spec}:
      +norm_body = if_b(String, String.is_empty(String.trim(body)), _ => "{}", _ => body)
      handle_post_action_validated(st, world, action, HT.validate_action_args(spec, norm_body))

def handle_post_action(
  +st: WorldState,
  +world: String,
  +action: String,
  +body: String
) -> IO(WorldState & Http.HttpRes):
  handle_post_action_spec(st, world, action, body, lookup_action_spec(world, action))

def handle_post_route(+st: WorldState, +req: Http.HttpReq, route: HT.Route) -> IO(WorldState & Http.HttpRes):
  match route:
    case HT.RouteAction{world, action}:
      handle_post_action(st, world, action, Http.req_body(req))
    case _:
      IO.pure(WorldState & Http.HttpRes,
        (st, Http.res_json(404, HT.encode_error_json("POST requires /action/<world>/<name>"))))

def handle_http_req(st: WorldState, req: Http.HttpReq) -> IO(WorldState & Http.HttpRes):
  +s = st
  +r = req
  +meth = String.to_upper(Http.req_method(r))
  +path = Http.req_path(r)
  if_b(IO(WorldState & Http.HttpRes), String.eq(meth, "OPTIONS"),
    _ => IO.pure(WorldState & Http.HttpRes, (s, Http.res_cors_preflight())),
  _ => if_b(IO(WorldState & Http.HttpRes), Bool.or(String.eq(meth, "GET"), String.eq(meth, "HEAD")),
    _ => handle_get_route(s, r, HT.parse_route(path)),
  _ => if_b(IO(WorldState & Http.HttpRes), String.eq(meth, "POST"),
    _ => handle_post_route(s, r, HT.parse_route(path)),
    _ => IO.pure(WorldState & Http.HttpRes, (s, Http.res_text(405, "Method Not Allowed: " ++ meth))))))

# ----------------------------------------------------------------------------
# 9. CLI Vim Mode & Loopback Server Entrypoint (`main`)
# ----------------------------------------------------------------------------

def usage_text() -> String:
  String.join([
    "Theory of N — Pure Zero-Axiom Bend 2 HyperTUI Engine",
    "",
    "Usage:",
    "  hypertui --serve <port> [max_reqs]   Start stateful HTTP/1.1 server on 127.0.0.1:<port>",
    "  hypertui --vim <cmd>                 Run one Vim command (e.g. ':o n://home', ':o n://graph', ':kick T3')",
    "  hypertui                             Print n://home HyperTUI page & usage"
  ], "\n")

def list_nth_str(xs: List<&2, String>, idx: Nat) -> String:
  match xs idx:
    case Nil{} _:
      ""
    case Con{h, _} 0n:
      h
    case Con{_, t} 1n+p:
      list_nth_str(t, p)

def set_if_nonempty(+m: Map<&2, String>, +key: String, +val: String) -> Map<&2, String>:
  if_b(Map<&2, String>, String.is_empty(val),
    _ => m,
    _ => Map.set(&2, String, m, key, val))

def vim_action_target(+name: String) -> Maybe<&2, String>:
  if_b(Maybe<&2, String>, String.eq(name, "reset_session"), _ => Some{"home"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "kick"), String.eq(name, "reset")), _ => Some{"spin"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "probe"), String.eq(name, "certify_4axis")), _ => Some{"spacetime"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "load"), Bool.or(String.eq(name, "couple"), String.eq(name, "certify_birth"))), _ => Some{"graph"}, _ =>
  if_b(Maybe<&2, String>, String.eq(name, "certify_fusion"), _ => Some{"category"}, _ =>
  None{})))))

def vim_bind_positional(+name: String, +flags: Map<&2, String>, +pos: List<&2, String>) -> Map<&2, String>:
  if_b(Map<&2, String>, Bool.or(String.eq(name, "kick"), String.eq(name, "probe")),
    _ => set_if_nonempty(flags, "shell", list_nth_str(pos, 0n)),
  _ => if_b(Map<&2, String>, String.eq(name, "reset"),
    _ => set_if_nonempty(set_if_nonempty(set_if_nonempty(flags,
           "x", list_nth_str(pos, 0n)),
           "y", list_nth_str(pos, 1n)),
           "z", list_nth_str(pos, 2n)),
  _ => if_b(Map<&2, String>, String.eq(name, "load"),
    _ => set_if_nonempty(flags, "name", list_nth_str(pos, 0n)),
  _ => if_b(Map<&2, String>, String.eq(name, "couple"),
    _ => set_if_nonempty(set_if_nonempty(flags, "g1", list_nth_str(pos, 0n)), "g2", list_nth_str(pos, 1n)),
    _ => flags))))

def print_vim_action_result(out: WorldState & HT.ActionReply) -> IO(Unit):
  (st2, reply) = out
  match reply:
    case HT.RedirectTo{uri}:
      IO.print(HT.render_vim_text(pv_page(render_world(st2, HT.parse_route(uri)))))
    case HT.ActionError{msg}:
      IO.print("ERROR: " ++ msg)

def run_vim_open_route(+st0: WorldState, r: HT.Route) -> IO(Unit):
  match r:
    case HT.RouteUnknown{raw}:
      IO.print("ERROR: Unknown URI '" ++ raw ++ "'")
    case other:
      IO.print(HT.render_vim_text(pv_page(render_world(st0, other))))

def run_vim_action_on(
  +st0: WorldState,
  +name: String,
  raw_args: List<&2, String>,
  mw: Maybe<&2, String>
) -> IO(Unit):
  match mw:
    case None{}:
      IO.print("ERROR: Unknown Vim action ':" ++ name ++ "'")
    case Some{world}:
      HT.with_pair(Map<&2, String>, List<&2, String>, IO(Unit), HT.parse_vim_flags(raw_args),
        flags => pos => IO.bind(WorldState & HT.ActionReply, Unit,
          exec_action(st0, world, name, vim_bind_positional(name, flags, pos)),
          print_vim_action_result))

def run_vim_cmd_on(+st0: WorldState, cmd: HT.VimCmd) -> IO(Unit):
  match cmd:
    case HT.CmdEmpty{}:
      IO.print(HT.render_vim_text(pv_page(render_world(st0, HT.RouteHome{}))))
    case HT.CmdOpen{+uri}:
      run_vim_open_route(st0, HT.parse_route(uri))
    case HT.CmdAction{+name, raw_args}:
      run_vim_action_on(st0, name, raw_args, vim_action_target(name))

def run_vim_cmd(+cmd_str: String) -> IO(Unit):
  run_vim_cmd_on(initial_world_state(), HT.parse_vim_cmd(cmd_str))

def join_cli_args(xs: List<String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{h, Nil{}}:
      h
    case Con{h, t}:
      h ++ " " ++ join_cli_args(t)

def run_serve_with_port(mport: Maybe<&2, U32>, mmax: Maybe<&2, Nat>) -> IO(Unit):
  match mport mmax:
    case Some{+port} Some{+max_reqs}:
      do IO<Unit>:
        IO.print_err("Theory of N HyperTUI listening on http://127.0.0.1:" ++ U32.show(port) ++ " (max_reqs=" ++ Nat.show(max_reqs) ++ ")")
        _final : WorldState <- Http.serve_port_state(~WorldState, ~handle_http_req, port, max_reqs, initial_world_state())
        return Unit{}
    case None{} _:
      IO.die(Unit, 2, "invalid port number for --serve\n\n" ++ usage_text())
    case _ None{}:
      IO.die(Unit, 2, "invalid max_reqs count for --serve\n\n" ++ usage_text())

def dispatch_serve(rest: List<String>) -> IO(Unit):
  match rest:
    case Con{port_s, Nil{}}:
      run_serve_with_port(U32.read(port_s), Some{1024n})
    case Con{port_s, Con{max_s, Nil{}}}:
      run_serve_with_port(U32.read(port_s), Nat.read(max_s))
    case _:
      IO.die(Unit, 2, "expected --serve <port> [max_reqs]\n\n" ++ usage_text())

type CliFlag is Data:
  FlagServe{}
  FlagVim{}
  FlagHelp{}
  FlagOther{raw: String}

def classify_cli_flag(+flag: String) -> CliFlag:
  if_b(CliFlag, String.eq(flag, "--serve"),
    _ => FlagServe{},
  _ => if_b(CliFlag, String.eq(flag, "--vim"),
    _ => FlagVim{},
  _ => if_b(CliFlag, Bool.or(String.eq(flag, "--help"), String.eq(flag, "-h")),
    _ => FlagHelp{},
    _ => FlagOther{flag})))

def dispatch_flag(fl: CliFlag, rest: List<String>) -> IO(Unit):
  match fl:
    case FlagServe{}:
      dispatch_serve(rest)
    case FlagVim{}:
      run_vim_cmd(join_cli_args(rest))
    case FlagHelp{}:
      IO.print(usage_text())
    case FlagOther{raw}:
      IO.die(Unit, 2, "unknown option '" ++ raw ++ "'\n\n" ++ usage_text())

def dispatch_args(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.print(HT.render_vim_text(pv_page(render_world(initial_world_state(), HT.RouteHome{}))) ++ "\n\n" ++ usage_text())
    case Con{flag, rest}:
      dispatch_flag(classify_cli_flag(flag), rest)

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), dispatch_args)

# ----------------------------------------------------------------------------
# 10. Zero-Axiom Kernel Self-Verification Checks
# ----------------------------------------------------------------------------

def check_rewrite_cert_imports() ->
  {rewrite_cert_imports("import ../../kernel/rationals.bend as B")
   == "import ../kernel/rationals.bend as B\n" : String}:
  {==}

def check_t3_kick_bloch_exact() ->
  {bloch_pretty(hq_reduce(S.compass_shell(S.q_prime3(), S.p_three(), initial_bloch())))
   == "(0, 0, -1/3)" : String}:
  {==}

def check_all_world_action_schemas_valid() ->
  B.PAnd<&2, &2,
    {HT.validate_action_list(home_actions(), Map.new(&2, String)) == True{} : Bool},
    B.PAnd<&2, &2,
      {HT.validate_action_list(spin_actions(), Map.new(&2, String)) == True{} : Bool},
      B.PAnd<&2, &2,
        {HT.validate_action_list(spacetime_actions(), Map.new(&2, String)) == True{} : Bool},
        B.PAnd<&2, &2,
          {HT.validate_action_list(graph_actions(), Map.new(&2, String)) == True{} : Bool},
          {HT.validate_action_list(category_actions(), Map.new(&2, String)) == True{} : Bool}>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}
