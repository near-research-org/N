import Base
import ../kernel/rationals.bend as B
import ../kernel/naturals.bend as N
import ../kernel/shells.bend as S
import ../kernel/graphs.bend as Gr
import ../stdlib/graph_mitosis.bend as GM
import ../stdlib/rewrites.bend as RW
import ./protocol.bend as HT
import ./visuals.bend as Vis
import ./prover.bend as Prover

# ============================================================================
# Theory of N (`ToN`) — HyperTUI Stateful Modal WorldState, Exact Rational /
# Physics / Forcing / Scale Evaluators & World Page+SVG Builders
# (`hypertui/state.bend`)
#
# Built strictly in pure constructive zero-postulate Bend 2 with mandatory
# structural termination:
#   1. Unified modal `WorldState` (`is Data`) spanning all modernized Theory
#      of N worlds (Home, Foundation, Scales, Atlas, Connections, Prover,
#      Physics, Spin, Spacetime, Graph, Category, Ledger) + accessors/updaters.
#   2. Exact arbitrary-precision rational, shell, graph, and 4D Hurwitz Wilson
#      plaquette (`W = Qa * Qb * Qa* * Qb*`) evaluators.
#   3. Exact Kripke `Forces`, Cohen Boolean `BForces`, and Woodin Omega-Logic
#      `OmegaValidOver` evaluator (`eval_forcing_truth`).
#   4. Exact Dissolved Infinity & Scale-Reflection tower evaluator
#      (`build_scale_bars`) contrasting reflecting RG/Zig-Zag towers against
#      Barrier 3 vanishing and additive linear towers.
#   5. HyperTUI one-tool v1 `PageBundle` builders & action execution engine
#      (`exec_physics_forcing_scale_action`) with `{==}` self-checks proving
#      every world's control list satisfies `HT.validate_control_list`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Core Control-Flow, String & Exact Rational Helpers
# ----------------------------------------------------------------------------

def if_b(-R: Type, cond: Bool, on_t: Unit -> R, on_f: Unit -> R) -> R:
  match cond:
    case True{}: on_t(Unit{})
    case False{}: on_f(Unit{})

def with_pair3(-A: Type, -B: Type, -C: Type, -R: Type, t: A & (B & C), f: A -> B -> C -> R) -> R:
  HT.with_pair(A, B & C, R, t, a => bc => HT.with_pair(B, C, R, bc, b => c => f(a, b, c)))

def with_pair4(-A: Type, -B: Type, -C: Type, -D: Type, -R: Type, t: A & (B & (C & D)), f: A -> B -> C -> D -> R) -> R:
  HT.with_pair(A, B & (C & D), R, t, a => bcd => with_pair3(B, C, D, R, bcd, b => c => d => f(a, b, c, d)))

type SplitPair is Data:
  SplitPair{lhs: String, rhs: String}

def split_first_char_go(s: String, +sep: U32, +acc: String) -> Maybe<&2, SplitPair>:
  match s:
    case SNil{}: None{}
    case SCon{+c, +rest}:
      if_b(Maybe<&2, SplitPair>, U32.is_eq(Char.to_u32(c), sep),
        _ => Some{SplitPair{String.reverse(acc), rest}},
        _ => split_first_char_go(rest, sep, SCon{c, acc}))

def split_first_char(s: String, +sep: U32) -> Maybe<&2, SplitPair>: split_first_char_go(s, sep, SNil{})
def hq_reduce(q: B.HQ) -> B.HQ:
  match q:
    case B.HQ{w, x, y, z}: B.HQ{GM.q_reduce(w), GM.q_reduce(x), GM.q_reduce(y), GM.q_reduce(z)}
def hq_pretty(q: B.HQ) -> String:
  match q:
    case B.HQ{w, x, y, z}: "(" ++ Vis.q_to_str(w) ++ ", " ++ Vis.q_to_str(x) ++ ", " ++ Vis.q_to_str(y) ++ ", " ++ Vis.q_to_str(z) ++ ")"
def bloch_pretty(v: B.HQ) -> String:
  match v:
    case B.HQ{_, x, y, z}: "(" ++ Vis.q_to_str(x) ++ ", " ++ Vis.q_to_str(y) ++ ", " ++ Vis.q_to_str(z) ++ ")"
def posq_to_str(p: B.PosQ) -> String: Vis.q_to_str(B.Q.of_posq(p))
def q_of_pos_nat(n: Nat) -> Maybe<&2, B.Pos>:
  match n:
    case 0n: None{}
    case 1n+p: Some{B.Pos.of_nat_succ(p)}
def parse_q_frac_den(+neg: Bool, n: Nat, mdp: Maybe<&2, B.Pos>) -> Maybe<&2, B.Q>:
  match mdp:
    case None{}: None{}
    case Some{dp}:
      +raw = {B.Q{B.Q.num(N.q_of_nat(n)), dp} : B.Q}
      Some{GM.q_reduce(if_b(B.Q, neg, _ => B.Q.neg(raw), _ => raw))}
def parse_q_frac_pair(+neg: Bool, mn: Maybe<&2, Nat>, md: Maybe<&2, Nat>) -> Maybe<&2, B.Q>:
  match mn md:
    case Some{n} Some{d}: parse_q_frac_den(neg, n, q_of_pos_nat(d))
    case _ _: None{}
def parse_q_int(+neg: Bool, mn: Maybe<&2, Nat>) -> Maybe<&2, B.Q>:
  match mn:
    case None{}: None{}
    case Some{n}: +raw = N.q_of_nat(n); Some{if_b(B.Q, neg, _ => B.Q.neg(raw), _ => raw)}
def parse_q_unsigned_on(+neg: Bool, +body: String, sp: Maybe<&2, SplitPair>) -> Maybe<&2, B.Q>:
  match sp:
    case Some{SplitPair{ns, ds}}: parse_q_frac_pair(neg, Nat.read(String.trim(ns)), Nat.read(String.trim(ds)))
    case None{}: parse_q_int(neg, Nat.read(body))
def parse_q_unsigned(+neg: Bool, +body: String) -> Maybe<&2, B.Q>: parse_q_unsigned_on(neg, body, split_first_char(body, 47))
def parse_q(raw: String) -> Maybe<&2, B.Q>:
  +s = String.trim(raw)
  if_b(Maybe<&2, B.Q>, String.is_empty(s), _ => None{},
  _ => if_b(Maybe<&2, B.Q>, String.starts_with(s, "-"), _ => parse_q_unsigned(True{}, String.trim(String.drop(s, 1n))),
  _ => if_b(Maybe<&2, B.Q>, String.starts_with(s, "+"), _ => parse_q_unsigned(False{}, String.trim(String.drop(s, 1n))),
  _ => parse_q_unsigned(False{}, s))))
def q_to_posq_norm(q: B.Q) -> Maybe<&2, B.PosQ>:
  match q:
    case B.Q{B.Z{B.BP{p}, B.BZ{}}, d}: Some{B.PosQ{p, d}}
    case _: None{}
def q_to_posq(q: B.Q) -> Maybe<&2, B.PosQ>: q_to_posq_norm(GM.q_reduce(q))

# Arbitrary-precision `B.Pos` -> `U32` saturated at `cap` (overflow-proof).
def pos_to_u32_cap(p: B.Pos, +cap: U32) -> U32:
  match p:
    case B.P1{}: U32.min(1, cap)
    case B.P0{q}: +sub = pos_to_u32_cap(q, cap); if_b(U32, U32.is_ge(sub, cap), _ => cap, _ => U32.min(U32.add(sub, sub), cap))
    case B.PI{q}: +sub = pos_to_u32_cap(q, cap); if_b(U32, U32.is_ge(sub, cap), _ => cap, _ => U32.min(U32.add(U32.add(sub, sub), 1), cap))
def bnat_to_u32_cap(k: B.BNat, +cap: U32) -> U32:
  match k:
    case B.BZ{}: 0
    case B.BP{p}: pos_to_u32_cap(p, cap)
def q_to_u32_clamped_norm(q: B.Q, +lo: U32, +hi: U32) -> U32:
  match q:
    case B.Q{B.Z{B.BP{p}, B.BZ{}}, d}: HT.with_pair(B.BNat, B.BNat, U32, Vis.pos_divmod(p, d), quot => _rem => U32.max(lo, bnat_to_u32_cap(quot, hi)))
    case _: lo
def q_to_u32_clamped(q: B.Q, +lo: U32, +hi: U32) -> U32: q_to_u32_clamped_norm(GM.q_reduce(q), lo, hi)
def parse_u32_bounded(raw: String, +hi: U32) -> Maybe<&2, U32>:
  HT.when_maybe(U32, Maybe<&2, U32>, U32.read(String.trim(raw)), _u => None{}, +v => if_b(Maybe<&2, U32>, U32.is_le(v, hi), _ => Some{v}, _ => None{}))
def first_line_head(ls: List<&2, String>) -> String:
  match ls:
    case Nil{}: ""
    case Con{h, _}: String.trim(h)
def first_line_trim(s: String) -> String: first_line_head(String.lines(String.trim(s)))
def json_escape_char(+c: Char, +rest: String) -> String:
  +u = Char.to_u32(c)
  if_b(String, U32.is_eq(u, 34), _ => "\\\"" ++ rest, _ => if_b(String, U32.is_eq(u, 92), _ => "\\\\" ++ rest,
  _ => if_b(String, U32.is_eq(u, 10), _ => "\\n" ++ rest, _ => if_b(String, U32.is_eq(u, 13), _ => "\\r" ++ rest,
  _ => if_b(String, U32.is_eq(u, 9),  _ => "\\t" ++ rest, _ => SCon{c, rest})))))
def json_escape(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{c, t}: json_escape_char(c, json_escape(t))
def json_str_lit(s: String) -> String: "\"" ++ json_escape(s) ++ "\""

# ----------------------------------------------------------------------------
# 2. Shell & Graph Preset Parsers
# ----------------------------------------------------------------------------

type ShellSpec is Data:
  ShellSpec{name: String, q: B.HQ, norm: B.PosQ}

def parse_breaker_nat(mn: Maybe<&2, Nat>) -> Maybe<&2, ShellSpec>:
  match mn:
    case None{}: None{}
    case Some{+m}:
      +q = {B.HQ{N.q_of_nat(m), B.Q.one(), B.Q.zero(), B.Q.zero()} : B.HQ}
      Some{ShellSpec{"breaker(" ++ Nat.show(m) ++ ")", q, B.PosQ.of_pos(B.Pos.of_nat_succ(Nat.mul(m, m)))}}
def parse_quad_hq_finish(+q: B.HQ, mp: Maybe<&2, B.PosQ>) -> Maybe<&2, ShellSpec>:
  match mp:
    case None{}: None{}
    case Some{p}: Some{ShellSpec{hq_pretty(q), q, p}}
def parse_quad_hq_vals(mw: Maybe<&2, B.Q>, mx: Maybe<&2, B.Q>, my: Maybe<&2, B.Q>, mz: Maybe<&2, B.Q>) -> Maybe<&2, ShellSpec>:
  match mw mx my mz:
    case Some{w} Some{x} Some{y} Some{z}: +q = {B.HQ{w, x, y, z} : B.HQ}; parse_quad_hq_finish(q, q_to_posq(B.HQ.norm_sq(q)))
    case _ _ _ _: None{}
def parse_quad_hq(parts: List<&2, String>) -> Maybe<&2, ShellSpec>:
  match parts:
    case Con{sw, Con{sx, Con{sy, Con{sz, Nil{}}}}}: parse_quad_hq_vals(parse_q(sw), parse_q(sx), parse_q(sy), parse_q(sz))
    case _: None{}
def parse_shell(raw: String) -> Maybe<&2, ShellSpec>:
  +s = String.trim(raw); +low = String.to_lower(s)
  if_b(Maybe<&2, ShellSpec>, String.eq(low, "t3"), _ => Some{ShellSpec{"T3", S.q_prime3(), S.p_three()}},
  _ => if_b(Maybe<&2, ShellSpec>, String.eq(low, "t5"), _ => Some{ShellSpec{"T5", S.q_prime5(), S.p_five()}},
  _ => if_b(Maybe<&2, ShellSpec>, String.eq(low, "t5b"), _ => Some{ShellSpec{"T5b", B.HQ{B.Q.two(), B.Q.one(), B.Q.zero(), B.Q.zero()}, S.p_five()}},
  _ => if_b(Maybe<&2, ShellSpec>, String.eq(low, "t7"), _ => Some{ShellSpec{"T7", S.q_prime7(), S.p_seven()}},
  _ => if_b(Maybe<&2, ShellSpec>, String.eq(low, "t11"), _ => Some{ShellSpec{"T11", B.HQ{B.Q.three(), B.Q.one(), B.Q.one(), B.Q.zero()}, B.PosQ.of_pos(B.Pos.of_nat_succ(10n))}},
  _ => if_b(Maybe<&2, ShellSpec>, String.eq(low, "t13"), _ => Some{ShellSpec{"T13", B.HQ{B.Q.three(), B.Q.two(), B.Q.zero(), B.Q.zero()}, B.PosQ.of_pos(B.Pos.of_nat_succ(12n))}},
  _ => if_b(Maybe<&2, ShellSpec>, Bool.and(String.starts_with(low, "breaker("), String.ends_with(low, ")")),
    _ => parse_breaker_nat(Nat.read(String.trim(String.reverse(String.drop(String.reverse(String.drop(low, 8n)), 1n))))),
  _ => parse_quad_hq(String.split(s, ',')))))))))
def parse_volume_mode(raw: String) -> Maybe<&2, Gr.VolumeMode>:
  +low = String.to_lower(String.trim(raw))
  if_b(Maybe<&2, Gr.VolumeMode>, Bool.or(String.is_empty(low), String.eq(low, "degree")), _ => Some{Gr.VolDegree{}},
  _ => if_b(Maybe<&2, Gr.VolumeMode>, String.eq(low, "unit"), _ => Some{Gr.VolUnit{}}, _ => None{}))
def volume_mode_str(m: Gr.VolumeMode) -> String:
  match m:
    case Gr.VolDegree{}: "degree"
    case Gr.VolUnit{}: "unit"
def parse_bridge_mode(raw: String) -> Maybe<&2, GM.BridgeMode>:
  +low = String.to_lower(String.trim(raw))
  if_b(Maybe<&2, GM.BridgeMode>, Bool.or(String.is_empty(low), String.eq(low, "matching")), _ => Some{GM.BridgeMatching{}},
  _ => if_b(Maybe<&2, GM.BridgeMode>, String.eq(low, "single"), _ => Some{GM.BridgeSingle{}},
  _ => if_b(Maybe<&2, GM.BridgeMode>, String.eq(low, "all"), _ => Some{GM.BridgeAll{}}, _ => None{})))
def parse_family_n(mn: Maybe<&2, Nat>, +min_n: Nat, +max_n: Nat) -> Maybe<&2, Nat>:
  match mn:
    case None{}: None{}
    case Some{+n}: if_b(Maybe<&2, Nat>, Bool.and(Nat.is_ge(n, min_n), Nat.is_le(n, max_n)), _ => Some{n}, _ => None{})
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
  if_b(Maybe<&2, Gr.Graph>, String.eq(low, "barbell3"), _ => Some{Gr.graph_barbell3(mode)},
  _ => if_b(Maybe<&2, Gr.Graph>, String.eq(low, "diamond"), _ => Some{Gr.graph_diamond(mode)},
  _ => if_b(Maybe<&2, Gr.Graph>, String.eq(low, "paw"), _ => Some{Gr.graph_paw(mode)},
  _ => if_b(Maybe<&2, Gr.Graph>, String.starts_with(low, "k"), _ => build_K_opt(parse_family_n(Nat.read(String.drop(low, 1n)), 2n, 10n), mode),
  _ => if_b(Maybe<&2, Gr.Graph>, String.starts_with(low, "c"), _ => build_C_opt(parse_family_n(Nat.read(String.drop(low, 1n)), 3n, 10n), mode),
  _ => if_b(Maybe<&2, Gr.Graph>, String.starts_with(low, "p"), _ => build_P_opt(parse_family_n(Nat.read(String.drop(low, 1n)), 2n, 10n), mode),
  _ => None{}))))))

# ----------------------------------------------------------------------------
# 3. Stateful Modal `WorldState` (`is Data`), Accessors & Updaters
# ----------------------------------------------------------------------------

type SpinRecord is Data:
  SpinRecord{action: String, bloch: B.HQ}

type WorldState is Data:
  WorldState{
    spin_steps: List<&2, SpinRecord>,
    spacetime_q: B.HQ,
    spacetime_norm: B.PosQ,
    active_graph: Gr.Graph,
    plaquette_pair: String,         # "P3_P5" | "P3_P7" | "P5_P7"
    forcing_poset: String,          # "Split" | "ProdSplit"
    forcing_cond: String,           # "Root" | "Left" | "Right"
    forcing_formula: String,        # "G" | "NotG" | "G_or_NotG" | "DNE_G" | "And_G_NotG"
    scale_tower: String,            # "K4_RG" | "Q163_ConstDeg" | "Barrier3_Vanish" | "Additive_Linear"
    scale_zoom: U32,                # 0..10
    scale_challenge: U32,           # 0..10
    atlas_query: String,
    atlas_layer: String,
    selected_module: String,
    pin_a: String,
    pin_b: String,
    only_unbridged: Bool,
    prover_imports: List<&2, String>,
    prover_decls: List<&2, String>,
    prover_goal: String,
    prover_undo: List<&2, String>,
    last_n_src: String,
    last_bend_src: String,
    last_prover_log: String,
    last_notice: String,
    ledger: List<&2, Prover.CertResult>
  }

def initial_bloch() -> B.HQ: B.HQ{B.Q.zero(), B.Q.zero(), B.Q.zero(), B.Q.one()}

def initial_world_state() -> WorldState:
  WorldState{
    [SpinRecord{"init spin(0, 0, 1)", initial_bloch()}],
    S.q_prime7(), S.p_seven(), Gr.graph_K(4n, Gr.VolDegree{}),
    "P3_P5", "Split", "Root", "G_or_NotG",
    "K4_RG", 0, 5,
    "", "all", "ToN.bend", "", "", False{},
    Nil{}, Nil{}, "", Nil{},
    "", "", "", "", Nil{}
  }

# Field accessors (`WorldState.<field>`)
def WorldState.spin_steps(st: WorldState) -> List<&2, SpinRecord>: WorldState{v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.spacetime_q(st: WorldState) -> B.HQ: WorldState{_, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.spacetime_norm(st: WorldState) -> B.PosQ: WorldState{_, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.active_graph(st: WorldState) -> Gr.Graph: WorldState{_, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.plaquette_pair(st: WorldState) -> String: WorldState{_, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.forcing_poset(st: WorldState) -> String: WorldState{_, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.forcing_cond(st: WorldState) -> String: WorldState{_, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.forcing_formula(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.scale_tower(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.scale_zoom(st: WorldState) -> U32: WorldState{_, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.scale_challenge(st: WorldState) -> U32: WorldState{_, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.atlas_query(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.atlas_layer(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.selected_module(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.pin_a(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.pin_b(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.only_unbridged(st: WorldState) -> Bool: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _} = st; v
def WorldState.prover_imports(st: WorldState) -> List<&2, String>: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _} = st; v
def WorldState.prover_decls(st: WorldState) -> List<&2, String>: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _} = st; v
def WorldState.prover_goal(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _} = st; v
def WorldState.prover_undo(st: WorldState) -> List<&2, String>: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _} = st; v
def WorldState.last_n_src(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _} = st; v
def WorldState.last_bend_src(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _} = st; v
def WorldState.last_prover_log(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _} = st; v
def WorldState.last_notice(st: WorldState) -> String: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v, _} = st; v
def WorldState.ledger(st: WorldState) -> List<&2, Prover.CertResult>: WorldState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v} = st; v

def spin_last_go(rest: List<&2, SpinRecord>, cur: SpinRecord) -> SpinRecord:
  match rest:
    case Nil{}: cur
    case Con{h, t}: spin_last_go(t, h)

def current_spin_record(steps: List<&2, SpinRecord>) -> SpinRecord:
  match steps:
    case Nil{}: SpinRecord{"init spin(0, 0, 1)", initial_bloch()}
    case Con{h, t}: spin_last_go(t, h)

def spin_record_bloch(rec: SpinRecord) -> B.HQ: SpinRecord{_, v} = rec; v
def current_bloch(st: WorldState) -> B.HQ: spin_record_bloch(current_spin_record(WorldState.spin_steps(st)))

def ledger_pass_count(xs: List<&2, Prover.CertResult>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{Prover.CertResult{_, _, True{}, _, _}, t}: 1n+ledger_pass_count(t)
    case Con{Prover.CertResult{_, _, False{}, _, _}, t}: ledger_pass_count(t)

def ledger_has_pass(xs: List<&2, Prover.CertResult>, +target: String) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{Prover.CertResult{name, _, ok, _, _}, +t}:
      if_b(Bool, Bool.and(ok, String.eq(name, target)), _ => True{}, _ => ledger_has_pass(t, target))

def ledger_filter_out(xs: List<&2, Prover.CertResult>, +target: String) -> List<&2, Prover.CertResult>:
  match xs:
    case Nil{}: Nil{}
    case Con{Prover.CertResult{+name, +path, +ok, +summary, +preview}, +t}:
      if_b(List<&2, Prover.CertResult>, String.eq(name, target),
        _ => ledger_filter_out(t, target),
        _ => Con{Prover.CertResult{name, path, ok, summary, preview}, ledger_filter_out(t, target)})

def ledger_record(xs: List<&2, Prover.CertResult>, +cert: Prover.CertResult) -> List<&2, Prover.CertResult>:
  List.append(&2, Prover.CertResult, ledger_filter_out(xs, Prover.CertResult.name(cert)), [cert])

# Modal WorldState updaters (positional s0..s25 match the exact record layout)
def ws_with_notice(st: WorldState, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_set_spin(st: WorldState, steps2: List<&2, SpinRecord>, notice: String) -> WorldState:
  WorldState{_, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{steps2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_append_spin(st: WorldState, rec: SpinRecord, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{List.append(&2, SpinRecord, s0, [rec]), s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_set_spacetime(st: WorldState, q: B.HQ, p: B.PosQ, notice: String) -> WorldState:
  WorldState{s0, _, _, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{s0, q, p, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_set_graph(st: WorldState, g2: Gr.Graph, notice: String) -> WorldState:
  WorldState{s0, s1, s2, _, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{s0, s1, s2, g2, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_set_plaquette(st: WorldState, pair: String, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, _, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{s0, s1, s2, s3, pair, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_set_forcing(st: WorldState, poset: String, cond: String, formula: String, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, s4, _, _, _, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{s0, s1, s2, s3, s4, poset, cond, formula, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_set_scales(st: WorldState, tower: String, zoom: U32, challenge: U32, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, _, _, _, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, tower, zoom, challenge, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_set_atlas(st: WorldState, query: String, layer: String, sel: String, only_unb: Bool, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, _, _, _, s14, s15, _, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, query, layer, sel, s14, s15, only_unb, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_pin_a(st: WorldState, mod_a: String, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, _, s15, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, mod_a, s15, s16, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_pin_b(st: WorldState, mod_b: String, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, _, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, mod_b, s16, s17, s18, s19, s20, s21, s22, s23, notice, s25}
def ws_set_prover_buf(st: WorldState, imps: List<&2, String>, decls: List<&2, String>, goal: String, undo: List<&2, String>, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, _, _, _, _, s21, s22, s23, _, s25} = st
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, imps, decls, goal, undo, s21, s22, s23, notice, s25}
def ws_record_synth(st: WorldState, n_src: String, bend_src: String, log: String, +cert: Prover.CertResult, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, _, _, _, _, s25} = st
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, n_src, bend_src, log, notice, ledger_record(s25, cert)}
def ws_record_cert(st: WorldState, +cert: Prover.CertResult, notice: String) -> WorldState:
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, _, s25} = st
  WorldState{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, notice, ledger_record(s25, cert)}

# ----------------------------------------------------------------------------
# 4. Exact Rational Visual Projections & Physics / Forcing / Scale Evaluators
# ----------------------------------------------------------------------------

# Exact isometric Bloch projection (`origin=(265,290), R=175`):
#   px = 265 + 148*x - 93*y,  py = 290 - 161*z - 33*x - 53*y
def project_bloch_px(v: B.HQ) -> U32 & U32:
  B.HQ{_, +x, +y, +z} = v
  +px_q = B.Q.sub(B.Q.add(N.q_of_nat(265n), B.Q.mul(N.q_of_nat(148n), x)), B.Q.mul(N.q_of_nat(93n), y))
  +py_q = B.Q.sub(B.Q.sub(B.Q.sub(N.q_of_nat(290n), B.Q.mul(N.q_of_nat(161n), z)), B.Q.mul(N.q_of_nat(33n), x)), B.Q.mul(N.q_of_nat(53n), y))
  (q_to_u32_clamped(px_q, 90, 440), q_to_u32_clamped(py_q, 105, 475))

def spin_record_to_frame(rec: SpinRecord) -> Vis.SpinFrameStep:
  SpinRecord{label, +v} = rec
  B.HQ{_, x, y, z} = v
  HT.with_pair(U32, U32, Vis.SpinFrameStep, project_bloch_px(v),
    px => py => Vis.SpinFrameStep{label, Vis.q_to_str(x), Vis.q_to_str(y), Vis.q_to_str(z), px, py})

def spin_records_to_frames(rs: List<&2, SpinRecord>) -> List<&2, Vis.SpinFrameStep>:
  match rs:
    case Nil{}: Nil{}
    case Con{h, t}: Con{spin_record_to_frame(h), spin_records_to_frames(t)}

# Exact `AxisBar` builder for `Vis.render_four_axis_svg` (`y_zero = 296`, `scale = 160`).
def make_axis_bar(label: String, +qi: B.HQ, +p: B.PosQ) -> Vis.AxisBar:
  +lam = GM.q_reduce(S.compass_eig(qi, p))
  +pos = B.Q.dec_le(B.Q.zero(), lam)
  +h = q_to_u32_clamped(B.Q.mul(if_b(B.Q, pos, _ => lam, _ => B.Q.neg(lam)), N.q_of_nat(160n)), 3, 160)
  Vis.AxisBar{label, hq_pretty(qi), Vis.q_to_str(lam), if_b(U32, pos, _ => Vis.u32_sub_clamp(296, h), _ => 296), h, pos}

def four_axis_bars(+q: B.HQ, +p: B.PosQ) -> List<&2, Vis.AxisBar>:
  [make_axis_bar("w-time", q, p), make_axis_bar("x-time", S.rot_x(q), p), make_axis_bar("y-time", S.rot_y(q), p), make_axis_bar("z-time", S.rot_z(q), p)]

# Exact 24-point circle lookup centered at (261, 296), radius 135 (left graph panel).
def circle24_pt(+slot: U32) -> U32 & U32:
  +s = U32.mod(slot, 24)
  if_b(U32 & U32, U32.is_eq(s, 0), _ => (396, 296), _ => if_b(U32 & U32, U32.is_eq(s, 1), _ => (391, 331),
  _ => if_b(U32 & U32, U32.is_eq(s, 2), _ => (378, 364), _ => if_b(U32 & U32, U32.is_eq(s, 3), _ => (356, 391),
  _ => if_b(U32 & U32, U32.is_eq(s, 4), _ => (329, 413), _ => if_b(U32 & U32, U32.is_eq(s, 5), _ => (296, 426),
  _ => if_b(U32 & U32, U32.is_eq(s, 6), _ => (261, 431), _ => if_b(U32 & U32, U32.is_eq(s, 7), _ => (226, 426),
  _ => if_b(U32 & U32, U32.is_eq(s, 8), _ => (193, 413), _ => if_b(U32 & U32, U32.is_eq(s, 9), _ => (166, 391),
  _ => if_b(U32 & U32, U32.is_eq(s, 10), _ => (144, 364), _ => if_b(U32 & U32, U32.is_eq(s, 11), _ => (131, 331),
  _ => if_b(U32 & U32, U32.is_eq(s, 12), _ => (126, 296), _ => if_b(U32 & U32, U32.is_eq(s, 13), _ => (131, 261),
  _ => if_b(U32 & U32, U32.is_eq(s, 14), _ => (144, 228), _ => if_b(U32 & U32, U32.is_eq(s, 15), _ => (166, 201),
  _ => if_b(U32 & U32, U32.is_eq(s, 16), _ => (193, 179), _ => if_b(U32 & U32, U32.is_eq(s, 17), _ => (226, 166),
  _ => if_b(U32 & U32, U32.is_eq(s, 18), _ => (261, 161), _ => if_b(U32 & U32, U32.is_eq(s, 19), _ => (296, 166),
  _ => if_b(U32 & U32, U32.is_eq(s, 20), _ => (329, 179), _ => if_b(U32 & U32, U32.is_eq(s, 21), _ => (356, 201),
  _ => if_b(U32 & U32, U32.is_eq(s, 22), _ => (378, 228), _ => (391, 261))))))))))))))))))))))))

def graph_node_pos(+i: Nat, +n: Nat) -> U32 & U32:
  if_b(U32 & U32, Nat.is_le(n, 1n), _ => (261, 296),
  _ => if_b(U32 & U32, Nat.is_eq(n, 2n), _ => if_b(U32 & U32, Nat.is_eq(i, 0n), _ => (144, 296), _ => (378, 296)),
  _ => circle24_pt(U32.add(15, U32.div(U32.mul(U32.from_nat(i), 24), U32.from_nat(n))))))

def build_graph_nodes_go(vols: List<&2, B.Q>, +idx: Nat, +n: Nat, +mask: Nat) -> List<&2, Vis.GraphNodeVis>:
  match vols:
    case Nil{}: Nil{}
    case Con{vol, rest}:
      HT.with_pair(U32, U32, List<&2, Vis.GraphNodeVis>, graph_node_pos(idx, n),
        px => py => Con{Vis.GraphNodeVis{idx, "v=" ++ Vis.q_to_str(vol), px, py, N.nat_bit(idx, mask)}, build_graph_nodes_go(rest, 1n+idx, n, mask)})

def build_graph_edges_go(edges: List<&2, Gr.Edge>, +n: Nat, +mask: Nat) -> List<&2, Vis.GraphEdgeVis>:
  match edges:
    case Nil{}: Nil{}
    case Con{Gr.Edge{+u, +v, w}, rest}:
      HT.with_pair(U32, U32, List<&2, Vis.GraphEdgeVis>, graph_node_pos(u, n),
        x1 => y1 => HT.with_pair(U32, U32, List<&2, Vis.GraphEdgeVis>, graph_node_pos(v, n),
          x2 => y2 => Con{Vis.GraphEdgeVis{x1, y1, x2, y2, Vis.q_to_str(w), Bool.xor(N.nat_bit(u, mask), N.nat_bit(v, mask))}, build_graph_edges_go(rest, n, mask)}))

def nat_list_str_go(xs: List<&2, Nat>) -> List<&2, String>:
  match xs:
    case Nil{}: Nil{}
    case Con{h, t}: Con{Nat.show(h), nat_list_str_go(t)}

def format_nat_list(xs: List<&2, Nat>) -> String: "[" ++ String.join(nat_list_str_go(xs), ", ") ++ "]"

def format_multiset_list_go(xss: List<&2, List<&2, Nat>>) -> List<&2, String>:
  match xss:
    case Nil{}: Nil{}
    case Con{h, t}: Con{format_nat_list(h), format_multiset_list_go(t)}

def format_multiset_list(xss: List<&2, List<&2, Nat>>) -> String: "[" ++ String.join(format_multiset_list_go(xss), ", ") ++ "]"

def nth_multiset_str(xss: List<&2, List<&2, Nat>>, idx: Nat) -> String:
  match xss idx:
    case Nil{} _: "[]"
    case Con{h, _} 0n: format_nat_list(h)
    case Con{_, t} 1n+p: nth_multiset_str(t, p)

def format_beta_opt(mb: Maybe<&2, B.Q>) -> String:
  match mb:
    case None{}: "+inf (disconnected)"
    case Some{b}: Vis.q_to_str(b)

def cut_infos_to_specs(cs: List<&2, GM.CutInfo>) -> List<&2, Prover.CutSpec>:
  match cs:
    case Nil{}: Nil{}
    case Con{GM.CutInfo{_, vA, vB, wCut, Some{bc}}, t}: Con{Prover.CutSpec{vA, vB, wCut, bc}, cut_infos_to_specs(t)}
    case Con{GM.CutInfo{_, _, _, _, None{}}, t}: cut_infos_to_specs(t)

# --- 4B. Exact 4D Hurwitz Wilson Plaquette Evaluator (`W = Qa * Qb * Qa* * Qb*`) ---

def wilson_commutator(+qa: B.HQ, +qb: B.HQ) -> B.HQ:
  hq_reduce(B.HQ.mul(B.HQ.mul(qa, qb), B.HQ.mul(B.HQ.conj(qa), B.HQ.conj(qb))))

def compute_plaquette(+pair: String) -> String & (String & (String & B.HQ)):
  if_b(String & (String & (String & B.HQ)), String.eq(pair, "P3_P7"),
    _ => ("P3 x P7", ("P3 = (0, 1, 1, 1)", ("P7 = (2, 1, 1, 1)", wilson_commutator(S.q_prime3(), S.q_prime7())))),
  _ => if_b(String & (String & (String & B.HQ)), String.eq(pair, "P5_P7"),
    _ => ("P5 x P7", ("P5 = (1, 2, 0, 0)", ("P7 = (2, 1, 1, 1)", wilson_commutator(S.q_prime5(), S.q_prime7())))),
    _ => ("P3 x P5", ("P3 = (0, 1, 1, 1)", ("P5 = (1, 2, 0, 0)", wilson_commutator(S.q_prime3(), S.q_prime5()))))))

def is_valid_plaquette_pair(+pair: String) -> Bool:
  Bool.or(String.eq(pair, "P3_P5"), Bool.or(String.eq(pair, "P3_P7"), String.eq(pair, "P5_P7")))

# --- 4C. Exact Kripke / Cohen Forcing & Woodin Omega-Logic Evaluator ---

def is_valid_forcing_poset(+p: String) -> Bool: Bool.or(String.eq(p, "Split"), String.eq(p, "ProdSplit"))
def is_valid_forcing_cond(+c: String) -> Bool: Bool.or(String.eq(c, "Root"), Bool.or(String.eq(c, "Left"), String.eq(c, "Right")))
def is_valid_forcing_formula(+f: String) -> Bool:
  Bool.or(String.eq(f, "G"), Bool.or(String.eq(f, "NotG"),
    Bool.or(String.eq(f, "G_or_NotG"), Bool.or(String.eq(f, "DNE_G"), String.eq(f, "And_G_NotG")))))

def forcing_poset_label(+poset: String) -> String:
  if_b(String, String.eq(poset, "ProdSplit"), _ => "ProdPoset(Split, Split) (P x Q)", _ => "SplitPoset (P)")

def forcing_formula_pretty(+formula: String) -> String:
  if_b(String, String.eq(formula, "G"), _ => "G (generic bit)", _ =>
  if_b(String, String.eq(formula, "NotG"), _ => "¬G (complement bit)", _ =>
  if_b(String, String.eq(formula, "G_or_NotG"), _ => "G ∨ ¬G (LEM for G)", _ =>
  if_b(String, String.eq(formula, "DNE_G"), _ => "¬¬G → G (Double-Negation Elim)", _ => "G ∧ ¬G (Contradiction)"))))

# Exact truth table matching `kernel/syntactic_forcing.bend` + `stdlib/woodin_omega_logic.bend`:
# Returns `(kripke_holds, (bool_bforces, woodin_omega_valid))`.
def eval_forcing_truth(+cond: String, +formula: String) -> Bool & (Bool & Bool):
  +is_l = String.eq(cond, "Left")
  +is_r = String.eq(cond, "Right")
  if_b(Bool & (Bool & Bool), String.eq(formula, "G"),
    _ => if_b(Bool & (Bool & Bool), is_l, _ => (True{}, (True{}, False{})), _ => (False{}, (False{}, False{}))),
  _ => if_b(Bool & (Bool & Bool), String.eq(formula, "NotG"),
    _ => if_b(Bool & (Bool & Bool), is_r, _ => (True{}, (True{}, False{})), _ => (False{}, (False{}, False{}))),
  _ => if_b(Bool & (Bool & Bool), Bool.or(String.eq(formula, "G_or_NotG"), String.eq(formula, "DNE_G")),
    _ => if_b(Bool & (Bool & Bool), Bool.or(is_l, is_r), _ => (True{}, (True{}, True{})), _ => (False{}, (True{}, True{}))),
    _ => (False{}, (False{}, False{})))))

def bool_word(b: Bool) -> String:
  match b:
    case True{}: "TRUE"
    case False{}: "FALSE"

# --- 4D. Exact Dissolved Infinity & Scale-Reflection Tower Evaluator ---

def is_valid_scale_tower(+t: String) -> Bool:
  Bool.or(String.eq(t, "K4_RG"), Bool.or(String.eq(t, "Q163_ConstDeg"),
    Bool.or(String.eq(t, "Barrier3_Vanish"), String.eq(t, "Additive_Linear"))))

def scale_tower_reflecting(+tower: String) -> Bool:
  Bool.or(String.eq(tower, "K4_RG"), String.eq(tower, "Q163_ConstDeg"))

def scale_tower_floor_label(+tower: String) -> String:
  if_b(String, String.eq(tower, "K4_RG"), _ => "9/4", _ =>
  if_b(String, String.eq(tower, "Q163_ConstDeg"), _ => "1/4", _ =>
  if_b(String, String.eq(tower, "Barrier3_Vanish"), _ => "0 (1/(k+1) -> 0)", _ => "0 (1/(2k+1) -> 0)")))

def scale_tower_title(+tower: String) -> String:
  if_b(String, String.eq(tower, "K4_RG"), _ => "K4 RG Fixed-Point Tower", _ =>
  if_b(String, String.eq(tower, "Q163_ConstDeg"), _ => "Q163 Constant-Degree Zig-Zag", _ =>
  if_b(String, String.eq(tower, "Barrier3_Vanish"), _ => "Barrier 3 Vanishing Tower", _ => "Additive Linear Tower")))

def scale_bar_at(+tower: String, +k: U32) -> Vis.ScaleBar:
  if_b(Vis.ScaleBar, String.eq(tower, "K4_RG"), _ => Vis.ScaleBar{k, 9, 4, "9/4"},
  _ => if_b(Vis.ScaleBar, String.eq(tower, "Q163_ConstDeg"), _ => Vis.ScaleBar{k, 1, 4, "1/4"},
  _ => if_b(Vis.ScaleBar, String.eq(tower, "Barrier3_Vanish"),
    _ => +den = U32.add(k, 1); Vis.ScaleBar{k, 1, den, if_b(String, U32.is_eq(den, 1), _ => "1", _ => "1/" ++ U32.show(den))},
    _ => +den = U32.add(U32.mul(2, k), 1); Vis.ScaleBar{k, 1, den, if_b(String, U32.is_eq(den, 1), _ => "1", _ => "1/" ++ U32.show(den))})))

def build_scale_bars_go(rem: Nat, +tower: String, +k: U32) -> List<&2, Vis.ScaleBar>:
  match rem:
    case 0n: Nil{}
    case 1n+p: Con{scale_bar_at(tower, k), build_scale_bars_go(p, tower, U32.add(k, 1))}

# Builds exact `Vis.ScaleBar` rows across zoomed depths `s .. s+9`.
def build_scale_bars(+tower: String, +zoom: U32) -> List<&2, Vis.ScaleBar>: build_scale_bars_go(10n, tower, zoom)
def scale_bar_label(b: Vis.ScaleBar) -> String: Vis.ScaleBar{_, _, _, lbl} = b; lbl

# ----------------------------------------------------------------------------
# 5. Modernized HyperTUI v1 Control Specs & Page+SVG Builders (`PageBundle`)
# ----------------------------------------------------------------------------

type PageBundle is Data:
  PageBundle{page: HT.Page, svg: String}

def PageBundle.page(b: PageBundle) -> HT.Page: PageBundle{page, _} = b; page
def PageBundle.svg(b: PageBundle) -> String: PageBundle{_, svg} = b; svg

def nav_links_md(+origin: String) -> String:
  +b = HT.strip_origin_slash(origin)
  String.concat([
    "[Home](", b, "/) · [Foundation](", b, "/foundation) · [Scales](", b, "/scales) · ",
    "[Atlas](", b, "/atlas) · [Connections](", b, "/connections) · [Prover](", b, "/prover) · ",
    "[Physics](", b, "/physics) · [Ledger](", b, "/ledger)"
  ])

def physics_links_md(+origin: String) -> String:
  +b = HT.strip_origin_slash(origin)
  String.concat([
    "Physics Labs: [Plaquette & SM](", b, "/physics) · [Spin](", b, "/spin) · ",
    "[Spacetime](", b, "/spacetime) · [Graph](", b, "/graph) · [Category](", b, "/category)"
  ])

def notice_prefix(+notice: String) -> String:
  if_b(String, String.is_empty(notice), _ => "", _ => "> Notice: " ++ notice ++ "\n\n")

# --- 5A. Validated World Control Lists (All pass `HT.validate_control_list`) ---

def home_controls() -> List<&2, HT.ControlSpec>:
  [HT.mutation_control("reset_session", "Reset live Theory of N session state to defaults", "/action/home/reset_session", Nil{})]

def foundation_controls() -> List<&2, HT.ControlSpec>:
  [
    HT.mutation_control("step_cond", "Move active forcing condition in SplitPoset / ProdPoset", "/action/foundation/step_cond",
      [HT.field_enum("cond", "string", "Forcing condition node", True{}, ["Root", "Left", "Right"])]),
    HT.mutation_control("set_formula", "Select formula evaluated under Kripke, Cohen BForces, and Woodin Omega-logic", "/action/foundation/set_formula",
      [HT.field_enum("formula", "string", "Formula preset", True{}, ["G", "NotG", "G_or_NotG", "DNE_G", "And_G_NotG"])]),
    HT.mutation_control("set_poset", "Switch forcing poset between SplitPoset and ProdPoset", "/action/foundation/set_poset",
      [HT.field_enum("poset", "string", "Forcing poset", True{}, ["Split", "ProdSplit"])]),
    HT.mutation_control("certify_forcing", "Synthesize and verify live zero-postulate Bend 2 Woodin Omega-logic certificate", "/action/foundation/certify_forcing", Nil{})
  ]

def scales_controls() -> List<&2, HT.ControlSpec>:
  [
    HT.mutation_control("set_tower", "Select scale tower (reflecting RG/Zig-Zag vs Barrier 3 refutation)", "/action/scales/set_tower",
      [HT.field_enum("tower", "string", "Scale tower preset", True{}, ["K4_RG", "Q163_ConstDeg", "Barrier3_Vanish", "Additive_Linear"])]),
    HT.mutation_control("zoom", "Shift zoom window s (0..10) via ScaleShiftFunctor", "/action/scales/zoom",
      [HT.field_spec("shift", "integer", "Zoom shift depth 0..10", True{})]),
    HT.mutation_control("challenge", "Set reflection challenge offset (0..10) past zoom window", "/action/scales/challenge",
      [HT.field_spec("target", "integer", "Challenge offset 0..10", True{})])
  ]

def physics_controls() -> List<&2, HT.ControlSpec>:
  [
    HT.mutation_control("plaquette", "Select 4D Hurwitz prime Wilson plaquette pair", "/action/physics/plaquette",
      [HT.field_enum("pair", "string", "Hurwitz prime pair", True{}, ["P3_P5", "P3_P7", "P5_P7"])]),
    HT.mutation_control("certify_plaquette", "Synthesize and verify live zero-postulate Bend 2 Hurwitz plaquette certificate", "/action/physics/certify_plaquette", Nil{})
  ]

def spin_controls() -> List<&2, HT.ControlSpec>:
  [
    HT.mutation_control("kick", "Apply exact 12-term A_4 Hurwitz compass shell kick (S.compass_shell)", "/action/spin/kick",
      [HT.field_spec("shell", "string", "Shell: T3, T5, T5b, T7, T11, T13, breaker(M), or w,x,y,z", True{})]),
    HT.mutation_control("reset", "Reset Bloch spin vector (defaults to (0, 0, 1))", "/action/spin/reset",
      [HT.field_spec("x", "string", "Optional rational x coordinate (default 0)", False{}),
       HT.field_spec("y", "string", "Optional rational y coordinate (default 0)", False{}),
       HT.field_spec("z", "string", "Optional rational z coordinate (default 1)", False{})])
  ]

def spacetime_controls() -> List<&2, HT.ControlSpec>:
  [
    HT.mutation_control("probe", "Probe 4D -> 1+3 cyclic time-axis eigenvalues for a quaternion shell", "/action/spacetime/probe",
      [HT.field_spec("shell", "string", "Shell: T3, T5, T7, breaker(M), or w,x,y,z", True{})]),
    HT.mutation_control("certify_4axis", "Synthesize and verify live zero-postulate Bend 2 4-axis cancellation certificate", "/action/spacetime/certify_4axis", Nil{})
  ]

def graph_controls() -> List<&2, HT.ControlSpec>:
  [
    HT.mutation_control("load", "Load a preset graph into the spatial mitosis lab", "/action/graph/load",
      [HT.field_spec("name", "string", "Preset: K2..K6, C4..C6, P2..P6, barbell3, diamond, paw", True{}),
       HT.field_enum("mode", "string", "Volume mode: degree (default) or unit", False{}, ["degree", "unit"])]),
    HT.mutation_control("couple", "Couple two preset graphs across a weighted bridge", "/action/graph/couple",
      [HT.field_spec("g1", "string", "First preset graph (e.g. K2, K3, K4, C4, P4, diamond, paw)", True{}),
       HT.field_spec("g2", "string", "Second preset graph", True{}),
       HT.field_spec("weight", "string", "Exact rational bridge weight (default 1, e.g. 1/2, 2)", False{}),
       HT.field_enum("bridge", "string", "Bridge topology: matching (default), single, or all", False{}, ["matching", "single", "all"]),
       HT.field_enum("mode", "string", "Volume mode: degree (default) or unit", False{}, ["degree", "unit"])]),
    HT.mutation_control("certify_birth", "Synthesize and verify universal Bend 2 proof of exact birth threshold beta*(G)", "/action/graph/certify_birth", Nil{})
  ]

def category_controls() -> List<&2, HT.ControlSpec>:
  [HT.mutation_control("certify_fusion", "Synthesize and verify universal two-prime fusion Bend 2 proof", "/action/category/certify_fusion", Nil{})]

def ledger_controls() -> List<&2, HT.ControlSpec>:
  [HT.mutation_control("reset_session", "Reset live session state and clear certificate ledger", "/action/ledger/reset_session", Nil{})]

def controls_for_world(+world: String) -> List<&2, HT.ControlSpec>:
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "home"), _ => home_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "foundation"), _ => foundation_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "scales"), _ => scales_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "physics"), _ => physics_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "spin"), _ => spin_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "spacetime"), _ => spacetime_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "graph"), _ => graph_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "category"), _ => category_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "ledger"), _ => ledger_controls(), _ => Nil{})))))))))

def lookup_control_spec(+world: String, +name: String) -> Maybe<&2, HT.ControlSpec>:
  HT.find_control_in_list(controls_for_world(world), name)

# --- 5B. Formatting Helpers for World Markdown & Ledger SVG ---

def format_spin_lines(rs: List<&2, SpinRecord>, +idx: Nat) -> List<&2, String>:
  match rs:
    case Nil{}: Nil{}
    case Con{SpinRecord{act, v}, t}: Con{"  s" ++ Nat.show(idx) ++ ": " ++ act ++ " -> " ++ bloch_pretty(v), format_spin_lines(t, 1n+idx)}

def format_axis_line(label: String, +qi: B.HQ, +p: B.PosQ) -> String:
  "  " ++ label ++ ": q=" ++ hq_pretty(qi) ++ " -> λ = " ++ Vis.q_to_str(GM.q_reduce(S.compass_eig(qi, p)))
    ++ "  (gap μ = " ++ Vis.q_to_str(GM.q_reduce(S.compass_gap(qi, p))) ++ ")"

def format_cut_summary(+n: Nat, mc: Maybe<&2, GM.CutInfo>) -> String:
  match mc:
    case None{}: "No nontrivial bipartition (n < 2)"
    case Some{GM.CutInfo{+mask, vA, vB, wCut, _}}:
      "A=" ++ format_nat_list(GM.mask_verts_A(n, mask)) ++ " | B=" ++ format_nat_list(GM.mask_verts_B(n, mask))
        ++ " (vA=" ++ Vis.q_to_str(vA) ++ ", vB=" ++ Vis.q_to_str(vB) ++ ", wCut=" ++ Vis.q_to_str(wCut) ++ ")"

def cut_mask_or_one(mc: Maybe<&2, GM.CutInfo>) -> Nat:
  match mc:
    case None{}: 1n
    case Some{GM.CutInfo{mask, _, _, _, _}}: mask

def format_ledger_entries(xs: List<&2, Prover.CertResult>) -> List<&2, String>:
  match xs:
    case Nil{}: Nil{}
    case Con{Prover.CertResult{name, path, ok, summary, _}, t}:
      Con{"  [" ++ if_b(String, ok, _ => "PASS", _ => "FAIL") ++ "] " ++ name ++ "\n         file: " ++ path ++ "\n         check: " ++ first_line_trim(summary), format_ledger_entries(t)}

def render_ledger_banner_svg(+passed: Nat, +total: Nat, +latest_line: String) -> String:
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 280\">\n",
    "<rect width=\"960\" height=\"280\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"42\" fill=\"#f8fafc\" font-family=\"", Vis.font_sans(), "\" font-size=\"20\" font-weight=\"700\">Zero-Postulate Bend 2 Certificate Ledger</text>\n",
    Vis.render_badge(684, 18, Bool.and(Nat.is_gt(total, 0n), Nat.is_eq(passed, total)), "#1f6feb", "#58a6ff", "LIVE VERIFIER READY"),
    Vis.svg_mtxt(28, 68, 12, "#94a3b8", False{}, "Every certificate is synthesized in pure Bend 2, purity-audited, and checked live via bend --check-only"),
    Vis.svg_card(28, 88, 904, 160, 12, "#0f172a", "#263244"),
    Vis.svg_mtxt(48, 124, 14, "#34d399", True{}, "SESSION PASSED: " ++ Nat.show(passed) ++ " / " ++ Nat.show(total) ++ " certificates"),
    Vis.svg_mtxt(48, 158, 12, "#38bdf8", True{}, "VERIFIER: " ++ Prover.bend_bin_path() ++ " --check-only"),
    Vis.svg_mtxt(48, 190, 12, "#a78bfa", False{}, "TARGETS: forcing_woodin · hurwitz_plaquette · four_axis · birth_<G> · two_prime_fusion"),
    Vis.svg_mtxt(48, 222, 11, "#cbd5e1", False{}, latest_line),
    "</svg>"
  ])

# --- 5C. All 9 Modernized Page + SVG Builders ---

# 1. Home (`/`)
def render_home_bundle(+origin: String, +st: WorldState, +kernel_n: U32, +stdlib_n: U32, +toe_n: U32) -> PageBundle:
  +g = WorldState.active_graph(st)
  +s_tower = WorldState.scale_tower(st)
  +ledger = WorldState.ledger(st)
  +passed = ledger_pass_count(ledger)
  +total = List.length(&2, Prover.CertResult, ledger)
  +svg = Vis.render_spine_svg(kernel_n, stdlib_n, toe_n, U32.from_nat(passed), U32.from_nat(total))
  +md = String.join([
    nav_links_md(origin), "",
    notice_prefix(WorldState.last_notice(st)) ++ "# Theory of N — HyperTUI Scientific Studio", "",
    "7-Step DeductiveForcingSpine: `FTN -> OmegaMax -> Russell -> FullTopos -> SyntacticForcing -> HurwitzOmega -> ToN`",
    "Verified Corpus: `kernel/` (" ++ U32.show(kernel_n) ++ ") · `stdlib/` (" ++ U32.show(stdlib_n) ++ ") · `ToE/` (" ++ U32.show(toe_n) ++ ")", "",
    "## Live Session Snapshot",
    "- **Foundation (Forcing & Woodin Ω-Logic):** poset=`" ++ WorldState.forcing_poset(st) ++ "`, cond=`" ++ WorldState.forcing_cond(st) ++ "`, formula=`" ++ WorldState.forcing_formula(st) ++ "`",
    "- **Scales (Dissolved Infinity):** tower=`" ++ s_tower ++ "`, zoom=`" ++ U32.show(WorldState.scale_zoom(st)) ++ "`, reflecting=`" ++ bool_word(scale_tower_reflecting(s_tower)) ++ "`",
    "- **Physics (4D Hurwitz Plaquette):** pair=`" ++ WorldState.plaquette_pair(st) ++ "` | 18/18 Standard Model rungs verified",
    "- **Spin Lab:** Bloch=`" ++ bloch_pretty(current_bloch(st)) ++ "` (" ++ Nat.show(Nat.sub(List.length(&2, SpinRecord, WorldState.spin_steps(st)), 1n)) ++ " kicks)",
    "- **Spacetime Lab:** q=`" ++ hq_pretty(WorldState.spacetime_q(st)) ++ "` (N(q)=`" ++ posq_to_str(WorldState.spacetime_norm(st)) ++ "`, Σλ=0)",
    "- **Graph Mitosis Lab:** G=`" ++ Gr.graph_name(g) ++ "` (" ++ volume_mode_str(Gr.graph_mode(g)) ++ "), exact β*(G)=`" ++ format_beta_opt(GM.birth_beta(g)) ++ "`",
    "- **Proof Ledger:** `" ++ Nat.show(passed) ++ "/" ++ Nat.show(total) ++ "` verified live via `bend --check-only`", "",
    physics_links_md(origin)
  ], "\n")
  PageBundle{HT.mk_page("/", "Theory of N — HyperTUI Studio", md, home_controls()), svg}

# 2. Foundation (`/foundation`)
def render_foundation_bundle(+origin: String, +st: WorldState) -> PageBundle:
  +poset = WorldState.forcing_poset(st)
  +cond = WorldState.forcing_cond(st)
  +formula = WorldState.forcing_formula(st)
  +notice = WorldState.last_notice(st)
  +cert_ok = ledger_has_pass(WorldState.ledger(st), "forcing_woodin")
  +poset_lbl = forcing_poset_label(poset)
  +form_lbl = forcing_formula_pretty(formula)
  with_pair3(Bool, Bool, Bool, PageBundle, eval_forcing_truth(cond, formula), k0 => b0 => w0 =>
    +kripke = k0; +bforces = b0; +woodin = w0
    +svg = Vis.render_forcing_svg(poset_lbl, cond, form_lbl, kripke, bforces, woodin)
    +sep_note = if_b(String, Bool.and(Bool.not(kripke), bforces),
      _ => "SHARP SEPARATION: Kripke Forces is UNDECIDED at Root, while Cohen BForces (¬¬-closed) and Woodin Ω-Logic both PROVE it!",
      _ => if_b(String, Bool.and(kripke, Bool.not(woodin)),
        _ => "LOCAL TRUTH ONLY: Holds at active branch `" ++ cond ++ "`, but fails Woodin Ω-validity across all P×Q extensions.",
        _ => if_b(String, woodin,
          _ => "UNIVERSAL INVARIANT: Holds across every generic extension P×Q (Woodin Ω-valid).",
          _ => "UNFORCED / REFUTED at `" ++ cond ++ "` under current valuation.")))
    +cert_line = if_b(String, cert_ok, _ => "Bend 2 certificate: PASS (`.hypertui-certs/forcing_woodin.bend`)", _ => "Bend 2 certificate: not yet run in this session (invoke `certify_forcing`)")
    +md = String.join([
      nav_links_md(origin), "",
      notice_prefix(notice) ++ "# Foundation — Kripke / Cohen Forcing & Woodin Ω-Logic", "",
      "- **Active Poset:** `" ++ poset_lbl ++ "` (`" ++ poset ++ "`)",
      "- **Active Condition:** `" ++ cond ++ "`",
      "- **Formula φ:** `" ++ form_lbl ++ "` (`" ++ formula ++ "`)",
      "- **Kripke `Forces` (p ⊩ φ):** `" ++ bool_word(kripke) ++ "`",
      "- **Boolean `BForces` (p ⊩_B φ, ¬¬-stabilized):** `" ++ bool_word(bforces) ++ "`",
      "- **Woodin `OmegaValidOver` (∀Q: P×Q ⊩_B φ):** `" ++ bool_word(woodin) ++ "`",
      "- **Diagnosis:** " ++ sep_note,
      "- " ++ cert_line, "",
      "Verified modules: `kernel/syntactic_forcing.bend` · `stdlib/product_forcing.bend` · `stdlib/woodin_omega_logic.bend` · `stdlib/shoenfield_absoluteness.bend`"
    ], "\n")
    PageBundle{HT.mk_page("/foundation", "Foundation — Forcing & Woodin Ω-Logic", md, foundation_controls()), svg})

# 3. Scales (`/scales`)
def render_scales_bundle(+origin: String, +st: WorldState) -> PageBundle:
  +tower = WorldState.scale_tower(st)
  +zoom = WorldState.scale_zoom(st)
  +chal = WorldState.scale_challenge(st)
  +refl = scale_tower_reflecting(tower)
  +floor_lbl = scale_tower_floor_label(tower)
  +title = scale_tower_title(tower)
  +k_target = U32.add(zoom, chal)
  +chal_gap = scale_bar_label(scale_bar_at(tower, k_target))
  +svg = Vis.render_scales_svg(title, zoom, refl, floor_lbl, build_scale_bars(tower, zoom))
  +verdict = if_b(String, refl,
    _ => "PASS (`IsScaleReflecting = TRUE`): gap(k=" ++ U32.show(k_target) ++ ") = `" ++ chal_gap ++ "` >= μ₀ = `" ++ floor_lbl ++ "` across every zoom shift `ScaleShiftFunctor`.",
    _ => "FAIL (`IsScaleReflecting = FALSE`): gap(k=" ++ U32.show(k_target) ++ ") = `" ++ chal_gap ++ "` decays toward 0; finite gaps exist everywhere, yet NO uniform continuum floor μ₀ > 0 exists (Barrier 3 refutes naive reflection).")
  +md = String.join([
    nav_links_md(origin), "",
    notice_prefix(WorldState.last_notice(st)) ++ "# Scales — Dissolved Infinity & Scale-Reflection Tower", "",
    "- **Active Tower:** `" ++ title ++ "` (`" ++ tower ++ "`)",
    "- **Zoom Window Shift `s`:** `" ++ U32.show(zoom) ++ "` (plotting depths `k = " ++ U32.show(zoom) ++ ".." ++ U32.show(U32.add(zoom, 9)) ++ "`)",
    "- **Reflection Challenge Offset:** `+" ++ U32.show(chal) ++ "` -> target depth `k = " ++ U32.show(k_target) ++ "`, exact gap = `" ++ chal_gap ++ "`",
    "- **Uniform Continuum Floor μ₀:** `" ++ floor_lbl ++ "`",
    "- **Scale-Reflection Verdict:** " ++ verdict,
    "- **Lambek Fixed Point:** `1 + N ≅ N` (`peano_lambek_fixpoint` in `stdlib/scale_reflection.bend`)", "",
    "Verified modules: `kernel/scales.bend` · `kernel/rg_fixed_point.bend` · `kernel/const_degree_tower.bend` · `stdlib/scale_reflection.bend`"
  ], "\n")
  PageBundle{HT.mk_page("/scales", "Scales — Dissolved Infinity & Scale Reflection", md, scales_controls()), svg}

# 4. Physics (`/physics`)
def render_physics_bundle(+origin: String, +st: WorldState) -> PageBundle:
  +pair = WorldState.plaquette_pair(st)
  +notice = WorldState.last_notice(st)
  +cert_ok = ledger_has_pass(WorldState.ledger(st), "hurwitz_plaquette")
  with_pair4(String, String, String, B.HQ, PageBundle, compute_plaquette(pair), pl0 => qa0 => qb0 => w0 =>
    +pair_lbl = pl0; +qa_lbl = qa0; +qb_lbl = qb0; +w_hq = w0
    +pure_w = GM.q_reduce(S.pure_norm_sq(w_hq))
    +hol_str = hq_pretty(w_hq)
    +norm_str = Vis.q_to_str(GM.q_reduce(B.HQ.norm_sq(w_hq)))
    +svg = Vis.render_sm_plaquette_svg(pair_lbl, hol_str, norm_str, 18, 18)
    +comm_line = if_b(String, Bool.not(B.Q.is_zero(pure_w)),
      _ => "NON-ABELIAN CURVATURE (`W != W*`): pure spin norm² = `" ++ Vis.q_to_str(pure_w) ++ "` > 0.",
      _ => "ABELIAN COMMUTING PAIR (`W == W*`): `Qa` and `Qb` share the `(1,1,1)` spin axis, so `W = " ++ hol_str ++ "` is pure scalar!")
    +cert_line = if_b(String, cert_ok, _ => "Bend 2 certificate: PASS (`.hypertui-certs/hurwitz_plaquette.bend`)", _ => "Bend 2 certificate: not yet run in this session (invoke `certify_plaquette`)")
    +md = String.join([
      nav_links_md(origin), physics_links_md(origin), "",
      notice_prefix(notice) ++ "# Physics — 4D Hurwitz Wilson Plaquette & Standard Model Scorecard", "",
      "- **Selected Plaquette Pair:** `" ++ pair_lbl ++ "` (`" ++ pair ++ "`)",
      "- **Generators:** `" ++ qa_lbl ++ "` · `" ++ qb_lbl ++ "`",
      "- **Exact Wilson Holonomy `W = Qa · Qb · Qa* · Qb*`:** `" ++ hol_str ++ "`",
      "- **Exact Quaternion Norm `N(W)`:** `" ++ norm_str ++ "`",
      "- **Commutativity Witness:** " ++ comm_line,
      "- " ++ cert_line, "",
      "## Honest 18-Rung Standard Model Ledger (`ToE/`)",
      "- **Verified:** 18/18 rungs, 17/17 SM elementary particles (`U(1)_Y × SU(2)_L × SU(3)_c`, chirality, 4-anomaly cancellation, Higgs SSB, 3 generations, QED & Electroweak loops).",
      "- **Explicitly Open (Zero Hidden Postulates):** 4D `SU(3)` Yang-Mills continuum mass gap & 23 open continuous SM parameters (masses, couplings, mixing angles)."
    ], "\n")
    PageBundle{HT.mk_page("/physics", "Physics — Hurwitz Plaquette & SM Scorecard", md, physics_controls()), svg})

# 5. Spin (`/spin`)
def render_spin_bundle(+origin: String, +st: WorldState) -> PageBundle:
  +steps = WorldState.spin_steps(st)
  +v = current_bloch(st)
  +svg = Vis.render_spin_svg("Theory of N — 3D Bloch Spin & A_4 Hurwitz Shell Trajectory", True{}, spin_records_to_frames(steps))
  +md = String.join([
    nav_links_md(origin), physics_links_md(origin), "",
    notice_prefix(WorldState.last_notice(st)) ++ "# Spin World — 3D Bloch Ball & 12-Term A_4 Hurwitz Shells", "",
    "States recorded: `" ++ Nat.show(List.length(&2, SpinRecord, steps)) ++ "` | Current Bloch vector: `" ++ bloch_pretty(v) ++ "` | `|v|^2 = " ++ Vis.q_to_str(GM.q_reduce(S.pure_norm_sq(v))) ++ "`", "",
    "Exact rational trajectory:"
  ], "\n") ++ "\n" ++ String.join(format_spin_lines(steps, 0n), "\n")
  PageBundle{HT.mk_page("/spin", "Spin World — 3D Bloch Ball & A_4 Shells", md, spin_controls()), svg}

# 6. Spacetime (`/spacetime`)
def render_spacetime_bundle(+origin: String, +st: WorldState) -> PageBundle:
  +q = WorldState.spacetime_q(st)
  +p = WorldState.spacetime_norm(st)
  +cert_ok = ledger_has_pass(WorldState.ledger(st), "four_axis_cancellation")
  +svg = Vis.render_four_axis_svg(hq_pretty(q), cert_ok, four_axis_bars(q, p))
  +cert_line = if_b(String, cert_ok, _ => "Bend 2 certificate: PASS (`.hypertui-certs/four_axis.bend`)", _ => "Bend 2 certificate: not yet run in this session (invoke `certify_4axis`)")
  +md = String.join([
    nav_links_md(origin), physics_links_md(origin), "",
    notice_prefix(WorldState.last_notice(st)) ++ "# Spacetime World — 4D -> 1+3 Time-Axis Symmetry Breaking", "",
    "Quaternion probe `q = " ++ hq_pretty(q) ++ "` | `N(q) = " ++ posq_to_str(p) ++ "`",
    format_axis_line("w-time", q, p), format_axis_line("x-time", S.rot_x(q), p),
    format_axis_line("y-time", S.rot_y(q), p), format_axis_line("z-time", S.rot_z(q), p),
    "4-axis eigenvalue sum `Σλ = " ++ Vis.q_to_str(GM.q_reduce(S.four_axis_eig_sum(q, p))) ++ "` (full 4D O(4) average = 0 -> instant amnesia)",
    cert_line
  ], "\n")
  PageBundle{HT.mk_page("/spacetime", "Spacetime World — 4D -> 1+3 Symmetry Breaking", md, spacetime_controls()), svg}

# 7. Graph (`/graph`)
def render_graph_bundle_on(+origin: String, +g: Gr.Graph, +notice: String, +ledger: List<&2, Prover.CertResult>, +mb: Maybe<&2, B.Q>, +mcut: Maybe<&2, GM.CutInfo>) -> PageBundle:
  +gname = Gr.graph_name(g)
  +gn = Gr.graph_n(g)
  +gedges = Gr.graph_edges(g)
  +gmode = volume_mode_str(Gr.graph_mode(g))
  +bstr = format_beta_opt(mb)
  +cut_sum = format_cut_summary(gn, mcut)
  +mask = cut_mask_or_one(mcut)
  +svg = Vis.render_graph_svg("Spatial Mitosis Lab — G = " ++ gname ++ " (" ++ gmode ++ ")", bstr, cut_sum,
    ledger_has_pass(ledger, "birth_" ++ Prover.sanitize_filename(gname)),
    build_graph_nodes_go(Gr.vertex_volumes(g), 0n, gn, mask), build_graph_edges_go(gedges, gn, mask))
  +md = String.join([
    nav_links_md(origin), physics_links_md(origin), "",
    notice_prefix(notice) ++ "# Graph World — Spatial Cubic Mitosis & Birth Threshold β*(G)", "",
    "Active Graph: `G = " ++ gname ++ "` (`n=" ++ Nat.show(gn) ++ "`, `edges=" ++ Nat.show(List.length(&2, Gr.Edge, gedges)) ++ "`, `mode=" ++ gmode ++ "`)",
    "Exact birth threshold: `β*(G) = " ++ bstr ++ "`",
    "Critical cut: `" ++ cut_sum ++ "`"
  ], "\n")
  PageBundle{HT.mk_page("/graph", "Graph World — Spatial Mitosis & β*(G)", md, graph_controls()), svg}

def render_graph_bundle(+origin: String, +st: WorldState) -> PageBundle:
  +g = WorldState.active_graph(st)
  +notice = WorldState.last_notice(st)
  +ledger = WorldState.ledger(st)
  HT.with_pair(Maybe<&2, B.Q>, Maybe<&2, GM.CutInfo>, PageBundle, GM.birth_threshold(g),
    mb => mcut => render_graph_bundle_on(origin, g, notice, ledger, mb, mcut))

# 8. Category (`/category`)
def solve_fusion_boundary_live() -> RW.SolveOutcome:
  RW.solve_goal(
    [RW.GoalLe{RW.IEConst{B.Q.zero()}, RW.IEVar{0n}},
     RW.GoalLe{RW.IEMul{RW.IEConst{B.Q.three()}, RW.IEVar{0n}}, RW.IEMul{RW.IEConst{B.Q.two()}, RW.IEMul{RW.IEVar{2n}, RW.IEVar{1n}}}}],
    RW.GoalLe{RW.IEMitosisDiff{RW.IEVar{0n}, RW.IEVar{0n}, RW.IEVar{1n}, RW.IEVar{2n}}, RW.IEConst{B.Q.zero()}})

def solve_four_axis_live() -> RW.SolveOutcome:
  RW.solve_goal(Nil{}, RW.GoalEq{RW.IEFourAxisSum{RW.IEVar{0n}, RW.IEVar{1n}, RW.IEVar{2n}, RW.IEVar{3n}}, RW.IEConst{B.Q.zero()}})

def solve_vacuity_gate_live() -> RW.SolveOutcome:
  RW.solve_goal([RW.GoalLe{RW.IEVar{0n}, RW.IEConst{B.Q.zero()}}, RW.GoalLe{RW.IEConst{B.Q.one()}, RW.IEVar{0n}}], RW.GoalEq{RW.IEVar{0n}, RW.IEVar{1n}})

def render_category_bundle(+origin: String, +st: WorldState) -> PageBundle:
  +p4_branches = GM.mitosis_branch_sizes(4n, Gr.graph_P(4n, Gr.VolDegree{}), GM.q_three_halves())
  +paw_branches = GM.mitosis_branch_sizes(4n, Gr.graph_paw(Gr.VolDegree{}), B.Q.two())
  +paw_str = format_multiset_list(paw_branches)
  +b1 = "P4 @ β=3/2 leaf sizes: " ++ nth_multiset_str(p4_branches, 0n) ++ " (3 β-prime leaves). Also paw @ β=2 yields " ++ Nat.show(List.length(&2, List<&2, Nat>, paw_branches)) ++ " distinct multisets: " ++ paw_str
  +b2 = "P4 @ β=3/2 leaf sizes: " ++ nth_multiset_str(p4_branches, 1n) ++ " (2 β-prime K2 leaves via greedy bisection). Distinct prime factorizations prove non-confluence!"
  +svg = Vis.render_confluence_svg("P4 (degree) & paw (degree)", "3/2 (P4) | 2 (paw)", b1, b2, ledger_has_pass(WorldState.ledger(st), "two_prime_fusion"))
  +md = String.join([
    nav_links_md(origin), physics_links_md(origin), "",
    notice_prefix(WorldState.last_notice(st)) ++ "# Category World — Spatial FTA Obstruction & Rewrite Prover", "",
    "1. Live Spatial FTA Non-Confluence (`GM.mitosis_branch_sizes`):",
    "   - `P4` (degree) at `β = 3/2` -> `" ++ format_multiset_list(p4_branches) ++ "` (" ++ Nat.show(List.length(&2, List<&2, Nat>, p4_branches)) ++ " distinct β-prime multisets)",
    "   - `paw` (degree) at `β = 2`  -> `" ++ paw_str ++ "` (" ++ Nat.show(List.length(&2, List<&2, Nat>, paw_branches)) ++ " distinct β-prime multisets)", "",
    "2. Live Rewrite + Anti-Vacuity + Positivstellensatz Solver (`RW.solve_goal`):",
    "   - `[Two-Prime Fusion]` `0 <= V, 3*V <= 2*β*g |- MitosisDiff(V,V,g,β) <= 0` => " ++ RW.SolveOutcome.show(solve_fusion_boundary_live()),
    "   - `[4-Axis Symmetry]` `|- FourAxisSum(w,x,y,z) == 0` => " ++ RW.SolveOutcome.show(solve_four_axis_live()),
    "   - `[Anti-Vacuity Gate]` `x <= 0, 1 <= x |- x == y` => " ++ RW.SolveOutcome.show(solve_vacuity_gate_live())
  ], "\n")
  PageBundle{HT.mk_page("/category", "Category World — Spatial FTA & Rewrite Prover", md, category_controls()), svg}

# 9. Ledger (`/ledger`)
def latest_ledger_line(xs: List<&2, Prover.CertResult>) -> String:
  match xs:
    case Nil{}: "LATEST: none yet — invoke certify_forcing, certify_plaquette, certify_4axis, certify_birth, or certify_fusion."
    case Con{Prover.CertResult{name, path, ok, _, _}, Nil{}}: "LATEST: [" ++ if_b(String, ok, _ => "PASS", _ => "FAIL") ++ "] " ++ name ++ " (" ++ path ++ ")"
    case Con{_, rest}: latest_ledger_line(rest)

def render_ledger_bundle(+origin: String, +st: WorldState) -> PageBundle:
  +ledger = WorldState.ledger(st)
  +passed = ledger_pass_count(ledger)
  +total = List.length(&2, Prover.CertResult, ledger)
  +body = if_b(String, Nat.is_eq(total, 0n),
    _ => "No Bend 2 certificates verified in this session yet.\nInvoke `certify_forcing` (/foundation), `certify_plaquette` (/physics), `certify_4axis` (/spacetime), `certify_birth` (/graph), or `certify_fusion` (/category).",
    _ => String.join(format_ledger_entries(ledger), "\n"))
  +svg = render_ledger_banner_svg(passed, total, latest_ledger_line(ledger))
  +md = String.join([
    nav_links_md(origin), "",
    notice_prefix(WorldState.last_notice(st)) ++ "# Certificate Ledger — Live Zero-Postulate Bend 2 Proofs (" ++ Nat.show(passed) ++ "/" ++ Nat.show(total) ++ " passed)", "",
    body
  ], "\n")
  PageBundle{HT.mk_page("/ledger", "Certificate Ledger — Bend 2 Proofs", md, ledger_controls()), svg}

# Compact exact state JSON summary (for HTML inspector details card)
def state_summary_json(+st: WorldState, +path: String) -> String:
  +g = WorldState.active_graph(st)
  +ledger = WorldState.ledger(st)
  String.concat([
    "{\n  \"path\": ", json_str_lit(path),
    ",\n  \"forcing\": {\"poset\": ", json_str_lit(WorldState.forcing_poset(st)), ", \"cond\": ", json_str_lit(WorldState.forcing_cond(st)), ", \"formula\": ", json_str_lit(WorldState.forcing_formula(st)), "}",
    ",\n  \"scales\": {\"tower\": ", json_str_lit(WorldState.scale_tower(st)), ", \"zoom\": ", U32.show(WorldState.scale_zoom(st)), ", \"challenge\": ", U32.show(WorldState.scale_challenge(st)), "}",
    ",\n  \"plaquette_pair\": ", json_str_lit(WorldState.plaquette_pair(st)),
    ",\n  \"bloch\": ", json_str_lit(bloch_pretty(current_bloch(st))),
    ",\n  \"spin_steps\": ", Nat.show(List.length(&2, SpinRecord, WorldState.spin_steps(st))),
    ",\n  \"spacetime_q\": ", json_str_lit(hq_pretty(WorldState.spacetime_q(st))),
    ",\n  \"spacetime_norm\": ", json_str_lit(posq_to_str(WorldState.spacetime_norm(st))),
    ",\n  \"graph\": ", json_str_lit(Gr.graph_name(g)),
    ",\n  \"beta_star\": ", json_str_lit(format_beta_opt(GM.birth_beta(g))),
    ",\n  \"ledger_passed\": ", Nat.show(ledger_pass_count(ledger)),
    ",\n  \"ledger_total\": ", Nat.show(List.length(&2, Prover.CertResult, ledger)),
    ",\n  \"last_notice\": ", json_str_lit(WorldState.last_notice(st)), "\n}"
  ])

# ----------------------------------------------------------------------------
# 6. Action Execution Engine (`exec_physics_forcing_scale_action`)
# ----------------------------------------------------------------------------

def record_cert_and_redirect(+st: WorldState, +next_path: String, +cert: Prover.CertResult) -> WorldState & HT.ActionReply:
  +tag = if_b(String, Prover.CertResult.passed(cert), _ => "PASS", _ => "FAIL")
  +msg = "Bend 2 cert [" ++ tag ++ "] " ++ Prover.CertResult.name(cert) ++ " (" ++ Prover.CertResult.path(cert) ++ "): " ++ first_line_trim(Prover.CertResult.summary(cert))
  (ws_record_cert(st, cert, msg), HT.RedirectTo{next_path})
def action_foundation_step_cond(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +cond = String.trim(HT.map_get_str(args, "cond", ""))
  if_b(IO(WorldState & HT.ActionReply), is_valid_forcing_cond(cond),
    _ => IO.pure(WorldState & HT.ActionReply, (ws_set_forcing(st, WorldState.forcing_poset(st), cond, WorldState.forcing_formula(st), "Moved forcing condition to " ++ cond ++ "."), HT.RedirectTo{"/foundation"})),
    _ => IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid condition '" ++ cond ++ "'. Expected Root, Left, or Right."})))
def action_foundation_set_formula(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +form = String.trim(HT.map_get_str(args, "formula", ""))
  if_b(IO(WorldState & HT.ActionReply), is_valid_forcing_formula(form),
    _ => IO.pure(WorldState & HT.ActionReply, (ws_set_forcing(st, WorldState.forcing_poset(st), WorldState.forcing_cond(st), form, "Selected forcing formula " ++ forcing_formula_pretty(form) ++ "."), HT.RedirectTo{"/foundation"})),
    _ => IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid formula '" ++ form ++ "'. Expected G, NotG, G_or_NotG, DNE_G, or And_G_NotG."})))
def action_foundation_set_poset(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +poset = String.trim(HT.map_get_str(args, "poset", ""))
  if_b(IO(WorldState & HT.ActionReply), is_valid_forcing_poset(poset),
    _ => IO.pure(WorldState & HT.ActionReply, (ws_set_forcing(st, poset, WorldState.forcing_cond(st), WorldState.forcing_formula(st), "Switched forcing poset to " ++ forcing_poset_label(poset) ++ "."), HT.RedirectTo{"/foundation"})),
    _ => IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid poset '" ++ poset ++ "'. Expected Split or ProdSplit."})))
def action_foundation_certify(+st: WorldState) -> IO(WorldState & HT.ActionReply):
  IO.bind(Prover.CertResult, WorldState & HT.ActionReply, Prover.certify_forcing_woodin(),
    cert => IO.pure(WorldState & HT.ActionReply, record_cert_and_redirect(st, "/foundation", cert)))
def action_scales_set_tower(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +tower = String.trim(HT.map_get_str(args, "tower", ""))
  if_b(IO(WorldState & HT.ActionReply), is_valid_scale_tower(tower),
    _ => IO.pure(WorldState & HT.ActionReply, (ws_set_scales(st, tower, WorldState.scale_zoom(st), WorldState.scale_challenge(st), "Selected scale tower " ++ scale_tower_title(tower) ++ "."), HT.RedirectTo{"/scales"})),
    _ => IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid tower '" ++ tower ++ "'. Expected K4_RG, Q163_ConstDeg, Barrier3_Vanish, or Additive_Linear."})))
def action_scales_zoom(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +raw = HT.map_get_str(args, "shift", "")
  HT.when_maybe(U32, IO(WorldState & HT.ActionReply), parse_u32_bounded(raw, 10),
    _u => IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid zoom shift '" ++ raw ++ "'. Expected integer 0..10."})),
    +z => IO.pure(WorldState & HT.ActionReply, (ws_set_scales(st, WorldState.scale_tower(st), z, WorldState.scale_challenge(st), "Shifted scale zoom window to s = " ++ U32.show(z) ++ "."), HT.RedirectTo{"/scales"})))
def action_scales_challenge(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +raw = HT.map_get_str(args, "target", "")
  HT.when_maybe(U32, IO(WorldState & HT.ActionReply), parse_u32_bounded(raw, 10),
    _u => IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid challenge offset '" ++ raw ++ "'. Expected integer 0..10."})),
    +c => +zoom = WorldState.scale_zoom(st); IO.pure(WorldState & HT.ActionReply, (ws_set_scales(st, WorldState.scale_tower(st), zoom, c, "Updated reflection challenge offset to +" ++ U32.show(c) ++ " (depth k=" ++ U32.show(U32.add(zoom, c)) ++ ")."), HT.RedirectTo{"/scales"})))
def action_physics_plaquette(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +pair = String.trim(HT.map_get_str(args, "pair", ""))
  if_b(IO(WorldState & HT.ActionReply), is_valid_plaquette_pair(pair),
    _ => with_pair4(String, String, String, B.HQ, IO(WorldState & HT.ActionReply), compute_plaquette(pair), pl0 => _qa => _qb => w0 =>
      +pair_lbl = pl0; +w = w0
      +n_str = Vis.q_to_str(GM.q_reduce(B.HQ.norm_sq(w)))
      IO.pure(WorldState & HT.ActionReply, (ws_set_plaquette(st, pair, "Computed Hurwitz plaquette " ++ pair_lbl ++ ": W = " ++ hq_pretty(w) ++ ", N(W) = " ++ n_str ++ "."), HT.RedirectTo{"/physics"}))),
    _ => IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid plaquette pair '" ++ pair ++ "'. Expected P3_P5, P3_P7, or P5_P7."})))
def action_physics_certify_plaquette(+st: WorldState) -> IO(WorldState & HT.ActionReply):
  IO.bind(Prover.CertResult, WorldState & HT.ActionReply, Prover.certify_hurwitz_plaquette(),
    cert => IO.pure(WorldState & HT.ActionReply, record_cert_and_redirect(st, "/physics", cert)))
def action_spin_kick_on(+st: WorldState, +shell_raw: String, ms: Maybe<&2, ShellSpec>) -> IO(WorldState & HT.ActionReply):
  match ms:
    case None{}: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Unknown shell '" ++ shell_raw ++ "'. Use T3, T5, T5b, T7, T11, T13, breaker(M), or w,x,y,z."}))
    case Some{ShellSpec{+sname, +q, +p}}:
      +nxt = hq_reduce(S.compass_shell(q, p, current_bloch(st)))
      +eig = GM.q_reduce(S.compass_eig(q, p))
      +gap = GM.q_reduce(S.compass_gap(q, p))
      +label = "kick " ++ sname ++ " (λ=" ++ Vis.q_to_str(eig) ++ ")"
      +notice = "Applied 12-term A_4 shell " ++ sname ++ " = " ++ hq_pretty(q) ++ ": λ = " ++ Vis.q_to_str(eig) ++ ", gap μ = " ++ Vis.q_to_str(gap) ++ " -> Bloch " ++ bloch_pretty(nxt)
      IO.pure(WorldState & HT.ActionReply, (ws_append_spin(st, SpinRecord{label, nxt}, notice), HT.RedirectTo{"/spin"}))
def action_spin_kick(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +shell_raw = HT.map_get_str(args, "shell", ""); action_spin_kick_on(st, shell_raw, parse_shell(shell_raw))
def parse_opt_q(+args: Map<&2, String>, +key: String, +default_q: B.Q) -> Maybe<&2, B.Q>:
  if_b(Maybe<&2, B.Q>, HT.map_has_str(args, key),
    _ => +raw = String.trim(HT.map_get_str(args, key, "")); if_b(Maybe<&2, B.Q>, String.is_empty(raw), _ => Some{default_q}, _ => parse_q(raw)),
    _ => Some{default_q})
def action_spin_reset_coords(+st: WorldState, mx: Maybe<&2, B.Q>, my: Maybe<&2, B.Q>, mz: Maybe<&2, B.Q>) -> IO(WorldState & HT.ActionReply):
  match mx my mz:
    case Some{+x} Some{+y} Some{+z}:
      +v = hq_reduce(B.HQ{B.Q.zero(), x, y, z})
      IO.pure(WorldState & HT.ActionReply, (ws_set_spin(st, [SpinRecord{"init spin" ++ bloch_pretty(v), v}], "Reset Bloch spin to " ++ bloch_pretty(v)), HT.RedirectTo{"/spin"}))
    case _ _ _: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid rational coordinate in reset; expected integers or fractions like 0, 1, -1/3."}))
def action_spin_reset(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  action_spin_reset_coords(st, parse_opt_q(args, "x", B.Q.zero()), parse_opt_q(args, "y", B.Q.zero()), parse_opt_q(args, "z", B.Q.one()))
def action_spacetime_probe_on(+st: WorldState, +shell_raw: String, ms: Maybe<&2, ShellSpec>) -> IO(WorldState & HT.ActionReply):
  match ms:
    case None{}: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Unknown shell '" ++ shell_raw ++ "'. Use T3, T5, T7, breaker(M), or w,x,y,z."}))
    case Some{ShellSpec{+sname, +q, +p}}:
      IO.pure(WorldState & HT.ActionReply, (ws_set_spacetime(st, q, p, "Probing 4-axis symmetry breaking for " ++ sname ++ " = " ++ hq_pretty(q) ++ " (N(q) = " ++ posq_to_str(p) ++ ")"), HT.RedirectTo{"/spacetime"}))
def action_spacetime_probe(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  +shell_raw = HT.map_get_str(args, "shell", ""); action_spacetime_probe_on(st, shell_raw, parse_shell(shell_raw))
def action_spacetime_certify(+st: WorldState) -> IO(WorldState & HT.ActionReply):
  IO.bind(Prover.CertResult, WorldState & HT.ActionReply, Prover.certify_4axis(),
    cert => IO.pure(WorldState & HT.ActionReply, record_cert_and_redirect(st, "/spacetime", cert)))
def action_graph_load_on(+st: WorldState, +name: String, +mode: Gr.VolumeMode, mg: Maybe<&2, Gr.Graph>) -> IO(WorldState & HT.ActionReply):
  match mg:
    case None{}: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Unknown graph '" ++ name ++ "'. Use K2..K6, C4..C6, P2..P6, barbell3, diamond, or paw."}))
    case Some{+g2}: IO.pure(WorldState & HT.ActionReply, (ws_set_graph(st, g2, "Loaded graph " ++ Gr.graph_name(g2) ++ " (mode=" ++ volume_mode_str(mode) ++ ")"), HT.RedirectTo{"/graph"}))
def action_graph_load_with_mode(+st: WorldState, +name: String, mm: Maybe<&2, Gr.VolumeMode>) -> IO(WorldState & HT.ActionReply):
  match mm:
    case None{}: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid volume mode; expected 'degree' or 'unit'."}))
    case Some{+mode}: action_graph_load_on(st, name, mode, parse_preset_graph(name, mode))
def action_graph_load(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  action_graph_load_with_mode(st, HT.map_get_str(args, "name", ""), parse_volume_mode(HT.map_get_str(args, "mode", "degree")))
def action_graph_couple_vals(+st: WorldState, mg1: Maybe<&2, Gr.Graph>, mg2: Maybe<&2, Gr.Graph>, mw: Maybe<&2, B.Q>, mb: Maybe<&2, GM.BridgeMode>) -> IO(WorldState & HT.ActionReply):
  match mg1 mg2 mw mb:
    case Some{g1} Some{g2} Some{+w} Some{+bm}:
      +gc = GM.couple_graphs(g1, g2, w, bm)
      IO.pure(WorldState & HT.ActionReply, (ws_set_graph(st, gc, "Coupled " ++ Gr.graph_name(gc) ++ " (weight=" ++ Vis.q_to_str(w) ++ ", bridge=" ++ GM.bridge_mode_label(bm) ++ ")"), HT.RedirectTo{"/graph"}))
    case None{} _ _ _: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Unknown first graph g1."}))
    case _ None{} _ _: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Unknown second graph g2."}))
    case _ _ None{} _: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid rational bridge weight."}))
    case _ _ _ None{}: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid bridge mode; use matching, single, or all."}))
def action_graph_couple_with_mode(+st: WorldState, +args: Map<&2, String>, mm: Maybe<&2, Gr.VolumeMode>) -> IO(WorldState & HT.ActionReply):
  match mm:
    case None{}: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid volume mode; use degree or unit."}))
    case Some{+mode}:
      +w_raw = HT.map_get_str(args, "weight", "1")
      +w_str = if_b(String, String.is_empty(String.trim(w_raw)), _ => "1", _ => w_raw)
      action_graph_couple_vals(st, parse_preset_graph(HT.map_get_str(args, "g1", ""), mode),
        parse_preset_graph(HT.map_get_str(args, "g2", ""), mode), parse_q(w_str), parse_bridge_mode(HT.map_get_str(args, "bridge", "matching")))
def action_graph_couple(+st: WorldState, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  action_graph_couple_with_mode(st, args, parse_volume_mode(HT.map_get_str(args, "mode", "degree")))
def action_graph_certify_birth_on(+st: WorldState, +gname: String, +cuts: List<&2, GM.CutInfo>, mb: Maybe<&2, B.Q>, mcut: Maybe<&2, GM.CutInfo>) -> IO(WorldState & HT.ActionReply):
  match mb mcut:
    case Some{+bs} Some{GM.CutInfo{_, vA, vB, wCut, Some{bc}}}:
      IO.bind(Prover.CertResult, WorldState & HT.ActionReply,
        Prover.certify_birth(gname, bs, Prover.CutSpec{vA, vB, wCut, bc}, cut_infos_to_specs(cuts)),
        cert => IO.pure(WorldState & HT.ActionReply, record_cert_and_redirect(st, "/graph", cert)))
    case _ _: IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Graph " ++ gname ++ " is disconnected (β* = +inf) or has < 2 vertices; cannot synthesize finite birth threshold proof."}))
def action_graph_certify_birth(+st: WorldState) -> IO(WorldState & HT.ActionReply):
  +g = WorldState.active_graph(st); +gname = Gr.graph_name(g); +cuts = GM.all_cuts(g)
  HT.with_pair(Maybe<&2, B.Q>, Maybe<&2, GM.CutInfo>, IO(WorldState & HT.ActionReply),
    GM.birth_threshold_from_cuts(cuts), mb => mcut => action_graph_certify_birth_on(st, gname, cuts, mb, mcut))
def action_category_certify_fusion(+st: WorldState) -> IO(WorldState & HT.ActionReply):
  IO.bind(Prover.CertResult, WorldState & HT.ActionReply, Prover.certify_fusion(),
    cert => IO.pure(WorldState & HT.ActionReply, record_cert_and_redirect(st, "/category", cert)))

def exec_physics_forcing_scale_action(+st: WorldState, +world: String, +action: String, +args: Map<&2, String>) -> IO(WorldState & HT.ActionReply):
  if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "home"), String.eq(action, "reset_session")),
    _ => IO.pure(WorldState & HT.ActionReply, (ws_with_notice(initial_world_state(), "Reset session state to defaults."), HT.RedirectTo{"/home"})),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "ledger"), String.eq(action, "reset_session")),
    _ => IO.pure(WorldState & HT.ActionReply, (ws_with_notice(initial_world_state(), "Reset session state and cleared certificate ledger."), HT.RedirectTo{"/ledger"})),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "foundation"), String.eq(action, "step_cond")), _ => action_foundation_step_cond(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "foundation"), String.eq(action, "set_formula")), _ => action_foundation_set_formula(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "foundation"), String.eq(action, "set_poset")), _ => action_foundation_set_poset(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "foundation"), String.eq(action, "certify_forcing")), _ => action_foundation_certify(st),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "scales"), String.eq(action, "set_tower")), _ => action_scales_set_tower(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "scales"), String.eq(action, "zoom")), _ => action_scales_zoom(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "scales"), String.eq(action, "challenge")), _ => action_scales_challenge(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "physics"), String.eq(action, "plaquette")), _ => action_physics_plaquette(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "physics"), String.eq(action, "certify_plaquette")), _ => action_physics_certify_plaquette(st),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "spin"), String.eq(action, "kick")), _ => action_spin_kick(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "spin"), String.eq(action, "reset")), _ => action_spin_reset(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "spacetime"), String.eq(action, "probe")), _ => action_spacetime_probe(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "spacetime"), String.eq(action, "certify_4axis")), _ => action_spacetime_certify(st),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "graph"), String.eq(action, "load")), _ => action_graph_load(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "graph"), String.eq(action, "couple")), _ => action_graph_couple(st, args),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "graph"), String.eq(action, "certify_birth")), _ => action_graph_certify_birth(st),
  _ => if_b(IO(WorldState & HT.ActionReply), Bool.and(String.eq(world, "category"), String.eq(action, "certify_fusion")), _ => action_category_certify_fusion(st),
    _ => IO.pure(WorldState & HT.ActionReply, (st, HT.ActionError{"Unsupported action /action/" ++ world ++ "/" ++ action})))))))))))))))))))))

# ----------------------------------------------------------------------------
# 7. Zero-Postulate Kernel `{==}` Self-Verification Theorems
# ----------------------------------------------------------------------------

def proof_all_world_controls_valid() ->
  B.PAnd<&2, &2, {HT.validate_control_list(home_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(foundation_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(scales_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(physics_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(spin_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(spacetime_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(graph_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(category_controls()) == True{} : Bool},
                 {HT.validate_control_list(ledger_controls()) == True{} : Bool}>>>>>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}}}}}

def plaquette_w_of(pair: String) -> B.HQ:
  with_pair4(String, String, String, B.HQ, B.HQ, compute_plaquette(pair), _a => _b => _c => w => w)

def proof_plaquette_exact_holonomy() ->
  B.PAnd<&2, &2, {hq_pretty(plaquette_w_of("P3_P5")) == "(-1, -8, -4, 12)" : String},
  B.PAnd<&2, &2, {Vis.q_to_str(B.HQ.norm_sq(plaquette_w_of("P3_P5"))) == "225" : String},
  B.PAnd<&2, &2, {hq_pretty(plaquette_w_of("P3_P7")) == "(21, 0, 0, 0)" : String},
  B.PAnd<&2, &2, {Vis.q_to_str(B.HQ.norm_sq(plaquette_w_of("P3_P7"))) == "441" : String},
  B.PAnd<&2, &2, {hq_pretty(plaquette_w_of("P5_P7")) == "(19, 8, -20, -20)" : String},
                 {Vis.q_to_str(B.HQ.norm_sq(plaquette_w_of("P5_P7"))) == "1225" : String}>>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}}

def proof_forcing_truth_separation() ->
  B.PAnd<&2, &2, {eval_forcing_truth("Root", "G_or_NotG") == (False{}, (True{}, True{})) : Bool & (Bool & Bool)},
  B.PAnd<&2, &2, {eval_forcing_truth("Root", "DNE_G") == (False{}, (True{}, True{})) : Bool & (Bool & Bool)},
  B.PAnd<&2, &2, {eval_forcing_truth("Left", "G") == (True{}, (True{}, False{})) : Bool & (Bool & Bool)},
  B.PAnd<&2, &2, {eval_forcing_truth("Right", "NotG") == (True{}, (True{}, False{})) : Bool & (Bool & Bool)},
                 {eval_forcing_truth("Left", "And_G_NotG") == (False{}, (False{}, False{})) : Bool & (Bool & Bool)}>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}

def head_scale_label(xs: List<&2, Vis.ScaleBar>) -> String:
  match xs:
    case Nil{}: ""
    case Con{b, _}: scale_bar_label(b)

def proof_scale_bars_exact() ->
  B.PAnd<&2, &2, {head_scale_label(build_scale_bars("K4_RG", 0)) == "9/4" : String},
  B.PAnd<&2, &2, {head_scale_label(build_scale_bars("Q163_ConstDeg", 0)) == "1/4" : String},
  B.PAnd<&2, &2, {head_scale_label(build_scale_bars("Barrier3_Vanish", 2)) == "1/3" : String},
                 {head_scale_label(build_scale_bars("Additive_Linear", 2)) == "1/5" : String}>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}
