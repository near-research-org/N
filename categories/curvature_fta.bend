import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./graphs.bend as Gr
import ./mitosis.bend as M
import ./curvature_flow.bend as CF

# ============================================================================
# Theory of N (`ToN`) - Category Island: Universal Curvature-Flow Prime
# Factorization & Discrete Ollivier-Ricci Lichnerowicz -> Mitosis Bridge
# (`categories/curvature_fta.bend`)
#
# Built directly on `Base` and verified sibling islands (`rationals.bend`,
# `polynomials.bend`, `naturals.bend`, `graphs.bend`, `mitosis.bend`,
# `curvature_flow.bend`) in 100% pure constructive Bend 2: ZERO axioms,
# ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
#
# Part 1 — Universal Simultaneous-Surgery Prime Factorization (ALL finite graphs):
#   1. Generic edge-curvature predicates (`is_neg_of_curv`), simultaneous
#      negative-curvature surgery wave (`surgery_wave`), curvature-primality
#      (`is_curv_prime`), and canonical Ricci flow (`canonical_ricci_flow`).
#   2. `surgery_wave_strictly_shrinks`: any non-prime graph strictly loses edges.
#   3. `ricci_flow_terminates_prime` & `ricci_flow_prime_is_fixed_point`:
#      EVERY finite graph reaches a curvature-prime fixed point within
#      `edge_count(g)` waves (instantiated for BOTH `CF.forman_ricci` and
#      `CF.forman_ricci_2d`).
#   4. `ricci_flow_confluent`: ANY two valid simultaneous-wave schedules
#      reaching prime graphs from `g` produce the EXACT SAME prime graph.
#   5. `GraphIso` & `ricci_flow_iso_invariant` / `ricci_flow_unique_up_to_iso`:
#      for ANY isomorphism-invariant curvature predicate, canonical Ricci flow
#      preserves graph isomorphism, giving unique isomorphism-invariant prime
#      factorization on ALL finite graphs (plus universal relabeling invariance
#      of `comb_degree`, `has_edge`, and `GraphIso`, plus concrete `Barbell3`
#      and `C_4` 2D Forman witnesses).
#
# Part 2 — Discrete Ollivier-Ricci Lichnerowicz Theorem & Mitosis Bridge:
#   6. Pure-rational `AbsLe`, `q_abs`, `q_max`, and the Wasserstein-1
#      `coupling_to_contraction` lemma on explicit finite transport plans.
#   7. `MarkovSpace`, `HasOllivierCurvature`, and `discrete_lichnerowicz_theorem`:
#      for ANY rational eigenvalue `mu` (`mu <= 1` OR `mu > 1`) of a non-constant
#      eigenfunction on a `kappa`-curved space (`kappa <= 1`), `kappa <= mu`.
#   8. `positive_curvature_forces_mitosis_prime`: bridges `discrete_lichnerowicz_theorem`
#      directly into `M.spectral_gap_forces_prime` (`beta * kappa >= 3` implies
#      mitosis stability `unified <= mitosis`).
#   9. Concrete finite witness on `K_4`: explicit optimal transport couplings
#      (`W_1 = 1/3`, `kappa(K_4) = 2/3`), universal Lichnerowicz bound on `K_4`,
#      concrete eigenfunction (`mu = 4/3`), and mitosis stability bridge.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Logic, Nat-Order, Edge-Length & Edge-Membership Helpers
# ----------------------------------------------------------------------------

def split_bool(-P: Bool -> Type, +b: Bool,
  t: @+h: {b == True{} : Bool} -> P(True{}),
  f: @+h: {b == False{} : Bool} -> P(False{})) -> P(b):
  match b t f:
    case True{} t _: t({==})
    case False{} _ f: f({==})

def bool_not_false_imp_true(+b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b h:
    case True{} _: {==}
    case False{} h0: B.Empty.elim({False{} == True{} : Bool}, B.Bool.true_ne_false(h0))

def bool_not_true_imp_false(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b h:
    case True{} h0: B.Empty.elim({True{} == False{} : Bool}, B.Bool.false_ne_true(h0))
    case False{} _: {==}

def bool_false_of_not_true(+b: Bool, h: B.Not({b == True{} : Bool})) -> {b == False{} : Bool}:
  match b h:
    case True{} h0: B.Empty.elim({True{} == False{} : Bool}, h0({==}))
    case False{} _: {==}

def nat_is_eq_refl(+a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: nat_is_eq_refl(p)

def nat_is_eq_sound(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+q h0: B.Empty.elim({0n == 1n+q : Nat}, B.Bool.false_ne_true(h0))
    case 1n+p 0n h0: B.Empty.elim({1n+p == 0n : Nat}, B.Bool.false_ne_true(h0))
    case 1n+p 1n+q h1: Equal.cong(Nat, Nat, t => 1n+t, p, q, nat_is_eq_sound(p, q, h1))

def nat_le_succ_l_r(+a: Nat, +b: Nat, h: N.NatLe(a, b)) -> N.NatLe(1n+a, 1n+b):
  match h:
    case B.ExIntro{+d, e}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, d), b, e)}

def nat_le_succ_r(+a: Nat, +b: Nat, h: N.NatLe(a, b)) -> N.NatLe(a, 1n+b):
  match h:
    case B.ExIntro{+d, e}:
      B.ExIntro{1n+d, Equal.trans(Nat, Nat.add(a, 1n+d), 1n+Nat.add(a, d), 1n+b,
        N.nat_add_succ_r(a, d), Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, d), b, e))}

def nat_lt_of_le_succ(+a: Nat, +b: Nat, h: N.NatLe(a, b)) -> N.NatLt(a, 1n+b):
  match h:
    case B.ExIntro{+d, e}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, d), b, e)}

def nat_lt_succ_l_r(+a: Nat, +b: Nat, h: N.NatLt(a, b)) -> N.NatLt(1n+a, 1n+b):
  match h:
    case B.ExIntro{+d, e}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(a, d), b, e)}

def nat_le_of_lt_le_succ(+a: Nat, +b: Nat, +f: Nat, hlt: N.NatLt(a, b), hle: N.NatLe(b, 1n+f)) -> N.NatLe(a, f):
  match hlt hle:
    case B.ExIntro{+d1, e1} B.ExIntro{+d2, e2}:
      +h = Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, d2)), Nat.add(1n+Nat.add(a, d1), d2), 1n+f,
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, Nat.add(d1, d2)), Nat.add(Nat.add(a, d1), d2),
          Equal.sym(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(a, Nat.add(d1, d2)), N.nat_add_assoc(a, d1, d2))),
        Equal.trans(Nat, Nat.add(1n+Nat.add(a, d1), d2), Nat.add(b, d2), 1n+f,
          Equal.cong(Nat, Nat, t => Nat.add(t, d2), 1n+Nat.add(a, d1), b, e1), e2))
      B.ExIntro{Nat.add(d1, d2), N.nat_succ_inj(Nat.add(a, Nat.add(d1, d2)), f, h)}

def nat_le_zero_eq(+a: Nat, h: N.NatLe(a, 0n)) -> {a == 0n : Nat}:
  match h:
    case B.ExIntro{+d, e}: N.nat_add_eq_zero_l(a, d, e)

def edge_u(e: Gr.Edge) -> Nat:
  Gr.Edge{u, _, _} = e
  u

def edge_v(e: Gr.Edge) -> Nat:
  Gr.Edge{_, v, _} = e
  v

def edge_w(e: Gr.Edge) -> B.Q:
  Gr.Edge{_, _, w} = e
  w

def edge_len(edges: List<&2, Gr.Edge>) -> Nat:
  match edges:
    case Nil{}: 0n
    case Con{_, rest}: 1n+edge_len(rest)

def edge_count(g: Gr.Graph) -> Nat:
  edge_len(Gr.graph_edges(g))

def edge_len_zero_imp_nil(edges: List<&2, Gr.Edge>, h: {edge_len(edges) == 0n : Nat}) -> {edges == Nil{} : List<&2, Gr.Edge>}:
  match edges h:
    case Nil{} _: {==}
    case Con{e, rest} h0: B.Empty.elim({Con{e, rest} == Nil{} : List<&2, Gr.Edge>}, N.nat_succ_ne_zero(edge_len(rest), h0))

def EdgeIn(+e: Gr.Edge, edges: List<&2, Gr.Edge>) -> Data:
  match edges:
    case Nil{}: Empty
    case Con{h, t}: B.POr<&2, &2, {e == h : Gr.Edge}, EdgeIn(e, t)>

def AllIn(sub: List<&2, Gr.Edge>, +full: List<&2, Gr.Edge>) -> Data:
  match sub:
    case Nil{}: Unit
    case Con{e, rest}: B.PAnd<&2, &2, EdgeIn(e, full), AllIn(rest, full)>

def all_in_cons_r(sub: List<&2, Gr.Edge>, +h: Gr.Edge, +full: List<&2, Gr.Edge>, ha: AllIn(sub, full)) -> AllIn(sub, Con{h, full}):
  match sub ha:
    case Nil{} _: Unit{}
    case Con{_, rest} B.AndIntro{he, hr}: B.AndIntro{B.OrR{he}, all_in_cons_r(rest, h, full, hr)}

def all_in_refl(edges: List<&2, Gr.Edge>) -> AllIn(edges, edges):
  match edges:
    case Nil{}: Unit{}
    case Con{+e, +rest}: B.AndIntro{B.OrL{{==}}, all_in_cons_r(rest, e, rest, all_in_refl(rest))}

# ----------------------------------------------------------------------------
# 2. Part 1: Universal Simultaneous-Surgery Prime Factorization
# ----------------------------------------------------------------------------

def is_neg_of_curv(~curv: @+g: Gr.Graph -> Gr.Edge -> B.Q, +g: Gr.Graph, e: Gr.Edge) -> Bool:
  Gr.q_lt(curv(g, e), B.Q.zero())

def nonneg_curv_of_not_neg(~curv: @+g: Gr.Graph -> Gr.Edge -> B.Q, +g: Gr.Graph, +e: Gr.Edge,
  h: {is_neg_of_curv(~curv, g, e) == False{} : Bool}) -> B.Q.nonneg(curv(g, e)):
  B.Q.le_of_dec(B.Q.zero(), curv(g, e), bool_not_false_imp_true(B.Q.dec_le(B.Q.zero(), curv(g, e)), h))

def neg_curv_of_is_neg(~curv: @+g: Gr.Graph -> Gr.Edge -> B.Q, +g: Gr.Graph, +e: Gr.Edge,
  h: {is_neg_of_curv(~curv, g, e) == True{} : Bool}) -> B.Q.lt(curv(g, e), B.Q.zero()):
  B.Q.lt_of_dec(curv(g, e), B.Q.zero(), bool_not_true_imp_false(B.Q.dec_le(B.Q.zero(), curv(g, e)), h))

def is_neg_forman_1d(+g: Gr.Graph, e: Gr.Edge) -> Bool: is_neg_of_curv(~CF.forman_ricci, g, e)
def is_neg_forman_2d(+g: Gr.Graph, e: Gr.Edge) -> Bool: is_neg_of_curv(~CF.forman_ricci_2d, g, e)

def filter_nonneg_edges(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph, edges: List<&2, Gr.Edge>) -> List<&2, Gr.Edge>:
  match edges:
    case Nil{}: Nil{}
    case Con{+e, rest}: CF.cons_edge_if(Bool.not(is_neg(g, e)), e, filter_nonneg_edges(~is_neg, g, rest))

def all_nonneg_edges(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph, edges: List<&2, Gr.Edge>) -> Bool:
  match edges:
    case Nil{}: True{}
    case Con{e, rest}: Bool.and(Bool.not(is_neg(g, e)), all_nonneg_edges(~is_neg, g, rest))

def surgery_wave(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph) -> Gr.Graph:
  Gr.Graph{name, n, edges, mode} = g
  Gr.Graph{name, n, filter_nonneg_edges(~is_neg, g, edges), mode}

def is_curv_prime_bool(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph) -> Bool:
  all_nonneg_edges(~is_neg, g, Gr.graph_edges(g))

def is_curv_prime(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph) -> Data:
  {is_curv_prime_bool(~is_neg, g) == True{} : Bool}

def canonical_ricci_flow(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, fuel: Nat, +g: Gr.Graph) -> Gr.Graph:
  match fuel:
    case 0n: g
    case 1n+f: canonical_ricci_flow(~is_neg, f, surgery_wave(~is_neg, g))

def ricci_prime_of(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph) -> Gr.Graph:
  canonical_ricci_flow(~is_neg, edge_count(g), g)

# --- Membership & Fixed-Point Characterizations ---

def all_nonneg_elim(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  edges: List<&2, Gr.Edge>, +e: Gr.Edge,
  hall: {all_nonneg_edges(~is_neg, g, edges) == True{} : Bool}, hin: EdgeIn(e, edges)) ->
  {Bool.not(is_neg(g, e)) == True{} : Bool}:
  match edges hall hin:
    case Nil{} _ h0: B.Empty.elim({Bool.not(is_neg(g, e)) == True{} : Bool}, h0)
    case Con{+h, +t} hall1 hin1:
      match hin1:
        case B.OrL{heq}:
          %Equal.sym(Gr.Edge, e, h, heq) : {Bool.not(is_neg(g, _)) == True{} : Bool}
          B.Bool.and_left(Bool.not(is_neg(g, h)), all_nonneg_edges(~is_neg, g, t), hall1)
        case B.OrR{ht}:
          all_nonneg_elim(~is_neg, g, t, e, B.Bool.and_right(Bool.not(is_neg(g, h)), all_nonneg_edges(~is_neg, g, t), hall1), ht)

def prime_every_edge_not_neg(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  hprime: is_curv_prime(~is_neg, g), +e: Gr.Edge, hin: EdgeIn(e, Gr.graph_edges(g))) -> {is_neg(g, e) == False{} : Bool}:
  bool_not_true_imp_false(is_neg(g, e), all_nonneg_elim(~is_neg, g, Gr.graph_edges(g), e, hprime, hin))

def prime_every_edge_nonneg_curv(~curv: @+g: Gr.Graph -> Gr.Edge -> B.Q, +g: Gr.Graph,
  hprime: is_curv_prime(~(+g0 => e0 => is_neg_of_curv(~curv, g0, e0)), g),
  +e: Gr.Edge, hin: EdgeIn(e, Gr.graph_edges(g))) -> B.Q.nonneg(curv(g, e)):
  nonneg_curv_of_not_neg(~curv, g, e, prime_every_edge_not_neg(~(+g0 => e0 => is_neg_of_curv(~curv, g0, e0)), g, hprime, e, hin))

def filter_nonneg_fixed_of_all(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  edges: List<&2, Gr.Edge>, +hall: {all_nonneg_edges(~is_neg, g, edges) == True{} : Bool}) ->
  {filter_nonneg_edges(~is_neg, g, edges) == edges : List<&2, Gr.Edge>}:
  match edges hall:
    case Nil{} _: {==}
    case Con{+e, +rest} +hall1:
      +hk = B.Bool.and_left(Bool.not(is_neg(g, e)), all_nonneg_edges(~is_neg, g, rest), hall1)
      +hr = filter_nonneg_fixed_of_all(~is_neg, g, rest, B.Bool.and_right(Bool.not(is_neg(g, e)), all_nonneg_edges(~is_neg, g, rest), hall1))
      Equal.trans(List<&2, Gr.Edge>,
        CF.cons_edge_if(Bool.not(is_neg(g, e)), e, filter_nonneg_edges(~is_neg, g, rest)),
        Con{e, filter_nonneg_edges(~is_neg, g, rest)}, Con{e, rest},
        Equal.cong(Bool, List<&2, Gr.Edge>, b => CF.cons_edge_if(b, e, filter_nonneg_edges(~is_neg, g, rest)), Bool.not(is_neg(g, e)), True{}, hk),
        Equal.cong(List<&2, Gr.Edge>, List<&2, Gr.Edge>, t => Con{e, t}, filter_nonneg_edges(~is_neg, g, rest), rest, hr))

def surgery_wave_fixed_of_prime(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  hprime: is_curv_prime(~is_neg, g)) -> {surgery_wave(~is_neg, g) == g : Gr.Graph}:
  match g hprime:
    case Gr.Graph{+name, +n, +edges, +mode} hp:
      +g0 = {Gr.Graph{name, n, edges, mode} : Gr.Graph}
      Equal.cong(List<&2, Gr.Edge>, Gr.Graph, es => Gr.Graph{name, n, es, mode},
        filter_nonneg_edges(~is_neg, g0, edges), edges, filter_nonneg_fixed_of_all(~is_neg, g0, edges, hp))

def edge_in_filter_intro_step(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  +h: Gr.Edge, +rest: List<&2, Gr.Edge>, +e: Gr.Edge, +b: Bool,
  hb: {Bool.not(is_neg(g, h)) == b : Bool}, hin: EdgeIn(e, Con{h, rest}),
  hkeep: {Bool.not(is_neg(g, e)) == True{} : Bool},
  ih: EdgeIn(e, rest) -> EdgeIn(e, filter_nonneg_edges(~is_neg, g, rest))) ->
  EdgeIn(e, CF.cons_edge_if(b, h, filter_nonneg_edges(~is_neg, g, rest))):
  match b hb hin:
    case True{} _ hin1:
      match hin1:
        case B.OrL{heq}: B.OrL{heq}
        case B.OrR{ht}: B.OrR{ih(ht)}
    case False{} hb0 hin1:
      match hin1:
        case B.OrL{heq}:
          +hbad = Equal.trans(Bool, True{}, Bool.not(is_neg(g, e)), False{},
            Equal.sym(Bool, Bool.not(is_neg(g, e)), True{}, hkeep),
            Equal.trans(Bool, Bool.not(is_neg(g, e)), Bool.not(is_neg(g, h)), False{},
              Equal.cong(Gr.Edge, Bool, x => Bool.not(is_neg(g, x)), e, h, heq), hb0))
          B.Empty.elim(EdgeIn(e, filter_nonneg_edges(~is_neg, g, rest)), B.Bool.true_ne_false(hbad))
        case B.OrR{ht}: ih(ht)

def edge_in_filter_intro(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  edges: List<&2, Gr.Edge>, +e: Gr.Edge, hin: EdgeIn(e, edges),
  +hkeep: {Bool.not(is_neg(g, e)) == True{} : Bool}) -> EdgeIn(e, filter_nonneg_edges(~is_neg, g, edges)):
  match edges hin:
    case Nil{} h0: B.Empty.elim(EdgeIn(e, Nil{}), h0)
    case Con{+h, +rest} hin1:
      edge_in_filter_intro_step(~is_neg, g, h, rest, e, Bool.not(is_neg(g, h)), {==}, hin1, hkeep,
        ht => edge_in_filter_intro(~is_neg, g, rest, e, ht, hkeep))

# --- Theorem 1.1: Universal Wave Progress (`surgery_wave_strictly_shrinks`) ---

def filter_len_le_step(+b: Bool, e: Gr.Edge, +filtered: List<&2, Gr.Edge>, +n: Nat,
  ih: N.NatLe(edge_len(filtered), n)) -> N.NatLe(edge_len(CF.cons_edge_if(b, e, filtered)), 1n+n):
  match b:
    case True{}: nat_le_succ_l_r(edge_len(filtered), n, ih)
    case False{}: nat_le_succ_r(edge_len(filtered), n, ih)

def filter_nonneg_len_le(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  edges: List<&2, Gr.Edge>) -> N.NatLe(edge_len(filter_nonneg_edges(~is_neg, g, edges)), edge_len(edges)):
  match edges:
    case Nil{}: N.nat_le_refl(0n)
    case Con{+e, +rest}:
      filter_len_le_step(Bool.not(is_neg(g, e)), e, filter_nonneg_edges(~is_neg, g, rest), edge_len(rest),
        filter_nonneg_len_le(~is_neg, g, rest))

def filter_len_lt_step(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  +e: Gr.Edge, +rest: List<&2, Gr.Edge>, +b: Bool,
  hnot: {Bool.and(b, all_nonneg_edges(~is_neg, g, rest)) == False{} : Bool},
  ih: {all_nonneg_edges(~is_neg, g, rest) == False{} : Bool} -> N.NatLt(edge_len(filter_nonneg_edges(~is_neg, g, rest)), edge_len(rest))) ->
  N.NatLt(edge_len(CF.cons_edge_if(b, e, filter_nonneg_edges(~is_neg, g, rest))), 1n+edge_len(rest)):
  match b hnot:
    case True{} hnot1: nat_lt_succ_l_r(edge_len(filter_nonneg_edges(~is_neg, g, rest)), edge_len(rest), ih(hnot1))
    case False{} _: nat_lt_of_le_succ(edge_len(filter_nonneg_edges(~is_neg, g, rest)), edge_len(rest), filter_nonneg_len_le(~is_neg, g, rest))

def filter_nonneg_len_lt(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  edges: List<&2, Gr.Edge>, hnot: {all_nonneg_edges(~is_neg, g, edges) == False{} : Bool}) ->
  N.NatLt(edge_len(filter_nonneg_edges(~is_neg, g, edges)), edge_len(edges)):
  match edges hnot:
    case Nil{} h0: B.Empty.elim(N.NatLt(0n, 0n), B.Bool.true_ne_false(h0))
    case Con{+e, +rest} hnot1:
      filter_len_lt_step(~is_neg, g, e, rest, Bool.not(is_neg(g, e)), hnot1,
        hr => filter_nonneg_len_lt(~is_neg, g, rest, hr))

# THEOREM 1.1: Any non-prime finite graph strictly loses edges under one simultaneous wave.
def surgery_wave_strictly_shrinks(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  hnot: {is_curv_prime_bool(~is_neg, g) == False{} : Bool}) -> N.NatLt(edge_count(surgery_wave(~is_neg, g)), edge_count(g)):
  match g hnot:
    case Gr.Graph{+name, +n, +edges, +mode} hn:
      filter_nonneg_len_lt(~is_neg, Gr.Graph{name, n, edges, mode}, edges, hn)

def surgery_wave_strictly_shrinks_not_prime(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  hnot: B.Not(is_curv_prime(~is_neg, g))) -> N.NatLt(edge_count(surgery_wave(~is_neg, g)), edge_count(g)):
  surgery_wave_strictly_shrinks(~is_neg, g, bool_false_of_not_true(is_curv_prime_bool(~is_neg, g), hnot))

# --- Theorem 1.2: Universal Termination & Prime Existence ---

def canonical_ricci_flow_fixed_of_prime(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool,
  +fuel: Nat, +g: Gr.Graph, +hprime: is_curv_prime(~is_neg, g)) -> {canonical_ricci_flow(~is_neg, fuel, g) == g : Gr.Graph}:
  match fuel:
    case 0n: {==}
    case 1n+f:
      +hstep = surgery_wave_fixed_of_prime(~is_neg, g, hprime)
      Equal.trans(Gr.Graph, canonical_ricci_flow(~is_neg, f, surgery_wave(~is_neg, g)), canonical_ricci_flow(~is_neg, f, g), g,
        Equal.cong(Gr.Graph, Gr.Graph, x => canonical_ricci_flow(~is_neg, f, x), surgery_wave(~is_neg, g), g, hstep),
        canonical_ricci_flow_fixed_of_prime(~is_neg, f, g, hprime))

def canonical_ricci_flow_add(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, a: Nat, b: Nat, +g: Gr.Graph) ->
  {canonical_ricci_flow(~is_neg, Nat.add(a, b), g) == canonical_ricci_flow(~is_neg, b, canonical_ricci_flow(~is_neg, a, g)) : Gr.Graph}:
  match a:
    case 0n: {==}
    case 1n+ap: canonical_ricci_flow_add(~is_neg, ap, b, surgery_wave(~is_neg, g))

def ricci_flow_terminates_zero(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph,
  hle: N.NatLe(edge_count(g), 0n)) -> is_curv_prime(~is_neg, g):
  +hnil = edge_len_zero_imp_nil(Gr.graph_edges(g), nat_le_zero_eq(edge_count(g), hle))
  %Equal.sym(List<&2, Gr.Edge>, Gr.graph_edges(g), Nil{}, hnil) : {all_nonneg_edges(~is_neg, g, _) == True{} : Bool}
  {==}

def ricci_flow_terminates_go(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool,
  +fuel: Nat, +g: Gr.Graph, hle: N.NatLe(edge_count(g), fuel)) -> is_curv_prime(~is_neg, canonical_ricci_flow(~is_neg, fuel, g)):
  match fuel hle:
    case 0n hle0: ricci_flow_terminates_zero(~is_neg, g, hle0)
    case 1n+f hle1:
      split_bool(
        _ => is_curv_prime(~is_neg, canonical_ricci_flow(~is_neg, 1n+f, g)),
        is_curv_prime_bool(~is_neg, g),
        +hp => (
          +hfix = canonical_ricci_flow_fixed_of_prime(~is_neg, 1n+f, g, hp)
          %Equal.sym(Gr.Graph, canonical_ricci_flow(~is_neg, 1n+f, g), g, hfix) : is_curv_prime(~is_neg, _)
          hp
        ),
        +hn => (
          +hlt = surgery_wave_strictly_shrinks(~is_neg, g, hn)
          ricci_flow_terminates_go(~is_neg, f, surgery_wave(~is_neg, g),
            nat_le_of_lt_le_succ(edge_count(surgery_wave(~is_neg, g)), edge_count(g), f, hlt, hle1))
        ))

# THEOREM 1.2: Universal Termination & Prime Existence for EVERY finite graph `g`.
def ricci_flow_terminates_prime(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph) ->
  is_curv_prime(~is_neg, canonical_ricci_flow(~is_neg, edge_count(g), g)):
  ricci_flow_terminates_go(~is_neg, edge_count(g), g, N.nat_le_refl(edge_count(g)))

def ricci_flow_prime_is_fixed_point(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph) ->
  {surgery_wave(~is_neg, ricci_prime_of(~is_neg, g)) == ricci_prime_of(~is_neg, g) : Gr.Graph}:
  surgery_wave_fixed_of_prime(~is_neg, ricci_prime_of(~is_neg, g), ricci_flow_terminates_prime(~is_neg, g))

def ricci_flow_fuel_stable(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph, +k: Nat,
  hge: N.NatLe(edge_count(g), k)) -> {canonical_ricci_flow(~is_neg, k, g) == ricci_prime_of(~is_neg, g) : Gr.Graph}:
  match hge:
    case B.ExIntro{+d, hd}:
      +p = ricci_prime_of(~is_neg, g)
      +h1 = Equal.cong(Nat, Gr.Graph, m => canonical_ricci_flow(~is_neg, m, g), k, Nat.add(edge_count(g), d),
        Equal.sym(Nat, Nat.add(edge_count(g), d), k, hd))
      +h2 = canonical_ricci_flow_add(~is_neg, edge_count(g), d, g)
      +h3 = canonical_ricci_flow_fixed_of_prime(~is_neg, d, p, ricci_flow_terminates_prime(~is_neg, g))
      Equal.trans(Gr.Graph, canonical_ricci_flow(~is_neg, k, g), canonical_ricci_flow(~is_neg, Nat.add(edge_count(g), d), g), p,
        h1, Equal.trans(Gr.Graph, canonical_ricci_flow(~is_neg, Nat.add(edge_count(g), d), g), canonical_ricci_flow(~is_neg, d, p), p, h2, h3))

# --- Theorem 1.3: Universal Canonical Determinism / Confluence ---

def ValidWaveTrace(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g1: Gr.Graph, +g2: Gr.Graph, trace: List<&2, Gr.Graph>) -> Data:
  match trace:
    case Nil{}: {g1 == g2 : Gr.Graph}
    case Con{+mid, rest}: B.PAnd<&2, &2, {surgery_wave(~is_neg, g1) == mid : Gr.Graph}, ValidWaveTrace(~is_neg, mid, g2, rest)>

def canonical_flow_trace_list(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, fuel: Nat, +g: Gr.Graph) -> List<&2, Gr.Graph>:
  match fuel:
    case 0n: Nil{}
    case 1n+f:
      +nxt = surgery_wave(~is_neg, g)
      Con{nxt, canonical_flow_trace_list(~is_neg, f, nxt)}

def canonical_flow_trace_valid(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, fuel: Nat, +g: Gr.Graph) ->
  ValidWaveTrace(~is_neg, g, canonical_ricci_flow(~is_neg, fuel, g), canonical_flow_trace_list(~is_neg, fuel, g)):
  match fuel:
    case 0n: {==}
    case 1n+f: B.AndIntro{{==}, canonical_flow_trace_valid(~is_neg, f, surgery_wave(~is_neg, g))}

def trace_from_prime(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, trace: List<&2, Gr.Graph>,
  +g1: Gr.Graph, +g2: Gr.Graph, +hprime: is_curv_prime(~is_neg, g1),
  hvalid: ValidWaveTrace(~is_neg, g1, g2, trace)) -> {g1 == g2 : Gr.Graph}:
  match trace hvalid:
    case Nil{} heq: heq
    case Con{+mid, rest} B.AndIntro{hstep, hrest}:
      +hgmid = Equal.trans(Gr.Graph, g1, surgery_wave(~is_neg, g1), mid,
        Equal.sym(Gr.Graph, surgery_wave(~is_neg, g1), g1, surgery_wave_fixed_of_prime(~is_neg, g1, hprime)), hstep)
      +hmid_prime = B.Eq.subst(Gr.Graph, x => is_curv_prime(~is_neg, x), g1, mid, hgmid, hprime)
      Equal.trans(Gr.Graph, g1, mid, g2, hgmid, trace_from_prime(~is_neg, rest, mid, g2, hmid_prime, hrest))

# THEOREM 1.3: Any two valid simultaneous-wave schedules reaching prime states
# from `g` yield the EXACT SAME prime graph.
def ricci_flow_confluent(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool,
  t1: List<&2, Gr.Graph>, t2: List<&2, Gr.Graph>, +g: Gr.Graph, +p1: Gr.Graph, +p2: Gr.Graph,
  hv1: ValidWaveTrace(~is_neg, g, p1, t1), hv2: ValidWaveTrace(~is_neg, g, p2, t2),
  hp1: is_curv_prime(~is_neg, p1), hp2: is_curv_prime(~is_neg, p2)) -> {p1 == p2 : Gr.Graph}:
  match t1 t2 hv1 hv2:
    case Nil{} t2_ +e1 hv2_:
      +hgp = B.Eq.subst(Gr.Graph, x => is_curv_prime(~is_neg, x), p1, g, Equal.sym(Gr.Graph, g, p1, e1), hp1)
      Equal.trans(Gr.Graph, p1, g, p2, Equal.sym(Gr.Graph, g, p1, e1), trace_from_prime(~is_neg, t2_, g, p2, hgp, hv2_))
    case Con{+m1, r1} Nil{} hv1_ +e2:
      +hgp = B.Eq.subst(Gr.Graph, x => is_curv_prime(~is_neg, x), p2, g, Equal.sym(Gr.Graph, g, p2, e2), hp2)
      Equal.trans(Gr.Graph, p1, g, p2,
        Equal.sym(Gr.Graph, g, p1, trace_from_prime(~is_neg, Con{m1, r1}, g, p1, hgp, hv1_)), e2)
    case Con{+m1, r1} Con{+m2, +r2} B.AndIntro{hs1, hr1} B.AndIntro{hs2, hr2}:
      +hm = Equal.trans(Gr.Graph, m2, surgery_wave(~is_neg, g), m1,
        Equal.sym(Gr.Graph, surgery_wave(~is_neg, g), m2, hs2), hs1)
      +hr2m = B.Eq.subst(Gr.Graph, x => ValidWaveTrace(~is_neg, x, p2, r2), m2, m1, hm, hr2)
      ricci_flow_confluent(~is_neg, r1, r2, m1, p1, p2, hr1, hr2m, hp1, hp2)

def ricci_flow_equals_canonical(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, t: List<&2, Gr.Graph>,
  +g: Gr.Graph, +p: Gr.Graph, hv: ValidWaveTrace(~is_neg, g, p, t), hp: is_curv_prime(~is_neg, p)) ->
  {p == ricci_prime_of(~is_neg, g) : Gr.Graph}:
  ricci_flow_confluent(~is_neg, t, canonical_flow_trace_list(~is_neg, edge_count(g), g), g, p, ricci_prime_of(~is_neg, g),
    hv, canonical_flow_trace_valid(~is_neg, edge_count(g), g), hp, ricci_flow_terminates_prime(~is_neg, g))

# ----------------------------------------------------------------------------
# 3. Part 1: Graph Isomorphism, Iso-Invariance & Forman-Ricci Instantiations
# ----------------------------------------------------------------------------

def EdgesMatch(~fwd: Nat -> Nat, e1: Gr.Edge, e2: Gr.Edge) -> Data:
  {CF.edge_connects(edge_u(e2), edge_v(e2), fwd(edge_u(e1)), fwd(edge_v(e1))) == True{} : Bool}

def AllEdgesMatched(~fwd: Nat -> Nat, es1: List<&2, Gr.Edge>, +es2: List<&2, Gr.Edge>) -> Data:
  match es1:
    case Nil{}: Unit
    case Con{e1, rest}:
      B.PAnd<&2, &2, B.PEx<&2, &2, Gr.Edge, e2 => B.PAnd<&2, &2, EdgeIn(e2, es2), EdgesMatch(~fwd, e1, e2)>>,
        AllEdgesMatched(~fwd, rest, es2)>

def AllEdgesMatchedBwd(~fwd: Nat -> Nat, +es1: List<&2, Gr.Edge>, es2: List<&2, Gr.Edge>) -> Data:
  match es2:
    case Nil{}: Unit
    case Con{e2, rest}:
      B.PAnd<&2, &2, B.PEx<&2, &2, Gr.Edge, e1 => B.PAnd<&2, &2, EdgeIn(e1, es1), EdgesMatch(~fwd, e1, e2)>>,
        AllEdgesMatchedBwd(~fwd, es1, rest)>

# Vertex bijection witness `fwd <-> bwd` plus copyable (`Data`) edge-preservation core.
def VertexBij(~fwd: Nat -> Nat, ~bwd: Nat -> Nat) -> Type:
  B.PAnd<&0, &0, (@+v: Nat -> {bwd(fwd(v)) == v : Nat}), (@+v: Nat -> {fwd(bwd(v)) == v : Nat})>

def GraphEdgeIso(~fwd: Nat -> Nat, +g1: Gr.Graph, +g2: Gr.Graph) -> Data:
  B.PAnd<&2, &2, {Gr.graph_n(g1) == Gr.graph_n(g2) : Nat},
    B.PAnd<&2, &2, AllEdgesMatched(~fwd, Gr.graph_edges(g1), Gr.graph_edges(g2)),
      AllEdgesMatchedBwd(~fwd, Gr.graph_edges(g1), Gr.graph_edges(g2))>>

def GraphIso(~fwd: Nat -> Nat, ~bwd: Nat -> Nat, +g1: Gr.Graph, +g2: Gr.Graph) -> Type:
  B.PAnd<&0, &2, VertexBij(~fwd, ~bwd), GraphEdgeIso(~fwd, g1, g2)>

def IsoInvariantCurv(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat) -> Type:
  @+g1: Gr.Graph -> @+g2: Gr.Graph -> GraphEdgeIso(~fwd, g1, g2) ->
    @+e1: Gr.Edge -> @+e2: Gr.Edge ->
    EdgeIn(e1, Gr.graph_edges(g1)) -> EdgeIn(e2, Gr.graph_edges(g2)) ->
    EdgesMatch(~fwd, e1, e2) -> {is_neg(g1, e1) == is_neg(g2, e2) : Bool}

def wave_match_fwd_step(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat,
  ~hinv: IsoInvariantCurv(~is_neg, ~fwd), +g1: Gr.Graph, +g2: Gr.Graph, +iso: GraphEdgeIso(~fwd, g1, g2),
  +e1: Gr.Edge, +rest: List<&2, Gr.Edge>, in1: EdgeIn(e1, Gr.graph_edges(g1)),
  w: B.PEx<&2, &2, Gr.Edge, e2 => B.PAnd<&2, &2, EdgeIn(e2, Gr.graph_edges(g2)), EdgesMatch(~fwd, e1, e2)>>,
  +ih: AllEdgesMatched(~fwd, filter_nonneg_edges(~is_neg, g1, rest), filter_nonneg_edges(~is_neg, g2, Gr.graph_edges(g2)))) ->
  AllEdgesMatched(~fwd, CF.cons_edge_if(Bool.not(is_neg(g1, e1)), e1, filter_nonneg_edges(~is_neg, g1, rest)),
    filter_nonneg_edges(~is_neg, g2, Gr.graph_edges(g2))):
  match w:
    case B.ExIntro{+e2, B.AndIntro{+in2, +hm}}:
      split_bool(
        b => AllEdgesMatched(~fwd, CF.cons_edge_if(b, e1, filter_nonneg_edges(~is_neg, g1, rest)),
               filter_nonneg_edges(~is_neg, g2, Gr.graph_edges(g2))),
        Bool.not(is_neg(g1, e1)),
        +hk1 => (
          +heqc = hinv(g1, g2, iso, e1, e2, in1, in2, hm)
          +hk2 = Equal.trans(Bool, Bool.not(is_neg(g2, e2)), Bool.not(is_neg(g1, e1)), True{},
            Equal.cong(Bool, Bool, b => Bool.not(b), is_neg(g2, e2), is_neg(g1, e1),
              Equal.sym(Bool, is_neg(g1, e1), is_neg(g2, e2), heqc)), hk1)
          B.AndIntro{B.ExIntro{e2, B.AndIntro{edge_in_filter_intro(~is_neg, g2, Gr.graph_edges(g2), e2, in2, hk2), hm}}, ih}
        ),
        +_ => ih)

def wave_match_fwd(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat,
  ~hinv: IsoInvariantCurv(~is_neg, ~fwd), +g1: Gr.Graph, +g2: Gr.Graph, +iso: GraphEdgeIso(~fwd, g1, g2),
  sub1: List<&2, Gr.Edge>, hall: AllIn(sub1, Gr.graph_edges(g1)), hm: AllEdgesMatched(~fwd, sub1, Gr.graph_edges(g2))) ->
  AllEdgesMatched(~fwd, filter_nonneg_edges(~is_neg, g1, sub1), filter_nonneg_edges(~is_neg, g2, Gr.graph_edges(g2))):
  match sub1 hall hm:
    case Nil{} _ _: Unit{}
    case Con{+e1, +rest} B.AndIntro{in1, hr} B.AndIntro{w, hmr}:
      wave_match_fwd_step(~is_neg, ~fwd, ~hinv, g1, g2, iso, e1, rest, in1, w,
        wave_match_fwd(~is_neg, ~fwd, ~hinv, g1, g2, iso, rest, hr, hmr))

def wave_match_bwd_step(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat,
  ~hinv: IsoInvariantCurv(~is_neg, ~fwd), +g1: Gr.Graph, +g2: Gr.Graph, +iso: GraphEdgeIso(~fwd, g1, g2),
  +e2: Gr.Edge, +rest: List<&2, Gr.Edge>, in2: EdgeIn(e2, Gr.graph_edges(g2)),
  w: B.PEx<&2, &2, Gr.Edge, e1 => B.PAnd<&2, &2, EdgeIn(e1, Gr.graph_edges(g1)), EdgesMatch(~fwd, e1, e2)>>,
  +ih: AllEdgesMatchedBwd(~fwd, filter_nonneg_edges(~is_neg, g1, Gr.graph_edges(g1)), filter_nonneg_edges(~is_neg, g2, rest))) ->
  AllEdgesMatchedBwd(~fwd, filter_nonneg_edges(~is_neg, g1, Gr.graph_edges(g1)),
    CF.cons_edge_if(Bool.not(is_neg(g2, e2)), e2, filter_nonneg_edges(~is_neg, g2, rest))):
  match w:
    case B.ExIntro{+e1, B.AndIntro{+in1, +hm}}:
      split_bool(
        b => AllEdgesMatchedBwd(~fwd, filter_nonneg_edges(~is_neg, g1, Gr.graph_edges(g1)),
               CF.cons_edge_if(b, e2, filter_nonneg_edges(~is_neg, g2, rest))),
        Bool.not(is_neg(g2, e2)),
        +hk2 => (
          +heqc = hinv(g1, g2, iso, e1, e2, in1, in2, hm)
          +hk1 = Equal.trans(Bool, Bool.not(is_neg(g1, e1)), Bool.not(is_neg(g2, e2)), True{},
            Equal.cong(Bool, Bool, b => Bool.not(b), is_neg(g1, e1), is_neg(g2, e2), heqc), hk2)
          B.AndIntro{B.ExIntro{e1, B.AndIntro{edge_in_filter_intro(~is_neg, g1, Gr.graph_edges(g1), e1, in1, hk1), hm}}, ih}
        ),
        +_ => ih)

def wave_match_bwd(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat,
  ~hinv: IsoInvariantCurv(~is_neg, ~fwd), +g1: Gr.Graph, +g2: Gr.Graph, +iso: GraphEdgeIso(~fwd, g1, g2),
  sub2: List<&2, Gr.Edge>, hall: AllIn(sub2, Gr.graph_edges(g2)), hm: AllEdgesMatchedBwd(~fwd, Gr.graph_edges(g1), sub2)) ->
  AllEdgesMatchedBwd(~fwd, filter_nonneg_edges(~is_neg, g1, Gr.graph_edges(g1)), filter_nonneg_edges(~is_neg, g2, sub2)):
  match sub2 hall hm:
    case Nil{} _ _: Unit{}
    case Con{+e2, +rest} B.AndIntro{in2, hr} B.AndIntro{w, hmr}:
      wave_match_bwd_step(~is_neg, ~fwd, ~hinv, g1, g2, iso, e2, rest, in2, w,
        wave_match_bwd(~is_neg, ~fwd, ~hinv, g1, g2, iso, rest, hr, hmr))

def graph_iso_n_wave(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph) -> {Gr.graph_n(surgery_wave(~is_neg, g)) == Gr.graph_n(g) : Nat}:
  match g:
    case Gr.Graph{_, _, _, _}: {==}

def graph_iso_edges_wave(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, +g: Gr.Graph) ->
  {Gr.graph_edges(surgery_wave(~is_neg, g)) == filter_nonneg_edges(~is_neg, g, Gr.graph_edges(g)) : List<&2, Gr.Edge>}:
  match g:
    case Gr.Graph{_, _, _, _}: {==}

def surgery_wave_preserves_edge_iso(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat,
  ~hinv: IsoInvariantCurv(~is_neg, ~fwd), +g1: Gr.Graph, +g2: Gr.Graph, +iso: GraphEdgeIso(~fwd, g1, g2)) ->
  GraphEdgeIso(~fwd, surgery_wave(~is_neg, g1), surgery_wave(~is_neg, g2)):
  match iso:
    case B.AndIntro{+hn, B.AndIntro{+hfwd, +hbwd}}:
      +iso0 = {B.AndIntro{hn, B.AndIntro{hfwd, hbwd}} : GraphEdgeIso(~fwd, g1, g2)}
      +he1 = graph_iso_edges_wave(~is_neg, g1)
      +he2 = graph_iso_edges_wave(~is_neg, g2)
      +hnw = Equal.trans(Nat, Gr.graph_n(surgery_wave(~is_neg, g1)), Gr.graph_n(g1), Gr.graph_n(surgery_wave(~is_neg, g2)),
        graph_iso_n_wave(~is_neg, g1),
        Equal.trans(Nat, Gr.graph_n(g1), Gr.graph_n(g2), Gr.graph_n(surgery_wave(~is_neg, g2)),
          hn, Equal.sym(Nat, Gr.graph_n(surgery_wave(~is_neg, g2)), Gr.graph_n(g2), graph_iso_n_wave(~is_neg, g2))))
      +mf = wave_match_fwd(~is_neg, ~fwd, ~hinv, g1, g2, iso0, Gr.graph_edges(g1), all_in_refl(Gr.graph_edges(g1)), hfwd)
      +mb = wave_match_bwd(~is_neg, ~fwd, ~hinv, g1, g2, iso0, Gr.graph_edges(g2), all_in_refl(Gr.graph_edges(g2)), hbwd)
      +mf1 = B.Eq.subst(List<&2, Gr.Edge>, es => AllEdgesMatched(~fwd, es, filter_nonneg_edges(~is_neg, g2, Gr.graph_edges(g2))),
        filter_nonneg_edges(~is_neg, g1, Gr.graph_edges(g1)), Gr.graph_edges(surgery_wave(~is_neg, g1)),
        Equal.sym(List<&2, Gr.Edge>, Gr.graph_edges(surgery_wave(~is_neg, g1)), filter_nonneg_edges(~is_neg, g1, Gr.graph_edges(g1)), he1), mf)
      +mf2 = B.Eq.subst(List<&2, Gr.Edge>, es => AllEdgesMatched(~fwd, Gr.graph_edges(surgery_wave(~is_neg, g1)), es),
        filter_nonneg_edges(~is_neg, g2, Gr.graph_edges(g2)), Gr.graph_edges(surgery_wave(~is_neg, g2)),
        Equal.sym(List<&2, Gr.Edge>, Gr.graph_edges(surgery_wave(~is_neg, g2)), filter_nonneg_edges(~is_neg, g2, Gr.graph_edges(g2)), he2), mf1)
      +mb1 = B.Eq.subst(List<&2, Gr.Edge>, es => AllEdgesMatchedBwd(~fwd, es, filter_nonneg_edges(~is_neg, g2, Gr.graph_edges(g2))),
        filter_nonneg_edges(~is_neg, g1, Gr.graph_edges(g1)), Gr.graph_edges(surgery_wave(~is_neg, g1)),
        Equal.sym(List<&2, Gr.Edge>, Gr.graph_edges(surgery_wave(~is_neg, g1)), filter_nonneg_edges(~is_neg, g1, Gr.graph_edges(g1)), he1), mb)
      +mb2 = B.Eq.subst(List<&2, Gr.Edge>, es => AllEdgesMatchedBwd(~fwd, Gr.graph_edges(surgery_wave(~is_neg, g1)), es),
        filter_nonneg_edges(~is_neg, g2, Gr.graph_edges(g2)), Gr.graph_edges(surgery_wave(~is_neg, g2)),
        Equal.sym(List<&2, Gr.Edge>, Gr.graph_edges(surgery_wave(~is_neg, g2)), filter_nonneg_edges(~is_neg, g2, Gr.graph_edges(g2)), he2), mb1)
      B.AndIntro{hnw, B.AndIntro{mf2, mb2}}

# THEOREM 1.4: One simultaneous surgery wave preserves `GraphIso` (full vertex bijection
# + adjacency preservation) for ANY isomorphism-invariant curvature predicate.
def surgery_wave_preserves_iso(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat, ~bwd: Nat -> Nat,
  ~hinv: IsoInvariantCurv(~is_neg, ~fwd), +g1: Gr.Graph, +g2: Gr.Graph, iso: GraphIso(~fwd, ~bwd, g1, g2)) ->
  GraphIso(~fwd, ~bwd, surgery_wave(~is_neg, g1), surgery_wave(~is_neg, g2)):
  match iso:
    case B.AndIntro{bij, eiso}:
      B.AndIntro{bij, surgery_wave_preserves_edge_iso(~is_neg, ~fwd, ~hinv, g1, g2, eiso)}

def ricci_flow_fuel_edge_iso_invariant(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat,
  ~hinv: IsoInvariantCurv(~is_neg, ~fwd), fuel: Nat, +g1: Gr.Graph, +g2: Gr.Graph, iso: GraphEdgeIso(~fwd, g1, g2)) ->
  GraphEdgeIso(~fwd, canonical_ricci_flow(~is_neg, fuel, g1), canonical_ricci_flow(~is_neg, fuel, g2)):
  match fuel:
    case 0n: iso
    case 1n+f:
      ricci_flow_fuel_edge_iso_invariant(~is_neg, ~fwd, ~hinv, f, surgery_wave(~is_neg, g1), surgery_wave(~is_neg, g2),
        surgery_wave_preserves_edge_iso(~is_neg, ~fwd, ~hinv, g1, g2, iso))

def ricci_flow_fuel_iso_invariant(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat, ~bwd: Nat -> Nat,
  ~hinv: IsoInvariantCurv(~is_neg, ~fwd), fuel: Nat, +g1: Gr.Graph, +g2: Gr.Graph, iso: GraphIso(~fwd, ~bwd, g1, g2)) ->
  GraphIso(~fwd, ~bwd, canonical_ricci_flow(~is_neg, fuel, g1), canonical_ricci_flow(~is_neg, fuel, g2)):
  match iso:
    case B.AndIntro{bij, eiso}:
      B.AndIntro{bij, ricci_flow_fuel_edge_iso_invariant(~is_neg, ~fwd, ~hinv, fuel, g1, g2, eiso)}

# THEOREM 1.5: Universal Graph-Isomorphism Invariance of Canonical Ricci Flow!
def ricci_flow_iso_invariant(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat, ~bwd: Nat -> Nat,
  ~hinv: IsoInvariantCurv(~is_neg, ~fwd), +g1: Gr.Graph, +g2: Gr.Graph, iso: GraphIso(~fwd, ~bwd, g1, g2)) ->
  GraphIso(~fwd, ~bwd, ricci_prime_of(~is_neg, g1), ricci_prime_of(~is_neg, g2)):
  +m = Nat.add(edge_count(g1), edge_count(g2))
  +he1 = ricci_flow_fuel_stable(~is_neg, g1, m, B.ExIntro{edge_count(g2), {==}})
  +he2 = ricci_flow_fuel_stable(~is_neg, g2, m, B.ExIntro{edge_count(g1), N.nat_add_comm(edge_count(g2), edge_count(g1))})
  hisoM = ricci_flow_fuel_iso_invariant(~is_neg, ~fwd, ~bwd, ~hinv, m, g1, g2, iso)
  B.Eq.subst(Gr.Graph, x => GraphIso(~fwd, ~bwd, ricci_prime_of(~is_neg, g1), x),
    canonical_ricci_flow(~is_neg, m, g2), ricci_prime_of(~is_neg, g2), he2,
    B.Eq.subst(Gr.Graph, x => GraphIso(~fwd, ~bwd, x, canonical_ricci_flow(~is_neg, m, g2)),
      canonical_ricci_flow(~is_neg, m, g1), ricci_prime_of(~is_neg, g1), he1, hisoM))

# COROLLARY 1.6: Unique Isomorphism-Invariant Prime Factorization across ANY
# valid simultaneous-wave schedules from isomorphic finite graphs!
def ricci_flow_unique_up_to_iso(~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool, ~fwd: Nat -> Nat, ~bwd: Nat -> Nat,
  ~hinv: IsoInvariantCurv(~is_neg, ~fwd), t1: List<&2, Gr.Graph>, t2: List<&2, Gr.Graph>,
  +g1: Gr.Graph, +g2: Gr.Graph, +p1: Gr.Graph, +p2: Gr.Graph, iso: GraphIso(~fwd, ~bwd, g1, g2),
  hv1: ValidWaveTrace(~is_neg, g1, p1, t1), hv2: ValidWaveTrace(~is_neg, g2, p2, t2),
  hp1: is_curv_prime(~is_neg, p1), hp2: is_curv_prime(~is_neg, p2)) -> GraphIso(~fwd, ~bwd, p1, p2):
  +e1 = ricci_flow_equals_canonical(~is_neg, t1, g1, p1, hv1, hp1)
  +e2 = ricci_flow_equals_canonical(~is_neg, t2, g2, p2, hv2, hp2)
  hcan = ricci_flow_iso_invariant(~is_neg, ~fwd, ~bwd, ~hinv, g1, g2, iso)
  B.Eq.subst(Gr.Graph, x => GraphIso(~fwd, ~bwd, p1, x), ricci_prime_of(~is_neg, g2), p2,
    Equal.sym(Gr.Graph, p2, ricci_prime_of(~is_neg, g2), e2),
    B.Eq.subst(Gr.Graph, x => GraphIso(~fwd, ~bwd, x, ricci_prime_of(~is_neg, g2)), ricci_prime_of(~is_neg, g1), p1,
      Equal.sym(Gr.Graph, p1, ricci_prime_of(~is_neg, g1), e1), hcan))

# --- Universal Relabeling Invariance & Forman-Ricci (1D + 2D) Instantiations ---

def relabel_edge(~fwd: Nat -> Nat, e: Gr.Edge) -> Gr.Edge:
  Gr.Edge{u, v, w} = e
  Gr.Edge{fwd(u), fwd(v), w}

def relabel_edges(~fwd: Nat -> Nat, edges: List<&2, Gr.Edge>) -> List<&2, Gr.Edge>:
  match edges:
    case Nil{}: Nil{}
    case Con{e, rest}: Con{relabel_edge(~fwd, e), relabel_edges(~fwd, rest)}

def relabel_graph(~fwd: Nat -> Nat, g: Gr.Graph) -> Gr.Graph:
  Gr.Graph{name, n, edges, mode} = g
  Gr.Graph{name, n, relabel_edges(~fwd, edges), mode}

def edge_in_relabel(~fwd: Nat -> Nat, edges: List<&2, Gr.Edge>, +e: Gr.Edge, hin: EdgeIn(e, edges)) ->
  EdgeIn(relabel_edge(~fwd, e), relabel_edges(~fwd, edges)):
  match edges hin:
    case Nil{} h0: B.Empty.elim(EdgeIn(relabel_edge(~fwd, e), Nil{}), h0)
    case Con{h, rest} hin1:
      match hin1:
        case B.OrL{heq}: B.OrL{Equal.cong(Gr.Edge, Gr.Edge, x => relabel_edge(~fwd, x), e, h, heq)}
        case B.OrR{ht}: B.OrR{edge_in_relabel(~fwd, rest, e, ht)}

def edges_match_relabel(~fwd: Nat -> Nat, +e: Gr.Edge) -> EdgesMatch(~fwd, e, relabel_edge(~fwd, e)):
  match e:
    case Gr.Edge{+u, +v, _}:
      +h1 = B.Bool.and_intro(Nat.is_eq(fwd(u), fwd(u)), Nat.is_eq(fwd(v), fwd(v)), nat_is_eq_refl(fwd(u)), nat_is_eq_refl(fwd(v)))
      Equal.cong(Bool, Bool, b => Bool.or(b, Bool.and(Nat.is_eq(fwd(u), fwd(v)), Nat.is_eq(fwd(v), fwd(u)))),
        Bool.and(Nat.is_eq(fwd(u), fwd(u)), Nat.is_eq(fwd(v), fwd(v))), True{}, h1)

def relabel_match_fwd(~fwd: Nat -> Nat, sub: List<&2, Gr.Edge>, +full: List<&2, Gr.Edge>, ha: AllIn(sub, full)) ->
  AllEdgesMatched(~fwd, sub, relabel_edges(~fwd, full)):
  match sub ha:
    case Nil{} _: Unit{}
    case Con{+e, rest} B.AndIntro{he, hr}:
      B.AndIntro{B.ExIntro{relabel_edge(~fwd, e), B.AndIntro{edge_in_relabel(~fwd, full, e, he), edges_match_relabel(~fwd, e)}},
        relabel_match_fwd(~fwd, rest, full, hr)}

def relabel_match_bwd(~fwd: Nat -> Nat, sub: List<&2, Gr.Edge>, +full: List<&2, Gr.Edge>, ha: AllIn(sub, full)) ->
  AllEdgesMatchedBwd(~fwd, full, relabel_edges(~fwd, sub)):
  match sub ha:
    case Nil{} _: Unit{}
    case Con{+e, rest} B.AndIntro{he, hr}:
      B.AndIntro{B.ExIntro{e, B.AndIntro{he, edges_match_relabel(~fwd, e)}},
        relabel_match_bwd(~fwd, rest, full, hr)}

# Universal relabeling produces a certified `GraphIso` for EVERY finite graph!
def relabel_graph_edge_iso(~fwd: Nat -> Nat, +g: Gr.Graph) -> GraphEdgeIso(~fwd, g, relabel_graph(~fwd, g)):
  match g:
    case Gr.Graph{_, _, +edges, _}:
      B.AndIntro{{==}, B.AndIntro{
        relabel_match_fwd(~fwd, edges, edges, all_in_refl(edges)),
        relabel_match_bwd(~fwd, edges, edges, all_in_refl(edges))}}

def relabel_graph_iso(~fwd: Nat -> Nat, ~bwd: Nat -> Nat, bij: VertexBij(~fwd, ~bwd), +g: Gr.Graph) ->
  GraphIso(~fwd, ~bwd, g, relabel_graph(~fwd, g)):
  B.AndIntro{bij, relabel_graph_edge_iso(~fwd, g)}

def bijection_preserves_nat_eq(~fwd: Nat -> Nat, ~bwd: Nat -> Nat,
  ~hbwd_fwd: @+v: Nat -> {bwd(fwd(v)) == v : Nat}, +x: Nat, +y: Nat) ->
  {Nat.is_eq(fwd(x), fwd(y)) == Nat.is_eq(x, y) : Bool}:
  split_bool(
    b => {Nat.is_eq(fwd(x), fwd(y)) == b : Bool},
    Nat.is_eq(x, y),
    +ht => (
      +hxy = nat_is_eq_sound(x, y, ht)
      Equal.trans(Bool, Nat.is_eq(fwd(x), fwd(y)), Nat.is_eq(fwd(x), fwd(x)), True{},
        Equal.cong(Nat, Bool, t => Nat.is_eq(fwd(x), fwd(t)), y, x, Equal.sym(Nat, x, y, hxy)),
        nat_is_eq_refl(fwd(x)))
    ),
    +hf => (
      bool_false_of_not_true(Nat.is_eq(fwd(x), fwd(y)),
        hft => (
          +hfx = nat_is_eq_sound(fwd(x), fwd(y), hft)
          +hxy = Equal.trans(Nat, x, bwd(fwd(x)), y,
            Equal.sym(Nat, bwd(fwd(x)), x, hbwd_fwd(x)),
            Equal.trans(Nat, bwd(fwd(x)), bwd(fwd(y)), y,
              Equal.cong(Nat, Nat, t => bwd(t), fwd(x), fwd(y), hfx), hbwd_fwd(y)))
          +htrue = Equal.trans(Bool, Nat.is_eq(x, y), Nat.is_eq(x, x), True{},
            Equal.cong(Nat, Bool, t => Nat.is_eq(x, t), y, x, Equal.sym(Nat, x, y, hxy)),
            nat_is_eq_refl(x))
          B.Bool.true_ne_false(Equal.trans(Bool, True{}, Nat.is_eq(x, y), False{},
            Equal.sym(Bool, Nat.is_eq(x, y), True{}, htrue), hf))
        ))
    ))

def comb_degree_in_relabel_inv(~fwd: Nat -> Nat, ~bwd: Nat -> Nat,
  ~hbwd_fwd: @+v: Nat -> {bwd(fwd(v)) == v : Nat}, edges: List<&2, Gr.Edge>, +v: Nat) ->
  {CF.comb_degree_in(relabel_edges(~fwd, edges), fwd(v)) == CF.comb_degree_in(edges, v) : Nat}:
  match edges:
    case Nil{}: {==}
    case Con{Gr.Edge{+eu, +ev, _}, +rest}:
      +he1 = bijection_preserves_nat_eq(~fwd, ~bwd, ~hbwd_fwd, eu, v)
      +he2 = bijection_preserves_nat_eq(~fwd, ~bwd, ~hbwd_fwd, ev, v)
      +hcond = Equal.trans(Bool,
        Bool.or(Nat.is_eq(fwd(eu), fwd(v)), Nat.is_eq(fwd(ev), fwd(v))),
        Bool.or(Nat.is_eq(eu, v), Nat.is_eq(fwd(ev), fwd(v))),
        Bool.or(Nat.is_eq(eu, v), Nat.is_eq(ev, v)),
        Equal.cong(Bool, Bool, b => Bool.or(b, Nat.is_eq(fwd(ev), fwd(v))), Nat.is_eq(fwd(eu), fwd(v)), Nat.is_eq(eu, v), he1),
        Equal.cong(Bool, Bool, b => Bool.or(Nat.is_eq(eu, v), b), Nat.is_eq(fwd(ev), fwd(v)), Nat.is_eq(ev, v), he2))
      +hrec = comb_degree_in_relabel_inv(~fwd, ~bwd, ~hbwd_fwd, rest, v)
      Equal.trans(Nat,
        CF.add_nat_if(Bool.or(Nat.is_eq(fwd(eu), fwd(v)), Nat.is_eq(fwd(ev), fwd(v))), CF.comb_degree_in(relabel_edges(~fwd, rest), fwd(v))),
        CF.add_nat_if(Bool.or(Nat.is_eq(eu, v), Nat.is_eq(ev, v)), CF.comb_degree_in(relabel_edges(~fwd, rest), fwd(v))),
        CF.add_nat_if(Bool.or(Nat.is_eq(eu, v), Nat.is_eq(ev, v)), CF.comb_degree_in(rest, v)),
        Equal.cong(Bool, Nat, b => CF.add_nat_if(b, CF.comb_degree_in(relabel_edges(~fwd, rest), fwd(v))),
          Bool.or(Nat.is_eq(fwd(eu), fwd(v)), Nat.is_eq(fwd(ev), fwd(v))), Bool.or(Nat.is_eq(eu, v), Nat.is_eq(ev, v)), hcond),
        Equal.cong(Nat, Nat, k => CF.add_nat_if(Bool.or(Nat.is_eq(eu, v), Nat.is_eq(ev, v)), k),
          CF.comb_degree_in(relabel_edges(~fwd, rest), fwd(v)), CF.comb_degree_in(rest, v), hrec))

# Universal combinatorial degree & adjacency invariance under ANY vertex bijection!
def comb_degree_relabel_inv(~fwd: Nat -> Nat, ~bwd: Nat -> Nat,
  ~hbwd_fwd: @+v: Nat -> {bwd(fwd(v)) == v : Nat}, +g: Gr.Graph, +v: Nat) ->
  {CF.comb_degree(relabel_graph(~fwd, g), fwd(v)) == CF.comb_degree(g, v) : Nat}:
  match g:
    case Gr.Graph{_, _, edges, _}: comb_degree_in_relabel_inv(~fwd, ~bwd, ~hbwd_fwd, edges, v)

def has_edge_in_relabel_inv(~fwd: Nat -> Nat, ~bwd: Nat -> Nat,
  ~hbwd_fwd: @+v: Nat -> {bwd(fwd(v)) == v : Nat}, edges: List<&2, Gr.Edge>, +u: Nat, +v: Nat) ->
  {CF.has_edge_in(relabel_edges(~fwd, edges), fwd(u), fwd(v)) == CF.has_edge_in(edges, u, v) : Bool}:
  match edges:
    case Nil{}: {==}
    case Con{Gr.Edge{+eu, +ev, _}, +rest}:
      +ha = Equal.trans(Bool,
        Bool.and(Nat.is_eq(fwd(eu), fwd(u)), Nat.is_eq(fwd(ev), fwd(v))),
        Bool.and(Nat.is_eq(eu, u), Nat.is_eq(fwd(ev), fwd(v))),
        Bool.and(Nat.is_eq(eu, u), Nat.is_eq(ev, v)),
        Equal.cong(Bool, Bool, b => Bool.and(b, Nat.is_eq(fwd(ev), fwd(v))), Nat.is_eq(fwd(eu), fwd(u)), Nat.is_eq(eu, u),
          bijection_preserves_nat_eq(~fwd, ~bwd, ~hbwd_fwd, eu, u)),
        Equal.cong(Bool, Bool, b => Bool.and(Nat.is_eq(eu, u), b), Nat.is_eq(fwd(ev), fwd(v)), Nat.is_eq(ev, v),
          bijection_preserves_nat_eq(~fwd, ~bwd, ~hbwd_fwd, ev, v)))
      +hb = Equal.trans(Bool,
        Bool.and(Nat.is_eq(fwd(eu), fwd(v)), Nat.is_eq(fwd(ev), fwd(u))),
        Bool.and(Nat.is_eq(eu, v), Nat.is_eq(fwd(ev), fwd(u))),
        Bool.and(Nat.is_eq(eu, v), Nat.is_eq(ev, u)),
        Equal.cong(Bool, Bool, b => Bool.and(b, Nat.is_eq(fwd(ev), fwd(u))), Nat.is_eq(fwd(eu), fwd(v)), Nat.is_eq(eu, v),
          bijection_preserves_nat_eq(~fwd, ~bwd, ~hbwd_fwd, eu, v)),
        Equal.cong(Bool, Bool, b => Bool.and(Nat.is_eq(eu, v), b), Nat.is_eq(fwd(ev), fwd(u)), Nat.is_eq(ev, u),
          bijection_preserves_nat_eq(~fwd, ~bwd, ~hbwd_fwd, ev, u)))
      +hc = Equal.trans(Bool, CF.edge_connects(fwd(eu), fwd(ev), fwd(u), fwd(v)),
        Bool.or(Bool.and(Nat.is_eq(eu, u), Nat.is_eq(ev, v)), Bool.and(Nat.is_eq(fwd(eu), fwd(v)), Nat.is_eq(fwd(ev), fwd(u)))),
        CF.edge_connects(eu, ev, u, v),
        Equal.cong(Bool, Bool, b => Bool.or(b, Bool.and(Nat.is_eq(fwd(eu), fwd(v)), Nat.is_eq(fwd(ev), fwd(u)))),
          Bool.and(Nat.is_eq(fwd(eu), fwd(u)), Nat.is_eq(fwd(ev), fwd(v))), Bool.and(Nat.is_eq(eu, u), Nat.is_eq(ev, v)), ha),
        Equal.cong(Bool, Bool, b => Bool.or(Bool.and(Nat.is_eq(eu, u), Nat.is_eq(ev, v)), b),
          Bool.and(Nat.is_eq(fwd(eu), fwd(v)), Nat.is_eq(fwd(ev), fwd(u))), Bool.and(Nat.is_eq(eu, v), Nat.is_eq(ev, u)), hb))
      +hr = has_edge_in_relabel_inv(~fwd, ~bwd, ~hbwd_fwd, rest, u, v)
      Equal.trans(Bool,
        Bool.or(CF.edge_connects(fwd(eu), fwd(ev), fwd(u), fwd(v)), CF.has_edge_in(relabel_edges(~fwd, rest), fwd(u), fwd(v))),
        Bool.or(CF.edge_connects(eu, ev, u, v), CF.has_edge_in(relabel_edges(~fwd, rest), fwd(u), fwd(v))),
        Bool.or(CF.edge_connects(eu, ev, u, v), CF.has_edge_in(rest, u, v)),
        Equal.cong(Bool, Bool, b => Bool.or(b, CF.has_edge_in(relabel_edges(~fwd, rest), fwd(u), fwd(v))),
          CF.edge_connects(fwd(eu), fwd(ev), fwd(u), fwd(v)), CF.edge_connects(eu, ev, u, v), hc),
        Equal.cong(Bool, Bool, b => Bool.or(CF.edge_connects(eu, ev, u, v), b),
          CF.has_edge_in(relabel_edges(~fwd, rest), fwd(u), fwd(v)), CF.has_edge_in(rest, u, v), hr))

def has_edge_relabel_inv(~fwd: Nat -> Nat, ~bwd: Nat -> Nat,
  ~hbwd_fwd: @+v: Nat -> {bwd(fwd(v)) == v : Nat}, +g: Gr.Graph, +u: Nat, +v: Nat) ->
  {CF.has_edge(relabel_graph(~fwd, g), fwd(u), fwd(v)) == CF.has_edge(g, u, v) : Bool}:
  match g:
    case Gr.Graph{_, _, edges, _}: has_edge_in_relabel_inv(~fwd, ~bwd, ~hbwd_fwd, edges, u, v)

def forman_ricci_eq_of_deg_tri(+g1: Gr.Graph, +g2: Gr.Graph, +u1: Nat, +v1: Nat, +w1: B.Q, +u2: Nat, +v2: Nat, +w2: B.Q,
  hdu: {CF.comb_degree(g1, u1) == CF.comb_degree(g2, u2) : Nat},
  hdv: {CF.comb_degree(g1, v1) == CF.comb_degree(g2, v2) : Nat},
  htri: {CF.edge_triangles(g1, u1, v1) == CF.edge_triangles(g2, u2, v2) : Nat}) ->
  {CF.forman_ricci(g1, Gr.Edge{u1, v1, w1}) == CF.forman_ricci(g2, Gr.Edge{u2, v2, w2}) : B.Q}:
  +t1 = CF.edge_triangles(g1, u1, v1)
  +t2 = CF.edge_triangles(g2, u2, v2)
  +p1 = Nat.add(4n, Nat.add(t1, Nat.add(t1, t1)))
  +p2 = Nat.add(4n, Nat.add(t2, Nat.add(t2, t2)))
  +n1 = Nat.add(CF.comb_degree(g1, u1), CF.comb_degree(g1, v1))
  +n2 = Nat.add(CF.comb_degree(g2, u2), CF.comb_degree(g2, v2))
  +hp = Equal.cong(Nat, Nat, t => Nat.add(4n, Nat.add(t, Nat.add(t, t))), t1, t2, htri)
  +hn = Equal.trans(Nat, n1, Nat.add(CF.comb_degree(g2, u2), CF.comb_degree(g1, v1)), n2,
    Equal.cong(Nat, Nat, k => Nat.add(k, CF.comb_degree(g1, v1)), CF.comb_degree(g1, u1), CF.comb_degree(g2, u2), hdu),
    Equal.cong(Nat, Nat, k => Nat.add(CF.comb_degree(g2, u2), k), CF.comb_degree(g1, v1), CF.comb_degree(g2, v2), hdv))
  Equal.trans(B.Q, CF.q_of_nat_diff(p1, n1), CF.q_of_nat_diff(p2, n1), CF.q_of_nat_diff(p2, n2),
    Equal.cong(Nat, B.Q, p => CF.q_of_nat_diff(p, n1), p1, p2, hp),
    Equal.cong(Nat, B.Q, q => CF.q_of_nat_diff(p2, q), n1, n2, hn))

# Direct instantiations for BOTH 1D Forman-Ricci AND 2D Square-Augmented Forman-Ricci:
def forman_1d_terminates_prime(+g: Gr.Graph) -> is_curv_prime(~is_neg_forman_1d, ricci_prime_of(~is_neg_forman_1d, g)):
  ricci_flow_terminates_prime(~is_neg_forman_1d, g)

def forman_1d_prime_all_edges_nonneg(+g: Gr.Graph, +e: Gr.Edge,
  hin: EdgeIn(e, Gr.graph_edges(ricci_prime_of(~is_neg_forman_1d, g)))) ->
  B.Q.nonneg(CF.forman_ricci(ricci_prime_of(~is_neg_forman_1d, g), e)):
  prime_every_edge_nonneg_curv(~CF.forman_ricci, ricci_prime_of(~is_neg_forman_1d, g), forman_1d_terminates_prime(g), e, hin)

def forman_1d_confluent(t1: List<&2, Gr.Graph>, t2: List<&2, Gr.Graph>, +g: Gr.Graph, +p1: Gr.Graph, +p2: Gr.Graph,
  hv1: ValidWaveTrace(~is_neg_forman_1d, g, p1, t1), hv2: ValidWaveTrace(~is_neg_forman_1d, g, p2, t2),
  hp1: is_curv_prime(~is_neg_forman_1d, p1), hp2: is_curv_prime(~is_neg_forman_1d, p2)) -> {p1 == p2 : Gr.Graph}:
  ricci_flow_confluent(~is_neg_forman_1d, t1, t2, g, p1, p2, hv1, hv2, hp1, hp2)

def forman_2d_terminates_prime(+g: Gr.Graph) -> is_curv_prime(~is_neg_forman_2d, ricci_prime_of(~is_neg_forman_2d, g)):
  ricci_flow_terminates_prime(~is_neg_forman_2d, g)

def forman_2d_prime_all_edges_nonneg(+g: Gr.Graph, +e: Gr.Edge,
  hin: EdgeIn(e, Gr.graph_edges(ricci_prime_of(~is_neg_forman_2d, g)))) ->
  B.Q.nonneg(CF.forman_ricci_2d(ricci_prime_of(~is_neg_forman_2d, g), e)):
  prime_every_edge_nonneg_curv(~CF.forman_ricci_2d, ricci_prime_of(~is_neg_forman_2d, g), forman_2d_terminates_prime(g), e, hin)

def forman_2d_confluent(t1: List<&2, Gr.Graph>, t2: List<&2, Gr.Graph>, +g: Gr.Graph, +p1: Gr.Graph, +p2: Gr.Graph,
  hv1: ValidWaveTrace(~is_neg_forman_2d, g, p1, t1), hv2: ValidWaveTrace(~is_neg_forman_2d, g, p2, t2),
  hp1: is_curv_prime(~is_neg_forman_2d, p1), hp2: is_curv_prime(~is_neg_forman_2d, p2)) -> {p1 == p2 : Gr.Graph}:
  ricci_flow_confluent(~is_neg_forman_2d, t1, t2, g, p1, p2, hv1, hv2, hp1, hp2)

# Concrete vertex-relabeling witness on `Barbell3` under non-monotone `perm6 = [3,5,1,4,0,2]`:
def perm6_fwd(v: Nat) -> Nat:
  match v:
    case 0n: 3n
    case 1n: 5n
    case 2n: 1n
    case 3n: 4n
    case 4n: 0n
    case 5n: 2n
    case 6n+k: 6n+k

def perm6_bwd(v: Nat) -> Nat:
  match v:
    case 0n: 4n
    case 1n: 2n
    case 2n: 5n
    case 3n: 0n
    case 4n: 3n
    case 5n: 1n
    case 6n+k: 6n+k

def perm6_bwd_fwd(+v: Nat) -> {perm6_bwd(perm6_fwd(v)) == v : Nat}:
  match v:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n+_: {==}

def perm6_fwd_bwd(+v: Nat) -> {perm6_fwd(perm6_bwd(v)) == v : Nat}:
  match v:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n+_: {==}

def barbell3_g() -> Gr.Graph: Gr.graph_barbell3(Gr.VolDegree{})
def barbell3_relabeled() -> Gr.Graph: relabel_graph(~perm6_fwd, barbell3_g())

def thm_barbell3_relabel_iso() -> GraphIso(~perm6_fwd, ~perm6_bwd, barbell3_g(), barbell3_relabeled()):
  relabel_graph_iso(~perm6_fwd, ~perm6_bwd, B.AndIntro{perm6_bwd_fwd, perm6_fwd_bwd}, barbell3_g())

def thm_barbell3_relabel_forman_witness() ->
  {(CF.comb_degree(barbell3_g(), 2n), CF.comb_degree(barbell3_relabeled(), perm6_fwd(2n)),
    CF.edge_triangles(barbell3_g(), 0n, 1n), CF.edge_triangles(barbell3_relabeled(), perm6_fwd(0n), perm6_fwd(1n)),
    CF.edge_triangles(barbell3_g(), 2n, 3n), CF.edge_triangles(barbell3_relabeled(), perm6_fwd(2n), perm6_fwd(3n)),
    CF.forman_ricci(barbell3_g(), Gr.unit_edge(0n, 1n)), CF.forman_ricci(barbell3_relabeled(), Gr.unit_edge(perm6_fwd(0n), perm6_fwd(1n))),
    CF.forman_ricci(barbell3_g(), Gr.unit_edge(2n, 3n)), CF.forman_ricci(barbell3_relabeled(), Gr.unit_edge(perm6_fwd(2n), perm6_fwd(3n))),
    edge_count(ricci_prime_of(~is_neg_forman_1d, barbell3_g())),
    edge_count(ricci_prime_of(~is_neg_forman_1d, barbell3_relabeled())),
    is_curv_prime_bool(~is_neg_forman_2d, Gr.graph_C(4n, Gr.VolDegree{}))) ==
   (3n, 3n, 1n, 1n, 0n, 0n, B.Q.three(), B.Q.three(), B.Q.neg_two(), B.Q.neg_two(), 6n, 6n, True{})
   : Nat & Nat & Nat & Nat & Nat & Nat & B.Q & B.Q & B.Q & B.Q & Nat & Nat & Bool}:
  {==}

# ----------------------------------------------------------------------------
# 4. Part 2: Pure-Rational `AbsLe`, `q_abs`, `q_max` & Optimal Transport Lemma
# ----------------------------------------------------------------------------

def AbsLe(+a: B.Q, +b: B.Q) -> Data:
  B.PAnd<&2, &2, B.Q.le(B.Q.neg(b), a), B.Q.le(a, b)>

def q_pick(c: Bool, t: B.Q, f: B.Q) -> B.Q:
  match c:
    case True{}: t
    case False{}: f

def q_abs(+x: B.Q) -> B.Q: q_pick(B.Q.dec_le(B.Q.zero(), x), x, B.Q.neg(x))
def q_max(+a: B.Q, +b: B.Q) -> B.Q: q_pick(B.Q.dec_le(a, b), b, a)

def q_le_mul_left_nonneg(+c: B.Q, +a: B.Q, +b: B.Q, hc: B.Q.nonneg(c), hab: B.Q.le(a, b)) -> B.Q.le(B.Q.mul(c, a), B.Q.mul(c, b)):
  B.Q.le_rw(B.Q.mul(a, c), B.Q.mul(c, a), B.Q.mul(b, c), B.Q.mul(c, b),
    B.Q.mul_comm(a, c), B.Q.mul_comm(b, c), B.Q.le_mul_nonneg(a, b, c, hab, hc))

def q_abs_of_nonneg(+x: B.Q, hx: B.Q.nonneg(x)) -> B.Q.eq(q_abs(x), x):
  split_bool(d => B.Q.eq(q_pick(d, x, B.Q.neg(x)), x), B.Q.dec_le(B.Q.zero(), x),
    +_ => B.Q.eq_refl(x),
    +hf => B.Empty.elim(B.Q.eq(B.Q.neg(x), x), B.Q.lt_not_le(x, B.Q.zero(), B.Q.lt_of_dec(x, B.Q.zero(), hf), hx)))

def q_abs_of_nonpos(+x: B.Q, hx: B.Q.le(x, B.Q.zero())) -> B.Q.eq(q_abs(x), B.Q.neg(x)):
  split_bool(d => B.Q.eq(q_pick(d, x, B.Q.neg(x)), B.Q.neg(x)), B.Q.dec_le(B.Q.zero(), x),
    +ht => (
      +hz = B.Q.le_antisymm(x, B.Q.zero(), hx, B.Q.le_of_dec(B.Q.zero(), x, ht))
      B.Q.eq_trans(x, B.Q.zero(), B.Q.neg(x), hz,
        B.Q.eq_trans(B.Q.zero(), B.Q.neg(B.Q.zero()), B.Q.neg(x), {==},
          B.Q.neg_congr(B.Q.zero(), x, B.Q.eq_sym(x, B.Q.zero(), hz))))
    ),
    +_ => B.Q.eq_refl(B.Q.neg(x)))

def q_abs_nonneg(+x: B.Q) -> B.Q.nonneg(q_abs(x)):
  split_bool(d => B.Q.nonneg(q_pick(d, x, B.Q.neg(x))), B.Q.dec_le(B.Q.zero(), x),
    +ht => B.Q.le_of_dec(B.Q.zero(), x, ht),
    +hf => B.Q.le_of_lt(B.Q.zero(), B.Q.neg(x), B.Q.pos_of_neg_lt(x, B.Q.lt_of_dec(x, B.Q.zero(), hf))))

def q_abs_congr(+x: B.Q, +y: B.Q, +h: B.Q.eq(x, y)) -> B.Q.eq(q_abs(x), q_abs(y)):
  split_bool(d => B.Q.eq(q_pick(d, x, B.Q.neg(x)), q_abs(y)), B.Q.dec_le(B.Q.zero(), x),
    +ht => (
      +hy = B.Q.le_rw(B.Q.zero(), B.Q.zero(), x, y, B.Q.eq_refl(B.Q.zero()), h, B.Q.le_of_dec(B.Q.zero(), x, ht))
      B.Q.eq_trans(x, y, q_abs(y), h, B.Q.eq_sym(q_abs(y), y, q_abs_of_nonneg(y, hy)))
    ),
    +hf => (
      +hy = B.Q.le_rw(x, y, B.Q.zero(), B.Q.zero(), h, B.Q.eq_refl(B.Q.zero()), B.Q.le_of_lt(x, B.Q.zero(), B.Q.lt_of_dec(x, B.Q.zero(), hf)))
      B.Q.eq_trans(B.Q.neg(x), B.Q.neg(y), q_abs(y), B.Q.neg_congr(x, y, h), B.Q.eq_sym(q_abs(y), B.Q.neg(y), q_abs_of_nonpos(y, hy)))
    ))

def q_abs_scale(+c: B.Q, +x: B.Q, +hc: B.Q.nonneg(c)) -> B.Q.eq(q_abs(B.Q.mul(c, x)), B.Q.mul(c, q_abs(x))):
  split_bool(d => B.Q.eq(q_abs(B.Q.mul(c, x)), B.Q.mul(c, q_pick(d, x, B.Q.neg(x)))), B.Q.dec_le(B.Q.zero(), x),
    +ht => q_abs_of_nonneg(B.Q.mul(c, x), B.Q.mul_nonneg(c, x, hc, B.Q.le_of_dec(B.Q.zero(), x, ht))),
    +hf => (
      +hcx = B.Q.le_rw(B.Q.mul(c, x), B.Q.mul(c, x), B.Q.mul(c, B.Q.zero()), B.Q.zero(),
        B.Q.eq_refl(B.Q.mul(c, x)), B.Q.mul_zero_r(c),
        q_le_mul_left_nonneg(c, x, B.Q.zero(), hc, B.Q.le_of_lt(x, B.Q.zero(), B.Q.lt_of_dec(x, B.Q.zero(), hf))))
      B.Q.eq_trans(q_abs(B.Q.mul(c, x)), B.Q.neg(B.Q.mul(c, x)), B.Q.mul(c, B.Q.neg(x)),
        q_abs_of_nonpos(B.Q.mul(c, x), hcx), B.Q.eq_sym(B.Q.mul(c, B.Q.neg(x)), B.Q.neg(B.Q.mul(c, x)), B.Q.mul_neg_r(c, x)))
    ))

def q_abs_le_of_abs_le(+x: B.Q, +b: B.Q, h: AbsLe(x, b)) -> B.Q.le(q_abs(x), b):
  match h:
    case B.AndIntro{hlo, hhi}:
      split_bool(d => B.Q.le(q_pick(d, x, B.Q.neg(x)), b), B.Q.dec_le(B.Q.zero(), x),
        +_ => hhi,
        +_ => B.Q.le_rw(B.Q.neg(x), B.Q.neg(x), B.Q.neg(B.Q.neg(b)), b,
          B.Q.eq_refl(B.Q.neg(x)), B.Q.neg_neg(b), B.Q.neg_le_neg(B.Q.neg(b), x, hlo)))

def abs_le_of_q_abs_le(+x: B.Q, +b: B.Q, +h: B.Q.le(q_abs(x), b)) -> AbsLe(x, b):
  split_bool(d => @+h1: B.Q.le(q_pick(d, x, B.Q.neg(x)), b) -> AbsLe(x, b), B.Q.dec_le(B.Q.zero(), x),
    +ht => +h1 => (
      +hx = B.Q.le_of_dec(B.Q.zero(), x, ht)
      +hnb = B.Q.le_rw(B.Q.neg(b), B.Q.neg(b), B.Q.neg(B.Q.zero()), B.Q.zero(),
        B.Q.eq_refl(B.Q.neg(b)), {==}, B.Q.neg_le_neg(B.Q.zero(), b, B.Q.le_trans(B.Q.zero(), x, b, hx, h1)))
      B.AndIntro{B.Q.le_trans(B.Q.neg(b), B.Q.zero(), x, hnb, hx), h1}
    ),
    +hf => +h1 => (
      +hxn = B.Q.le_of_lt(x, B.Q.zero(), B.Q.lt_of_dec(x, B.Q.zero(), hf))
      +hlo = B.Q.le_rw(B.Q.neg(b), B.Q.neg(b), B.Q.neg(B.Q.neg(x)), x,
        B.Q.eq_refl(B.Q.neg(b)), B.Q.neg_neg(x), B.Q.neg_le_neg(B.Q.neg(x), b, h1))
      +hpos = B.Q.le_of_lt(B.Q.zero(), B.Q.neg(x), B.Q.pos_of_neg_lt(x, B.Q.lt_of_dec(x, B.Q.zero(), hf)))
      B.AndIntro{hlo, B.Q.le_trans(x, B.Q.zero(), b, hxn, B.Q.le_trans(B.Q.zero(), B.Q.neg(x), b, hpos, h1))}
    ), h)

def q_max_of_le(+a: B.Q, +b: B.Q, hab: B.Q.le(a, b)) -> B.Q.eq(q_max(a, b), b):
  split_bool(d => B.Q.eq(q_pick(d, b, a), b), B.Q.dec_le(a, b),
    +_ => B.Q.eq_refl(b),
    +hf => B.Empty.elim(B.Q.eq(a, b), B.Q.lt_not_le(b, a, B.Q.lt_of_dec(b, a, hf), hab)))

def q_max_of_ge(+a: B.Q, +b: B.Q, hba: B.Q.le(b, a)) -> B.Q.eq(q_max(a, b), a):
  split_bool(d => B.Q.eq(q_pick(d, b, a), a), B.Q.dec_le(a, b),
    +ht => B.Q.le_antisymm(b, a, hba, B.Q.le_of_dec(a, b, ht)),
    +_ => B.Q.eq_refl(a))

def q_max_le_l(+a: B.Q, +b: B.Q) -> B.Q.le(a, q_max(a, b)):
  split_bool(d => B.Q.le(a, q_pick(d, b, a)), B.Q.dec_le(a, b),
    +ht => B.Q.le_of_dec(a, b, ht), +_ => B.Q.le_refl(a))

def q_max_le_r(+a: B.Q, +b: B.Q) -> B.Q.le(b, q_max(a, b)):
  split_bool(d => B.Q.le(b, q_pick(d, b, a)), B.Q.dec_le(a, b),
    +_ => B.Q.le_refl(b), +hf => B.Q.le_of_lt(b, a, B.Q.lt_of_dec(b, a, hf)))

def q_max_lub(+a: B.Q, +b: B.Q, +m: B.Q, ha: B.Q.le(a, m), hb: B.Q.le(b, m)) -> B.Q.le(q_max(a, b), m):
  split_bool(d => B.Q.le(q_pick(d, b, a), m), B.Q.dec_le(a, b), +_ => hb, +_ => ha)

def q_max_congr(+a: B.Q, +a2: B.Q, +b: B.Q, +b2: B.Q, +ha: B.Q.eq(a, a2), +hb: B.Q.eq(b, b2)) -> B.Q.eq(q_max(a, b), q_max(a2, b2)):
  split_bool(d => B.Q.eq(q_pick(d, b, a), q_max(a2, b2)), B.Q.dec_le(a, b),
    +ht => (
      +h2 = B.Q.le_rw(a, a2, b, b2, ha, hb, B.Q.le_of_dec(a, b, ht))
      B.Q.eq_trans(b, b2, q_max(a2, b2), hb, B.Q.eq_sym(q_max(a2, b2), b2, q_max_of_le(a2, b2, h2)))
    ),
    +hf => (
      +h2 = B.Q.le_rw(b, b2, a, a2, hb, ha, B.Q.le_of_lt(b, a, B.Q.lt_of_dec(b, a, hf)))
      B.Q.eq_trans(a, a2, q_max(a2, b2), ha, B.Q.eq_sym(q_max(a2, b2), a2, q_max_of_ge(a2, b2, h2)))
    ))

def q_max_scale(+c: B.Q, +a: B.Q, +b: B.Q, +hc: B.Q.nonneg(c)) -> B.Q.eq(q_max(B.Q.mul(c, a), B.Q.mul(c, b)), B.Q.mul(c, q_max(a, b))):
  split_bool(d => B.Q.eq(q_max(B.Q.mul(c, a), B.Q.mul(c, b)), B.Q.mul(c, q_pick(d, b, a))), B.Q.dec_le(a, b),
    +ht => q_max_of_le(B.Q.mul(c, a), B.Q.mul(c, b), q_le_mul_left_nonneg(c, a, b, hc, B.Q.le_of_dec(a, b, ht))),
    +hf => q_max_of_ge(B.Q.mul(c, a), B.Q.mul(c, b), q_le_mul_left_nonneg(c, b, a, hc, B.Q.le_of_lt(b, a, B.Q.lt_of_dec(b, a, hf)))))

# --- Explicit Finite Wasserstein-1 Optimal Transport Plans ---

type PlanEntry<-V: Data> is Data:
  PlanEntry{w: B.Q, x: V, y: V, d: B.Q}

def plan_weight(-V: Data, pi: List<&2, PlanEntry<V>>) -> B.Q:
  match pi:
    case Nil{}: B.Q.zero()
    case Con{PlanEntry{w, _, _, _}, rest}: B.Q.add(w, plan_weight(V, rest))

def plan_cost(-V: Data, pi: List<&2, PlanEntry<V>>) -> B.Q:
  match pi:
    case Nil{}: B.Q.zero()
    case Con{PlanEntry{w, _, _, d}, rest}: B.Q.add(B.Q.mul(w, d), plan_cost(V, rest))

def plan_diff(~V: Data, ~Fn: Data, ~eval: Fn -> V -> B.Q, +f: Fn, pi: List<&2, PlanEntry<V>>) -> B.Q:
  match pi:
    case Nil{}: B.Q.zero()
    case Con{PlanEntry{w, x, y, _}, rest}: B.Q.add(B.Q.mul(w, B.Q.sub(eval(f, x), eval(f, y))), plan_diff(~V, ~Fn, ~eval, f, rest))

def PlanValid(~V: Data, ~Fn: Data, ~eval: Fn -> V -> B.Q, +f: Fn, +L: B.Q, pi: List<&2, PlanEntry<V>>) -> Data:
  match pi:
    case Nil{}: Unit
    case Con{PlanEntry{w, x, y, d}, rest}:
      B.PAnd<&2, &2, B.PAnd<&2, &2, B.Q.nonneg(w), AbsLe(B.Q.sub(eval(f, x), eval(f, y)), B.Q.mul(d, L))>,
        PlanValid(~V, ~Fn, ~eval, f, L, rest)>

def plan_diff_abs_le_step(+w: B.Q, +df: B.Q, +d: B.Q, +L: B.Q, +rc: B.Q, +rd: B.Q,
  +hw: B.Q.nonneg(w), hlo: B.Q.le(B.Q.neg(B.Q.mul(d, L)), df), hhi: B.Q.le(df, B.Q.mul(d, L)),
  ih: AbsLe(rd, B.Q.mul(rc, L))) -> AbsLe(B.Q.add(B.Q.mul(w, df), rd), B.Q.mul(B.Q.add(B.Q.mul(w, d), rc), L)):
  match ih:
    case B.AndIntro{rlo, rhi}:
      +hhi_w = B.Q.le_rw(B.Q.mul(w, df), B.Q.mul(w, df), B.Q.mul(w, B.Q.mul(d, L)), B.Q.mul(B.Q.mul(w, d), L),
        B.Q.eq_refl(B.Q.mul(w, df)), B.Q.eq_sym(B.Q.mul(B.Q.mul(w, d), L), B.Q.mul(w, B.Q.mul(d, L)), B.Q.mul_assoc(w, d, L)),
        q_le_mul_left_nonneg(w, df, B.Q.mul(d, L), hw, hhi))
      +hhi_sum = B.Q.le_rw(B.Q.add(B.Q.mul(w, df), rd), B.Q.add(B.Q.mul(w, df), rd),
        B.Q.add(B.Q.mul(B.Q.mul(w, d), L), B.Q.mul(rc, L)), B.Q.mul(B.Q.add(B.Q.mul(w, d), rc), L),
        B.Q.eq_refl(B.Q.add(B.Q.mul(w, df), rd)),
        B.Q.eq_sym(B.Q.mul(B.Q.add(B.Q.mul(w, d), rc), L), B.Q.add(B.Q.mul(B.Q.mul(w, d), L), B.Q.mul(rc, L)), B.Q.add_mul_r(B.Q.mul(w, d), rc, L)),
        B.Q.le_add_le(B.Q.mul(w, df), B.Q.mul(B.Q.mul(w, d), L), rd, B.Q.mul(rc, L), hhi_w, rhi))
      +hlo_eq = R.Ring.q_eq({Con{w, Con{d, Con{L, Nil{}}}} : R.QEnv()},
        R.QMul{R.QV{0}, R.QNeg{R.QMul{R.QV{1}, R.QV{2}}}}, R.QNeg{R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}}, {==})
      +hlo_w = B.Q.le_rw(B.Q.mul(w, B.Q.neg(B.Q.mul(d, L))), B.Q.neg(B.Q.mul(B.Q.mul(w, d), L)),
        B.Q.mul(w, df), B.Q.mul(w, df), hlo_eq, B.Q.eq_refl(B.Q.mul(w, df)),
        q_le_mul_left_nonneg(w, B.Q.neg(B.Q.mul(d, L)), df, hw, hlo))
      +hlo_sum_eq = R.Ring.q_eq({Con{w, Con{d, Con{rc, Con{L, Nil{}}}}} : R.QEnv()},
        R.QAdd{R.QNeg{R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{3}}}, R.QNeg{R.QMul{R.QV{2}, R.QV{3}}}},
        R.QNeg{R.QMul{R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QV{3}}}, {==})
      +hlo_sum = B.Q.le_rw(B.Q.add(B.Q.neg(B.Q.mul(B.Q.mul(w, d), L)), B.Q.neg(B.Q.mul(rc, L))),
        B.Q.neg(B.Q.mul(B.Q.add(B.Q.mul(w, d), rc), L)), B.Q.add(B.Q.mul(w, df), rd), B.Q.add(B.Q.mul(w, df), rd),
        hlo_sum_eq, B.Q.eq_refl(B.Q.add(B.Q.mul(w, df), rd)),
        B.Q.le_add_le(B.Q.neg(B.Q.mul(B.Q.mul(w, d), L)), B.Q.mul(w, df), B.Q.neg(B.Q.mul(rc, L)), rd, hlo_w, rlo))
      B.AndIntro{hlo_sum, hhi_sum}

# LEMMA 2.1: Wasserstein-1 weighted triangle inequality on any finite transport plan.
def plan_diff_abs_le(~V: Data, ~Fn: Data, ~eval: Fn -> V -> B.Q, +f: Fn, +L: B.Q,
  pi: List<&2, PlanEntry<V>>, hvalid: PlanValid(~V, ~Fn, ~eval, f, L, pi)) ->
  AbsLe(plan_diff(~V, ~Fn, ~eval, f, pi), B.Q.mul(plan_cost(V, pi), L)):
  match pi hvalid:
    case Nil{} _:
      +hz = B.Q.mul_zero_l(L)
      B.AndIntro{
        B.Q.le_of_eq(B.Q.neg(B.Q.mul(B.Q.zero(), L)), B.Q.zero(),
          B.Q.eq_trans(B.Q.neg(B.Q.mul(B.Q.zero(), L)), B.Q.neg(B.Q.zero()), B.Q.zero(), B.Q.neg_congr(B.Q.mul(B.Q.zero(), L), B.Q.zero(), hz), {==})),
        B.Q.le_of_eq(B.Q.zero(), B.Q.mul(B.Q.zero(), L), B.Q.eq_sym(B.Q.mul(B.Q.zero(), L), B.Q.zero(), hz))}
    case Con{PlanEntry{+w, +x, +y, +d}, +rest} B.AndIntro{B.AndIntro{+hw, B.AndIntro{hlo, hhi}}, hrest}:
      plan_diff_abs_le_step(w, B.Q.sub(eval(f, x), eval(f, y)), d, L, plan_cost(V, rest), plan_diff(~V, ~Fn, ~eval, f, rest),
        hw, hlo, hhi, plan_diff_abs_le(~V, ~Fn, ~eval, f, L, rest, hrest))

def coupling_to_contraction_go(+L: B.Q, +kappa: B.Q, +diff_P: B.Q, +cost: B.Q, +pdiff: B.Q,
  +hL_nn: B.Q.nonneg(L), +hcost: B.Q.le(cost, B.Q.sub(B.Q.one(), kappa)), +hdiff: B.Q.eq(diff_P, pdiff),
  habs: AbsLe(pdiff, B.Q.mul(cost, L))) -> AbsLe(diff_P, B.Q.mul(B.Q.sub(B.Q.one(), kappa), L)):
  match habs:
    case B.AndIntro{hlo, hhi}:
      +hb = B.Q.le_mul_nonneg(cost, B.Q.sub(B.Q.one(), kappa), L, hcost, hL_nn)
      +hnb = B.Q.neg_le_neg(B.Q.mul(cost, L), B.Q.mul(B.Q.sub(B.Q.one(), kappa), L), hb)
      B.AndIntro{
        B.Q.le_rw(B.Q.neg(B.Q.mul(B.Q.sub(B.Q.one(), kappa), L)), B.Q.neg(B.Q.mul(B.Q.sub(B.Q.one(), kappa), L)),
          pdiff, diff_P, B.Q.eq_refl(B.Q.neg(B.Q.mul(B.Q.sub(B.Q.one(), kappa), L))), B.Q.eq_sym(diff_P, pdiff, hdiff),
          B.Q.le_trans(B.Q.neg(B.Q.mul(B.Q.sub(B.Q.one(), kappa), L)), B.Q.neg(B.Q.mul(cost, L)), pdiff, hnb, hlo)),
        B.Q.le_rw(pdiff, diff_P, B.Q.mul(B.Q.sub(B.Q.one(), kappa), L), B.Q.mul(B.Q.sub(B.Q.one(), kappa), L),
          B.Q.eq_sym(diff_P, pdiff, hdiff), B.Q.eq_refl(B.Q.mul(B.Q.sub(B.Q.one(), kappa), L)),
          B.Q.le_trans(pdiff, B.Q.mul(cost, L), B.Q.mul(B.Q.sub(B.Q.one(), kappa), L), hhi, hb))}

# THEOREM 2.1 (COUPLING-TO-CONTRACTION LEMMA):
# Any finite transport coupling (`w_i >= 0`, `sum(w_i) == 1`, `W_1 cost <= 1 - kappa`)
# contracts `|diff_P|` by `(1 - kappa) * L`.
def coupling_to_contraction(~V: Data, ~Fn: Data, ~eval: Fn -> V -> B.Q, +f: Fn, +L: B.Q, +kappa: B.Q, +diff_P: B.Q,
  +pi: List<&2, PlanEntry<V>>, hL_nn: B.Q.nonneg(L), hvalid: PlanValid(~V, ~Fn, ~eval, f, L, pi),
  _hsum1: B.Q.eq(plan_weight(V, pi), B.Q.one()), hcost: B.Q.le(plan_cost(V, pi), B.Q.sub(B.Q.one(), kappa)),
  hdiff: B.Q.eq(diff_P, plan_diff(~V, ~Fn, ~eval, f, pi))) -> AbsLe(diff_P, B.Q.mul(B.Q.sub(B.Q.one(), kappa), L)):
  coupling_to_contraction_go(L, kappa, diff_P, plan_cost(V, pi), plan_diff(~V, ~Fn, ~eval, f, pi),
    hL_nn, hcost, hdiff, plan_diff_abs_le(~V, ~Fn, ~eval, f, L, pi, hvalid))

# ----------------------------------------------------------------------------
# 5. Part 2: Discrete Ollivier-Ricci Lichnerowicz Theorem & Mitosis Bridge
# ----------------------------------------------------------------------------

type MarkovSpace is Type:
  MarkovSpace{
    V: Data,
    Fn: Data,
    eval: Fn -> V -> B.Q,
    scale: @+c: B.Q -> Fn -> Fn,
    P: Fn -> Fn,
    eqv: Fn -> Fn -> Data,
    eqv_eval: @+f: Fn -> @+g: Fn -> eqv(f, g) -> @+v: V -> B.Q.eq(eval(f, v), eval(g, v)),
    eval_scale: @+c: B.Q -> @+f: Fn -> @+v: V -> B.Q.eq(eval(scale(c, f), v), B.Q.mul(c, eval(f, v))),
    lip: Fn -> B.Q,
    lip_congr: @+f: Fn -> @+g: Fn -> eqv(f, g) -> B.Q.eq(lip(f), lip(g)),
    lip_nonneg: @+f: Fn -> B.Q.nonneg(lip(f)),
    lip_scale: @+c: B.Q -> @+f: Fn -> @+hc: B.Q.nonneg(c) -> B.Q.eq(lip(scale(c, f)), B.Q.mul(c, lip(f)))
  }

def MarkovSpace.V(S: MarkovSpace) -> Data:
  MarkovSpace{V, _, _, _, _, _, _, _, _, _, _, _} = S
  V

def MarkovSpace.Fn(S: MarkovSpace) -> Data:
  MarkovSpace{_, Fn, _, _, _, _, _, _, _, _, _, _} = S
  Fn

def MarkovSpace.eval(S: MarkovSpace, f: MarkovSpace.Fn(S), v: MarkovSpace.V(S)) -> B.Q:
  MarkovSpace{_, _, eval, _, _, _, _, _, _, _, _, _} = S
  eval(f, v)

def MarkovSpace.scale(S: MarkovSpace, +c: B.Q, f: MarkovSpace.Fn(S)) -> MarkovSpace.Fn(S):
  MarkovSpace{_, _, _, scale, _, _, _, _, _, _, _, _} = S
  scale(c, f)

def MarkovSpace.P(S: MarkovSpace, f: MarkovSpace.Fn(S)) -> MarkovSpace.Fn(S):
  MarkovSpace{_, _, _, _, P, _, _, _, _, _, _, _} = S
  P(f)

def MarkovSpace.eqv(S: MarkovSpace, f: MarkovSpace.Fn(S), g: MarkovSpace.Fn(S)) -> Data:
  MarkovSpace{_, _, _, _, _, eqv, _, _, _, _, _, _} = S
  eqv(f, g)

def MarkovSpace.lip(S: MarkovSpace, f: MarkovSpace.Fn(S)) -> B.Q:
  MarkovSpace{_, _, _, _, _, _, _, _, lip, _, _, _} = S
  lip(f)

def MarkovSpace.lip_congr(S: MarkovSpace, +f: MarkovSpace.Fn(S), +g: MarkovSpace.Fn(S),
  h: MarkovSpace.eqv(S, f, g)) -> B.Q.eq(MarkovSpace.lip(S, f), MarkovSpace.lip(S, g)):
  MarkovSpace{_, _, _, _, _, _, _, _, _, lip_congr, _, _} = S
  lip_congr(f, g, h)

def MarkovSpace.lip_scale(S: MarkovSpace, +c: B.Q, +f: MarkovSpace.Fn(S), +hc: B.Q.nonneg(c)) ->
  B.Q.eq(MarkovSpace.lip(S, MarkovSpace.scale(S, c, f)), B.Q.mul(c, MarkovSpace.lip(S, f))):
  MarkovSpace{_, _, _, _, _, _, _, _, _, _, _, lip_scale} = S
  lip_scale(c, f, hc)

type HasOllivierCurvature<-S: MarkovSpace, -kappa: B.Q> is Type:
  OllivierCurv{
    hkappa_le_one: B.Q.le(kappa, B.Q.one()),
    contract: @+f: MarkovSpace.Fn(S) ->
      B.Q.le(MarkovSpace.lip(S, MarkovSpace.P(S, f)), B.Q.mul(B.Q.sub(B.Q.one(), kappa), MarkovSpace.lip(S, f)))
  }

def lichnerowicz_le_one(~S: MarkovSpace, +f: MarkovSpace.Fn(S), +kappa: B.Q, +mu: B.Q,
  hcontract: B.Q.le(MarkovSpace.lip(S, MarkovSpace.P(S, f)), B.Q.mul(B.Q.sub(B.Q.one(), kappa), MarkovSpace.lip(S, f))),
  hlip_pos: B.Q.pos(MarkovSpace.lip(S, f)),
  heig: MarkovSpace.eqv(S, MarkovSpace.P(S, f), MarkovSpace.scale(S, B.Q.sub(B.Q.one(), mu), f)),
  hmu_le_one: B.Q.le(mu, B.Q.one())) -> B.Q.le(kappa, mu):
  +L = MarkovSpace.lip(S, f)
  +hnn = B.Q.nonneg_sub_of_le(mu, B.Q.one(), hmu_le_one)
  +h1 = MarkovSpace.lip_congr(S, MarkovSpace.P(S, f), MarkovSpace.scale(S, B.Q.sub(B.Q.one(), mu), f), heig)
  +h2 = MarkovSpace.lip_scale(S, B.Q.sub(B.Q.one(), mu), f, hnn)
  +h3 = B.Q.eq_trans(MarkovSpace.lip(S, MarkovSpace.P(S, f)),
    MarkovSpace.lip(S, MarkovSpace.scale(S, B.Q.sub(B.Q.one(), mu), f)), B.Q.mul(B.Q.sub(B.Q.one(), mu), L), h1, h2)
  +h4 = B.Q.le_rw(MarkovSpace.lip(S, MarkovSpace.P(S, f)), B.Q.mul(L, B.Q.sub(B.Q.one(), mu)),
    B.Q.mul(B.Q.sub(B.Q.one(), kappa), L), B.Q.mul(L, B.Q.sub(B.Q.one(), kappa)),
    B.Q.eq_trans(MarkovSpace.lip(S, MarkovSpace.P(S, f)), B.Q.mul(B.Q.sub(B.Q.one(), mu), L), B.Q.mul(L, B.Q.sub(B.Q.one(), mu)),
      h3, B.Q.mul_comm(B.Q.sub(B.Q.one(), mu), L)), B.Q.mul_comm(B.Q.sub(B.Q.one(), kappa), L), hcontract)
  +h5 = B.Q.le_mul_pos_cancel_left(L, B.Q.sub(B.Q.one(), mu), B.Q.sub(B.Q.one(), kappa), hlip_pos, h4)
  +hsub = R.Ring.q_eq({Con{kappa, Con{mu, Nil{}}} : R.QEnv()},
    R.QSub{R.QSub{R.QC{B.Q.one()}, R.QV{0}}, R.QSub{R.QC{B.Q.one()}, R.QV{1}}}, R.QSub{R.QV{1}, R.QV{0}}, {==})
  B.Q.le_of_nonneg_sub(kappa, mu,
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(B.Q.sub(B.Q.one(), kappa), B.Q.sub(B.Q.one(), mu)), B.Q.sub(mu, kappa),
      B.Q.eq_refl(B.Q.zero()), hsub, B.Q.nonneg_sub_of_le(B.Q.sub(B.Q.one(), mu), B.Q.sub(B.Q.one(), kappa), h5)))

def lichnerowicz_tri(~S: MarkovSpace, +f: MarkovSpace.Fn(S), +kappa: B.Q, +mu: B.Q,
  hkappa_le_one: B.Q.le(kappa, B.Q.one()),
  hcontract: B.Q.le(MarkovSpace.lip(S, MarkovSpace.P(S, f)), B.Q.mul(B.Q.sub(B.Q.one(), kappa), MarkovSpace.lip(S, f))),
  hlip_pos: B.Q.pos(MarkovSpace.lip(S, f)),
  heig: MarkovSpace.eqv(S, MarkovSpace.P(S, f), MarkovSpace.scale(S, B.Q.sub(B.Q.one(), mu), f)),
  t: B.POr<&2, &2, B.Q.lt(mu, B.Q.one()), B.POr<&2, &2, B.Q.eq(mu, B.Q.one()), B.Q.lt(B.Q.one(), mu)>>) -> B.Q.le(kappa, mu):
  match t:
    case B.OrL{hlt}: lichnerowicz_le_one(~S, f, kappa, mu, hcontract, hlip_pos, heig, B.Q.le_of_lt(mu, B.Q.one(), hlt))
    case B.OrR{B.OrL{heq}}: B.Q.le_rw(kappa, kappa, B.Q.one(), mu, B.Q.eq_refl(kappa), B.Q.eq_sym(mu, B.Q.one(), heq), hkappa_le_one)
    case B.OrR{B.OrR{hgt}}: B.Q.le_trans(kappa, B.Q.one(), mu, hkappa_le_one, B.Q.le_of_lt(B.Q.one(), mu, hgt))

# THEOREM 2.2 (DISCRETE OLLIVIER-RICCI LICHNEROWICZ THEOREM):
# Holds for EVERY rational eigenvalue `mu` (`mu <= 1` AND `mu > 1`) of ANY
# non-constant eigenfunction on ANY MarkovSpace with Ollivier curvature `kappa <= 1`.
def discrete_lichnerowicz_theorem(~S: MarkovSpace, +f: MarkovSpace.Fn(S), +kappa: B.Q, +mu: B.Q,
  hcurv: HasOllivierCurvature<S, kappa>, hlip_pos: B.Q.pos(MarkovSpace.lip(S, f)),
  heig: MarkovSpace.eqv(S, MarkovSpace.P(S, f), MarkovSpace.scale(S, B.Q.sub(B.Q.one(), mu), f))) -> B.Q.le(kappa, mu):
  match hcurv:
    case OllivierCurv{hkappa_le_one, contract}:
      lichnerowicz_tri(~S, f, kappa, mu, hkappa_le_one, contract(f), hlip_pos, heig, B.Q.tri(mu, B.Q.one()))

# THEOREM 2.3 (CURVATURE -> SPECTRAL GAP -> MITOSIS PRIMALITY BRIDGE):
# Positive Ollivier-Ricci curvature `beta * kappa >= 3` forces `beta * mu >= 3`
# via `discrete_lichnerowicz_theorem`, feeding `M.spectral_gap_forces_prime`.
def positive_curvature_forces_mitosis_prime(~S: MarkovSpace, +f: MarkovSpace.Fn(S), +kappa: B.Q, +mu: B.Q,
  +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hcurv: HasOllivierCurvature<S, kappa>, hlip_pos: B.Q.pos(MarkovSpace.lip(S, f)),
  heig: MarkovSpace.eqv(S, MarkovSpace.P(S, f), MarkovSpace.scale(S, B.Q.sub(B.Q.one(), mu), f)),
  hns_nn: B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
  +hbeta_nn: B.Q.nonneg(beta),
  hgap: B.Q.le(B.Q.mul(mu, B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)),
  hcurv_thresh: B.Q.le(B.Q.three(), B.Q.mul(beta, kappa))) ->
  B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)):
  +hkm = discrete_lichnerowicz_theorem(~S, f, kappa, mu, hcurv, hlip_pos, heig)
  +hbm = B.Q.le_trans(B.Q.three(), B.Q.mul(beta, kappa), B.Q.mul(beta, mu),
    hcurv_thresh, q_le_mul_left_nonneg(beta, kappa, mu, hbeta_nn, hkm))
  M.spectral_gap_forces_prime(vA, vB, wCut, beta, mu, hns_nn, hbeta_nn, hgap, hbm)

# ----------------------------------------------------------------------------
# 6. Concrete Finite Witness: Tetrahedron `K_4` Optimal Transport -> `kappa = 2/3`
#    -> Lichnerowicz Gap -> Mitosis Stability
# ----------------------------------------------------------------------------

type V4 is Data:
  V0{}
  V1{}
  V2{}
  V3{}

type Vec4 is Data:
  Vec4{x0: B.Q, x1: B.Q, x2: B.Q, x3: B.Q}

def q_third() -> B.Q: B.Q{B.Z.one(), B.Pos.three()}
def q_two_thirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.two()), B.Pos.three()}
def q_four_thirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.four()), B.Pos.three()}

def eval_V4(f: Vec4, v: V4) -> B.Q:
  Vec4{x0, x1, x2, x3} = f
  match v:
    case V0{}: x0
    case V1{}: x1
    case V2{}: x2
    case V3{}: x3

def scale_V4(+c: B.Q, f: Vec4) -> Vec4:
  Vec4{x0, x1, x2, x3} = f
  Vec4{B.Q.mul(c, x0), B.Q.mul(c, x1), B.Q.mul(c, x2), B.Q.mul(c, x3)}

def P_K4(f: Vec4) -> Vec4:
  Vec4{+x0, +x1, +x2, +x3} = f
  Vec4{
    B.Q.mul(q_third(), B.Q.add(B.Q.add(x1, x2), x3)),
    B.Q.mul(q_third(), B.Q.add(B.Q.add(x0, x2), x3)),
    B.Q.mul(q_third(), B.Q.add(B.Q.add(x0, x1), x3)),
    B.Q.mul(q_third(), B.Q.add(B.Q.add(x0, x1), x2))}

def Vec4Eq(f: Vec4, g: Vec4) -> Data:
  Vec4{a0, a1, a2, a3} = f
  Vec4{b0, b1, b2, b3} = g
  B.PAnd<&2, &2, B.PAnd<&2, &2, B.Q.eq(a0, b0), B.Q.eq(a1, b1)>, B.PAnd<&2, &2, B.Q.eq(a2, b2), B.Q.eq(a3, b3)>>

def vec4_eq_eval(+f: Vec4, +g: Vec4, h: Vec4Eq(f, g), +v: V4) -> B.Q.eq(eval_V4(f, v), eval_V4(g, v)):
  match f g h v:
    case Vec4{_, _, _, _} Vec4{_, _, _, _} B.AndIntro{B.AndIntro{h0, _}, _} V0{}: h0
    case Vec4{_, _, _, _} Vec4{_, _, _, _} B.AndIntro{B.AndIntro{_, h1}, _} V1{}: h1
    case Vec4{_, _, _, _} Vec4{_, _, _, _} B.AndIntro{_, B.AndIntro{h2, _}} V2{}: h2
    case Vec4{_, _, _, _} Vec4{_, _, _, _} B.AndIntro{_, B.AndIntro{_, h3}} V3{}: h3

def vec4_eval_scale(+c: B.Q, +f: Vec4, +v: V4) -> B.Q.eq(eval_V4(scale_V4(c, f), v), B.Q.mul(c, eval_V4(f, v))):
  match f v:
    case Vec4{+x0, _, _, _} V0{}: B.Q.eq_refl(B.Q.mul(c, x0))
    case Vec4{_, +x1, _, _} V1{}: B.Q.eq_refl(B.Q.mul(c, x1))
    case Vec4{_, _, +x2, _} V2{}: B.Q.eq_refl(B.Q.mul(c, x2))
    case Vec4{_, _, _, +x3} V3{}: B.Q.eq_refl(B.Q.mul(c, x3))

def lip_K4(f: Vec4) -> B.Q:
  Vec4{+x0, +x1, +x2, +x3} = f
  q_max(
    q_max(q_max(q_abs(B.Q.sub(x0, x1)), q_abs(B.Q.sub(x0, x2))), q_abs(B.Q.sub(x0, x3))),
    q_max(q_max(q_abs(B.Q.sub(x1, x2)), q_abs(B.Q.sub(x1, x3))), q_abs(B.Q.sub(x2, x3))))

def edge_diff_congr(+a: B.Q, +a2: B.Q, +b: B.Q, +b2: B.Q, ha: B.Q.eq(a, a2), hb: B.Q.eq(b, b2)) ->
  B.Q.eq(q_abs(B.Q.sub(a, b)), q_abs(B.Q.sub(a2, b2))):
  q_abs_congr(B.Q.sub(a, b), B.Q.sub(a2, b2), B.Q.sub_congr(a, a2, b, b2, ha, hb))

def edge_diff_scale(+c: B.Q, +a: B.Q, +b: B.Q, hc: B.Q.nonneg(c)) ->
  B.Q.eq(q_abs(B.Q.sub(B.Q.mul(c, a), B.Q.mul(c, b))), B.Q.mul(c, q_abs(B.Q.sub(a, b)))):
  B.Q.eq_trans(q_abs(B.Q.sub(B.Q.mul(c, a), B.Q.mul(c, b))), q_abs(B.Q.mul(c, B.Q.sub(a, b))), B.Q.mul(c, q_abs(B.Q.sub(a, b))),
    q_abs_congr(B.Q.sub(B.Q.mul(c, a), B.Q.mul(c, b)), B.Q.mul(c, B.Q.sub(a, b)),
      B.Q.eq_sym(B.Q.mul(c, B.Q.sub(a, b)), B.Q.sub(B.Q.mul(c, a), B.Q.mul(c, b)), B.Q.mul_sub(c, a, b))),
    q_abs_scale(c, B.Q.sub(a, b), hc))

def k4_lip_congr(+f: Vec4, +g: Vec4, h: Vec4Eq(f, g)) -> B.Q.eq(lip_K4(f), lip_K4(g)):
  match f g h:
    case Vec4{+a0, +a1, +a2, +a3} Vec4{+b0, +b1, +b2, +b3} B.AndIntro{B.AndIntro{+h0, +h1}, B.AndIntro{+h2, +h3}}:
      q_max_congr(
        q_max(q_max(q_abs(B.Q.sub(a0, a1)), q_abs(B.Q.sub(a0, a2))), q_abs(B.Q.sub(a0, a3))),
        q_max(q_max(q_abs(B.Q.sub(b0, b1)), q_abs(B.Q.sub(b0, b2))), q_abs(B.Q.sub(b0, b3))),
        q_max(q_max(q_abs(B.Q.sub(a1, a2)), q_abs(B.Q.sub(a1, a3))), q_abs(B.Q.sub(a2, a3))),
        q_max(q_max(q_abs(B.Q.sub(b1, b2)), q_abs(B.Q.sub(b1, b3))), q_abs(B.Q.sub(b2, b3))),
        q_max_congr(q_max(q_abs(B.Q.sub(a0, a1)), q_abs(B.Q.sub(a0, a2))), q_max(q_abs(B.Q.sub(b0, b1)), q_abs(B.Q.sub(b0, b2))),
          q_abs(B.Q.sub(a0, a3)), q_abs(B.Q.sub(b0, b3)),
          q_max_congr(q_abs(B.Q.sub(a0, a1)), q_abs(B.Q.sub(b0, b1)), q_abs(B.Q.sub(a0, a2)), q_abs(B.Q.sub(b0, b2)),
            edge_diff_congr(a0, b0, a1, b1, h0, h1), edge_diff_congr(a0, b0, a2, b2, h0, h2)),
          edge_diff_congr(a0, b0, a3, b3, h0, h3)),
        q_max_congr(q_max(q_abs(B.Q.sub(a1, a2)), q_abs(B.Q.sub(a1, a3))), q_max(q_abs(B.Q.sub(b1, b2)), q_abs(B.Q.sub(b1, b3))),
          q_abs(B.Q.sub(a2, a3)), q_abs(B.Q.sub(b2, b3)),
          q_max_congr(q_abs(B.Q.sub(a1, a2)), q_abs(B.Q.sub(b1, b2)), q_abs(B.Q.sub(a1, a3)), q_abs(B.Q.sub(b1, b3)),
            edge_diff_congr(a1, b1, a2, b2, h1, h2), edge_diff_congr(a1, b1, a3, b3, h1, h3)),
          edge_diff_congr(a2, b2, a3, b3, h2, h3)))

def k4_lip_nonneg(+f: Vec4) -> B.Q.nonneg(lip_K4(f)):
  match f:
    case Vec4{+x0, +x1, +x2, +x3}:
      +d01 = q_abs(B.Q.sub(x0, x1))
      +d02 = q_abs(B.Q.sub(x0, x2))
      +d03 = q_abs(B.Q.sub(x0, x3))
      +d12 = q_abs(B.Q.sub(x1, x2))
      +d13 = q_abs(B.Q.sub(x1, x3))
      +d23 = q_abs(B.Q.sub(x2, x3))
      B.Q.le_trans(B.Q.zero(), d01, lip_K4(Vec4{x0, x1, x2, x3}), q_abs_nonneg(B.Q.sub(x0, x1)),
        B.Q.le_trans(d01, q_max(d01, d02), lip_K4(Vec4{x0, x1, x2, x3}), q_max_le_l(d01, d02),
          B.Q.le_trans(q_max(d01, d02), q_max(q_max(d01, d02), d03), lip_K4(Vec4{x0, x1, x2, x3}),
            q_max_le_l(q_max(d01, d02), d03), q_max_le_l(q_max(q_max(d01, d02), d03), q_max(q_max(d12, d13), d23)))))

def k4_max3_scale(+c: B.Q, +a1: B.Q, +a2: B.Q, +a3: B.Q, +b1: B.Q, +b2: B.Q, +b3: B.Q, +hc: B.Q.nonneg(c),
  h1: B.Q.eq(a1, B.Q.mul(c, b1)), h2: B.Q.eq(a2, B.Q.mul(c, b2)), h3: B.Q.eq(a3, B.Q.mul(c, b3))) ->
  B.Q.eq(q_max(q_max(a1, a2), a3), B.Q.mul(c, q_max(q_max(b1, b2), b3))):
  +h12 = B.Q.eq_trans(q_max(a1, a2), q_max(B.Q.mul(c, b1), B.Q.mul(c, b2)), B.Q.mul(c, q_max(b1, b2)),
    q_max_congr(a1, B.Q.mul(c, b1), a2, B.Q.mul(c, b2), h1, h2), q_max_scale(c, b1, b2, hc))
  B.Q.eq_trans(q_max(q_max(a1, a2), a3), q_max(B.Q.mul(c, q_max(b1, b2)), B.Q.mul(c, b3)), B.Q.mul(c, q_max(q_max(b1, b2), b3)),
    q_max_congr(q_max(a1, a2), B.Q.mul(c, q_max(b1, b2)), a3, B.Q.mul(c, b3), h12, h3), q_max_scale(c, q_max(b1, b2), b3, hc))

def k4_lip_scale(+c: B.Q, +f: Vec4, +hc: B.Q.nonneg(c)) -> B.Q.eq(lip_K4(scale_V4(c, f)), B.Q.mul(c, lip_K4(f))):
  match f:
    case Vec4{+x0, +x1, +x2, +x3}:
      +hL = k4_max3_scale(c,
        q_abs(B.Q.sub(B.Q.mul(c, x0), B.Q.mul(c, x1))), q_abs(B.Q.sub(B.Q.mul(c, x0), B.Q.mul(c, x2))), q_abs(B.Q.sub(B.Q.mul(c, x0), B.Q.mul(c, x3))),
        q_abs(B.Q.sub(x0, x1)), q_abs(B.Q.sub(x0, x2)), q_abs(B.Q.sub(x0, x3)),
        hc, edge_diff_scale(c, x0, x1, hc), edge_diff_scale(c, x0, x2, hc), edge_diff_scale(c, x0, x3, hc))
      +hR = k4_max3_scale(c,
        q_abs(B.Q.sub(B.Q.mul(c, x1), B.Q.mul(c, x2))), q_abs(B.Q.sub(B.Q.mul(c, x1), B.Q.mul(c, x3))), q_abs(B.Q.sub(B.Q.mul(c, x2), B.Q.mul(c, x3))),
        q_abs(B.Q.sub(x1, x2)), q_abs(B.Q.sub(x1, x3)), q_abs(B.Q.sub(x2, x3)),
        hc, edge_diff_scale(c, x1, x2, hc), edge_diff_scale(c, x1, x3, hc), edge_diff_scale(c, x2, x3, hc))
      +mL = q_max(q_max(q_abs(B.Q.sub(x0, x1)), q_abs(B.Q.sub(x0, x2))), q_abs(B.Q.sub(x0, x3)))
      +mR = q_max(q_max(q_abs(B.Q.sub(x1, x2)), q_abs(B.Q.sub(x1, x3))), q_abs(B.Q.sub(x2, x3)))
      B.Q.eq_trans(lip_K4(scale_V4(c, Vec4{x0, x1, x2, x3})), q_max(B.Q.mul(c, mL), B.Q.mul(c, mR)), B.Q.mul(c, lip_K4(Vec4{x0, x1, x2, x3})),
        q_max_congr(
          q_max(q_max(q_abs(B.Q.sub(B.Q.mul(c, x0), B.Q.mul(c, x1))), q_abs(B.Q.sub(B.Q.mul(c, x0), B.Q.mul(c, x2)))), q_abs(B.Q.sub(B.Q.mul(c, x0), B.Q.mul(c, x3)))),
          B.Q.mul(c, mL),
          q_max(q_max(q_abs(B.Q.sub(B.Q.mul(c, x1), B.Q.mul(c, x2))), q_abs(B.Q.sub(B.Q.mul(c, x1), B.Q.mul(c, x3)))), q_abs(B.Q.sub(B.Q.mul(c, x2), B.Q.mul(c, x3)))),
          B.Q.mul(c, mR), hL, hR),
        q_max_scale(c, mL, mR, hc))

def k4_markov_space() -> MarkovSpace:
  MarkovSpace{V4, Vec4, eval_V4, scale_V4, P_K4, Vec4Eq, vec4_eq_eval, vec4_eval_scale, lip_K4, k4_lip_congr, k4_lip_nonneg, k4_lip_scale}

# Optimal transport coupling between `m_u` and `m_v` on `K_4`:
# mass 1/3 stays at each shared neighbor `w1, w2` (dist 0), mass 1/3 swaps `v -> u` (dist 1):
# total mass 1, `W_1(m_u, m_v) = 1/3`, so exact Ollivier-Ricci curvature `kappa(K_4) = 2/3`!
def k4_coupling(u: V4, v: V4, +w1: V4, +w2: V4) -> List<&2, PlanEntry<V4>>:
  Con{PlanEntry{q_third(), v, u, B.Q.one()},
  Con{PlanEntry{q_third(), w1, w1, B.Q.zero()},
  Con{PlanEntry{q_third(), w2, w2, B.Q.zero()}, Nil{}}}}

def abs_le_flip_one(+a: B.Q, +b: B.Q, +L: B.Q, h: AbsLe(B.Q.sub(a, b), L)) -> AbsLe(B.Q.sub(b, a), B.Q.mul(B.Q.one(), L)):
  match h:
    case B.AndIntro{hlo, hhi}:
      +hneg = R.Ring.q_eq({Con{a, Con{b, Nil{}}} : R.QEnv()}, R.QNeg{R.QSub{R.QV{0}, R.QV{1}}}, R.QSub{R.QV{1}, R.QV{0}}, {==})
      B.AndIntro{
        B.Q.le_rw(B.Q.neg(L), B.Q.neg(B.Q.mul(B.Q.one(), L)), B.Q.neg(B.Q.sub(a, b)), B.Q.sub(b, a),
          B.Q.neg_congr(L, B.Q.mul(B.Q.one(), L), B.Q.eq_sym(B.Q.mul(B.Q.one(), L), L, B.Q.mul_one_l(L))), hneg, B.Q.neg_le_neg(B.Q.sub(a, b), L, hhi)),
        B.Q.le_rw(B.Q.neg(B.Q.sub(a, b)), B.Q.sub(b, a), B.Q.neg(B.Q.neg(L)), B.Q.mul(B.Q.one(), L),
          hneg, B.Q.eq_trans(B.Q.neg(B.Q.neg(L)), L, B.Q.mul(B.Q.one(), L), B.Q.neg_neg(L), B.Q.eq_sym(B.Q.mul(B.Q.one(), L), L, B.Q.mul_one_l(L))),
          B.Q.neg_le_neg(B.Q.neg(L), B.Q.sub(a, b), hlo))}

def abs_le_diag_zero(+x: B.Q, +L: B.Q) -> AbsLe(B.Q.sub(x, x), B.Q.mul(B.Q.zero(), L)):
  +hz = B.Q.add_neg_self(x)
  +hzL = B.Q.mul_zero_l(L)
  B.AndIntro{
    B.Q.le_of_eq(B.Q.neg(B.Q.mul(B.Q.zero(), L)), B.Q.sub(x, x),
      B.Q.eq_trans(B.Q.neg(B.Q.mul(B.Q.zero(), L)), B.Q.zero(), B.Q.sub(x, x),
        B.Q.eq_trans(B.Q.neg(B.Q.mul(B.Q.zero(), L)), B.Q.neg(B.Q.zero()), B.Q.zero(), B.Q.neg_congr(B.Q.mul(B.Q.zero(), L), B.Q.zero(), hzL), {==}),
        B.Q.eq_sym(B.Q.sub(x, x), B.Q.zero(), hz))),
    B.Q.le_of_eq(B.Q.sub(x, x), B.Q.mul(B.Q.zero(), L),
      B.Q.eq_trans(B.Q.sub(x, x), B.Q.zero(), B.Q.mul(B.Q.zero(), L), hz, B.Q.eq_sym(B.Q.mul(B.Q.zero(), L), B.Q.zero(), hzL)))}

def k4_coupling_valid(+f: Vec4, +L: B.Q, +u: V4, +v: V4, +w1: V4, +w2: V4,
  huv: B.Q.le(q_abs(B.Q.sub(eval_V4(f, u), eval_V4(f, v))), L)) -> PlanValid(~V4, ~Vec4, ~eval_V4, f, L, k4_coupling(u, v, w1, w2)):
  +h3 = B.Q.le_of_dec(B.Q.zero(), q_third(), {==})
  B.AndIntro{B.AndIntro{h3, abs_le_flip_one(eval_V4(f, u), eval_V4(f, v), L, abs_le_of_q_abs_le(B.Q.sub(eval_V4(f, u), eval_V4(f, v)), L, huv))},
  B.AndIntro{B.AndIntro{h3, abs_le_diag_zero(eval_V4(f, w1), L)},
  B.AndIntro{B.AndIntro{h3, abs_le_diag_zero(eval_V4(f, w2), L)}, Unit{}}}}

def k4_edge_contract(+f: Vec4, +u: V4, +v: V4, +w1: V4, +w2: V4,
  hdiff: B.Q.eq(B.Q.sub(eval_V4(P_K4(f), u), eval_V4(P_K4(f), v)), plan_diff(~V4, ~Vec4, ~eval_V4, f, k4_coupling(u, v, w1, w2))),
  huv: B.Q.le(q_abs(B.Q.sub(eval_V4(f, u), eval_V4(f, v))), lip_K4(f))) ->
  B.Q.le(q_abs(B.Q.sub(eval_V4(P_K4(f), u), eval_V4(P_K4(f), v))), B.Q.mul(B.Q.sub(B.Q.one(), q_two_thirds()), lip_K4(f))):
  q_abs_le_of_abs_le(B.Q.sub(eval_V4(P_K4(f), u), eval_V4(P_K4(f), v)), B.Q.mul(B.Q.sub(B.Q.one(), q_two_thirds()), lip_K4(f)),
    coupling_to_contraction(~V4, ~Vec4, ~eval_V4, f, lip_K4(f), q_two_thirds(), B.Q.sub(eval_V4(P_K4(f), u), eval_V4(P_K4(f), v)),
      k4_coupling(u, v, w1, w2), k4_lip_nonneg(f), k4_coupling_valid(f, lip_K4(f), u, v, w1, w2, huv),
      {==}, B.Q.le_of_dec(plan_cost(V4, k4_coupling(u, v, w1, w2)), B.Q.sub(B.Q.one(), q_two_thirds()), {==}), hdiff))

def k4_walk_diff_01(+a: B.Q, +b: B.Q, +c: B.Q, +d: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.mul(q_third(), B.Q.add(B.Q.add(b, c), d)), B.Q.mul(q_third(), B.Q.add(B.Q.add(a, c), d))),
    B.Q.add(B.Q.mul(q_third(), B.Q.sub(b, a)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(c, c)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(d, d)), B.Q.zero())))):
  R.Ring.q_eq({Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()},
    R.QSub{R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QV{3}}}, R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{2}}, R.QV{3}}}},
    R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{1}, R.QV{0}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{2}, R.QV{2}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{3}, R.QV{3}}}, R.QC{B.Q.zero()}}}}, {==})

def k4_walk_diff_02(+a: B.Q, +b: B.Q, +c: B.Q, +d: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.mul(q_third(), B.Q.add(B.Q.add(b, c), d)), B.Q.mul(q_third(), B.Q.add(B.Q.add(a, b), d))),
    B.Q.add(B.Q.mul(q_third(), B.Q.sub(c, a)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(b, b)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(d, d)), B.Q.zero())))):
  R.Ring.q_eq({Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()},
    R.QSub{R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QV{3}}}, R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{3}}}},
    R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{2}, R.QV{0}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{1}, R.QV{1}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{3}, R.QV{3}}}, R.QC{B.Q.zero()}}}}, {==})

def k4_walk_diff_03(+a: B.Q, +b: B.Q, +c: B.Q, +d: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.mul(q_third(), B.Q.add(B.Q.add(b, c), d)), B.Q.mul(q_third(), B.Q.add(B.Q.add(a, b), c))),
    B.Q.add(B.Q.mul(q_third(), B.Q.sub(d, a)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(b, b)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(c, c)), B.Q.zero())))):
  R.Ring.q_eq({Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()},
    R.QSub{R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QV{3}}}, R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{2}}}},
    R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{3}, R.QV{0}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{1}, R.QV{1}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{2}, R.QV{2}}}, R.QC{B.Q.zero()}}}}, {==})

def k4_walk_diff_12(+a: B.Q, +b: B.Q, +c: B.Q, +d: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.mul(q_third(), B.Q.add(B.Q.add(a, c), d)), B.Q.mul(q_third(), B.Q.add(B.Q.add(a, b), d))),
    B.Q.add(B.Q.mul(q_third(), B.Q.sub(c, b)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(a, a)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(d, d)), B.Q.zero())))):
  R.Ring.q_eq({Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()},
    R.QSub{R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{2}}, R.QV{3}}}, R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{3}}}},
    R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{2}, R.QV{1}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{0}, R.QV{0}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{3}, R.QV{3}}}, R.QC{B.Q.zero()}}}}, {==})

def k4_walk_diff_13(+a: B.Q, +b: B.Q, +c: B.Q, +d: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.mul(q_third(), B.Q.add(B.Q.add(a, c), d)), B.Q.mul(q_third(), B.Q.add(B.Q.add(a, b), c))),
    B.Q.add(B.Q.mul(q_third(), B.Q.sub(d, b)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(a, a)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(c, c)), B.Q.zero())))):
  R.Ring.q_eq({Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()},
    R.QSub{R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{2}}, R.QV{3}}}, R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{2}}}},
    R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{3}, R.QV{1}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{0}, R.QV{0}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{2}, R.QV{2}}}, R.QC{B.Q.zero()}}}}, {==})

def k4_walk_diff_23(+a: B.Q, +b: B.Q, +c: B.Q, +d: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.mul(q_third(), B.Q.add(B.Q.add(a, b), d)), B.Q.mul(q_third(), B.Q.add(B.Q.add(a, b), c))),
    B.Q.add(B.Q.mul(q_third(), B.Q.sub(d, c)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(a, a)), B.Q.add(B.Q.mul(q_third(), B.Q.sub(b, b)), B.Q.zero())))):
  R.Ring.q_eq({Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()},
    R.QSub{R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{3}}}, R.QMul{R.QC{q_third()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{2}}}},
    R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{3}, R.QV{2}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{0}, R.QV{0}}}, R.QAdd{R.QMul{R.QC{q_third()}, R.QSub{R.QV{1}, R.QV{1}}}, R.QC{B.Q.zero()}}}}, {==})

def k4_contract_vec(+f: Vec4) -> B.Q.le(lip_K4(P_K4(f)), B.Q.mul(B.Q.sub(B.Q.one(), q_two_thirds()), lip_K4(f))):
  match f:
    case Vec4{+x0, +x1, +x2, +x3}:
      +fv = {Vec4{x0, x1, x2, x3} : Vec4}
      +d01 = q_abs(B.Q.sub(x0, x1))
      +d02 = q_abs(B.Q.sub(x0, x2))
      +d03 = q_abs(B.Q.sub(x0, x3))
      +d12 = q_abs(B.Q.sub(x1, x2))
      +d13 = q_abs(B.Q.sub(x1, x3))
      +d23 = q_abs(B.Q.sub(x2, x3))
      +mL = q_max(q_max(d01, d02), d03)
      +mR = q_max(q_max(d12, d13), d23)
      +L = q_max(mL, mR)
      +hL = q_max_le_l(mL, mR)
      +hR = q_max_le_r(mL, mR)
      +h01 = B.Q.le_trans(d01, mL, L, B.Q.le_trans(d01, q_max(d01, d02), mL, q_max_le_l(d01, d02), q_max_le_l(q_max(d01, d02), d03)), hL)
      +h02 = B.Q.le_trans(d02, mL, L, B.Q.le_trans(d02, q_max(d01, d02), mL, q_max_le_r(d01, d02), q_max_le_l(q_max(d01, d02), d03)), hL)
      +h03 = B.Q.le_trans(d03, mL, L, q_max_le_r(q_max(d01, d02), d03), hL)
      +h12 = B.Q.le_trans(d12, mR, L, B.Q.le_trans(d12, q_max(d12, d13), mR, q_max_le_l(d12, d13), q_max_le_l(q_max(d12, d13), d23)), hR)
      +h13 = B.Q.le_trans(d13, mR, L, B.Q.le_trans(d13, q_max(d12, d13), mR, q_max_le_r(d12, d13), q_max_le_l(q_max(d12, d13), d23)), hR)
      +h23 = B.Q.le_trans(d23, mR, L, q_max_le_r(q_max(d12, d13), d23), hR)
      +c01 = k4_edge_contract(fv, V0{}, V1{}, V2{}, V3{}, k4_walk_diff_01(x0, x1, x2, x3), h01)
      +c02 = k4_edge_contract(fv, V0{}, V2{}, V1{}, V3{}, k4_walk_diff_02(x0, x1, x2, x3), h02)
      +c03 = k4_edge_contract(fv, V0{}, V3{}, V1{}, V2{}, k4_walk_diff_03(x0, x1, x2, x3), h03)
      +c12 = k4_edge_contract(fv, V1{}, V2{}, V0{}, V3{}, k4_walk_diff_12(x0, x1, x2, x3), h12)
      +c13 = k4_edge_contract(fv, V1{}, V3{}, V0{}, V2{}, k4_walk_diff_13(x0, x1, x2, x3), h13)
      +c23 = k4_edge_contract(fv, V2{}, V3{}, V0{}, V1{}, k4_walk_diff_23(x0, x1, x2, x3), h23)
      +p0 = eval_V4(P_K4(fv), V0{})
      +p1 = eval_V4(P_K4(fv), V1{})
      +p2 = eval_V4(P_K4(fv), V2{})
      +p3 = eval_V4(P_K4(fv), V3{})
      +Bnd = B.Q.mul(B.Q.sub(B.Q.one(), q_two_thirds()), L)
      q_max_lub(
        q_max(q_max(q_abs(B.Q.sub(p0, p1)), q_abs(B.Q.sub(p0, p2))), q_abs(B.Q.sub(p0, p3))),
        q_max(q_max(q_abs(B.Q.sub(p1, p2)), q_abs(B.Q.sub(p1, p3))), q_abs(B.Q.sub(p2, p3))), Bnd,
        q_max_lub(q_max(q_abs(B.Q.sub(p0, p1)), q_abs(B.Q.sub(p0, p2))), q_abs(B.Q.sub(p0, p3)), Bnd,
          q_max_lub(q_abs(B.Q.sub(p0, p1)), q_abs(B.Q.sub(p0, p2)), Bnd, c01, c02), c03),
        q_max_lub(q_max(q_abs(B.Q.sub(p1, p2)), q_abs(B.Q.sub(p1, p3))), q_abs(B.Q.sub(p2, p3)), Bnd,
          q_max_lub(q_abs(B.Q.sub(p1, p2)), q_abs(B.Q.sub(p1, p3)), Bnd, c12, c13), c23))

# THEOREM 2.4 (`K_4` EXACT OLLIVIER-RICCI CURVATURE `kappa(K_4) = 2/3`):
# Grounded directly in explicit Wasserstein-1 optimal transport couplings!
def k4_ollivier_curvature() -> HasOllivierCurvature<k4_markov_space(), q_two_thirds()>:
  OllivierCurv{B.Q.le_of_dec(q_two_thirds(), B.Q.one(), {==}), k4_contract_vec}

def f_K4_eig() -> Vec4: Vec4{B.Q.one(), B.Q.neg_one(), B.Q.zero(), B.Q.zero()}

def f_K4_eig_spec() -> Vec4Eq(P_K4(f_K4_eig()), scale_V4(B.Q.sub(B.Q.one(), q_four_thirds()), f_K4_eig())):
  B.AndIntro{B.AndIntro{{==}, {==}}, B.AndIntro{{==}, {==}}}

def f_K4_eig_lip_pos() -> B.Q.pos(lip_K4(f_K4_eig())):
  B.Q.lt_of_dec(B.Q.zero(), lip_K4(f_K4_eig()), {==})

# Universal Lichnerowicz bound on `K_4`: EVERY non-constant eigenfunction has `mu >= 2/3`.
def k4_lichnerowicz_universal(+f: Vec4, +mu: B.Q, hlip_pos: B.Q.pos(lip_K4(f)),
  heig: Vec4Eq(P_K4(f), scale_V4(B.Q.sub(B.Q.one(), mu), f))) -> B.Q.le(q_two_thirds(), mu):
  discrete_lichnerowicz_theorem(~k4_markov_space(), f, q_two_thirds(), mu, k4_ollivier_curvature(), hlip_pos, heig)

# Concrete instantiation on `f_K4_eig` (`mu = 4/3`): certifies `2/3 <= 4/3` via Lichnerowicz!
def k4_lichnerowicz_concrete() -> B.Q.le(q_two_thirds(), q_four_thirds()):
  k4_lichnerowicz_universal(f_K4_eig(), q_four_thirds(), f_K4_eig_lip_pos(), f_K4_eig_spec())

# End-to-end `K_4` Curvature -> Lichnerowicz -> Mitosis Stability Bridge:
# For ANY `beta >= 9/2` (`beta * (2/3) >= 3`), `K_4`'s positive Ollivier-Ricci
# curvature `kappa = 2/3` forces `unified <= mitosis` via `positive_curvature_forces_mitosis_prime`!
def k4_curvature_forces_mitosis_prime(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hns_nn: B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
  +hbeta_ge: B.Q.le(Gr.q_nine_halves(), beta),
  hgap: B.Q.le(B.Q.mul(q_four_thirds(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut))) ->
  B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)):
  +hbeta_nn = B.Q.le_trans(B.Q.zero(), Gr.q_nine_halves(), beta, B.Q.le_of_dec(B.Q.zero(), Gr.q_nine_halves(), {==}), hbeta_ge)
  +hct = B.Q.le_rw(B.Q.mul(Gr.q_nine_halves(), q_two_thirds()), B.Q.three(), B.Q.mul(beta, q_two_thirds()), B.Q.mul(beta, q_two_thirds()),
    {==}, B.Q.eq_refl(B.Q.mul(beta, q_two_thirds())),
    B.Q.le_mul_nonneg(Gr.q_nine_halves(), beta, q_two_thirds(), hbeta_ge, B.Q.le_of_dec(B.Q.zero(), q_two_thirds(), {==})))
  positive_curvature_forces_mitosis_prime(~k4_markov_space(), f_K4_eig(), q_two_thirds(), q_four_thirds(),
    vA, vB, wCut, beta, k4_ollivier_curvature(), f_K4_eig_lip_pos(), f_K4_eig_spec(),
    hns_nn, hbeta_nn, hgap, hct)
