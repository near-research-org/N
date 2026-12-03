import Base
import ./rationals.bend as B

# ============================================================================
# Theory of N (`ToN`) - Category Island: Exact Rational Weighted Graph &
# Spatial Cubic Mitosis Engine (`categories/graphs.bend`)
#
# Built directly on `Base` and `categories/rationals.bend` in 100% pure
# constructive Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO
# `@unsafe`, mandatory termination, standalone (no `mitosis`/`shells` deps).
#
# Ports the exact-rational graph & spatial cubic mitosis physics engine:
#   1. Exact binary `Pos` GCD/division & canonical reduced `Q` arithmetic
#   2. `Data`-kinded types (`VolumeMode`, `Edge`, `Graph`, `CutInfo`,
#      `WinCut`, `BridgeMode`, `MitosisTree`)
#   3. Exact `vertex_volumes`, `cut_stats`, `all_cuts` (fixing vertex 0 in A,
#      with isolated-vertex split handling), `birth_threshold`,
#      `winning_cuts`, and `induced_subgraph`
#   4. Preset graph families (`graph_K`, `graph_C`, `graph_P`,
#      `graph_barbell3`, `graph_diamond`, `graph_paw`) and spatial coupling
#      (`couple_graphs`)
#   5. Bounded recursive cubic mitosis (`mitosis_greedy` and
#      `mitosis_branch_sizes` detecting non-confluence across winning cuts)
#   6. Zero-axiom `{==}`-verified sanity theorems (K4 birth = 9/4, P4 at
#      beta = 3/2 winning cuts & non-confluence, uncoupled K2xK2 disconnected)
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Exact Nat Bit Operations & Reduced Rational Arithmetic Helpers
# ----------------------------------------------------------------------------

def nat_half(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      match p:
        case 0n:
          0n
        case 1n+q:
          1n+nat_half(q)

def nat_is_odd(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match p:
        case 0n:
          True{}
        case 1n+q:
          nat_is_odd(q)

def nat_bit(i: Nat, mask: Nat) -> Bool:
  match i:
    case 0n:
      nat_is_odd(mask)
    case 1n+ip:
      nat_bit(ip, nat_half(mask))

def nat_pow2(n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+p:
      Nat.double(nat_pow2(p))

def pos_bits(p: B.Pos) -> Nat:
  match p:
    case B.P1{}:
      1n
    case B.P0{q}:
      1n+pos_bits(q)
    case B.PI{q}:
      1n+pos_bits(q)

def bnat_double(x: B.BNat) -> B.BNat:
  match x:
    case B.BZ{}:
      B.BZ{}
    case B.BP{p}:
      B.BP{B.P0{p}}

def bnat_double_p1(x: B.BNat) -> B.BNat:
  match x:
    case B.BZ{}:
      B.BP{B.P1{}}
    case B.BP{p}:
      B.BP{B.PI{p}}

def pos_divmod_cmp(
  q: B.BNat,
  +r: B.Pos,
  -b: B.Pos,
  w: B.Pos.CmpContWitness<EQ{}, r, b>
) -> B.BNat & B.BNat:
  match w:
    case B.CCLT{_, _}:
      (q, B.BP{r})
    case B.CCEQ{_, _}:
      (B.BNat.succ(q), B.BZ{})
    case B.CCGT{B.ExIntro{k, _}, _}:
      (B.BNat.succ(q), B.BP{k})

def pos_divmod_step(q: B.BNat, r: B.BNat, +b: B.Pos) -> B.BNat & B.BNat:
  match r:
    case B.BZ{}:
      (q, B.BZ{})
    case B.BP{+rp}:
      pos_divmod_cmp(q, rp, b, B.Pos.cmp_cont_witness(rp, b, EQ{}))

def pos_divmod_bit0(qr: B.BNat & B.BNat, +b: B.Pos) -> B.BNat & B.BNat:
  (q, r) = qr
  pos_divmod_step(bnat_double(q), bnat_double(r), b)

def pos_divmod_bit1(qr: B.BNat & B.BNat, +b: B.Pos) -> B.BNat & B.BNat:
  (q, r) = qr
  pos_divmod_step(bnat_double(q), bnat_double_p1(r), b)

def pos_divmod(a: B.Pos, +b: B.Pos) -> B.BNat & B.BNat:
  match a:
    case B.P1{}:
      match b:
        case B.P1{}:
          (B.BP{B.P1{}}, B.BZ{})
        case B.P0{_}:
          (B.BZ{}, B.BP{B.P1{}})
        case B.PI{_}:
          (B.BZ{}, B.BP{B.P1{}})
    case B.P0{a2}:
      pos_divmod_bit0(pos_divmod(a2, b), b)
    case B.PI{a2}:
      pos_divmod_bit1(pos_divmod(a2, b), b)

def bnat_to_pos_or_one(x: B.BNat) -> B.Pos:
  match x:
    case B.BZ{}:
      B.P1{}
    case B.BP{p}:
      p

def pos_div_exact_fin(qr: B.BNat & B.BNat) -> B.Pos:
  (q, _) = qr
  bnat_to_pos_or_one(q)

def pos_div_exact(a: B.Pos, b: B.Pos) -> B.Pos:
  pos_div_exact_fin(pos_divmod(a, b))

type PosGcdState is Data:
  GcdDone{g: B.Pos}
  GcdNext{a: B.Pos, b: B.Pos}

def pos_half_if_even(k: B.Pos) -> B.Pos:
  match k:
    case B.P0{k2}:
      k2
    case B.P1{}:
      B.P1{}
    case B.PI{k2}:
      B.PI{k2}

def pos_odd_step(
  +a: B.Pos,
  +b: B.Pos,
  w: B.Pos.CmpContWitness<EQ{}, a, b>
) -> PosGcdState:
  match w:
    case B.CCEQ{_, _}:
      GcdDone{a}
    case B.CCLT{B.ExIntro{k, _}, _}:
      GcdNext{a, pos_half_if_even(k)}
    case B.CCGT{B.ExIntro{k, _}, _}:
      GcdNext{pos_half_if_even(k), b}

def pos_gcd_go(fuel: Nat, st: PosGcdState) -> B.Pos:
  match fuel st:
    case 0n GcdDone{g}:
      g
    case 0n GcdNext{a, _}:
      a
    case 1n+f GcdDone{g}:
      g
    case 1n+f GcdNext{a, b}:
      match a b:
        case B.P0{a2} B.P0{b2}:
          B.P0{pos_gcd_go(f, GcdNext{a2, b2})}
        case B.P0{a2} B.P1{}:
          pos_gcd_go(f, GcdNext{a2, B.P1{}})
        case B.P0{a2} B.PI{b2}:
          pos_gcd_go(f, GcdNext{a2, B.PI{b2}})
        case B.P1{} B.P0{b2}:
          pos_gcd_go(f, GcdNext{B.P1{}, b2})
        case B.PI{a2} B.P0{b2}:
          pos_gcd_go(f, GcdNext{B.PI{a2}, b2})
        case B.P1{} B.P1{}:
          B.P1{}
        case B.P1{} B.PI{_}:
          B.P1{}
        case B.PI{_} B.P1{}:
          B.P1{}
        case B.PI{a2} B.PI{b2}:
          +pa = {B.PI{a2} : B.Pos}
          +pb = {B.PI{b2} : B.Pos}
          pos_gcd_go(f, pos_odd_step(pa, pb, B.Pos.cmp_cont_witness(pa, pb, EQ{})))

def pos_gcd(+a: B.Pos, +b: B.Pos) -> B.Pos:
  pos_gcd_go(1n+Nat.add(pos_bits(a), pos_bits(b)), GcdNext{a, b})

def q_reduce_norm(q: B.Q) -> B.Q:
  match q:
    case B.Q{B.Z{B.BZ{}, B.BZ{}}, _}:
      B.Q.zero()
    case B.Q{B.Z{B.BP{+p}, B.BZ{}}, +d}:
      +g = pos_gcd(p, d)
      B.Q{B.Z{B.BP{pos_div_exact(p, g)}, B.BZ{}}, pos_div_exact(d, g)}
    case B.Q{B.Z{B.BZ{}, B.BP{+n}}, +d}:
      +g = pos_gcd(n, d)
      B.Q{B.Z{B.BZ{}, B.BP{pos_div_exact(n, g)}}, pos_div_exact(d, g)}
    case B.Q{B.Z{B.BP{p}, B.BP{n}}, d}:
      B.Q{B.Z{B.BP{p}, B.BP{n}}, d}

def q_reduce(q: B.Q) -> B.Q:
  q_reduce_norm(B.Q.norm(q))

def q_of_nat(n: Nat) -> B.Q:
  match n:
    case 0n:
      B.Q.zero()
    case 1n+p:
      B.Q.of_pos(B.Pos.of_nat_succ(p))

def q_add_same_or_diff(same: Bool, +an: B.Z, +ad: B.Pos, +bn: B.Z, +bd: B.Pos) -> B.Q:
  match same:
    case True{}:
      B.Q.norm(B.Q{B.Z.add(an, bn), ad})
    case False{}:
      q_reduce(B.Q.add(B.Q{an, ad}, B.Q{bn, bd}))

def q_add_nz(az: Bool, bz: Bool, +a: B.Q, +b: B.Q) -> B.Q:
  match az bz:
    case True{} _:
      B.Q.norm(b)
    case False{} True{}:
      B.Q.norm(a)
    case False{} False{}:
      B.Q{an, ad} = a
      B.Q{bn, bd} = b
      q_add_same_or_diff(B.Pos.is_eq(ad, bd), an, ad, bn, bd)

def q_add(+a: B.Q, +b: B.Q) -> B.Q:
  q_add_nz(B.Q.is_zero(a), B.Q.is_zero(b), a, b)

def q_sub(+a: B.Q, +b: B.Q) -> B.Q:
  q_add(a, B.Q.neg(b))

def q_mul(+a: B.Q, +b: B.Q) -> B.Q:
  B.Q.norm(B.Q.mul(a, b))

def q_inv_norm(q: B.Q) -> Maybe<&2, B.Q>:
  match q:
    case B.Q{B.Z{B.BZ{}, B.BZ{}}, _}:
      None{}
    case B.Q{B.Z{B.BP{p}, B.BZ{}}, d}:
      Some{B.Q{B.Z.of_pos(d), p}}
    case B.Q{B.Z{B.BZ{}, B.BP{n}}, d}:
      Some{B.Q{B.Z{B.BZ{}, B.BP{d}}, n}}
    case B.Q{B.Z{B.BP{_}, B.BP{_}}, _}:
      None{}

def q_div_with(+a: B.Q, inv: Maybe<&2, B.Q>) -> Maybe<&2, B.Q>:
  match inv:
    case None{}:
      None{}
    case Some{bInv}:
      Some{q_reduce(B.Q.mul(a, bInv))}

def q_div(+a: B.Q, +b: B.Q) -> Maybe<&2, B.Q>:
  q_div_with(a, q_inv_norm(B.Q.norm(b)))

def q_lt(+a: B.Q, +b: B.Q) -> Bool:
  Bool.not(B.Q.dec_le(b, a))

def q_gt(+a: B.Q, +b: B.Q) -> Bool:
  Bool.not(B.Q.dec_le(a, b))

def q_is_pos(+a: B.Q) -> Bool:
  Bool.not(B.Q.dec_le(a, B.Q.zero()))

def q_eq_bool(+a: B.Q, +b: B.Q) -> Bool:
  B.Q{B.Z{ap, an}, ad} = a
  B.Q{B.Z{bp, bn}, bd} = b
  B.BNat.is_eq(
    B.BNat.add(B.BNat.mul(ap, B.BP{bd}), B.BNat.mul(bn, B.BP{ad})),
    B.BNat.add(B.BNat.mul(bp, B.BP{ad}), B.BNat.mul(an, B.BP{bd})))

# Handy exact rational constants
def q_three_halves() -> B.Q: B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.two()}
def q_five_halves() -> B.Q: B.Q{B.Z.of_pos(B.Pos.five()), B.Pos.two()}
def q_nine_halves() -> B.Q: B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.two()}
def q_fifteen_halves() -> B.Q: B.Q{B.Z.of_pos(B.Pos.fifteen()), B.Pos.two()}
def q_twentyone_halves() -> B.Q: B.Q{B.Z.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.seven())), B.Pos.two()}
def q_three_fourths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.four()}
def q_nine_fourths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.four()}

# ----------------------------------------------------------------------------
# 2. Core Data Types (All `Data`-kinded)
# ----------------------------------------------------------------------------

type VolumeMode is Data:
  VolDegree{}
  VolUnit{}

type Edge is Data:
  Edge{u: Nat, v: Nat, w: B.Q}

type Graph is Data:
  Graph{name: String, n: Nat, edges: List<&2, Edge>, mode: VolumeMode}

type CutInfo is Data:
  CutInfo{mask: Nat, vA: B.Q, vB: B.Q, wCut: B.Q, betaCrit: Maybe<&2, B.Q>}

type WinCut is Data:
  WinCut{mask: Nat, vA: B.Q, vB: B.Q, wCut: B.Q, gain: B.Q}

type BridgeMode is Data:
  BridgeMatching{}
  BridgeSingle{}
  BridgeAll{}

# Note: `MitLeaf` avoids collision with `Base.Map`'s `MLeaf` constructor.
type MitosisTree is Data:
  MitLeaf{n: Nat, edges: Nat}
  MSplit{vA: B.Q, vB: B.Q, wCut: B.Q, gain: B.Q, left: MitosisTree, right: MitosisTree}

def graph_name(g: Graph) -> String:
  Graph{name, _, _, _} = g
  name

def graph_n(g: Graph) -> Nat:
  Graph{_, n, _, _} = g
  n

def graph_edges(g: Graph) -> List<&2, Edge>:
  Graph{_, _, edges, _} = g
  edges

def graph_mode(g: Graph) -> VolumeMode:
  Graph{_, _, _, mode} = g
  mode

def graph_leaf(g: Graph) -> MitosisTree:
  Graph{_, n, edges, _} = g
  MitLeaf{n, List.length(&2, Edge, edges)}

# ----------------------------------------------------------------------------
# 3. Exact Vertex Volumes, Cut Statistics, Bipartition Search & Thresholds
# ----------------------------------------------------------------------------

def list_add_at(xs: List<&2, B.Q>, idx: Nat, w: B.Q) -> List<&2, B.Q>:
  match xs idx:
    case Nil{} _:
      Nil{}
    case Con{x, rest} 0n:
      Con{q_add(x, w), rest}
    case Con{x, rest} 1n+p:
      Con{x, list_add_at(rest, p, w)}

def accum_degrees(edges: List<&2, Edge>, vols: List<&2, B.Q>) -> List<&2, B.Q>:
  match edges:
    case Nil{}:
      vols
    case Con{Edge{u, v, +w}, rest}:
      accum_degrees(rest, list_add_at(list_add_at(vols, u, w), v, w))

def vertex_volumes_of(n: Nat, edges: List<&2, Edge>, mode: VolumeMode) -> List<&2, B.Q>:
  match mode:
    case VolUnit{}:
      List.replicate(B.Q, n, B.Q.one())
    case VolDegree{}:
      accum_degrees(edges, List.replicate(B.Q, n, B.Q.zero()))

def vertex_volumes(g: Graph) -> List<&2, B.Q>:
  match g:
    case Graph{_, n, edges, mode}:
      vertex_volumes_of(n, edges, mode)

def add_to_side(inA: Bool, v: B.Q, acc: B.Q & B.Q) -> B.Q & B.Q:
  match inA:
    case True{}:
      (vA, vB) = acc
      (q_add(vA, v), vB)
    case False{}:
      (vA, vB) = acc
      (vA, q_add(vB, v))

def cut_vols_go(vols: List<&2, B.Q>, +mask: Nat, acc: B.Q & B.Q) -> B.Q & B.Q:
  match vols:
    case Nil{}:
      acc
    case Con{v, rest}:
      cut_vols_go(rest, nat_half(mask), add_to_side(nat_is_odd(mask), v, acc))

def add_if_crossing(inU: Bool, inV: Bool, acc: B.Q, w: B.Q) -> B.Q:
  match inU inV:
    case False{} True{}:
      q_add(acc, w)
    case True{} False{}:
      q_add(acc, w)
    case _ _:
      acc

def cut_weight_go(edges: List<&2, Edge>, +mask: Nat, acc: B.Q) -> B.Q:
  match edges:
    case Nil{}:
      acc
    case Con{Edge{u, v, w}, rest}:
      cut_weight_go(rest, mask, add_if_crossing(nat_bit(u, mask), nat_bit(v, mask), acc, w))

def cut_stats_pack(vb: B.Q & B.Q, wCut: B.Q) -> B.Q & B.Q & B.Q:
  (vA, vB) = vb
  (vA, vB, wCut)

def cut_stats_with_vols(
  vols: List<&2, B.Q>,
  edges: List<&2, Edge>,
  +mask: Nat
) -> B.Q & B.Q & B.Q:
  cut_stats_pack(
    cut_vols_go(vols, mask, (B.Q.zero(), B.Q.zero())),
    cut_weight_go(edges, mask, B.Q.zero()))

def cut_stats(g: Graph, +mask: Nat) -> B.Q & B.Q & B.Q:
  match g:
    case Graph{_, n, +edges, mode}:
      vols = vertex_volumes_of(n, edges, mode)
      cut_stats_with_vols(vols, edges, mask)

def find_zero_vol_step(isZero: Bool, idx: Nat, rec: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match isZero:
    case True{}:
      Some{idx}
    case False{}:
      rec

def find_zero_vol(vols: List<&2, B.Q>, +idx: Nat) -> Maybe<&2, Nat>:
  match vols:
    case Nil{}:
      None{}
    case Con{v, rest}:
      find_zero_vol_step(B.Q.is_zero(v), idx, find_zero_vol(rest, 1n+idx))

def cut_beta_crit(+vA: B.Q, +vB: B.Q, +wCut: B.Q, wIsZero: Bool) -> Maybe<&2, B.Q>:
  match wIsZero:
    case True{}:
      None{}
    case False{}:
      q_div(q_mul(B.Q.three(), q_mul(vA, vB)), q_mul(q_add(vA, vB), wCut))

def cons_cut_if_nonempty(
  zeroSide: Bool,
  mask: Nat,
  +vA: B.Q,
  +vB: B.Q,
  +wCut: B.Q,
  acc: List<&2, CutInfo>
) -> List<&2, CutInfo>:
  match zeroSide:
    case True{}:
      acc
    case False{}:
      bc = cut_beta_crit(vA, vB, wCut, B.Q.is_zero(wCut))
      Con{CutInfo{mask, vA, vB, wCut, bc}, acc}

def all_cuts_add_q(
  mask: Nat,
  +vA: B.Q,
  +vB: B.Q,
  +wCut: B.Q,
  acc: List<&2, CutInfo>
) -> List<&2, CutInfo>:
  zeroSide = Bool.or(B.Q.is_zero(vA), B.Q.is_zero(vB))
  cons_cut_if_nonempty(zeroSide, mask, vA, vB, wCut, acc)

def all_cuts_add(
  mask: Nat,
  stats: B.Q & B.Q & B.Q,
  acc: List<&2, CutInfo>
) -> List<&2, CutInfo>:
  (vA, vB, wCut) = stats
  all_cuts_add_q(mask, vA, vB, wCut, acc)

def all_cuts_loop(
  +rem: Nat,
  +vols: List<&2, B.Q>,
  +edges: List<&2, Edge>,
  acc: List<&2, CutInfo>
) -> List<&2, CutInfo>:
  match rem:
    case 0n:
      acc
    case 1n+r:
      +mask = {1n+Nat.double(r) : Nat}
      all_cuts_loop(r, vols, edges,
        all_cuts_add(mask, cut_stats_with_vols(vols, edges, mask), acc))

def all_cuts_with_vols(
  +n: Nat,
  +vols: List<&2, B.Q>,
  edges: List<&2, Edge>,
  zeroIdx: Maybe<&2, Nat>
) -> List<&2, CutInfo>:
  match zeroIdx:
    case Some{i}:
      # Isolated vertex trivially splits off with wCut = 0 (betaCrit = +inf)
      Con{CutInfo{nat_pow2(i), B.Q.one(), q_of_nat(Nat.sub(n, 1n)), B.Q.zero(), None{}}, Nil{}}
    case None{}:
      count = Nat.sub(nat_pow2(Nat.sub(n, 1n)), 1n)
      all_cuts_loop(count, vols, edges, Nil{})

def all_cuts(g: Graph) -> List<&2, CutInfo>:
  match g:
    case Graph{_, n, +edges, mode}:
      match n:
        case 0n:
          Nil{}
        case 1n+p:
          match p:
            case 0n:
              Nil{}
            case 1n+q:
              +nn = {2n+q : Nat}
              +vols = vertex_volumes_of(nn, edges, mode)
              all_cuts_with_vols(nn, vols, edges, find_zero_vol(vols, 0n))

def pick_max_cut_step(
  better: Bool,
  b: B.Q,
  c: CutInfo,
  bestBeta: B.Q,
  bestCut: CutInfo
) -> B.Q & CutInfo:
  match better:
    case True{}:
      (b, c)
    case False{}:
      (bestBeta, bestCut)

def pick_max_cut_q(+b: B.Q, c: CutInfo, +bestBeta: B.Q, bestCut: CutInfo) -> B.Q & CutInfo:
  pick_max_cut_step(q_gt(b, bestBeta), b, c, bestBeta, bestCut)

def pick_max_cut(+b: B.Q, c: CutInfo, best: B.Q & CutInfo) -> B.Q & CutInfo:
  (bestBeta, bestCut) = best
  pick_max_cut_q(b, c, bestBeta, bestCut)

def birth_threshold_go(
  cuts: List<&2, CutInfo>,
  best: B.Q & CutInfo
) -> Maybe<&2, B.Q> & Maybe<&2, CutInfo>:
  match cuts:
    case Nil{}:
      (bestBeta, bestCut) = best
      (Some{bestBeta}, Some{bestCut})
    case Con{CutInfo{mask, vA, vB, wCut, bc}, rest}:
      match bc:
        case None{}:
          (None{}, Some{CutInfo{mask, vA, vB, wCut, None{}}})
        case Some{+b}:
          birth_threshold_go(rest, pick_max_cut(b, CutInfo{mask, vA, vB, wCut, Some{b}}, best))

def birth_threshold_from_cuts(cuts: List<&2, CutInfo>) -> Maybe<&2, B.Q> & Maybe<&2, CutInfo>:
  match cuts:
    case Nil{}:
      (Some{B.Q.zero()}, None{})
    case Con{CutInfo{mask, vA, vB, wCut, bc}, rest}:
      match bc:
        case None{}:
          (None{}, Some{CutInfo{mask, vA, vB, wCut, None{}}})
        case Some{+b}:
          birth_threshold_go(rest, (b, CutInfo{mask, vA, vB, wCut, Some{b}}))

def birth_threshold(g: Graph) -> Maybe<&2, B.Q> & Maybe<&2, CutInfo>:
  birth_threshold_from_cuts(all_cuts(g))

def birth_beta(g: Graph) -> Maybe<&2, B.Q>:
  Pair.fst(Maybe<&2, B.Q>, Maybe<&2, CutInfo>, birth_threshold(g))

# ----------------------------------------------------------------------------
# 4. Winning Cuts & Induced Subgraphs
# ----------------------------------------------------------------------------

# Exact cubic mitosis gain:
#   unified - mitosis = (vA + vB) * (3 * vA * vB - beta * (vA + vB) * wCut)
def cut_gain(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q) -> B.Q:
  +v = q_add(vA, vB)
  +lhs = q_mul(B.Q.three(), q_mul(vA, vB))
  +rhs = q_mul(beta, q_mul(v, wCut))
  q_reduce(q_mul(v, q_sub(lhs, rhs)))

def wincut_le_tie(gtAB: Bool, gtBA: Bool, ma: Nat, mb: Nat) -> Bool:
  match gtAB gtBA:
    case True{} _:
      True{}
    case False{} True{}:
      False{}
    case False{} False{}:
      Nat.is_le(ma, mb)

# Sort descending by gain, tie-breaking ascending by mask
def wincut_le(a: WinCut, b: WinCut) -> Bool:
  match a b:
    case WinCut{ma, _, _, _, +ga} WinCut{mb, _, _, _, +gb}:
      wincut_le_tie(q_gt(ga, gb), q_gt(gb, ga), ma, mb)

def cons_win_if_pos(
  pos: Bool,
  mask: Nat,
  vA: B.Q,
  vB: B.Q,
  wCut: B.Q,
  gain: B.Q,
  rest: List<&2, WinCut>
) -> List<&2, WinCut>:
  match pos:
    case True{}:
      Con{WinCut{mask, vA, vB, wCut, gain}, rest}
    case False{}:
      rest

def collect_winning_cuts(cuts: List<&2, CutInfo>, +beta: B.Q) -> List<&2, WinCut>:
  match cuts:
    case Nil{}:
      Nil{}
    case Con{CutInfo{mask, +vA, +vB, +wCut, _}, rest}:
      +gain = cut_gain(vA, vB, wCut, beta)
      cons_win_if_pos(q_is_pos(gain), mask, vA, vB, wCut, gain, collect_winning_cuts(rest, beta))

def winning_cuts(g: Graph, +beta: B.Q) -> List<&2, WinCut>:
  List.sort(~WinCut, ~wincut_le, collect_winning_cuts(all_cuts(g), beta))

def index_of_nat_step(hit: Bool, idx: Nat, rec: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match hit:
    case True{}:
      Some{idx}
    case False{}:
      rec

def index_of_nat(xs: List<&2, Nat>, +target: Nat, +idx: Nat) -> Maybe<&2, Nat>:
  match xs:
    case Nil{}:
      None{}
    case Con{h, t}:
      index_of_nat_step(Nat.is_eq(h, target), idx, index_of_nat(t, target, 1n+idx))

def ordered_edge_step(le: Bool, a: Nat, b: Nat, w: B.Q) -> Edge:
  match le:
    case True{}:
      Edge{a, b, w}
    case False{}:
      Edge{b, a, w}

def ordered_edge(+a: Nat, +b: Nat, w: B.Q) -> Edge:
  ordered_edge_step(Nat.is_le(a, b), a, b, w)

def maybe_cons_edge(
  mu: Maybe<&2, Nat>,
  mv: Maybe<&2, Nat>,
  w: B.Q,
  tail: List<&2, Edge>
) -> List<&2, Edge>:
  match mu mv:
    case Some{a} Some{b}:
      Con{ordered_edge(a, b, w), tail}
    case _ _:
      tail

def filter_induced_edges(edges: List<&2, Edge>, +verts: List<&2, Nat>) -> List<&2, Edge>:
  match edges:
    case Nil{}:
      Nil{}
    case Con{Edge{u, v, w}, rest}:
      maybe_cons_edge(
        index_of_nat(verts, u, 0n),
        index_of_nat(verts, v, 0n),
        w,
        filter_induced_edges(rest, verts))

def induced_subgraph(g: Graph, +verts: List<&2, Nat>) -> Graph:
  match g:
    case Graph{name, _, edges, mode}:
      Graph{name, List.length(&2, Nat, verts), filter_induced_edges(edges, verts), mode}

def cons_if_eq_bool(want: Bool, got: Bool, idx: Nat, rest: List<&2, Nat>) -> List<&2, Nat>:
  match want got:
    case True{} True{}:
      Con{idx, rest}
    case False{} False{}:
      Con{idx, rest}
    case _ _:
      rest

def mask_verts_side_go(rem: Nat, +wantA: Bool, +idx: Nat, +mask: Nat) -> List<&2, Nat>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      cons_if_eq_bool(wantA, nat_is_odd(mask), idx, mask_verts_side_go(r, wantA, 1n+idx, nat_half(mask)))

def mask_verts_A(n: Nat, mask: Nat) -> List<&2, Nat>:
  mask_verts_side_go(n, True{}, 0n, mask)

def mask_verts_B(n: Nat, mask: Nat) -> List<&2, Nat>:
  mask_verts_side_go(n, False{}, 0n, mask)

# ----------------------------------------------------------------------------
# 5. Preset Graph Families & Spatial Graph Coupling
# ----------------------------------------------------------------------------

def complete_edges_from(rem: Nat, +i: Nat, +j: Nat) -> List<&2, Edge>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      Con{Edge{i, j, B.Q.one()}, complete_edges_from(r, i, 1n+j)}

def complete_edges_go(+rem: Nat, +i: Nat) -> List<&2, Edge>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      List.append(&2, Edge, complete_edges_from(r, i, 1n+i), complete_edges_go(r, 1n+i))

def graph_K(+n: Nat, mode: VolumeMode) -> Graph:
  Graph{"K" ++ Nat.show(n), n, complete_edges_go(n, 0n), mode}

def path_edges_go(rem: Nat, +i: Nat) -> List<&2, Edge>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      Con{Edge{i, 1n+i, B.Q.one()}, path_edges_go(r, 1n+i)}

def path_edges(n: Nat) -> List<&2, Edge>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      path_edges_go(p, 0n)

def graph_P(+n: Nat, mode: VolumeMode) -> Graph:
  Graph{"P" ++ Nat.show(n), n, path_edges(n), mode}

def cycle_edges(+n: Nat) -> List<&2, Edge>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      match p:
        case 0n:
          Nil{}
        case 1n+q:
          match q:
            case 0n:
              Con{Edge{0n, 1n, B.Q.one()}, Nil{}}
            case 1n+r:
              +nn = {3n+r : Nat}
              List.append(&2, Edge, path_edges(nn), Con{Edge{0n, 2n+r, B.Q.one()}, Nil{}})

def graph_C(+n: Nat, mode: VolumeMode) -> Graph:
  Graph{"C" ++ Nat.show(n), n, cycle_edges(n), mode}

def unit_edge(u: Nat, v: Nat) -> Edge:
  Edge{u, v, B.Q.one()}

def graph_barbell3(mode: VolumeMode) -> Graph:
  edges = {Con{unit_edge(0n, 1n), Con{unit_edge(1n, 2n), Con{unit_edge(0n, 2n),
           Con{unit_edge(3n, 4n), Con{unit_edge(4n, 5n), Con{unit_edge(3n, 5n),
           Con{unit_edge(2n, 3n), Nil{}}}}}}}} : List<&2, Edge>}
  Graph{"barbell3", 6n, edges, mode}

def graph_diamond(mode: VolumeMode) -> Graph:
  edges = {Con{unit_edge(0n, 1n), Con{unit_edge(0n, 2n), Con{unit_edge(0n, 3n),
           Con{unit_edge(1n, 2n), Con{unit_edge(2n, 3n), Nil{}}}}}} : List<&2, Edge>}
  Graph{"diamond", 4n, edges, mode}

def graph_paw(mode: VolumeMode) -> Graph:
  edges = {Con{unit_edge(0n, 1n), Con{unit_edge(1n, 2n),
           Con{unit_edge(0n, 2n), Con{unit_edge(2n, 3n), Nil{}}}}} : List<&2, Edge>}
  Graph{"paw", 4n, edges, mode}

def shift_edges(edges: List<&2, Edge>, +off: Nat) -> List<&2, Edge>:
  match edges:
    case Nil{}:
      Nil{}
    case Con{Edge{u, v, w}, rest}:
      Con{Edge{Nat.add(u, off), Nat.add(v, off), w}, shift_edges(rest, off)}

def bridge_edges_single(n1: Nat, n2: Nat, off: Nat, w: B.Q) -> List<&2, Edge>:
  match n1 n2:
    case 0n _:
      Nil{}
    case _ 0n:
      Nil{}
    case 1n+_ 1n+_:
      Con{Edge{0n, off, w}, Nil{}}

def bridge_edges_matching(rem: Nat, +i: Nat, +off: Nat, +w: B.Q) -> List<&2, Edge>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      Con{Edge{i, Nat.add(off, i), w}, bridge_edges_matching(r, 1n+i, off, w)}

def bridge_edges_all_row(rem2: Nat, +i: Nat, +j: Nat, +off: Nat, +w: B.Q) -> List<&2, Edge>:
  match rem2:
    case 0n:
      Nil{}
    case 1n+r:
      Con{Edge{i, Nat.add(off, j), w}, bridge_edges_all_row(r, i, 1n+j, off, w)}

def bridge_edges_all(rem1: Nat, +i: Nat, +n2: Nat, +off: Nat, +w: B.Q) -> List<&2, Edge>:
  match rem1:
    case 0n:
      Nil{}
    case 1n+r:
      List.append(&2, Edge,
        bridge_edges_all_row(n2, i, 0n, off, w),
        bridge_edges_all(r, 1n+i, n2, off, w))

def build_bridges(
  pos: Bool,
  +n1: Nat,
  +n2: Nat,
  +w: B.Q,
  bmode: BridgeMode
) -> List<&2, Edge>:
  match pos:
    case False{}:
      Nil{}
    case True{}:
      match bmode:
        case BridgeSingle{}:
          bridge_edges_single(n1, n2, n1, w)
        case BridgeMatching{}:
          bridge_edges_matching(Nat.min(n1, n2), 0n, n1, w)
        case BridgeAll{}:
          bridge_edges_all(n1, 0n, n2, n1, w)

def bridge_mode_label(bmode: BridgeMode) -> String:
  match bmode:
    case BridgeMatching{}:
      "matching"
    case BridgeSingle{}:
      "single"
    case BridgeAll{}:
      "all"

def couple_graphs(g1: Graph, g2: Graph, +weight: B.Q, +bmode: BridgeMode) -> Graph:
  match g1 g2:
    case Graph{name1, +n1, edges1, mode1} Graph{name2, +n2, edges2, _}:
      bridges = build_bridges(q_is_pos(weight), n1, n2, weight, bmode)
      allEdges = List.append(&2, Edge, edges1, List.append(&2, Edge, shift_edges(edges2, n1), bridges))
      Graph{name1 ++ "_x_" ++ bridge_mode_label(bmode) ++ "_" ++ name2, Nat.add(n1, n2), allEdges, mode1}

# ----------------------------------------------------------------------------
# 6. Bounded Recursive Cubic Mitosis (Greedy & All-Branches Non-Confluence)
# ----------------------------------------------------------------------------

def mitosis_greedy.go(
  +fuel: Nat,
  +g: Graph,
  +beta: B.Q,
  wins: List<&2, WinCut>
) -> MitosisTree:
  match fuel wins:
    case 0n _:
      graph_leaf(g)
    case 1n+f Nil{}:
      graph_leaf(g)
    case 1n+f Con{WinCut{+mask, vA, vB, wCut, gain}, _}:
      +n = graph_n(g)
      +gA = induced_subgraph(g, mask_verts_A(n, mask))
      +gB = induced_subgraph(g, mask_verts_B(n, mask))
      left = mitosis_greedy.go(f, gA, beta, winning_cuts(gA, beta))
      right = mitosis_greedy.go(f, gB, beta, winning_cuts(gB, beta))
      MSplit{vA, vB, wCut, gain, left, right}

def mitosis_greedy(fuel: Nat, +g: Graph, +beta: B.Q) -> MitosisTree:
  match fuel:
    case 0n:
      graph_leaf(g)
    case 1n+f:
      mitosis_greedy.go(1n+f, g, beta, winning_cuts(g, beta))

# Sorted Nat-list multiset & deduplicated sorted set-of-multisets helpers

def insert_nat_step(
  le: Bool,
  x: Nat,
  y: Nat,
  yt: List<&2, Nat>,
  rec: List<&2, Nat>
) -> List<&2, Nat>:
  match le:
    case True{}:
      Con{x, Con{y, yt}}
    case False{}:
      Con{y, rec}

def insert_nat(+x: Nat, ys: List<&2, Nat>) -> List<&2, Nat>:
  match ys:
    case Nil{}:
      Con{x, Nil{}}
    case Con{+y, +yt}:
      insert_nat_step(Nat.is_le(x, y), x, y, yt, insert_nat(x, yt))

def merge_sorted_nats(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      ys
    case Con{x, xt}:
      merge_sorted_nats(xt, insert_nat(x, ys))

def nat_list_cmp_step(c: Cmp, rec: Cmp) -> Cmp:
  match c:
    case LT{}:
      LT{}
    case GT{}:
      GT{}
    case EQ{}:
      rec

def nat_list_cmp(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Cmp:
  match xs ys:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{_, _}:
      LT{}
    case Con{_, _} Nil{}:
      GT{}
    case Con{x, xt} Con{y, yt}:
      nat_list_cmp_step(Nat.cmp(x, y), nat_list_cmp(xt, yt))

def insert_multiset_step(
  c: Cmp,
  x: List<&2, Nat>,
  y: List<&2, Nat>,
  yt: List<&2, List<&2, Nat>>,
  rec: List<&2, List<&2, Nat>>
) -> List<&2, List<&2, Nat>>:
  match c:
    case LT{}:
      Con{x, Con{y, yt}}
    case EQ{}:
      Con{y, yt}
    case GT{}:
      Con{y, rec}

def insert_multiset(+x: List<&2, Nat>, ys: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match ys:
    case Nil{}:
      Con{x, Nil{}}
    case Con{+y, +yt}:
      insert_multiset_step(nat_list_cmp(x, y), x, y, yt, insert_multiset(x, yt))

def union_size_sets(
  xs: List<&2, List<&2, Nat>>,
  ys: List<&2, List<&2, Nat>>
) -> List<&2, List<&2, Nat>>:
  match xs:
    case Nil{}:
      ys
    case Con{x, xt}:
      union_size_sets(xt, insert_multiset(x, ys))

def combine_one_with_set(
  +a: List<&2, Nat>,
  bs: List<&2, List<&2, Nat>>,
  acc: List<&2, List<&2, Nat>>
) -> List<&2, List<&2, Nat>>:
  match bs:
    case Nil{}:
      acc
    case Con{b, bt}:
      combine_one_with_set(a, bt, insert_multiset(merge_sorted_nats(a, b), acc))

def combine_size_sets_go(
  as: List<&2, List<&2, Nat>>,
  +bs: List<&2, List<&2, Nat>>,
  acc: List<&2, List<&2, Nat>>
) -> List<&2, List<&2, Nat>>:
  match as:
    case Nil{}:
      acc
    case Con{a, at}:
      combine_size_sets_go(at, bs, combine_one_with_set(a, bs, acc))

def combine_size_sets(
  as: List<&2, List<&2, Nat>>,
  bs: List<&2, List<&2, Nat>>
) -> List<&2, List<&2, Nat>>:
  combine_size_sets_go(as, bs, Nil{})

def leaf_if_empty(n: Nat, xs: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match xs:
    case Nil{}:
      Con{Con{n, Nil{}}, Nil{}}
    case Con{h, t}:
      Con{h, t}

def mitosis_branches.go(
  +fuel: Nat,
  wins: List<&2, WinCut>,
  +g: Graph,
  +beta: B.Q
) -> List<&2, List<&2, Nat>>:
  match fuel wins:
    case 0n _:
      Con{Con{graph_n(g), Nil{}}, Nil{}}
    case 1n+f Nil{}:
      Nil{}
    case 1n+f Con{WinCut{+mask, _, _, _, _}, rest}:
      +n = graph_n(g)
      +gA = induced_subgraph(g, mask_verts_A(n, mask))
      +gB = induced_subgraph(g, mask_verts_B(n, mask))
      resA = leaf_if_empty(graph_n(gA), mitosis_branches.go(f, winning_cuts(gA, beta), gA, beta))
      resB = leaf_if_empty(graph_n(gB), mitosis_branches.go(f, winning_cuts(gB, beta), gB, beta))
      here = combine_size_sets(resA, resB)
      more = mitosis_branches.go(fuel, rest, g, beta)
      union_size_sets(here, more)

# Returns the canonical sorted, deduplicated list of sorted leaf-size multisets
# reachable across all winning cut branches up to recursion depth `fuel`.
# Length > 1 witnesses NON-CONFLUENT spatial prime factorization at scale `beta`!
def mitosis_branch_sizes(fuel: Nat, +g: Graph, +beta: B.Q) -> List<&2, List<&2, Nat>>:
  match fuel:
    case 0n:
      Con{Con{graph_n(g), Nil{}}, Nil{}}
    case 1n+f:
      leaf_if_empty(graph_n(g), mitosis_branches.go(1n+f, winning_cuts(g, beta), g, beta))

# ----------------------------------------------------------------------------
# 7. Zero-Axiom Kernel-Verified Sanity Theorems (Checked by `{==}`)
# ----------------------------------------------------------------------------

# SANITY 1: Complete tetrahedron K4 in degree mode has exact birth threshold 9/4.
def thm_K4_degree_birth_threshold() ->
  {birth_beta(graph_K(4n, VolDegree{})) == Some{q_nine_fourths()} : Maybe<&2, B.Q>}:
  {==}

# SANITY 2: Complete tetrahedron K4 in unit mode has exact birth threshold 3/4.
def thm_K4_unit_birth_threshold() ->
  {birth_beta(graph_K(4n, VolUnit{})) == Some{q_three_fourths()} : Maybe<&2, B.Q>}:
  {==}

# SANITY 3: Cycle C4, diamond, paw, and barbell3 exact degree-mode birth thresholds.
def thm_C4_degree_birth_threshold() ->
  {birth_beta(graph_C(4n, VolDegree{})) == Some{B.Q.three()} : Maybe<&2, B.Q>}:
  {==}

def thm_diamond_degree_birth_threshold() ->
  {birth_beta(graph_diamond(VolDegree{})) == Some{q_five_halves()} : Maybe<&2, B.Q>}:
  {==}

def thm_paw_degree_birth_threshold() ->
  {birth_beta(graph_paw(VolDegree{})) == Some{B.Q.three()} : Maybe<&2, B.Q>}:
  {==}

def thm_barbell3_degree_birth_threshold() ->
  {birth_beta(graph_barbell3(VolDegree{})) == Some{q_twentyone_halves()} : Maybe<&2, B.Q>}:
  {==}

# SANITY 4: Path P4 in degree mode at beta = 3/2 has winning cuts (6 of 7 cuts win)
# and greedy mitosis bisects it into two 3/2-prime K2 leaves with gain 108.
def thm_P4_at_three_halves_has_winning_cuts() ->
  {List.is_empty(&2, WinCut, winning_cuts(graph_P(4n, VolDegree{}), q_three_halves())) == False{} : Bool}:
  {==}

def thm_P4_greedy_at_three_halves() ->
  {mitosis_greedy(4n, graph_P(4n, VolDegree{}), q_three_halves()) ==
   MSplit{B.Q.three(), B.Q.three(), B.Q.one(), q_of_nat(108n), MitLeaf{2n, 1n}, MitLeaf{2n, 1n}} : MitosisTree}:
  {==}

# SANITY 5: Path P4 at beta = 3/2 and paw at beta = 2 are NON-CONFLUENT!
#   P4 @ 3/2 -> [[1, 1, 2], [2, 2]]
#   paw @ 2  -> [[1, 1, 2], [1, 3], [2, 2]]
def thm_P4_nonconfluent_at_three_halves() ->
  {mitosis_branch_sizes(4n, graph_P(4n, VolDegree{}), q_three_halves()) ==
   Con{Con{1n, Con{1n, Con{2n, Nil{}}}}, Con{Con{2n, Con{2n, Nil{}}}, Nil{}}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_paw_nonconfluent_at_two() ->
  {mitosis_branch_sizes(4n, graph_paw(VolDegree{}), B.Q.two()) ==
   Con{Con{1n, Con{1n, Con{2n, Nil{}}}},
   Con{Con{1n, Con{3n, Nil{}}},
   Con{Con{2n, Con{2n, Nil{}}}, Nil{}}}} : List<&2, List<&2, Nat>>}:
  {==}

# SANITY 6: Spatial graph coupling exact birth thresholds:
#   - uncoupled K2 x_0 K2 -> None (+inf, disconnected)
#   - all-to-all K2 x_1 K2 == K4 -> 9/4
#   - single-bridge K2 x_{1/2} K2 -> 15/2
#   - matching-bridge K2 x_1 K2 == C4 -> 3
def thm_uncoupled_K2_K2_disconnected() ->
  {birth_beta(couple_graphs(graph_K(2n, VolDegree{}), graph_K(2n, VolDegree{}), B.Q.zero(), BridgeSingle{})) ==
   None{} : Maybe<&2, B.Q>}:
  {==}

def thm_coupled_K2_K2_all_eq_K4() ->
  {birth_beta(couple_graphs(graph_K(2n, VolDegree{}), graph_K(2n, VolDegree{}), B.Q.one(), BridgeAll{})) ==
   Some{q_nine_fourths()} : Maybe<&2, B.Q>}:
  {==}

def thm_coupled_K2_K2_half_single() ->
  {birth_beta(couple_graphs(graph_K(2n, VolDegree{}), graph_K(2n, VolDegree{}), B.Q.half(), BridgeSingle{})) ==
   Some{q_fifteen_halves()} : Maybe<&2, B.Q>}:
  {==}

def thm_coupled_K2_K2_matching_eq_C4() ->
  {birth_beta(couple_graphs(graph_K(2n, VolDegree{}), graph_K(2n, VolDegree{}), B.Q.one(), BridgeMatching{})) ==
   Some{B.Q.three()} : Maybe<&2, B.Q>}:
  {==}

# SANITY 7: K4 is 9/4-prime (zero winning cuts at its exact birth threshold beta = 9/4).
def thm_K4_prime_at_birth() ->
  {winning_cuts(graph_K(4n, VolDegree{}), q_nine_fourths()) == Nil{} : List<&2, WinCut>}:
  {==}
