import Base
import ../kernel/rationals.bend as B
import ../kernel/full_topos.bend as FT
import ../kernel/russell_boundary.bend as RB
import ../kernel/syntactic_forcing.bend as SF

# ============================================================================
# Theory of N (`ToN`) — Product Forcing Posets, Projections & Extension
# Preservation (`stdlib/product_forcing.bend`)
#
# 100% pure constructive Bend 2: ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`,
# ZERO Classical, ZERO `propext`, mandatory structural termination.
# ============================================================================


# ----------------------------------------------------------------------------
# 0. Constructive Girard `!` (`RB.Rep`) Copy-Splitting & Combinator Utilities
# ----------------------------------------------------------------------------

def mul_nat(n: Nat, +s: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: Nat.add(s, mul_nat(k, s))

def copies_split_cps(-A: Type, +m: Nat, +k: Nat, -R: Type,
  c: RB.Copies(A, Nat.add(m, k)),
  f: RB.Copies(A, m) -> RB.Copies(A, k) -> R) -> R:
  match m c f:
    case 0n c f: f(Unit{}, c)
    case 1n+m0 c f:
      (a, rest) = c
      copies_split_cps(A, m0, k, R, rest, cm => ck => f((a, cm), ck))

def copies_split(-A: Type, +m: Nat, +k: Nat, c: RB.Copies(A, Nat.add(m, k))) ->
  RB.Copies(A, m) & RB.Copies(A, k):
  copies_split_cps(A, m, k, RB.Copies(A, m) & RB.Copies(A, k), c, cm => ck => (cm, ck))

def copies_head_tail(-A: Type, +k: Nat, c: RB.Copies(A, 1n+k)) -> A & RB.Copies(A, k):
  c

def rep_map.go(-A: Type, -B: Type, n: Nat,
  fs: RB.Copies(A -> B, n), xs: RB.Copies(A, n)) -> RB.Copies(B, n):
  match n fs xs:
    case 0n _ _: Unit{}
    case 1n+k fs xs:
      (f, fs0) = fs
      (x, xs0) = xs
      (f(x), rep_map.go(A, B, k, fs0, xs0))

def rep_zip.go(-A: Type, -B: Type, n: Nat,
  xs: RB.Copies(A, n), ys: RB.Copies(B, n)) -> RB.Copies(A & B, n):
  match n xs ys:
    case 0n _ _: Unit{}
    case 1n+k xs ys:
      (x, xs0) = xs
      (y, ys0) = ys
      ((x, y), rep_zip.go(A, B, k, xs0, ys0))

def rep_zip(-A: Type, -B: Type, rx: RB.Rep(A), ry: RB.Rep(B)) -> RB.Rep(A & B):
  +n => rep_zip.go(A, B, n, rx(n), ry(n))


# ============================================================================
# Part 1 — Iterated / Product Forcing Posets, Projections & Forcing Extensions
# ============================================================================

type ProdCond<-C1: Data, -C2: Data> is Data:
  MkProdCond{fst: C1, snd: C2}

def ProdCond.fst(-C1: Data, -C2: Data, p: ProdCond<C1, C2>) -> C1:
  match p:
    case MkProdCond{a, _}: a

def ProdCond.snd(-C1: Data, -C2: Data, p: ProdCond<C1, C2>) -> C2:
  match p:
    case MkProdCond{_, b}: b

def PosetRefl(-C: Data, -le: C -> C -> Data) -> Type:
  @+p: C -> le(p, p)

def PosetTrans(-C: Data, -le: C -> C -> Data) -> Type:
  @+r: C -> @+q: C -> @+p: C -> le(r, q) -> le(q, p) -> le(r, p)

# Trivial (1-condition) forcing poset `TrivialPoset` (`1`)
def TrivialPoset() -> SF.ForcingPoset:
  SF.MkForcingPoset{
    Unit,
    _ => _ => Unit,
    _ => Unit{},
    _ => _ => _ => _ => _ => Unit{}
  }

# Componentwise product order `(q1, q2) <= (p1, p2) <-> q1 <= p1 /\ q2 <= p2`
def prod_le_raw(-C1: Data, -C2: Data, le1: C1 -> C1 -> Data, le2: C2 -> C2 -> Data,
  q: ProdCond<C1, C2>, p: ProdCond<C1, C2>) -> Data:
  match q p:
    case MkProdCond{q1, q2} MkProdCond{p1, p2}:
      B.PAnd<&2, &2, le1(q1, p1), le2(q2, p2)>

def prod_le_refl_raw(-C1: Data, -C2: Data, -le1: C1 -> C1 -> Data, -le2: C2 -> C2 -> Data,
  refl1: PosetRefl(C1, le1), refl2: PosetRefl(C2, le2),
  +p: ProdCond<C1, C2>) -> prod_le_raw(C1, C2, le1, le2, p, p):
  match p:
    case MkProdCond{+p1, +p2}: B.AndIntro{refl1(p1), refl2(p2)}

def prod_le_trans_raw(-C1: Data, -C2: Data, -le1: C1 -> C1 -> Data, -le2: C2 -> C2 -> Data,
  trans1: PosetTrans(C1, le1), trans2: PosetTrans(C2, le2),
  +r: ProdCond<C1, C2>, +q: ProdCond<C1, C2>, +p: ProdCond<C1, C2>,
  hrq: prod_le_raw(C1, C2, le1, le2, r, q),
  hqp: prod_le_raw(C1, C2, le1, le2, q, p)) -> prod_le_raw(C1, C2, le1, le2, r, p):
  match r q p hrq hqp:
    case MkProdCond{+r1, +r2} MkProdCond{+q1, +q2} MkProdCond{+p1, +p2} B.AndIntro{hrq1, hrq2} B.AndIntro{hqp1, hqp2}:
      B.AndIntro{trans1(r1, q1, p1, hrq1, hqp1), trans2(r2, q2, p2, hrq2, hqp2)}

# Definitionally transparent product forcing poset `ProdPosetRaw` & `ProdPoset`
def ProdPosetRaw(
  C1: Data, le1: C1 -> C1 -> Data,
  refl1: PosetRefl(C1, le1), trans1: PosetTrans(C1, le1),
  C2: Data, le2: C2 -> C2 -> Data,
  refl2: PosetRefl(C2, le2), trans2: PosetTrans(C2, le2)
) -> SF.ForcingPoset:
  SF.MkForcingPoset{
    ProdCond<C1, C2>,
    q => p => prod_le_raw(C1, C2, le1, le2, q, p),
    +p => prod_le_refl_raw(C1, C2, le1, le2, refl1, refl2, p),
    +r => +q => +p => hrq => hqp => prod_le_trans_raw(C1, C2, le1, le2, trans1, trans2, r, q, p, hrq, hqp)
  }

def ProdPoset(~P1: SF.ForcingPoset, ~P2: SF.ForcingPoset) -> SF.ForcingPoset:
  ProdPosetRaw(
    SF.ForcingPoset.Cond(P1),
    q => p => SF.ForcingPoset.le(P1, q, p),
    +p => SF.ForcingPoset.le_refl(P1, p),
    +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P1, r, q, p, h1, h2),
    SF.ForcingPoset.Cond(P2),
    q => p => SF.ForcingPoset.le(P2, q, p),
    +p => SF.ForcingPoset.le_refl(P2, p),
    +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P2, r, q, p, h1, h2)
  )

# --- 1.2 Poset Morphisms, Forcing Projections & Canonical Projections ---

type PosetMorphism<-P: SF.ForcingPoset, -Q: SF.ForcingPoset> is Type:
  MkPosetMorphism{
    map: SF.ForcingPoset.Cond(P) -> SF.ForcingPoset.Cond(Q),
    mono: @+r: SF.ForcingPoset.Cond(P) -> @+p: SF.ForcingPoset.Cond(P) ->
          SF.ForcingPoset.le(P, r, p) -> SF.ForcingPoset.le(Q, map(r), map(p))
  }

def PosetMorphism.map(-P: SF.ForcingPoset, -Q: SF.ForcingPoset, m: PosetMorphism<P, Q>,
  p: SF.ForcingPoset.Cond(P)) -> SF.ForcingPoset.Cond(Q):
  MkPosetMorphism{f, _} = m; f(p)

def PosetMorphism.mono(-P: SF.ForcingPoset, -Q: SF.ForcingPoset, m: PosetMorphism<P, Q>,
  +r: SF.ForcingPoset.Cond(P), +p: SF.ForcingPoset.Cond(P),
  hrp: SF.ForcingPoset.le(P, r, p)) ->
  SF.ForcingPoset.le(Q, PosetMorphism.map(P, Q, m, r), PosetMorphism.map(P, Q, m, p)):
  match m hrp:
    case MkPosetMorphism{_, mono} hrp: mono(r, p, hrp)

# Standard Cohen / Woodin Forcing Projection `π : P -> Q`:
# monotone map such that every `q <= π(p)` lifts to `r <= p` with `π(r) <= q`.
type ForcingProjection<-P: SF.ForcingPoset, -Q: SF.ForcingPoset> is Type:
  MkForcingProjection{
    map: SF.ForcingPoset.Cond(P) -> SF.ForcingPoset.Cond(Q),
    mono: @+r: SF.ForcingPoset.Cond(P) -> @+p: SF.ForcingPoset.Cond(P) ->
          SF.ForcingPoset.le(P, r, p) -> SF.ForcingPoset.le(Q, map(r), map(p)),
    lift_cond: @+p: SF.ForcingPoset.Cond(P) -> @+q: SF.ForcingPoset.Cond(Q) ->
               SF.ForcingPoset.le(Q, q, map(p)) -> SF.ForcingPoset.Cond(P),
    lift_le: @+p: SF.ForcingPoset.Cond(P) -> @+q: SF.ForcingPoset.Cond(Q) ->
             @+h: SF.ForcingPoset.le(Q, q, map(p)) ->
             SF.ForcingPoset.le(P, lift_cond(p, q, h), p),
    lift_proj_le: @+p: SF.ForcingPoset.Cond(P) -> @+q: SF.ForcingPoset.Cond(Q) ->
                  @+h: SF.ForcingPoset.le(Q, q, map(p)) ->
                  SF.ForcingPoset.le(Q, map(lift_cond(p, q, h)), q)
  }

def proj1_mono(~P1: SF.ForcingPoset, ~P2: SF.ForcingPoset,
  +r: ProdCond<SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2)>,
  +p: ProdCond<SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2)>,
  hrp: prod_le_raw(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2),
         q1 => p1 => SF.ForcingPoset.le(P1, q1, p1),
         q2 => p2 => SF.ForcingPoset.le(P2, q2, p2), r, p)) ->
  SF.ForcingPoset.le(P1, ProdCond.fst(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), r),
                         ProdCond.fst(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), p)):
  match r p hrp:
    case MkProdCond{_, _} MkProdCond{_, _} B.AndIntro{h1, _}: h1

def proj1_lift_cond(~P1: SF.ForcingPoset, ~P2: SF.ForcingPoset,
  +p: ProdCond<SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2)>,
  +q1: SF.ForcingPoset.Cond(P1)) -> ProdCond<SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2)>:
  MkProdCond{q1, ProdCond.snd(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), p)}

def proj1_lift_le(~P1: SF.ForcingPoset, ~P2: SF.ForcingPoset,
  +p: ProdCond<SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2)>,
  +q1: SF.ForcingPoset.Cond(P1),
  h: SF.ForcingPoset.le(P1, q1, ProdCond.fst(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), p))) ->
  prod_le_raw(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2),
    a => b => SF.ForcingPoset.le(P1, a, b),
    a => b => SF.ForcingPoset.le(P2, a, b),
    proj1_lift_cond(~P1, ~P2, p, q1), p):
  match p h:
    case MkProdCond{+p1, +p2} h:
      B.AndIntro{h, SF.ForcingPoset.le_refl(P2, p2)}

def proj1_morphism(~P1: SF.ForcingPoset, ~P2: SF.ForcingPoset) ->
  PosetMorphism<ProdPoset(~P1, ~P2), P1>:
  MkPosetMorphism{
    p => ProdCond.fst(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), p),
    +r => +p => hrp => proj1_mono(~P1, ~P2, r, p, hrp)
  }

def proj1_forcing_projection(~P1: SF.ForcingPoset, ~P2: SF.ForcingPoset) ->
  ForcingProjection<ProdPoset(~P1, ~P2), P1>:
  MkForcingProjection{
    p => ProdCond.fst(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), p),
    +r => +p => hrp => proj1_mono(~P1, ~P2, r, p, hrp),
    +p => +q1 => _ => proj1_lift_cond(~P1, ~P2, p, q1),
    +p => +q1 => +h => proj1_lift_le(~P1, ~P2, p, q1, h),
    +p => +q1 => _ => SF.ForcingPoset.le_refl(P1, q1)
  }

def proj2_mono(~P1: SF.ForcingPoset, ~P2: SF.ForcingPoset,
  +r: ProdCond<SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2)>,
  +p: ProdCond<SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2)>,
  hrp: prod_le_raw(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2),
         q1 => p1 => SF.ForcingPoset.le(P1, q1, p1),
         q2 => p2 => SF.ForcingPoset.le(P2, q2, p2), r, p)) ->
  SF.ForcingPoset.le(P2, ProdCond.snd(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), r),
                         ProdCond.snd(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), p)):
  match r p hrp:
    case MkProdCond{_, _} MkProdCond{_, _} B.AndIntro{_, h2}: h2

def proj2_lift_cond(~P1: SF.ForcingPoset, ~P2: SF.ForcingPoset,
  +p: ProdCond<SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2)>,
  +q2: SF.ForcingPoset.Cond(P2)) -> ProdCond<SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2)>:
  MkProdCond{ProdCond.fst(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), p), q2}

def proj2_lift_le(~P1: SF.ForcingPoset, ~P2: SF.ForcingPoset,
  +p: ProdCond<SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2)>,
  +q2: SF.ForcingPoset.Cond(P2),
  h: SF.ForcingPoset.le(P2, q2, ProdCond.snd(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), p))) ->
  prod_le_raw(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2),
    a => b => SF.ForcingPoset.le(P1, a, b),
    a => b => SF.ForcingPoset.le(P2, a, b),
    proj2_lift_cond(~P1, ~P2, p, q2), p):
  match p h:
    case MkProdCond{+p1, +p2} h:
      B.AndIntro{SF.ForcingPoset.le_refl(P1, p1), h}

def proj2_forcing_projection(~P1: SF.ForcingPoset, ~P2: SF.ForcingPoset) ->
  ForcingProjection<ProdPoset(~P1, ~P2), P2>:
  MkForcingProjection{
    p => ProdCond.snd(SF.ForcingPoset.Cond(P1), SF.ForcingPoset.Cond(P2), p),
    +r => +p => hrp => proj2_mono(~P1, ~P2, r, p, hrp),
    +p => +q2 => _ => proj2_lift_cond(~P1, ~P2, p, q2),
    +p => +q2 => +h => proj2_lift_le(~P1, ~P2, p, q2, h),
    +p => +q2 => _ => SF.ForcingPoset.le_refl(P2, q2)
  }

# --- 1.3 Lifting a ForcingFrame Along a Product Extension (`lift_frame_prod`) ---

def lift_val_mono_raw(
  -C1: Data, -C2: Data, -le1: C1 -> C1 -> Data, -le2: C2 -> C2 -> Data,
  -val1: C1 -> Nat -> Data,
  mono1: @+p1: C1 -> @+q1: C1 -> @+i: Nat -> le1(q1, p1) -> val1(p1, i) -> val1(q1, i),
  +p: ProdCond<C1, C2>, +q: ProdCond<C1, C2>, +i: Nat,
  hle: prod_le_raw(C1, C2, le1, le2, q, p),
  hp: val1(ProdCond.fst(C1, C2, p), i)) -> val1(ProdCond.fst(C1, C2, q), i):
  match p q hle hp:
    case MkProdCond{+p1, _} MkProdCond{+q1, _} B.AndIntro{hq1p1, _} hp:
      mono1(p1, q1, i, hq1p1, hp)

def lift_frame_prod_raw(
  C1: Data, le1: C1 -> C1 -> Data,
  refl1: PosetRefl(C1, le1), trans1: PosetTrans(C1, le1),
  val1: C1 -> Nat -> Data,
  mono1: @+p1: C1 -> @+q1: C1 -> @+i: Nat -> le1(q1, p1) -> val1(p1, i) -> val1(q1, i),
  C2: Data, le2: C2 -> C2 -> Data,
  refl2: PosetRefl(C2, le2), trans2: PosetTrans(C2, le2)
) -> SF.ForcingFrame:
  SF.MkForcingFrame{
    ProdPosetRaw(C1, le1, refl1, trans1, C2, le2, refl2, trans2),
    p => i => val1(ProdCond.fst(C1, C2, p), i),
    +p => +q => +i => hle => hp => lift_val_mono_raw(C1, C2, le1, le2, val1, mono1, p, q, i, hle, hp)
  }

def lift_frame_prod_over(
  ~F1: SF.ForcingFrame,
  C2: Data, le2: C2 -> C2 -> Data,
  refl2: PosetRefl(C2, le2), trans2: PosetTrans(C2, le2)
) -> SF.ForcingFrame:
  lift_frame_prod_raw(
    SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
    q => p => SF.ForcingPoset.le(SF.ForcingFrame.poset(F1), q, p),
    +p => SF.ForcingPoset.le_refl(SF.ForcingFrame.poset(F1), p),
    +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(SF.ForcingFrame.poset(F1), r, q, p, h1, h2),
    p => i => SF.ForcingFrame.val(F1, p, i),
    +p => +q => +i => hle => hp => SF.ForcingFrame.val_mono(F1, p, q, i, hle, hp),
    C2, le2, refl2, trans2
  )

def lift_frame_prod(~F1: SF.ForcingFrame, ~P2: SF.ForcingPoset) -> SF.ForcingFrame:
  lift_frame_prod_over(
    ~F1,
    SF.ForcingPoset.Cond(P2),
    q => p => SF.ForcingPoset.le(P2, q, p),
    +p => SF.ForcingPoset.le_refl(P2, p),
    +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P2, r, q, p, h1, h2)
  )

# Lifting a frame along ANY PosetMorphism `m : P -> F1.poset`
def lift_frame_along_morphism(
  ~F1: SF.ForcingFrame,
  ~P: SF.ForcingPoset,
  ~m: PosetMorphism<P, SF.ForcingFrame.poset(F1)>
) -> SF.ForcingFrame:
  SF.MkForcingFrame{
    P,
    p => i => SF.ForcingFrame.val(F1, PosetMorphism.map(P, SF.ForcingFrame.poset(F1), m, p), i),
    +p => +q => +i => hle => hp =>
      SF.ForcingFrame.val_mono(F1,
        PosetMorphism.map(P, SF.ForcingFrame.poset(F1), m, p),
        PosetMorphism.map(P, SF.ForcingFrame.poset(F1), m, q),
        i, PosetMorphism.mono(P, SF.ForcingFrame.poset(F1), m, q, p, hle), hp)
  }

# --- 1.4 Exact Constructive Generic Absoluteness for Product Forcing Extensions ---
# (`forces_lift_prod_iff` and `bforces_lift_prod_iff`)

def fprop_refl_need(phi: SF.FProp) -> Nat:
  match phi:
    case SF.FAtom{_}: 0n
    case SF.FBot{}: 0n
    case SF.FAnd{a, b}: Nat.add(fprop_refl_need(a), fprop_refl_need(b))
    case SF.FOr{a, b}: Nat.add(fprop_refl_need(a), fprop_refl_need(b))
    case SF.FImp{a, b}: 1n+Nat.add(fprop_refl_need(a), fprop_refl_need(b))

def forces_lift_prod_and_to(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +a: SF.FProp, +b: SF.FProp,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  fa: SF.Forces.go(F1, a, p1) -> SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), a, MkProdCond{p1, p2}),
  fb: SF.Forces.go(F1, b, p1) -> SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), b, MkProdCond{p1, p2}),
  h: B.PAnd<&1, &1, SF.Forces.go(F1, a, p1), SF.Forces.go(F1, b, p1)>
) -> B.PAnd<&1, &1, SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), a, MkProdCond{p1, p2}),
                    SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), b, MkProdCond{p1, p2})>:
  match h:
    case B.AndIntro{ha, hb}: B.AndIntro{fa(ha), fb(hb)}

def forces_lift_prod_and_fro(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +a: SF.FProp, +b: SF.FProp,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  fa: SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), a, MkProdCond{p1, p2}) -> SF.Forces.go(F1, a, p1),
  fb: SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), b, MkProdCond{p1, p2}) -> SF.Forces.go(F1, b, p1),
  h: B.PAnd<&1, &1, SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), a, MkProdCond{p1, p2}),
                    SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), b, MkProdCond{p1, p2})>
) -> B.PAnd<&1, &1, SF.Forces.go(F1, a, p1), SF.Forces.go(F1, b, p1)>:
  match h:
    case B.AndIntro{ha, hb}: B.AndIntro{fa(ha), fb(hb)}

def forces_lift_prod_or_to(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +a: SF.FProp, +b: SF.FProp,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  fa: SF.Forces.go(F1, a, p1) -> SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), a, MkProdCond{p1, p2}),
  fb: SF.Forces.go(F1, b, p1) -> SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), b, MkProdCond{p1, p2}),
  h: B.POr<&1, &1, SF.Forces.go(F1, a, p1), SF.Forces.go(F1, b, p1)>
) -> B.POr<&1, &1, SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), a, MkProdCond{p1, p2}),
                   SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), b, MkProdCond{p1, p2})>:
  match h:
    case B.OrL{ha}: B.OrL{fa(ha)}
    case B.OrR{hb}: B.OrR{fb(hb)}

def forces_lift_prod_or_fro(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +a: SF.FProp, +b: SF.FProp,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  fa: SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), a, MkProdCond{p1, p2}) -> SF.Forces.go(F1, a, p1),
  fb: SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), b, MkProdCond{p1, p2}) -> SF.Forces.go(F1, b, p1),
  h: B.POr<&1, &1, SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), a, MkProdCond{p1, p2}),
                   SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), b, MkProdCond{p1, p2})>
) -> B.POr<&1, &1, SF.Forces.go(F1, a, p1), SF.Forces.go(F1, b, p1)>:
  match h:
    case B.OrL{ha}: B.OrL{fa(ha)}
    case B.OrR{hb}: B.OrR{fb(hb)}

def forces_lift_prod_imp_to_step(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +a: SF.FProp, +b: SF.FProp,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  fa: @+q1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)) -> @+q2: C2 ->
      SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), a, MkProdCond{q1, q2}) ->
      SF.Forces.go(F1, a, q1),
  fb: @+q1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)) -> @+q2: C2 ->
      SF.Forces.go(F1, b, q1) ->
      SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), b, MkProdCond{q1, q2}),
  himp: SF.Forces.go(F1, SF.FImp{a, b}, p1),
  +q: ProdCond<SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)), C2>,
  hqp: prod_le_raw(SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)), C2,
         x => y => SF.ForcingPoset.le(SF.ForcingFrame.poset(F1), x, y), le2, q, MkProdCond{p1, p2}),
  ha: SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), a, q)
) -> SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), b, q):
  match q hqp ha:
    case MkProdCond{+q1, +q2} B.AndIntro{hq1p1, _} ha:
      fb(q1, q2, himp(q1, hq1p1, fa(q1, q2, ha)))

def forces_lift_prod_pair(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +phi: SF.FProp,
  dir: Bool,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  cs: RB.Copies(PosetRefl(C2, le2), fprop_refl_need(phi))
) -> SF.ChooseType(
  SF.Forces.go(F1, phi, p1) -> SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), phi, MkProdCond{p1, p2}),
  SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), phi, MkProdCond{p1, p2}) -> SF.Forces.go(F1, phi, p1),
  dir
):
  match phi dir cs:
    case SF.FAtom{_} True{} _: h => h
    case SF.FAtom{_} False{} _: h => h
    case SF.FBot{} True{} _: e => e
    case SF.FBot{} False{} _: e => e
    case SF.FAnd{+a, +b} True{} cs:
      copies_split_cps(PosetRefl(C2, le2), fprop_refl_need(a), fprop_refl_need(b),
        SF.Forces.go(F1, SF.FAnd{a, b}, p1) -> SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), SF.FAnd{a, b}, MkProdCond{p1, p2}),
        cs,
        ca => cb => h => forces_lift_prod_and_to(~F1, C2, le2, refl2, trans2, a, b, p1, p2,
          forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, a, True{}, p1, p2, ca),
          forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, b, True{}, p1, p2, cb), h))
    case SF.FAnd{+a, +b} False{} cs:
      copies_split_cps(PosetRefl(C2, le2), fprop_refl_need(a), fprop_refl_need(b),
        SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), SF.FAnd{a, b}, MkProdCond{p1, p2}) -> SF.Forces.go(F1, SF.FAnd{a, b}, p1),
        cs,
        ca => cb => h => forces_lift_prod_and_fro(~F1, C2, le2, refl2, trans2, a, b, p1, p2,
          forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, a, False{}, p1, p2, ca),
          forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, b, False{}, p1, p2, cb), h))
    case SF.FOr{+a, +b} True{} cs:
      copies_split_cps(PosetRefl(C2, le2), fprop_refl_need(a), fprop_refl_need(b),
        SF.Forces.go(F1, SF.FOr{a, b}, p1) -> SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), SF.FOr{a, b}, MkProdCond{p1, p2}),
        cs,
        ca => cb => h => forces_lift_prod_or_to(~F1, C2, le2, refl2, trans2, a, b, p1, p2,
          forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, a, True{}, p1, p2, ca),
          forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, b, True{}, p1, p2, cb), h))
    case SF.FOr{+a, +b} False{} cs:
      copies_split_cps(PosetRefl(C2, le2), fprop_refl_need(a), fprop_refl_need(b),
        SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), SF.FOr{a, b}, MkProdCond{p1, p2}) -> SF.Forces.go(F1, SF.FOr{a, b}, p1),
        cs,
        ca => cb => h => forces_lift_prod_or_fro(~F1, C2, le2, refl2, trans2, a, b, p1, p2,
          forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, a, False{}, p1, p2, ca),
          forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, b, False{}, p1, p2, cb), h))
    case SF.FImp{+a, +b} True{} cs:
      (_, rest) = cs
      copies_split_cps(PosetRefl(C2, le2), fprop_refl_need(a), fprop_refl_need(b),
        SF.Forces.go(F1, SF.FImp{a, b}, p1) -> SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), SF.FImp{a, b}, MkProdCond{p1, p2}),
        rest,
        ca => cb => himp => +q => hqp => ha =>
          forces_lift_prod_imp_to_step(~F1, C2, le2, refl2, trans2, a, b, p1, p2,
            +q1 => +q2 => x => forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, a, False{}, q1, q2, ca)(x),
            +q1 => +q2 => x => forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, b, True{}, q1, q2, cb)(x),
            himp, q, hqp, ha))
    case SF.FImp{+a, +b} False{} cs:
      (rf, rest) = cs
      copies_split_cps(PosetRefl(C2, le2), fprop_refl_need(a), fprop_refl_need(b),
        SF.Forces.go(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), SF.FImp{a, b}, MkProdCond{p1, p2}) -> SF.Forces.go(F1, SF.FImp{a, b}, p1),
        rest,
        ca => cb => himp => +q1 => hq1p1 => ha =>
          forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, b, False{}, q1, p2, cb)(
            himp(MkProdCond{q1, p2}, B.AndIntro{hq1p1, rf(p2)},
                 forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, a, True{}, q1, p2, ca)(ha))
          ))

def forces_lift_prod_to_raw(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +phi: SF.FProp,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  cs: RB.Copies(PosetRefl(C2, le2), fprop_refl_need(phi)),
  hp: SF.Forces(F1, p1, phi)
) -> SF.Forces(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), MkProdCond{p1, p2}, phi):
  forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, phi, True{}, p1, p2, cs)(hp)

def forces_lift_prod_fro_raw(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +phi: SF.FProp,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  cs: RB.Copies(PosetRefl(C2, le2), fprop_refl_need(phi)),
  hp: SF.Forces(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), MkProdCond{p1, p2}, phi)
) -> SF.Forces(F1, p1, phi):
  forces_lift_prod_pair(~F1, C2, le2, refl2, trans2, phi, False{}, p1, p2, cs)(hp)

def poset_refl_rep(~P: SF.ForcingPoset) ->
  RB.Rep(PosetRefl(SF.ForcingPoset.Cond(P), q => p => SF.ForcingPoset.le(P, q, p))):
  RB.rep_const(
    ~PosetRefl(SF.ForcingPoset.Cond(P), q => p => SF.ForcingPoset.le(P, q, p)),
    ~(+p => SF.ForcingPoset.le_refl(P, p))
  )

def poset_trans_rep(~P: SF.ForcingPoset) ->
  RB.Rep(PosetTrans(SF.ForcingPoset.Cond(P), q => p => SF.ForcingPoset.le(P, q, p))):
  RB.rep_const(
    ~PosetTrans(SF.ForcingPoset.Cond(P), q => p => SF.ForcingPoset.le(P, q, p)),
    ~(+r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P, r, q, p, h1, h2))
  )

# THEOREM 1A (KRIPKE FORCING PRESERVATION UNDER ARBITRARY PRODUCT EXTENSIONS):
def forces_lift_prod_iff(
  ~F1: SF.ForcingFrame,
  ~P2: SF.ForcingPoset,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: SF.ForcingPoset.Cond(P2),
  +phi: SF.FProp
) -> FT.Iff<SF.Forces(F1, p1, phi), SF.Forces(lift_frame_prod(~F1, ~P2), MkProdCond{p1, p2}, phi)>:
  FT.Iff{
    hp => forces_lift_prod_to_raw(
      ~F1, SF.ForcingPoset.Cond(P2), q => p => SF.ForcingPoset.le(P2, q, p),
      +p => SF.ForcingPoset.le_refl(P2, p),
      +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P2, r, q, p, h1, h2),
      phi, p1, p2, poset_refl_rep(~P2)(fprop_refl_need(phi)), hp),
    hp => forces_lift_prod_fro_raw(
      ~F1, SF.ForcingPoset.Cond(P2), q => p => SF.ForcingPoset.le(P2, q, p),
      +p => SF.ForcingPoset.le_refl(P2, p),
      +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P2, r, q, p, h1, h2),
      phi, p1, p2, poset_refl_rep(~P2)(fprop_refl_need(phi)), hp)
  }

# --- Boolean Dense Forcing (`BForces`) Preservation Under Product Extensions ---

def bforces_lift_to_ext(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +phi: SF.FProp,
  +q1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +q2: C2,
  c_one: RB.Copies(PosetRefl(C2, le2), 1n+fprop_refl_need(phi)),
  ex: SF.ExistsExt<F1, q1, phi>
) -> SF.ExistsExt<lift_frame_prod_over(~F1, C2, le2, refl2, trans2), MkProdCond{q1, q2}, phi>:
  (rf, cs) = c_one
  match ex:
    case SF.MkExistsExt{+r1, hr1q1, hr1}:
      SF.MkExistsExt{
        MkProdCond{r1, q2},
        B.AndIntro{hr1q1, rf(q2)},
        forces_lift_prod_to_raw(~F1, C2, le2, refl2, trans2, phi, r1, q2, cs, hr1)
      }

def bforces_lift_to_copies(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +phi: SF.FProp,
  +q1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +q2: C2,
  +n: Nat,
  ks: RB.Copies(SF.ExistsExt<lift_frame_prod_over(~F1, C2, le2, refl2, trans2), MkProdCond{q1, q2}, phi> -> Empty, n),
  cs: RB.Copies(PosetRefl(C2, le2), mul_nat(n, 1n+fprop_refl_need(phi)))
) -> RB.Copies(SF.ExistsExt<F1, q1, phi> -> Empty, n):
  match n ks cs:
    case 0n _ _: Unit{}
    case 1n+n0 ks cs:
      (k, ks0) = ks
      copies_split_cps(PosetRefl(C2, le2), 1n+fprop_refl_need(phi), mul_nat(n0, 1n+fprop_refl_need(phi)),
        RB.Copies(SF.ExistsExt<F1, q1, phi> -> Empty, 1n+n0),
        cs,
        c_one => cs0 =>
          (ex => k(bforces_lift_to_ext(~F1, C2, le2, refl2, trans2, phi, q1, q2, c_one, ex)),
           bforces_lift_to_copies(~F1, C2, le2, refl2, trans2, phi, q1, q2, n0, ks0, cs0)))

def bforces_lift_prod_to_raw.at(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +phi: SF.FProp,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  r_refl2: RB.Rep(PosetRefl(C2, le2)),
  hb: SF.BForces(F1, p1, phi),
  +q: ProdCond<SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)), C2>,
  hqp: prod_le_raw(SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)), C2,
         a => b => SF.ForcingPoset.le(SF.ForcingFrame.poset(F1), a, b), le2, q, MkProdCond{p1, p2}),
  rk: RB.Rep(SF.ExistsExt<lift_frame_prod_over(~F1, C2, le2, refl2, trans2), q, phi> -> Empty)
) -> Empty:
  match q hqp rk:
    case MkProdCond{+q1, +q2} B.AndIntro{hq1p1, _} rk:
      hb(q1, hq1p1, +n =>
        bforces_lift_to_copies(~F1, C2, le2, refl2, trans2, phi, q1, q2, n,
          rk(n), r_refl2(mul_nat(n, 1n+fprop_refl_need(phi)))))

def bforces_lift_prod_to_raw(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +phi: SF.FProp,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  r_refl2: RB.Rep(PosetRefl(C2, le2)),
  hb: SF.BForces(F1, p1, phi)
) -> SF.BForces(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), MkProdCond{p1, p2}, phi):
  +q => hqp => rk =>
    bforces_lift_prod_to_raw.at(~F1, C2, le2, refl2, trans2, phi, p1, p2, r_refl2, hb, q, hqp, rk)

def bforces_lift_fro_ext(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +phi: SF.FProp,
  +q1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  cs: RB.Copies(PosetRefl(C2, le2), fprop_refl_need(phi)),
  ex: SF.ExistsExt<lift_frame_prod_over(~F1, C2, le2, refl2, trans2), MkProdCond{q1, p2}, phi>
) -> SF.ExistsExt<F1, q1, phi>:
  match ex:
    case SF.MkExistsExt{+r, hrq, hr}:
      match r hrq hr:
        case MkProdCond{+r1, +r2} B.AndIntro{hr1q1, _} hr:
          SF.MkExistsExt{
            r1,
            hr1q1,
            forces_lift_prod_fro_raw(~F1, C2, le2, refl2, trans2, phi, r1, r2, cs, hr)
          }

def bforces_lift_fro_copies(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +phi: SF.FProp,
  +q1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  +n: Nat,
  ks: RB.Copies(SF.ExistsExt<F1, q1, phi> -> Empty, n),
  cs: RB.Copies(PosetRefl(C2, le2), mul_nat(n, fprop_refl_need(phi)))
) -> RB.Copies(SF.ExistsExt<lift_frame_prod_over(~F1, C2, le2, refl2, trans2), MkProdCond{q1, p2}, phi> -> Empty, n):
  match n ks cs:
    case 0n _ _: Unit{}
    case 1n+n0 ks cs:
      (k, ks0) = ks
      copies_split_cps(PosetRefl(C2, le2), fprop_refl_need(phi), mul_nat(n0, fprop_refl_need(phi)),
        RB.Copies(SF.ExistsExt<lift_frame_prod_over(~F1, C2, le2, refl2, trans2), MkProdCond{q1, p2}, phi> -> Empty, 1n+n0),
        cs,
        c_phi => cs0 =>
          (ex => k(bforces_lift_fro_ext(~F1, C2, le2, refl2, trans2, phi, q1, p2, c_phi, ex)),
           bforces_lift_fro_copies(~F1, C2, le2, refl2, trans2, phi, q1, p2, n0, ks0, cs0)))

def bforces_lift_prod_fro_raw(
  ~F1: SF.ForcingFrame,
  -C2: Data, -le2: C2 -> C2 -> Data,
  -refl2: PosetRefl(C2, le2), -trans2: PosetTrans(C2, le2),
  +phi: SF.FProp,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: C2,
  rf0: PosetRefl(C2, le2),
  r_refl2: RB.Rep(PosetRefl(C2, le2)),
  hb: SF.BForces(lift_frame_prod_over(~F1, C2, le2, refl2, trans2), MkProdCond{p1, p2}, phi)
) -> SF.BForces(F1, p1, phi):
  +q1 => hq1p1 => rk =>
    hb(MkProdCond{q1, p2}, B.AndIntro{hq1p1, rf0(p2)}, +n =>
      bforces_lift_fro_copies(~F1, C2, le2, refl2, trans2, phi, q1, p2, n,
        rk(n), r_refl2(mul_nat(n, fprop_refl_need(phi)))))

# THEOREM 1B (COHEN BOOLEAN FORCING PRESERVATION — GENERIC ABSOLUTENESS UNDER PRODUCT EXTENSIONS):
def bforces_lift_prod_iff(
  ~F1: SF.ForcingFrame,
  ~P2: SF.ForcingPoset,
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F1)),
  +p2: SF.ForcingPoset.Cond(P2),
  +phi: SF.FProp
) -> FT.Iff<SF.BForces(F1, p1, phi), SF.BForces(lift_frame_prod(~F1, ~P2), MkProdCond{p1, p2}, phi)>:
  FT.Iff{
    hb => bforces_lift_prod_to_raw(
      ~F1, SF.ForcingPoset.Cond(P2), q => p => SF.ForcingPoset.le(P2, q, p),
      +p => SF.ForcingPoset.le_refl(P2, p),
      +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P2, r, q, p, h1, h2),
      phi, p1, p2, poset_refl_rep(~P2), hb),
    hb => bforces_lift_prod_fro_raw(
      ~F1, SF.ForcingPoset.Cond(P2), q => p => SF.ForcingPoset.le(P2, q, p),
      +p => SF.ForcingPoset.le_refl(P2, p),
      +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P2, r, q, p, h1, h2),
      phi, p1, p2, +p => SF.ForcingPoset.le_refl(P2, p), poset_refl_rep(~P2), hb)
  }

