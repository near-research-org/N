import Base
import ../kernel/rationals.bend as B
import ../kernel/naturals.bend as N
import ../kernel/scales.bend as Sc
import ../kernel/equidynamics.bend as EC
import ../kernel/topos_core.bend as TC
import ../kernel/full_topos.bend as FT
import ../kernel/rg_fixed_point.bend as RG
import ../kernel/const_degree_tower.bend as CDT

# ============================================================================
# Theory of N (`ToN`) — Dissolved Woodin Reflection: Scale-Reflection Functors
# & Constructive Lambek Fixed Points (`stdlib/scale_reflection.bend`)
#
# 100% pure constructive Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`,
# ZERO `@unsafe`, mandatory structural termination. Imports strictly from
# `../kernel/`.
#
# Dissolves Woodin reflection (for every growth function `f : Nat -> Nat`,
# spectral invariants reflect faithfully past `f(k0)` and beyond) into
# `Sc.ScaleTower` / `EC.EquiCat` scale-reflection functors and constructive
# Lambek initial-algebra fixed points:
#   1. `ReflectsPast`, `IsScaleReflecting`, `ScaleReflectingTower`, and
#      `scale_reflecting_iff_uniform_continuum_gap`.
#   2. `zoom_tower(T, s)`, `zoom_preserves_continuum_gap`,
#      `zoom_preserves_all_finite_gaps`, `zoom_preserves_scale_reflecting`,
#      `towerEquiCat`, and `ScaleShiftFunctor`.
#   3. Constructive Lambek's Lemma (`lambek_initial_algebra_iso`),
#      `EndoFixpoint`, `initial_algebra_unique_iso`, plus concrete Peano
#      initial-algebra fixed point `1 + N ≅ N` in `TC.SetoidCat()`.
#   4. Concrete reflecting towers (`k4_rg_is_scale_reflecting`,
#      `const_degree_q163_is_scale_reflecting`) vs. non-reflecting refutations
#      (`additive_tower_not_scale_reflecting`, `barrier3_refutes_naive_reflection`).
#   5. Master certificate `ScaleReflectionCert` & `ton_scale_reflection()`.
# ============================================================================


# ----------------------------------------------------------------------------
# 1. Scale-Reflection Fixed Point (`ScaleReflectingTower` — Dissolved Woodin)
# ----------------------------------------------------------------------------

type ReflectBranch is Data:
  PastTail{n: Nat}
  AtTarget{}
  UpToTarget{k: Nat}

def ReflectGoal(T: Sc.ScaleTower, mu0: B.PosQ, f: Nat -> Nat, k0: Nat, q: ReflectBranch) -> Type:
  match q:
    case PastTail{n}: B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, Nat.add(k0, n)))
    case AtTarget{}: B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, f(k0)))
    case UpToTarget{k}: N.NatLe(k, f(k0)) -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, k))

type ReflectsPastData<-T: Sc.ScaleTower, -mu0: B.PosQ, -f: Nat -> Nat> is Type:
  MkReflectsPast{
    k0: Nat,
    reflect: @+q: ReflectBranch -> ReflectGoal(T, mu0, f, k0, q)
  }

def ReflectsPast(T: Sc.ScaleTower, mu0: B.PosQ, f: Nat -> Nat) -> Type:
  ReflectsPastData<T, mu0, f>

def IsScaleReflecting(T: Sc.ScaleTower) -> Type:
  B.PEx<&2, &0, B.PosQ, mu0 => @f: (Nat -> Nat) -> ReflectsPast(T, mu0, f)>

type ScaleReflectingTower is Type:
  MkScaleReflectingTower{tower: Sc.ScaleTower, reflecting: IsScaleReflecting(tower)}

def ScaleReflectingTower.tower(R: ScaleReflectingTower) -> Sc.ScaleTower:
  MkScaleReflectingTower{T, _} = R; T

def ScaleReflectingTower.reflecting(R: ScaleReflectingTower) -> IsScaleReflecting(ScaleReflectingTower.tower(R)):
  MkScaleReflectingTower{_, h} = R; h

# Any single `ReflectsPast(T, mu0, f)` already forces a full uniform continuum gap
# via coarse-graining monotonicity (`Sc.tail_continuum_gap_implies_full_continuum_gap`).
def reflects_past_implies_continuum_gap(~T: Sc.ScaleTower, +mu0: B.PosQ, -f: Nat -> Nat, r: ReflectsPast(T, mu0, f)) ->
  Sc.HasUniformContinuumGap(T):
  match r:
    case MkReflectsPast{+k0, refl}:
      Sc.tail_continuum_gap_implies_full_continuum_gap(~T, k0, B.ExIntro{mu0, +n => refl(PastTail{n})})

# Conversely, a tail floor from any threshold `k0` reflects past ANY growth function `f`.
def reflects_past_of_tail.at(~T: Sc.ScaleTower, +mu0: B.PosQ, +k0: Nat,
  hTail: @n: Nat -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, Nat.add(k0, n))), +j: Nat) ->
  B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, j)):
  Sc.tail_continuum_gap_implies_full_continuum_gap.at(~T, k0, mu0, hTail, j, N.nat_le_total(j, k0))

def reflects_past_of_tail.branch(~T: Sc.ScaleTower, +mu0: B.PosQ, f: Nat -> Nat, +k0: Nat,
  hTail: @n: Nat -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, Nat.add(k0, n))), +q: ReflectBranch) ->
  ReflectGoal(T, mu0, f, k0, q):
  match q:
    case PastTail{+n}: hTail(n)
    case AtTarget{}: reflects_past_of_tail.at(~T, mu0, k0, hTail, f(k0))
    case UpToTarget{+k}: _ => reflects_past_of_tail.at(~T, mu0, k0, hTail, k)

def reflects_past_of_tail(~T: Sc.ScaleTower, +mu0: B.PosQ, f: Nat -> Nat, +k0: Nat,
  hTail: @n: Nat -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, Nat.add(k0, n)))) ->
  ReflectsPast(T, mu0, f):
  MkReflectsPast{k0, +q => reflects_past_of_tail.branch(~T, mu0, f, k0, hTail, q)}

# Forward (`IsScaleReflecting(T) -> HasUniformContinuumGap(T)`): probing constant
# growth functions `f_k := _ => k` recovers the exact floor `mu0` at every scale `k`!
def scale_reflecting_to_continuum_gap.extract(-T: Sc.ScaleTower, +mu0: B.PosQ, +k: Nat,
  r: ReflectsPast(T, mu0, _ => k)) -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, k)):
  match r:
    case MkReflectsPast{_, refl}: refl(AtTarget{})

def scale_reflecting_to_continuum_gap.at(-T: Sc.ScaleTower, +mu0: B.PosQ,
  hrefl: @f: (Nat -> Nat) -> ReflectsPast(T, mu0, f), +k: Nat) ->
  B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, k)):
  scale_reflecting_to_continuum_gap.extract(T, mu0, k, hrefl(_ => k))

def scale_reflecting_to_continuum_gap(-T: Sc.ScaleTower, h: IsScaleReflecting(T)) ->
  Sc.HasUniformContinuumGap(T):
  match h:
    case B.ExIntro{+mu0, hrefl}: B.ExIntro{mu0, +k => scale_reflecting_to_continuum_gap.at(T, mu0, hrefl, k)}

# Reverse (`HasUniformContinuumGap(T) -> IsScaleReflecting(T)`), valid at ANY threshold `k0`.
def continuum_gap_reflects_from.branch(-T: Sc.ScaleTower, +mu0: B.PosQ, +k0: Nat, f: Nat -> Nat,
  hBound: @k: Nat -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, k)), +q: ReflectBranch) ->
  ReflectGoal(T, mu0, f, k0, q):
  match q:
    case PastTail{+n}: hBound(Nat.add(k0, n))
    case AtTarget{}: hBound(f(k0))
    case UpToTarget{+k}: _ => hBound(k)

def continuum_gap_reflects_from(-T: Sc.ScaleTower, +mu0: B.PosQ, +k0: Nat, f: Nat -> Nat,
  hBound: @k: Nat -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, k))) ->
  ReflectsPast(T, mu0, f):
  MkReflectsPast{k0, +q => continuum_gap_reflects_from.branch(T, mu0, k0, f, hBound, q)}

def continuum_gap_to_scale_reflecting(-T: Sc.ScaleTower, h: Sc.HasUniformContinuumGap(T)) ->
  IsScaleReflecting(T):
  match h:
    case B.ExIntro{+mu0, hBound}: B.ExIntro{mu0, f => continuum_gap_reflects_from(T, mu0, 0n, f, hBound)}

# THEOREM (DISSOLVED WOODIN REFLECTION EQUIVALENCE):
# `IsScaleReflecting(T) <-> Sc.HasUniformContinuumGap(T)` at zero axioms.
def scale_reflecting_iff_uniform_continuum_gap(-T: Sc.ScaleTower) ->
  FT.Iff<IsScaleReflecting(T), Sc.HasUniformContinuumGap(T)>:
  FT.Iff{h => scale_reflecting_to_continuum_gap(T, h), h => continuum_gap_to_scale_reflecting(T, h)}

def scale_reflecting_implies_all_finite_gaps(~T: Sc.ScaleTower, h: IsScaleReflecting(T)) ->
  Sc.HasAllFiniteGaps(T):
  Sc.uniform_continuum_gap_implies_all_finite_gaps(~T, scale_reflecting_to_continuum_gap(T, h))


# ----------------------------------------------------------------------------
# 2. Self-Reflecting Tower Endofunctor (`zoom_tower` & `ScaleShiftFunctor`)
# ----------------------------------------------------------------------------

# Zoomed sub-tower `zoom_tower(T, s)` with `gap_k := gap(T, k + s)`.
def zoom_tower(~T: Sc.ScaleTower, +s: Nat) -> Sc.ScaleTower:
  Sc.ScaleTower{
    +k => Sc.ScaleTower.gap(T, Nat.add(k, s)),
    +k => Sc.ScaleTower.gap_nonneg(T, Nat.add(k, s)),
    +k => Sc.ScaleTower.coarse_noninc(T, Nat.add(k, s))
  }

def zoom_zero_eq(~T: Sc.ScaleTower, +k: Nat) ->
  {Sc.ScaleTower.gap(zoom_tower(~T, 0n), k) == Sc.ScaleTower.gap(T, k) : B.Q}:
  Equal.cong(Nat, B.Q, t => Sc.ScaleTower.gap(T, t), Nat.add(k, 0n), k, N.nat_add_zero_r(k))

def zoom_comp_eq(~T: Sc.ScaleTower, +s1: Nat, +s2: Nat, +k: Nat) ->
  {Sc.ScaleTower.gap(zoom_tower(~zoom_tower(~T, s1), s2), k) == Sc.ScaleTower.gap(zoom_tower(~T, Nat.add(s1, s2)), k) : B.Q}:
  Equal.cong(Nat, B.Q, t => Sc.ScaleTower.gap(T, t), Nat.add(Nat.add(k, s2), s1), Nat.add(k, Nat.add(s1, s2)),
    Equal.trans(Nat, Nat.add(Nat.add(k, s2), s1), Nat.add(k, Nat.add(s2, s1)), Nat.add(k, Nat.add(s1, s2)),
      N.nat_add_assoc(k, s2, s1),
      Equal.cong(Nat, Nat, t => Nat.add(k, t), Nat.add(s2, s1), Nat.add(s1, s2), N.nat_add_comm(s2, s1))))

def zoom_preserves_all_finite_gaps(~T: Sc.ScaleTower, +s: Nat, h: Sc.HasAllFiniteGaps(T)) ->
  Sc.HasAllFiniteGaps(zoom_tower(~T, s)):
  +k => h(Nat.add(k, s))

def zoom_continuum_gap_fwd(~T: Sc.ScaleTower, +s: Nat, h: Sc.HasUniformContinuumGap(T)) ->
  Sc.HasUniformContinuumGap(zoom_tower(~T, s)):
  match h:
    case B.ExIntro{+mu0, hBound}: B.ExIntro{mu0, +k => hBound(Nat.add(k, s))}

def zoom_to_scale_shift_gap(~T: Sc.ScaleTower, +s: Nat, h: Sc.HasUniformContinuumGap(zoom_tower(~T, s))) ->
  Sc.HasUniformContinuumGap(Sc.scale_shift_tower(~T, s)):
  match h:
    case B.ExIntro{+mu0, hBound}:
      B.ExIntro{mu0, +k => B.Eq.subst(Nat, t => B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, t)),
        Nat.add(k, s), Nat.add(s, k), N.nat_add_comm(k, s), hBound(k))}

def zoom_continuum_gap_bwd(~T: Sc.ScaleTower, +s: Nat, h: Sc.HasUniformContinuumGap(zoom_tower(~T, s))) ->
  Sc.HasUniformContinuumGap(T):
  Sc.tail_continuum_gap_implies_full_continuum_gap(~T, s, zoom_to_scale_shift_gap(~T, s, h))

# Exact scale-reflection invariance under arbitrary zooming `k |-> k + s`:
def zoom_preserves_continuum_gap(~T: Sc.ScaleTower, +s: Nat) ->
  FT.Iff<Sc.HasUniformContinuumGap(T), Sc.HasUniformContinuumGap(zoom_tower(~T, s))>:
  FT.Iff{h => zoom_continuum_gap_fwd(~T, s, h), h => zoom_continuum_gap_bwd(~T, s, h)}

def zoom_preserves_scale_reflecting(~T: Sc.ScaleTower, +s: Nat) ->
  FT.Iff<IsScaleReflecting(T), IsScaleReflecting(zoom_tower(~T, s))>:
  FT.iff_trans(IsScaleReflecting(T), Sc.HasUniformContinuumGap(T), IsScaleReflecting(zoom_tower(~T, s)),
    scale_reflecting_iff_uniform_continuum_gap(T),
    FT.iff_trans(Sc.HasUniformContinuumGap(T), Sc.HasUniformContinuumGap(zoom_tower(~T, s)), IsScaleReflecting(zoom_tower(~T, s)),
      zoom_preserves_continuum_gap(~T, s),
      FT.iff_sym(IsScaleReflecting(zoom_tower(~T, s)), Sc.HasUniformContinuumGap(zoom_tower(~T, s)),
        scale_reflecting_iff_uniform_continuum_gap(zoom_tower(~T, s)))))

# Canonical `EC.EquiCat` induced by ANY `Sc.ScaleTower` (`State = Nat`, `phi(k) = gap(T, k)`,
# `Hom = coarse-graining shift m : Nat`), plus `ScaleShiftFunctor` endofunctor.
def towerEquiCat(~T: Sc.ScaleTower) -> EC.EquiCat:
  EC.EquiCat{
    EC.OneObj, _ => Nat, _ => k => Sc.ScaleTower.gap(T, k), _ => +k => Sc.ScaleTower.gap_nonneg(T, k),
    _ => _ => Nat, _ => _ => m => k => Nat.add(k, m), _ => 0n, _ => _ => _ => m2 => m1 => Nat.add(m1, m2),
    _ => +k => N.nat_add_zero_r(k),
    _ => _ => _ => +m2 => +m1 => +k => Equal.sym(Nat, Nat.add(Nat.add(k, m1), m2), Nat.add(k, Nat.add(m1, m2)), N.nat_add_assoc(k, m1, m2)),
    _ => _ => +m => +k => Sc.ScaleTower.coarse_noninc_steps(~T, k, m)
  }

def nat_add_right_comm(+k: Nat, +s: Nat, +m: Nat) ->
  {Nat.add(Nat.add(k, s), m) == Nat.add(Nat.add(k, m), s) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(k, s), m), Nat.add(k, Nat.add(s, m)), Nat.add(Nat.add(k, m), s),
    N.nat_add_assoc(k, s, m),
    Equal.trans(Nat, Nat.add(k, Nat.add(s, m)), Nat.add(k, Nat.add(m, s)), Nat.add(Nat.add(k, m), s),
      Equal.cong(Nat, Nat, t => Nat.add(k, t), Nat.add(s, m), Nat.add(m, s), N.nat_add_comm(s, m)),
      Equal.sym(Nat, Nat.add(Nat.add(k, m), s), Nat.add(k, Nat.add(m, s)), N.nat_add_assoc(k, m, s))))

def ScaleShiftFunctor(~T: Sc.ScaleTower, +s: Nat) -> EC.EquiFunctor<towerEquiCat(~T), towerEquiCat(~T)>:
  EC.EquiFunctor{
    A => A, _ => k => Nat.add(k, s), _ => _ => m => m,
    _ => +k => N.nat_add_zero_r(Nat.add(k, s)),
    _ => _ => +m => +k => nat_add_right_comm(k, s, m),
    _ => +k => Sc.ScaleTower.coarse_noninc_steps(~T, k, s)
  }

def scale_shift_to_zoom_functor(~T: Sc.ScaleTower, +s: Nat) ->
  EC.EquiFunctor<towerEquiCat(~T), towerEquiCat(~zoom_tower(~T, s))>:
  EC.EquiFunctor{
    A => A, _ => k => k, _ => _ => m => m,
    _ => +k => N.nat_add_zero_r(k), _ => _ => _ => _ => {==},
    _ => +k => Sc.ScaleTower.coarse_noninc_steps(~T, k, s)
  }


# ----------------------------------------------------------------------------
# 3. Constructive Lambek's Lemma & Initial Algebra Uniqueness (`EndoFixpoint`)
# ----------------------------------------------------------------------------

type EndoFunctor<-C: TC.ExtCat> is Type:
  EndoFunctor{
    onObj: TC.ExtCat.Obj(C) -> TC.ExtCat.Obj(C),
    onHom: @A: TC.ExtCat.Obj(C) -> @B: TC.ExtCat.Obj(C) -> TC.ExtCat.Hom(C, A, B) -> TC.ExtCat.Hom(C, onObj(A), onObj(B)),
    map_resp: @+A: TC.ExtCat.Obj(C) -> @+B: TC.ExtCat.Obj(C) -> @+f: TC.ExtCat.Hom(C, A, B) -> @+g: TC.ExtCat.Hom(C, A, B) ->
              TC.ExtCat.heq(C, A, B, f, g) -> TC.ExtCat.heq(C, onObj(A), onObj(B), onHom(A, B, f), onHom(A, B, g)),
    map_id: @+A: TC.ExtCat.Obj(C) -> TC.ExtCat.heq(C, onObj(A), onObj(A), onHom(A, A, TC.ExtCat.id(C, A)), TC.ExtCat.id(C, onObj(A))),
    map_comp: @+A: TC.ExtCat.Obj(C) -> @+B: TC.ExtCat.Obj(C) -> @+D: TC.ExtCat.Obj(C) ->
              @+g: TC.ExtCat.Hom(C, B, D) -> @+f: TC.ExtCat.Hom(C, A, B) ->
              TC.ExtCat.heq(C, onObj(A), onObj(D), onHom(A, D, TC.ExtCat.comp(C, A, B, D, g, f)),
                TC.ExtCat.comp(C, onObj(A), onObj(B), onObj(D), onHom(B, D, g), onHom(A, B, f)))
  }

def EndoFunctor.onObj(-C: TC.ExtCat, F: EndoFunctor<C>, A: TC.ExtCat.Obj(C)) -> TC.ExtCat.Obj(C): EndoFunctor{o, _, _, _, _} = F; o(A)
def EndoFunctor.onHom(-C: TC.ExtCat, F: EndoFunctor<C>, A: TC.ExtCat.Obj(C), B: TC.ExtCat.Obj(C), f: TC.ExtCat.Hom(C, A, B)) -> TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, A), EndoFunctor.onObj(C, F, B)): EndoFunctor{_, m, _, _, _} = F; m(A, B, f)
def EndoFunctor.map_resp(-C: TC.ExtCat, F: EndoFunctor<C>, +A: TC.ExtCat.Obj(C), +B: TC.ExtCat.Obj(C), +f: TC.ExtCat.Hom(C, A, B), +g: TC.ExtCat.Hom(C, A, B), e: TC.ExtCat.heq(C, A, B, f, g)) -> TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, A), EndoFunctor.onObj(C, F, B), EndoFunctor.onHom(C, F, A, B, f), EndoFunctor.onHom(C, F, A, B, g)): EndoFunctor{_, _, r, _, _} = F; r(A, B, f, g, e)
def EndoFunctor.map_id(-C: TC.ExtCat, F: EndoFunctor<C>, +A: TC.ExtCat.Obj(C)) -> TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, A), EndoFunctor.onObj(C, F, A), EndoFunctor.onHom(C, F, A, A, TC.ExtCat.id(C, A)), TC.ExtCat.id(C, EndoFunctor.onObj(C, F, A))): EndoFunctor{_, _, _, mi, _} = F; mi(A)
def EndoFunctor.map_comp(-C: TC.ExtCat, F: EndoFunctor<C>, +A: TC.ExtCat.Obj(C), +B: TC.ExtCat.Obj(C), +D: TC.ExtCat.Obj(C), +g: TC.ExtCat.Hom(C, B, D), +f: TC.ExtCat.Hom(C, A, B)) -> TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, A), EndoFunctor.onObj(C, F, D), EndoFunctor.onHom(C, F, A, D, TC.ExtCat.comp(C, A, B, D, g, f)), TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, A), EndoFunctor.onObj(C, F, B), EndoFunctor.onObj(C, F, D), EndoFunctor.onHom(C, F, B, D, g), EndoFunctor.onHom(C, F, A, B, f))): EndoFunctor{_, _, _, _, mc} = F; mc(A, B, D, g, f)

type InitialAlg<-C: TC.ExtCat, -F: EndoFunctor<C>> is Type:
  InitialAlg{
    carrier: TC.ExtCat.Obj(C),
    in_alg: TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, carrier), carrier),
    cata: @X: TC.ExtCat.Obj(C) -> TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, X), X) -> TC.ExtCat.Hom(C, carrier, X),
    cata_comm: @+X: TC.ExtCat.Obj(C) -> @+alg: TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, X), X) ->
               TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, carrier), X,
                 TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, carrier), carrier, X, cata(X, alg), in_alg),
                 TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, carrier), EndoFunctor.onObj(C, F, X), X, alg, EndoFunctor.onHom(C, F, carrier, X, cata(X, alg)))),
    cata_uniq: @+X: TC.ExtCat.Obj(C) -> @+alg: TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, X), X) -> @+h: TC.ExtCat.Hom(C, carrier, X) ->
               TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, carrier), X,
                 TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, carrier), carrier, X, h, in_alg),
                 TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, carrier), EndoFunctor.onObj(C, F, X), X, alg, EndoFunctor.onHom(C, F, carrier, X, h))) ->
               TC.ExtCat.heq(C, carrier, X, h, cata(X, alg))
  }

def InitialAlg.carrier(-C: TC.ExtCat, -F: EndoFunctor<C>, I: InitialAlg<C, F>) -> TC.ExtCat.Obj(C): InitialAlg{mu, _, _, _, _} = I; mu
def InitialAlg.in_alg(-C: TC.ExtCat, -F: EndoFunctor<C>, I: InitialAlg<C, F>) -> TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), InitialAlg.carrier(C, F, I)): InitialAlg{_, ina, _, _, _} = I; ina
def InitialAlg.cata(-C: TC.ExtCat, -F: EndoFunctor<C>, I: InitialAlg<C, F>, X: TC.ExtCat.Obj(C), alg: TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, X), X)) -> TC.ExtCat.Hom(C, InitialAlg.carrier(C, F, I), X): InitialAlg{_, _, c, _, _} = I; c(X, alg)
def InitialAlg.cata_comm(-C: TC.ExtCat, -F: EndoFunctor<C>, I: InitialAlg<C, F>, +X: TC.ExtCat.Obj(C), +alg: TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, X), X)) -> TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), X, TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), InitialAlg.carrier(C, F, I), X, InitialAlg.cata(C, F, I, X, alg), InitialAlg.in_alg(C, F, I)), TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), EndoFunctor.onObj(C, F, X), X, alg, EndoFunctor.onHom(C, F, InitialAlg.carrier(C, F, I), X, InitialAlg.cata(C, F, I, X, alg)))): InitialAlg{_, _, _, cc, _} = I; cc(X, alg)
def InitialAlg.cata_uniq(-C: TC.ExtCat, -F: EndoFunctor<C>, I: InitialAlg<C, F>, +X: TC.ExtCat.Obj(C), +alg: TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, X), X), +h: TC.ExtCat.Hom(C, InitialAlg.carrier(C, F, I), X), hh: TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), X, TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), InitialAlg.carrier(C, F, I), X, h, InitialAlg.in_alg(C, F, I)), TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), EndoFunctor.onObj(C, F, X), X, alg, EndoFunctor.onHom(C, F, InitialAlg.carrier(C, F, I), X, h)))) -> TC.ExtCat.heq(C, InitialAlg.carrier(C, F, I), X, h, InitialAlg.cata(C, F, I, X, alg)): InitialAlg{_, _, _, _, cu} = I; cu(X, alg, h, hh)

# Categorical endofunctor fixed point `F(obj) ≅ obj`
type EndoFixpoint<-C: TC.ExtCat, -F: EndoFunctor<C>> is Data:
  EndoFixpoint{obj: TC.ExtCat.Obj(C), iso: TC.ExtIso<C, EndoFunctor.onObj(C, F, obj), obj>}

# Composition of F-algebra homomorphisms is an F-algebra homomorphism.
def alg_hom_comp(~C: TC.ExtCat, ~F: EndoFunctor<C>, +A: TC.ExtCat.Obj(C), +B: TC.ExtCat.Obj(C), +D: TC.ExtCat.Obj(C),
  +a: TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, A), A), +b: TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, B), B), +d: TC.ExtCat.Hom(C, EndoFunctor.onObj(C, F, D), D),
  +f: TC.ExtCat.Hom(C, A, B), +g: TC.ExtCat.Hom(C, B, D),
  hf: TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, A), B, TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, A), A, B, f, a), TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, A), EndoFunctor.onObj(C, F, B), B, b, EndoFunctor.onHom(C, F, A, B, f))),
  hg: TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, B), D, TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, B), B, D, g, b), TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, B), EndoFunctor.onObj(C, F, D), D, d, EndoFunctor.onHom(C, F, B, D, g)))) ->
  TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, A), D, TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, A), A, D, TC.ExtCat.comp(C, A, B, D, g, f), a),
    TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, A), EndoFunctor.onObj(C, F, D), D, d, EndoFunctor.onHom(C, F, A, D, TC.ExtCat.comp(C, A, B, D, g, f)))):
  +fa = EndoFunctor.onObj(C, F, A); +fb = EndoFunctor.onObj(C, F, B); +fd = EndoFunctor.onObj(C, F, D)
  +ff = EndoFunctor.onHom(C, F, A, B, f); +fg = EndoFunctor.onHom(C, F, B, D, g)
  +gf = TC.ExtCat.comp(C, A, B, D, g, f); +fgf = EndoFunctor.onHom(C, F, A, D, gf)
  +p1 = TC.heq_trans3(~C, fa, D, TC.ExtCat.comp(C, fa, A, D, gf, a), TC.ExtCat.comp(C, fa, B, D, g, TC.ExtCat.comp(C, fa, A, B, f, a)),
    TC.ExtCat.comp(C, fa, B, D, g, TC.ExtCat.comp(C, fa, fb, B, b, ff)), TC.ExtCat.comp(C, fa, fb, D, TC.ExtCat.comp(C, fb, B, D, g, b), ff),
    TC.ExtCat.comp_assoc(C, fa, A, B, D, g, f, a),
    TC.comp_congr_r(~C, fa, B, D, g, TC.ExtCat.comp(C, fa, A, B, f, a), TC.ExtCat.comp(C, fa, fb, B, b, ff), hf),
    TC.ExtCat.heq_sym(C, fa, D, TC.ExtCat.comp(C, fa, fb, D, TC.ExtCat.comp(C, fb, B, D, g, b), ff), TC.ExtCat.comp(C, fa, B, D, g, TC.ExtCat.comp(C, fa, fb, B, b, ff)), TC.ExtCat.comp_assoc(C, fa, fb, B, D, g, b, ff)))
  +p2 = TC.heq_trans3(~C, fa, D, TC.ExtCat.comp(C, fa, fb, D, TC.ExtCat.comp(C, fb, B, D, g, b), ff),
    TC.ExtCat.comp(C, fa, fb, D, TC.ExtCat.comp(C, fb, fd, D, d, fg), ff), TC.ExtCat.comp(C, fa, fd, D, d, TC.ExtCat.comp(C, fa, fb, fd, fg, ff)), TC.ExtCat.comp(C, fa, fd, D, d, fgf),
    TC.comp_congr_l(~C, fa, fb, D, TC.ExtCat.comp(C, fb, B, D, g, b), TC.ExtCat.comp(C, fb, fd, D, d, fg), ff, hg),
    TC.ExtCat.comp_assoc(C, fa, fb, fd, D, d, fg, ff),
    TC.comp_congr_r(~C, fa, fd, D, d, TC.ExtCat.comp(C, fa, fb, fd, fg, ff), fgf, TC.ExtCat.heq_sym(C, fa, fd, fgf, TC.ExtCat.comp(C, fa, fb, fd, fg, ff), EndoFunctor.map_comp(C, F, A, B, D, g, f))))
  TC.ExtCat.heq_trans(C, fa, D, TC.ExtCat.comp(C, fa, A, D, gf, a), TC.ExtCat.comp(C, fa, fb, D, TC.ExtCat.comp(C, fb, B, D, g, b), ff), TC.ExtCat.comp(C, fa, fd, D, d, fgf), p1, p2)

# Any F-algebra endomorphism on an initial algebra equals the identity!
def initial_alg_endo_is_id(~C: TC.ExtCat, ~F: EndoFunctor<C>, ~I: InitialAlg<C, F>,
  +h: TC.ExtCat.Hom(C, InitialAlg.carrier(C, F, I), InitialAlg.carrier(C, F, I)),
  hh: TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), InitialAlg.carrier(C, F, I),
        TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), InitialAlg.carrier(C, F, I), InitialAlg.carrier(C, F, I), h, InitialAlg.in_alg(C, F, I)),
        TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), InitialAlg.carrier(C, F, I), InitialAlg.in_alg(C, F, I), EndoFunctor.onHom(C, F, InitialAlg.carrier(C, F, I), InitialAlg.carrier(C, F, I), h)))) ->
  TC.ExtCat.heq(C, InitialAlg.carrier(C, F, I), InitialAlg.carrier(C, F, I), h, TC.ExtCat.id(C, InitialAlg.carrier(C, F, I))):
  +mu = InitialAlg.carrier(C, F, I); +fmu = EndoFunctor.onObj(C, F, mu)
  +ina = InitialAlg.in_alg(C, F, I); +idm = TC.ExtCat.id(C, mu); +idfm = TC.ExtCat.id(C, fmu)
  +hid = TC.heq_trans3(~C, fmu, mu, TC.ExtCat.comp(C, fmu, mu, mu, idm, ina), ina, TC.ExtCat.comp(C, fmu, fmu, mu, ina, idfm),
    TC.ExtCat.comp(C, fmu, fmu, mu, ina, EndoFunctor.onHom(C, F, mu, mu, idm)),
    TC.ExtCat.id_left(C, fmu, mu, ina),
    TC.ExtCat.heq_sym(C, fmu, mu, TC.ExtCat.comp(C, fmu, fmu, mu, ina, idfm), ina, TC.ExtCat.id_right(C, fmu, mu, ina)),
    TC.comp_congr_r(~C, fmu, fmu, mu, ina, idfm, EndoFunctor.onHom(C, F, mu, mu, idm), TC.ExtCat.heq_sym(C, fmu, fmu, EndoFunctor.onHom(C, F, mu, mu, idm), idfm, EndoFunctor.map_id(C, F, mu))))
  TC.ExtCat.heq_trans(C, mu, mu, h, InitialAlg.cata(C, F, I, mu, ina), idm,
    InitialAlg.cata_uniq(C, F, I, mu, ina, h, hh),
    TC.ExtCat.heq_sym(C, mu, mu, idm, InitialAlg.cata(C, F, I, mu, ina), InitialAlg.cata_uniq(C, F, I, mu, ina, idm, hid)))

# THEOREM (CONSTRUCTIVE LAMBEK'S LEMMA):
# For ANY `C: TC.ExtCat`, ANY endofunctor `F`, and ANY initial F-algebra `(mu, in_alg)`,
# `in_alg : F(mu) -> mu` is a two-sided isomorphism `F(mu) ≅ mu`!
def lambek_initial_algebra_iso(~C: TC.ExtCat, ~F: EndoFunctor<C>, ~I: InitialAlg<C, F>) ->
  TC.ExtIso<C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I)), InitialAlg.carrier(C, F, I)>:
  +mu = InitialAlg.carrier(C, F, I); +fmu = EndoFunctor.onObj(C, F, mu); +ffmu = EndoFunctor.onObj(C, F, fmu)
  +ina = InitialAlg.in_alg(C, F, I); +fina = EndoFunctor.onHom(C, F, fmu, mu, ina)
  +outa = InitialAlg.cata(C, F, I, fmu, fina); +hout = InitialAlg.cata_comm(C, F, I, fmu, fina)
  +hin = TC.ExtCat.heq_refl(C, ffmu, mu, TC.ExtCat.comp(C, ffmu, fmu, mu, ina, fina))
  +in_out = TC.ExtCat.comp(C, mu, fmu, mu, ina, outa)
  +hfwd_bwd = initial_alg_endo_is_id(~C, ~F, ~I, in_out, alg_hom_comp(~C, ~F, mu, fmu, mu, ina, fina, ina, outa, ina, hout, hin))
  +hbwd_fwd = TC.ExtCat.heq_trans(C, fmu, fmu, TC.ExtCat.comp(C, fmu, mu, fmu, outa, ina),
    TC.ExtCat.comp(C, fmu, ffmu, fmu, fina, EndoFunctor.onHom(C, F, mu, fmu, outa)), TC.ExtCat.id(C, fmu), hout,
    TC.heq_trans3(~C, fmu, fmu, TC.ExtCat.comp(C, fmu, ffmu, fmu, fina, EndoFunctor.onHom(C, F, mu, fmu, outa)),
      EndoFunctor.onHom(C, F, mu, mu, in_out), EndoFunctor.onHom(C, F, mu, mu, TC.ExtCat.id(C, mu)), TC.ExtCat.id(C, fmu),
      TC.ExtCat.heq_sym(C, fmu, fmu, EndoFunctor.onHom(C, F, mu, mu, in_out), TC.ExtCat.comp(C, fmu, ffmu, fmu, fina, EndoFunctor.onHom(C, F, mu, fmu, outa)), EndoFunctor.map_comp(C, F, mu, fmu, mu, ina, outa)),
      EndoFunctor.map_resp(C, F, mu, mu, in_out, TC.ExtCat.id(C, mu), hfwd_bwd), EndoFunctor.map_id(C, F, mu)))
  TC.ExtIso{ina, outa, hbwd_fwd, hfwd_bwd}

def lambek_fixpoint(~C: TC.ExtCat, ~F: EndoFunctor<C>, ~I: InitialAlg<C, F>) -> EndoFixpoint<C, F>:
  EndoFixpoint{InitialAlg.carrier(C, F, I), lambek_initial_algebra_iso(~C, ~F, ~I)}

# THEOREM (UNIQUE ISOMORPHISM OF ANY TWO INITIAL F-ALGEBRAS):
type InitialAlgUniqueIso<-C: TC.ExtCat, -F: EndoFunctor<C>, -I1: InitialAlg<C, F>, -I2: InitialAlg<C, F>> is Type:
  InitialAlgUniqueIso{
    iso: TC.ExtIso<C, InitialAlg.carrier(C, F, I1), InitialAlg.carrier(C, F, I2)>,
    fwd_hom: TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I1)), InitialAlg.carrier(C, F, I2),
      TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I1)), InitialAlg.carrier(C, F, I1), InitialAlg.carrier(C, F, I2),
        InitialAlg.cata(C, F, I1, InitialAlg.carrier(C, F, I2), InitialAlg.in_alg(C, F, I2)), InitialAlg.in_alg(C, F, I1)),
      TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I1)), EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I2)), InitialAlg.carrier(C, F, I2),
        InitialAlg.in_alg(C, F, I2), EndoFunctor.onHom(C, F, InitialAlg.carrier(C, F, I1), InitialAlg.carrier(C, F, I2),
          InitialAlg.cata(C, F, I1, InitialAlg.carrier(C, F, I2), InitialAlg.in_alg(C, F, I2))))),
    fwd_unique: @+h: TC.ExtCat.Hom(C, InitialAlg.carrier(C, F, I1), InitialAlg.carrier(C, F, I2)) ->
      TC.ExtCat.heq(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I1)), InitialAlg.carrier(C, F, I2),
        TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I1)), InitialAlg.carrier(C, F, I1), InitialAlg.carrier(C, F, I2), h, InitialAlg.in_alg(C, F, I1)),
        TC.ExtCat.comp(C, EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I1)), EndoFunctor.onObj(C, F, InitialAlg.carrier(C, F, I2)), InitialAlg.carrier(C, F, I2),
          InitialAlg.in_alg(C, F, I2), EndoFunctor.onHom(C, F, InitialAlg.carrier(C, F, I1), InitialAlg.carrier(C, F, I2), h))) ->
      TC.ExtCat.heq(C, InitialAlg.carrier(C, F, I1), InitialAlg.carrier(C, F, I2), h, InitialAlg.cata(C, F, I1, InitialAlg.carrier(C, F, I2), InitialAlg.in_alg(C, F, I2)))
  }

def initial_algebra_unique_iso(~C: TC.ExtCat, ~F: EndoFunctor<C>, ~I1: InitialAlg<C, F>, ~I2: InitialAlg<C, F>) ->
  InitialAlgUniqueIso<C, F, I1, I2>:
  +mu1 = InitialAlg.carrier(C, F, I1); +in1 = InitialAlg.in_alg(C, F, I1)
  +mu2 = InitialAlg.carrier(C, F, I2); +in2 = InitialAlg.in_alg(C, F, I2)
  +fwd = InitialAlg.cata(C, F, I1, mu2, in2); +bwd = InitialAlg.cata(C, F, I2, mu1, in1)
  +hfwd = InitialAlg.cata_comm(C, F, I1, mu2, in2); +hbwd = InitialAlg.cata_comm(C, F, I2, mu1, in1)
  +hbf = initial_alg_endo_is_id(~C, ~F, ~I1, TC.ExtCat.comp(C, mu1, mu2, mu1, bwd, fwd), alg_hom_comp(~C, ~F, mu1, mu2, mu1, in1, in2, in1, fwd, bwd, hfwd, hbwd))
  +hfb = initial_alg_endo_is_id(~C, ~F, ~I2, TC.ExtCat.comp(C, mu2, mu1, mu2, fwd, bwd), alg_hom_comp(~C, ~F, mu2, mu1, mu2, in2, in1, in2, bwd, fwd, hbwd, hfwd))
  InitialAlgUniqueIso{TC.ExtIso{fwd, bwd, hbf, hfb}, hfwd, +h => hh => InitialAlg.cata_uniq(C, F, I1, mu2, in2, h, hh)}

# Concrete Non-Vacuity Witness in `TC.SetoidCat()`: Peano `F(X) = 1 + X`, `1 + N ≅ N`!
def peano_onObj(X: TC.TObj) -> TC.TObj: TC.TSum{TC.TOne{}, X}
def p_inl(+X: TC.TObj) -> TC.THom<TC.TOne{}, peano_onObj(X)>: TC.HInl{TC.TOne{}, X, {==}, {==}}
def p_inr(+X: TC.TObj) -> TC.THom<X, peano_onObj(X)>: TC.HInr{TC.TOne{}, X, {==}, {==}}
def p_zero() -> TC.THom<TC.TOne{}, TC.TNat{}>: TC.HZero{{==}, {==}}
def p_succ() -> TC.THom<TC.TNat{}, TC.TNat{}>: TC.HSucc{{==}, {==}}
def p_comp(+A: TC.TObj, +B: TC.TObj, +D: TC.TObj, +g: TC.THom<B, D>, +f: TC.THom<A, B>) -> TC.THom<A, D>: TC.HComp{B, g, f}

def peano_onHom(+A: TC.TObj, +B: TC.TObj, +f: TC.THom<A, B>) -> TC.THom<peano_onObj(A), peano_onObj(B)>:
  TC.HCopair{TC.TOne{}, A, {==}, p_inl(B), p_comp(A, B, peano_onObj(B), p_inr(B), f)}

def peano_map_resp(+A: TC.TObj, +B: TC.TObj, +f: TC.THom<A, B>, +g: TC.THom<A, B>, e: TC.THomEq<A, B, f, g>) ->
  TC.THomEq<peano_onObj(A), peano_onObj(B), peano_onHom(A, B, f), peano_onHom(A, B, g)>:
  +rf = p_comp(A, B, peano_onObj(B), p_inr(B), f); +rg = p_comp(A, B, peano_onObj(B), p_inr(B), g)
  +hl = TC.ExtCat.heq_trans(TC.SetoidCat(), TC.TOne{}, peano_onObj(B), p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(B), peano_onHom(A, B, f), p_inl(A)), p_inl(B),
    p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(B), peano_onHom(A, B, g), p_inl(A)), TC.ECopairL{A, p_inl(B), rf, {==}, {==}}, TC.ESym{TC.ECopairL{A, p_inl(B), rg, {==}, {==}}})
  +hr = TC.heq_trans3(~TC.SetoidCat(), A, peano_onObj(B), p_comp(A, peano_onObj(A), peano_onObj(B), peano_onHom(A, B, f), p_inr(A)), rf, rg,
    p_comp(A, peano_onObj(A), peano_onObj(B), peano_onHom(A, B, g), p_inr(A)),
    TC.ECopairR{TC.TOne{}, p_inl(B), rf, {==}, {==}}, TC.ECompCongr{B, p_inr(B), p_inr(B), f, g, {==}, {==}, TC.ERefl{{==}}, e}, TC.ESym{TC.ECopairR{TC.TOne{}, p_inl(B), rg, {==}, {==}}})
  TC.ECopairUniq{TC.TOne{}, A, {==}, hl, hr}

def peano_map_id(+A: TC.TObj) ->
  TC.THomEq<peano_onObj(A), peano_onObj(A), peano_onHom(A, A, TC.HId{{==}}), TC.HId{{==}}>:
  +ra = p_comp(A, A, peano_onObj(A), p_inr(A), TC.HId{{==}})
  +hl = TC.ExtCat.heq_trans(TC.SetoidCat(), TC.TOne{}, peano_onObj(A), p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(A), peano_onHom(A, A, TC.HId{{==}}), p_inl(A)), p_inl(A),
    p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(A), TC.HId{{==}}, p_inl(A)), TC.ECopairL{A, p_inl(A), ra, {==}, {==}}, TC.ESym{TC.EIdL{{==}}})
  +hr = TC.heq_trans3(~TC.SetoidCat(), A, peano_onObj(A), p_comp(A, peano_onObj(A), peano_onObj(A), peano_onHom(A, A, TC.HId{{==}}), p_inr(A)), ra, p_inr(A),
    p_comp(A, peano_onObj(A), peano_onObj(A), TC.HId{{==}}, p_inr(A)), TC.ECopairR{TC.TOne{}, p_inl(A), ra, {==}, {==}}, TC.EIdR{{==}}, TC.ESym{TC.EIdL{{==}}})
  TC.ECopairUniq{TC.TOne{}, A, {==}, hl, hr}

def peano_alg_f_inl(+A: TC.TObj, +X: TC.TObj, +alg: TC.THom<peano_onObj(X), X>, +h: TC.THom<A, X>) ->
  TC.THomEq<TC.TOne{}, X, p_comp(TC.TOne{}, peano_onObj(A), X, p_comp(peano_onObj(A), peano_onObj(X), X, alg, peano_onHom(A, X, h)), p_inl(A)),
    p_comp(TC.TOne{}, peano_onObj(X), X, alg, p_inl(X))>:
  +fh = peano_onHom(A, X, h)
  TC.ETrans{p_comp(TC.TOne{}, peano_onObj(X), X, alg, p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(X), fh, p_inl(A))),
    TC.EAssoc{peano_onObj(A), peano_onObj(X), alg, fh, p_inl(A), {==}, {==}},
    TC.ECompCongr{peano_onObj(X), alg, alg, p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(X), fh, p_inl(A)), p_inl(X), {==}, {==},
      TC.ERefl{{==}}, TC.ECopairL{A, p_inl(X), p_comp(A, X, peano_onObj(X), p_inr(X), h), {==}, {==}}}}

def peano_alg_f_inr(+A: TC.TObj, +X: TC.TObj, +alg: TC.THom<peano_onObj(X), X>, +h: TC.THom<A, X>) ->
  TC.THomEq<A, X, p_comp(A, peano_onObj(A), X, p_comp(peano_onObj(A), peano_onObj(X), X, alg, peano_onHom(A, X, h)), p_inr(A)),
    p_comp(A, X, X, p_comp(X, peano_onObj(X), X, alg, p_inr(X)), h)>:
  +fh = peano_onHom(A, X, h)
  TC.heq_trans3(~TC.SetoidCat(), A, X, p_comp(A, peano_onObj(A), X, p_comp(peano_onObj(A), peano_onObj(X), X, alg, fh), p_inr(A)),
    p_comp(A, peano_onObj(X), X, alg, p_comp(A, peano_onObj(A), peano_onObj(X), fh, p_inr(A))),
    p_comp(A, peano_onObj(X), X, alg, p_comp(A, X, peano_onObj(X), p_inr(X), h)), p_comp(A, X, X, p_comp(X, peano_onObj(X), X, alg, p_inr(X)), h),
    TC.EAssoc{peano_onObj(A), peano_onObj(X), alg, fh, p_inr(A), {==}, {==}},
    TC.ECompCongr{peano_onObj(X), alg, alg, p_comp(A, peano_onObj(A), peano_onObj(X), fh, p_inr(A)), p_comp(A, X, peano_onObj(X), p_inr(X), h), {==}, {==},
      TC.ERefl{{==}}, TC.ECopairR{TC.TOne{}, p_inl(X), p_comp(A, X, peano_onObj(X), p_inr(X), h), {==}, {==}}},
    TC.ESym{TC.EAssoc{X, peano_onObj(X), alg, p_inr(X), h, {==}, {==}}})

def peano_map_comp(+A: TC.TObj, +B: TC.TObj, +D: TC.TObj, +g: TC.THom<B, D>, +f: TC.THom<A, B>) ->
  TC.THomEq<peano_onObj(A), peano_onObj(D), peano_onHom(A, D, p_comp(A, B, D, g, f)), p_comp(peano_onObj(A), peano_onObj(B), peano_onObj(D), peano_onHom(B, D, g), peano_onHom(A, B, f))>:
  +ff = peano_onHom(A, B, f); +fg = peano_onHom(B, D, g); +gf = p_comp(A, B, D, g, f)
  +hl_r = TC.heq_trans3(~TC.SetoidCat(), TC.TOne{}, peano_onObj(D), p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(D), p_comp(peano_onObj(A), peano_onObj(B), peano_onObj(D), fg, ff), p_inl(A)),
    p_comp(TC.TOne{}, peano_onObj(B), peano_onObj(D), fg, p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(B), ff, p_inl(A))),
    p_comp(TC.TOne{}, peano_onObj(B), peano_onObj(D), fg, p_inl(B)), p_inl(D),
    TC.EAssoc{peano_onObj(A), peano_onObj(B), fg, ff, p_inl(A), {==}, {==}},
    TC.ECompCongr{peano_onObj(B), fg, fg, p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(B), ff, p_inl(A)), p_inl(B), {==}, {==}, TC.ERefl{{==}}, TC.ECopairL{A, p_inl(B), p_comp(A, B, peano_onObj(B), p_inr(B), f), {==}, {==}}},
    TC.ECopairL{B, p_inl(D), p_comp(B, D, peano_onObj(D), p_inr(D), g), {==}, {==}})
  +hl = TC.ExtCat.heq_trans(TC.SetoidCat(), TC.TOne{}, peano_onObj(D), p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(D), peano_onHom(A, D, gf), p_inl(A)), p_inl(D),
    p_comp(TC.TOne{}, peano_onObj(A), peano_onObj(D), p_comp(peano_onObj(A), peano_onObj(B), peano_onObj(D), fg, ff), p_inl(A)),
    TC.ECopairL{A, p_inl(D), p_comp(A, D, peano_onObj(D), p_inr(D), gf), {==}, {==}}, TC.ESym{hl_r})
  +hr_r1 = TC.ExtCat.heq_trans(TC.SetoidCat(), A, peano_onObj(D), p_comp(A, peano_onObj(A), peano_onObj(D), p_comp(peano_onObj(A), peano_onObj(B), peano_onObj(D), fg, ff), p_inr(A)),
    p_comp(A, peano_onObj(B), peano_onObj(D), fg, p_comp(A, peano_onObj(A), peano_onObj(B), ff, p_inr(A))), p_comp(A, peano_onObj(B), peano_onObj(D), fg, p_comp(A, B, peano_onObj(B), p_inr(B), f)),
    TC.EAssoc{peano_onObj(A), peano_onObj(B), fg, ff, p_inr(A), {==}, {==}},
    TC.ECompCongr{peano_onObj(B), fg, fg, p_comp(A, peano_onObj(A), peano_onObj(B), ff, p_inr(A)), p_comp(A, B, peano_onObj(B), p_inr(B), f), {==}, {==}, TC.ERefl{{==}}, TC.ECopairR{TC.TOne{}, p_inl(B), p_comp(A, B, peano_onObj(B), p_inr(B), f), {==}, {==}}})
  +hr_r2 = TC.heq_trans3(~TC.SetoidCat(), A, peano_onObj(D), p_comp(A, peano_onObj(B), peano_onObj(D), fg, p_comp(A, B, peano_onObj(B), p_inr(B), f)),
    p_comp(A, B, peano_onObj(D), p_comp(B, peano_onObj(B), peano_onObj(D), fg, p_inr(B)), f), p_comp(A, B, peano_onObj(D), p_comp(B, D, peano_onObj(D), p_inr(D), g), f), p_comp(A, D, peano_onObj(D), p_inr(D), gf),
    TC.ESym{TC.EAssoc{B, peano_onObj(B), fg, p_inr(B), f, {==}, {==}}},
    TC.ECompCongr{B, p_comp(B, peano_onObj(B), peano_onObj(D), fg, p_inr(B)), p_comp(B, D, peano_onObj(D), p_inr(D), g), f, f, {==}, {==}, TC.ECopairR{TC.TOne{}, p_inl(D), p_comp(B, D, peano_onObj(D), p_inr(D), g), {==}, {==}}, TC.ERefl{{==}}},
    TC.EAssoc{B, D, p_inr(D), g, f, {==}, {==}})
  +hr = TC.ExtCat.heq_trans(TC.SetoidCat(), A, peano_onObj(D), p_comp(A, peano_onObj(A), peano_onObj(D), peano_onHom(A, D, gf), p_inr(A)), p_comp(A, D, peano_onObj(D), p_inr(D), gf),
    p_comp(A, peano_onObj(A), peano_onObj(D), p_comp(peano_onObj(A), peano_onObj(B), peano_onObj(D), fg, ff), p_inr(A)),
    TC.ECopairR{TC.TOne{}, p_inl(D), p_comp(A, D, peano_onObj(D), p_inr(D), gf), {==}, {==}},
    TC.ESym{TC.ExtCat.heq_trans(TC.SetoidCat(), A, peano_onObj(D), p_comp(A, peano_onObj(A), peano_onObj(D), p_comp(peano_onObj(A), peano_onObj(B), peano_onObj(D), fg, ff), p_inr(A)), p_comp(A, peano_onObj(B), peano_onObj(D), fg, p_comp(A, B, peano_onObj(B), p_inr(B), f)), p_comp(A, D, peano_onObj(D), p_inr(D), gf), hr_r1, hr_r2)})
  TC.ECopairUniq{TC.TOne{}, A, {==}, hl, hr}

def peano_endofunctor() -> EndoFunctor<TC.SetoidCat()>:
  EndoFunctor{X => peano_onObj(X), +A => +B => +f => peano_onHom(A, B, f), +A => +B => +f => +g => e => peano_map_resp(A, B, f, g, e), +A => peano_map_id(A), +A => +B => +D => +g => +f => peano_map_comp(A, B, D, g, f)}

def peano_in_alg() -> TC.THom<peano_onObj(TC.TNat{}), TC.TNat{}>:
  TC.HCopair{TC.TOne{}, TC.TNat{}, {==}, p_zero(), p_succ()}

def peano_cata(+X: TC.TObj, +alg: TC.THom<peano_onObj(X), X>) -> TC.THom<TC.TNat{}, X>:
  TC.HRec{TC.TOne{}, {==}, {==}, p_comp(TC.TOne{}, peano_onObj(X), X, alg, p_inl(X)), p_comp(X, peano_onObj(X), X, alg, p_inr(X))}

def peano_cata_comm(+X: TC.TObj, +alg: TC.THom<peano_onObj(X), X>) ->
  TC.THomEq<peano_onObj(TC.TNat{}), X, p_comp(peano_onObj(TC.TNat{}), TC.TNat{}, X, peano_cata(X, alg), peano_in_alg()), p_comp(peano_onObj(TC.TNat{}), peano_onObj(X), X, alg, peano_onHom(TC.TNat{}, X, peano_cata(X, alg)))>:
  +z = p_comp(TC.TOne{}, peano_onObj(X), X, alg, p_inl(X)); +s = p_comp(X, peano_onObj(X), X, alg, p_inr(X)); +rc = peano_cata(X, alg)
  +hl_l = TC.heq_trans3(~TC.SetoidCat(), TC.TOne{}, X, p_comp(TC.TOne{}, peano_onObj(TC.TNat{}), X, p_comp(peano_onObj(TC.TNat{}), TC.TNat{}, X, rc, peano_in_alg()), p_inl(TC.TNat{})),
    p_comp(TC.TOne{}, TC.TNat{}, X, rc, p_comp(TC.TOne{}, peano_onObj(TC.TNat{}), TC.TNat{}, peano_in_alg(), p_inl(TC.TNat{}))), p_comp(TC.TOne{}, TC.TNat{}, X, rc, p_zero()), z,
    TC.EAssoc{peano_onObj(TC.TNat{}), TC.TNat{}, rc, peano_in_alg(), p_inl(TC.TNat{}), {==}, {==}},
    TC.ECompCongr{TC.TNat{}, rc, rc, p_comp(TC.TOne{}, peano_onObj(TC.TNat{}), TC.TNat{}, peano_in_alg(), p_inl(TC.TNat{})), p_zero(), {==}, {==}, TC.ERefl{{==}}, TC.ECopairL{TC.TNat{}, p_zero(), p_succ(), {==}, {==}}},
    TC.ERecZero{{==}, s, {==}})
  +hr_l = TC.heq_trans3(~TC.SetoidCat(), TC.TNat{}, X, p_comp(TC.TNat{}, peano_onObj(TC.TNat{}), X, p_comp(peano_onObj(TC.TNat{}), TC.TNat{}, X, rc, peano_in_alg()), p_inr(TC.TNat{})),
    p_comp(TC.TNat{}, TC.TNat{}, X, rc, p_comp(TC.TNat{}, peano_onObj(TC.TNat{}), TC.TNat{}, peano_in_alg(), p_inr(TC.TNat{}))), p_comp(TC.TNat{}, TC.TNat{}, X, rc, p_succ()), p_comp(TC.TNat{}, X, X, s, rc),
    TC.EAssoc{peano_onObj(TC.TNat{}), TC.TNat{}, rc, peano_in_alg(), p_inr(TC.TNat{}), {==}, {==}},
    TC.ECompCongr{TC.TNat{}, rc, rc, p_comp(TC.TNat{}, peano_onObj(TC.TNat{}), TC.TNat{}, peano_in_alg(), p_inr(TC.TNat{})), p_succ(), {==}, {==}, TC.ERefl{{==}}, TC.ECopairR{TC.TOne{}, p_zero(), p_succ(), {==}, {==}}},
    TC.ERecSucc{{==}, z, s, {==}, {==}})
  TC.ECopairUniq{TC.TOne{}, TC.TNat{}, {==}, TC.ETrans{z, hl_l, TC.ESym{peano_alg_f_inl(TC.TNat{}, X, alg, rc)}}, TC.ETrans{p_comp(TC.TNat{}, X, X, s, rc), hr_l, TC.ESym{peano_alg_f_inr(TC.TNat{}, X, alg, rc)}}}

def peano_cata_uniq(+X: TC.TObj, +alg: TC.THom<peano_onObj(X), X>, +h: TC.THom<TC.TNat{}, X>,
  +hh: TC.THomEq<peano_onObj(TC.TNat{}), X, p_comp(peano_onObj(TC.TNat{}), TC.TNat{}, X, h, peano_in_alg()), p_comp(peano_onObj(TC.TNat{}), peano_onObj(X), X, alg, peano_onHom(TC.TNat{}, X, h))>) ->
  TC.THomEq<TC.TNat{}, X, h, peano_cata(X, alg)>:
  +z = p_comp(TC.TOne{}, peano_onObj(X), X, alg, p_inl(X)); +s = p_comp(X, peano_onObj(X), X, alg, p_inr(X)); +fh = peano_onHom(TC.TNat{}, X, h)
  +hz1 = TC.heq_trans3(~TC.SetoidCat(), TC.TOne{}, X, p_comp(TC.TOne{}, TC.TNat{}, X, h, p_zero()), p_comp(TC.TOne{}, TC.TNat{}, X, h, p_comp(TC.TOne{}, peano_onObj(TC.TNat{}), TC.TNat{}, peano_in_alg(), p_inl(TC.TNat{}))),
    p_comp(TC.TOne{}, peano_onObj(TC.TNat{}), X, p_comp(peano_onObj(TC.TNat{}), TC.TNat{}, X, h, peano_in_alg()), p_inl(TC.TNat{})), p_comp(TC.TOne{}, peano_onObj(TC.TNat{}), X, p_comp(peano_onObj(TC.TNat{}), peano_onObj(X), X, alg, fh), p_inl(TC.TNat{})),
    TC.ECompCongr{TC.TNat{}, h, h, p_zero(), p_comp(TC.TOne{}, peano_onObj(TC.TNat{}), TC.TNat{}, peano_in_alg(), p_inl(TC.TNat{})), {==}, {==}, TC.ERefl{{==}}, TC.ESym{TC.ECopairL{TC.TNat{}, p_zero(), p_succ(), {==}, {==}}}},
    TC.ESym{TC.EAssoc{peano_onObj(TC.TNat{}), TC.TNat{}, h, peano_in_alg(), p_inl(TC.TNat{}), {==}, {==}}},
    TC.ECompCongr{peano_onObj(TC.TNat{}), p_comp(peano_onObj(TC.TNat{}), TC.TNat{}, X, h, peano_in_alg()), p_comp(peano_onObj(TC.TNat{}), peano_onObj(X), X, alg, fh), p_inl(TC.TNat{}), p_inl(TC.TNat{}), {==}, {==}, hh, TC.ERefl{{==}}})
  +hs1 = TC.heq_trans3(~TC.SetoidCat(), TC.TNat{}, X, p_comp(TC.TNat{}, TC.TNat{}, X, h, p_succ()), p_comp(TC.TNat{}, TC.TNat{}, X, h, p_comp(TC.TNat{}, peano_onObj(TC.TNat{}), TC.TNat{}, peano_in_alg(), p_inr(TC.TNat{}))),
    p_comp(TC.TNat{}, peano_onObj(TC.TNat{}), X, p_comp(peano_onObj(TC.TNat{}), TC.TNat{}, X, h, peano_in_alg()), p_inr(TC.TNat{})), p_comp(TC.TNat{}, peano_onObj(TC.TNat{}), X, p_comp(peano_onObj(TC.TNat{}), peano_onObj(X), X, alg, fh), p_inr(TC.TNat{})),
    TC.ECompCongr{TC.TNat{}, h, h, p_succ(), p_comp(TC.TNat{}, peano_onObj(TC.TNat{}), TC.TNat{}, peano_in_alg(), p_inr(TC.TNat{})), {==}, {==}, TC.ERefl{{==}}, TC.ESym{TC.ECopairR{TC.TOne{}, p_zero(), p_succ(), {==}, {==}}}},
    TC.ESym{TC.EAssoc{peano_onObj(TC.TNat{}), TC.TNat{}, h, peano_in_alg(), p_inr(TC.TNat{}), {==}, {==}}},
    TC.ECompCongr{peano_onObj(TC.TNat{}), p_comp(peano_onObj(TC.TNat{}), TC.TNat{}, X, h, peano_in_alg()), p_comp(peano_onObj(TC.TNat{}), peano_onObj(X), X, alg, fh), p_inr(TC.TNat{}), p_inr(TC.TNat{}), {==}, {==}, hh, TC.ERefl{{==}}})
  TC.ERecUniq{{==}, z, s, {==},
    TC.ETrans{p_comp(TC.TOne{}, peano_onObj(TC.TNat{}), X, p_comp(peano_onObj(TC.TNat{}), peano_onObj(X), X, alg, fh), p_inl(TC.TNat{})), hz1, peano_alg_f_inl(TC.TNat{}, X, alg, h)},
    TC.ETrans{p_comp(TC.TNat{}, peano_onObj(TC.TNat{}), X, p_comp(peano_onObj(TC.TNat{}), peano_onObj(X), X, alg, fh), p_inr(TC.TNat{})), hs1, peano_alg_f_inr(TC.TNat{}, X, alg, h)}}

def peano_initial_alg() -> InitialAlg<TC.SetoidCat(), peano_endofunctor()>:
  InitialAlg{TC.TNat{}, peano_in_alg(), +X => +alg => peano_cata(X, alg), +X => +alg => peano_cata_comm(X, alg), +X => +alg => +h => hh => peano_cata_uniq(X, alg, h, hh)}

def peano_lambek_fixpoint() -> EndoFixpoint<TC.SetoidCat(), peano_endofunctor()>:
  lambek_fixpoint(~TC.SetoidCat(), ~peano_endofunctor(), ~peano_initial_alg())

def peano_unique_self_iso() -> InitialAlgUniqueIso<TC.SetoidCat(), peano_endofunctor(), peano_initial_alg(), peano_initial_alg()>:
  initial_algebra_unique_iso(~TC.SetoidCat(), ~peano_endofunctor(), ~peano_initial_alg(), ~peano_initial_alg())


# ----------------------------------------------------------------------------
# 4. Concrete Reflecting Towers vs. Non-Reflecting Refutations (Anti-Vacuity)
# ----------------------------------------------------------------------------

# Every hierarchical K_4 RG tower (`r > 0`) IS scale-reflecting!
def k4_rg_is_scale_reflecting(+r: B.Q, +hr: B.Q.pos(r)) -> IsScaleReflecting(RG.k4_rg_tower(r, hr)):
  continuum_gap_to_scale_reflecting(RG.k4_rg_tower(r, hr), RG.k4_rg_has_uniform_gap(r, hr))

def k4_rg_reflecting_tower(+r: B.Q, +hr: B.Q.pos(r)) -> ScaleReflectingTower:
  MkScaleReflectingTower{RG.k4_rg_tower(r, hr), k4_rg_is_scale_reflecting(r, hr)}

# The `q = 163` constant-degree expander continuum tower (`CDT.ton_const_degree_continuum_gap`)
# IS scale-reflecting across EVERY growth function `f : Nat -> Nat`!
def const_degree_q163_tower() -> Sc.ScaleTower:
  CDT.ConstDegreeTowerCert.scale_tower(CDT.ton_const_degree_continuum_tower())

def const_degree_q163_is_scale_reflecting() -> IsScaleReflecting(const_degree_q163_tower()):
  continuum_gap_to_scale_reflecting(const_degree_q163_tower(), CDT.ton_const_degree_continuum_gap())

def const_degree_q163_reflecting_tower() -> ScaleReflectingTower:
  MkScaleReflectingTower{const_degree_q163_tower(), const_degree_q163_is_scale_reflecting()}

# Anti-Vacuity Refutation 1: Additive hierarchical K_4 tower FAILS scale-reflection
# even though it has strictly positive finite gaps at every scale `k : Nat`!
def additive_tower_not_scale_reflecting(+c: B.Q, +hc: B.Q.pos(c)) ->
  B.Not(IsScaleReflecting(RG.k4_additive_tower(c, hc))):
  h => RG.k4_additive_tower_no_continuum_gap(c, hc)(scale_reflecting_to_continuum_gap(RG.k4_additive_tower(c, hc), h))

def additive_tower_finite_but_non_reflecting(+c: B.Q, +hc: B.Q.pos(c)) ->
  B.PAnd<&0, &0, Sc.HasAllFiniteGaps(RG.k4_additive_tower(c, hc)), B.Not(IsScaleReflecting(RG.k4_additive_tower(c, hc)))>:
  B.AndIntro{RG.k4_additive_tower_has_all_finite_gaps(c, hc), additive_tower_not_scale_reflecting(c, hc)}

# Anti-Vacuity Refutation 2: Barrier 3's vanishing tower FAILS scale-reflection,
# refuting the naive leap `HasAllFiniteGaps(T) -> IsScaleReflecting(T)`!
def vanishing_tower_not_scale_reflecting() -> B.Not(IsScaleReflecting(Sc.vanishingGapTower())):
  h => Sc.vanishingGapTower_no_continuum_gap()(scale_reflecting_to_continuum_gap(Sc.vanishingGapTower(), h))

def barrier3_refutes_naive_reflection(
  hImp: @T: Sc.ScaleTower -> Sc.HasAllFiniteGaps(T) -> IsScaleReflecting(T)
) -> Empty:
  vanishing_tower_not_scale_reflecting()(hImp(Sc.vanishingGapTower(), Sc.vanishingGapTower_has_all_finite_gaps()))

# Combined Strict Separation Theorem: reflecting RG towers vs. collapsing finite-gap towers
def scale_reflection_strict_separation(+p: B.Q, +hp: B.Q.pos(p)) ->
  B.PAnd<&0, &0, IsScaleReflecting(RG.k4_rg_tower(p, hp)),
    B.PAnd<&0, &0, Sc.HasAllFiniteGaps(RG.k4_additive_tower(p, hp)), B.Not(IsScaleReflecting(RG.k4_additive_tower(p, hp)))>>:
  B.AndIntro{k4_rg_is_scale_reflecting(p, hp), additive_tower_finite_but_non_reflecting(p, hp)}


# ----------------------------------------------------------------------------
# 5. Master Certificate (`ScaleReflectionCert`) & Zero-Axiom Witness
# ----------------------------------------------------------------------------

type ScaleReflectionCert is Type:
  MkScaleReflectionCert{
    scale_reflecting_equiv: @-T: Sc.ScaleTower -> FT.Iff<IsScaleReflecting(T), Sc.HasUniformContinuumGap(T)>,
    k4_rg_reflects: @+r: B.Q -> @+hr: B.Q.pos(r) -> IsScaleReflecting(RG.k4_rg_tower(r, hr)),
    const_degree_q163_reflects: IsScaleReflecting(const_degree_q163_tower()),
    const_degree_q163_zoom_inv: @+s: Nat -> FT.Iff<Sc.HasUniformContinuumGap(const_degree_q163_tower()), Sc.HasUniformContinuumGap(zoom_tower(~const_degree_q163_tower(), s))>,
    const_degree_q163_zoom_reflect: @+s: Nat -> FT.Iff<IsScaleReflecting(const_degree_q163_tower()), IsScaleReflecting(zoom_tower(~const_degree_q163_tower(), s))>,
    const_degree_q163_shift_functor: @+s: Nat -> EC.EquiFunctor<towerEquiCat(~const_degree_q163_tower()), towerEquiCat(~const_degree_q163_tower())>,
    additive_not_reflecting: @+c: B.Q -> @+hc: B.Q.pos(c) -> B.PAnd<&0, &0, Sc.HasAllFiniteGaps(RG.k4_additive_tower(c, hc)), B.Not(IsScaleReflecting(RG.k4_additive_tower(c, hc)))>,
    barrier3_no_naive_reflection: (@T: Sc.ScaleTower -> Sc.HasAllFiniteGaps(T) -> IsScaleReflecting(T)) -> Empty,
    peano_lambek_fixpoint_iso: EndoFixpoint<TC.SetoidCat(), peano_endofunctor()>,
    peano_initial_unique_iso: InitialAlgUniqueIso<TC.SetoidCat(), peano_endofunctor(), peano_initial_alg(), peano_initial_alg()>
  }

def ton_scale_reflection() -> ScaleReflectionCert:
  MkScaleReflectionCert{
    T => scale_reflecting_iff_uniform_continuum_gap(T),
    +r => +hr => k4_rg_is_scale_reflecting(r, hr),
    const_degree_q163_is_scale_reflecting(),
    +s => zoom_preserves_continuum_gap(~const_degree_q163_tower(), s),
    +s => zoom_preserves_scale_reflecting(~const_degree_q163_tower(), s),
    +s => ScaleShiftFunctor(~const_degree_q163_tower(), s),
    +c => +hc => additive_tower_finite_but_non_reflecting(c, hc),
    hImp => barrier3_refutes_naive_reflection(hImp),
    peano_lambek_fixpoint(),
    peano_unique_self_iso()
  }
