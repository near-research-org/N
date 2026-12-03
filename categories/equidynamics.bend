import Base
import ./rationals.bend as B
import ./polynomials.bend as R

# ============================================================================
# Theory of N — Parallel Pillar: Abstract Equidynamics Category (`categories/equidynamics.bend`)
#
# Zero axioms, zero `?TODO`, zero `@unsafe`, mandatory termination.
# Complete migration of `ToN/Kernel/EquiCat.lean`:
#   1. `OneObj`, `EquiCat` + accessors, `catErased`, `catErased_nonneg`,
#      `catErased_id_zero`, `erasure_comp_additive`.
#   2. `EquiIso` + accessors, `iso_forces_zero_erasure`,
#      Categorical Arrow of Time (`strict_erasure_forbids_inverse`).
#   3. Coarse-graining / renormalization functors (`EquiFunctor` + accessors,
#      `equiFunctor_id`, `equiFunctor_comp`).
#   4. Universal lift: every `B.Governed<A>` world IS automatically an `EquiCat`
#      (`GovernedHom`, `governedToEquiCat`, `governed_iso_zero_erasure`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Singleton Object (`OneObj`) & Abstract Equidynamics Category (`EquiCat`)
# ----------------------------------------------------------------------------

type OneObj is Data:
  Star{}

def OneObj.eq_star(s: OneObj) -> {Star{} == s : OneObj}:
  match s:
    case Star{}:
      {==}

type EquiCat is Type:
  EquiCat{
    Obj: Data,
    State: Obj -> Data,
    phi: @A: Obj -> State(A) -> B.Q,
    phi_nonneg: @A: Obj -> @s: State(A) -> B.Q.nonneg(phi(A, s)),
    Hom: Obj -> Obj -> Data,
    apply: @A: Obj -> @B: Obj -> Hom(A, B) -> State(A) -> State(B),
    id: @A: Obj -> Hom(A, A),
    comp: @A: Obj -> @B: Obj -> @D: Obj -> Hom(B, D) -> Hom(A, B) -> Hom(A, D),
    id_apply: @A: Obj -> @s: State(A) -> {apply(A, A, id(A), s) == s : State(A)},
    comp_apply: @A: Obj -> @B: Obj -> @D: Obj -> @g: Hom(B, D) -> @f: Hom(A, B) -> @s: State(A) ->
                  {apply(A, D, comp(A, B, D, g, f), s) == apply(B, D, g, apply(A, B, f, s)) : State(D)},
    no_free_lunch: @A: Obj -> @B: Obj -> @f: Hom(A, B) -> @s: State(A) ->
                     B.Q.le(phi(B, apply(A, B, f, s)), phi(A, s))
  }

def EquiCat.Obj(C: EquiCat) -> Data:
  match C:
    case EquiCat{Obj, _, _, _, _, _, _, _, _, _, _}:
      Obj

def EquiCat.State(C: EquiCat, A: EquiCat.Obj(C)) -> Data:
  match C:
    case EquiCat{_, State, _, _, _, _, _, _, _, _, _}:
      State(A)

def EquiCat.phi(C: EquiCat, A: EquiCat.Obj(C), s: EquiCat.State(C, A)) -> B.Q:
  match C:
    case EquiCat{_, _, phi, _, _, _, _, _, _, _, _}:
      phi(A, s)

def EquiCat.phi_nonneg(C: EquiCat, +A: EquiCat.Obj(C), +s: EquiCat.State(C, A)) -> B.Q.nonneg(EquiCat.phi(C, A, s)):
  match C:
    case EquiCat{_, _, _, phi_nonneg, _, _, _, _, _, _, _}:
      phi_nonneg(A, s)

def EquiCat.Hom(C: EquiCat, A: EquiCat.Obj(C), B: EquiCat.Obj(C)) -> Data:
  match C:
    case EquiCat{_, _, _, _, Hom, _, _, _, _, _, _}:
      Hom(A, B)

def EquiCat.apply(C: EquiCat, A: EquiCat.Obj(C), B: EquiCat.Obj(C), f: EquiCat.Hom(C, A, B), s: EquiCat.State(C, A)) -> EquiCat.State(C, B):
  match C:
    case EquiCat{_, _, _, _, _, apply, _, _, _, _, _}:
      apply(A, B, f, s)

def EquiCat.id(C: EquiCat, A: EquiCat.Obj(C)) -> EquiCat.Hom(C, A, A):
  match C:
    case EquiCat{_, _, _, _, _, _, id, _, _, _, _}:
      id(A)

def EquiCat.comp(C: EquiCat, A: EquiCat.Obj(C), B: EquiCat.Obj(C), D: EquiCat.Obj(C), g: EquiCat.Hom(C, B, D), f: EquiCat.Hom(C, A, B)) -> EquiCat.Hom(C, A, D):
  match C:
    case EquiCat{_, _, _, _, _, _, _, comp, _, _, _}:
      comp(A, B, D, g, f)

def EquiCat.id_apply(C: EquiCat, +A: EquiCat.Obj(C), +s: EquiCat.State(C, A)) -> {EquiCat.apply(C, A, A, EquiCat.id(C, A), s) == s : EquiCat.State(C, A)}:
  match C:
    case EquiCat{_, _, _, _, _, _, _, _, id_apply, _, _}:
      id_apply(A, s)

def EquiCat.comp_apply(
  C: EquiCat,
  +A: EquiCat.Obj(C),
  +B: EquiCat.Obj(C),
  +D: EquiCat.Obj(C),
  +g: EquiCat.Hom(C, B, D),
  +f: EquiCat.Hom(C, A, B),
  +s: EquiCat.State(C, A)
) -> {EquiCat.apply(C, A, D, EquiCat.comp(C, A, B, D, g, f), s) == EquiCat.apply(C, B, D, g, EquiCat.apply(C, A, B, f, s)) : EquiCat.State(C, D)}:
  match C:
    case EquiCat{_, _, _, _, _, _, _, _, _, comp_apply, _}:
      comp_apply(A, B, D, g, f, s)

def EquiCat.no_free_lunch(
  C: EquiCat,
  +A: EquiCat.Obj(C),
  +B: EquiCat.Obj(C),
  +f: EquiCat.Hom(C, A, B),
  +s: EquiCat.State(C, A)
) -> B.Q.le(EquiCat.phi(C, B, EquiCat.apply(C, A, B, f, s)), EquiCat.phi(C, A, s)):
  match C:
    case EquiCat{_, _, _, _, _, _, _, _, _, _, no_free_lunch}:
      no_free_lunch(A, B, f, s)

# ----------------------------------------------------------------------------
# 2. Erasure Functional (`catErased`) & Functorial Additivity
# ----------------------------------------------------------------------------

def catErased(
  ~C: EquiCat,
  +A: EquiCat.Obj(C),
  +B: EquiCat.Obj(C),
  f: EquiCat.Hom(C, A, B),
  +s: EquiCat.State(C, A)
) -> B.Q:
  B.Q.sub(EquiCat.phi(C, A, s), EquiCat.phi(C, B, EquiCat.apply(C, A, B, f, s)))

def catErased_nonneg(
  ~C: EquiCat,
  +A: EquiCat.Obj(C),
  +B: EquiCat.Obj(C),
  +f: EquiCat.Hom(C, A, B),
  +s: EquiCat.State(C, A)
) -> B.Q.nonneg(catErased(~C, A, B, f, s)):
  B.Q.nonneg_sub_of_le(
    EquiCat.phi(C, B, EquiCat.apply(C, A, B, f, s)),
    EquiCat.phi(C, A, s),
    EquiCat.no_free_lunch(C, A, B, f, s))

def catErased_id_zero(
  ~C: EquiCat,
  +A: EquiCat.Obj(C),
  +s: EquiCat.State(C, A)
) -> B.Q.eq(catErased(~C, A, A, EquiCat.id(C, A), s), B.Q.zero()):
  +p0 = EquiCat.phi(C, A, s)
  e = Equal.sym(EquiCat.State(C, A), EquiCat.apply(C, A, A, EquiCat.id(C, A), s), s, EquiCat.id_apply(C, A, s))
  %e : B.Q.eq(B.Q.sub(p0, EquiCat.phi(C, A, _)), B.Q.zero())
  B.Q.add_neg_self(p0)

# Functoriality of erasure under sequential composition:
# ΔΦ(g ∘ f; s) ≃ ΔΦ(f; s) + ΔΦ(g; f(s))
def erasure_comp_additive(
  ~C: EquiCat,
  +A: EquiCat.Obj(C),
  +B: EquiCat.Obj(C),
  +D: EquiCat.Obj(C),
  +g: EquiCat.Hom(C, B, D),
  +f: EquiCat.Hom(C, A, B),
  +s: EquiCat.State(C, A)
) -> B.Q.eq(
  catErased(~C, A, D, EquiCat.comp(C, A, B, D, g, f), s),
  B.Q.add(catErased(~C, A, B, f, s), catErased(~C, B, D, g, EquiCat.apply(C, A, B, f, s)))
):
  +fs = EquiCat.apply(C, A, B, f, s)
  +gfs = EquiCat.apply(C, B, D, g, fs)
  +p0 = EquiCat.phi(C, A, s)
  +p1 = EquiCat.phi(C, B, fs)
  +p2 = EquiCat.phi(C, D, gfs)
  e = Equal.sym(EquiCat.State(C, D), EquiCat.apply(C, A, D, EquiCat.comp(C, A, B, D, g, f), s), gfs, EquiCat.comp_apply(C, A, B, D, g, f, s))
  %e : B.Q.eq(B.Q.sub(p0, EquiCat.phi(C, D, _)), B.Q.add(B.Q.sub(p0, p1), B.Q.sub(p1, p2)))
  +np1 = B.Q.neg(p1)
  +np2 = B.Q.neg(p2)
  # (p0 + -p1) + (p1 + -p2) = p0 + (-p1 + (p1 + -p2)) = p0 + ((-p1 + p1) + -p2) = p0 + (0 + -p2) = p0 + -p2
  s1 = B.Q.add_assoc(p0, np1, B.Q.sub(p1, p2))
  s2 = B.Q.add_congr(p0, p0, B.Q.add(np1, B.Q.sub(p1, p2)), B.Q.add(B.Q.add(np1, p1), np2), B.Q.eq_refl(p0),
    B.Q.eq_sym(B.Q.add(B.Q.add(np1, p1), np2), B.Q.add(np1, B.Q.add(p1, np2)), B.Q.add_assoc(np1, p1, np2)))
  s3 = B.Q.add_congr(p0, p0, B.Q.add(B.Q.add(np1, p1), np2), B.Q.add(B.Q.zero(), np2), B.Q.eq_refl(p0),
    B.Q.add_congr(B.Q.add(np1, p1), B.Q.zero(), np2, np2, B.Q.neg_add_self(p1), B.Q.eq_refl(np2)))
  s4 = B.Q.add_congr(p0, p0, B.Q.add(B.Q.zero(), np2), np2, B.Q.eq_refl(p0), B.Q.add_zero_l(np2))
  hRev = B.Q.eq_trans(
    B.Q.add(B.Q.sub(p0, p1), B.Q.sub(p1, p2)),
    B.Q.add(p0, B.Q.add(np1, B.Q.sub(p1, p2))),
    B.Q.sub(p0, p2),
    s1,
    B.Q.eq_trans(
      B.Q.add(p0, B.Q.add(np1, B.Q.sub(p1, p2))),
      B.Q.add(p0, B.Q.add(B.Q.add(np1, p1), np2)),
      B.Q.sub(p0, p2),
      s2,
      B.Q.eq_trans(
        B.Q.add(p0, B.Q.add(B.Q.add(np1, p1), np2)),
        B.Q.add(p0, B.Q.add(B.Q.zero(), np2)),
        B.Q.sub(p0, p2),
        s3,
        s4)))
  B.Q.eq_sym(B.Q.add(B.Q.sub(p0, p1), B.Q.sub(p1, p2)), B.Q.sub(p0, p2), hRev)

# ----------------------------------------------------------------------------
# 3. Reversible Exchanges (`EquiIso`) & Categorical Arrow of Time
# ----------------------------------------------------------------------------

type EquiIso<-C: EquiCat, -A: EquiCat.Obj(C), -B: EquiCat.Obj(C)> is Type:
  EquiIso{
    fwd: EquiCat.Hom(C, A, B),
    bwd: EquiCat.Hom(C, B, A),
    bwd_fwd: @s: EquiCat.State(C, A) -> {EquiCat.apply(C, B, A, bwd, EquiCat.apply(C, A, B, fwd, s)) == s : EquiCat.State(C, A)},
    fwd_bwd: @t: EquiCat.State(C, B) -> {EquiCat.apply(C, A, B, fwd, EquiCat.apply(C, B, A, bwd, t)) == t : EquiCat.State(C, B)}
  }

def EquiIso.fwd(-C: EquiCat, -A: EquiCat.Obj(C), -B: EquiCat.Obj(C), E: EquiIso<C, A, B>) -> EquiCat.Hom(C, A, B):
  match E:
    case EquiIso{fwd, _, _, _}:
      fwd

def EquiIso.bwd(-C: EquiCat, -A: EquiCat.Obj(C), -B: EquiCat.Obj(C), E: EquiIso<C, A, B>) -> EquiCat.Hom(C, B, A):
  match E:
    case EquiIso{_, bwd, _, _}:
      bwd

def EquiIso.bwd_fwd(
  -C: EquiCat,
  -A: EquiCat.Obj(C),
  -B: EquiCat.Obj(C),
  E: EquiIso<C, A, B>,
  +s: EquiCat.State(C, A)
) -> {EquiCat.apply(C, B, A, EquiIso.bwd(C, A, B, E), EquiCat.apply(C, A, B, EquiIso.fwd(C, A, B, E), s)) == s : EquiCat.State(C, A)}:
  match E:
    case EquiIso{_, _, bwd_fwd, _}:
      bwd_fwd(s)

def EquiIso.fwd_bwd(
  -C: EquiCat,
  -A: EquiCat.Obj(C),
  -B: EquiCat.Obj(C),
  E: EquiIso<C, A, B>,
  +t: EquiCat.State(C, B)
) -> {EquiCat.apply(C, A, B, EquiIso.fwd(C, A, B, E), EquiCat.apply(C, B, A, EquiIso.bwd(C, A, B, E), t)) == t : EquiCat.State(C, B)}:
  match E:
    case EquiIso{_, _, _, fwd_bwd}:
      fwd_bwd(t)

# Every invertible exchange in an `EquiCat` has zero erasure (`ΔΦ = 0`).
def iso_forces_zero_erasure(
  ~C: EquiCat,
  +A: EquiCat.Obj(C),
  +B: EquiCat.Obj(C),
  E: EquiIso<C, A, B>,
  +s: EquiCat.State(C, A)
) -> B.Q.eq(catErased(~C, A, B, EquiIso.fwd(C, A, B, E), s), B.Q.zero()):
  match E:
    case EquiIso{+fwd, +bwd, bwd_fwd, _}:
      +fs = EquiCat.apply(C, A, B, fwd, s)
      +gfs = EquiCat.apply(C, B, A, bwd, fs)
      +p0 = EquiCat.phi(C, A, s)
      +p1 = EquiCat.phi(C, B, fs)
      h1 = EquiCat.no_free_lunch(C, A, B, fwd, s)
      h2Raw = EquiCat.no_free_lunch(C, B, A, bwd, fs)
      h2 = B.Eq.subst(EquiCat.State(C, A), x => B.Q.le(EquiCat.phi(C, A, x), p1), gfs, s, bwd_fwd(s), h2Raw)
      hEq = B.Q.le_antisymm(p1, p0, h1, h2)
      B.Q.eq_trans(
        B.Q.sub(p0, p1),
        B.Q.sub(p0, p0),
        B.Q.zero(),
        B.Q.sub_congr(p0, p0, p1, p0, B.Q.eq_refl(p0), hEq),
        B.Q.add_neg_self(p0))

# Categorical Arrow of Time: strict surplus drop forbids any inverse morphism.
def strict_erasure_forbids_inverse.go(
  ~C: EquiCat,
  +A: EquiCat.Obj(C),
  +B: EquiCat.Obj(C),
  +f: EquiCat.Hom(C, A, B),
  +s: EquiCat.State(C, A),
  hDrop: B.Q.lt(EquiCat.phi(C, B, EquiCat.apply(C, A, B, f, s)), EquiCat.phi(C, A, s)),
  ex: B.PEx<&2, &1, EquiCat.Hom(C, B, A), g => @x: EquiCat.State(C, A) -> {EquiCat.apply(C, B, A, g, EquiCat.apply(C, A, B, f, x)) == x : EquiCat.State(C, A)}>
) -> Empty:
  match ex:
    case B.ExIntro{+g, hGF}:
      +fs = EquiCat.apply(C, A, B, f, s)
      +gfs = EquiCat.apply(C, B, A, g, fs)
      +p0 = EquiCat.phi(C, A, s)
      +p1 = EquiCat.phi(C, B, fs)
      hNFL = EquiCat.no_free_lunch(C, B, A, g, fs)
      hS = B.Eq.subst(EquiCat.State(C, A), x => B.Q.le(EquiCat.phi(C, A, x), p1), gfs, s, hGF(s), hNFL)
      B.Q.lt_not_le(p1, p0, hDrop, hS)

def strict_erasure_forbids_inverse(
  ~C: EquiCat,
  +A: EquiCat.Obj(C),
  +B: EquiCat.Obj(C),
  +f: EquiCat.Hom(C, A, B),
  +s: EquiCat.State(C, A),
  hDrop: B.Q.lt(EquiCat.phi(C, B, EquiCat.apply(C, A, B, f, s)), EquiCat.phi(C, A, s))
) -> B.Not(B.PEx<&2, &1, EquiCat.Hom(C, B, A), g => @x: EquiCat.State(C, A) -> {EquiCat.apply(C, B, A, g, EquiCat.apply(C, A, B, f, x)) == x : EquiCat.State(C, A)}>):
  ex => strict_erasure_forbids_inverse.go(~C, A, B, f, s, hDrop, ex)

# ----------------------------------------------------------------------------
# 4. Coarse-Graining / Renormalization Functors (`EquiFunctor`)
# ----------------------------------------------------------------------------

type EquiFunctor<-C: EquiCat, -D: EquiCat> is Type:
  EquiFunctor{
    mapObj: EquiCat.Obj(C) -> EquiCat.Obj(D),
    mapState: @A: EquiCat.Obj(C) -> EquiCat.State(C, A) -> EquiCat.State(D, mapObj(A)),
    mapHom: @A: EquiCat.Obj(C) -> @B: EquiCat.Obj(C) -> EquiCat.Hom(C, A, B) -> EquiCat.Hom(D, mapObj(A), mapObj(B)),
    map_id: @A: EquiCat.Obj(C) -> @s: EquiCat.State(C, A) ->
              {EquiCat.apply(D, mapObj(A), mapObj(A), mapHom(A, A, EquiCat.id(C, A)), mapState(A, s)) == mapState(A, s) : EquiCat.State(D, mapObj(A))},
    map_apply: @A: EquiCat.Obj(C) -> @B: EquiCat.Obj(C) -> @f: EquiCat.Hom(C, A, B) -> @s: EquiCat.State(C, A) ->
                 {EquiCat.apply(D, mapObj(A), mapObj(B), mapHom(A, B, f), mapState(A, s)) == mapState(B, EquiCat.apply(C, A, B, f, s)) : EquiCat.State(D, mapObj(B))},
    coarse_le: @A: EquiCat.Obj(C) -> @s: EquiCat.State(C, A) ->
                 B.Q.le(EquiCat.phi(D, mapObj(A), mapState(A, s)), EquiCat.phi(C, A, s))
  }

def EquiFunctor.mapObj(-C: EquiCat, -D: EquiCat, F: EquiFunctor<C, D>, A: EquiCat.Obj(C)) -> EquiCat.Obj(D):
  match F:
    case EquiFunctor{mapObj, _, _, _, _, _}:
      mapObj(A)

def EquiFunctor.mapState(-C: EquiCat, -D: EquiCat, F: EquiFunctor<C, D>, +A: EquiCat.Obj(C), s: EquiCat.State(C, A)) -> EquiCat.State(D, EquiFunctor.mapObj(C, D, F, A)):
  match F:
    case EquiFunctor{_, mapState, _, _, _, _}:
      mapState(A, s)

def EquiFunctor.mapHom(-C: EquiCat, -D: EquiCat, F: EquiFunctor<C, D>, +A: EquiCat.Obj(C), +B: EquiCat.Obj(C), f: EquiCat.Hom(C, A, B)) -> EquiCat.Hom(D, EquiFunctor.mapObj(C, D, F, A), EquiFunctor.mapObj(C, D, F, B)):
  match F:
    case EquiFunctor{_, _, mapHom, _, _, _}:
      mapHom(A, B, f)

def EquiFunctor.map_id(
  -C: EquiCat,
  -D: EquiCat,
  F: EquiFunctor<C, D>,
  +A: EquiCat.Obj(C),
  +s: EquiCat.State(C, A)
) -> {EquiCat.apply(D, EquiFunctor.mapObj(C, D, F, A), EquiFunctor.mapObj(C, D, F, A), EquiFunctor.mapHom(C, D, F, A, A, EquiCat.id(C, A)), EquiFunctor.mapState(C, D, F, A, s)) == EquiFunctor.mapState(C, D, F, A, s) : EquiCat.State(D, EquiFunctor.mapObj(C, D, F, A))}:
  match F:
    case EquiFunctor{_, _, _, map_id, _, _}:
      map_id(A, s)

def EquiFunctor.map_apply(
  -C: EquiCat,
  -D: EquiCat,
  F: EquiFunctor<C, D>,
  +A: EquiCat.Obj(C),
  +B: EquiCat.Obj(C),
  +f: EquiCat.Hom(C, A, B),
  +s: EquiCat.State(C, A)
) -> {EquiCat.apply(D, EquiFunctor.mapObj(C, D, F, A), EquiFunctor.mapObj(C, D, F, B), EquiFunctor.mapHom(C, D, F, A, B, f), EquiFunctor.mapState(C, D, F, A, s)) == EquiFunctor.mapState(C, D, F, B, EquiCat.apply(C, A, B, f, s)) : EquiCat.State(D, EquiFunctor.mapObj(C, D, F, B))}:
  match F:
    case EquiFunctor{_, _, _, _, map_apply, _}:
      map_apply(A, B, f, s)

def EquiFunctor.coarse_le(
  -C: EquiCat,
  -D: EquiCat,
  F: EquiFunctor<C, D>,
  +A: EquiCat.Obj(C),
  +s: EquiCat.State(C, A)
) -> B.Q.le(EquiCat.phi(D, EquiFunctor.mapObj(C, D, F, A), EquiFunctor.mapState(C, D, F, A, s)), EquiCat.phi(C, A, s)):
  match F:
    case EquiFunctor{_, _, _, _, _, coarse_le}:
      coarse_le(A, s)

def equiFunctor_id(~C: EquiCat) -> EquiFunctor<C, C>:
  EquiFunctor{
    A => A,
    _ => s => s,
    _ => _ => f => f,
    +A => +s => EquiCat.id_apply(C, A, s),
    _ => _ => _ => _ => {==},
    +A => +s => B.Q.le_refl(EquiCat.phi(C, A, s))
  }

def equiFunctor_comp(
  ~C: EquiCat,
  ~D: EquiCat,
  ~E: EquiCat,
  ~G: EquiFunctor<D, E>,
  ~F: EquiFunctor<C, D>
) -> EquiFunctor<C, E>:
  EquiFunctor{
    A => EquiFunctor.mapObj(D, E, G, EquiFunctor.mapObj(C, D, F, A)),
    +A => s => EquiFunctor.mapState(D, E, G, EquiFunctor.mapObj(C, D, F, A), EquiFunctor.mapState(C, D, F, A, s)),
    +A => +B => f => EquiFunctor.mapHom(D, E, G, EquiFunctor.mapObj(C, D, F, A), EquiFunctor.mapObj(C, D, F, B), EquiFunctor.mapHom(C, D, F, A, B, f)),
    +A => +s => (
      +FA = EquiFunctor.mapObj(C, D, F, A)
      +GFA = EquiFunctor.mapObj(D, E, G, FA)
      +Fs = EquiFunctor.mapState(C, D, F, A, s)
      +GFs = EquiFunctor.mapState(D, E, G, FA, Fs)
      +Fid = EquiFunctor.mapHom(C, D, F, A, A, EquiCat.id(C, A))
      +GFid = EquiFunctor.mapHom(D, E, G, FA, FA, Fid)
      s1 = EquiFunctor.map_apply(D, E, G, FA, FA, Fid, Fs)
      s2 = Equal.cong(
        EquiCat.State(D, FA),
        EquiCat.State(E, GFA),
        t => EquiFunctor.mapState(D, E, G, FA, t),
        EquiCat.apply(D, FA, FA, Fid, Fs),
        Fs,
        EquiFunctor.map_id(C, D, F, A, s))
      Equal.trans(
        EquiCat.State(E, GFA),
        EquiCat.apply(E, GFA, GFA, GFid, GFs),
        EquiFunctor.mapState(D, E, G, FA, EquiCat.apply(D, FA, FA, Fid, Fs)),
        GFs,
        s1,
        s2)
    ),
    +A => +B => +f => +s => (
      +FA = EquiFunctor.mapObj(C, D, F, A)
      +FB = EquiFunctor.mapObj(C, D, F, B)
      +GFA = EquiFunctor.mapObj(D, E, G, FA)
      +GFB = EquiFunctor.mapObj(D, E, G, FB)
      +Fs = EquiFunctor.mapState(C, D, F, A, s)
      +GFs = EquiFunctor.mapState(D, E, G, FA, Fs)
      +Ff = EquiFunctor.mapHom(C, D, F, A, B, f)
      +GFf = EquiFunctor.mapHom(D, E, G, FA, FB, Ff)
      s1 = EquiFunctor.map_apply(D, E, G, FA, FB, Ff, Fs)
      s2 = Equal.cong(
        EquiCat.State(D, FB),
        EquiCat.State(E, GFB),
        t => EquiFunctor.mapState(D, E, G, FB, t),
        EquiCat.apply(D, FA, FB, Ff, Fs),
        EquiFunctor.mapState(C, D, F, B, EquiCat.apply(C, A, B, f, s)),
        EquiFunctor.map_apply(C, D, F, A, B, f, s))
      Equal.trans(
        EquiCat.State(E, GFB),
        EquiCat.apply(E, GFA, GFB, GFf, GFs),
        EquiFunctor.mapState(D, E, G, FB, EquiCat.apply(D, FA, FB, Ff, Fs)),
        EquiFunctor.mapState(D, E, G, FB, EquiFunctor.mapState(C, D, F, B, EquiCat.apply(C, A, B, f, s))),
        s1,
        s2)
    ),
    +A => +s => (
      +FA = EquiFunctor.mapObj(C, D, F, A)
      +GFA = EquiFunctor.mapObj(D, E, G, FA)
      +Fs = EquiFunctor.mapState(C, D, F, A, s)
      +GFs = EquiFunctor.mapState(D, E, G, FA, Fs)
      B.Q.le_trans(
        EquiCat.phi(E, GFA, GFs),
        EquiCat.phi(D, FA, Fs),
        EquiCat.phi(C, A, s),
        EquiFunctor.coarse_le(D, E, G, FA, Fs),
        EquiFunctor.coarse_le(C, D, F, A, s))
    )
  }

# ----------------------------------------------------------------------------
# 5. Universal Lift: Every `Governed<A>` World IS Automatically an `EquiCat`
# ----------------------------------------------------------------------------

type GovernedHom<-A: Data, -G: B.Governed<A>, -a: A, -b: A> is Data:
  GovernedHom{valid: B.Q.nonneg(B.Q.sub(B.Governed.phi(A, G, a), B.Governed.phi(A, G, b)))}

def GovernedHom.valid(
  -A: Data,
  -G: B.Governed<A>,
  -a: A,
  -b: A,
  f: GovernedHom<A, G, a, b>
) -> B.Q.nonneg(B.Q.sub(B.Governed.phi(A, G, a), B.Governed.phi(A, G, b))):
  match f:
    case GovernedHom{valid}:
      valid

def governedToEquiCat(~A: Data, ~G: B.Governed<A>) -> EquiCat:
  EquiCat{
    A,
    _ => OneObj,
    a => _ => B.Governed.phi(A, G, a),
    +a => _ => B.Governed.phi_nonneg(A, G, a),
    a => b => GovernedHom<A, G, a, b>,
    _ => _ => _ => _ => Star{},
    +a => GovernedHom{B.flow_refl_law(~A, ~G, a)},
    +a => +b => +d => g => f => GovernedHom{B.flow_trans_law(~A, ~G, d, b, a, GovernedHom.valid(A, G, b, d, g), GovernedHom.valid(A, G, a, b, f))},
    _ => s => OneObj.eq_star(s),
    _ => _ => _ => _ => _ => _ => {==},
    +a => +b => f => _ => B.Q.le_of_nonneg_sub(B.Governed.phi(A, G, b), B.Governed.phi(A, G, a), GovernedHom.valid(A, G, a, b, f))
  }

def governed_iso_zero_erasure(
  ~A: Data,
  ~G: B.Governed<A>,
  +a: A,
  +b: A,
  iso: EquiIso<governedToEquiCat(~A, ~G), a, b>
) -> B.Q.eq(B.erased(~A, ~G, b, a), B.Q.zero()):
  match iso:
    case EquiIso{GovernedHom{hFwd}, GovernedHom{hBwd}, _, _}:
      +pa = B.Governed.phi(A, G, a)
      +pb = B.Governed.phi(A, G, b)
      h1 = B.Q.le_of_nonneg_sub(pa, pb, hBwd)
      h2 = B.Q.le_of_nonneg_sub(pb, pa, hFwd)
      B.Q.eq_trans(
        B.Q.sub(pb, pa),
        B.Q.sub(pa, pa),
        B.Q.zero(),
        B.Q.sub_congr(pb, pa, pa, pa, B.Q.le_antisymm(pb, pa, h2, h1), B.Q.eq_refl(pa)),
        B.Q.add_neg_self(pa))
