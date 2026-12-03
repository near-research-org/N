import Base
import ./rationals.bend as B
import ./naturals.bend as N
import ./equidynamics.bend as EC

# ============================================================================
# Theory of N (`ToN`) - Lawvere's Elementary Topos with Natural Numbers Object
# (`categories/topos_core.bend`)
#
# 100% pure Bend 2: ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical,
# mandatory termination. Realizes:
#   1. Extensional Category (`ExtCat`) with Data-kinded morphism equivalence
#      `heq` (reflexive, symmetric, transitive, composition congruence).
#   2. All 6 Lawvere ETCS structures over any `C: ExtCat`: `HasTerminal`,
#      `HasProducts`, `HasEqualizers` (+ generic `pullback_from_prod_eq`),
#      `HasExponentials`, `DecMono` & `HasSubobjClassifier` (full `IsPullback`),
#      `HasNNO`, bundled into `ElementaryToposNNO<C>`.
#   3. Generic ETCS theorems: `thm_terminal_iso_unique`, `thm_topos_pullback`,
#      `thm_nno_addition_exists` (Lawvere curried Peano addition + laws).
#   4. Concrete realization `SetoidCat()` (Lambek-Scott Initial ETCS Topos):
#      `ton_etcs_topos_nno`, `thm_pullback_from_limits`,
#      `thm_setoid_nno_addition`, `thm_subobj_classifies_true_point`.
#   5. Concrete `DataSetoid` (`Unit`, `Bool`, `Nat`, `Prod2`) non-degeneracy
#      + `EquiCat` bridge (`zero_potential_equicat_of_setoid`,
#      `topos_to_zero_potential_equicat`, proved zero erasure `ΔΦ = 0`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Extensional Category (`ExtCat`) & Core Combinators
# ----------------------------------------------------------------------------

type ExtCat is Type:
  ExtCat{
    Obj: Data,
    Hom: Obj -> Obj -> Data,
    heq: @A: Obj -> @B: Obj -> Hom(A, B) -> Hom(A, B) -> Data,
    heq_refl: @A: Obj -> @B: Obj -> @f: Hom(A, B) -> heq(A, B, f, f),
    heq_sym: @A: Obj -> @B: Obj -> @f: Hom(A, B) -> @g: Hom(A, B) -> heq(A, B, f, g) -> heq(A, B, g, f),
    heq_trans: @A: Obj -> @B: Obj -> @f: Hom(A, B) -> @g: Hom(A, B) -> @h: Hom(A, B) -> heq(A, B, f, g) -> heq(A, B, g, h) -> heq(A, B, f, h),
    id: @A: Obj -> Hom(A, A),
    comp: @A: Obj -> @B: Obj -> @D: Obj -> Hom(B, D) -> Hom(A, B) -> Hom(A, D),
    comp_congr: @A: Obj -> @B: Obj -> @D: Obj -> @g1: Hom(B, D) -> @g2: Hom(B, D) -> @f1: Hom(A, B) -> @f2: Hom(A, B) ->
                heq(B, D, g1, g2) -> heq(A, B, f1, f2) -> heq(A, D, comp(A, B, D, g1, f1), comp(A, B, D, g2, f2)),
    id_left: @A: Obj -> @B: Obj -> @f: Hom(A, B) -> heq(A, B, comp(A, B, B, id(B), f), f),
    id_right: @A: Obj -> @B: Obj -> @f: Hom(A, B) -> heq(A, B, comp(A, A, B, f, id(A)), f),
    comp_assoc: @A: Obj -> @B: Obj -> @D: Obj -> @E: Obj -> @h: Hom(D, E) -> @g: Hom(B, D) -> @f: Hom(A, B) ->
                heq(A, E, comp(A, B, E, comp(B, D, E, h, g), f), comp(A, D, E, h, comp(A, B, D, g, f)))
  }

def ExtCat.Obj(C: ExtCat) -> Data: ExtCat{Obj, _, _, _, _, _, _, _, _, _, _, _} = C; Obj
def ExtCat.Hom(C: ExtCat, A: ExtCat.Obj(C), B: ExtCat.Obj(C)) -> Data: ExtCat{_, Hom, _, _, _, _, _, _, _, _, _, _} = C; Hom(A, B)
def ExtCat.heq(C: ExtCat, A: ExtCat.Obj(C), B: ExtCat.Obj(C), f: ExtCat.Hom(C, A, B), g: ExtCat.Hom(C, A, B)) -> Data: ExtCat{_, _, heq, _, _, _, _, _, _, _, _, _} = C; heq(A, B, f, g)
def ExtCat.heq_refl(C: ExtCat, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, B)) -> ExtCat.heq(C, A, B, f, f): ExtCat{_, _, _, heq_refl, _, _, _, _, _, _, _, _} = C; heq_refl(A, B, f)
def ExtCat.heq_sym(C: ExtCat, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, B), +g: ExtCat.Hom(C, A, B), e: ExtCat.heq(C, A, B, f, g)) -> ExtCat.heq(C, A, B, g, f): ExtCat{_, _, _, _, heq_sym, _, _, _, _, _, _, _} = C; heq_sym(A, B, f, g, e)
def ExtCat.heq_trans(C: ExtCat, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, B), +g: ExtCat.Hom(C, A, B), +h: ExtCat.Hom(C, A, B), e1: ExtCat.heq(C, A, B, f, g), e2: ExtCat.heq(C, A, B, g, h)) -> ExtCat.heq(C, A, B, f, h): ExtCat{_, _, _, _, _, heq_trans, _, _, _, _, _, _} = C; heq_trans(A, B, f, g, h, e1, e2)
def ExtCat.id(C: ExtCat, A: ExtCat.Obj(C)) -> ExtCat.Hom(C, A, A): ExtCat{_, _, _, _, _, _, id, _, _, _, _, _} = C; id(A)
def ExtCat.comp(C: ExtCat, A: ExtCat.Obj(C), B: ExtCat.Obj(C), D: ExtCat.Obj(C), g: ExtCat.Hom(C, B, D), f: ExtCat.Hom(C, A, B)) -> ExtCat.Hom(C, A, D): ExtCat{_, _, _, _, _, _, _, comp, _, _, _, _} = C; comp(A, B, D, g, f)
def ExtCat.comp_congr(C: ExtCat, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +D: ExtCat.Obj(C), +g1: ExtCat.Hom(C, B, D), +g2: ExtCat.Hom(C, B, D), +f1: ExtCat.Hom(C, A, B), +f2: ExtCat.Hom(C, A, B), eg: ExtCat.heq(C, B, D, g1, g2), ef: ExtCat.heq(C, A, B, f1, f2)) -> ExtCat.heq(C, A, D, ExtCat.comp(C, A, B, D, g1, f1), ExtCat.comp(C, A, B, D, g2, f2)): ExtCat{_, _, _, _, _, _, _, _, comp_congr, _, _, _} = C; comp_congr(A, B, D, g1, g2, f1, f2, eg, ef)
def ExtCat.id_left(C: ExtCat, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, B)) -> ExtCat.heq(C, A, B, ExtCat.comp(C, A, B, B, ExtCat.id(C, B), f), f): ExtCat{_, _, _, _, _, _, _, _, _, id_left, _, _} = C; id_left(A, B, f)
def ExtCat.id_right(C: ExtCat, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, B)) -> ExtCat.heq(C, A, B, ExtCat.comp(C, A, A, B, f, ExtCat.id(C, A)), f): ExtCat{_, _, _, _, _, _, _, _, _, _, id_right, _} = C; id_right(A, B, f)
def ExtCat.comp_assoc(C: ExtCat, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +D: ExtCat.Obj(C), +E: ExtCat.Obj(C), +h: ExtCat.Hom(C, D, E), +g: ExtCat.Hom(C, B, D), +f: ExtCat.Hom(C, A, B)) -> ExtCat.heq(C, A, E, ExtCat.comp(C, A, B, E, ExtCat.comp(C, B, D, E, h, g), f), ExtCat.comp(C, A, D, E, h, ExtCat.comp(C, A, B, D, g, f))): ExtCat{_, _, _, _, _, _, _, _, _, _, _, comp_assoc} = C; comp_assoc(A, B, D, E, h, g, f)

def comp_congr_l(~C: ExtCat, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +D: ExtCat.Obj(C), +g1: ExtCat.Hom(C, B, D), +g2: ExtCat.Hom(C, B, D), +f: ExtCat.Hom(C, A, B), eg: ExtCat.heq(C, B, D, g1, g2)) -> ExtCat.heq(C, A, D, ExtCat.comp(C, A, B, D, g1, f), ExtCat.comp(C, A, B, D, g2, f)):
  ExtCat.comp_congr(C, A, B, D, g1, g2, f, f, eg, ExtCat.heq_refl(C, A, B, f))
def comp_congr_r(~C: ExtCat, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +D: ExtCat.Obj(C), +g: ExtCat.Hom(C, B, D), +f1: ExtCat.Hom(C, A, B), +f2: ExtCat.Hom(C, A, B), ef: ExtCat.heq(C, A, B, f1, f2)) -> ExtCat.heq(C, A, D, ExtCat.comp(C, A, B, D, g, f1), ExtCat.comp(C, A, B, D, g, f2)):
  ExtCat.comp_congr(C, A, B, D, g, g, f1, f2, ExtCat.heq_refl(C, B, D, g), ef)
def heq_trans3(~C: ExtCat, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f1: ExtCat.Hom(C, A, B), +f2: ExtCat.Hom(C, A, B), +f3: ExtCat.Hom(C, A, B), +f4: ExtCat.Hom(C, A, B), e1: ExtCat.heq(C, A, B, f1, f2), e2: ExtCat.heq(C, A, B, f2, f3), e3: ExtCat.heq(C, A, B, f3, f4)) -> ExtCat.heq(C, A, B, f1, f4):
  ExtCat.heq_trans(C, A, B, f1, f2, f4, e1, ExtCat.heq_trans(C, A, B, f2, f3, f4, e2, e3))

type ExtIso<-C: ExtCat, -A: ExtCat.Obj(C), -B: ExtCat.Obj(C)> is Data:
  ExtIso{fwd: ExtCat.Hom(C, A, B), bwd: ExtCat.Hom(C, B, A), bwd_fwd: ExtCat.heq(C, A, A, ExtCat.comp(C, A, B, A, bwd, fwd), ExtCat.id(C, A)), fwd_bwd: ExtCat.heq(C, B, B, ExtCat.comp(C, B, A, B, fwd, bwd), ExtCat.id(C, B))}

# ----------------------------------------------------------------------------
# 2. Lawvere ETCS Finite Limits: Terminal, Products, Equalizers, Pullbacks
# ----------------------------------------------------------------------------

type HasTerminal<-C: ExtCat> is Type:
  HasTerminal{
    One: ExtCat.Obj(C),
    bang: @A: ExtCat.Obj(C) -> ExtCat.Hom(C, A, One),
    bang_uniq: @A: ExtCat.Obj(C) -> @f: ExtCat.Hom(C, A, One) -> ExtCat.heq(C, A, One, f, bang(A))
  }

def HasTerminal.One(-C: ExtCat, T: HasTerminal<C>) -> ExtCat.Obj(C): HasTerminal{One, _, _} = T; One
def HasTerminal.bang(-C: ExtCat, T: HasTerminal<C>, A: ExtCat.Obj(C)) -> ExtCat.Hom(C, A, HasTerminal.One(C, T)): HasTerminal{_, bang, _} = T; bang(A)
def HasTerminal.bang_uniq(-C: ExtCat, T: HasTerminal<C>, +A: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, HasTerminal.One(C, T))) -> ExtCat.heq(C, A, HasTerminal.One(C, T), f, HasTerminal.bang(C, T, A)): HasTerminal{_, _, bang_uniq} = T; bang_uniq(A, f)

def thm_terminal_iso_unique(~C: ExtCat, ~T1: HasTerminal<C>, ~T2: HasTerminal<C>) -> ExtIso<C, HasTerminal.One(C, T1), HasTerminal.One(C, T2)>:
  +o1 = HasTerminal.One(C, T1); +o2 = HasTerminal.One(C, T2); +fwd = HasTerminal.bang(C, T2, o1); +bwd = HasTerminal.bang(C, T1, o2)
  +h1 = ExtCat.heq_trans(C, o1, o1, ExtCat.comp(C, o1, o2, o1, bwd, fwd), HasTerminal.bang(C, T1, o1), ExtCat.id(C, o1),
    HasTerminal.bang_uniq(C, T1, o1, ExtCat.comp(C, o1, o2, o1, bwd, fwd)), ExtCat.heq_sym(C, o1, o1, ExtCat.id(C, o1), HasTerminal.bang(C, T1, o1), HasTerminal.bang_uniq(C, T1, o1, ExtCat.id(C, o1))))
  +h2 = ExtCat.heq_trans(C, o2, o2, ExtCat.comp(C, o2, o1, o2, fwd, bwd), HasTerminal.bang(C, T2, o2), ExtCat.id(C, o2),
    HasTerminal.bang_uniq(C, T2, o2, ExtCat.comp(C, o2, o1, o2, fwd, bwd)), ExtCat.heq_sym(C, o2, o2, ExtCat.id(C, o2), HasTerminal.bang(C, T2, o2), HasTerminal.bang_uniq(C, T2, o2, ExtCat.id(C, o2))))
  ExtIso{fwd, bwd, h1, h2}

type HasProducts<-C: ExtCat> is Type:
  HasProducts{
    Prod: ExtCat.Obj(C) -> ExtCat.Obj(C) -> ExtCat.Obj(C),
    fst: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> ExtCat.Hom(C, Prod(A, B), A),
    snd: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> ExtCat.Hom(C, Prod(A, B), B),
    pair: @X: ExtCat.Obj(C) -> @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> ExtCat.Hom(C, X, A) -> ExtCat.Hom(C, X, B) -> ExtCat.Hom(C, X, Prod(A, B)),
    fst_pair: @X: ExtCat.Obj(C) -> @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @f: ExtCat.Hom(C, X, A) -> @g: ExtCat.Hom(C, X, B) ->
              ExtCat.heq(C, X, A, ExtCat.comp(C, X, Prod(A, B), A, fst(A, B), pair(X, A, B, f, g)), f),
    snd_pair: @X: ExtCat.Obj(C) -> @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @f: ExtCat.Hom(C, X, A) -> @g: ExtCat.Hom(C, X, B) ->
              ExtCat.heq(C, X, B, ExtCat.comp(C, X, Prod(A, B), B, snd(A, B), pair(X, A, B, f, g)), g),
    pair_uniq: @X: ExtCat.Obj(C) -> @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @f: ExtCat.Hom(C, X, A) -> @g: ExtCat.Hom(C, X, B) -> @h: ExtCat.Hom(C, X, Prod(A, B)) ->
               ExtCat.heq(C, X, A, ExtCat.comp(C, X, Prod(A, B), A, fst(A, B), h), f) ->
               ExtCat.heq(C, X, B, ExtCat.comp(C, X, Prod(A, B), B, snd(A, B), h), g) -> ExtCat.heq(C, X, Prod(A, B), h, pair(X, A, B, f, g))
  }

def HasProducts.Prod(-C: ExtCat, P: HasProducts<C>, A: ExtCat.Obj(C), B: ExtCat.Obj(C)) -> ExtCat.Obj(C): HasProducts{Prod, _, _, _, _, _, _} = P; Prod(A, B)
def HasProducts.fst(-C: ExtCat, P: HasProducts<C>, A: ExtCat.Obj(C), B: ExtCat.Obj(C)) -> ExtCat.Hom(C, HasProducts.Prod(C, P, A, B), A): HasProducts{_, fst, _, _, _, _, _} = P; fst(A, B)
def HasProducts.snd(-C: ExtCat, P: HasProducts<C>, A: ExtCat.Obj(C), B: ExtCat.Obj(C)) -> ExtCat.Hom(C, HasProducts.Prod(C, P, A, B), B): HasProducts{_, _, snd, _, _, _, _} = P; snd(A, B)
def HasProducts.pair(-C: ExtCat, P: HasProducts<C>, X: ExtCat.Obj(C), A: ExtCat.Obj(C), B: ExtCat.Obj(C), f: ExtCat.Hom(C, X, A), g: ExtCat.Hom(C, X, B)) -> ExtCat.Hom(C, X, HasProducts.Prod(C, P, A, B)): HasProducts{_, _, _, pair, _, _, _} = P; pair(X, A, B, f, g)
def HasProducts.fst_pair(-C: ExtCat, P: HasProducts<C>, +X: ExtCat.Obj(C), +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, X, A), +g: ExtCat.Hom(C, X, B)) -> ExtCat.heq(C, X, A, ExtCat.comp(C, X, HasProducts.Prod(C, P, A, B), A, HasProducts.fst(C, P, A, B), HasProducts.pair(C, P, X, A, B, f, g)), f): HasProducts{_, _, _, _, fst_pair, _, _} = P; fst_pair(X, A, B, f, g)
def HasProducts.snd_pair(-C: ExtCat, P: HasProducts<C>, +X: ExtCat.Obj(C), +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, X, A), +g: ExtCat.Hom(C, X, B)) -> ExtCat.heq(C, X, B, ExtCat.comp(C, X, HasProducts.Prod(C, P, A, B), B, HasProducts.snd(C, P, A, B), HasProducts.pair(C, P, X, A, B, f, g)), g): HasProducts{_, _, _, _, _, snd_pair, _} = P; snd_pair(X, A, B, f, g)
def HasProducts.pair_uniq(-C: ExtCat, P: HasProducts<C>, +X: ExtCat.Obj(C), +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, X, A), +g: ExtCat.Hom(C, X, B), +h: ExtCat.Hom(C, X, HasProducts.Prod(C, P, A, B)), hf: ExtCat.heq(C, X, A, ExtCat.comp(C, X, HasProducts.Prod(C, P, A, B), A, HasProducts.fst(C, P, A, B), h), f), hg: ExtCat.heq(C, X, B, ExtCat.comp(C, X, HasProducts.Prod(C, P, A, B), B, HasProducts.snd(C, P, A, B), h), g)) -> ExtCat.heq(C, X, HasProducts.Prod(C, P, A, B), h, HasProducts.pair(C, P, X, A, B, f, g)): HasProducts{_, _, _, _, _, _, pair_uniq} = P; pair_uniq(X, A, B, f, g, h, hf, hg)

type HasEqualizers<-C: ExtCat> is Type:
  HasEqualizers{
    EqObj: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> ExtCat.Hom(C, A, B) -> ExtCat.Hom(C, A, B) -> ExtCat.Obj(C),
    eq_arr: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @f: ExtCat.Hom(C, A, B) -> @g: ExtCat.Hom(C, A, B) -> ExtCat.Hom(C, EqObj(A, B, f, g), A),
    eq_comm: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @f: ExtCat.Hom(C, A, B) -> @g: ExtCat.Hom(C, A, B) ->
             ExtCat.heq(C, EqObj(A, B, f, g), B, ExtCat.comp(C, EqObj(A, B, f, g), A, B, f, eq_arr(A, B, f, g)), ExtCat.comp(C, EqObj(A, B, f, g), A, B, g, eq_arr(A, B, f, g))),
    eq_lift: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @f: ExtCat.Hom(C, A, B) -> @g: ExtCat.Hom(C, A, B) -> @X: ExtCat.Obj(C) -> @h: ExtCat.Hom(C, X, A) ->
             ExtCat.heq(C, X, B, ExtCat.comp(C, X, A, B, f, h), ExtCat.comp(C, X, A, B, g, h)) -> ExtCat.Hom(C, X, EqObj(A, B, f, g)),
    eq_lift_comm: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @f: ExtCat.Hom(C, A, B) -> @g: ExtCat.Hom(C, A, B) -> @X: ExtCat.Obj(C) -> @h: ExtCat.Hom(C, X, A) ->
                  @pf: ExtCat.heq(C, X, B, ExtCat.comp(C, X, A, B, f, h), ExtCat.comp(C, X, A, B, g, h)) ->
                  ExtCat.heq(C, X, A, ExtCat.comp(C, X, EqObj(A, B, f, g), A, eq_arr(A, B, f, g), eq_lift(A, B, f, g, X, h, pf)), h),
    eq_uniq: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @f: ExtCat.Hom(C, A, B) -> @g: ExtCat.Hom(C, A, B) -> @X: ExtCat.Obj(C) -> @h: ExtCat.Hom(C, X, A) ->
             @pf: ExtCat.heq(C, X, B, ExtCat.comp(C, X, A, B, f, h), ExtCat.comp(C, X, A, B, g, h)) -> @k: ExtCat.Hom(C, X, EqObj(A, B, f, g)) ->
             ExtCat.heq(C, X, A, ExtCat.comp(C, X, EqObj(A, B, f, g), A, eq_arr(A, B, f, g), k), h) ->
             ExtCat.heq(C, X, EqObj(A, B, f, g), k, eq_lift(A, B, f, g, X, h, pf))
  }

def HasEqualizers.EqObj(-C: ExtCat, E: HasEqualizers<C>, A: ExtCat.Obj(C), B: ExtCat.Obj(C), f: ExtCat.Hom(C, A, B), g: ExtCat.Hom(C, A, B)) -> ExtCat.Obj(C): HasEqualizers{EqObj, _, _, _, _, _} = E; EqObj(A, B, f, g)
def HasEqualizers.eq_arr(-C: ExtCat, E: HasEqualizers<C>, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, B), +g: ExtCat.Hom(C, A, B)) -> ExtCat.Hom(C, HasEqualizers.EqObj(C, E, A, B, f, g), A): HasEqualizers{_, eq_arr, _, _, _, _} = E; eq_arr(A, B, f, g)
def HasEqualizers.eq_comm(-C: ExtCat, E: HasEqualizers<C>, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, B), +g: ExtCat.Hom(C, A, B)) -> ExtCat.heq(C, HasEqualizers.EqObj(C, E, A, B, f, g), B, ExtCat.comp(C, HasEqualizers.EqObj(C, E, A, B, f, g), A, B, f, HasEqualizers.eq_arr(C, E, A, B, f, g)), ExtCat.comp(C, HasEqualizers.EqObj(C, E, A, B, f, g), A, B, g, HasEqualizers.eq_arr(C, E, A, B, f, g))): HasEqualizers{_, _, eq_comm, _, _, _} = E; eq_comm(A, B, f, g)
def HasEqualizers.eq_lift(-C: ExtCat, E: HasEqualizers<C>, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, B), +g: ExtCat.Hom(C, A, B), +X: ExtCat.Obj(C), +h: ExtCat.Hom(C, X, A), pf: ExtCat.heq(C, X, B, ExtCat.comp(C, X, A, B, f, h), ExtCat.comp(C, X, A, B, g, h))) -> ExtCat.Hom(C, X, HasEqualizers.EqObj(C, E, A, B, f, g)): HasEqualizers{_, _, _, eq_lift, _, _} = E; eq_lift(A, B, f, g, X, h, pf)
def HasEqualizers.eq_lift_comm(-C: ExtCat, E: HasEqualizers<C>, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, B), +g: ExtCat.Hom(C, A, B), +X: ExtCat.Obj(C), +h: ExtCat.Hom(C, X, A), +pf: ExtCat.heq(C, X, B, ExtCat.comp(C, X, A, B, f, h), ExtCat.comp(C, X, A, B, g, h))) -> ExtCat.heq(C, X, A, ExtCat.comp(C, X, HasEqualizers.EqObj(C, E, A, B, f, g), A, HasEqualizers.eq_arr(C, E, A, B, f, g), HasEqualizers.eq_lift(C, E, A, B, f, g, X, h, pf)), h): HasEqualizers{_, _, _, _, eq_lift_comm, _} = E; eq_lift_comm(A, B, f, g, X, h, pf)
def HasEqualizers.eq_uniq(-C: ExtCat, E: HasEqualizers<C>, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, B), +g: ExtCat.Hom(C, A, B), +X: ExtCat.Obj(C), +h: ExtCat.Hom(C, X, A), +pf: ExtCat.heq(C, X, B, ExtCat.comp(C, X, A, B, f, h), ExtCat.comp(C, X, A, B, g, h)), +k: ExtCat.Hom(C, X, HasEqualizers.EqObj(C, E, A, B, f, g)), hk: ExtCat.heq(C, X, A, ExtCat.comp(C, X, HasEqualizers.EqObj(C, E, A, B, f, g), A, HasEqualizers.eq_arr(C, E, A, B, f, g), k), h)) -> ExtCat.heq(C, X, HasEqualizers.EqObj(C, E, A, B, f, g), k, HasEqualizers.eq_lift(C, E, A, B, f, g, X, h, pf)): HasEqualizers{_, _, _, _, _, eq_uniq} = E; eq_uniq(A, B, f, g, X, h, pf, k, hk)

type IsPullback<-C: ExtCat, -P: ExtCat.Obj(C), -A: ExtCat.Obj(C), -B: ExtCat.Obj(C), -D: ExtCat.Obj(C), -f: ExtCat.Hom(C, A, D), -g: ExtCat.Hom(C, B, D), -pl: ExtCat.Hom(C, P, A), -pr: ExtCat.Hom(C, P, B)> is Type:
  IsPullback{
    pb_comm: ExtCat.heq(C, P, D, ExtCat.comp(C, P, A, D, f, pl), ExtCat.comp(C, P, B, D, g, pr)),
    pb_lift: @X: ExtCat.Obj(C) -> @p: ExtCat.Hom(C, X, A) -> @q: ExtCat.Hom(C, X, B) ->
             ExtCat.heq(C, X, D, ExtCat.comp(C, X, A, D, f, p), ExtCat.comp(C, X, B, D, g, q)) -> ExtCat.Hom(C, X, P),
    pb_lift_l: @X: ExtCat.Obj(C) -> @p: ExtCat.Hom(C, X, A) -> @q: ExtCat.Hom(C, X, B) ->
               @e: ExtCat.heq(C, X, D, ExtCat.comp(C, X, A, D, f, p), ExtCat.comp(C, X, B, D, g, q)) -> ExtCat.heq(C, X, A, ExtCat.comp(C, X, P, A, pl, pb_lift(X, p, q, e)), p),
    pb_lift_r: @X: ExtCat.Obj(C) -> @p: ExtCat.Hom(C, X, A) -> @q: ExtCat.Hom(C, X, B) ->
               @e: ExtCat.heq(C, X, D, ExtCat.comp(C, X, A, D, f, p), ExtCat.comp(C, X, B, D, g, q)) -> ExtCat.heq(C, X, B, ExtCat.comp(C, X, P, B, pr, pb_lift(X, p, q, e)), q),
    pb_uniq: @X: ExtCat.Obj(C) -> @p: ExtCat.Hom(C, X, A) -> @q: ExtCat.Hom(C, X, B) ->
             @e: ExtCat.heq(C, X, D, ExtCat.comp(C, X, A, D, f, p), ExtCat.comp(C, X, B, D, g, q)) -> @k: ExtCat.Hom(C, X, P) ->
             ExtCat.heq(C, X, A, ExtCat.comp(C, X, P, A, pl, k), p) -> ExtCat.heq(C, X, B, ExtCat.comp(C, X, P, B, pr, k), q) -> ExtCat.heq(C, X, P, k, pb_lift(X, p, q, e))
  }

type Pullback<-C: ExtCat, -A: ExtCat.Obj(C), -B: ExtCat.Obj(C), -D: ExtCat.Obj(C), -f: ExtCat.Hom(C, A, D), -g: ExtCat.Hom(C, B, D)> is Type:
  Pullback{PbObj: ExtCat.Obj(C), pb_l: ExtCat.Hom(C, PbObj, A), pb_r: ExtCat.Hom(C, PbObj, B), is_pb: IsPullback<C, PbObj, A, B, D, f, g, pb_l, pb_r>}

def pb_pair_eq(~C: ExtCat, ~P: HasProducts<C>, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +D: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, D), +g: ExtCat.Hom(C, B, D), +X: ExtCat.Obj(C), +p: ExtCat.Hom(C, X, A), +q: ExtCat.Hom(C, X, B), +e: ExtCat.heq(C, X, D, ExtCat.comp(C, X, A, D, f, p), ExtCat.comp(C, X, B, D, g, q))) -> ExtCat.heq(C, X, D, ExtCat.comp(C, X, HasProducts.Prod(C, P, A, B), D, ExtCat.comp(C, HasProducts.Prod(C, P, A, B), A, D, f, HasProducts.fst(C, P, A, B)), HasProducts.pair(C, P, X, A, B, p, q)), ExtCat.comp(C, X, HasProducts.Prod(C, P, A, B), D, ExtCat.comp(C, HasProducts.Prod(C, P, A, B), B, D, g, HasProducts.snd(C, P, A, B)), HasProducts.pair(C, P, X, A, B, p, q))):
  +ab = HasProducts.Prod(C, P, A, B); +fst = HasProducts.fst(C, P, A, B); +snd = HasProducts.snd(C, P, A, B); +pq = HasProducts.pair(C, P, X, A, B, p, q)
  +s1 = ExtCat.comp_assoc(C, X, ab, A, D, f, fst, pq)
  +s2 = comp_congr_r(~C, X, A, D, f, ExtCat.comp(C, X, ab, A, fst, pq), p, HasProducts.fst_pair(C, P, X, A, B, p, q))
  +s3 = ExtCat.heq_sym(C, X, D, ExtCat.comp(C, X, B, D, g, ExtCat.comp(C, X, ab, B, snd, pq)), ExtCat.comp(C, X, B, D, g, q), comp_congr_r(~C, X, B, D, g, ExtCat.comp(C, X, ab, B, snd, pq), q, HasProducts.snd_pair(C, P, X, A, B, p, q)))
  +s4 = ExtCat.heq_sym(C, X, D, ExtCat.comp(C, X, ab, D, ExtCat.comp(C, ab, B, D, g, snd), pq), ExtCat.comp(C, X, B, D, g, ExtCat.comp(C, X, ab, B, snd, pq)), ExtCat.comp_assoc(C, X, ab, B, D, g, snd, pq))
  ExtCat.heq_trans(C, X, D, ExtCat.comp(C, X, ab, D, ExtCat.comp(C, ab, A, D, f, fst), pq), ExtCat.comp(C, X, A, D, f, p), ExtCat.comp(C, X, ab, D, ExtCat.comp(C, ab, B, D, g, snd), pq),
    ExtCat.heq_trans(C, X, D, ExtCat.comp(C, X, ab, D, ExtCat.comp(C, ab, A, D, f, fst), pq), ExtCat.comp(C, X, A, D, f, ExtCat.comp(C, X, ab, A, fst, pq)), ExtCat.comp(C, X, A, D, f, p), s1, s2),
    heq_trans3(~C, X, D, ExtCat.comp(C, X, A, D, f, p), ExtCat.comp(C, X, B, D, g, q), ExtCat.comp(C, X, B, D, g, ExtCat.comp(C, X, ab, B, snd, pq)), ExtCat.comp(C, X, ab, D, ExtCat.comp(C, ab, B, D, g, snd), pq), e, s3, s4))

# THEOREM: Binary Products + Equalizers constructively yield ALL Pullbacks.
def pullback_from_prod_eq(~C: ExtCat, ~P: HasProducts<C>, ~E: HasEqualizers<C>, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +D: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, D), +g: ExtCat.Hom(C, B, D)) -> Pullback<C, A, B, D, f, g>:
  +ab = HasProducts.Prod(C, P, A, B); +fst = HasProducts.fst(C, P, A, B); +snd = HasProducts.snd(C, P, A, B)
  +pf = ExtCat.comp(C, ab, A, D, f, fst); +pg = ExtCat.comp(C, ab, B, D, g, snd)
  +pb = HasEqualizers.EqObj(C, E, ab, D, pf, pg); +ea = HasEqualizers.eq_arr(C, E, ab, D, pf, pg)
  +pl = ExtCat.comp(C, pb, ab, A, fst, ea); +pr = ExtCat.comp(C, pb, ab, B, snd, ea)
  +hComm = heq_trans3(~C, pb, D, ExtCat.comp(C, pb, A, D, f, pl), ExtCat.comp(C, pb, ab, D, pf, ea), ExtCat.comp(C, pb, ab, D, pg, ea), ExtCat.comp(C, pb, B, D, g, pr),
    ExtCat.heq_sym(C, pb, D, ExtCat.comp(C, pb, ab, D, pf, ea), ExtCat.comp(C, pb, A, D, f, pl), ExtCat.comp_assoc(C, pb, ab, A, D, f, fst, ea)),
    HasEqualizers.eq_comm(C, E, ab, D, pf, pg), ExtCat.comp_assoc(C, pb, ab, B, D, g, snd, ea))
  Pullback{pb, pl, pr, IsPullback{
    hComm,
    +X => +p => +q => +e => HasEqualizers.eq_lift(C, E, ab, D, pf, pg, X, HasProducts.pair(C, P, X, A, B, p, q), pb_pair_eq(~C, ~P, A, B, D, f, g, X, p, q, e)),
    +X => +p => +q => +e => (+pq = HasProducts.pair(C, P, X, A, B, p, q); +hpe = pb_pair_eq(~C, ~P, A, B, D, f, g, X, p, q, e); +u = HasEqualizers.eq_lift(C, E, ab, D, pf, pg, X, pq, hpe)
      heq_trans3(~C, X, A, ExtCat.comp(C, X, pb, A, pl, u), ExtCat.comp(C, X, ab, A, fst, ExtCat.comp(C, X, pb, ab, ea, u)), ExtCat.comp(C, X, ab, A, fst, pq), p,
        ExtCat.comp_assoc(C, X, pb, ab, A, fst, ea, u), comp_congr_r(~C, X, ab, A, fst, ExtCat.comp(C, X, pb, ab, ea, u), pq, HasEqualizers.eq_lift_comm(C, E, ab, D, pf, pg, X, pq, hpe)), HasProducts.fst_pair(C, P, X, A, B, p, q))),
    +X => +p => +q => +e => (+pq = HasProducts.pair(C, P, X, A, B, p, q); +hpe = pb_pair_eq(~C, ~P, A, B, D, f, g, X, p, q, e); +u = HasEqualizers.eq_lift(C, E, ab, D, pf, pg, X, pq, hpe)
      heq_trans3(~C, X, B, ExtCat.comp(C, X, pb, B, pr, u), ExtCat.comp(C, X, ab, B, snd, ExtCat.comp(C, X, pb, ab, ea, u)), ExtCat.comp(C, X, ab, B, snd, pq), q,
        ExtCat.comp_assoc(C, X, pb, ab, B, snd, ea, u), comp_congr_r(~C, X, ab, B, snd, ExtCat.comp(C, X, pb, ab, ea, u), pq, HasEqualizers.eq_lift_comm(C, E, ab, D, pf, pg, X, pq, hpe)), HasProducts.snd_pair(C, P, X, A, B, p, q))),
    +X => +p => +q => +e => +k => +hl => +hr => (+pq = HasProducts.pair(C, P, X, A, B, p, q); +hpe = pb_pair_eq(~C, ~P, A, B, D, f, g, X, p, q, e)
      +hfst = ExtCat.heq_trans(C, X, A, ExtCat.comp(C, X, ab, A, fst, ExtCat.comp(C, X, pb, ab, ea, k)), ExtCat.comp(C, X, pb, A, pl, k), p,
        ExtCat.heq_sym(C, X, A, ExtCat.comp(C, X, pb, A, pl, k), ExtCat.comp(C, X, ab, A, fst, ExtCat.comp(C, X, pb, ab, ea, k)), ExtCat.comp_assoc(C, X, pb, ab, A, fst, ea, k)), hl)
      +hsnd = ExtCat.heq_trans(C, X, B, ExtCat.comp(C, X, ab, B, snd, ExtCat.comp(C, X, pb, ab, ea, k)), ExtCat.comp(C, X, pb, B, pr, k), q,
        ExtCat.heq_sym(C, X, B, ExtCat.comp(C, X, pb, B, pr, k), ExtCat.comp(C, X, ab, B, snd, ExtCat.comp(C, X, pb, ab, ea, k)), ExtCat.comp_assoc(C, X, pb, ab, B, snd, ea, k)), hr)
      HasEqualizers.eq_uniq(C, E, ab, D, pf, pg, X, pq, hpe, k, HasProducts.pair_uniq(C, P, X, A, B, p, q, ExtCat.comp(C, X, pb, ab, ea, k), hfst, hsnd)))
  }}

# ----------------------------------------------------------------------------
# 3. Exponentials, Subobject Classifier (`DecMono`), NNO & `ElementaryToposNNO`
# ----------------------------------------------------------------------------

type HasExponentials<-C: ExtCat, -P: HasProducts<C>> is Type:
  HasExponentials{
    Exp: ExtCat.Obj(C) -> ExtCat.Obj(C) -> ExtCat.Obj(C),
    eval: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> ExtCat.Hom(C, HasProducts.Prod(C, P, Exp(A, B), A), B),
    curry: @X: ExtCat.Obj(C) -> @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> ExtCat.Hom(C, HasProducts.Prod(C, P, X, A), B) -> ExtCat.Hom(C, X, Exp(A, B)),
    eval_curry: @X: ExtCat.Obj(C) -> @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @h: ExtCat.Hom(C, HasProducts.Prod(C, P, X, A), B) ->
                ExtCat.heq(C, HasProducts.Prod(C, P, X, A), B, ExtCat.comp(C, HasProducts.Prod(C, P, X, A), HasProducts.Prod(C, P, Exp(A, B), A), B, eval(A, B),
                  HasProducts.pair(C, P, HasProducts.Prod(C, P, X, A), Exp(A, B), A, ExtCat.comp(C, HasProducts.Prod(C, P, X, A), X, Exp(A, B), curry(X, A, B, h), HasProducts.fst(C, P, X, A)), HasProducts.snd(C, P, X, A))), h),
    curry_uniq: @X: ExtCat.Obj(C) -> @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @h: ExtCat.Hom(C, HasProducts.Prod(C, P, X, A), B) -> @k: ExtCat.Hom(C, X, Exp(A, B)) ->
                ExtCat.heq(C, HasProducts.Prod(C, P, X, A), B, ExtCat.comp(C, HasProducts.Prod(C, P, X, A), HasProducts.Prod(C, P, Exp(A, B), A), B, eval(A, B),
                  HasProducts.pair(C, P, HasProducts.Prod(C, P, X, A), Exp(A, B), A, ExtCat.comp(C, HasProducts.Prod(C, P, X, A), X, Exp(A, B), k, HasProducts.fst(C, P, X, A)), HasProducts.snd(C, P, X, A))), h) ->
                ExtCat.heq(C, X, Exp(A, B), k, curry(X, A, B, h))
  }

def HasExponentials.Exp(-C: ExtCat, -P: HasProducts<C>, EX: HasExponentials<C, P>, A: ExtCat.Obj(C), B: ExtCat.Obj(C)) -> ExtCat.Obj(C): HasExponentials{Exp, _, _, _, _} = EX; Exp(A, B)
def HasExponentials.eval(-C: ExtCat, -P: HasProducts<C>, EX: HasExponentials<C, P>, A: ExtCat.Obj(C), B: ExtCat.Obj(C)) -> ExtCat.Hom(C, HasProducts.Prod(C, P, HasExponentials.Exp(C, P, EX, A, B), A), B): HasExponentials{_, eval, _, _, _} = EX; eval(A, B)
def HasExponentials.curry(-C: ExtCat, -P: HasProducts<C>, EX: HasExponentials<C, P>, X: ExtCat.Obj(C), A: ExtCat.Obj(C), B: ExtCat.Obj(C), h: ExtCat.Hom(C, HasProducts.Prod(C, P, X, A), B)) -> ExtCat.Hom(C, X, HasExponentials.Exp(C, P, EX, A, B)): HasExponentials{_, _, curry, _, _} = EX; curry(X, A, B, h)
def HasExponentials.eval_curry(-C: ExtCat, -P: HasProducts<C>, EX: HasExponentials<C, P>, +X: ExtCat.Obj(C), +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +h: ExtCat.Hom(C, HasProducts.Prod(C, P, X, A), B)) -> ExtCat.heq(C, HasProducts.Prod(C, P, X, A), B, ExtCat.comp(C, HasProducts.Prod(C, P, X, A), HasProducts.Prod(C, P, HasExponentials.Exp(C, P, EX, A, B), A), B, HasExponentials.eval(C, P, EX, A, B), HasProducts.pair(C, P, HasProducts.Prod(C, P, X, A), HasExponentials.Exp(C, P, EX, A, B), A, ExtCat.comp(C, HasProducts.Prod(C, P, X, A), X, HasExponentials.Exp(C, P, EX, A, B), HasExponentials.curry(C, P, EX, X, A, B, h), HasProducts.fst(C, P, X, A)), HasProducts.snd(C, P, X, A))), h): HasExponentials{_, _, _, eval_curry, _} = EX; eval_curry(X, A, B, h)
def HasExponentials.curry_uniq(-C: ExtCat, -P: HasProducts<C>, EX: HasExponentials<C, P>, +X: ExtCat.Obj(C), +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +h: ExtCat.Hom(C, HasProducts.Prod(C, P, X, A), B), +k: ExtCat.Hom(C, X, HasExponentials.Exp(C, P, EX, A, B)), hk: ExtCat.heq(C, HasProducts.Prod(C, P, X, A), B, ExtCat.comp(C, HasProducts.Prod(C, P, X, A), HasProducts.Prod(C, P, HasExponentials.Exp(C, P, EX, A, B), A), B, HasExponentials.eval(C, P, EX, A, B), HasProducts.pair(C, P, HasProducts.Prod(C, P, X, A), HasExponentials.Exp(C, P, EX, A, B), A, ExtCat.comp(C, HasProducts.Prod(C, P, X, A), X, HasExponentials.Exp(C, P, EX, A, B), k, HasProducts.fst(C, P, X, A)), HasProducts.snd(C, P, X, A))), h)) -> ExtCat.heq(C, X, HasExponentials.Exp(C, P, EX, A, B), k, HasExponentials.curry(C, P, EX, X, A, B, h)): HasExponentials{_, _, _, _, curry_uniq} = EX; curry_uniq(X, A, B, h, k, hk)

# Complemented (decidable) monomorphism `m : A -> B` splitting `B ≅ A + Ac`.
type DecMono<-C: ExtCat, -A: ExtCat.Obj(C), -B: ExtCat.Obj(C)> is Type:
  DecMono{
    m: ExtCat.Hom(C, A, B),
    m_monic: @X: ExtCat.Obj(C) -> @f: ExtCat.Hom(C, X, A) -> @g: ExtCat.Hom(C, X, A) ->
             ExtCat.heq(C, X, B, ExtCat.comp(C, X, A, B, m, f), ExtCat.comp(C, X, A, B, m, g)) -> ExtCat.heq(C, X, A, f, g),
    Ac: ExtCat.Obj(C),
    mc: ExtCat.Hom(C, Ac, B),
    copair: @X: ExtCat.Obj(C) -> ExtCat.Hom(C, A, X) -> ExtCat.Hom(C, Ac, X) -> ExtCat.Hom(C, B, X),
    copair_l: @X: ExtCat.Obj(C) -> @u: ExtCat.Hom(C, A, X) -> @v: ExtCat.Hom(C, Ac, X) -> ExtCat.heq(C, A, X, ExtCat.comp(C, A, B, X, copair(X, u, v), m), u),
    copair_r: @X: ExtCat.Obj(C) -> @u: ExtCat.Hom(C, A, X) -> @v: ExtCat.Hom(C, Ac, X) -> ExtCat.heq(C, Ac, X, ExtCat.comp(C, Ac, B, X, copair(X, u, v), mc), v),
    copair_uniq: @X: ExtCat.Obj(C) -> @k1: ExtCat.Hom(C, B, X) -> @k2: ExtCat.Hom(C, B, X) ->
                 ExtCat.heq(C, A, X, ExtCat.comp(C, A, B, X, k1, m), ExtCat.comp(C, A, B, X, k2, m)) ->
                 ExtCat.heq(C, Ac, X, ExtCat.comp(C, Ac, B, X, k1, mc), ExtCat.comp(C, Ac, B, X, k2, mc)) -> ExtCat.heq(C, B, X, k1, k2)
  }

def DecMono.m(-C: ExtCat, -A: ExtCat.Obj(C), -B: ExtCat.Obj(C), M: DecMono<C, A, B>) -> ExtCat.Hom(C, A, B): DecMono{m, _, _, _, _, _, _, _} = M; m
def DecMono.Ac(-C: ExtCat, -A: ExtCat.Obj(C), -B: ExtCat.Obj(C), M: DecMono<C, A, B>) -> ExtCat.Obj(C): DecMono{_, _, Ac, _, _, _, _, _} = M; Ac
def DecMono.mc(-C: ExtCat, -A: ExtCat.Obj(C), -B: ExtCat.Obj(C), M: DecMono<C, A, B>) -> ExtCat.Hom(C, DecMono.Ac(C, A, B, M), B): DecMono{_, _, _, mc, _, _, _, _} = M; mc

type HasSubobjClassifier<-C: ExtCat, -T: HasTerminal<C>> is Type:
  HasSubobjClassifier{
    Omega: ExtCat.Obj(C),
    true_arr: ExtCat.Hom(C, HasTerminal.One(C, T), Omega),
    false_arr: ExtCat.Hom(C, HasTerminal.One(C, T), Omega),
    chi: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> DecMono<C, A, B> -> ExtCat.Hom(C, B, Omega),
    chi_comm: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @M: DecMono<C, A, B> ->
              ExtCat.heq(C, A, Omega, ExtCat.comp(C, A, B, Omega, chi(A, B, M), DecMono.m(C, A, B, M)), ExtCat.comp(C, A, HasTerminal.One(C, T), Omega, true_arr, HasTerminal.bang(C, T, A))),
    chi_false: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @M: DecMono<C, A, B> ->
               ExtCat.heq(C, DecMono.Ac(C, A, B, M), Omega, ExtCat.comp(C, DecMono.Ac(C, A, B, M), B, Omega, chi(A, B, M), DecMono.mc(C, A, B, M)), ExtCat.comp(C, DecMono.Ac(C, A, B, M), HasTerminal.One(C, T), Omega, false_arr, HasTerminal.bang(C, T, DecMono.Ac(C, A, B, M)))),
    chi_pullback: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @M: DecMono<C, A, B> -> IsPullback<C, A, B, HasTerminal.One(C, T), Omega, chi(A, B, M), true_arr, DecMono.m(C, A, B, M), HasTerminal.bang(C, T, A)>,
    chi_uniq: @A: ExtCat.Obj(C) -> @B: ExtCat.Obj(C) -> @M: DecMono<C, A, B> -> @c: ExtCat.Hom(C, B, Omega) ->
              ExtCat.heq(C, A, Omega, ExtCat.comp(C, A, B, Omega, c, DecMono.m(C, A, B, M)), ExtCat.comp(C, A, HasTerminal.One(C, T), Omega, true_arr, HasTerminal.bang(C, T, A))) ->
              ExtCat.heq(C, DecMono.Ac(C, A, B, M), Omega, ExtCat.comp(C, DecMono.Ac(C, A, B, M), B, Omega, c, DecMono.mc(C, A, B, M)), ExtCat.comp(C, DecMono.Ac(C, A, B, M), HasTerminal.One(C, T), Omega, false_arr, HasTerminal.bang(C, T, DecMono.Ac(C, A, B, M)))) ->
              ExtCat.heq(C, B, Omega, c, chi(A, B, M))
  }

def HasSubobjClassifier.Omega(-C: ExtCat, -T: HasTerminal<C>, S: HasSubobjClassifier<C, T>) -> ExtCat.Obj(C): HasSubobjClassifier{Omega, _, _, _, _, _, _, _} = S; Omega
def HasSubobjClassifier.true_arr(-C: ExtCat, -T: HasTerminal<C>, S: HasSubobjClassifier<C, T>) -> ExtCat.Hom(C, HasTerminal.One(C, T), HasSubobjClassifier.Omega(C, T, S)): HasSubobjClassifier{_, true_arr, _, _, _, _, _, _} = S; true_arr
def HasSubobjClassifier.chi(-C: ExtCat, -T: HasTerminal<C>, S: HasSubobjClassifier<C, T>, A: ExtCat.Obj(C), B: ExtCat.Obj(C), M: DecMono<C, A, B>) -> ExtCat.Hom(C, B, HasSubobjClassifier.Omega(C, T, S)): HasSubobjClassifier{_, _, _, chi, _, _, _, _} = S; chi(A, B, M)

type HasNNO<-C: ExtCat, -T: HasTerminal<C>> is Type:
  HasNNO{
    NNO: ExtCat.Obj(C),
    zero_arr: ExtCat.Hom(C, HasTerminal.One(C, T), NNO),
    succ_arr: ExtCat.Hom(C, NNO, NNO),
    rec: @X: ExtCat.Obj(C) -> ExtCat.Hom(C, HasTerminal.One(C, T), X) -> ExtCat.Hom(C, X, X) -> ExtCat.Hom(C, NNO, X),
    rec_zero: @X: ExtCat.Obj(C) -> @z: ExtCat.Hom(C, HasTerminal.One(C, T), X) -> @s: ExtCat.Hom(C, X, X) ->
              ExtCat.heq(C, HasTerminal.One(C, T), X, ExtCat.comp(C, HasTerminal.One(C, T), NNO, X, rec(X, z, s), zero_arr), z),
    rec_succ: @X: ExtCat.Obj(C) -> @z: ExtCat.Hom(C, HasTerminal.One(C, T), X) -> @s: ExtCat.Hom(C, X, X) ->
              ExtCat.heq(C, NNO, X, ExtCat.comp(C, NNO, NNO, X, rec(X, z, s), succ_arr), ExtCat.comp(C, NNO, X, X, s, rec(X, z, s))),
    rec_uniq: @X: ExtCat.Obj(C) -> @z: ExtCat.Hom(C, HasTerminal.One(C, T), X) -> @s: ExtCat.Hom(C, X, X) -> @h: ExtCat.Hom(C, NNO, X) ->
              ExtCat.heq(C, HasTerminal.One(C, T), X, ExtCat.comp(C, HasTerminal.One(C, T), NNO, X, h, zero_arr), z) ->
              ExtCat.heq(C, NNO, X, ExtCat.comp(C, NNO, NNO, X, h, succ_arr), ExtCat.comp(C, NNO, X, X, s, h)) -> ExtCat.heq(C, NNO, X, h, rec(X, z, s))
  }

def HasNNO.NNO(-C: ExtCat, -T: HasTerminal<C>, NN: HasNNO<C, T>) -> ExtCat.Obj(C): HasNNO{NNO, _, _, _, _, _, _} = NN; NNO
def HasNNO.zero_arr(-C: ExtCat, -T: HasTerminal<C>, NN: HasNNO<C, T>) -> ExtCat.Hom(C, HasTerminal.One(C, T), HasNNO.NNO(C, T, NN)): HasNNO{_, zero_arr, _, _, _, _, _} = NN; zero_arr
def HasNNO.succ_arr(-C: ExtCat, -T: HasTerminal<C>, NN: HasNNO<C, T>) -> ExtCat.Hom(C, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)): HasNNO{_, _, succ_arr, _, _, _, _} = NN; succ_arr
def HasNNO.rec(-C: ExtCat, -T: HasTerminal<C>, NN: HasNNO<C, T>, X: ExtCat.Obj(C), z: ExtCat.Hom(C, HasTerminal.One(C, T), X), s: ExtCat.Hom(C, X, X)) -> ExtCat.Hom(C, HasNNO.NNO(C, T, NN), X): HasNNO{_, _, _, rec, _, _, _} = NN; rec(X, z, s)
def HasNNO.rec_zero(-C: ExtCat, -T: HasTerminal<C>, NN: HasNNO<C, T>, +X: ExtCat.Obj(C), +z: ExtCat.Hom(C, HasTerminal.One(C, T), X), +s: ExtCat.Hom(C, X, X)) -> ExtCat.heq(C, HasTerminal.One(C, T), X, ExtCat.comp(C, HasTerminal.One(C, T), HasNNO.NNO(C, T, NN), X, HasNNO.rec(C, T, NN, X, z, s), HasNNO.zero_arr(C, T, NN)), z): HasNNO{_, _, _, _, rec_zero, _, _} = NN; rec_zero(X, z, s)
def HasNNO.rec_succ(-C: ExtCat, -T: HasTerminal<C>, NN: HasNNO<C, T>, +X: ExtCat.Obj(C), +z: ExtCat.Hom(C, HasTerminal.One(C, T), X), +s: ExtCat.Hom(C, X, X)) -> ExtCat.heq(C, HasNNO.NNO(C, T, NN), X, ExtCat.comp(C, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN), X, HasNNO.rec(C, T, NN, X, z, s), HasNNO.succ_arr(C, T, NN)), ExtCat.comp(C, HasNNO.NNO(C, T, NN), X, X, s, HasNNO.rec(C, T, NN, X, z, s))): HasNNO{_, _, _, _, _, rec_succ, _} = NN; rec_succ(X, z, s)
def HasNNO.rec_uniq(-C: ExtCat, -T: HasTerminal<C>, NN: HasNNO<C, T>, +X: ExtCat.Obj(C), +z: ExtCat.Hom(C, HasTerminal.One(C, T), X), +s: ExtCat.Hom(C, X, X), +h: ExtCat.Hom(C, HasNNO.NNO(C, T, NN), X), hz: ExtCat.heq(C, HasTerminal.One(C, T), X, ExtCat.comp(C, HasTerminal.One(C, T), HasNNO.NNO(C, T, NN), X, h, HasNNO.zero_arr(C, T, NN)), z), hs: ExtCat.heq(C, HasNNO.NNO(C, T, NN), X, ExtCat.comp(C, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN), X, h, HasNNO.succ_arr(C, T, NN)), ExtCat.comp(C, HasNNO.NNO(C, T, NN), X, X, s, h))) -> ExtCat.heq(C, HasNNO.NNO(C, T, NN), X, h, HasNNO.rec(C, T, NN, X, z, s)): HasNNO{_, _, _, _, _, _, rec_uniq} = NN; rec_uniq(X, z, s, h, hz, hs)

type ElementaryToposNNO<-C: ExtCat> is Type:
  ElementaryToposNNO{term: HasTerminal<C>, prod: HasProducts<C>, eq: HasEqualizers<C>, exp: HasExponentials<C, prod>, subobj: HasSubobjClassifier<C, term>, nno: HasNNO<C, term>}

def ElementaryToposNNO.term(-C: ExtCat, ET: ElementaryToposNNO<C>) -> HasTerminal<C>: ElementaryToposNNO{term, _, _, _, _, _} = ET; term
def ElementaryToposNNO.prod(-C: ExtCat, ET: ElementaryToposNNO<C>) -> HasProducts<C>: ElementaryToposNNO{_, prod, _, _, _, _} = ET; prod
def ElementaryToposNNO.eq(-C: ExtCat, ET: ElementaryToposNNO<C>) -> HasEqualizers<C>: ElementaryToposNNO{_, _, eq, _, _, _} = ET; eq
def ElementaryToposNNO.exp(-C: ExtCat, ET: ElementaryToposNNO<C>) -> HasExponentials<C, ElementaryToposNNO.prod(C, ET)>: ElementaryToposNNO{_, _, _, exp, _, _} = ET; exp
def ElementaryToposNNO.subobj(-C: ExtCat, ET: ElementaryToposNNO<C>) -> HasSubobjClassifier<C, ElementaryToposNNO.term(C, ET)>: ElementaryToposNNO{_, _, _, _, subobj, _} = ET; subobj
def ElementaryToposNNO.nno(-C: ExtCat, ET: ElementaryToposNNO<C>) -> HasNNO<C, ElementaryToposNNO.term(C, ET)>: ElementaryToposNNO{_, _, _, _, _, nno} = ET; nno

def thm_topos_pullback(~C: ExtCat, ~ET: ElementaryToposNNO<C>, +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +D: ExtCat.Obj(C), +f: ExtCat.Hom(C, A, D), +g: ExtCat.Hom(C, B, D)) -> Pullback<C, A, B, D, f, g>:
  pullback_from_prod_eq(~C, ~ElementaryToposNNO.prod(C, ET), ~ElementaryToposNNO.eq(C, ET), A, B, D, f, g)

# ----------------------------------------------------------------------------
# 4. Generic Lawvere ETCS Theorem: Internal Peano Addition from CCC + NNO
# ----------------------------------------------------------------------------

def pair_comp_distrib(~C: ExtCat, ~P: HasProducts<C>, +W: ExtCat.Obj(C), +X: ExtCat.Obj(C), +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f: ExtCat.Hom(C, X, A), +g: ExtCat.Hom(C, X, B), +u: ExtCat.Hom(C, W, X)) -> ExtCat.heq(C, W, HasProducts.Prod(C, P, A, B), ExtCat.comp(C, W, X, HasProducts.Prod(C, P, A, B), HasProducts.pair(C, P, X, A, B, f, g), u), HasProducts.pair(C, P, W, A, B, ExtCat.comp(C, W, X, A, f, u), ExtCat.comp(C, W, X, B, g, u))):
  +ab = HasProducts.Prod(C, P, A, B); +fst = HasProducts.fst(C, P, A, B); +snd = HasProducts.snd(C, P, A, B); +pfg = HasProducts.pair(C, P, X, A, B, f, g)
  +hl = ExtCat.heq_trans(C, W, A, ExtCat.comp(C, W, ab, A, fst, ExtCat.comp(C, W, X, ab, pfg, u)), ExtCat.comp(C, W, X, A, ExtCat.comp(C, X, ab, A, fst, pfg), u), ExtCat.comp(C, W, X, A, f, u),
    ExtCat.heq_sym(C, W, A, ExtCat.comp(C, W, X, A, ExtCat.comp(C, X, ab, A, fst, pfg), u), ExtCat.comp(C, W, ab, A, fst, ExtCat.comp(C, W, X, ab, pfg, u)), ExtCat.comp_assoc(C, W, X, ab, A, fst, pfg, u)),
    comp_congr_l(~C, W, X, A, ExtCat.comp(C, X, ab, A, fst, pfg), f, u, HasProducts.fst_pair(C, P, X, A, B, f, g)))
  +hr = ExtCat.heq_trans(C, W, B, ExtCat.comp(C, W, ab, B, snd, ExtCat.comp(C, W, X, ab, pfg, u)), ExtCat.comp(C, W, X, B, ExtCat.comp(C, X, ab, B, snd, pfg), u), ExtCat.comp(C, W, X, B, g, u),
    ExtCat.heq_sym(C, W, B, ExtCat.comp(C, W, X, B, ExtCat.comp(C, X, ab, B, snd, pfg), u), ExtCat.comp(C, W, ab, B, snd, ExtCat.comp(C, W, X, ab, pfg, u)), ExtCat.comp_assoc(C, W, X, ab, B, snd, pfg, u)),
    comp_congr_l(~C, W, X, B, ExtCat.comp(C, X, ab, B, snd, pfg), g, u, HasProducts.snd_pair(C, P, X, A, B, f, g)))
  HasProducts.pair_uniq(C, P, W, A, B, ExtCat.comp(C, W, X, A, f, u), ExtCat.comp(C, W, X, B, g, u), ExtCat.comp(C, W, X, ab, pfg, u), hl, hr)

def pair_congr(~C: ExtCat, ~P: HasProducts<C>, +X: ExtCat.Obj(C), +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +f1: ExtCat.Hom(C, X, A), +f2: ExtCat.Hom(C, X, A), +g1: ExtCat.Hom(C, X, B), +g2: ExtCat.Hom(C, X, B), ef: ExtCat.heq(C, X, A, f1, f2), eg: ExtCat.heq(C, X, B, g1, g2)) -> ExtCat.heq(C, X, HasProducts.Prod(C, P, A, B), HasProducts.pair(C, P, X, A, B, f1, g1), HasProducts.pair(C, P, X, A, B, f2, g2)):
  +ab = HasProducts.Prod(C, P, A, B)
  HasProducts.pair_uniq(C, P, X, A, B, f2, g2, HasProducts.pair(C, P, X, A, B, f1, g1),
    ExtCat.heq_trans(C, X, A, ExtCat.comp(C, X, ab, A, HasProducts.fst(C, P, A, B), HasProducts.pair(C, P, X, A, B, f1, g1)), f1, f2, HasProducts.fst_pair(C, P, X, A, B, f1, g1), ef),
    ExtCat.heq_trans(C, X, B, ExtCat.comp(C, X, ab, B, HasProducts.snd(C, P, A, B), HasProducts.pair(C, P, X, A, B, f1, g1)), g1, g2, HasProducts.snd_pair(C, P, X, A, B, f1, g1), eg))

# Generic CCC beta-fusion: `eval ∘ ⟨curry(h) ∘ u, v⟩ ~ h ∘ ⟨u, v⟩`.
def eval_curry_apply(~C: ExtCat, ~P: HasProducts<C>, ~EX: HasExponentials<C, P>, +W: ExtCat.Obj(C), +X: ExtCat.Obj(C), +A: ExtCat.Obj(C), +B: ExtCat.Obj(C), +h: ExtCat.Hom(C, HasProducts.Prod(C, P, X, A), B), +u: ExtCat.Hom(C, W, X), +v: ExtCat.Hom(C, W, A)) -> ExtCat.heq(C, W, B, ExtCat.comp(C, W, HasProducts.Prod(C, P, HasExponentials.Exp(C, P, EX, A, B), A), B, HasExponentials.eval(C, P, EX, A, B), HasProducts.pair(C, P, W, HasExponentials.Exp(C, P, EX, A, B), A, ExtCat.comp(C, W, X, HasExponentials.Exp(C, P, EX, A, B), HasExponentials.curry(C, P, EX, X, A, B, h), u), v)), ExtCat.comp(C, W, HasProducts.Prod(C, P, X, A), B, h, HasProducts.pair(C, P, W, X, A, u, v))):
  +xa = HasProducts.Prod(C, P, X, A); +eb = HasExponentials.Exp(C, P, EX, A, B); +eba = HasProducts.Prod(C, P, eb, A)
  +ch = HasExponentials.curry(C, P, EX, X, A, B, h); +ev = HasExponentials.eval(C, P, EX, A, B); +uv = HasProducts.pair(C, P, W, X, A, u, v)
  +p_ch = HasProducts.pair(C, P, xa, eb, A, ExtCat.comp(C, xa, X, eb, ch, HasProducts.fst(C, P, X, A)), HasProducts.snd(C, P, X, A))
  +hl = ExtCat.heq_trans(C, W, eb, ExtCat.comp(C, W, xa, eb, ExtCat.comp(C, xa, X, eb, ch, HasProducts.fst(C, P, X, A)), uv),
    ExtCat.comp(C, W, X, eb, ch, ExtCat.comp(C, W, xa, X, HasProducts.fst(C, P, X, A), uv)), ExtCat.comp(C, W, X, eb, ch, u),
    ExtCat.comp_assoc(C, W, xa, X, eb, ch, HasProducts.fst(C, P, X, A), uv),
    comp_congr_r(~C, W, X, eb, ch, ExtCat.comp(C, W, xa, X, HasProducts.fst(C, P, X, A), uv), u, HasProducts.fst_pair(C, P, W, X, A, u, v)))
  +hp = ExtCat.heq_sym(C, W, eba, ExtCat.comp(C, W, xa, eba, p_ch, uv), HasProducts.pair(C, P, W, eb, A, ExtCat.comp(C, W, X, eb, ch, u), v),
    ExtCat.heq_trans(C, W, eba, ExtCat.comp(C, W, xa, eba, p_ch, uv),
      HasProducts.pair(C, P, W, eb, A, ExtCat.comp(C, W, xa, eb, ExtCat.comp(C, xa, X, eb, ch, HasProducts.fst(C, P, X, A)), uv), ExtCat.comp(C, W, xa, A, HasProducts.snd(C, P, X, A), uv)),
      HasProducts.pair(C, P, W, eb, A, ExtCat.comp(C, W, X, eb, ch, u), v),
      pair_comp_distrib(~C, ~P, W, xa, eb, A, ExtCat.comp(C, xa, X, eb, ch, HasProducts.fst(C, P, X, A)), HasProducts.snd(C, P, X, A), uv),
      pair_congr(~C, ~P, W, eb, A, ExtCat.comp(C, W, xa, eb, ExtCat.comp(C, xa, X, eb, ch, HasProducts.fst(C, P, X, A)), uv), ExtCat.comp(C, W, X, eb, ch, u), ExtCat.comp(C, W, xa, A, HasProducts.snd(C, P, X, A), uv), v, hl, HasProducts.snd_pair(C, P, W, X, A, u, v))))
  heq_trans3(~C, W, B, ExtCat.comp(C, W, eba, B, ev, HasProducts.pair(C, P, W, eb, A, ExtCat.comp(C, W, X, eb, ch, u), v)), ExtCat.comp(C, W, eba, B, ev, ExtCat.comp(C, W, xa, eba, p_ch, uv)), ExtCat.comp(C, W, xa, B, ExtCat.comp(C, xa, eba, B, ev, p_ch), uv), ExtCat.comp(C, W, xa, B, h, uv),
    comp_congr_r(~C, W, eba, B, ev, HasProducts.pair(C, P, W, eb, A, ExtCat.comp(C, W, X, eb, ch, u), v), ExtCat.comp(C, W, xa, eba, p_ch, uv), hp),
    ExtCat.heq_sym(C, W, B, ExtCat.comp(C, W, xa, B, ExtCat.comp(C, xa, eba, B, ev, p_ch), uv), ExtCat.comp(C, W, eba, B, ev, ExtCat.comp(C, W, xa, eba, p_ch, uv)), ExtCat.comp_assoc(C, W, xa, eba, B, ev, p_ch, uv)),
    comp_congr_l(~C, W, xa, B, ExtCat.comp(C, xa, eba, B, ev, p_ch), h, uv, HasExponentials.eval_curry(C, P, EX, X, A, B, h)))

def nno_add_z(~C: ExtCat, ~T: HasTerminal<C>, ~P: HasProducts<C>, ~EX: HasExponentials<C, P>, ~NN: HasNNO<C, T>) -> ExtCat.Hom(C, HasTerminal.One(C, T), HasExponentials.Exp(C, P, EX, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN))):
  +one = HasTerminal.One(C, T); +nat = HasNNO.NNO(C, T, NN); HasExponentials.curry(C, P, EX, one, nat, nat, HasProducts.snd(C, P, one, nat))

def nno_add_s(~C: ExtCat, ~T: HasTerminal<C>, ~P: HasProducts<C>, ~EX: HasExponentials<C, P>, ~NN: HasNNO<C, T>) -> ExtCat.Hom(C, HasExponentials.Exp(C, P, EX, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)), HasExponentials.Exp(C, P, EX, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN))):
  +nat = HasNNO.NNO(C, T, NN); +en = HasExponentials.Exp(C, P, EX, nat, nat)
  HasExponentials.curry(C, P, EX, en, nat, nat, ExtCat.comp(C, HasProducts.Prod(C, P, en, nat), nat, nat, HasNNO.succ_arr(C, T, NN), HasExponentials.eval(C, P, EX, nat, nat)))

def nno_add_cur(~C: ExtCat, ~T: HasTerminal<C>, ~P: HasProducts<C>, ~EX: HasExponentials<C, P>, ~NN: HasNNO<C, T>) -> ExtCat.Hom(C, HasNNO.NNO(C, T, NN), HasExponentials.Exp(C, P, EX, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN))):
  +nat = HasNNO.NNO(C, T, NN); +en = HasExponentials.Exp(C, P, EX, nat, nat)
  HasNNO.rec(C, T, NN, en, nno_add_z(~C, ~T, ~P, ~EX, ~NN), nno_add_s(~C, ~T, ~P, ~EX, ~NN))

def nno_add(~C: ExtCat, ~T: HasTerminal<C>, ~P: HasProducts<C>, ~EX: HasExponentials<C, P>, ~NN: HasNNO<C, T>) -> ExtCat.Hom(C, HasProducts.Prod(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)), HasNNO.NNO(C, T, NN)):
  +nat = HasNNO.NNO(C, T, NN); +nn = HasProducts.Prod(C, P, nat, nat); +en = HasExponentials.Exp(C, P, EX, nat, nat)
  ExtCat.comp(C, nn, HasProducts.Prod(C, P, en, nat), nat, HasExponentials.eval(C, P, EX, nat, nat),
    HasProducts.pair(C, P, nn, en, nat, ExtCat.comp(C, nn, nat, en, nno_add_cur(~C, ~T, ~P, ~EX, ~NN), HasProducts.fst(C, P, nat, nat)), HasProducts.snd(C, P, nat, nat)))

type NNOAdditionCert<-C: ExtCat, -T: HasTerminal<C>, -P: HasProducts<C>, -NN: HasNNO<C, T>> is Data:
  NNOAdditionCert{
    add: ExtCat.Hom(C, HasProducts.Prod(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)), HasNNO.NNO(C, T, NN)),
    add_zero_l: ExtCat.heq(C, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN),
      ExtCat.comp(C, HasNNO.NNO(C, T, NN), HasProducts.Prod(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)), HasNNO.NNO(C, T, NN), add,
        HasProducts.pair(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN),
          ExtCat.comp(C, HasNNO.NNO(C, T, NN), HasTerminal.One(C, T), HasNNO.NNO(C, T, NN), HasNNO.zero_arr(C, T, NN), HasTerminal.bang(C, T, HasNNO.NNO(C, T, NN))),
          ExtCat.id(C, HasNNO.NNO(C, T, NN)))), ExtCat.id(C, HasNNO.NNO(C, T, NN))),
    add_succ_l: ExtCat.heq(C, HasProducts.Prod(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)), HasNNO.NNO(C, T, NN),
      ExtCat.comp(C, HasProducts.Prod(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)), HasProducts.Prod(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)), HasNNO.NNO(C, T, NN), add,
        HasProducts.pair(C, P, HasProducts.Prod(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)), HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN),
          ExtCat.comp(C, HasProducts.Prod(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)), HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN), HasNNO.succ_arr(C, T, NN), HasProducts.fst(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN))),
          HasProducts.snd(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)))),
      ExtCat.comp(C, HasProducts.Prod(C, P, HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN)), HasNNO.NNO(C, T, NN), HasNNO.NNO(C, T, NN), HasNNO.succ_arr(C, T, NN), add))
  }

def thm_nno_addition_exists(~C: ExtCat, ~T: HasTerminal<C>, ~P: HasProducts<C>, ~EX: HasExponentials<C, P>, ~NN: HasNNO<C, T>) -> NNOAdditionCert<C, T, P, NN>:
  +one = HasTerminal.One(C, T); +nat = HasNNO.NNO(C, T, NN); +nn = HasProducts.Prod(C, P, nat, nat)
  +en = HasExponentials.Exp(C, P, EX, nat, nat); +enn = HasProducts.Prod(C, P, en, nat); +onen = HasProducts.Prod(C, P, one, nat)
  +fst_nn = HasProducts.fst(C, P, nat, nat); +snd_nn = HasProducts.snd(C, P, nat, nat)
  +ev = HasExponentials.eval(C, P, EX, nat, nat); +zr = HasNNO.zero_arr(C, T, NN); +sc = HasNNO.succ_arr(C, T, NN); +bg = HasTerminal.bang(C, T, nat)
  +z0 = nno_add_z(~C, ~T, ~P, ~EX, ~NN); +s0 = nno_add_s(~C, ~T, ~P, ~EX, ~NN); +ac = nno_add_cur(~C, ~T, ~P, ~EX, ~NN); +add_m = nno_add(~C, ~T, ~P, ~EX, ~NN)
  +p_ac = HasProducts.pair(C, P, nn, en, nat, ExtCat.comp(C, nn, nat, en, ac, fst_nn), snd_nn)
  +j0 = HasProducts.pair(C, P, nat, nat, nat, ExtCat.comp(C, nat, one, nat, zr, bg), ExtCat.id(C, nat))
  +hl0 = heq_trans3(~C, nat, en, ExtCat.comp(C, nat, nn, en, ExtCat.comp(C, nn, nat, en, ac, fst_nn), j0), ExtCat.comp(C, nat, nat, en, ac, ExtCat.comp(C, nat, nn, nat, fst_nn, j0)), ExtCat.comp(C, nat, nat, en, ac, ExtCat.comp(C, nat, one, nat, zr, bg)), ExtCat.comp(C, nat, one, en, z0, bg),
    ExtCat.comp_assoc(C, nat, nn, nat, en, ac, fst_nn, j0),
    comp_congr_r(~C, nat, nat, en, ac, ExtCat.comp(C, nat, nn, nat, fst_nn, j0), ExtCat.comp(C, nat, one, nat, zr, bg), HasProducts.fst_pair(C, P, nat, nat, nat, ExtCat.comp(C, nat, one, nat, zr, bg), ExtCat.id(C, nat))),
    ExtCat.heq_trans(C, nat, en, ExtCat.comp(C, nat, nat, en, ac, ExtCat.comp(C, nat, one, nat, zr, bg)), ExtCat.comp(C, nat, one, en, ExtCat.comp(C, one, nat, en, ac, zr), bg), ExtCat.comp(C, nat, one, en, z0, bg),
      ExtCat.heq_sym(C, nat, en, ExtCat.comp(C, nat, one, en, ExtCat.comp(C, one, nat, en, ac, zr), bg), ExtCat.comp(C, nat, nat, en, ac, ExtCat.comp(C, nat, one, nat, zr, bg)), ExtCat.comp_assoc(C, nat, one, nat, en, ac, zr, bg)),
      comp_congr_l(~C, nat, one, en, ExtCat.comp(C, one, nat, en, ac, zr), z0, bg, HasNNO.rec_zero(C, T, NN, en, z0, s0))))
  +hp0 = ExtCat.heq_trans(C, nat, enn, ExtCat.comp(C, nat, nn, enn, p_ac, j0),
    HasProducts.pair(C, P, nat, en, nat, ExtCat.comp(C, nat, nn, en, ExtCat.comp(C, nn, nat, en, ac, fst_nn), j0), ExtCat.comp(C, nat, nn, nat, snd_nn, j0)),
    HasProducts.pair(C, P, nat, en, nat, ExtCat.comp(C, nat, one, en, z0, bg), ExtCat.id(C, nat)),
    pair_comp_distrib(~C, ~P, nat, nn, en, nat, ExtCat.comp(C, nn, nat, en, ac, fst_nn), snd_nn, j0),
    pair_congr(~C, ~P, nat, en, nat, ExtCat.comp(C, nat, nn, en, ExtCat.comp(C, nn, nat, en, ac, fst_nn), j0), ExtCat.comp(C, nat, one, en, z0, bg), ExtCat.comp(C, nat, nn, nat, snd_nn, j0), ExtCat.id(C, nat), hl0, HasProducts.snd_pair(C, P, nat, nat, nat, ExtCat.comp(C, nat, one, nat, zr, bg), ExtCat.id(C, nat))))
  +h_zero = heq_trans3(~C, nat, nat, ExtCat.comp(C, nat, nn, nat, add_m, j0), ExtCat.comp(C, nat, enn, nat, ev, ExtCat.comp(C, nat, nn, enn, p_ac, j0)), ExtCat.comp(C, nat, enn, nat, ev, HasProducts.pair(C, P, nat, en, nat, ExtCat.comp(C, nat, one, en, z0, bg), ExtCat.id(C, nat))), ExtCat.id(C, nat),
    ExtCat.comp_assoc(C, nat, nn, enn, nat, ev, p_ac, j0),
    comp_congr_r(~C, nat, enn, nat, ev, ExtCat.comp(C, nat, nn, enn, p_ac, j0), HasProducts.pair(C, P, nat, en, nat, ExtCat.comp(C, nat, one, en, z0, bg), ExtCat.id(C, nat)), hp0),
    ExtCat.heq_trans(C, nat, nat, ExtCat.comp(C, nat, enn, nat, ev, HasProducts.pair(C, P, nat, en, nat, ExtCat.comp(C, nat, one, en, z0, bg), ExtCat.id(C, nat))), ExtCat.comp(C, nat, onen, nat, HasProducts.snd(C, P, one, nat), HasProducts.pair(C, P, nat, one, nat, bg, ExtCat.id(C, nat))), ExtCat.id(C, nat),
      eval_curry_apply(~C, ~P, ~EX, nat, one, nat, nat, HasProducts.snd(C, P, one, nat), bg, ExtCat.id(C, nat)), HasProducts.snd_pair(C, P, nat, one, nat, bg, ExtCat.id(C, nat))))
  +js = HasProducts.pair(C, P, nn, nat, nat, ExtCat.comp(C, nn, nat, nat, sc, fst_nn), snd_nn)
  +hls = heq_trans3(~C, nn, en, ExtCat.comp(C, nn, nn, en, ExtCat.comp(C, nn, nat, en, ac, fst_nn), js), ExtCat.comp(C, nn, nat, en, ac, ExtCat.comp(C, nn, nn, nat, fst_nn, js)), ExtCat.comp(C, nn, nat, en, ac, ExtCat.comp(C, nn, nat, nat, sc, fst_nn)), ExtCat.comp(C, nn, en, en, s0, ExtCat.comp(C, nn, nat, en, ac, fst_nn)),
    ExtCat.comp_assoc(C, nn, nn, nat, en, ac, fst_nn, js),
    comp_congr_r(~C, nn, nat, en, ac, ExtCat.comp(C, nn, nn, nat, fst_nn, js), ExtCat.comp(C, nn, nat, nat, sc, fst_nn), HasProducts.fst_pair(C, P, nn, nat, nat, ExtCat.comp(C, nn, nat, nat, sc, fst_nn), snd_nn)),
    heq_trans3(~C, nn, en, ExtCat.comp(C, nn, nat, en, ac, ExtCat.comp(C, nn, nat, nat, sc, fst_nn)), ExtCat.comp(C, nn, nat, en, ExtCat.comp(C, nat, nat, en, ac, sc), fst_nn), ExtCat.comp(C, nn, nat, en, ExtCat.comp(C, nat, en, en, s0, ac), fst_nn), ExtCat.comp(C, nn, en, en, s0, ExtCat.comp(C, nn, nat, en, ac, fst_nn)),
      ExtCat.heq_sym(C, nn, en, ExtCat.comp(C, nn, nat, en, ExtCat.comp(C, nat, nat, en, ac, sc), fst_nn), ExtCat.comp(C, nn, nat, en, ac, ExtCat.comp(C, nn, nat, nat, sc, fst_nn)), ExtCat.comp_assoc(C, nn, nat, nat, en, ac, sc, fst_nn)),
      comp_congr_l(~C, nn, nat, en, ExtCat.comp(C, nat, nat, en, ac, sc), ExtCat.comp(C, nat, en, en, s0, ac), fst_nn, HasNNO.rec_succ(C, T, NN, en, z0, s0)), ExtCat.comp_assoc(C, nn, nat, en, en, s0, ac, fst_nn)))
  +hps = ExtCat.heq_trans(C, nn, enn, ExtCat.comp(C, nn, nn, enn, p_ac, js),
    HasProducts.pair(C, P, nn, en, nat, ExtCat.comp(C, nn, nn, en, ExtCat.comp(C, nn, nat, en, ac, fst_nn), js), ExtCat.comp(C, nn, nn, nat, snd_nn, js)),
    HasProducts.pair(C, P, nn, en, nat, ExtCat.comp(C, nn, en, en, s0, ExtCat.comp(C, nn, nat, en, ac, fst_nn)), snd_nn),
    pair_comp_distrib(~C, ~P, nn, nn, en, nat, ExtCat.comp(C, nn, nat, en, ac, fst_nn), snd_nn, js),
    pair_congr(~C, ~P, nn, en, nat, ExtCat.comp(C, nn, nn, en, ExtCat.comp(C, nn, nat, en, ac, fst_nn), js), ExtCat.comp(C, nn, en, en, s0, ExtCat.comp(C, nn, nat, en, ac, fst_nn)), ExtCat.comp(C, nn, nn, nat, snd_nn, js), snd_nn, hls, HasProducts.snd_pair(C, P, nn, nat, nat, ExtCat.comp(C, nn, nat, nat, sc, fst_nn), snd_nn)))
  +h_succ = heq_trans3(~C, nn, nat, ExtCat.comp(C, nn, nn, nat, add_m, js), ExtCat.comp(C, nn, enn, nat, ev, ExtCat.comp(C, nn, nn, enn, p_ac, js)), ExtCat.comp(C, nn, enn, nat, ev, HasProducts.pair(C, P, nn, en, nat, ExtCat.comp(C, nn, en, en, s0, ExtCat.comp(C, nn, nat, en, ac, fst_nn)), snd_nn)), ExtCat.comp(C, nn, nat, nat, sc, add_m),
    ExtCat.comp_assoc(C, nn, nn, enn, nat, ev, p_ac, js),
    comp_congr_r(~C, nn, enn, nat, ev, ExtCat.comp(C, nn, nn, enn, p_ac, js), HasProducts.pair(C, P, nn, en, nat, ExtCat.comp(C, nn, en, en, s0, ExtCat.comp(C, nn, nat, en, ac, fst_nn)), snd_nn), hps),
    ExtCat.heq_trans(C, nn, nat, ExtCat.comp(C, nn, enn, nat, ev, HasProducts.pair(C, P, nn, en, nat, ExtCat.comp(C, nn, en, en, s0, ExtCat.comp(C, nn, nat, en, ac, fst_nn)), snd_nn)), ExtCat.comp(C, nn, enn, nat, ExtCat.comp(C, enn, nat, nat, sc, ev), p_ac), ExtCat.comp(C, nn, nat, nat, sc, add_m),
      eval_curry_apply(~C, ~P, ~EX, nn, en, nat, nat, ExtCat.comp(C, enn, nat, nat, sc, ev), ExtCat.comp(C, nn, nat, en, ac, fst_nn), snd_nn), ExtCat.comp_assoc(C, nn, enn, nat, nat, sc, ev, p_ac)))
  NNOAdditionCert{add_m, h_zero, h_succ}

def thm_topos_nno_addition(~C: ExtCat, ~ET: ElementaryToposNNO<C>) -> NNOAdditionCert<C, ElementaryToposNNO.term(C, ET), ElementaryToposNNO.prod(C, ET), ElementaryToposNNO.nno(C, ET)>:
  thm_nno_addition_exists(~C, ~ElementaryToposNNO.term(C, ET), ~ElementaryToposNNO.prod(C, ET), ~ElementaryToposNNO.exp(C, ET), ~ElementaryToposNNO.nno(C, ET))

# ----------------------------------------------------------------------------
# 5. Concrete Constructive Realization: `SetoidCat()` (Lambek-Scott ETCS Topos)
# ----------------------------------------------------------------------------

type TObj is Data:
  TOne{}
  TBool{}
  TNat{}
  TProd{a: TObj, b: TObj}
  TSum{a: TObj, b: TObj}
  TExp{a: TObj, b: TObj}
  TEq{a: TObj, b: TObj, f: THom<a, b>, g: THom<a, b>}

type THom<-a: TObj, -b: TObj> is Data:
  HId{eq: {a == b : TObj}}
  HComp{m: TObj, g: THom<m, b>, f: THom<a, m>}
  HBang{eqb: {b == TOne{} : TObj}}
  HFst{x: TObj, y: TObj, eqa: {a == TProd{x, y} : TObj}, eqb: {b == x : TObj}}
  HSnd{x: TObj, y: TObj, eqa: {a == TProd{x, y} : TObj}, eqb: {b == y : TObj}}
  HPair{x: TObj, y: TObj, eqb: {b == TProd{x, y} : TObj}, f: THom<a, x>, g: THom<a, y>}
  HInl{x: TObj, y: TObj, eqa: {a == x : TObj}, eqb: {b == TSum{x, y} : TObj}}
  HInr{x: TObj, y: TObj, eqa: {a == y : TObj}, eqb: {b == TSum{x, y} : TObj}}
  HCopair{x: TObj, y: TObj, eqa: {a == TSum{x, y} : TObj}, u: THom<x, b>, v: THom<y, b>}
  HInlExtract{x: TObj, y: TObj, s: TObj, eqs: {s == TSum{x, y} : TObj}, eqb: {b == x : TObj}, h: THom<a, s>,
    pf: THomEq<a, TBool{}, HComp{s, HCopair{x, y, eqs, HComp{TOne{}, HTrue{{==}, {==}}, HBang{{==}}}, HComp{TOne{}, HFalse{{==}, {==}}, HBang{{==}}}}, h}, HComp{TOne{}, HTrue{{==}, {==}}, HBang{{==}}}>}
  HEqArr{x: TObj, y: TObj, f: THom<x, y>, g: THom<x, y>, eqa: {a == TEq{x, y, f, g} : TObj}, eqb: {b == x : TObj}}
  HEqLift{x: TObj, y: TObj, f: THom<x, y>, g: THom<x, y>, eqb: {b == TEq{x, y, f, g} : TObj}, h: THom<a, x>, pf: THomEq<a, y, HComp{x, f, h}, HComp{x, g, h}>}
  HEval{x: TObj, y: TObj, e: TObj, eqe: {e == TExp{x, y} : TObj}, eqa: {a == TProd{e, x} : TObj}, eqb: {b == y : TObj}}
  HCurry{x: TObj, y: TObj, p: TObj, eqp: {p == TProd{a, x} : TObj}, eqb: {b == TExp{x, y} : TObj}, h: THom<p, y>}
  HTrue{eqa: {a == TOne{} : TObj}, eqb: {b == TBool{} : TObj}}
  HFalse{eqa: {a == TOne{} : TObj}, eqb: {b == TBool{} : TObj}}
  HZero{eqa: {a == TOne{} : TObj}, eqb: {b == TNat{} : TObj}}
  HSucc{eqa: {a == TNat{} : TObj}, eqb: {b == TNat{} : TObj}}
  HRec{o: TObj, eqo: {o == TOne{} : TObj}, eqa: {a == TNat{} : TObj}, z: THom<o, b>, s: THom<b, b>}

type THomEq<-a: TObj, -b: TObj, -f: THom<a, b>, -g: THom<a, b>> is Data:
  ERefl{eq: {f == g : THom<a, b>}}
  ESym{sub: THomEq<a, b, g, f>}
  ETrans{m: THom<a, b>, e1: THomEq<a, b, f, m>, e2: THomEq<a, b, m, g>}
  ECompCongr{mid: TObj, g1: THom<mid, b>, g2: THom<mid, b>, f1: THom<a, mid>, f2: THom<a, mid>, eqf: {f == HComp{mid, g1, f1} : THom<a, b>}, eqg: {g == HComp{mid, g2, f2} : THom<a, b>}, eg: THomEq<mid, b, g1, g2>, ef: THomEq<a, mid, f1, f2>}
  EIdL{eqf: {f == HComp{b, HId{{==}}, g} : THom<a, b>}}
  EIdR{eqf: {f == HComp{a, g, HId{{==}}} : THom<a, b>}}
  EAssoc{m1: TObj, m2: TObj, h: THom<m2, b>, k: THom<m1, m2>, u: THom<a, m1>, eqf: {f == HComp{m1, HComp{m2, h, k}, u} : THom<a, b>}, eqg: {g == HComp{m2, h, HComp{m1, k, u}} : THom<a, b>}}
  EBangUniq{eqb: {b == TOne{} : TObj}, eqg: {g == HBang{eqb} : THom<a, b>}}
  EFstPair{y: TObj, u: THom<a, b>, v: THom<a, y>, eqf: {f == HComp{TProd{b, y}, HFst{b, y, {==}, {==}}, HPair{b, y, {==}, u, v}} : THom<a, b>}, eqg: {g == u : THom<a, b>}}
  ESndPair{x: TObj, u: THom<a, x>, v: THom<a, b>, eqf: {f == HComp{TProd{x, b}, HSnd{x, b, {==}, {==}}, HPair{x, b, {==}, u, v}} : THom<a, b>}, eqg: {g == v : THom<a, b>}}
  EPairUniq{x: TObj, y: TObj, eqb: {b == TProd{x, y} : TObj}, u: THom<a, x>, v: THom<a, y>, eqg: {g == HPair{x, y, eqb, u, v} : THom<a, b>}, hf: THomEq<a, x, HComp{b, HFst{x, y, eqb, {==}}, f}, u>, hg: THomEq<a, y, HComp{b, HSnd{x, y, eqb, {==}}, f}, v>}
  ECopairL{y: TObj, u: THom<a, b>, v: THom<y, b>, eqf: {f == HComp{TSum{a, y}, HCopair{a, y, {==}, u, v}, HInl{a, y, {==}, {==}}} : THom<a, b>}, eqg: {g == u : THom<a, b>}}
  ECopairR{x: TObj, u: THom<x, b>, v: THom<a, b>, eqf: {f == HComp{TSum{x, a}, HCopair{x, a, {==}, u, v}, HInr{x, a, {==}, {==}}} : THom<a, b>}, eqg: {g == v : THom<a, b>}}
  ECopairUniq{x: TObj, y: TObj, eqa: {a == TSum{x, y} : TObj}, hl: THomEq<x, b, HComp{a, f, HInl{x, y, {==}, eqa}}, HComp{a, g, HInl{x, y, {==}, eqa}}>, hr: THomEq<y, b, HComp{a, f, HInr{x, y, {==}, eqa}}, HComp{a, g, HInr{x, y, {==}, eqa}}>}
  EInlExtract{x: TObj, y: TObj, eqb: {b == TSum{x, y} : TObj}, pf: THomEq<a, TBool{}, HComp{b, HCopair{x, y, eqb, HComp{TOne{}, HTrue{{==}, {==}}, HBang{{==}}}, HComp{TOne{}, HFalse{{==}, {==}}, HBang{{==}}}}, g}, HComp{TOne{}, HTrue{{==}, {==}}, HBang{{==}}}>, eqf: {f == HComp{x, HInl{x, y, {==}, eqb}, HInlExtract{x, y, b, eqb, {==}, g, pf}} : THom<a, b>}}
  EEqComm{x: TObj, u: THom<x, b>, v: THom<x, b>, eqa: {a == TEq{x, b, u, v} : TObj}, eqf: {f == HComp{x, u, HEqArr{x, b, u, v, eqa, {==}}} : THom<a, b>}, eqg: {g == HComp{x, v, HEqArr{x, b, u, v, eqa, {==}}} : THom<a, b>}}
  EEqLiftComm{y: TObj, u: THom<b, y>, v: THom<b, y>, h: THom<a, b>, pf: THomEq<a, y, HComp{b, u, h}, HComp{b, v, h}>, eqf: {f == HComp{TEq{b, y, u, v}, HEqArr{b, y, u, v, {==}, {==}}, HEqLift{b, y, u, v, {==}, h, pf}} : THom<a, b>}, eqg: {g == h : THom<a, b>}}
  EEqUniq{x: TObj, y: TObj, u: THom<x, y>, v: THom<x, y>, eqb: {b == TEq{x, y, u, v} : TObj}, h: THom<a, x>, pf: THomEq<a, y, HComp{x, u, h}, HComp{x, v, h}>, eqg: {g == HEqLift{x, y, u, v, eqb, h, pf} : THom<a, b>}, hk: THomEq<a, x, HComp{b, HEqArr{x, y, u, v, eqb, {==}}, f}, h>}
  EEvalCurry{x: TObj, y: TObj, eqa: {a == TProd{x, y} : TObj}, eqf: {f == HComp{TProd{TExp{y, b}, y}, HEval{y, b, TExp{y, b}, {==}, {==}, {==}}, HPair{TExp{y, b}, y, {==}, HComp{x, HCurry{y, b, a, eqa, {==}, g}, HFst{x, y, eqa, {==}}}, HSnd{x, y, eqa, {==}}}} : THom<a, b>}}
  ECurryUniq{x: TObj, y: TObj, eqb: {b == TExp{x, y} : TObj}, h: THom<TProd{a, x}, y>, eqg: {g == HCurry{x, y, TProd{a, x}, {==}, eqb, h} : THom<a, b>}, hk: THomEq<TProd{a, x}, y, HComp{TProd{b, x}, HEval{x, y, b, eqb, {==}, {==}}, HPair{b, x, {==}, HComp{a, f, HFst{a, x, {==}, {==}}}, HSnd{a, x, {==}, {==}}}}, h>}
  ERecZero{eqa: {a == TOne{} : TObj}, s: THom<b, b>, eqf: {f == HComp{TNat{}, HRec{a, eqa, {==}, g, s}, HZero{eqa, {==}}} : THom<a, b>}}
  ERecSucc{eqa: {a == TNat{} : TObj}, z: THom<TOne{}, b>, s: THom<b, b>, eqf: {f == HComp{TNat{}, HRec{TOne{}, {==}, {==}, z, s}, HSucc{eqa, {==}}} : THom<a, b>}, eqg: {g == HComp{b, s, HRec{TOne{}, {==}, eqa, z, s}} : THom<a, b>}}
  ERecUniq{eqa: {a == TNat{} : TObj}, z: THom<TOne{}, b>, s: THom<b, b>, eqg: {g == HRec{TOne{}, {==}, eqa, z, s} : THom<a, b>}, hz: THomEq<TOne{}, b, HComp{a, f, HZero{{==}, eqa}}, z>, hs: THomEq<a, b, HComp{a, f, HSucc{eqa, eqa}}, HComp{b, s, f}>}

def SetoidCat() -> ExtCat:
  ExtCat{TObj, A => B => THom<A, B>, A => B => f => g => THomEq<A, B, f, g>,
    _ => _ => _ => ERefl{{==}}, _ => _ => _ => _ => e => ESym{e}, _ => _ => _ => g => _ => e1 => e2 => ETrans{g, e1, e2},
    _ => HId{{==}}, _ => B => _ => g => f => HComp{B, g, f}, _ => B => _ => g1 => g2 => f1 => f2 => eg => ef => ECompCongr{B, g1, g2, f1, f2, {==}, {==}, eg, ef},
    _ => _ => _ => EIdL{{==}}, _ => _ => _ => EIdR{{==}}, _ => B => D => _ => h => g => f => EAssoc{B, D, h, g, f, {==}, {==}}}

def setoid_term() -> HasTerminal<SetoidCat()>: HasTerminal{TOne{}, _ => HBang{{==}}, _ => _ => EBangUniq{{==}, {==}}}
def setoid_prod() -> HasProducts<SetoidCat()>:
  HasProducts{A => B => TProd{A, B}, A => B => HFst{A, B, {==}, {==}}, A => B => HSnd{A, B, {==}, {==}}, _ => A => B => f => g => HPair{A, B, {==}, f, g},
    _ => _ => B => f => g => EFstPair{B, f, g, {==}, {==}}, _ => A => _ => f => g => ESndPair{A, f, g, {==}, {==}}, _ => A => B => f => g => _ => hf => hg => EPairUniq{A, B, {==}, f, g, {==}, hf, hg}}
def setoid_eq() -> HasEqualizers<SetoidCat()>:
  HasEqualizers{A => B => f => g => TEq{A, B, f, g}, A => B => f => g => HEqArr{A, B, f, g, {==}, {==}}, A => B => f => g => EEqComm{A, f, g, {==}, {==}, {==}},
    A => B => f => g => _ => h => pf => HEqLift{A, B, f, g, {==}, h, pf}, _ => B => f => g => _ => h => pf => EEqLiftComm{B, f, g, h, pf, {==}, {==}}, A => B => f => g => _ => h => pf => _ => hk => EEqUniq{A, B, f, g, {==}, h, pf, {==}, hk}}
def setoid_exp() -> HasExponentials<SetoidCat(), setoid_prod()>:
  HasExponentials{A => B => TExp{A, B}, +A => +B => HEval{A, B, TExp{A, B}, {==}, {==}, {==}}, +X => +A => +B => h => HCurry{A, B, TProd{X, A}, {==}, {==}, h},
    X => A => _ => _ => EEvalCurry{X, A, {==}, {==}}, _ => A => B => h => _ => hk => ECurryUniq{A, B, {==}, h, {==}, hk}}

def h_inl(+A: TObj, +Ac: TObj) -> THom<A, TSum{A, Ac}>: HInl{A, Ac, {==}, {==}}
def h_inr(+A: TObj, +Ac: TObj) -> THom<Ac, TSum{A, Ac}>: HInr{A, Ac, {==}, {==}}
def h_true_bang(+A: TObj) -> THom<A, TBool{}>: HComp{TOne{}, HTrue{{==}, {==}}, HBang{{==}}}
def h_false_bang(+A: TObj) -> THom<A, TBool{}>: HComp{TOne{}, HFalse{{==}, {==}}, HBang{{==}}}
def setoid_is_left(+A: TObj, +Ac: TObj) -> THom<TSum{A, Ac}, TBool{}>: HCopair{A, Ac, {==}, h_true_bang(A), h_false_bang(Ac)}
def h_rejoin(+A: TObj, +Ac: TObj, +B: TObj, +m: THom<A, B>, +mc: THom<Ac, B>) -> THom<TSum{A, Ac}, B>: HCopair{A, Ac, {==}, m, mc}

def h_chi_m_eq(+A: TObj, +Ac: TObj, +B: TObj, +m: THom<A, B>, +sp: THom<B, TSum{A, Ac}>, h_sp_m: THomEq<A, TSum{A, Ac}, HComp{B, sp, m}, h_inl(A, Ac)>) -> THomEq<A, TBool{}, HComp{B, HComp{TSum{A, Ac}, setoid_is_left(A, Ac), sp}, m}, h_true_bang(A)>:
  +il = setoid_is_left(A, Ac)
  heq_trans3(~SetoidCat(), A, TBool{}, HComp{B, HComp{TSum{A, Ac}, il, sp}, m}, HComp{TSum{A, Ac}, il, HComp{B, sp, m}}, HComp{TSum{A, Ac}, il, h_inl(A, Ac)}, h_true_bang(A),
    EAssoc{B, TSum{A, Ac}, il, sp, m, {==}, {==}}, ECompCongr{TSum{A, Ac}, il, il, HComp{B, sp, m}, h_inl(A, Ac), {==}, {==}, ERefl{{==}}, h_sp_m}, ECopairL{Ac, h_true_bang(A), h_false_bang(Ac), {==}, {==}})

def h_chi_mc_eq(+A: TObj, +Ac: TObj, +B: TObj, +mc: THom<Ac, B>, +sp: THom<B, TSum{A, Ac}>, h_sp_mc: THomEq<Ac, TSum{A, Ac}, HComp{B, sp, mc}, h_inr(A, Ac)>) -> THomEq<Ac, TBool{}, HComp{B, HComp{TSum{A, Ac}, setoid_is_left(A, Ac), sp}, mc}, h_false_bang(Ac)>:
  +il = setoid_is_left(A, Ac)
  heq_trans3(~SetoidCat(), Ac, TBool{}, HComp{B, HComp{TSum{A, Ac}, il, sp}, mc}, HComp{TSum{A, Ac}, il, HComp{B, sp, mc}}, HComp{TSum{A, Ac}, il, h_inr(A, Ac)}, h_false_bang(Ac),
    EAssoc{B, TSum{A, Ac}, il, sp, mc, {==}, {==}}, ECompCongr{TSum{A, Ac}, il, il, HComp{B, sp, mc}, h_inr(A, Ac), {==}, {==}, ERefl{{==}}, h_sp_mc}, ECopairR{A, h_true_bang(A), h_false_bang(Ac), {==}, {==}})

def setoid_chi_fn(+A: TObj, +B: TObj, M: DecMono<SetoidCat(), A, B>) -> THom<B, TBool{}>:
  DecMono{_, _, +Ac, _, copair, _, _, _} = M; HComp{TSum{A, Ac}, setoid_is_left(A, Ac), copair(TSum{A, Ac}, h_inl(A, Ac), h_inr(A, Ac))}
def setoid_chi_comm_fn(+A: TObj, +B: TObj, M: DecMono<SetoidCat(), A, B>) -> THomEq<A, TBool{}, HComp{B, setoid_chi_fn(A, B, M), DecMono.m(SetoidCat(), A, B, M)}, h_true_bang(A)>:
  DecMono{+m, _, +Ac, _, copair, copair_l, _, _} = M; h_chi_m_eq(A, Ac, B, m, copair(TSum{A, Ac}, h_inl(A, Ac), h_inr(A, Ac)), copair_l(TSum{A, Ac}, h_inl(A, Ac), h_inr(A, Ac)))
def setoid_chi_false_fn(+A: TObj, +B: TObj, M: DecMono<SetoidCat(), A, B>) -> THomEq<DecMono.Ac(SetoidCat(), A, B, M), TBool{}, HComp{B, setoid_chi_fn(A, B, M), DecMono.mc(SetoidCat(), A, B, M)}, h_false_bang(DecMono.Ac(SetoidCat(), A, B, M))>:
  DecMono{_, _, +Ac, +mc, copair, _, copair_r, _} = M; h_chi_mc_eq(A, Ac, B, mc, copair(TSum{A, Ac}, h_inl(A, Ac), h_inr(A, Ac)), copair_r(TSum{A, Ac}, h_inl(A, Ac), h_inr(A, Ac)))

def h_extract_lift(+A: TObj, +Ac: TObj, +B: TObj, +sp: THom<B, TSum{A, Ac}>, +X: TObj, +p: THom<X, B>, +q: THom<X, TOne{}>, +e: THomEq<X, TBool{}, HComp{B, HComp{TSum{A, Ac}, setoid_is_left(A, Ac), sp}, p}, HComp{TOne{}, HTrue{{==}, {==}}, q}>) -> THom<X, A>:
  +il = setoid_is_left(A, Ac)
  +pf = heq_trans3(~SetoidCat(), X, TBool{}, HComp{TSum{A, Ac}, il, HComp{B, sp, p}}, HComp{B, HComp{TSum{A, Ac}, il, sp}, p}, HComp{TOne{}, HTrue{{==}, {==}}, q}, h_true_bang(X),
    ESym{EAssoc{B, TSum{A, Ac}, il, sp, p, {==}, {==}}}, e, ECompCongr{TOne{}, HTrue{{==}, {==}}, HTrue{{==}, {==}}, q, HBang{{==}}, {==}, {==}, ERefl{{==}}, EBangUniq{{==}, {==}}})
  HInlExtract{A, Ac, TSum{A, Ac}, {==}, {==}, HComp{B, sp, p}, pf}

def h_extract_comm(+A: TObj, +Ac: TObj, +B: TObj, +m: THom<A, B>, +mc: THom<Ac, B>, +sp: THom<B, TSum{A, Ac}>, +h_rj_sp: THomEq<B, B, HComp{TSum{A, Ac}, h_rejoin(A, Ac, B, m, mc), sp}, HId{{==}}>, +X: TObj, +p: THom<X, B>, +q: THom<X, TOne{}>, +e: THomEq<X, TBool{}, HComp{B, HComp{TSum{A, Ac}, setoid_is_left(A, Ac), sp}, p}, HComp{TOne{}, HTrue{{==}, {==}}, q}>) -> THomEq<X, B, HComp{A, m, h_extract_lift(A, Ac, B, sp, X, p, q, e)}, p>:
  +inl = h_inl(A, Ac); +il = setoid_is_left(A, Ac); +rj = h_rejoin(A, Ac, B, m, mc); +u = h_extract_lift(A, Ac, B, sp, X, p, q, e)
  +pf = heq_trans3(~SetoidCat(), X, TBool{}, HComp{TSum{A, Ac}, il, HComp{B, sp, p}}, HComp{B, HComp{TSum{A, Ac}, il, sp}, p}, HComp{TOne{}, HTrue{{==}, {==}}, q}, h_true_bang(X),
    ESym{EAssoc{B, TSum{A, Ac}, il, sp, p, {==}, {==}}}, e, ECompCongr{TOne{}, HTrue{{==}, {==}}, HTrue{{==}, {==}}, q, HBang{{==}}, {==}, {==}, ERefl{{==}}, EBangUniq{{==}, {==}}})
  heq_trans3(~SetoidCat(), X, B, HComp{A, m, u}, HComp{A, HComp{TSum{A, Ac}, rj, inl}, u}, HComp{TSum{A, Ac}, rj, HComp{B, sp, p}}, p,
    ECompCongr{A, m, HComp{TSum{A, Ac}, rj, inl}, u, u, {==}, {==}, ESym{ECopairL{Ac, m, mc, {==}, {==}}}, ERefl{{==}}},
    ETrans{HComp{TSum{A, Ac}, rj, HComp{A, inl, u}}, EAssoc{A, TSum{A, Ac}, rj, inl, u, {==}, {==}}, ECompCongr{TSum{A, Ac}, rj, rj, HComp{A, inl, u}, HComp{B, sp, p}, {==}, {==}, ERefl{{==}}, EInlExtract{A, Ac, {==}, pf, {==}}}},
    heq_trans3(~SetoidCat(), X, B, HComp{TSum{A, Ac}, rj, HComp{B, sp, p}}, HComp{B, HComp{TSum{A, Ac}, rj, sp}, p}, HComp{B, HId{{==}}, p}, p,
      ESym{EAssoc{B, TSum{A, Ac}, rj, sp, p, {==}, {==}}}, ECompCongr{B, HComp{TSum{A, Ac}, rj, sp}, HId{{==}}, p, p, {==}, {==}, h_rj_sp, ERefl{{==}}}, EIdL{{==}}))

def setoid_chi_pullback_fn(+A: TObj, +B: TObj, M: DecMono<SetoidCat(), A, B>) -> IsPullback<SetoidCat(), A, B, TOne{}, TBool{}, setoid_chi_fn(A, B, M), HTrue{{==}, {==}}, DecMono.m(SetoidCat(), A, B, M), HBang{{==}}>:
  DecMono{+m, m_monic, +Ac, +mc, copair, copair_l, copair_r, copair_uniq} = M
  +inl = h_inl(A, Ac); +inr = h_inr(A, Ac); +sp = copair(TSum{A, Ac}, inl, inr); +rj = h_rejoin(A, Ac, B, m, mc)
  +h_sp_m = copair_l(TSum{A, Ac}, inl, inr); +h_sp_mc = copair_r(TSum{A, Ac}, inl, inr)
  +h_rj_sp_m = heq_trans3(~SetoidCat(), A, B, HComp{B, HComp{TSum{A, Ac}, rj, sp}, m}, HComp{TSum{A, Ac}, rj, HComp{B, sp, m}}, HComp{TSum{A, Ac}, rj, inl}, HComp{B, HId{{==}}, m},
    EAssoc{B, TSum{A, Ac}, rj, sp, m, {==}, {==}}, ECompCongr{TSum{A, Ac}, rj, rj, HComp{B, sp, m}, inl, {==}, {==}, ERefl{{==}}, h_sp_m}, ETrans{m, ECopairL{Ac, m, mc, {==}, {==}}, ESym{EIdL{{==}}}})
  +h_rj_sp_mc = heq_trans3(~SetoidCat(), Ac, B, HComp{B, HComp{TSum{A, Ac}, rj, sp}, mc}, HComp{TSum{A, Ac}, rj, HComp{B, sp, mc}}, HComp{TSum{A, Ac}, rj, inr}, HComp{B, HId{{==}}, mc},
    EAssoc{B, TSum{A, Ac}, rj, sp, mc, {==}, {==}}, ECompCongr{TSum{A, Ac}, rj, rj, HComp{B, sp, mc}, inr, {==}, {==}, ERefl{{==}}, h_sp_mc}, ETrans{mc, ECopairR{A, m, mc, {==}, {==}}, ESym{EIdL{{==}}}})
  +h_rj_sp = copair_uniq(B, HComp{TSum{A, Ac}, rj, sp}, HId{{==}}, h_rj_sp_m, h_rj_sp_mc)
  IsPullback{h_chi_m_eq(A, Ac, B, m, sp, h_sp_m), +X => +p => +q => +e => h_extract_lift(A, Ac, B, sp, X, p, q, e), +X => +p => +q => +e => h_extract_comm(A, Ac, B, m, mc, sp, h_rj_sp, X, p, q, e),
    +X => +p => +q => _ => ETrans{HBang{{==}}, EBangUniq{{==}, {==}}, ESym{EBangUniq{{==}, {==}}}},
    +X => +p => +q => +e => +k => +hl => _ => m_monic(X, k, h_extract_lift(A, Ac, B, sp, X, p, q, e), ETrans{p, hl, ESym{h_extract_comm(A, Ac, B, m, mc, sp, h_rj_sp, X, p, q, e)}})}

def setoid_chi_uniq_fn(+A: TObj, +B: TObj, M: DecMono<SetoidCat(), A, B>, +c: THom<B, TBool{}>, h1: THomEq<A, TBool{}, HComp{B, c, DecMono.m(SetoidCat(), A, B, M)}, h_true_bang(A)>, h2: THomEq<DecMono.Ac(SetoidCat(), A, B, M), TBool{}, HComp{B, c, DecMono.mc(SetoidCat(), A, B, M)}, h_false_bang(DecMono.Ac(SetoidCat(), A, B, M))>) -> THomEq<B, TBool{}, c, setoid_chi_fn(A, B, M)>:
  DecMono{+m, _, +Ac, +mc, copair, copair_l, copair_r, copair_uniq} = M
  +inl = h_inl(A, Ac); +inr = h_inr(A, Ac); +sp = copair(TSum{A, Ac}, inl, inr)
  copair_uniq(TBool{}, c, HComp{TSum{A, Ac}, setoid_is_left(A, Ac), sp}, ETrans{h_true_bang(A), h1, ESym{h_chi_m_eq(A, Ac, B, m, sp, copair_l(TSum{A, Ac}, inl, inr))}}, ETrans{h_false_bang(Ac), h2, ESym{h_chi_mc_eq(A, Ac, B, mc, sp, copair_r(TSum{A, Ac}, inl, inr))}})

def setoid_subobj() -> HasSubobjClassifier<SetoidCat(), setoid_term()>:
  HasSubobjClassifier{TBool{}, HTrue{{==}, {==}}, HFalse{{==}, {==}}, +A => +B => M => setoid_chi_fn(A, B, M), +A => +B => M => setoid_chi_comm_fn(A, B, M),
    +A => +B => M => setoid_chi_false_fn(A, B, M), +A => +B => M => setoid_chi_pullback_fn(A, B, M), +A => +B => M => +c => h1 => h2 => setoid_chi_uniq_fn(A, B, M, c, h1, h2)}

def setoid_nno() -> HasNNO<SetoidCat(), setoid_term()>:
  HasNNO{TNat{}, HZero{{==}, {==}}, HSucc{{==}, {==}}, _ => z => s => HRec{TOne{}, {==}, {==}, z, s},
    _ => _ => s => ERecZero{{==}, s, {==}}, _ => z => s => ERecSucc{{==}, z, s, {==}, {==}}, _ => z => s => _ => hz => hs => ERecUniq{{==}, z, s, {==}, hz, hs}}

# MASTER THEOREM: Lawvere's Elementary Topos with Natural Numbers Object (`ETCS`)
def ton_etcs_topos_nno() -> ElementaryToposNNO<SetoidCat()>:
  ElementaryToposNNO{setoid_term(), setoid_prod(), setoid_eq(), setoid_exp(), setoid_subobj(), setoid_nno()}

def thm_pullback_from_limits(+A: TObj, +B: TObj, +D: TObj, +f: THom<A, D>, +g: THom<B, D>) -> Pullback<SetoidCat(), A, B, D, f, g>:
  thm_topos_pullback(~SetoidCat(), ~ton_etcs_topos_nno(), A, B, D, f, g)

def thm_setoid_nno_addition() -> NNOAdditionCert<SetoidCat(), setoid_term(), setoid_prod(), setoid_nno()>:
  thm_topos_nno_addition(~SetoidCat(), ~ton_etcs_topos_nno())

def true_point_dec_mono() -> DecMono<SetoidCat(), TOne{}, TSum{TOne{}, TOne{}}>:
  DecMono{h_inl(TOne{}, TOne{}), _ => _ => _ => _ => ETrans{HBang{{==}}, EBangUniq{{==}, {==}}, ESym{EBangUniq{{==}, {==}}}},
    TOne{}, h_inr(TOne{}, TOne{}), _ => u => v => HCopair{TOne{}, TOne{}, {==}, u, v},
    _ => u => v => ECopairL{TOne{}, u, v, {==}, {==}}, _ => u => v => ECopairR{TOne{}, u, v, {==}, {==}}, _ => _ => _ => hl => hr => ECopairUniq{TOne{}, TOne{}, {==}, hl, hr}}

def thm_subobj_classifies_true_point() -> IsPullback<SetoidCat(), TOne{}, TSum{TOne{}, TOne{}}, TOne{}, TBool{}, setoid_chi_fn(TOne{}, TSum{TOne{}, TOne{}}, true_point_dec_mono()), HTrue{{==}, {==}}, h_inl(TOne{}, TOne{}), HBang{{==}}>:
  setoid_chi_pullback_fn(TOne{}, TSum{TOne{}, TOne{}}, true_point_dec_mono())

# ----------------------------------------------------------------------------
# 6. Concrete `DataSetoid` Grounding & `EquiCat` Equilibrium Topos Bridge
# ----------------------------------------------------------------------------

type DataSetoid is Type:
  DataSetoid{
    Carrier: Data,
    eq: Carrier -> Carrier -> Data,
    eq_of_id: @a: Carrier -> @b: Carrier -> {a == b : Carrier} -> eq(a, b),
    eq_sym: @a: Carrier -> @b: Carrier -> eq(a, b) -> eq(b, a),
    eq_trans: @a: Carrier -> @b: Carrier -> @c: Carrier -> eq(a, b) -> eq(b, c) -> eq(a, c)
  }

def DataSetoid.Carrier(S: DataSetoid) -> Data: DataSetoid{Carrier, _, _, _, _} = S; Carrier
def DataSetoid.eq(S: DataSetoid, a: DataSetoid.Carrier(S), b: DataSetoid.Carrier(S)) -> Data: DataSetoid{_, eq, _, _, _} = S; eq(a, b)
def DataSetoid.eq_of_id(S: DataSetoid, +a: DataSetoid.Carrier(S), +b: DataSetoid.Carrier(S), h: {a == b : DataSetoid.Carrier(S)}) -> DataSetoid.eq(S, a, b): DataSetoid{_, _, eq_of_id, _, _} = S; eq_of_id(a, b, h)
def DataSetoid.eq_sym(S: DataSetoid, +a: DataSetoid.Carrier(S), +b: DataSetoid.Carrier(S), h: DataSetoid.eq(S, a, b)) -> DataSetoid.eq(S, b, a): DataSetoid{_, _, _, eq_sym, _} = S; eq_sym(a, b, h)
def DataSetoid.eq_trans(S: DataSetoid, +a: DataSetoid.Carrier(S), +b: DataSetoid.Carrier(S), +c: DataSetoid.Carrier(S), h1: DataSetoid.eq(S, a, b), h2: DataSetoid.eq(S, b, c)) -> DataSetoid.eq(S, a, c): DataSetoid{_, _, _, _, eq_trans} = S; eq_trans(a, b, c, h1, h2)

type Prod2<-A: Data, -B: Data> is Data:
  Prod2{fst: A, snd: B}

def Prod2.fst(-A: Data, -B: Data, p: Prod2<A, B>) -> A: Prod2{a, _} = p; a
def Prod2.snd(-A: Data, -B: Data, p: Prod2<A, B>) -> B: Prod2{_, b} = p; b

def UnitSetoid() -> DataSetoid: DataSetoid{Unit, a => b => {a == b : Unit}, _ => _ => h => h, a => b => h => Equal.sym(Unit, a, b, h), a => b => c => h1 => h2 => Equal.trans(Unit, a, b, c, h1, h2)}
def BoolSetoid() -> DataSetoid: DataSetoid{Bool, a => b => {a == b : Bool}, _ => _ => h => h, a => b => h => Equal.sym(Bool, a, b, h), a => b => c => h1 => h2 => Equal.trans(Bool, a, b, c, h1, h2)}
def NatSetoid() -> DataSetoid: DataSetoid{Nat, a => b => {a == b : Nat}, _ => _ => h => h, a => b => h => Equal.sym(Nat, a, b, h), a => b => c => h1 => h2 => Equal.trans(Nat, a, b, c, h1, h2)}

def prod_setoid_eq(~A: DataSetoid, ~B: DataSetoid, p: Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, q: Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>) -> Data:
  Prod2{a1, b1} = p; Prod2{a2, b2} = q; B.PAnd<&2, &2, DataSetoid.eq(A, a1, a2), DataSetoid.eq(B, b1, b2)>
def prod_setoid_of_id(~A: DataSetoid, ~B: DataSetoid, +p: Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, +q: Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, +h: {p == q : Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>}) -> prod_setoid_eq(~A, ~B, p, q):
  match p q h:
    case Prod2{+a1, +b1} Prod2{+a2, +b2} +h:
      B.AndIntro{DataSetoid.eq_of_id(A, a1, a2, Equal.cong(Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, DataSetoid.Carrier(A), t => Prod2.fst(DataSetoid.Carrier(A), DataSetoid.Carrier(B), t), Prod2{a1, b1}, Prod2{a2, b2}, h)),
                 DataSetoid.eq_of_id(B, b1, b2, Equal.cong(Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, DataSetoid.Carrier(B), t => Prod2.snd(DataSetoid.Carrier(A), DataSetoid.Carrier(B), t), Prod2{a1, b1}, Prod2{a2, b2}, h))}
def prod_setoid_sym(~A: DataSetoid, ~B: DataSetoid, +p: Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, +q: Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, h: prod_setoid_eq(~A, ~B, p, q)) -> prod_setoid_eq(~A, ~B, q, p):
  match p q h:
    case Prod2{+a1, +b1} Prod2{+a2, +b2} B.AndIntro{ha, hb}: B.AndIntro{DataSetoid.eq_sym(A, a1, a2, ha), DataSetoid.eq_sym(B, b1, b2, hb)}
def prod_setoid_trans(~A: DataSetoid, ~B: DataSetoid, +p: Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, +q: Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, +r: Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, h1: prod_setoid_eq(~A, ~B, p, q), h2: prod_setoid_eq(~A, ~B, q, r)) -> prod_setoid_eq(~A, ~B, p, r):
  match p q r h1 h2:
    case Prod2{+a1, +b1} Prod2{+a2, +b2} Prod2{+a3, +b3} B.AndIntro{ha1, hb1} B.AndIntro{ha2, hb2}: B.AndIntro{DataSetoid.eq_trans(A, a1, a2, a3, ha1, ha2), DataSetoid.eq_trans(B, b1, b2, b3, hb1, hb2)}

def ProdSetoid(~A: DataSetoid, ~B: DataSetoid) -> DataSetoid:
  DataSetoid{Prod2<DataSetoid.Carrier(A), DataSetoid.Carrier(B)>, p => q => prod_setoid_eq(~A, ~B, p, q), +p => +q => h => prod_setoid_of_id(~A, ~B, p, q, h), +p => +q => h => prod_setoid_sym(~A, ~B, p, q, h), +p => +q => +r => h1 => h2 => prod_setoid_trans(~A, ~B, p, q, r, h1, h2)}

def thm_bool_setoid_nondegenerate() -> B.Not(DataSetoid.eq(BoolSetoid(), True{}, False{})): h => B.Bool.true_ne_false(h)
def thm_nat_setoid_nondegenerate() -> B.Not(DataSetoid.eq(NatSetoid(), 0n, 1n)): h => N.nat_zero_ne_succ(0n, h)
def thm_concrete_peano_two_plus_three() -> {Nat.add(2n, 3n) == 5n : Nat}: {==}

# Bridge 1: Every `DataSetoid` embeds as a flat zero-potential equilibrium `EC.EquiCat`.
def zero_potential_governed_of_setoid(~S: DataSetoid) -> B.Governed<DataSetoid.Carrier(S)>:
  B.Governed{_ => B.Q.zero(), _ => B.Q.le_refl(B.Q.zero()), a => b => DataSetoid.eq(S, a, b),
    +a => +b => h => DataSetoid.eq_of_id(S, a, b, h), +a => +b => h => DataSetoid.eq_sym(S, a, b, h),
    +a => +b => +c => h1 => h2 => DataSetoid.eq_trans(S, a, b, c, h1, h2), _ => _ => _ => B.Q.eq_refl(B.Q.zero())}

def zero_potential_equicat_of_setoid(~S: DataSetoid) -> EC.EquiCat:
  EC.governedToEquiCat(~DataSetoid.Carrier(S), ~zero_potential_governed_of_setoid(~S))

def zero_potential_setoid_zero_erasure(~S: DataSetoid, +a: DataSetoid.Carrier(S), +b: DataSetoid.Carrier(S)) -> B.Q.eq(B.erased(~DataSetoid.Carrier(S), ~zero_potential_governed_of_setoid(~S), b, a), B.Q.zero()):
  B.Q.add_neg_self(B.Q.zero())

# Bridge 2: The ENTIRE ETCS Topos (`SetoidCat()`) embeds directly into `EC.EquiCat`
# as a flat zero-potential equilibrium category (every topos arrow has ΔΦ = 0).
def topos_to_zero_potential_equicat() -> EC.EquiCat:
  EC.EquiCat{TObj, _ => EC.OneObj, _ => _ => B.Q.zero(), _ => _ => B.Q.le_refl(B.Q.zero()), A => B => THom<A, B>, _ => _ => _ => _ => EC.Star{},
    _ => HId{{==}}, _ => B => _ => g => f => HComp{B, g, f}, _ => s => EC.OneObj.eq_star(s), _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => B.Q.le_refl(B.Q.zero())}

def topos_arrow_zero_erasure(+A: TObj, +B: TObj, +f: THom<A, B>, +s: EC.OneObj) -> B.Q.eq(EC.catErased(~topos_to_zero_potential_equicat(), A, B, f, s), B.Q.zero()):
  B.Q.add_neg_self(B.Q.zero())
