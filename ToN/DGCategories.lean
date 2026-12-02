prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Cohomology
import ToN.HodgeCycles

/-!
# Theory of N (`ToN`) — Standard Library: `DGCategories` (`ToN/DGCategories.lean`)

Smooth Proper Differential-Graded Categories, Semi-Orthogonal Decompositions (SOD),
Algebraic & Topological K-Theory (`K₀`, `K₀^top`), Periodic Cyclic Homology (`HP₀`),
and Derived-Category Commutative Comparison Bridges (`Perf(X)`):
  - `DGCategorySystem`: smooth proper dg-categories, exact dg-functors, semi-orthogonal
    decompositions `SOD C A B` (`C = ⟨A, B⟩`), and derived-category realization `perfDG X`
    of smooth projective varieties from `CycleSystem`!
  - `NoncommKSystem`: rational algebraic `K₀(C)_ℚ`, Blanc topological `K₀^top(C)_ℚ`,
    periodic cyclic homology `HP₀(C)` with noncommutative Hodge filtration `InNCHodge`,
    algebraic-to-topological comparison `algToTop`, topological Chern character `topChern`,
    additivity under semi-orthogonal decompositions (`sodProjA`, `sodProjB`, `sodGlueTop`),
    and commutative Chern-character compatibility on `perfDG X`!
  - Pure unconditional motion rules registered globally via `@[ton]`:
    - `nc_alg_chern_in_hodge`: every algebraic `K₀` class lands in `InNCHodge`
    - `nc_sod_top_roundtrip`: SOD splitting & gluing is an exact bijection on `K₀^top`
    - `nc_sod_alg_recombine`: algebraic `K₀^top` classes on both SOD components recombine
      to an algebraic `K₀^top` class on `C`!
    - `nc_perf_k0_is_middle`: commutative Chern image of `K₀(Perf(X))` lands in `IsMiddleType`!
  - Concrete non-vacuous zero-axiom witness `CanonicalNoncommK` verified via `ton!`.

ZERO manual proof bodies (`rule` / `claim` / `ton!`), ZERO Mathlib, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. Smooth Proper DG-Categories & Semi-Orthogonal Decompositions (`DGCategorySystem`)
-- ============================================================================

/-- Smooth proper dg-category universe with exact dg-functors, semi-orthogonal
    decompositions `C = ⟨A, B⟩`, and the derived-category embedding `X ↦ Perf(X)`. -/
structure DGCategorySystem : Type 1 where
  cycles : CycleSystem
  DGCat : Type
  DGFun : DGCat → DGCat → Type
  idFun : (C : DGCat) → DGFun C C
  compFun : {A B C : DGCat} → DGFun B C → DGFun A B → DGFun A C
  -- Semi-orthogonal decomposition `C = ⟨A, B⟩`
  SOD : DGCat → DGCat → DGCat → Prop
  -- Derived category of perfect complexes `Perf(X) = D^b(Coh(X))`
  perfDG : cycles.Variety → DGCat

-- ============================================================================
-- 2. Algebraic K₀, Topological K₀^top, Periodic Cyclic HP₀ & SOD Additivity
-- ============================================================================

/-- Noncommutative K-theory and periodic cyclic homology category on a `DGCategorySystem`:
    carries `K₀(C)_ℚ → K₀^top(C)_ℚ → HP₀(C)` with noncommutative Hodge filtration,
    semi-orthogonal decomposition additivity, and commutative Chern comparison on `Perf(X)`. -/
structure NoncommKSystem : Type 1 where
  dg : DGCategorySystem
  -- Algebraic K-theory `K₀(C)_ℚ`
  K0 : dg.DGCat → Type
  zeroK : (C : dg.DGCat) → K0 C
  addK : {C : dg.DGCat} → K0 C → K0 C → K0 C
  -- Blanc topological K-theory `K₀^top(C)_ℚ`
  TopK0 : dg.DGCat → Type
  zeroTop : (C : dg.DGCat) → TopK0 C
  addTop : {C : dg.DGCat} → TopK0 C → TopK0 C → TopK0 C
  eulerPair : {C : dg.DGCat} → TopK0 C → TopK0 C → Q
  -- Periodic cyclic homology `HP₀(C)` & noncommutative Hodge filtration
  HP0 : dg.DGCat → Type
  InNCHodge : (C : dg.DGCat) → HP0 C → Prop
  -- Canonical comparison `K₀(C)_ℚ → K₀^top(C)_ℚ` & topological Chern character `K₀^top(C)_ℚ → HP₀(C)`
  algToTop : (C : dg.DGCat) → K0 C → TopK0 C
  topChern : (C : dg.DGCat) → TopK0 C → HP0 C
  -- Unconditional law: algebraic K-theory classes always land in the noncommutative Hodge filtration
  alg_chern_in_hodge : (C : dg.DGCat) → (x : K0 C) → InNCHodge C (topChern C (algToTop C x))
  -- Additivity under Semi-Orthogonal Decompositions `SOD C A B`
  sodProjA : {C A B : dg.DGCat} → dg.SOD C A B → TopK0 C → TopK0 A
  sodProjB : {C A B : dg.DGCat} → dg.SOD C A B → TopK0 C → TopK0 B
  sodGlueTop : {C A B : dg.DGCat} → dg.SOD C A B → TopK0 A → TopK0 B → TopK0 C
  sodGlueK0 : {C A B : dg.DGCat} → dg.SOD C A B → K0 A → K0 B → K0 C
  sod_top_roundtrip : {C A B : dg.DGCat} → (h : dg.SOD C A B) → (x : TopK0 C) →
    PEq (sodGlueTop h (sodProjA h x) (sodProjB h x)) x
  sod_alg_compat : {C A B : dg.DGCat} → (h : dg.SOD C A B) → (a : K0 A) → (b : K0 B) →
    PEq (algToTop C (sodGlueK0 h a b)) (sodGlueTop h (algToTop A a) (algToTop B b))
  -- Commutative comparison bridge on `Perf(X)` for every variety `X` and codimension `p`
  perfChernToCohom : (X : dg.cycles.Variety) → (p : N) →
    TopK0 (dg.perfDG X) → (dg.cycles.hodge X).Cohom
  perfK0ToCycle : (X : dg.cycles.Variety) → (p : N) →
    K0 (dg.perfDG X) → dg.cycles.Cycle X p
  perf_chern_cycle_compat : (X : dg.cycles.Variety) → (p : N) → (e : K0 (dg.perfDG X)) →
    PEq (perfChernToCohom X p (algToTop (dg.perfDG X) e))
        (dg.cycles.cycleClass X p (perfK0ToCycle X p e))

/-- Algebraic Chern character `K₀(C)_ℚ → HP₀(C)` factoring through `K₀^top(C)_ℚ`. -/
abbrev NoncommKSystem.algChern (K : NoncommKSystem) (C : K.dg.DGCat) (x : K.K0 C) : K.HP0 C :=
  K.topChern C (K.algToTop C x)

/-- Topological K-theory class lying in the noncommutative Hodge filtration `HP₀(C)`. -/
abbrev IsNCHodgeTop (K : NoncommKSystem) (C : K.dg.DGCat) (t : K.TopK0 C) : Prop :=
  K.InNCHodge C (K.topChern C t)

/-- Topological K-theory class arising from algebraic `K₀(C)_ℚ`. -/
def IsAlgebraicTopK (K : NoncommKSystem) (C : K.dg.DGCat) (t : K.TopK0 C) : Prop :=
  PExists fun x : K.K0 C => PEq (K.algToTop C x) t

/-- Every explicit `algToTop` image is an algebraic topological K-theory class — ZERO proof body! -/
rule nc_algToTop_is_algebraic (K : NoncommKSystem) (C : K.dg.DGCat) (x : K.K0 C) :
    IsAlgebraicTopK K C (K.algToTop C x)

/-- Every algebraic `K₀(C)_ℚ` class lands in the noncommutative Hodge filtration — ZERO proof body! -/
rule nc_alg_chern_in_hodge (K : NoncommKSystem) (C : K.dg.DGCat) (x : K.K0 C) :
    K.InNCHodge C (K.algChern C x)

/-- Every algebraic topological K-theory class is a noncommutative Hodge class — ZERO proof body! -/
rule nc_alg_topk_is_hodge (K : NoncommKSystem) (C : K.dg.DGCat) (t : K.TopK0 C)
    (h : IsAlgebraicTopK K C t) : IsNCHodgeTop K C t

/-- Semi-orthogonal decomposition roundtrip on `K₀^top` — ZERO proof body! -/
rule nc_sod_top_roundtrip (K : NoncommKSystem) {C A B : K.dg.DGCat}
    (h : K.dg.SOD C A B) (t : K.TopK0 C) :
    PEq (K.sodGlueTop h (K.sodProjA h t) (K.sodProjB h t)) t

/-- Semi-orthogonal recombination: if both SOD projections of `t : K₀^top(C)` come from
    algebraic `K₀`, then `t` itself comes from algebraic `K₀(C)` — ZERO proof body! -/
rule nc_sod_alg_recombine (K : NoncommKSystem) {C A B : K.dg.DGCat}
    (h : K.dg.SOD C A B) (t : K.TopK0 C)
    (ha : IsAlgebraicTopK K A (K.sodProjA h t))
    (hb : IsAlgebraicTopK K B (K.sodProjB h t)) :
    IsAlgebraicTopK K C t

/-- Commutative Chern character of any algebraic `K₀(Perf(X))` class is an algebraic
    cohomology class on `X` — ZERO proof body! -/
rule nc_perf_k0_is_algebraic_class (K : NoncommKSystem) (X : K.dg.cycles.Variety) (p : N)
    (e : K.K0 (K.dg.perfDG X)) :
    IsAlgebraicClass K.dg.cycles X p
      (K.perfChernToCohom X p (K.algToTop (K.dg.perfDG X) e))

/-- Commutative Chern character of any algebraic `K₀(Perf(X))` class lies in middle
    Hodge type `(p, p)` on `X` — ZERO proof body! -/
rule nc_perf_k0_is_middle (K : NoncommKSystem) (X : K.dg.cycles.Variety) (p : N)
    (e : K.K0 (K.dg.perfDG X)) :
    IsMiddleType (K.dg.cycles.hodge X) p
      (K.perfChernToCohom X p (K.algToTop (K.dg.perfDG X) e))

-- ============================================================================
-- 3. Concrete Non-Vacuous Witnesses (`CanonicalDGSystem`, `CanonicalNoncommK`)
-- ============================================================================

/-- Concrete `DGCategorySystem` witness modeling rational projective spaces `Perf(ℙ^n)`. -/
def CanonicalDGSystem : DGCategorySystem :=
  { cycles := CanonicalCycleSystem
    DGCat := N
    DGFun := fun _ _ => OneObj
    idFun := fun _ => OneObj.star
    compFun := fun _ _ => OneObj.star
    SOD := fun C A B => PEq C (nAdd A B)
    perfDG := fun n => n }

/-- Concrete non-vacuous `NoncommKSystem` witness verified via `ton!`. -/
def CanonicalNoncommK : NoncommKSystem :=
  { dg := CanonicalDGSystem
    K0 := fun _ => Q
    zeroK := fun _ => qZero
    addK := fun a b => a + b
    TopK0 := fun _ => Q
    zeroTop := fun _ => qZero
    addTop := fun a b => a + b
    eulerPair := fun x y => x * y
    HP0 := fun _ => Q
    InNCHodge := fun _ _ => PTrue
    algToTop := fun _ x => x
    topChern := fun _ t => t
    alg_chern_in_hodge := fun _ _ => PTrue.intro
    sodProjA := fun _ t => t
    sodProjB := fun _ _ => qZero
    sodGlueTop := fun _ a _ => a
    sodGlueK0 := fun _ a _ => a
    sod_top_roundtrip := fun _ _ => .refl
    sod_alg_compat := fun _ _ _ => .refl
    perfChernToCohom := fun _ p t => ⟨nDouble p, t⟩
    perfK0ToCycle := fun _ _ e => e
    perf_chern_cycle_compat := fun _ _ _ => .refl }

claim canonical_nc_perf_middle (n p : N) (e : Q) :
    IsMiddleType (CanonicalNoncommK.dg.cycles.hodge n) p
      (CanonicalNoncommK.perfChernToCohom n p
        (CanonicalNoncommK.algToTop (CanonicalNoncommK.dg.perfDG n) e))

end ToN
