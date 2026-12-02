prelude
import ToN.Kernel
import ToN.Rationals
import ToN.HodgeCycles

/-!
# Theory of N (`ToN`) — Standard Library: `HodgeFamilies` (`ToN/HodgeFamilies.lean`)

Smooth Projective Families, Gauss–Manin Flat Sections, Variations of Hodge Structure,
and Algebraic Parameter Loci:
  - `HodgeFamily`: smooth projective family `f : 𝒳 → S` over a base `Base` with constant
    fiber dimension, Gauss–Manin flat sections (`FlatSection`), parallel transport preserving
    fiber degree and polarization pairing (`transport_pair`), and algebraic locus closure
    (`IsAlgebraicLocus`)!
  - Pure predicates: `StaysMiddleAt`, `HodgeLocus`, `IsEverywhereMiddle`, `IsAlgebraicOnFiber`.
  - Pure unconditional motion rules registered globally via `@[ton]`:
    - `family_flat_transport`: flat sections commute identically with parallel transport
    - `family_flat_pairing_constant`: polarization pairing between two flat sections is
      constant across all fibers of the base!
    - `family_algebraic_fiber_in_hodge_locus`: any fiber where a flat section is algebraic lies
      in its Hodge locus!
    - `family_alg_locus_inter`: algebraic loci are closed under finite intersection.
  - Concrete non-vacuous zero-axiom witness `CanonicalConstantFamily` verified via `ton!`.

ZERO manual proof bodies (`rule` / `claim` / `ton!`), ZERO Mathlib, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. Smooth Projective Families & Gauss–Manin Flat Sections (`HodgeFamily`)
-- ============================================================================

/-- Smooth projective family `𝒳 → Base` with Gauss–Manin flat sections, parallel transport
    preserving fiber degree and polarization pairings, and algebraic subset closure on `Base`. -/
structure HodgeFamily : Type 1 where
  cycles : CycleSystem
  Base : Type
  fiber : Base → cycles.Variety
  fiberDim : N
  fiber_dim_eq : (s : Base) → PEq (cycles.dim (fiber s)) fiberDim
  -- Gauss–Manin flat sections of the rational local system `R^* f_* ℚ`
  FlatSection : Type
  sectionDeg : FlatSection → N
  evalAt : FlatSection → (s : Base) → (cycles.hodge (fiber s)).Cohom
  evalAt_deg : (σ : FlatSection) → (s : Base) →
    PEq ((cycles.hodge (fiber s)).deg (evalAt σ s)) (sectionDeg σ)
  -- Parallel transport between fibers preserving polarization pairing
  transport : (s t : Base) →
    (cycles.hodge (fiber s)).Cohom → (cycles.hodge (fiber t)).Cohom
  transport_id : (s : Base) → (x : (cycles.hodge (fiber s)).Cohom) →
    PEq (transport s s x) x
  transport_comp : (s t u : Base) → (x : (cycles.hodge (fiber s)).Cohom) →
    PEq (transport t u (transport s t x)) (transport s u x)
  transport_pair : (s t : Base) → (x y : (cycles.hodge (fiber s)).Cohom) →
    qEq ((cycles.hodge (fiber t)).pair (transport s t x) (transport s t y))
        ((cycles.hodge (fiber s)).pair x y)
  -- Flatness condition: parallel transport sends `evalAt σ s` to `evalAt σ t`
  flat_transport : (σ : FlatSection) → (s t : Base) →
    PEq (transport s t (evalAt σ s)) (evalAt σ t)
  -- Zariski / algebraic subsets of the parameter base `Base`
  IsAlgebraicLocus : (Base → Prop) → Prop
  alg_locus_all : IsAlgebraicLocus (fun _ => PTrue)
  alg_locus_empty : IsAlgebraicLocus (fun _ => PFalse)
  alg_locus_inter : {U V : Base → Prop} →
    IsAlgebraicLocus U → IsAlgebraicLocus V → IsAlgebraicLocus (fun s => PAnd (U s) (V s))
  alg_locus_union : {U V : Base → Prop} →
    IsAlgebraicLocus U → IsAlgebraicLocus V → IsAlgebraicLocus (fun s => POr (U s) (V s))

/-- A flat section `σ` has middle type `(p, p)` on fiber `s`. -/
abbrev StaysMiddleAt (F : HodgeFamily) (p : N) (σ : F.FlatSection) (s : F.Base) : Prop :=
  IsMiddleType (F.cycles.hodge (F.fiber s)) p (F.evalAt σ s)

/-- The Hodge locus of a flat section `σ` at codimension `p` inside the base `F.Base`. -/
abbrev HodgeLocus (F : HodgeFamily) (p : N) (σ : F.FlatSection) : F.Base → Prop :=
  fun s => StaysMiddleAt F p σ s

/-- A flat section `σ` remains of middle type `(p, p)` on every fiber of the family. -/
def IsEverywhereMiddle (F : HodgeFamily) (p : N) (σ : F.FlatSection) : Prop :=
  (s : F.Base) → StaysMiddleAt F p σ s

/-- A flat section `σ` restricts to an algebraic cycle class on fiber `s`. -/
abbrev IsAlgebraicOnFiber (F : HodgeFamily) (p : N) (σ : F.FlatSection) (s : F.Base) : Prop :=
  IsAlgebraicClass F.cycles (F.fiber s) p (F.evalAt σ s)

/-- Parallel transport maps a flat section fiberwise identically — ZERO proof body! -/
rule family_flat_transport (F : HodgeFamily) (σ : F.FlatSection) (s t : F.Base) :
    PEq (F.transport s t (F.evalAt σ s)) (F.evalAt σ t)

/-- Polarization pairing between any two flat sections is constant across all fibers — ZERO proof body! -/
rule family_flat_pairing_constant (F : HodgeFamily)
    (σ τ : F.FlatSection) (s t : F.Base) :
    qEq ((F.cycles.hodge (F.fiber t)).pair (F.evalAt σ t) (F.evalAt τ t))
        ((F.cycles.hodge (F.fiber s)).pair (F.evalAt σ s) (F.evalAt τ s))

/-- Any fiber on which a flat section is algebraic lies in its Hodge locus — ZERO proof body! -/
rule family_algebraic_fiber_in_hodge_locus (F : HodgeFamily) (p : N)
    (σ : F.FlatSection) (s : F.Base) (hAlg : IsAlgebraicOnFiber F p σ s) :
    HodgeLocus F p σ s

/-- Every everywhere-middle flat section belongs to its Hodge locus at every fiber — ZERO proof body! -/
rule family_everywhere_middle_at_fiber (F : HodgeFamily) (p : N)
    (σ : F.FlatSection) (s : F.Base) (hAll : IsEverywhereMiddle F p σ) :
    HodgeLocus F p σ s

/-- Finite intersection of algebraic parameter loci is algebraic — ZERO proof body! -/
rule family_alg_locus_inter (F : HodgeFamily) {U V : F.Base → Prop}
    (hU : F.IsAlgebraicLocus U) (hV : F.IsAlgebraicLocus V) :
    F.IsAlgebraicLocus (fun s => PAnd (U s) (V s))

-- ============================================================================
-- 2. Concrete Non-Vacuous Witness (`CanonicalConstantFamily`)
-- ============================================================================

/-- Concrete constant family over a single-point base `OneObj` wrapping `CanonicalCycleSystem`. -/
def CanonicalConstantFamily (n : N) : HodgeFamily :=
  { cycles := CanonicalCycleSystem
    Base := OneObj
    fiber := fun _ => n
    fiberDim := n
    fiber_dim_eq := fun _ => .refl
    FlatSection := GradedQ
    sectionDeg := fun σ => σ.deg
    evalAt := fun σ _ => σ
    evalAt_deg := fun _ _ => .refl
    transport := fun _ _ x => x
    transport_id := fun _ _ => .refl
    transport_comp := fun _ _ _ _ => .refl
    transport_pair := fun _ _ _ _ => ton!
    flat_transport := fun _ _ _ => .refl
    IsAlgebraicLocus := fun _ => PTrue
    alg_locus_all := PTrue.intro
    alg_locus_empty := PTrue.intro
    alg_locus_inter := fun _ _ => PTrue.intro
    alg_locus_union := fun _ _ => PTrue.intro }

claim canonical_family_pairing_constant (n : N)
    (σ τ : (CanonicalConstantFamily n).FlatSection) (s t : (CanonicalConstantFamily n).Base) :
    qEq (((CanonicalConstantFamily n).cycles.hodge ((CanonicalConstantFamily n).fiber t)).pair
          ((CanonicalConstantFamily n).evalAt σ t) ((CanonicalConstantFamily n).evalAt τ t))
        (((CanonicalConstantFamily n).cycles.hodge ((CanonicalConstantFamily n).fiber s)).pair
          ((CanonicalConstantFamily n).evalAt σ s) ((CanonicalConstantFamily n).evalAt τ s))

end ToN
