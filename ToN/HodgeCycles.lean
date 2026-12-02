prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Matrices
import ToN.Cohomology

/-!
# Theory of N (`ToN`) — Standard Library: `HodgeCycles` (`ToN/HodgeCycles.lean`)

Polarized Rational Hodge Structures, Smooth Projective Varieties, Algebraic Cycles,
Coniveau Filtrations, Hard Lefschetz Operators, and Motivated Closure:
  - `PolarizedHodgeStructure`: graded rational cohomology `Cohom : Type` with `deg : Cohom → N`
    (matching `CMJetSystem.weight` in `ToN/Curves.lean`), unit-quaternion `SpinFrame` Weil
    action (`U(1) ⊂ ℍˣ`), decreasing Hodge filtration `InFiltration r`, sub-Hodge structures
    (`IsSubHodge`), Hodge coniveau (`InHodgeConiveau`), and positive primitive polarization
    pairing (`pair`, `pair_prim_nonneg`)!
  - `CycleSystem`: smooth projective varieties (`dim`, `degree`, products `prodV`),
    codimension-`p` subvarieties & open-complement vanishing (`InGeometricConiveau`),
    rational algebraic cycles with cycle class map `cycleClass`, Hard Lefschetz operators
    `lefschetzL` / `lefschetzLambda`, and André's motivated closure (`IsMotivated`).
  - Pure unconditional geometric/algebraic motion rules registered via `@[ton]`.
  - Concrete non-vacuous zero-axiom witness `CanonicalCycleSystem` verified via `ton!`.

ZERO manual proof bodies (`rule` / `claim` / `ton!`), ZERO Mathlib, ZERO axioms (`[]`).
-/

namespace ToN

/-- Exact constructive even degree `2p`, satisfying `nDouble (p + 1) = nAdd (nDouble p) 2`
    definitionally (`PEq.refl`)! -/
def nDouble : N → N
  | .zero => .zero
  | .succ p => .succ (.succ (nDouble p))

/-- Single-step predecessor on `N` (single-level match, zero `propext` splitter). -/
def nPred : N → N
  | .zero => .zero
  | .succ d => d

/-- Constructive degree-lowering by `2` on `N`, satisfying `nSub2 (nDouble (p + 1)) = nDouble p`
    definitionally (`PEq.refl`) with zero axioms! -/
abbrev nSub2 (d : N) : N := nPred (nPred d)

-- ============================================================================
-- 1. Polarized Rational Hodge Structures (`PolarizedHodgeStructure`)
-- ============================================================================

/-- Graded rational cohomology `H^*(X, ℚ)` with `deg : Cohom → N`, unit-spin `SpinFrame`
    (`U(1) ⊂ ℍˣ`) Weil action, decreasing Hodge filtration `F^r`, and positive primitive
    polarization pairing. -/
structure PolarizedHodgeStructure : Type 1 where
  Cohom : Type
  deg : Cohom → N
  zeroC : N → Cohom
  zeroC_deg : (k : N) → PEq (deg (zeroC k)) k
  addC : Cohom → Cohom → Cohom
  scaleC : Q → Cohom → Cohom
  -- Unit-spin `U(1) ⊂ SU(2)` Weil operator action preserving degree
  weilAct : SpinFrame → Cohom → Cohom
  weil_deg : (u : SpinFrame) → (x : Cohom) → PEq (deg (weilAct u x)) (deg x)
  weil_id : (x : Cohom) → PEq (weilAct spinFrame_id x) x
  weil_comp : (v u : SpinFrame) → (x : Cohom) →
    PEq (weilAct (spinFrame_comp v u) x) (weilAct v (weilAct u x))
  weil_dag_inv : (u : SpinFrame) → (x : Cohom) →
    PEq (weilAct (spinFrame_dag u) (weilAct u x)) x
  -- Decreasing Hodge filtration `F^r H^*`
  InFiltration : N → Cohom → Prop
  filt_zero : (k r : N) → InFiltration r (zeroC k)
  filt_add : {r : N} → {x y : Cohom} →
    InFiltration r x → InFiltration r y → InFiltration r (addC x y)
  filt_scale : {r : N} → (c : Q) → {x : Cohom} →
    InFiltration r x → InFiltration r (scaleC c x)
  filt_antitone : {r s : N} → {x : Cohom} →
    nLe r s → InFiltration s x → InFiltration r x
  -- Polarization pairing & primitive positivity (Hodge–Riemann bilinear positivity)
  IsPrimitive : Cohom → Prop
  pair : Cohom → Cohom → Q
  pair_symm : (x y : Cohom) → qEq (pair x y) (pair y x)
  pair_prim_nonneg : (x : Cohom) → IsPrimitive x → qNonneg (pair x x)

/-- Rational middle-type `(p, p)` predicate (`deg x = 2p` and `x ∈ F^p`). -/
def IsMiddleType (H : PolarizedHodgeStructure) (p : N) (x : H.Cohom) : Prop :=
  PAnd (PEq (H.deg x) (nDouble p)) (H.InFiltration p x)

/-- A rational predicate `V` on `H.Cohom` is a degree-`k` sub-Hodge structure when it is a
    rational subspace of degree-`k` classes stable under the Weil `SpinFrame` action. -/
def IsSubHodge (H : PolarizedHodgeStructure) (k : N) (V : H.Cohom → Prop) : Prop :=
  PAnd (V (H.zeroC k))
    (PAnd ((x : H.Cohom) → V x → PEq (H.deg x) k)
      (PAnd ((x y : H.Cohom) → V x → V y → V (H.addC x y))
        (PAnd ((c : Q) → (x : H.Cohom) → V x → V (H.scaleC c x))
              ((u : SpinFrame) → (x : H.Cohom) → V x → V (H.weilAct u x)))))

/-- Hodge coniveau filtration `N_H^r H^k`: `x` belongs to a degree-`k` rational sub-Hodge
    structure contained entirely inside `F^r`. -/
def InHodgeConiveau (H : PolarizedHodgeStructure) (k r : N) (x : H.Cohom) : Prop :=
  PExists fun V : H.Cohom → Prop =>
    PAnd (IsSubHodge H k V)
      (PAnd (V x) ((y : H.Cohom) → V y → H.InFiltration r y))

/-- Weil `SpinFrame` dagger roundtrip — ZERO proof body! -/
rule hodge_weil_dag_roundtrip (H : PolarizedHodgeStructure) (u : SpinFrame) (x : H.Cohom) :
    PEq (H.weilAct (spinFrame_dag u) (H.weilAct u x)) x

/-- Weil `SpinFrame` action preserves cohomological degree — ZERO proof body! -/
rule hodge_weil_preserves_deg (H : PolarizedHodgeStructure) (u : SpinFrame) (x : H.Cohom) :
    PEq (H.deg (H.weilAct u x)) (H.deg x)

/-- Any class in Hodge coniveau `N_H^r H^k` has degree `k` and lies in `F^r` — ZERO proof body! -/
rule hodge_coniveau_in_filtration (H : PolarizedHodgeStructure) (k r : N) (x : H.Cohom)
    (h : InHodgeConiveau H k r x) :
    PAnd (PEq (H.deg x) k) (H.InFiltration r x)

/-- Monotonicity of Hodge filtration downward (`r ≤ s ⇒ F^s ⊆ F^r`) — ZERO proof body! -/
rule hodge_filt_monotone (H : PolarizedHodgeStructure) {r s : N} {x : H.Cohom}
    (hrs : nLe r s) (hx : H.InFiltration s x) : H.InFiltration r x

/-- Primitive polarization self-pairing is non-negative — ZERO proof body! -/
rule hodge_prim_self_pair_nonneg (H : PolarizedHodgeStructure) (x : H.Cohom)
    (hPrim : H.IsPrimitive x) : qNonneg (H.pair x x)

/-- Every middle-type `(p, p)` class lies in `F^p` — ZERO proof body! -/
rule hodge_middle_in_filt (H : PolarizedHodgeStructure) {p : N} {x : H.Cohom}
    (hx : IsMiddleType H p x) : H.InFiltration p x

/-- Every middle-type `(p, p)` class has degree `2p` — ZERO proof body! -/
rule hodge_middle_deg (H : PolarizedHodgeStructure) {p : N} {x : H.Cohom}
    (hx : IsMiddleType H p x) : PEq (H.deg x) (nDouble p)

-- ============================================================================
-- 2. Smooth Projective Varieties, Algebraic Cycles, Coniveau & Hard Lefschetz
-- ============================================================================

/-- Smooth projective variety & algebraic cycle category carrying dimension/degree data,
    codimension-`p` subvarieties, open-complement vanishing (geometric coniveau `N^r`),
    rational cycle class maps, Hard Lefschetz operators `L` / `Λ`, and motivated closure. -/
structure CycleSystem : Type 1 where
  Variety : Type
  dim : Variety → N
  degree : Variety → N
  prodV : Variety → Variety → Variety
  dim_prod : (X Y : Variety) → PEq (dim (prodV X Y)) (nAdd (dim X) (dim Y))
  -- Rational polarized Hodge structure attached to each smooth projective variety
  hodge : Variety → PolarizedHodgeStructure
  -- Closed algebraic subvarieties of codimension `r` & open-complement vanishing (`X \ Z`)
  Subvariety : Variety → N → Type
  VanishesOutside : (X : Variety) → (r : N) → Subvariety X r → (hodge X).Cohom → Prop
  -- Rational algebraic cycles `CH^p(X)_ℚ` & cycle class map `cl : Cycle X p → H^*(X, ℚ)`
  Cycle : Variety → N → Type
  zeroZ : (X : Variety) → (p : N) → Cycle X p
  addZ : {X : Variety} → {p : N} → Cycle X p → Cycle X p → Cycle X p
  scaleZ : {X : Variety} → {p : N} → Q → Cycle X p → Cycle X p
  ofSubvar : {X : Variety} → {p : N} → Subvariety X p → Cycle X p
  cycleClass : (X : Variety) → (p : N) → Cycle X p → (hodge X).Cohom
  cycleClass_zero : (X : Variety) → (p : N) →
    PEq (cycleClass X p (zeroZ X p)) ((hodge X).zeroC (nDouble p))
  cycleClass_add : {X : Variety} → {p : N} → (a b : Cycle X p) →
    PEq (cycleClass X p (addZ a b)) ((hodge X).addC (cycleClass X p a) (cycleClass X p b))
  cycleClass_scale : {X : Variety} → {p : N} → (c : Q) → (a : Cycle X p) →
    PEq (cycleClass X p (scaleZ c a)) ((hodge X).scaleC c (cycleClass X p a))
  -- Unconditional geometric laws: every algebraic cycle class is middle-type `(p, p)`,
  -- and every subvariety class vanishes on the open complement `X \ Z`.
  cycleClass_in_middle : (X : Variety) → (p : N) → (z : Cycle X p) →
    IsMiddleType (hodge X) p (cycleClass X p z)
  subvar_vanishes_outside : (X : Variety) → (p : N) → (Z : Subvariety X p) →
    VanishesOutside X p Z (cycleClass X p (ofSubvar Z))
  -- Hard Lefschetz operators `L` (cup with hyperplane class, +2 degree) & inverse `Λ` (-2 degree)
  lefschetzL : (X : Variety) → (hodge X).Cohom → (hodge X).Cohom
  lefschetzLambda : (X : Variety) → (hodge X).Cohom → (hodge X).Cohom
  lefschetzL_deg : (X : Variety) → (x : (hodge X).Cohom) →
    PEq ((hodge X).deg (lefschetzL X x)) (nAdd ((hodge X).deg x) n2)
  lefschetzL_middle : (X : Variety) → (p : N) → (x : (hodge X).Cohom) →
    IsMiddleType (hodge X) p x → IsMiddleType (hodge X) (.succ p) (lefschetzL X x)
  lefschetzLambda_middle : (X : Variety) → (p : N) → (y : (hodge X).Cohom) →
    IsMiddleType (hodge X) (.succ p) y → IsMiddleType (hodge X) p (lefschetzLambda X y)
  -- Hyperplane section on algebraic cycles commutes with `lefschetzL`
  hyperplaneCycle : (X : Variety) → (p : N) → Cycle X p → Cycle X (.succ p)
  cycleClass_hyperplane : (X : Variety) → (p : N) → (z : Cycle X p) →
    PEq (cycleClass X (.succ p) (hyperplaneCycle X p z))
        (lefschetzL X (cycleClass X p z))
  -- Hard Lefschetz left-inverse cancellation in the low-degree range `deg x + 2 ≤ dim X`
  lefschetz_left_inv : (X : Variety) → (x : (hodge X).Cohom) →
    nLe (nAdd ((hodge X).deg x) n2) (dim X) →
    PEq (lefschetzLambda X (lefschetzL X x)) x
  -- André's motivated classes (closed under algebraic cycles, linear ops, `L`, and `Λ`)
  IsMotivated : (X : Variety) → (hodge X).Cohom → Prop
  motivated_of_cycle : (X : Variety) → (p : N) → (z : Cycle X p) →
    IsMotivated X (cycleClass X p z)
  motivated_add : (X : Variety) → {x y : (hodge X).Cohom} →
    IsMotivated X x → IsMotivated X y → IsMotivated X ((hodge X).addC x y)
  motivated_scale : (X : Variety) → (c : Q) → {x : (hodge X).Cohom} →
    IsMotivated X x → IsMotivated X ((hodge X).scaleC c x)
  motivated_L : (X : Variety) → {x : (hodge X).Cohom} →
    IsMotivated X x → IsMotivated X (lefschetzL X x)
  motivated_Lambda : (X : Variety) → {y : (hodge X).Cohom} →
    IsMotivated X y → IsMotivated X (lefschetzLambda X y)

/-- Geometric coniveau filtration `N^r H^k(X, ℚ)`: degree-`k` classes vanishing on the
    open complement `X \ Z` of some closed algebraic subvariety `Z ⊂ X` of codimension `r`. -/
def InGeometricConiveau (C : CycleSystem) (X : C.Variety) (k r : N)
    (x : (C.hodge X).Cohom) : Prop :=
  PAnd (PEq ((C.hodge X).deg x) k)
       (PExists fun Z : C.Subvariety X r => C.VanishesOutside X r Z x)

/-- Image of the rational cycle class map: cohomology classes arising from algebraic cycles. -/
def IsAlgebraicClass (C : CycleSystem) (X : C.Variety) (p : N)
    (x : (C.hodge X).Cohom) : Prop :=
  PExists fun z : C.Cycle X p => PEq (C.cycleClass X p z) x

/-- Product variety dimension adds cleanly — ZERO proof body! -/
rule cycle_prod_dim (C : CycleSystem) (X Y : C.Variety) :
    PEq (C.dim (C.prodV X Y)) (nAdd (C.dim X) (C.dim Y))

/-- Every explicit cycle class is an algebraic class — ZERO proof body! -/
rule cycle_class_is_algebraic (C : CycleSystem) (X : C.Variety) (p : N) (z : C.Cycle X p) :
    IsAlgebraicClass C X p (C.cycleClass X p z)

/-- Every subvariety cycle class lies in the middle `(p, p)` filtration — ZERO proof body! -/
rule subvariety_class_is_middle (C : CycleSystem) (X : C.Variety) (p : N)
    (Z : C.Subvariety X p) :
    IsMiddleType (C.hodge X) p (C.cycleClass X p (C.ofSubvar Z))

/-- Every subvariety cycle class lies in geometric coniveau `N^p H^{2p}` — ZERO proof body! -/
rule subvariety_class_in_coniveau (C : CycleSystem) (X : C.Variety) (p : N)
    (Z : C.Subvariety X p) :
    InGeometricConiveau C X (nDouble p) p (C.cycleClass X p (C.ofSubvar Z))

/-- Every algebraic cohomology class is middle-type `(p, p)` — ZERO proof body! -/
rule algebraic_class_is_middle (C : CycleSystem) (X : C.Variety) (p : N)
    (x : (C.hodge X).Cohom) (h : IsAlgebraicClass C X p x) :
    IsMiddleType (C.hodge X) p x

/-- Every algebraic cohomology class is motivated — ZERO proof body! -/
rule algebraic_class_is_motivated (C : CycleSystem) (X : C.Variety) (p : N)
    (x : (C.hodge X).Cohom) (h : IsAlgebraicClass C X p x) :
    C.IsMotivated X x

/-- Hyperplane section of a cycle equals `L` on its cohomology class — ZERO proof body! -/
rule hyperplane_section_class_eq (C : CycleSystem) (X : C.Variety) (p : N) (z : C.Cycle X p) :
    PEq (C.cycleClass X (.succ p) (C.hyperplaneCycle X p z))
        (C.lefschetzL X (C.cycleClass X p z))

/-- Applying `L` to an algebraic class lands in middle type `(p + 1, p + 1)` — ZERO proof body! -/
rule hyperplane_section_is_middle (C : CycleSystem) (X : C.Variety) (p : N)
    (x : (C.hodge X).Cohom) (h : IsAlgebraicClass C X p x) :
    IsMiddleType (C.hodge X) (.succ p) (C.lefschetzL X x)

/-- Hard Lefschetz left-inverse cancellation in low degree — ZERO proof body! -/
rule cycle_lefschetz_roundtrip (C : CycleSystem) (X : C.Variety) (x : (C.hodge X).Cohom)
    (hDim : nLe (nAdd ((C.hodge X).deg x) n2) (C.dim X)) :
    PEq (C.lefschetzLambda X (C.lefschetzL X x)) x

-- ============================================================================
-- 3. Concrete Non-Vacuous Witnesses (`CanonicalPolarizedHodge`, `CanonicalCycleSystem`)
-- ============================================================================

/-- Graded rational cohomology element carrying an explicit degree `deg` and coefficient `val`. -/
structure GradedQ : Type where
  deg : N
  val : Q

/-- Degree-lowering step for Hard Lefschetz inverse `Λ` on `GradedQ`. -/
abbrev gradedShiftDown (x : GradedQ) : GradedQ := ⟨nSub2 x.deg, x.val⟩

/-- Shifting a degree-`2(p + 1)` `GradedQ` element down by `2` lands in degree `2p` (0 axioms). -/
theorem gradedShiftDown_double (p : N) (x : GradedQ) (h : PEq x.deg (nDouble (.succ p))) :
    PEq (gradedShiftDown x).deg (nDouble p) :=
  PEq.congr nSub2 h

/-- Concrete pure rational Tate-type `PolarizedHodgeStructure` on `GradedQ` (trivial `U(1)`
    action, squared pairing `x.val * y.val`, non-negative self-pairing `x.val² ≥ 0`). -/
def CanonicalPolarizedHodge : PolarizedHodgeStructure :=
  { Cohom := GradedQ
    deg := fun x => x.deg
    zeroC := fun k => ⟨k, qZero⟩
    zeroC_deg := fun _ => .refl
    addC := fun a b => ⟨a.deg, a.val + b.val⟩
    scaleC := fun c x => ⟨x.deg, c * x.val⟩
    weilAct := fun _ x => x
    weil_deg := fun _ _ => .refl
    weil_id := fun _ => .refl
    weil_comp := fun _ _ _ => .refl
    weil_dag_inv := fun _ _ => .refl
    InFiltration := fun _ _ => PTrue
    filt_zero := fun _ _ => PTrue.intro
    filt_add := fun _ _ => PTrue.intro
    filt_scale := fun {_} _ {_} _ => PTrue.intro
    filt_antitone := fun _ _ => PTrue.intro
    IsPrimitive := fun _ => PTrue
    pair := fun x y => x.val * y.val
    pair_symm := fun _ _ => ton!
    pair_prim_nonneg := fun _ _ => ton! }

/-- Concrete non-vacuous `CycleSystem` witness modeling rational projective spaces `ℙ^n`
    (varieties indexed by dimension `n : N`, cycle class map `z ↦ ⟨2p, z⟩`). -/
def CanonicalCycleSystem : CycleSystem :=
  { Variety := N
    dim := fun n => n
    degree := fun _ => n1
    prodV := fun m n => nAdd m n
    dim_prod := fun _ _ => .refl
    hodge := fun _ => CanonicalPolarizedHodge
    Subvariety := fun _ _ => Q
    VanishesOutside := fun _ _ _ _ => PTrue
    Cycle := fun _ _ => Q
    zeroZ := fun _ _ => qZero
    addZ := fun a b => a + b
    scaleZ := fun c x => c * x
    ofSubvar := fun z => z
    cycleClass := fun _ p z => ⟨nDouble p, z⟩
    cycleClass_zero := fun _ _ => .refl
    cycleClass_add := fun _ _ => .refl
    cycleClass_scale := fun _ _ => .refl
    cycleClass_in_middle := fun _ _ _ => PAnd.intro .refl PTrue.intro
    subvar_vanishes_outside := fun _ _ _ => PTrue.intro
    lefschetzL := fun _ x => ⟨nAdd x.deg n2, x.val⟩
    lefschetzLambda := fun _ x => gradedShiftDown x
    lefschetzL_deg := fun _ _ => .refl
    lefschetzL_middle := fun _ _ _ _ => ton!
    lefschetzLambda_middle := fun _ p x hy =>
      match hy with | .intro hDeg _ => PAnd.intro (gradedShiftDown_double p x hDeg) PTrue.intro
    hyperplaneCycle := fun _ _ z => z
    cycleClass_hyperplane := fun _ _ _ => .refl
    lefschetz_left_inv := fun _ _ _ => .refl
    IsMotivated := fun _ _ => PTrue
    motivated_of_cycle := fun _ _ _ => PTrue.intro
    motivated_add := fun _ {_ _} _ _ => PTrue.intro
    motivated_scale := fun _ _ {_} _ => PTrue.intro
    motivated_L := fun _ {_} _ => PTrue.intro
    motivated_Lambda := fun _ {_} _ => PTrue.intro }

claim canonical_cycle_subvar_middle (n p : N) (z : Q) :
    IsMiddleType (CanonicalCycleSystem.hodge n) p
      (CanonicalCycleSystem.cycleClass n p (CanonicalCycleSystem.ofSubvar z))

end ToN
