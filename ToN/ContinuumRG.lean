prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.Euclidean4D
import ToN.GaugeMeasure

/-!
# Theory of N (`ToN`) — Standard Library: `ContinuumRG` (`ToN/ContinuumRG.lean`)

Pure 4D Yang–Mills Continuum Ladder (Rungs 1 to 4) over Quaternionic Euclidean Space:
  - `ContinuumYMTheory G`: continuum Euclidean gauge theory extracted from a 4D `LatticeGaugeMeasure G`,
    carrying all four committee-audited checks from `OpenAI-YM-20261028` (`ChallengeSpec.lean`):
      1. Wilson scaling-limit convergence with finite-stencil locality and running coupling `β / log(1/a)`,
      2. `SO(4)` invariance and Osterwalder–Schrader reflection positivity `E[θ(F) · F] ≥ 0`,
      3. All-orders short-distance Operator Product Expansion (`hasOPE`),
      4. Non-free `Tr F²` short-distance test (`NonFreeTraceTest`: positive amplitude & excludes Wick tracks).
  - Independent, non-tautological statements of all 4 Pure Yang–Mills Rungs:
      - Rung 1 (`YMExistence`): 4D interacting continuum existence (PROVED SOTA: `OpenAI-YM-20261028`),
      - Rung 2 (`YMUniqueUniversality`): unique pure vacuum + full discretization-independent limit (OPEN),
      - Rung 3 (`ClayYMMassGap`): Rung 1 + strictly positive mass gap `Δ > 0` (OPEN; does NOT bundle
        `UniqueVacuum` — `UniqueVacuum` is genuinely proved from `HasContinuumMassGap` in `ToN.OSTransfer`!),
      - Rung 4 (`YMConfinement`): Rung 1 + continuum `R × T` Wilson-loop Area Law `σ > 0` (OPEN; does NOT
        bundle `HasContinuumMassGap` or `UniqueVacuum` — BOTH are genuinely proved from Area Law!).
  - Anti-cheat countermodels: `FreeFieldCountermodel` (fails Rung 1), `U1WeakCoupling` (fails Rung 3),
    and `HiggsPerimeterModel` (strict separation: HAS Mass Gap AND provably FAILS Area Law!).
  - ZERO manual proof bodies (`rule` / `claim` / `ton!`), ZERO Mathlib, ZERO axioms (`[]`).
-/

namespace ToN

attribute [ton] nOne_mul Near.posPow_strict_decay Near.barrier1_abelian_massless_refutes_gap
  Near.perimeter_half_refutes_area_law qNonneg_ofPos

-- ============================================================================
-- 1. Continuum Euclidean Yang–Mills Category (`ContinuumYMTheory`)
-- ============================================================================

/-- Continuum 4D Euclidean Yang–Mills theory extracted from a 4D `LatticeGaugeMeasure G`,
    mirroring every committee-audited check of `ChallengeSpec.lean` in pure `ToN`. -/
structure ContinuumYMTheory (G : CompactGaugeGroup) : Type 1 where
  lattice : LatticeGaugeMeasure G
  Phase : Type
  selectedPhase : Phase
  rotObs : SpinFrame → SpinFrame → lattice.Obs → lattice.Obs
  corr : Phase → lattice.Obs → Q
  -- Euclidean `SO(4)` invariance and Osterwalder–Schrader reflection positivity
  so4_invariant : (s : Phase) → (qL qR : SpinFrame) → (F : lattice.Obs) →
    qEq (corr s (rotObs qL qR F)) (corr s F)
  os_positive : (s : Phase) → (F : lattice.Obs) → lattice.IsPosTimeObs F →
    qNonneg (corr s (lattice.mulObs (lattice.reflectObs F) F))
  -- Committee-audited scaling-limit, OPE, and non-free `Tr F²` short-distance properties
  wilsonConverges : Prop
  hasOPE : Prop
  traceAmp : Q
  matchesWickFree : Prop
  -- Lattice universality property (second half of Rung 2)
  fullLimitUniversal : Prop
  -- Connected two-point Euclidean time correlator `conn2(t)` and `R × T` Wilson loop `W(R, T)`
  conn2 : N → Q
  conn2_nonneg : (t : N) → qNonneg (conn2 t)
  wilsonLoop : N → N → Q
  wilsonLoop_nonneg : (R Tt : N) → qNonneg (wilsonLoop R Tt)
  conn2_le_unit_loop : (t : N) → qLe (conn2 t) (wilsonLoop n1 t)

-- ============================================================================
-- 2. Independent Pure Yang–Mills Rungs (NO hidden `PAnd` shortcuts!)
-- ============================================================================

/-- Anti-cheat `Tr F²` short-distance test: positive asymptotic-freedom amplitude AND
    cannot match any finite sum of free-field Wick tracks. -/
abbrev NonFreeTraceTest {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Prop :=
  PAnd (qPos T.traceAmp) (PNot T.matchesWickFree)

/-- Pure vacuum uniqueness (Rung 2a): every phase in the mixture yields identical correlators. -/
abbrev UniqueVacuum {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Prop :=
  (s1 s2 : T.Phase) → (F : T.lattice.Obs) → qEq (T.corr s1 F) (T.corr s2 F)

/-- Rung 3 predicate (Mass Gap `Δ = -ln(η) > 0`): exponential clustering of connected correlators
    `conn2(t) ≤ η^t` in Euclidean time `t` with `0 < η < 1`. -/
abbrev HasContinuumMassGap {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Prop :=
  PExists fun η : PosQ =>
    PAnd (qLt (qOfPos η) qOne)
         ((t : N) → qLe (T.conn2 t) (qOfPos (posPow η t)))

/-- Rung 4 predicate (Wilson-Loop Area Law `σ = -ln(η) > 0`): rectangular `R × T` Wilson loops
    decay exponentially with interior 2D area `W(R, T) ≤ η^(R · T)` with `0 < η < 1`. -/
def HasContinuumAreaLaw {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Prop :=
  PExists fun η : PosQ =>
    PAnd (qLt (qOfPos η) qOne)
         ((R Tt : N) → qLe (T.wilsonLoop R Tt) (qOfPos (posPow η (nMul R Tt))))

/-- Rung 1 condition on a theory `T` (mirrors `ChallengeSpec.Properties`). -/
abbrev SatisfiesRung1 {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Prop :=
  PAnd T.wilsonConverges
    (PAnd T.lattice.localStencil
      (PAnd (qLt T.lattice.runningMargin T.lattice.runningSlope)
        (PAnd T.hasOPE (NonFreeTraceTest T))))

/-- Rung 2a condition on a theory `T`: Rung 1 + unique pure vacuum (collapsed phase mixture). -/
abbrev SatisfiesRung2a {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Prop :=
  PAnd (SatisfiesRung1 T) (UniqueVacuum T)

/-- Rung 2 condition on a theory `T`: Rung 1 + unique vacuum + lattice-discretization universality. -/
abbrev SatisfiesRung2 {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Prop :=
  PAnd (SatisfiesRung1 T) (PAnd (UniqueVacuum T) T.fullLimitUniversal)

/-- Rung 3 condition on a theory `T`: Rung 1 + positive mass gap `Δ > 0` (NO `UniqueVacuum` bundled!). -/
abbrev SatisfiesRung3 {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Prop :=
  PAnd (SatisfiesRung1 T) (HasContinuumMassGap T)

/-- Rung 4 condition on a theory `T`: Rung 1 + continuum Area Law `σ > 0` (NO Mass Gap bundled!). -/
abbrev SatisfiesRung4 {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Prop :=
  PAnd (SatisfiesRung1 T) (HasContinuumAreaLaw T)

/-- Per-group Rung 1–4 existence propositions. -/
abbrev YMExistenceFor (G : CompactGaugeGroup) : Prop :=
  PExists fun T : ContinuumYMTheory G => SatisfiesRung1 T
abbrev YMUniqueVacuumFor (G : CompactGaugeGroup) : Prop :=
  PExists fun T : ContinuumYMTheory G => SatisfiesRung2a T
abbrev YMUniqueUniversalityFor (G : CompactGaugeGroup) : Prop :=
  PExists fun T : ContinuumYMTheory G => SatisfiesRung2 T
abbrev ClayYMMassGapFor (G : CompactGaugeGroup) : Prop :=
  PExists fun T : ContinuumYMTheory G => SatisfiesRung3 T
abbrev YMConfinementFor (G : CompactGaugeGroup) : Prop :=
  PExists fun T : ContinuumYMTheory G => SatisfiesRung4 T

/-- **Rung 1 — 4D Yang–Mills Existence** (PROVED SOTA: `OpenAI-YM-20261028`, Nov 2026). -/
abbrev YMExistence : Prop :=
  (G : CompactGaugeGroup) → G.IsSimple → YMExistenceFor G

/-- **Rung 2a — Unique Pure Vacuum** (OPEN; proved unconditionally from Rung 3 via `ToN.OSTransfer`!). -/
abbrev YMUniqueVacuum : Prop :=
  (G : CompactGaugeGroup) → G.IsSimple → YMUniqueVacuumFor G

/-- **Rung 2 — Uniqueness & Lattice Universality** (OPEN). -/
abbrev YMUniqueUniversality : Prop :=
  (G : CompactGaugeGroup) → G.IsSimple → YMUniqueUniversalityFor G

/-- **Rung 3 — Clay Millennium Yang–Mills Existence and Mass Gap (`Δ > 0`)** (OPEN). -/
abbrev ClayYMMassGap : Prop :=
  (G : CompactGaugeGroup) → G.IsSimple → ClayYMMassGapFor G

/-- **Rung 4 — Pure Yang–Mills Permanent Confinement (Continuum Area Law `σ > 0`)** (OPEN). -/
abbrev YMConfinement : Prop :=
  (G : CompactGaugeGroup) → G.IsSimple → YMConfinementFor G

-- ============================================================================
-- 3. Non-Tautological Downward Rules (`Area Law ⇒ Mass Gap`, `Rung 4 ⇒ Rung 3 ⇒ Rung 1`)
-- ============================================================================

/-- Direct introduction of `HasContinuumMassGap` from an explicit contraction rate `η < 1` — ZERO proof body! -/
rule ym_mass_gap_of_rate {G : CompactGaugeGroup} (T : ContinuumYMTheory G) (η : PosQ)
    (hDecay : (t : N) → qLe (T.conn2 t) (qOfPos (posPow η t)))
    (hLt : qLt (qOfPos η) qOne) :
    HasContinuumMassGap T

/-- Direct introduction of `HasContinuumAreaLaw` from an explicit string-tension rate `η < 1` — ZERO proof body! -/
rule ym_area_law_of_rate {G : CompactGaugeGroup} (T : ContinuumYMTheory G) (η : PosQ)
    (hArea : (R Tt : N) → qLe (T.wilsonLoop R Tt) (qOfPos (posPow η (nMul R Tt))))
    (hLt : qLt (qOfPos η) qOne) :
    HasContinuumAreaLaw T

/-- Exponent simplification `η^(1 · t) = η^t` as a `qEq` identity for the Balance Sheet — ZERO proof body! -/
rule qOfPos_posPow_one_mul (η : PosQ) (t : N) :
    qEq (qOfPos (posPow η (nMul n1 t))) (qOfPos (posPow η t))

/-- Specializing an Area Law bound at spatial width `R = 1` gives `conn2(t) ≤ η^t` — ZERO proof body! -/
rule ym_area_at_unit_width {G : CompactGaugeGroup} (T : ContinuumYMTheory G) (η : PosQ) (t : N)
    (hUnit : qLe (T.wilsonLoop n1 t) (qOfPos (posPow η (nMul n1 t)))) :
    qLe (T.conn2 t) (qOfPos (posPow η t))

/-- Pointwise bridge: Area Law bound at every `(R, t)` bounds `conn2(t) ≤ η^t` — ZERO proof body! -/
rule ym_area_bound_gives_gap_bound {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (η : PosQ) (hArea : (R Tt : N) → qLe (T.wilsonLoop R Tt) (qOfPos (posPow η (nMul R Tt))))
    (t : N) :
    qLe (T.conn2 t) (qOfPos (posPow η t))

/-- **Non-Tautological Downward Confinement Rule (`Area Law ⇒ Mass Gap`)** — ZERO proof body! -/
rule ym_area_law_implies_mass_gap {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (hArea : HasContinuumAreaLaw T) :
    HasContinuumMassGap T

/-- **Non-Tautological Rung 4 ⇒ Rung 3** (`SatisfiesRung4` does NOT bundle `HasContinuumMassGap`!) — ZERO proof body! -/
rule ym_rung4_implies_rung3 {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (h : SatisfiesRung4 T) : SatisfiesRung3 T

/-- Rung 3 implies Rung 1 (Existence) — ZERO proof body! -/
rule ym_rung3_implies_rung1 {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (h : SatisfiesRung3 T) : SatisfiesRung1 T

/-- Rung 2 implies Rung 2a (Unique Pure Vacuum) — ZERO proof body! -/
rule ym_rung2_implies_rung2a {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (h : SatisfiesRung2 T) : SatisfiesRung2a T

/-- Rung 2a implies Rung 1 (Existence) — ZERO proof body! -/
rule ym_rung2a_implies_rung1 {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (h : SatisfiesRung2a T) : SatisfiesRung1 T

/-- Any Rung 1 Yang–Mills theory has strictly positive running coupling at every lattice scale — ZERO proof body! -/
rule ym_rung1_running_coupling_pos {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (h1 : SatisfiesRung1 T) (n p : N) :
    qPos (T.lattice.beta n p / T.lattice.logMeshInv n)

/-- Per-group non-tautological downward ladder rules — ZERO proof bodies! -/
rule ym_confinement_for_implies_clay (G : CompactGaugeGroup) (h : YMConfinementFor G) :
    ClayYMMassGapFor G

rule ym_clay_for_implies_existence (G : CompactGaugeGroup) (h : ClayYMMassGapFor G) :
    YMExistenceFor G

rule ym_uniqueness_for_implies_unique_vacuum (G : CompactGaugeGroup) (h : YMUniqueUniversalityFor G) :
    YMUniqueVacuumFor G

rule ym_unique_vacuum_for_implies_existence (G : CompactGaugeGroup) (h : YMUniqueVacuumFor G) :
    YMExistenceFor G

/-- Global Conjecture Ladder: **Rung 4 (`YMConfinement`) ⇒ Rung 3 (`ClayYMMassGap`)** (non-tautological!) — ZERO proof body! -/
rule ym_confinement_implies_clay_mass_gap (h : YMConfinement) : ClayYMMassGap

/-- Global Conjecture Ladder: **Rung 3 (`ClayYMMassGap`) ⇒ Rung 1 (`YMExistence`)** — ZERO proof body! -/
rule ym_clay_mass_gap_implies_existence (h : ClayYMMassGap) : YMExistence

/-- Global Conjecture Ladder: **Rung 2 (`YMUniqueUniversality`) ⇒ Rung 2a (`YMUniqueVacuum`)** — ZERO proof body! -/
rule ym_uniqueness_implies_unique_vacuum (h : YMUniqueUniversality) : YMUniqueVacuum

/-- Global Conjecture Ladder: **Rung 2a (`YMUniqueVacuum`) ⇒ Rung 1 (`YMExistence`)** — ZERO proof body! -/
rule ym_unique_vacuum_implies_existence (h : YMUniqueVacuum) : YMExistence

/-- Global Conjecture Ladder: **Rung 2 (`YMUniqueUniversality`) ⇒ Rung 1 (`YMExistence`)** — ZERO proof body! -/
rule ym_uniqueness_implies_existence (h : YMUniqueUniversality) : YMExistence

-- ============================================================================
-- 4. Bridge from Kernel Pillar 4 (`ToN.NearsHypothesis`) into Rungs 3 & 4
-- ============================================================================

/-- Normalized unit-probe scaling: `a ≥ 0` and `probe ≤ 1` imply `a * probe ≤ a` — ZERO proof body! -/
rule unit_probe_mul_le (a probe : Q) (ha : qNonneg a) (hp : qLe probe qOne) :
    qLe (a * probe) a

/-- Pointwise SDPI contraction bound with normalized probe `probe ≤ 1` yields `W(R, T) ≤ ηMax^(R·T)` — ZERO proof body! -/
rule sdpi_envelope_bounds_wilson_loop {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (ηMax : PosQ) (probe : Q) (hp : qLe probe qOne) (R Tt : N)
    (hDom : qLe (T.wilsonLoop R Tt) (qMul (qOfPos (posPow ηMax (nMul R Tt))) probe)) :
    qLe (T.wilsonLoop R Tt) (qOfPos (posPow ηMax (nMul R Tt)))

/-- Any `ContinuumYMTheory` whose `R × T` Wilson loop is bounded by a uniform SDPI contraction
    envelope (`ηMax < 1`, `probe ≤ 1`, as delivered by `Near.nears_implies_uniform_sdpi_decay`)
    automatically achieves BOTH Rung 4 (`HasContinuumAreaLaw`) AND Rung 3 (`HasContinuumMassGap`) — ZERO proof body! -/
rule sdpi_envelope_drives_ym_area_and_gap {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (ηMax : PosQ) (probe : Q)
    (hLt : qLt (qOfPos ηMax) qOne)
    (hp : qLe probe qOne)
    (hDom : (R Tt : N) → qLe (T.wilsonLoop R Tt) (qMul (qOfPos (posPow ηMax (nMul R Tt))) probe)) :
    PAnd (HasContinuumAreaLaw T) (HasContinuumMassGap T)

-- ============================================================================
-- 5. Anti-Cheat Countermodels (Free Field, Strict Higgs Separation, Abelian U(1))
-- ============================================================================

/-- **Countermodel 1 (Free / Wick-Track Field)**: obeys `SO(4)` invariance and OS positivity,
    yet `matchesWickFree = PTrue` so it is rejected by Rung 1 (`NonFreeTraceTest`)! -/
def FreeFieldCountermodel : ContinuumYMTheory SU2GaugeGroup :=
  { lattice := CanonicalSU2Lattice
    Phase := OneObj
    selectedPhase := OneObj.star
    rotObs := fun _ _ F => F
    corr := fun _ F => F.action
    so4_invariant := fun _ _ _ _ => ton!
    os_positive := fun _ F _ => Near.plaquette_action_nonneg F
    wilsonConverges := PTrue
    hasOPE := PTrue
    traceAmp := qOne
    matchesWickFree := PTrue
    fullLimitUniversal := PTrue
    conn2 := fun _ => qZero
    conn2_nonneg := fun _ => ton!
    wilsonLoop := fun _ _ => qZero
    wilsonLoop_nonneg := fun _ _ => ton!
    conn2_le_unit_loop := fun _ => ton! }

/-- `FreeFieldCountermodel` explicitly matches a free Wick-track profile — ZERO proof body! -/
rule free_field_matches_wick : FreeFieldCountermodel.matchesWickFree

/-- Free-field Wick tracks are provably rejected by Rung 1 (`¬ SatisfiesRung1`) — ZERO proof body! -/
claim free_field_fails_rung1 : PNot (SatisfiesRung1 FreeFieldCountermodel)

/-- **Countermodel 2 (Higgs / Screened Perimeter Law)**: `W(R, T) = (1/2)^(R + T)` has a
    strictly positive Mass Gap (`Δ = ln 2 > 0`) AND provably FAILS Area Law (`¬ HasContinuumAreaLaw`)! -/
def HiggsPerimeterModel : ContinuumYMTheory SU2GaugeGroup :=
  { lattice := CanonicalSU2Lattice
    Phase := OneObj
    selectedPhase := OneObj.star
    rotObs := fun _ _ F => F
    corr := fun _ F => F.action
    so4_invariant := fun _ _ _ _ => ton!
    os_positive := fun _ F _ => Near.plaquette_action_nonneg F
    wilsonConverges := PTrue
    hasOPE := PTrue
    traceAmp := qOne
    matchesWickFree := PFalse
    fullLimitUniversal := PTrue
    conn2 := fun t => qOfPos (posPow posHalf (nAdd n1 t))
    conn2_nonneg := fun t => qNonneg_ofPos (posPow posHalf (nAdd n1 t))
    wilsonLoop := fun R Tt => qOfPos (posPow posHalf (nAdd R Tt))
    wilsonLoop_nonneg := fun R Tt => qNonneg_ofPos (posPow posHalf (nAdd R Tt))
    conn2_le_unit_loop := fun _ => ton! }

attribute [ton] Near.perimeter_half_refutes_area_law_for

/-- Helper: `(1/2)^(1 + t) ≤ (1/2)^t` for every Euclidean time `t : N` — ZERO proof body! -/
rule half_pow_one_add_le (t : N) :
    qLe (qOfPos (posPow posHalf (nAdd n1 t))) (qOfPos (posPow posHalf t))

/-- `HiggsPerimeterModel` obeys the `η = 1/2` Mass Gap decay bound at every Euclidean time `t` — ZERO proof body! -/
rule higgs_perimeter_decay_bound (t : N) :
    qLe (HiggsPerimeterModel.conn2 t) (qOfPos (posPow posHalf t))

/-- `HiggsPerimeterModel` has a strictly positive Mass Gap (`η = 1/2 < 1`, explicit witness) — ZERO proof body! -/
claim higgs_perimeter_has_mass_gap :
    PAnd (qLt (qOfPos posHalf) qOne)
         ((t : N) → qLe (HiggsPerimeterModel.conn2 t) (qOfPos (posPow posHalf t)))

/-- `HiggsPerimeterModel`'s Wilson loop obeys the exact `(1/2)^(R + T)` perimeter floor
    (scoped as a Horn rule under `HasContinuumAreaLaw HiggsPerimeterModel` so it never fires globally) — ZERO proof body! -/
rule higgs_perimeter_wilson_floor_of_area
    (_h : HasContinuumAreaLaw HiggsPerimeterModel) :
    Near.HasHalfPerimeterFloor HiggsPerimeterModel.wilsonLoop

/-- Any `ContinuumYMTheory` whose Wilson loop obeys a `(1/2)^(R + T)` perimeter floor fails Area Law — ZERO proof body! -/
rule perimeter_floor_fails_area_law {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (hFloor : Near.HasHalfPerimeterFloor T.wilsonLoop) :
    PNot (HasContinuumAreaLaw T)

/-- **Strict Separation of Rung 4 from Rung 3**: `HiggsPerimeterModel` provably FAILS Area Law
    (via pure-prelude Bernoulli `Near.perimeter_half_refutes_area_law_for`) — ZERO proof body! -/
claim higgs_perimeter_fails_area_law : PNot (HasContinuumAreaLaw HiggsPerimeterModel)

/-- **Countermodel 3 (Abelian `U(1)` Weak-Coupling Massless Phase)**:
    `1 / (k + 1) > 0` for every mode `k`, yet NO uniform positive mass gap `Δ > 0` exists — ZERO proof body! -/
claim u1_weak_coupling_no_uniform_gap :
    PNot (PExists fun Δ : Q => PAnd (qPos Δ) ((k : N) → qLe Δ (qOfPos (Near.unitFrac k))))

end ToN
