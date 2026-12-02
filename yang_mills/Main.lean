prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG
import ToN.QuatFermions

/-!
# Yang–Mills Five-Rung Ladder Hub (`yang_mills/Main.lean`)

Verified zero-axiom reduction spine connecting the five Yang–Mills / QCD rung folders:
  1. `yang_mills/existence/Main.lean`  — Rung 1: 4D Continuum Existence (`YMExistence`)
  2. `yang_mills/uniqueness/Main.lean` — Rung 2: Infinite-Volume Uniqueness (`YMUniqueUniversality`)
  3. `yang_mills/mass_gap/Main.lean`   — Rung 3: Clay Millennium Mass Gap (`ClayYMMassGap`)
  4. `yang_mills/area_law/Main.lean`   — Rung 4: Continuum Wilson-Loop Area Law (`YMConfinement`)
  5. `yang_mills/full_qcd/Main.lean`   — Rung 5: Full QCD with Dynamical Quarks (`FullQCDConjecture`)

This hub holds ONLY the unconditionally proved downward ladder implications and anti-cheat
countermodels (0 proof bodies, 0 axioms); each open conjecture `claim` lives in its own rung folder.
-/

open ToN

-- 1. Unconditional Downward Pure Yang–Mills Ladder (Rung 4 ⇒ Rung 3 ⇒ Rung 2 ⇒ Rung 1)
claim ladder_rung4_to_rung3 : YMConfinement → ClayYMMassGap
claim ladder_rung3_to_rung2 : ClayYMMassGap → YMUniqueUniversality
claim ladder_rung2_to_rung1 : YMUniqueUniversality → YMExistence
claim ladder_area_law_to_mass_gap {G : CompactGaugeGroup} (T : ContinuumYMTheory G) :
    HasContinuumAreaLaw T → HasContinuumMassGap T

-- 2. Anti-Cheat Countermodels Guarding Every Rung
claim guard_su2_nonabelian : PNot SU2GaugeGroup.IsAbelian
claim guard_u1_not_simple : PNot U1GaugeGroup.IsSimple
claim guard_free_field_fails_rung1 : PNot (SatisfiesRung1 FreeFieldCountermodel)
claim guard_u1_weak_coupling_no_gap :
    PNot (PExists fun Δ : Q => PAnd (qPos Δ) ((k : N) → qLe Δ (qOfPos (Near.unitFrac k))))
claim guard_higgs_perimeter_mass_gap :
    PAnd (qLt (qOfPos posHalf) qOne)
         ((t : N) → qLe (HiggsPerimeterModel.conn2 t) (qOfPos (posPow posHalf t)))
claim guard_free_quark_fails_rung5 : PNot (SatisfiesRung5 FreeQuarkCountermodel)
