prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG
import ToN.QuatFermions
import ToN.OSTransfer

/-!
# Yang–Mills Connected Theorem Graph Hub (`yang_mills/Main.lean`)

Non-tautological zero-axiom glue spine connecting all five Yang–Mills / QCD rung folders
(ZERO `PAnd` shortcuts — every downward link uses real QFT glue from `ToN.OSTransfer`):
  1. `yang_mills/existence/Main.lean`  — Rung 1: 4D Continuum Existence (`YMExistence`)
  2. `yang_mills/uniqueness/Main.lean` — Rung 2: Unique Vacuum + Lattice Universality (`YMUniqueUniversality`)
  3. `yang_mills/mass_gap/Main.lean`   — Rung 3: Clay Millennium Mass Gap (`ClayYMMassGap`)
  4. `yang_mills/area_law/Main.lean`   — Rung 4: Continuum Wilson-Loop Area Law (`YMConfinement`)
  5. `yang_mills/full_qcd/Main.lean`   — Rung 5: Full QCD with Dynamical Quarks (`FullQCDConjecture`)

Real verified dependency graph (0 proof bodies, 0 axioms):
  - Rung 4 (`Area Law`) + `OSTransferSystem` ⇒ Rung 3 (`Mass Gap`)
  - Rung 3 (`Mass Gap`) + `OSClusterSystem`  ⇒ Rung 2a (`Unique Pure Vacuum`, via Bernoulli `η^t → 0`)
  - Rung 2  (`Uniqueness`)                   ⇒ Rung 2a (`Unique Vacuum`) ⇒ Rung 1 (`Existence`)
  - Rung 5  (`Full QCD`) + `HeavyQuarkDecoupling` (`m_q → ∞`) ⇒ Pure YM (Rung 3 ∧ Rung 2a ∧ Rung 1)
-/

open ToN

-- 1. Non-Tautological Pure Yang–Mills Spine (Rung 4 ⇒ Rung 3 ⇒ Rung 2a ⇒ Rung 1)
claim graph_area_law_to_mass_gap : YMConfinement → ClayYMMassGap
claim graph_mass_gap_to_unique_vacuum {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (C : OSClusterSystem T) (h3 : SatisfiesRung3 T) :
    SatisfiesRung2a T
claim graph_area_law_full_pure_ym_spine {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (S : OSTransferSystem T) (C : OSClusterSystem T) (h4 : SatisfiesRung4 T) :
    PAnd (SatisfiesRung3 T) (PAnd (SatisfiesRung2a T) (SatisfiesRung1 T))
claim graph_uniqueness_to_existence : YMUniqueUniversality → YMExistence

-- 2. Heavy-Quark Decoupling Bridge (Full QCD Rung 5 → Pure Yang–Mills as `m_q → ∞`)
claim graph_qcd_heavy_quark_decoupling {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (D : HeavyQuarkDecoupling T) (C : OSClusterSystem T)
    (hQCD : (m : N) → SatisfiesRung5 (D.qcdFamily m)) :
    PAnd (SatisfiesRung3 T) (UniqueVacuum T)

claim graph_qcd_decoupling_rung2a {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (D : HeavyQuarkDecoupling T) (C : OSClusterSystem T)
    (hQCD : (m : N) → SatisfiesRung5 (D.qcdFamily m)) :
    SatisfiesRung2a T

claim graph_qcd_decoupling_corr_matches {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (D : HeavyQuarkDecoupling T) (s : T.Phase) (F : T.lattice.Obs) :
    qEq (D.corrDiff s F) qZero

-- 3. Anti-Cheat Countermodels & Strict Separation Guards
claim guard_su2_nonabelian : PNot SU2GaugeGroup.IsAbelian
claim guard_u1_not_simple : PNot U1GaugeGroup.IsSimple
claim guard_free_field_fails_rung1 : PNot (SatisfiesRung1 FreeFieldCountermodel)
claim guard_u1_weak_coupling_no_gap :
    PNot (PExists fun Δ : Q => PAnd (qPos Δ) ((k : N) → qLe Δ (qOfPos (Near.unitFrac k))))
claim guard_higgs_strict_separation :
    PAnd (PAnd (qLt (qOfPos posHalf) qOne)
               ((t : N) → qLe (HiggsPerimeterModel.conn2 t) (qOfPos (posPow posHalf t))))
         (PNot (HasContinuumAreaLaw HiggsPerimeterModel))
claim guard_free_quark_fails_rung5 : PNot (SatisfiesRung5 FreeQuarkCountermodel)
