prelude
import N
import «01 - Continuum Hypothesis»
import «02 - Consistency of Arithmetic»
import «03 - Scissors Congruence of Polyhedra»
import «04 - Geometries with Straight Lines as Shortest Paths»
import «05 - Continuous Groups and Lie Groups»
import «06 - Axiomatization of Physics»
import «07 - Transcendence of Algebraic Powers»
import «08 - The Riemann Hypothesis and the Distribution of Primes»
import «09 - Reciprocity Laws in Number Fields»
import «10 - Decidability of Diophantine Equations»
import «11 - Quadratic Forms over Number Fields»
import «12 - Explicit Class Field Theory»
import «13 - Seventh-Degree Equations and Functions of Two Variables»
import «14 - Finite Generation of Invariant Rings»
import «15 - Schubert Calculus and Enumerative Geometry»
import «16 - Topology of Real Algebraic Curves and Limit Cycles»
import «17 - Sums of Squares of Rational Functions»
import «18 - Crystallographic Groups, Tilings and Sphere Packing»
import «19 - Analyticity of Variational Solutions»
import «20 - Existence of Solutions to Boundary Value Problems»
import «21 - Linear Differential Equations with Prescribed Monodromy»
import «22 - Uniformization by Automorphic Functions»
import «23 - Calculus of Variations»

/-! # FTN

Each problem imports N. This file combines their results.

The four pillars at stage eight are irreducibility, decomposition, the
finite and infinite phases, and the vertical frontier. The last includes
diagonal escape and strict reflection.

## Hilbert 1 · Continuum Hypothesis
The construction uses binary paths (ZoomPath = Nat → N1.Bool).
Hilbert01.diagonal flips bit n of row n, defeating any proposed list.
Given a TreeOracle, each accepted node has extensions on both sides.
The first n choices determine at least n output bits. Decoding recovers
each choice, even when a fork appends more than one bit. Diagonalizing
the decoded rows gives a missing path with arbitrarily long accepted
prefixes (InClosedTree). The mismatch is at decoded decision n.

The oracle is input. The result does not settle the continuum hypothesis
for arbitrary sets of reals. The chapter also retains the forcing models
and the implication from the internal strong dichotomy to excluded middle.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
set_option genCtorIdx false
set_option bootstrap.genMatcherCode false

noncomputable section
universe u v w

/-! ## Theory `FTN_V2_NTheory_Core` (Stage 6) -/

-- --- STAGE 6 (ALL UNIVERSES `u`): 6-Primitive Polarized Chu & Stage-Modal Algebra ---
namespace FTN_V2_NTheory_Core

-- [PROVED | CertReflected] ftn1_root from FTN_Synthesis.ftn_theorem (Stage 4 -> Stage 6)
def ftn1_root_staged : N1.Staged 6
    (N1.Pair FTN_Synthesis.CompassPinch_U0
      (N1.Pair
        ((P : Type 0) -> FTN_Synthesis.Not (FTN_Synthesis.Not (N1.Sum P (FTN_Synthesis.Not P))))
        FTN_Synthesis.RussianDollStack_U4)) :=
  N1.Staged.reflect (N1.NatLe.step 5 5 (N1.NatLe.refl 5)) FTN_Synthesis.ftn_theorem_staged

def ftn1_root : N1.Pair FTN_Synthesis.CompassPinch_U0
    (N1.Pair
      ((P : Type 0) -> FTN_Synthesis.Not (FTN_Synthesis.Not (N1.Sum P (FTN_Synthesis.Not P))))
      FTN_Synthesis.RussianDollStack_U4) :=
  N1.Staged.proof ftn1_root_staged

-- [PROVED | CertReflected] hq_compass from FTN_V2_HQ_Spine.ftn2_compass_sos (Stage 5 -> Stage 6)
def hq_compass_staged : N1.Staged 6 (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_compass_sos_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_compass_sos_staged.proof))

def hq_compass : N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_compass_sos_staged.prop :=
  N1.Staged.proof hq_compass_staged

-- [PROVED | CertReflected] hq_s4 from FTN_V2_HQ_Spine.ftn2_s4_refolds (Stage 5 -> Stage 6)
def hq_s4_staged : N1.Staged 6 (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_s4_refolds_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_s4_refolds_staged.proof))

def hq_s4 : N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_s4_refolds_staged.prop :=
  N1.Staged.proof hq_s4_staged

-- [PROVED | CertReflected] hq_laver from FTN_V2_HQ_Spine.ftn2_laver_self_dist (Stage 5 -> Stage 6)
def hq_laver_staged : N1.Staged 6 (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_laver_self_dist_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_laver_self_dist_staged.proof))

def hq_laver : N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_laver_self_dist_staged.prop :=
  N1.Staged.proof hq_laver_staged

-- [PROVED | CertReflected] hq_hopf from FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber (Stage 5 -> Stage 6)
def hq_hopf_staged : N1.Staged 6 (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber_staged.proof))

def hq_hopf : N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber_staged.prop :=
  N1.Staged.proof hq_hopf_staged

-- [PROVED | CertReflected] hq_sink from FTN_V2_HQ_Spine.ftn2_lyap_sink_sos (Stage 5 -> Stage 6)
def hq_sink_staged : N1.Staged 6 (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_lyap_sink_sos_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_lyap_sink_sos_staged.proof))

def hq_sink : N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_lyap_sink_sos_staged.prop :=
  N1.Staged.proof hq_sink_staged

-- Stage-6 Unified Core Record (FTN1 `ftn_theorem` + 4D HQ Spine + `𝒩_U.{0}`):
def HQ_V2_Bundle : Type 0 :=
  N1.Pair (N1.PropLift.{0} FTN_Hurwitz_4D_Spine.k4_1plus3_prime_above_9_4_staged.prop)
      (N1.Pair (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_compass_sos_staged.prop)
        (N1.Pair (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_s4_refolds_staged.prop)
          (N1.Pair (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_laver_self_dist_staged.prop)
            (N1.Pair (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber_staged.prop)
              (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_lyap_sink_sos_staged.prop)))))

-- [PROVED | CertMLTT | U(2)] ftn_v2_stage6_core
def ftn_v2_stage6_core :
    N1.Pair (N1.PropWitness.{_, 0} FTN_Synthesis.ftn_theorem)
        (N1.Pair FTN_V2_NTheory_Core.HQ_V2_Bundle FTN_V2_NTheory_Core._u240_u157_u146_u169.{1}) :=
  ⟨@N1.PropWitness.witness.{_, 0} _ FTN_Synthesis.ftn_theorem,
    ⟨⟨N1.PropLift.mk FTN_Hurwitz_4D_Spine.k4_1plus3_prime_above_9_4_staged.proof,
        ⟨N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_compass_sos_staged.proof,
          ⟨N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_s4_refolds_staged.proof,
            ⟨N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_laver_self_dist_staged.proof,
              ⟨N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber_staged.proof,
                N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_lyap_sink_sos_staged.proof⟩⟩⟩⟩⟩,
      FTN_V2_NTheory_Core._u240_u157_u146_u169_U.{0}⟩⟩

def ftn_v2_stage6_core_staged := N1.atStage 6 ftn_v2_stage6_core

-- [PARADOX PROBE BLOCKED] 𝒩_girard_all_u : Type mismatch: inferred type is not convertible/subtype of expected type

-- [PARADOX PROBE BLOCKED] 𝒩_cannot_drop : Type mismatch: inferred type is not convertible/subtype of expected type

-- [LOB ARROW-OF-TIME GUARD BLOCKED] 𝒩_lob_stage6 : stage 6 cannot reflect stage 6 (requires s < t)

end FTN_V2_NTheory_Core

/-! ## Theory `FTN_V2_Synthesis` (Stage 7) -/

-- --- STAGE 7: Culminating Synthesis (`ftn_v2_theorem`) ---
namespace FTN_V2_Synthesis

-- [PROVED | CertReflected] ref_stage6 from FTN_V2_NTheory_Core.ftn_v2_stage6_core (Stage 6 -> Stage 7)
def ref_stage6_staged : N1.Staged 7
    (N1.Pair (N1.PropWitness.{_, 0} FTN_Synthesis.ftn_theorem)
      (N1.Pair FTN_V2_NTheory_Core.HQ_V2_Bundle FTN_V2_NTheory_Core._u240_u157_u146_u169.{1})) :=
  N1.Staged.reflect (N1.NatLe.refl 7) FTN_V2_NTheory_Core.ftn_v2_stage6_core_staged

def ref_stage6 : N1.Pair (N1.PropWitness.{_, 0} FTN_Synthesis.ftn_theorem)
    (N1.Pair FTN_V2_NTheory_Core.HQ_V2_Bundle FTN_V2_NTheory_Core._u240_u157_u146_u169.{1}) :=
  N1.Staged.proof ref_stage6_staged

-- [PROVED | CertMLTT | U(0)] ftn_v2_consistent
def ftn_v2_consistent :
    FTN_V2_NTheory_Core.Not.{0}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164 FTN_V2_NTheory_Core._u240_u157_u146_u1690) :=
  fun m => (N1.fst m) N1.Unit.tt

def ftn_v2_consistent_staged := N1.atStage 7 ftn_v2_consistent

-- [PROVED | CertMLTT | U(0)] ftn_v2_explosion
def ftn_v2_explosion :
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690
        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164 :=
  ⟨fun e =>
      N1.empty_elim
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
            FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164) e,
    ⟨fun e =>
        N1.empty_elim
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
              FTN_V2_NTheory_Core._u240_u157_u146_u1690) e,
      fun e r =>
        N1.empty_elim
            (N1.Eq N1.Empty
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{0}
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                ((fun
                    (e1 : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u1690) => N1.empty_elim
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164) e1) e) r)
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{0}
                FTN_V2_NTheory_Core._u240_u157_u146_u1690 e
                ((fun
                    (e1 : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164) => N1.empty_elim
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u1690) e1) r))) e⟩⟩

def ftn_v2_explosion_staged := N1.atStage 7 ftn_v2_explosion

-- [PROVED | CertMLTT | U(0)] ftn_v2_theorem
def ftn_v2_theorem :
    N1.Pair (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core.ftn_v2_stage6_core)
        (N1.Pair
          (FTN_V2_NTheory_Core.Not.{0}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
              FTN_V2_NTheory_Core._u240_u157_u146_u1690))
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
            FTN_V2_NTheory_Core._u240_u157_u146_u1690 FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
        :=
  ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_NTheory_Core.ftn_v2_stage6_core,
    ⟨FTN_V2_Synthesis.ftn_v2_consistent, FTN_V2_Synthesis.ftn_v2_explosion⟩⟩

def ftn_v2_theorem_staged := N1.atStage 7 ftn_v2_theorem

-- [PARADOX PROBE BLOCKED] ftn_v2_girard_blocked : Type mismatch: inferred type is not convertible/subtype of expected type

-- [LOB ARROW-OF-TIME GUARD BLOCKED] ftn_v2_lob_blocked : stage 7 cannot reflect stage 7 (requires s < t)

end FTN_V2_Synthesis

/-! ## Theory `FTN_V2_Four_Pillars` (Stage 8) -/

namespace FTN_V2_Four_Pillars

-- [PROVED | CertReflected] irreducible from FTN_V2_NTheory_Core.𝒩_generators_irreducible (Stage 6 -> Stage 8)
def irreducible_staged : N1.Staged 8
    (N1.Pair
      (FTN_V2_NTheory_Core.Not.{0}
        (FTN_V2_NTheory_Core.IsEmptyObj.{0} FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
      (N1.Pair
        (FTN_V2_NTheory_Core.Not.{0}
          (FTN_V2_NTheory_Core.IsPosOnly.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690))
        (N1.Pair
          (FTN_V2_NTheory_Core.Not.{0}
            (FTN_V2_NTheory_Core.IsSubSing.{0}
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
          (N1.Pair
            (N1.Pair
              (FTN_V2_NTheory_Core.Not.{0}
                (N1.Eq (N1.Sum N1.Unit N1.Unit)
                  ((N1.fst FTN_V2_NTheory_Core._u240_u157_u146_u169swap2)
                    (@N1.Sum.inl
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))
                  (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
              (N1.Eq (N1.Sum N1.Unit N1.Unit)
                ((N1.fst
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u136_u152.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                      FTN_V2_NTheory_Core._u240_u157_u146_u169swap2
                      FTN_V2_NTheory_Core._u240_u157_u146_u169swap2))
                  (@N1.Sum.inl
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))
                (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
            (N1.Pair
              (FTN_V2_NTheory_Core.Not.{1}
                (FTN_V2_NTheory_Core.IsSubSing.{1}
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{0}
                    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
              ((s : Nat) -> N1.Pair
                (FTN_V2_NTheory_Core.Not.{0}
                  (FTN_V2_NTheory_Core.IsEmptyObj.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s
                      (Nat.succ s) FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
                (FTN_V2_NTheory_Core.Not.{0}
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s
                      (Nat.succ s) FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s s
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))))))))) :=
  N1.Staged.reflect
      (N1.NatLe.step 7 7 (N1.NatLe.refl 7))
      FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible_staged

def irreducible : N1.Pair
    (FTN_V2_NTheory_Core.Not.{0}
      (FTN_V2_NTheory_Core.IsEmptyObj.{0} FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
    (N1.Pair
      (FTN_V2_NTheory_Core.Not.{0}
        (FTN_V2_NTheory_Core.IsPosOnly.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690))
      (N1.Pair
        (FTN_V2_NTheory_Core.Not.{0}
          (FTN_V2_NTheory_Core.IsSubSing.{0}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
        (N1.Pair
          (N1.Pair
            (FTN_V2_NTheory_Core.Not.{0}
              (N1.Eq (N1.Sum N1.Unit N1.Unit)
                ((N1.fst FTN_V2_NTheory_Core._u240_u157_u146_u169swap2)
                  (@N1.Sum.inl
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))
                (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
            (N1.Eq (N1.Sum N1.Unit N1.Unit)
              ((N1.fst
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u136_u152.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                    FTN_V2_NTheory_Core._u240_u157_u146_u169swap2
                    FTN_V2_NTheory_Core._u240_u157_u146_u169swap2))
                (@N1.Sum.inl
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))
              (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
          (N1.Pair
            (FTN_V2_NTheory_Core.Not.{1}
              (FTN_V2_NTheory_Core.IsSubSing.{1}
                (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{0}
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
            ((s : Nat) -> N1.Pair
              (FTN_V2_NTheory_Core.Not.{0}
                (FTN_V2_NTheory_Core.IsEmptyObj.{0}
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s
                    (Nat.succ s) FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
              (FTN_V2_NTheory_Core.Not.{0}
                (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s
                    (Nat.succ s) FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s s
                    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))))))) :=
  N1.Staged.proof irreducible_staged

-- [PROVED | CertReflected] closure from FTN_V2_Synthesis.ftn_v2_theorem (Stage 7 -> Stage 8)
def closure_staged : N1.Staged 8
    (N1.Pair (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core.ftn_v2_stage6_core)
      (N1.Pair
        (FTN_V2_NTheory_Core.Not.{0}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
            FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164 FTN_V2_NTheory_Core._u240_u157_u146_u1690))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))) :=
  N1.Staged.reflect (N1.NatLe.refl 8) FTN_V2_Synthesis.ftn_v2_theorem_staged

def closure : N1.Pair (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core.ftn_v2_stage6_core)
    (N1.Pair
      (FTN_V2_NTheory_Core.Not.{0}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164 FTN_V2_NTheory_Core._u240_u157_u146_u1690))
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690
        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) :=
  N1.Staged.proof closure_staged

-- [PROVED | CertReflected] elevator from FTN_V2_NTheory_Core.𝒩↑_commutes_dual (Stage 6 -> Stage 8)
def elevator_staged.{nu_u} : N1.Staged 8
    ((X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) -> N1.Pair
      (N1.Eq (Type (max 1 (nu_u + 1)))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{max 1 (nu_u + 1)}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u} X))))
      (N1.Eq (Type (max 1 (nu_u + 1)))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{max 1 (nu_u + 1)}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u} X))))) :=
  N1.Staged.reflect
      (N1.NatLe.step 7 7 (N1.NatLe.refl 7))
      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145_commutes_dual_staged.{nu_u}

def elevator.{nu_u} : (X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) -> N1.Pair
    (N1.Eq (Type (max 1 (nu_u + 1)))
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u} X))))
    (N1.Eq (Type (max 1 (nu_u + 1)))
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u} X)))) :=
  N1.Staged.proof elevator_staged.{nu_u}

-- [PROVED | CertReflected] pi01 from FTN_V2_NTheory_Core.unrefutable_u0_proves_pi01 (Stage 6 -> Stage 8)
def pi01_staged.{nu_u} : N1.Staged 8
    ((check : Nat -> N1.Bool) -> (Prov0_Neg : Type nu_u) ->
      (N1.Sig Nat (fun (n : Nat) => N1.Eq N1.Bool (check n) N1.Bool.bfalse) -> Prov0_Neg) ->
      FTN_V2_NTheory_Core.Not.{nu_u} Prov0_Neg -> (n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue) :=
  N1.Staged.reflect
      (N1.NatLe.step 7 7 (N1.NatLe.refl 7)) FTN_V2_NTheory_Core.unrefutable_u0_proves_pi01_staged.{nu_u}

def pi01.{nu_u} : (check : Nat -> N1.Bool) -> (Prov0_Neg : Type nu_u) ->
    (N1.Sig Nat (fun (n : Nat) => N1.Eq N1.Bool (check n) N1.Bool.bfalse) -> Prov0_Neg) ->
    FTN_V2_NTheory_Core.Not.{nu_u} Prov0_Neg -> (n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue :=
  N1.Staged.proof pi01_staged.{nu_u}

-- [PROVED | CertMLTT | U(0)] scaffold_witnesses
def scaffold_witnesses :
    N1.Pair (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible)
        (N1.Pair (N1.PropWitness.{_, 0} FTN_V2_Synthesis.ftn_v2_theorem)
          (N1.Pair
            (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145_commutes_dual)
            (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core.unrefutable_u0_proves_pi01))) :=
  ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible,
    ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_Synthesis.ftn_v2_theorem,
      ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145_commutes_dual,
        @N1.PropWitness.witness.{_, 0} _ FTN_V2_NTheory_Core.unrefutable_u0_proves_pi01⟩⟩⟩

def scaffold_witnesses_staged := N1.atStage 8 scaffold_witnesses
-- The positive and negative carriers of the scaffold elevator both carry a universe tag.
def Polar.{nu_u} : Type (max 1 (nu_u + 1)) :=
  N1.Sig (Type nu_u) (fun (P : Type nu_u) => N1.Sig (Type nu_u) (fun (N : Type nu_u) => P -> N -> N1.Empty))

def Lift.{nu_u} : FTN_V2_Four_Pillars.Polar.{nu_u} -> FTN_V2_Four_Pillars.Polar.{max 1 (nu_u + 1)} :=
  fun X =>
    ⟨N1.Pair (Type nu_u) (N1.fst X),
      ⟨N1.Pair (Type nu_u) (N1.fst (N1.snd X)),
        fun p r => (N1.snd (N1.snd X)) (N1.snd p) (N1.snd r)⟩⟩

-- [PROVED | CertMLTT | U(u + 1)] downward_refutation_collapse
def downward_refutation_collapse.{nu_u} :
    (X : FTN_V2_Four_Pillars.Polar.{nu_u}) ->
    FTN_V2_Four_Pillars.Not.{max 1 (nu_u + 1)} (N1.fst (N1.snd (FTN_V2_Four_Pillars.Lift.{nu_u} X))) ->
    FTN_V2_Four_Pillars.Not.{nu_u} (N1.fst (N1.snd X)) :=
  fun X deny r =>
    deny (@N1.Sig.mk (Type nu_u) (fun (_ : Type nu_u) => N1.fst (N1.snd X)) (N1.fst X) r)

def downward_refutation_collapse_staged.{nu_u} := N1.atStage 8 downward_refutation_collapse.{nu_u}

-- [PROVED | CertMLTT | U(u)] downward_pi01_collapse
def downward_pi01_collapse.{nu_u} :
    (b : N1.Bool) ->
    FTN_V2_Four_Pillars.Not.{nu_u}
        (FTN_V2_Four_Pillars.Not.{nu_u} (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool b N1.Bool.btrue))) ->
    N1.Eq N1.Bool b N1.Bool.btrue :=
  fun b nn_eq =>
    (N1.bool_ind
          (fun (x : N1.Bool) => FTN_V2_Four_Pillars.Not.{nu_u}
            (FTN_V2_Four_Pillars.Not.{nu_u} (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool x N1.Bool.btrue))) -> N1.Eq
            N1.Bool x N1.Bool.btrue) b
          (fun
            (_ : FTN_V2_Four_Pillars.Not.{nu_u}
              (FTN_V2_Four_Pillars.Not.{nu_u}
                (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool N1.Bool.btrue N1.Bool.btrue)))) => @N1.Eq.refl N1.Bool
            N1.Bool.btrue)
          (fun
            (nn_ft : FTN_V2_Four_Pillars.Not.{nu_u}
              (FTN_V2_Four_Pillars.Not.{nu_u}
                (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue)))) => N1.empty_elim
            (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue)
            (nn_ft
              (fun
                (h : @N1.ULift.{0, nu_u} (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue)) => N1.eq_ind N1.Bool
                N1.Bool.bfalse
                (fun (y : N1.Bool) (_ : N1.Eq N1.Bool N1.Bool.bfalse y) => N1.bool_ind
                  (fun (_ : N1.Bool) => Type 0) y N1.Empty N1.Unit) N1.Unit.tt N1.Bool.btrue
                (N1.ULift.rec (motive := fun _ => _) (fun value => value) h))))) nn_eq

def downward_pi01_collapse_staged.{nu_u} := N1.atStage 8 downward_pi01_collapse.{nu_u}

def bnot_sym : N1.Bool -> N1.Bool :=
  fun b => N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) b N1.Bool.bfalse N1.Bool.btrue

-- [PROVED | CertMLTT | U(0)] bnot_sym_no_fix
def bnot_sym_no_fix : (b : N1.Bool) -> N1.Eq N1.Bool b (FTN_V2_Four_Pillars.bnot_sym b) -> N1.Empty :=
  fun b h =>
    (N1.bool_ind (fun (x : N1.Bool) => N1.Eq N1.Bool x (FTN_V2_Four_Pillars.bnot_sym x) -> N1.Empty) b
          (fun
            (ht : N1.Eq N1.Bool N1.Bool.btrue (FTN_V2_Four_Pillars.bnot_sym N1.Bool.btrue)) => N1.eq_ind
            N1.Bool N1.Bool.btrue
            (fun (y : N1.Bool) (_ : N1.Eq N1.Bool N1.Bool.btrue y) => N1.bool_ind
              (fun (_ : N1.Bool) => Type 0) y N1.Unit N1.Empty) N1.Unit.tt N1.Bool.bfalse ht)
          (fun
            (hf : N1.Eq N1.Bool N1.Bool.bfalse (FTN_V2_Four_Pillars.bnot_sym N1.Bool.bfalse)) => N1.eq_ind
            N1.Bool N1.Bool.bfalse
            (fun (y : N1.Bool) (_ : N1.Eq N1.Bool N1.Bool.bfalse y) => N1.bool_ind
              (fun (_ : N1.Bool) => Type 0) y N1.Empty N1.Unit) N1.Unit.tt N1.Bool.btrue hf)) h

def bnot_sym_no_fix_staged := N1.atStage 8 bnot_sym_no_fix

-- [PROVED | CertMLTT | U(u + 1)] asymmetry_cantor_escape
def asymmetry_cantor_escape.{nu_u} :
    (A : Type nu_u) ->
    (f : A -> A -> N1.Bool) ->
    FTN_V2_Four_Pillars.Not.{nu_u}
        ((g : A -> N1.Bool) -> N1.Sig A (fun (a : A) => (x : A) -> N1.Eq N1.Bool (f a x) (g x))) :=
  fun A f surj =>
    let diag : (A -> N1.Bool) := ((fun (x : A) => FTN_V2_Four_Pillars.bnot_sym (f x x)));
    let hit := (surj diag);
    let a := (N1.fst hit);
    FTN_V2_Four_Pillars.bnot_sym_no_fix (f a a) ((N1.snd hit) a)

def asymmetry_cantor_escape_staged.{nu_u} := N1.atStage 8 asymmetry_cantor_escape.{nu_u}

def Truth.{nu_u} : FTN_V2_Four_Pillars.Polar.{nu_u} :=
  ⟨@N1.ULift.{0, nu_u} N1.Unit,
    ⟨@N1.ULift.{0, nu_u} N1.Empty,
      fun (_ : @N1.ULift.{0, nu_u} N1.Unit) e =>
        N1.ULift.rec (motive := fun _ => _) (fun value => value) e⟩⟩

def ZeroObj.{nu_u} : FTN_V2_Four_Pillars.Polar.{nu_u} :=
  ⟨@N1.ULift.{0, nu_u} N1.Empty,
    ⟨@N1.ULift.{0, nu_u} N1.Unit,
      fun e (_ : @N1.ULift.{0, nu_u} N1.Unit) =>
        N1.ULift.rec (motive := fun _ => _) (fun value => value) e⟩⟩

def Morphism.{nu_u} : FTN_V2_Four_Pillars.Polar.{nu_u} -> FTN_V2_Four_Pillars.Polar.{nu_u} -> Type nu_u :=
  fun X Y =>
    N1.Sig (N1.fst X -> N1.fst Y)
        (fun (f : N1.fst X -> N1.fst Y) => N1.Sig (N1.fst (N1.snd Y) -> N1.fst (N1.snd X))
          (fun (b : N1.fst (N1.snd Y) -> N1.fst (N1.snd X)) => (p : N1.fst X) ->
            (r : N1.fst (N1.snd Y)) -> N1.Eq N1.Empty ((N1.snd (N1.snd Y)) (f p) r)
            ((N1.snd (N1.snd X)) p (b r))))

def Closure.{nu_u} : Type nu_u :=
  N1.Pair
      (FTN_V2_Four_Pillars.Not.{nu_u}
        (FTN_V2_Four_Pillars.Morphism.{nu_u} FTN_V2_Four_Pillars.Truth.{nu_u}
          FTN_V2_Four_Pillars.ZeroObj.{nu_u}))
      (FTN_V2_Four_Pillars.Morphism.{nu_u} FTN_V2_Four_Pillars.ZeroObj.{nu_u} FTN_V2_Four_Pillars.Truth.{nu_u})

-- [PROVED | CertMLTT | U(u)] all_universe_closure
def all_universe_closure.{nu_u} : FTN_V2_Four_Pillars.Closure.{nu_u} :=
  ⟨fun m =>
      N1.ULift.rec (motive := fun _ => _) (fun value => value) ((N1.fst m) (N1.ULift.up N1.Unit.tt)),
    ⟨fun e =>
        N1.empty_elim (N1.fst FTN_V2_Four_Pillars.Truth.{nu_u})
            (N1.ULift.rec (motive := fun _ => _) (fun value => value) e),
      ⟨fun e =>
          N1.empty_elim (N1.fst (N1.snd FTN_V2_Four_Pillars.ZeroObj.{nu_u}))
              (N1.ULift.rec (motive := fun _ => _) (fun value => value) e),
        fun e r =>
          N1.empty_elim
              (N1.Eq N1.Empty
                ((N1.snd (N1.snd FTN_V2_Four_Pillars.Truth.{nu_u}))
                  ((fun (e1 : N1.fst FTN_V2_Four_Pillars.ZeroObj.{nu_u}) => N1.empty_elim
                      (N1.fst FTN_V2_Four_Pillars.Truth.{nu_u})
                      (N1.ULift.rec (motive := fun _ => _) (fun value => value) e1)) e) r)
                ((N1.snd (N1.snd FTN_V2_Four_Pillars.ZeroObj.{nu_u})) e
                  ((fun (e1 : N1.fst (N1.snd FTN_V2_Four_Pillars.Truth.{nu_u})) => N1.empty_elim
                      (N1.fst (N1.snd FTN_V2_Four_Pillars.ZeroObj.{nu_u}))
                      (N1.ULift.rec (motive := fun _ => _) (fun value => value) e1)) r)))
              (N1.ULift.rec (motive := fun _ => _) (fun value => value) e)⟩⟩⟩

def all_universe_closure_staged.{nu_u} := N1.atStage 8 all_universe_closure.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] zero_ne_truth
def zero_ne_truth.{nu_u} :
    N1.Eq FTN_V2_Four_Pillars.Polar.{nu_u} FTN_V2_Four_Pillars.ZeroObj.{nu_u} FTN_V2_Four_Pillars.Truth.{nu_u}
        ->
    N1.Empty :=
  fun h =>
    (N1.eq_ind FTN_V2_Four_Pillars.Polar.{nu_u} FTN_V2_Four_Pillars.ZeroObj.{nu_u}
          (fun (X : FTN_V2_Four_Pillars.Polar.{nu_u})
            (_ : N1.Eq FTN_V2_Four_Pillars.Polar.{nu_u} FTN_V2_Four_Pillars.ZeroObj.{nu_u} X) => N1.fst X ->
            N1.Empty)
          (fun (e : N1.fst FTN_V2_Four_Pillars.ZeroObj.{nu_u}) => N1.ULift.rec (motive := fun _ => _)
            (fun value => value) e) FTN_V2_Four_Pillars.Truth.{nu_u} h) (N1.ULift.up N1.Unit.tt)

def zero_ne_truth_staged.{nu_u} := N1.atStage 8 zero_ne_truth.{nu_u}

def LiftMap.{nu_u} : Type (max 1 (nu_u + 1)) :=
  (X : FTN_V2_Four_Pillars.Polar.{nu_u}) -> N1.Pair (N1.fst X -> N1.fst (FTN_V2_Four_Pillars.Lift.{nu_u} X))
      (N1.fst (N1.snd X) -> N1.fst (N1.snd (FTN_V2_Four_Pillars.Lift.{nu_u} X)))

-- [PROVED | CertMLTT | U(u + 1)] lift_witnesses
def lift_witnesses.{nu_u} : FTN_V2_Four_Pillars.LiftMap.{nu_u} :=
  fun X => ⟨fun p => ⟨N1.fst X, p⟩, fun r => ⟨N1.fst X, r⟩⟩

def lift_witnesses_staged.{nu_u} := N1.atStage 8 lift_witnesses.{nu_u}

def Collapse.{nu_u} : Type (max 1 (nu_u + 1)) :=
  @N1.ULift.{nu_u, max 1 (nu_u + 1)}
      ((check : Nat -> N1.Bool) -> FTN_V2_Four_Pillars.Not.{nu_u}
        (FTN_V2_Four_Pillars.Not.{nu_u}
          (@N1.ULift.{0, nu_u} ((n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue))) ->
        (n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue)

-- [PROVED | CertMLTT | U(u + 1)] pi01_collapse
def pi01_collapse.{nu_u} : FTN_V2_Four_Pillars.Collapse.{nu_u} :=
  N1.ULift.up (fun check h n =>
    FTN_V2_Four_Pillars.downward_pi01_collapse.{nu_u} (check n)
        (fun
          (deny : FTN_V2_Four_Pillars.Not.{nu_u} (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool (check n) N1.Bool.btrue)))
          => h
          (fun (all : @N1.ULift.{0, nu_u} ((n1 : Nat) -> N1.Eq N1.Bool (check n1) N1.Bool.btrue)) => deny
            (N1.ULift.up ((N1.ULift.rec (motive := fun _ => _) (fun value => value) all) n)))))

def pi01_collapse_staged.{nu_u} := N1.atStage 8 pi01_collapse.{nu_u}

-- [PROVED | CertMLTT | U(0)] strict_stage_irreflexive
def strict_stage_irreflexive : (s : Nat) -> FTN_V2_Four_Pillars.LT s s -> N1.Empty :=
  fun s =>
    N1.nat_ind (fun (n : Nat) => FTN_V2_Four_Pillars.LT n n -> N1.Empty) s (FTN_V2_Four_Pillars.lt_zero 0)
        (fun (n : Nat) (ih : (fun (n1 : Nat) => FTN_V2_Four_Pillars.LT n1 n1 -> N1.Empty) n)
          (h : FTN_V2_Four_Pillars.LT (Nat.succ n) (Nat.succ n)) => ih (FTN_V2_Four_Pillars.lt_unshift n n h))

def strict_stage_irreflexive_staged := N1.atStage 8 strict_stage_irreflexive

def Irreducibility : Type 0 :=
  N1.Pair (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible)
      (N1.Pair ((s : Nat) -> FTN_V2_Four_Pillars.LT s s -> N1.Empty)
        ((p : Nat) -> FTN_V2_Four_Pillars.IsPrime p -> N1.Pair
          (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E p 0))
          (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E p FTN_V2_Four_Pillars.one_nat))))

-- [PROVED | CertMLTT | U(0)] Irreducibility_witness
def Irreducibility_witness : FTN_V2_Four_Pillars.Irreducibility :=
  ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible,
    ⟨FTN_V2_Four_Pillars.strict_stage_irreflexive, FTN_V2_Four_Pillars.prime_non_degeneracy⟩⟩

def Irreducibility_witness_staged := N1.atStage 8 Irreducibility_witness

def Decomposition.{nu_u} : Type (max 1 (nu_u + 1)) :=
  N1.Pair FTN_V2_Four_Pillars.PrimeArithmetic
      (N1.Pair FTN_V2_Four_Pillars.PolynomialReflection
        (N1.Pair (N1.PropWitness.{_, 0} FTN_V2_Synthesis.ftn_v2_theorem)
          (N1.Pair
            (N1.Eq FTN_V2_Four_Pillars.Polar.{nu_u} FTN_V2_Four_Pillars.ZeroObj.{nu_u}
              FTN_V2_Four_Pillars.Truth.{nu_u} -> N1.Empty) FTN_V2_Four_Pillars.Closure.{nu_u})))

-- [PROVED | CertMLTT | U(u + 1)] Decomposition_witness
def Decomposition_witness.{nu_u} : FTN_V2_Four_Pillars.Decomposition.{nu_u} :=
  ⟨FTN_V2_Four_Pillars.PrimeArithmetic_witness,
    ⟨FTN_V2_Four_Pillars.PolynomialReflection_witness,
      ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_Synthesis.ftn_v2_theorem,
        ⟨FTN_V2_Four_Pillars.zero_ne_truth.{nu_u}, FTN_V2_Four_Pillars.all_universe_closure.{nu_u}⟩⟩⟩⟩

def Decomposition_witness_staged.{nu_u} := N1.atStage 8 Decomposition_witness.{nu_u}

def PhaseDichotomy : Type 1 :=
  N1.Pair ((n : Nat) -> FTN_V2_Four_Pillars.Not.{0} (N1.Eq Nat (Nat.succ n) n))
      (N1.Pair
        ((c : Nat) -> (a : Nat) -> (b : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add c a)
          (FTN_V2_Four_Pillars.add c b) -> FTN_V2_Four_Pillars.E a b)
        (N1.Pair (FTN_V2_Four_Pillars.Iso.{0} (N1.Sum N1.Unit Nat) Nat)
          (FTN_V2_Four_Pillars.Not.{1}
            ((X : Type 0) -> FTN_V2_Four_Pillars.Not.{0} (FTN_V2_Four_Pillars.Iso.{0} (N1.Sum N1.Unit X) X)))))

-- [PROVED | CertMLTT | U(1)] PhaseDichotomy_witness
def PhaseDichotomy_witness : FTN_V2_Four_Pillars.PhaseDichotomy :=
  ⟨FTN_V2_Four_Pillars.finite_no_self_succ,
    ⟨FTN_V2_Four_Pillars.add_cancel_l,
      ⟨FTN_V2_Four_Pillars.hilbert_hotel_iso, FTN_V2_Four_Pillars.disprove_cardinal_cancellation⟩⟩⟩

def PhaseDichotomy_witness_staged := N1.atStage 8 PhaseDichotomy_witness

def VerticalFrontier.{nu_u} : Type (max 1 (nu_u + 1)) :=
  N1.Pair FTN_V2_Four_Pillars.LiftMap.{nu_u}
      (N1.Pair FTN_V2_Four_Pillars.Collapse.{nu_u}
        (N1.Pair
          ((X : FTN_V2_Four_Pillars.Polar.{nu_u}) -> FTN_V2_Four_Pillars.Not.{max 1 (nu_u + 1)}
            (N1.fst (N1.snd (FTN_V2_Four_Pillars.Lift.{nu_u} X))) -> FTN_V2_Four_Pillars.Not.{nu_u}
            (N1.fst (N1.snd X)))
          (N1.Pair
            ((A : Type nu_u) -> (f : A -> A -> N1.Bool) -> FTN_V2_Four_Pillars.Not.{nu_u}
              ((g : A -> N1.Bool) -> N1.Sig A (fun (a : A) => (x : A) -> N1.Eq N1.Bool (f a x) (g x))))
            ((s : Nat) -> FTN_V2_Four_Pillars.LT s s -> N1.Empty))))

-- [PROVED | CertMLTT | U(u + 1)] VerticalFrontier_witness
def VerticalFrontier_witness.{nu_u} : FTN_V2_Four_Pillars.VerticalFrontier.{nu_u} :=
  ⟨FTN_V2_Four_Pillars.lift_witnesses.{nu_u},
    ⟨FTN_V2_Four_Pillars.pi01_collapse.{nu_u},
      ⟨FTN_V2_Four_Pillars.downward_refutation_collapse.{nu_u},
        ⟨FTN_V2_Four_Pillars.asymmetry_cantor_escape.{nu_u},
          FTN_V2_Four_Pillars.strict_stage_irreflexive⟩⟩⟩⟩

def VerticalFrontier_witness_staged.{nu_u} := N1.atStage 8 VerticalFrontier_witness.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] ftn_v2_4pillar_theorem
def ftn_v2_4pillar_theorem.{nu_u} :
    N1.Pair FTN_V2_Four_Pillars.Irreducibility
        (N1.Pair FTN_V2_Four_Pillars.Decomposition.{nu_u}
          (N1.Pair FTN_V2_Four_Pillars.PhaseDichotomy FTN_V2_Four_Pillars.VerticalFrontier.{nu_u})) :=
  ⟨FTN_V2_Four_Pillars.Irreducibility_witness,
    ⟨FTN_V2_Four_Pillars.Decomposition_witness.{nu_u},
      ⟨FTN_V2_Four_Pillars.PhaseDichotomy_witness,
        FTN_V2_Four_Pillars.VerticalFrontier_witness.{nu_u}⟩⟩⟩

def ftn_v2_4pillar_theorem_staged.{nu_u} := N1.atStage 8 ftn_v2_4pillar_theorem.{nu_u}

-- [PARADOX PROBE BLOCKED] girard_frontier : Type mismatch: inferred type is not convertible/subtype of expected type

-- [PARADOX PROBE BLOCKED] cantor_diagonal_fixed : Type mismatch: refl requires convertible lhs and rhs

-- [LOB ARROW-OF-TIME GUARD BLOCKED] strict_stage_frontier : stage 8 cannot reflect stage 8 (requires s < t)

end FTN_V2_Four_Pillars

end

namespace FTN.Motion
noncomputable section
open FTN_NTheory_Ceiling
open FTN_V2_NTheory_Core (StageLT StageAdd)
universe i j

open FTN_V2_Four_Pillars

def laterPillars (t : Nat) (gap : StageLT 8 t) :=
  testify gap ftn_v2_4pillar_theorem_staged.{i}

theorem recoverPillars (t : Nat) (gap : StageLT 8 t) :
    Eq (N1.Staged.proof (N1.snd (laterPillars.{i} t gap))) ftn_v2_4pillar_theorem.{i} :=
  Eq.refl _

end
end FTN.Motion

/-! ## Axiom Audit (`#print axioms` -- Literal Zero Axioms) -/
#print axioms FTN_V2_NTheory_Core.ftn1_root
#print axioms FTN_V2_NTheory_Core.hq_compass
#print axioms FTN_V2_NTheory_Core.hq_s4
#print axioms FTN_V2_NTheory_Core.hq_laver
#print axioms FTN_V2_NTheory_Core.hq_hopf
#print axioms FTN_V2_NTheory_Core.hq_sink
#print axioms FTN_V2_NTheory_Core.ftn_v2_stage6_core
#print axioms FTN_V2_Synthesis.ref_stage6
#print axioms FTN_V2_Synthesis.ftn_v2_consistent
#print axioms FTN_V2_Synthesis.ftn_v2_explosion
#print axioms FTN_V2_Synthesis.ftn_v2_theorem
#print axioms FTN_V2_Four_Pillars.irreducible
#print axioms FTN_V2_Four_Pillars.closure
#print axioms FTN_V2_Four_Pillars.elevator
#print axioms FTN_V2_Four_Pillars.pi01
#print axioms FTN_V2_Four_Pillars.scaffold_witnesses
#print axioms FTN_V2_Four_Pillars.downward_refutation_collapse
#print axioms FTN_V2_Four_Pillars.downward_pi01_collapse
#print axioms FTN_V2_Four_Pillars.bnot_sym_no_fix
#print axioms FTN_V2_Four_Pillars.asymmetry_cantor_escape
#print axioms FTN_V2_Four_Pillars.all_universe_closure
#print axioms FTN_V2_Four_Pillars.zero_ne_truth
#print axioms FTN_V2_Four_Pillars.lift_witnesses
#print axioms FTN_V2_Four_Pillars.pi01_collapse
#print axioms FTN_V2_Four_Pillars.strict_stage_irreflexive
#print axioms FTN_V2_Four_Pillars.Irreducibility_witness
#print axioms FTN_V2_Four_Pillars.Decomposition_witness
#print axioms FTN_V2_Four_Pillars.PhaseDichotomy_witness
#print axioms FTN_V2_Four_Pillars.VerticalFrontier_witness
#print axioms FTN_V2_Four_Pillars.ftn_v2_4pillar_theorem

#print axioms FTN.Motion.recoverPillars

noncomputable section
namespace FTN
open FTN_V2_Four_Pillars

def foundation.{u} :
    N1.Pair Irreducibility
      (N1.Pair Decomposition.{u} (N1.Pair PhaseDichotomy VerticalFrontier.{u})) :=
  ftn_v2_4pillar_theorem.{u}

open FTN_Woodin_Continuum_CH Hilbert01

-- One construction works for every pattern, finite observation and list.
def hilbert01 (T : CohenCond -> N1.Bool) (O : TreeOracle T) :
    N1.Pair
      ((x : ZoomPath) -> N1.Pair (InClosedTree T (encode O x))
        ((n : Nat) -> N1.Eq N1.Bool (decode O (encode O x) n) (x n)))
      (N1.Pair
        ((x y : ZoomPath) -> (n : Nat) -> Agree n x y -> Agree n (encode O x) (encode O y))
        ((rows : Nat -> ZoomPath) -> N1.Pair (InClosedTree T (missing O rows))
          ((n : Nat) -> FTN_Omega_Maximality.Not
            (N1.Eq N1.Bool (decode O (missing O rows) n) (decode O (rows n) n))))) :=
  ⟨fun x => ⟨cantor_bendixson_in_tree T O x, recover O x⟩,
   ⟨encodePrefix O, fun rows =>
     ⟨cantor_bendixson_in_tree T O (zoom_diag (fun n => decode O (rows n))), differs O rows⟩⟩⟩

end FTN

#print axioms FTN.foundation
#print axioms FTN.hilbert01
