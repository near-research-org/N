prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Matrices
import ToN.Shimura
import ToN.Cohomology

/-!
# Theory of N (`ToN`) — Standard Library: `GaloisReps` (`ToN/GaloisReps.lean`)

Automorphic Galois Representations, Local-Global Compatibility, Selmer Groups,
Congruence Denominators, and Taylor–Wiles **Patching**:
  - `GaloisRep2`: 2D Galois representation `ρ : G → GL₂(ℚ)` (`Mat2`, multiplicative `ρ(gh) = ρ(g) ρ(h)`)
  - `LocalGlobalCompat`: `tr(ρ(Frob_p)) = a_p`, `det(ρ(Frob_p)) = p` + multiplicative determinant
    on products of Frobenii (`galois_det_mul`)!
  - `SelmerSystem`: Selmer group, congruence denominator bound `DenominatorLe`, and
    **Taylor–Wiles Patching** (`PatchedSystem`, `patching_bounds_denominator`)!
  - Registers all motion rules globally via `@[ton]`.
-/

namespace ToN

-- ============================================================================
-- 1. 2D Galois Representations (`ρ : G → Mat2`) & Local-Global Compatibility
-- ============================================================================

structure GaloisRep2 (G : Type) : Type where
  oneG : G
  mulG : G → G → G
  rho : G → Mat2
  rho_one : matEq (rho oneG) matId
  rho_mul : (g h : G) → matEq (rho (mulG g h)) (rho g * rho h)

rule matDet_congr {A B : Mat2} (h : matEq A B) : qEq (matDet A) (matDet B)

/-- Determinant of a 2D Galois representation is a 1D multiplicative character — ZERO proof body! -/
rule galois_det_mul {G : Type} (R : GaloisRep2 G) (g h : G) :
    qEq (matDet (R.rho (R.mulG g h))) (matDet (R.rho g) * matDet (R.rho h))

/-- Local-Global Compatibility attaching a Galois representation `ρ` to a Hecke eigenform:
    `tr(ρ(Frob_p)) = a_p` and `det(ρ(Frob_p)) = p`. -/
structure LocalGlobalCompat (G : Type) : Type where
  rep : GaloisRep2 G
  frob : N → G
  heckeEig : N → Q
  trace_eq_hecke : (p : N) → qEq (matTrace (rep.rho (frob p))) (heckeEig p)
  det_eq_prime : (p : N) → qEq (matDet (rep.rho (frob p))) (qOfN p)

rule local_global_trace {G : Type} (LG : LocalGlobalCompat G) (p : N) :
    qEq (matTrace (LG.rep.rho (LG.frob p))) (LG.heckeEig p)

rule local_global_det {G : Type} (LG : LocalGlobalCompat G) (p : N) :
    qEq (matDet (LG.rep.rho (LG.frob p))) (qOfN p)

-- ============================================================================
-- 2. Selmer Groups, Congruence Denominators & Taylor–Wiles Patching
-- ============================================================================

/-- Selmer & Taylor–Wiles Patching System (`grh-compact/src/New/Selmer` & `New/Patching`):
    a patched Hecke/Galois deformation module whose freeness controls the Selmer order
    and bounds the congruence denominator `DenominatorLe`! -/
structure PatchingSystem : Type 1 where
  Deformation : Type
  selmerOrder : Deformation → PosQ
  congruenceDenom : Deformation → PosQ
  IsPatchedFree : Deformation → Prop
  -- Taylor–Wiles `R = T` / patching inequality: freeness bounds congruence denominator by Selmer order!
  patching_bound : (d : Deformation) → IsPatchedFree d →
    posLe (congruenceDenom d) (selmerOrder d)

/-- Patched freeness directly bounds the congruence denominator (`DenominatorLe`) — ZERO proof body! -/
rule patching_bounds_denominator (P : PatchingSystem) (d : P.Deformation)
    (hFree : P.IsPatchedFree d) : P.congruenceDenom d ≤ P.selmerOrder d

end ToN
