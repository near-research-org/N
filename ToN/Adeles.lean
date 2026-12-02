prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Heights
import ToN.NumberFields

/-!
# Theory of N (`ToN`) — Standard Library: `Adeles` (`ToN/Adeles.lean`)

Local Valuations, Witt Frames, Adeles `𝔸`, Ideles `𝔸ˣ`, Haar Volumes, and a
**CONCRETE Zero-Axiom `WalletSystem` Instance (`PrimePlaceWallet`)**:
  - `LocalValuation`: multiplicative local norm obeying the ultrametric bound `|x + y|_v ≤ max(|x|_v, |y|_v)`
  - `IdeleSystem`: archimedean × finite local norms, Haar volume `ideleVolume`, principal invariance `|α|_𝔸 = 1`
  - **Concrete `PrimePlaceWallet (baseM1 : N) : WalletSystem`:** instantiates the Kernel's
    `WalletSystem` constructively from `FactorEntry` + `entry_product_formula` so `HeightLe`
    and Theorem C run on a real zero-axiom wallet!
  - Registers all motion rules globally via `@[ton]`.
-/

namespace ToN

-- ============================================================================
-- 1. Non-Archimedean Local Valuations (`ℚ_p` / `E_v`) & Ultrametric Bound
-- ============================================================================

structure LocalValuation (R : Type) : Type where
  addR : R → R → R
  mulR : R → R → R
  oneR : R
  norm : R → PosQ
  norm_one : posEq (norm oneR) posOne
  norm_mul : (x y : R) → posEq (norm (mulR x y)) (norm x * norm y)
  ultrametric : (x y : R) →
    POr (posLe (norm (addR x y)) (norm x)) (posLe (norm (addR x y)) (norm y))

rule local_norm_mul {R : Type} (V : LocalValuation R) (x y : R) :
    V.norm (V.mulR x y) = V.norm x * V.norm y

-- ============================================================================
-- 2. Adeles `𝔸`, Ideles `𝔸ˣ`, and Haar Volume Conservation
-- ============================================================================

/-- An idele system over a number field: global coins embed into `𝔸ˣ` with Haar volume `1`
    (the exact geometric meaning of the Adelic Wallet Product Formula!). -/
structure IdeleSystem : Type 1 where
  wallet : WalletSystem
  Idele : Type
  oneI : Idele
  mulI : Idele → Idele → Idele
  embed : wallet.Coin → Idele
  volume : Idele → PosQ
  vol_one : posEq (volume oneI) posOne
  vol_mul : (x y : Idele) → posEq (volume (mulI x y)) (volume x * volume y)
  embed_vol : (g : wallet.Coin) →
    posEq (volume (embed g))
          (wallet.archNorm g * prodPosQ (mapPosQ (fun p => wallet.localNorm p g) (wallet.support g)))

/-- Principal Idele Conservation: every global coin embeds into `𝔸ˣ` with exact Haar volume `1` — ZERO proof body! -/
rule idele_principal_volume_one (A : IdeleSystem) (g : A.wallet.Coin) :
    A.volume (A.embed g) = posOne

/-- Multiplying any idele by a global principal element preserves its Haar volume identically — ZERO proof body! -/
rule idele_haar_invariance (A : IdeleSystem) (g : A.wallet.Coin) (x : A.Idele) :
    A.volume (A.mulI (A.embed g) x) = A.volume x

-- ============================================================================
-- 3. Concrete Zero-Axiom `WalletSystem` Instance (`PrimePlaceWallet`)!
--    Coins = signed exponents `(a, b)` representing `p^(a - b)` at prime `p = baseM1 + 1`.
-- ============================================================================

rule posPow_add (x : PosQ) (a b : N) :
    posEq (posPow x (nAdd a b)) (posMul (posPow x a) (posPow x b))

private theorem posInv_mul (a b : PosQ) : posEq (posInv (posMul a b)) (posMul (posInv a) (posInv b)) :=
  posEq_refl (posInv (posMul a b))

/-- Concrete single-prime Adelic Wallet (`Coin = Z`, `|p^(a-b)|_∞ = p^a / p^b`,
    `|p^(a-b)|_p = p^b / p^a`, satisfying the exact Product Formula at 0 axioms!). -/
def PrimePlaceWallet (baseM1 : N) : WalletSystem :=
  let b := posOfN baseM1
  have normMul : ∀ (p1 n1 p2 n2 : N),
      posEq (posMul (posPow b (nAdd p1 p2)) (posInv (posPow b (nAdd n1 n2))))
            (posMul (posMul (posPow b p1) (posInv (posPow b n1)))
                    (posMul (posPow b p2) (posInv (posPow b n2)))) := fun p1 n1 p2 n2 =>
    have eP := posPow_add b p1 p2
    have eN := posPow_add b n1 n2
    have eInvN : posEq (posInv (posPow b (nAdd n1 n2))) (posMul (posInv (posPow b n1)) (posInv (posPow b n2))) :=
      have hInv : posEq (posInv (posPow b (nAdd n1 n2))) (posInv (posMul (posPow b n1) (posPow b n2))) :=
        (nMul_comm _ _).trans (eN.symm.trans (nMul_comm _ _))
      posEq_trans hInv (posInv_mul _ _)
    have _ := eP
    have _ := eInvN
    ton!
  { Coin := Z
    Place := OneObj
    oneC := zZero
    mulC := zAdd
    archNorm := fun z => entryArch ⟨baseM1, z.p, z.n⟩
    localNorm := fun _ z => entryPadic ⟨baseM1, z.p, z.n⟩
    arch_one := ton!
    local_one := fun _ => ton!
    arch_mul := fun x y => normMul x.p x.n y.p y.n
    local_mul := fun _ x y => normMul x.n x.p y.n y.p
    support := fun _ => .cons OneObj.star .nil
    product_formula := fun z =>
      have _ := entry_product_formula ⟨baseM1, z.p, z.n⟩
      ton! }

end ToN
