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

@[ton] theorem local_norm_mul {R : Type} (V : LocalValuation R) (x y : R) :
    V.norm (V.mulR x y) = V.norm x * V.norm y := V.norm_mul x y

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

/-- Principal Idele Conservation: every global coin embeds into `𝔸ˣ` with exact Haar volume `1`! -/
@[ton] theorem idele_principal_volume_one (A : IdeleSystem) (g : A.wallet.Coin) :
    A.volume (A.embed g) = posOne :=
  have h1 := A.embed_vol g
  have h2 := A.wallet.product_formula g
  nLe_antisymm
    (posLe_trans (posLe_of_eq h1) (posLe_of_eq h2))
    (posLe_trans (posLe_of_eq (posEq_symm h2)) (posLe_of_eq (posEq_symm h1)))

/-- Multiplying any idele by a global principal element preserves its Haar volume identically! -/
@[ton] theorem idele_haar_invariance (A : IdeleSystem) (g : A.wallet.Coin) (x : A.Idele) :
    A.volume (A.mulI (A.embed g) x) = A.volume x :=
  have h1 := A.vol_mul (A.embed g) x
  have h2 := idele_principal_volume_one A g
  have h3 : posEq (posOne * A.volume x) (A.volume x) :=
    nLe_antisymm
      (posLe_trans (posLe_of_eq (posMul_comm posOne _)) (posLe_of_eq (posMul_one_right _)))
      (posLe_trans (posLe_of_eq (posEq_symm (posMul_one_right _))) (posLe_of_eq (posMul_comm _ posOne)))
  nLe_antisymm
    (posLe_trans (posLe_of_eq h1) (posLe_trans (posLe_mul_le (posLe_of_eq h2) (posLe_refl _)) (posLe_of_eq h3)))
    (posLe_trans (posLe_of_eq (posEq_symm h3)) (posLe_trans (posLe_mul_le (posLe_of_eq (posEq_symm h2)) (posLe_refl _)) (posLe_of_eq (posEq_symm h1))))

-- ============================================================================
-- 3. Concrete Zero-Axiom `WalletSystem` Instance (`PrimePlaceWallet`)!
--    Coins = signed exponents `(a, b)` representing `p^(a - b)` at prime `p = baseM1 + 1`.
-- ============================================================================

private theorem posPow_add (x : PosQ) (a : N) : (b : N) →
    posEq (posPow x (nAdd a b)) (posMul (posPow x a) (posPow x b))
  | .zero => posEq_symm (posMul_one_right (posPow x a))
  | .succ k =>
    have ih := posPow_add x a k
    have s1 : posEq (posMul (posPow x (nAdd a k)) x) (posMul (posMul (posPow x a) (posPow x k)) x) :=
      nLe_antisymm (posLe_mul_le (posLe_of_eq ih) (posLe_refl x))
                   (posLe_mul_le (posLe_of_eq (posEq_symm ih)) (posLe_refl x))
    have s2 := posMul_assoc (posPow x a) (posPow x k) x
    nLe_antisymm
      (posLe_trans (posLe_of_eq s1) (posLe_of_eq s2))
      (posLe_trans (posLe_of_eq (posEq_symm s2)) (posLe_of_eq (posEq_symm s1)))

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
      nLe_antisymm
        (posLe_trans (posLe_of_eq hInv) (posLe_of_eq (posInv_mul _ _)))
        (posLe_trans (posLe_of_eq (posEq_symm (posInv_mul _ _))) (posLe_of_eq (posEq_symm hInv)))
    have s1 : posEq (posMul (posPow b (nAdd p1 p2)) (posInv (posPow b (nAdd n1 n2))))
                    (posMul (posMul (posPow b p1) (posPow b p2))
                            (posMul (posInv (posPow b n1)) (posInv (posPow b n2)))) :=
      nLe_antisymm
        (posLe_mul_le (posLe_of_eq eP) (posLe_of_eq eInvN))
        (posLe_mul_le (posLe_of_eq (posEq_symm eP)) (posLe_of_eq (posEq_symm eInvN)))
    have s2 := posMul4 (posPow b p1) (posPow b p2) (posInv (posPow b n1)) (posInv (posPow b n2))
    nLe_antisymm
      (posLe_trans (posLe_of_eq s1) (posLe_of_eq s2))
      (posLe_trans (posLe_of_eq (posEq_symm s2)) (posLe_of_eq (posEq_symm s1)))
  { Coin := Z
    Place := OneObj
    oneC := zZero
    mulC := zAdd
    archNorm := fun z => entryArch ⟨baseM1, z.p, z.n⟩
    localNorm := fun _ z => entryPadic ⟨baseM1, z.p, z.n⟩
    arch_one := .refl
    local_one := fun _ => .refl
    arch_mul := fun x y => normMul x.p x.n y.p y.n
    local_mul := fun _ x y => normMul x.n x.p y.n y.p
    support := fun _ => .cons OneObj.star .nil
    product_formula := fun z =>
      have e1 : posEq (posMul (entryArch ⟨baseM1, z.p, z.n⟩) (posMul (entryPadic ⟨baseM1, z.p, z.n⟩) posOne))
                      (posMul (entryArch ⟨baseM1, z.p, z.n⟩) (entryPadic ⟨baseM1, z.p, z.n⟩)) :=
        nLe_antisymm
          (posLe_mul_le (posLe_refl _) (posLe_of_eq (posMul_one_right _)))
          (posLe_mul_le (posLe_refl _) (posLe_of_eq (posEq_symm (posMul_one_right _))))
      have e2 := entry_product_formula ⟨baseM1, z.p, z.n⟩
      nLe_antisymm
        (posLe_trans (posLe_of_eq e1) (posLe_of_eq e2))
        (posLe_trans (posLe_of_eq (posEq_symm e2)) (posLe_of_eq (posEq_symm e1))) }

end ToN
