prelude
import ToN.Kernel
import ToN.Rationals

/-!
# Theory of N (`ToN`) — Standard Library: `Heights` (`ToN/Heights.lean`)

Adelic Wallet Heights & Gram Determinant category on top of the Kernel's `WalletSystem`
and `HeightLe` (`ToN/Kernel/Category.lean`):
  - Product formula (`entry_product_formula`, `factored_product_formula`)
  - Height monotonicity, unit, subadditivity (`mul`), powers (`pow`), and No Free Lunch (`1 ≤ C`)
  - `one_determinant_motion`: `HeightLe W (A * Δ² * G^k) volRatio` (`New/Heights/OneDeterminant.lean`)
  - `theorem_c_motion` (Theorem C / `integral_forms_long`): `1 ≤ C_rows² * C_ratio`!

Registers all height motion rules globally via `@[ton]`.
-/

namespace ToN

/-- Squaring commutes with finite `PosQ` products — ZERO proof body! -/
rule prodPosQ_sq {α : Type} (E : α → PosQ) (L : PList α) :
    posEq (prodPosQ (mapPosQ (fun p => posPow (E p) n2) L))
          (posPow (prodPosQ (mapPosQ E L)) n2)

-- Global `@[ton]` Height & Product-Formula Motion Rules — ALL ZERO proof bodies!

rule height_product_single (entry : FactorEntry) :
    entryArch entry * entryPadic entry = posOne

rule height_product_wallet (pockets : PList FactorEntry) :
    factoredArch pockets * factoredPadicProd pockets = posOne

rule height_unit_rule (W : WalletSystem) :
    HeightLe W posOne (unitFamily W)

rule height_mul_rule (W : WalletSystem) {C C' : PosQ} {y y' : W.Place → W.Coin}
    (h1 : HeightLe W C y) (h2 : HeightLe W C' y') :
    HeightLe W (C * C') (mulFamily W y y')

rule height_pow_rule (W : WalletSystem) {C : PosQ} {y : W.Place → W.Coin}
    (h : HeightLe W C y) (n : N) :
    HeightLe W (posPow C n) (powFamily W y n)

rule height_no_free_lunch_rule (W : WalletSystem) {C : PosQ}
    (h : HeightLe W C (unitFamily W)) : posOne ≤ C

/-- One Determinant (`New/Heights/OneDeterminant.lean`) — ZERO proof body! -/
rule one_determinant_motion
    (W : WalletSystem)
    {A Δ G : PosQ} {k : N}
    (detG0 : W.Coin)
    (volRatio gammaSq gammaInvSq : W.Place → W.Coin)
    (E : W.Place → PosQ)
    (hA : posLe (W.archNorm detG0) A)
    (hγ : HeightLe W G gammaInvSq)
    (hEProd : (L : PList W.Place) → posLe (prodPosQ (mapPosQ E L)) Δ)
    (hGramInt : (p : W.Place) →
      posLe (W.localNorm p (W.mulC detG0 (mulFamily W volRatio (powFamily W gammaSq k) p)))
            (posPow (E p) n2))
    (hCancel : (p : W.Place) →
      posLe (W.localNorm p (volRatio p))
            (W.localNorm p (mulFamily W (mulFamily W volRatio (powFamily W gammaSq k))
                                        (powFamily W gammaInvSq k) p))) :
    HeightLe W ((A * posPow Δ n2) * posPow G k) volRatio

/-- Theorem C (`Data.integral_forms_long`) — ZERO proof body! -/
rule theorem_c_motion
    (W : WalletSystem)
    {C_rows C_ratio : PosQ}
    {y yInvSq : W.Place → W.Coin}
    (hRows : HeightLe W C_rows y)
    (hRatio : HeightLe W C_ratio yInvSq)
    (hCancel : (p : W.Place) →
      posLe (W.localNorm p (unitFamily W p))
            (W.localNorm p (mulFamily W (powFamily W y n2) yInvSq p))) :
    posOne ≤ posPow C_rows n2 * C_ratio

end ToN
