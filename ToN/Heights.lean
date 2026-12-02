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

theorem prodPosQ_sq {α : Type u} (E : α → PosQ) :
    (L : PList α) →
    posEq (prodPosQ (mapPosQ (fun p => posPow (E p) n2) L))
          (posPow (prodPosQ (mapPosQ E L)) n2)
  | .nil => .refl
  | .cons p ps =>
    have ih := prodPosQ_sq E ps
    have eSq : ∀ x : PosQ, posEq (posPow x n2) (posMul x x) := fun x =>
      have h1 : posEq (posMul posOne x) x :=
        nLe_antisymm
          (posLe_trans (posLe_of_eq (posMul_comm posOne x)) (posLe_of_eq (posMul_one_right x)))
          (posLe_trans (posLe_of_eq (posEq_symm (posMul_one_right x))) (posLe_of_eq (posMul_comm x posOne)))
      nLe_antisymm
        (posLe_mul_le (posLe_of_eq h1) (posLe_refl x))
        (posLe_mul_le (posLe_of_eq (posEq_symm h1)) (posLe_refl x))
    let ep := E p
    let pr := prodPosQ (mapPosQ E ps)
    have s1 : posEq (posMul (posPow ep n2) (prodPosQ (mapPosQ (fun q => posPow (E q) n2) ps)))
                    (posMul (posMul ep ep) (posMul pr pr)) :=
      have r := nLe_antisymm
        (posLe_trans (posLe_of_eq ih) (posLe_of_eq (eSq pr)))
        (posLe_trans (posLe_of_eq (posEq_symm (eSq pr))) (posLe_of_eq (posEq_symm ih)))
      nLe_antisymm
        (posLe_mul_le (posLe_of_eq (eSq ep)) (posLe_of_eq r))
        (posLe_mul_le (posLe_of_eq (posEq_symm (eSq ep))) (posLe_of_eq (posEq_symm r)))
    have s2 := posMul4 ep ep pr pr
    have s3 := posEq_symm (eSq (posMul ep pr))
    nLe_antisymm
      (posLe_trans (posLe_of_eq s1) (posLe_trans (posLe_of_eq s2) (posLe_of_eq s3)))
      (posLe_trans (posLe_of_eq (posEq_symm s3)) (posLe_trans (posLe_of_eq (posEq_symm s2)) (posLe_of_eq (posEq_symm s1))))

-- Global `@[ton]` Height & Product-Formula Motion Rules

@[ton] theorem height_product_single (entry : FactorEntry) :
    entryArch entry * entryPadic entry = posOne :=
  entry_product_formula entry

@[ton] theorem height_product_wallet (pockets : PList FactorEntry) :
    factoredArch pockets * factoredPadicProd pockets = posOne :=
  factored_product_formula pockets

@[ton] theorem height_unit_rule (W : WalletSystem) :
    HeightLe W posOne (unitFamily W) :=
  heightLe_one W

@[ton] theorem height_mul_rule (W : WalletSystem) {C C' : PosQ} {y y' : W.Place → W.Coin}
    (h1 : HeightLe W C y) (h2 : HeightLe W C' y') :
    HeightLe W (C * C') (mulFamily W y y') :=
  heightLe_mul W h1 h2

@[ton] theorem height_pow_rule (W : WalletSystem) {C : PosQ} {y : W.Place → W.Coin}
    (h : HeightLe W C y) (n : N) :
    HeightLe W (posPow C n) (powFamily W y n) :=
  heightLe_pow W h n

@[ton] theorem height_no_free_lunch_rule (W : WalletSystem) {C : PosQ}
    (h : HeightLe W C (unitFamily W)) : posOne ≤ C :=
  posFlow_of_posLe (heightLe_nonneg W h)

/-- One Determinant (`New/Heights/OneDeterminant.lean`):
    Bounds the height of twisted-to-untwisted squared Gram determinant ratios by `A * Δ² * G^k`. -/
@[ton] theorem one_determinant_motion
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
    HeightLe W ((A * posPow Δ n2) * posPow G k) volRatio :=
  have hFirst : HeightLe W (posMul A (posPow Δ n2))
                           (mulFamily W volRatio (powFamily W gammaSq k)) :=
    PExists.intro detG0
      (PExists.intro A
      (PExists.intro (fun p => posPow (E p) n2)
        (PAnd.intro hA
        (PAnd.intro hGramInt
          (fun L =>
            have hProdSq : posLe (prodPosQ (mapPosQ (fun p => posPow (E p) n2) L)) (posPow Δ n2) :=
              have hSqLe : ∀ x y : PosQ, posLe x y → posLe (posPow x n2) (posPow y n2) := fun _ _ hxy =>
                posLe_mul_le (posLe_mul_le (posLe_refl posOne) hxy) hxy
              posLe_trans (posLe_of_eq (prodPosQ_sq E L)) (hSqLe _ _ (hEProd L))
            posLe_mul_le (posLe_refl A) hProdSq)))))
  have hSecond : HeightLe W (posPow G k) (powFamily W gammaInvSq k) :=
    heightLe_pow W hγ k
  heightLe_mono W
    (heightLe_mul W hFirst hSecond)
    (posLe_refl (posMul (posMul A (posPow Δ n2)) (posPow G k)))
    hCancel

/-- Theorem C (`Data.integral_forms_long`):
    Given a volume-ratio family `y` with height `≤ C_rows` and inverse-square family `yInvSq`
    with height `≤ C_ratio` cancelling locally to the unit wallet, No Free Lunch forces
    `1 ≤ C_rows² * C_ratio`! -/
@[ton] theorem theorem_c_motion
    (W : WalletSystem)
    {C_rows C_ratio : PosQ}
    {y yInvSq : W.Place → W.Coin}
    (hRows : HeightLe W C_rows y)
    (hRatio : HeightLe W C_ratio yInvSq)
    (hCancel : (p : W.Place) →
      posLe (W.localNorm p (unitFamily W p))
            (W.localNorm p (mulFamily W (powFamily W y n2) yInvSq p))) :
    posOne ≤ posPow C_rows n2 * C_ratio :=
  posFlow_of_posLe
    (heightLe_nonneg W
      (heightLe_mono W
        (heightLe_mul W (heightLe_pow W hRows n2) hRatio)
        (posLe_refl (posMul (posPow C_rows n2) C_ratio))
        hCancel))

end ToN
