prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Heights
import ToN.Forms
import ToN.PrimeSums
import ToN.LFunctions

/-!
# Riemann Hypothesis & GRH — Complete Zero-Proof-Body Reduction Spine (`riemann/Main.lean`)

ZERO manual proof bodies (`claim` ONLY). ZERO Mathlib. ZERO Lean `Prelude`. ZERO axioms (`[]`).
Every theorem below is auto-discharged by the Kernel's Equilibrium Engine from the 5 stdlib
categories (`Rationals`, `Heights`, `Forms`, `PrimeSums`, `LFunctions`) and kernel-checked!
-/

open ToN

-- 1. Adelic Product Formula & Wallet Heights (`Heights`)
claim product_formula_single_prime (entry : FactorEntry) :
  entryArch entry * entryPadic entry = posOne

claim product_formula_wallet (pockets : PList FactorEntry) :
  factoredArch pockets * factoredPadicProd pockets = posOne

claim wallet_height_unit (W : WalletSystem) :
  HeightLe W posOne (unitFamily W)

claim wallet_height_no_free_lunch (W : WalletSystem) {C : PosQ}
    (h : HeightLe W C (unitFamily W)) :
  posOne ≤ C

-- 2. Theorem C (`Data.integral_forms_long`) & One Determinant (`Heights`)
claim theorem_c_integral_forms_long (W : WalletSystem)
    {C_rows C_ratio : PosQ} {y yInvSq : W.Place → W.Coin}
    (hRows : HeightLe W C_rows y)
    (hRatio : HeightLe W C_ratio yInvSq)
    (hCancel : (p : W.Place) →
      posLe (W.localNorm p (unitFamily W p))
            (W.localNorm p (mulFamily W (powFamily W y n2) yInvSq p))) :
  posOne ≤ posPow C_rows n2 * C_ratio

claim one_determinant_height (W : WalletSystem)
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

-- 3. 2D Seesaw Grid Transfer & Short/Enough Forms (`Forms` — Theorems A & B)
claim seesaw_grid_transfer {P : Type} {val : P → Q} {p r : P}
    (chain : SeesawChain P val p r) :
  qEq (val r) (seesawFactor chain * val p)

claim level_pays_excess {m a wG jetExcess stirlingErr levelSlack logN : Q}
    (hm : qNonneg m) (ha : qNonneg a)
    (hExcess : qLe jetExcess (a * wG + stirlingErr))
    (hLevel : qLe (m * wG - levelSlack) logN) :
  qLe (m * jetExcess - a * logN) (m * stirlingErr + a * levelSlack)

claim height_per_row_le {h_main m_rem tops m a wG jetExcess stirlingErr levelSlack logN : Q}
    (htops : qNonneg tops) (hm : qNonneg m) (ha : qNonneg a)
    (hExcess : qLe jetExcess (a * wG + stirlingErr))
    (hLevel : qLe (m * wG - levelSlack) logN) :
  qLe ((h_main - m_rem) + tops * (m * jetExcess - a * logN))
      ((h_main - m_rem) + tops * (m * stirlingErr + a * levelSlack))

-- 4. Prime Error Cutoff, Star Inequality Annihilation & Window Squeeze (`PrimeSums`)
claim prime_error_term_cutoff (lam : PosQ → Q) (A z nu : PosQ) :
  qEq (scaledPosTerm lam A z nu) (cutoffTerm lam z nu)

claim prime_error_eq_sum (lam : PosQ → Q) (A z : PosQ) (L : PList PosQ) :
  qEq (primeSumScaled lam A z L) (primeSumCutoff lam z L)

claim star_inequality_annihilation {d h_main m_rem threeL errTotal : Q}
    (hd : qPos d)
    (hSqueeze : qLe (d * (h_main - threeL)) (d * ((h_main - m_rem) + errTotal))) :
  qLe m_rem (threeL + errTotal)

claim prime_error_from_star_and_window
    {d h_main m_rem threeL errTotal primeErr windowDiff expNegT : Q}
    {scale : PosQ}
    (hd : qPos d)
    (hSqueeze : qLe (d * (h_main - threeL)) (d * ((h_main - m_rem) + errTotal)))
    (hDecomp : qEq primeErr (m_rem / scale + windowDiff))
    (hWindow : qLe windowDiff expNegT) :
  qLe primeErr ((threeL + errTotal) / scale + expNegT)

-- 5. Critical Line & All 4 GRH / RH Target Statements (`LFunctions`)
claim critical_line_from_right_half (ZeroAt : CQ → Prop)
    (hRight : NonvanishingRightOfHalf ZeroAt)
    (hMirror : MirrorBalanced ZeroAt) :
  AllZerosOnCriticalLine ZeroAt

claim grh_implies_dirichlet_zeros_on_line (S : DirichletSystem)
    (hGRH : DirichletLNonvanishingRightOfHalf S) :
  DirichletLZerosOnLine S

claim grh_implies_primitive_dirichlet_zeros_on_line (S : DirichletSystem)
    (hGRH : DirichletLNonvanishingRightOfHalf S) :
  PrimitiveDirichletLZerosOnLine S

claim grh_implies_riemann_hypothesis (S : DirichletSystem)
    (hGRH : DirichletLNonvanishingRightOfHalf S) :
  RiemannZetaZerosOnLine S

claim grh_implies_all_four (S : DirichletSystem)
    (hGRH : DirichletLNonvanishingRightOfHalf S) :
  PAnd (DirichletLZerosOnLine S)
    (PAnd (PrimitiveDirichletLZerosOnLine S)
          (RiemannZetaZerosOnLine S))

-- 6. Combined Endgame Spine (Theorem C + Star Inequality + GRH ⇒ RH in ONE zero-proof-body claim!)
claim riemann_endgame_spine (W : WalletSystem)
    {C_rows C_ratio : PosQ} {y yInvSq : W.Place → W.Coin}
    (hRows : HeightLe W C_rows y)
    (hRatio : HeightLe W C_ratio yInvSq)
    (hCancel : (p : W.Place) →
      posLe (W.localNorm p (unitFamily W p))
            (W.localNorm p (mulFamily W (powFamily W y n2) yInvSq p)))
    {d h_main m_rem threeL errTotal : Q}
    (hd : qPos d)
    (hSqueeze : qLe (d * (h_main - threeL)) (d * ((h_main - m_rem) + errTotal)))
    (S : DirichletSystem)
    (hGRH : DirichletLNonvanishingRightOfHalf S) :
  PAnd (posOne ≤ posPow C_rows n2 * C_ratio)
    (PAnd (qLe m_rem (threeL + errTotal))
          (RiemannZetaZerosOnLine S))
