prelude
import ToN.Kernel.Primes
import ToN.Kernel.Time
import ToN.Kernel.Category

/-!
# Near's Hypothesis — Canonical Kernel Pillar (`ToN/Kernel/NearsHypothesis.lean`)

Single source of truth inside the `ToN` Kernel for the shared living construct `X`
(`Near.NearsHypothesis`) across all problem ladders in `N` (`yang_mills/`, `pnp/`,
and future `riemann/`, `navier_stokes/`, `bsd/`).

Built strictly on `ToN.Kernel.{Primes, Time, Category}` (ZERO Mathlib, ZERO Lean `Prelude`,
ZERO axioms):

1. **Zero-Axiom Arithmetic, Order & Bernoulli Helpers**:
   - Exact `Q`/`PosQ` order lemmas, `archimedean_unitFrac_lt`, `posPow_mono`,
     `posPow_strict_decay`, and `bernoulli_posPow_ge` (`(1 + δ)^n ≥ 1 + n · δ`).
2. **Pillar 1 Primitives & Barrier 1 (Non-Abelian SU(2) Curvature vs Abelian Collapse)**:
   - 4-link SU(2) plaquettes (`Plaquette`, `commPlaquette`), local vertex gauge invariance
     (`plaquette_gauge_invariant`), flat-vacuum uniqueness (`plaquette_zero_action_forces_flat`),
     concrete `-1 ∈ Z(SU(2))` commutator witness (`su2_comm_plaquette_nonzero_action`), and
     `barrier1_abelian_commutator_flat` + `barrier1_abelian_massless_refutes_gap`.
3. **Pillar 2 & 3 Primitives & Barriers 2–3 (Rank-1 Rigidity & Multi-Scale Renormalization)**:
   - `Rank1Trajectory`, `barrier2_rank1_rigid_crystal`, `nonlinear_two_cluster_breaks_rank1`.
   - `ScaleTower`, `towerCoarse`, `HasUniformContinuumGap`, `vanishingGapTower`,
     `barrier3_finite_gaps_do_not_imply_continuum_gap`.
4. **Living Construct `X` (`EmergentTower` & `NearsHypothesis`) + Core Sufficiency Theorems**:
   - `NearsHypothesis L T` bundles the 3 active pillars; every problem ladder plugs into this
     exact definition via `LadderBridge` so upgrading `X` automatically re-checks every ladder.
5. **Shared Hurwitz-Hecke Primitives**:
   - Exact `T₃` (`η = 1/9`) and `T₅` (`η = 1/225`) pure-spin SDPI flows and multi-place
     adelic spin wallets (`hurwitzWallet`) reused across non-vacuity witnesses.
-/

namespace Near

open ToN

-- ============================================================================
-- 1. Zero-Axiom Arithmetic, Order, Archimedean & Bernoulli Helpers
-- ============================================================================

/-- Unit fraction `1 / (k + 1)` as an exact `PosQ`. -/
def unitFrac (k : N) : PosQ := ⟨.zero, k⟩

theorem qSq_eq_zero_imp_zero {a : Q} (h : qEq (qSq a) qZero) : qEq a qZero :=
  match qTri qZero a with
  | .inl hPos => PFalse.elim (qLt_not_le (qPos_sq hPos) (qLe_of_eq h))
  | .inr (.inl hEq) => qEq_symm hEq
  | .inr (.inr hNeg) =>
    have hNegPos : qPos (qNeg a) := qPos_of_neg_lt hNeg
    have hSqEq : qEq (qSq (qNeg a)) (qSq a) := qMul_neg_neg a a
    PFalse.elim (qLt_not_le (qPos_sq hNegPos) (qLe_of_eq (qEq_trans hSqEq h)))

theorem hNormSq_eq_zero_imp_zero {q : HQ} (h : qEq (hNormSq q) qZero) : hEq q hZero :=
  have h12Nonneg : qNonneg (qAdd (qSq q.w) (qSq q.x)) := qAdd_nonneg (qSq_nonneg q.w) (qSq_nonneg q.x)
  have h34Nonneg : qNonneg (qAdd (qSq q.y) (qSq q.z)) := qAdd_nonneg (qSq_nonneg q.y) (qSq_nonneg q.z)
  have h12 : qEq (qAdd (qSq q.w) (qSq q.x)) qZero := qAdd_nonneg_eq_zero_left h12Nonneg h34Nonneg h
  have h34 : qEq (qAdd (qSq q.y) (qSq q.z)) qZero := qAdd_nonneg_eq_zero_right h12Nonneg h34Nonneg h
  have hw := qSq_eq_zero_imp_zero (qAdd_nonneg_eq_zero_left (qSq_nonneg q.w) (qSq_nonneg q.x) h12)
  have hx := qSq_eq_zero_imp_zero (qAdd_nonneg_eq_zero_right (qSq_nonneg q.w) (qSq_nonneg q.x) h12)
  have hy := qSq_eq_zero_imp_zero (qAdd_nonneg_eq_zero_left (qSq_nonneg q.y) (qSq_nonneg q.z) h34)
  have hz := qSq_eq_zero_imp_zero (qAdd_nonneg_eq_zero_right (qSq_nonneg q.y) (qSq_nonneg q.z) h34)
  PAnd.intro hw (PAnd.intro hx (PAnd.intro hy hz))

theorem qEq_of_sub_zero {a b : Q} (h : qEq (qSub a b) qZero) : qEq a b :=
  qEq_trans (qEq_symm (qSub_add_cancel a b))
    (qEq_trans (qAdd_congr h (qEq_refl b)) (qAdd_zero_left b))

theorem qLe_of_lt {a b : Q} (h : qLt a b) : qLe a b :=
  match h with
  | .intro d ed => PExists.intro (.succ d) ((nSucc_add _ d).symm.trans ed)

theorem qLt_le_trans {a b c : Q} (hab : qLt a b) (hbc : qLe b c) : qLt a c :=
  match qTri a c with
  | .inl hlt => hlt
  | .inr (.inl heq) => PFalse.elim (qLt_not_le hab (qLe_trans hbc (qLe_of_eq (qEq_symm heq))))
  | .inr (.inr hgt) => PFalse.elim (qLt_not_le hab (qLe_trans hbc (qLe_of_lt hgt)))

theorem qLt_add_le {a b c d : Q} (hab : qLt a b) (hcd : qLe c d) :
    qLt (qAdd a c) (qAdd b d) :=
  have hLe1 : qLe (qAdd a c) (qAdd b c) := qLe_add_le (qLe_of_lt hab) (qLe_refl c)
  have hNe1 : PNot (qEq (qAdd a c) (qAdd b c)) := fun hEq =>
    have hSwap : qLe (qAdd c b) (qAdd c a) :=
      qLe_trans (qLe_of_eq (qAdd_comm c b))
        (qLe_trans (qLe_of_eq (qEq_symm hEq)) (qLe_of_eq (qAdd_comm a c)))
    qLt_not_le hab (qLe_add_cancel_left hSwap)
  have hLt1 : qLt (qAdd a c) (qAdd b c) := qLt_of_le_ne hLe1 hNe1
  qLt_le_trans hLt1 (qLe_add_le (qLe_refl b) hcd)

theorem qLe_of_posLe {x y : PosQ} (h : posLe x y) : qLe (qOfPos x) (qOfPos y) :=
  match h with
  | .intro d ed =>
    have eL : PEq (nAdd (nMul x.num y.den) (nMul .zero x.den)) (nMul x.num y.den) :=
      PEq.congr (nAdd (nMul x.num y.den)) (nZero_mul x.den)
    have eR : PEq (nAdd (nMul y.num x.den) (nMul .zero y.den)) (nMul y.num x.den) :=
      PEq.congr (nAdd (nMul y.num x.den)) (nZero_mul y.den)
    PExists.intro d ((PEq.congr (fun t => nAdd t d) eL).trans (ed.trans eR.symm))

theorem posLe_of_qLe {x y : PosQ} (h : qLe (qOfPos x) (qOfPos y)) : posLe x y :=
  match h with
  | .intro d ed =>
    have eL : PEq (nAdd (nMul x.num y.den) (nMul .zero x.den)) (nMul x.num y.den) :=
      PEq.congr (nAdd (nMul x.num y.den)) (nZero_mul x.den)
    have eR : PEq (nAdd (nMul y.num x.den) (nMul .zero y.den)) (nMul y.num x.den) :=
      PEq.congr (nAdd (nMul y.num x.den)) (nZero_mul y.den)
    PExists.intro d ((PEq.congr (fun t => nAdd t d) eL.symm).trans (ed.trans eR))

theorem posPow_mono {a b : PosQ} (hab : posLe a b) :
    (t : N) → posLe (posPow a t) (posPow b t)
  | .zero => posLe_refl posOne
  | .succ t => posLe_mul_le (posPow_mono hab t) hab

theorem qPos_sub_of_lt {a b : Q} (h : qLt a b) : qPos (qSub b a) :=
  match qTri qZero (qSub b a) with
  | .inl hPos => hPos
  | .inr (.inl h0) =>
    have hEq : qEq b a := qEq_of_sub_zero (qEq_symm h0)
    PFalse.elim (qLt_not_le h (qLe_of_eq hEq))
  | .inr (.inr hNeg) =>
    have hLe0 : qLe (qSub b a) qZero := qLe_of_lt hNeg
    have hBA : qLe b a :=
      qLe_trans (qLe_of_eq (qEq_symm (qSub_add_cancel b a)))
        (qLe_trans (qLe_add_le hLe0 (qLe_refl a)) (qLe_of_eq (qAdd_zero_left a)))
    PFalse.elim (qLt_not_le h hBA)

theorem qLt_of_sub_pos {a b : Q} (h : qPos (qSub b a)) : qLt a b :=
  qLt_rw (qEq_refl a) (qEq_trans (qAdd_comm a (qSub b a)) (qSub_add_cancel b a))
    (qLt_add_pos_right h)

theorem qLt_mul_pos_right {a b c : Q} (hab : qLt a b) (hc : qPos c) :
    qLt (qMul a c) (qMul b c) :=
  have hDiffPos : qPos (qMul (qSub b a) c) := qPos_mul_pos (qPos_sub_of_lt hab) hc
  qLt_of_sub_pos (qLt_rw (qEq_refl qZero) (qSub_mul_r b a c) hDiffPos)

theorem qLt_mul_pos_left {a b c : Q} (hc : qPos c) (hab : qLt a b) :
    qLt (qMul c a) (qMul c b) :=
  qLt_rw (qMul_comm a c) (qMul_comm b c) (qLt_mul_pos_right hab hc)

theorem posPow_strict_decay {η : PosQ} (hLt1 : qLt (qOfPos η) qOne) (t : N) :
    qLt (qOfPos (posPow η (.succ t))) (qOfPos (posPow η t)) :=
  have hGapPos : qPos (qSub qOne (qOfPos η)) := qPos_sub_of_lt hLt1
  have hDiffPos : qPos (qMul (qOfPos (posPow η t)) (qSub qOne (qOfPos η))) :=
    qPos_mul_pos (qPos_ofPos (posPow η t)) hGapPos
  have hDiffEq : qEq (qMul (qOfPos (posPow η t)) (qSub qOne (qOfPos η)))
                     (qSub (qOfPos (posPow η t)) (qOfPos (posPow η (.succ t)))) :=
    qEq_trans (qMul_sub (qOfPos (posPow η t)) qOne (qOfPos η))
      (qSub_congr (qMul_one_right (qOfPos (posPow η t)))
                  (qEq_symm (qOfPos_mul (posPow η t) η)))
  qLt_of_sub_pos (qLt_rw (qEq_refl qZero) hDiffEq hDiffPos)

/-- Exact Archimedean property in pure prelude `Q`:
    for any strictly positive rational `Δ > 0`, `1 / (Δ.den + 1) < Δ`. -/
theorem archimedean_unitFrac_lt (Δ : Q) (hΔ : qPos Δ) :
    qLt (qOfPos (unitFrac Δ.den)) Δ :=
  have hNP : nLt Δ.num.n Δ.num.p :=
    match hΔ with
    | .intro d ed =>
      have hL : PEq (nAdd (nMul .zero Δ.den) (nMul Δ.num.n n1)) Δ.num.n :=
        (PEq.congr (fun t => nAdd t (nMul Δ.num.n n1)) (nZero_mul Δ.den)).trans
          ((nZero_add (nMul Δ.num.n n1)).trans (nMul_one Δ.num.n))
      have hR : PEq (nAdd (nMul Δ.num.p n1) (nMul .zero Δ.den)) Δ.num.p :=
        (PEq.congr (nAdd (nMul Δ.num.p n1)) (nZero_mul Δ.den)).trans (nMul_one Δ.num.p)
      PExists.intro d ((PEq.congr (fun t => nAdd t.succ d) hL.symm).trans (ed.trans hR))
  match hNP with
  | .intro d ed =>
    let M := N.succ Δ.den
    have hExp : PEq (nMul Δ.num.p M) (nAdd (nAdd (nMul Δ.num.n M) M) (nMul d M)) :=
      have e1 := (PEq.congr (fun t => nMul t M) ed.symm).trans (nAdd_mul Δ.num.n.succ d M)
      e1.trans (PEq.congr (fun t => nAdd t (nMul d M)) (nSucc_mul Δ.num.n M))
    have hSwap : PEq (nAdd (nMul n1 Δ.den) (nMul Δ.num.n M)).succ (nAdd (nMul Δ.num.n M) M) :=
      PEq.congr N.succ ((PEq.congr (fun t => nAdd t (nMul Δ.num.n M)) (nOne_mul Δ.den)).trans
        (nAdd_comm Δ.den (nMul Δ.num.n M)))
    have hR0 : PEq (nAdd (nMul Δ.num.p M) (nMul .zero Δ.den)) (nMul Δ.num.p M) :=
      PEq.congr (nAdd (nMul Δ.num.p M)) (nZero_mul Δ.den)
    have hWitness : PEq (nAdd (nAdd (nMul n1 Δ.den) (nMul Δ.num.n M)).succ (nMul d M))
                        (nAdd (nMul Δ.num.p M) (nMul .zero Δ.den)) :=
      ((PEq.congr (fun t => nAdd t (nMul d M)) hSwap).trans hExp.symm).trans hR0.symm
    PExists.intro (nMul d M) hWitness

/-- Exponent addition law on `PosQ`: `a^(m + n) = a^m · a^n`. -/
theorem posPow_add (a : PosQ) (m : N) :
    (n : N) → posEq (posPow a (nAdd m n)) (posMul (posPow a m) (posPow a n))
  | .zero => posEq_symm (posMul_one_right (posPow a m))
  | .succ n =>
    have ih := posPow_add a m n
    have s1 : posEq (posMul (posPow a (nAdd m n)) a)
                    (posMul (posMul (posPow a m) (posPow a n)) a) :=
      nLe_antisymm
        (posLe_mul_le (posLe_of_eq ih) (posLe_refl a))
        (posLe_mul_le (posLe_of_eq (posEq_symm ih)) (posLe_refl a))
    nLe_antisymm
      (posLe_trans (posLe_of_eq s1) (posLe_of_eq (posMul_assoc (posPow a m) (posPow a n) a)))
      (posLe_trans (posLe_of_eq (posEq_symm (posMul_assoc (posPow a m) (posPow a n) a))) (posLe_of_eq (posEq_symm s1)))

/-- Exponent multiplication law on `PosQ`: `a^(m · n) = (a^m)^n`. -/
theorem posPow_mul (a : PosQ) (m : N) :
    (n : N) → posEq (posPow a (nMul m n)) (posPow (posPow a m) n)
  | .zero => .refl
  | .succ n =>
    have ih := posPow_mul a m n
    have hAdd := posPow_add a (nMul m n) m
    nLe_antisymm
      (posLe_trans (posLe_of_eq hAdd) (posLe_mul_le (posLe_of_eq ih) (posLe_refl (posPow a m))))
      (posLe_trans (posLe_mul_le (posLe_of_eq (posEq_symm ih)) (posLe_refl (posPow a m))) (posLe_of_eq (posEq_symm hAdd)))

/-- `posPow` preserves strict inequality for positive exponents `k + 1`. -/
theorem posPow_strict_mono {a b : PosQ} (hab : qLt (qOfPos a) (qOfPos b)) :
    (k : N) → qLt (qOfPos (posPow a (.succ k))) (qOfPos (posPow b (.succ k)))
  | .zero =>
    qLt_rw (qEq_symm (qEq_trans (qOfPos_mul posOne a) (qMul_one_left (qOfPos a))))
           (qEq_symm (qEq_trans (qOfPos_mul posOne b) (qMul_one_left (qOfPos b)))) hab
  | .succ k =>
    have ih := posPow_strict_mono hab k
    have hStep1 : qLt (qMul (qOfPos (posPow a (.succ k))) (qOfPos a))
                      (qMul (qOfPos (posPow b (.succ k))) (qOfPos a)) :=
      qLt_mul_pos_right ih (qPos_ofPos a)
    have hStep2 : qLt (qMul (qOfPos (posPow b (.succ k))) (qOfPos a))
                      (qMul (qOfPos (posPow b (.succ k))) (qOfPos b)) :=
      qLt_mul_pos_left (qPos_ofPos (posPow b (.succ k))) hab
    have hTrans := qLt_le_trans hStep1 (qLe_of_lt hStep2)
    qLt_rw (qEq_symm (qOfPos_mul (posPow a (.succ k)) a))
           (qEq_symm (qOfPos_mul (posPow b (.succ k)) b)) hTrans

/-- Pure-prelude Bernoulli inequality on `PosQ`:
    `1 + n · δ ≤ (1 + δ)^n` for every `δ : PosQ` and `n : N`. -/
theorem bernoulli_posPow_ge (δ : PosQ) :
    (n : N) → qLe (qAdd qOne (qMul (qOfN n) (qOfPos δ))) (qOfPos (posPow (posAdd posOne δ) n))
  | .zero =>
    qLe_of_eq (qEq_trans (qAdd_congr (qEq_refl qOne) (qMul_zero_left (qOfPos δ))) (qAdd_zero_right qOne))
  | .succ n =>
    have ih := bernoulli_posPow_ge δ n
    let b := posAdd posOne δ
    have hb : qEq (qOfPos b) (qAdd qOne (qOfPos δ)) := qOfPos_add posOne δ
    have hStep1 : qLe (qMul (qAdd qOne (qMul (qOfN n) (qOfPos δ))) (qOfPos b))
                      (qMul (qOfPos (posPow b n)) (qOfPos b)) :=
      qLe_mul_nonneg ih (qNonneg_ofPos b)
    have hRHS : qEq (qMul (qOfPos (posPow b n)) (qOfPos b)) (qOfPos (posPow b (.succ n))) :=
      qEq_symm (qOfPos_mul (posPow b n) b)
    -- Expand `(1 + n·δ)(1 + δ) = (1 + (n+1)·δ) + n·δ² ≥ 1 + (n+1)·δ`.
    have hNSucc : qEq (qOfN (.succ n)) (qAdd (qOfN n) qOne) :=
      have hL : PEq (nAdd (nMul n.succ n1) (nMul .zero n1)) n.succ :=
        (PEq.congr (fun t => nAdd t (nMul .zero n1)) (nMul_one n.succ)).trans (PEq.congr (nAdd n.succ) (nZero_mul n1))
      have hR : PEq (nAdd (nMul (nAdd (nMul n n1) (nMul n1 n1)) n1) (nMul .zero n1)) n.succ :=
        have e1 : PEq (nAdd (nMul n n1) (nMul n1 n1)) n.succ :=
          PEq.congr (fun t => nAdd t (nMul n1 n1)) (nMul_one n)
        (PEq.congr (fun t => nAdd (nMul t n1) (nMul .zero n1)) e1).trans
          ((PEq.congr (fun t => nAdd t (nMul .zero n1)) (nMul_one n.succ)).trans (PEq.congr (nAdd n.succ) (nZero_mul n1)))
      hL.trans hR.symm
    have hND : qEq (qMul (qOfN (.succ n)) (qOfPos δ))
                   (qAdd (qMul (qOfN n) (qOfPos δ)) (qOfPos δ)) :=
      qEq_trans (qMul_congr hNSucc (qEq_refl (qOfPos δ)))
        (qEq_trans (qAdd_mul_r (qOfN n) qOne (qOfPos δ))
                   (qAdd_congr (qEq_refl _) (qMul_one_left (qOfPos δ))))
    have hExp : qEq (qMul (qAdd qOne (qMul (qOfN n) (qOfPos δ))) (qOfPos b))
                    (qAdd (qAdd qOne (qMul (qOfN (.succ n)) (qOfPos δ)))
                          (qMul (qMul (qOfN n) (qOfPos δ)) (qOfPos δ))) :=
      have e1 := qEq_trans (qMul_congr (qEq_refl _) hb)
                   (qMul_add (qAdd qOne (qMul (qOfN n) (qOfPos δ))) qOne (qOfPos δ))
      have e2 := qAdd_congr (qMul_one_right _)
                   (qEq_trans (qAdd_mul_r qOne (qMul (qOfN n) (qOfPos δ)) (qOfPos δ))
                     (qAdd_congr (qMul_one_left (qOfPos δ)) (qEq_refl _)))
      have e3 : qEq (qAdd (qAdd qOne (qMul (qOfN n) (qOfPos δ)))
                          (qAdd (qOfPos δ) (qMul (qMul (qOfN n) (qOfPos δ)) (qOfPos δ))))
                    (qAdd (qAdd qOne (qAdd (qMul (qOfN n) (qOfPos δ)) (qOfPos δ)))
                          (qMul (qMul (qOfN n) (qOfPos δ)) (qOfPos δ))) :=
        qEq_trans (qEq_symm (qAdd_assoc (qAdd qOne (qMul (qOfN n) (qOfPos δ))) (qOfPos δ) _))
          (qAdd_congr (qAdd_assoc qOne (qMul (qOfN n) (qOfPos δ)) (qOfPos δ)) (qEq_refl _))
      qEq_trans e1 (qEq_trans e2 (qEq_trans e3 (qAdd_congr (qAdd_congr (qEq_refl qOne) (qEq_symm hND)) (qEq_refl _))))
    have hExtraNonneg : qNonneg (qMul (qMul (qOfN n) (qOfPos δ)) (qOfPos δ)) :=
      have hN0 : qNonneg (qOfN n) :=
        have eL : PEq (nAdd (nMul .zero n1) (nMul .zero n1)) .zero :=
          (PEq.congr (fun t => nAdd t (nMul .zero n1)) (nZero_mul n1)).trans (nZero_mul n1)
        have eR : PEq (nAdd (nMul n n1) (nMul .zero n1)) n :=
          (PEq.congr (fun t => nAdd t (nMul .zero n1)) (nMul_one n)).trans (PEq.congr (nAdd n) (nZero_mul n1))
        PExists.intro n ((PEq.congr (fun t => nAdd t n) eL).trans ((nZero_add n).trans eR.symm))
      have hND0 : qNonneg (qMul (qOfN n) (qOfPos δ)) :=
        qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left (qOfPos δ)))) (qLe_mul_nonneg hN0 (qNonneg_ofPos δ))
      qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left (qOfPos δ)))) (qLe_mul_nonneg hND0 (qNonneg_ofPos δ))
    have hDropExtra : qLe (qAdd qOne (qMul (qOfN (.succ n)) (qOfPos δ)))
                          (qMul (qAdd qOne (qMul (qOfN n) (qOfPos δ))) (qOfPos b)) :=
      qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right _)))
        (qLe_trans (qLe_add_le (qLe_refl _) hExtraNonneg) (qLe_of_eq (qEq_symm hExp)))
    qLe_trans hDropExtra (qLe_trans hStep1 (qLe_of_eq hRHS))

/-- Any pure unit spin has self-alignment potential `alignPhi u u = 0`. -/
theorem pure_unit_alignPhi_self (u : HQ) (huPure : IsPureSpin u) (huUnit : IsUnitSpin u) :
    qEq (alignPhi u u) qZero :=
  have hW0 : qEq (qSq u.w) qZero :=
    qEq_trans (qMul_congr huPure huPure) (qMul_zero_left qZero)
  have hDotEqNorm : qEq (dot3 u u) (hNormSq u) :=
    qEq_trans (qAdd_congr (qEq_symm (qEq_trans (qAdd_congr hW0 (qEq_refl (qSq u.x))) (qAdd_zero_left (qSq u.x))))
                          (qEq_refl (qAdd (qSq u.y) (qSq u.z))))
              (qEq_refl (hNormSq u))
  have hDot1 : qEq (dot3 u u) qOne := qEq_trans hDotEqNorm huUnit
  qEq_trans (qSub_congr (qEq_refl qOne) hDot1) (qAdd_neg_self qOne)

-- ============================================================================
-- 2. Pillar 1 Primitives & Barrier 1: SU(2) Plaquettes vs Abelian Collapse
-- ============================================================================

structure Plaquette : Type where
  u1 : SpinFrame
  u2 : SpinFrame
  u3 : SpinFrame
  u4 : SpinFrame

def Plaquette.holonomy (P : Plaquette) : SpinFrame :=
  spinFrame_comp P.u4 (spinFrame_comp P.u3 (spinFrame_comp P.u2 P.u1))

def Plaquette.action (P : Plaquette) : Q :=
  wilsonAction P.holonomy.g

def gaugeTransformEdge (ga gb u : SpinFrame) : SpinFrame :=
  spinFrame_comp gb (spinFrame_comp u (spinFrame_dag ga))

def gaugeTransformPlaquette (g0 g1 g2 g3 : SpinFrame) (P : Plaquette) : Plaquette :=
  { u1 := gaugeTransformEdge g0 g1 P.u1
    u2 := gaugeTransformEdge g1 g2 P.u2
    u3 := gaugeTransformEdge g2 g3 P.u3
    u4 := gaugeTransformEdge g3 g0 P.u4 }

theorem gaugeTransformEdge_natural (ga gb u : SpinFrame) :
    hEq (hMul (gaugeTransformEdge ga gb u).g ga.g) (hMul gb.g u.g) :=
  have s1 := hMul_assoc gb.g (hMul u.g (hConj ga.g)) ga.g
  have s2 := hMul_congr (hEq_refl gb.g)
               (hEq_trans (hMul_assoc u.g (hConj ga.g) ga.g)
                 (hEq_trans (hMul_congr (hEq_refl u.g) (hConj_mul_unit ga.g ga.unit))
                            (hMul_one_right u.g)))
  hEq_trans s1 s2

def plaquetteToGaugePath (g0 g1 g2 g3 : SpinFrame) (P : Plaquette) : GaugePath g0 g0 :=
  let e1 : GaugeEdge g0 g1 := ⟨P.u1.g, (gaugeTransformEdge g0 g1 P.u1).g, gaugeTransformEdge_natural g0 g1 P.u1⟩
  let e2 : GaugeEdge g1 g2 := ⟨P.u2.g, (gaugeTransformEdge g1 g2 P.u2).g, gaugeTransformEdge_natural g1 g2 P.u2⟩
  let e3 : GaugeEdge g2 g3 := ⟨P.u3.g, (gaugeTransformEdge g2 g3 P.u3).g, gaugeTransformEdge_natural g2 g3 P.u3⟩
  let e4 : GaugeEdge g3 g0 := ⟨P.u4.g, (gaugeTransformEdge g3 g0 P.u4).g, gaugeTransformEdge_natural g3 g0 P.u4⟩
  .cons e1 (.cons e2 (.cons e3 (.cons e4 (.nil g0))))

theorem plaquetteToGaugePath_orig (g0 g1 g2 g3 : SpinFrame) (P : Plaquette) :
    hEq (pathProdOrig (plaquetteToGaugePath g0 g1 g2 g3 P)) P.holonomy.g :=
  have s0 : hEq (hMul hOne P.u4.g) P.u4.g := hMul_one_left P.u4.g
  have s1 : hEq (hMul (hMul hOne P.u4.g) P.u3.g) (hMul P.u4.g P.u3.g) :=
    hMul_congr s0 (hEq_refl P.u3.g)
  have s2 : hEq (hMul (hMul (hMul hOne P.u4.g) P.u3.g) P.u2.g) (hMul P.u4.g (hMul P.u3.g P.u2.g)) :=
    hEq_trans (hMul_congr s1 (hEq_refl P.u2.g)) (hMul_assoc P.u4.g P.u3.g P.u2.g)
  have s3 : hEq (hMul (hMul (hMul (hMul hOne P.u4.g) P.u3.g) P.u2.g) P.u1.g)
                (hMul (hMul P.u4.g (hMul P.u3.g P.u2.g)) P.u1.g) :=
    hMul_congr s2 (hEq_refl P.u1.g)
  have s4 : hEq (hMul (hMul P.u4.g (hMul P.u3.g P.u2.g)) P.u1.g)
                (hMul P.u4.g (hMul P.u3.g (hMul P.u2.g P.u1.g))) :=
    hEq_trans (hMul_assoc P.u4.g (hMul P.u3.g P.u2.g) P.u1.g)
              (hMul_congr (hEq_refl P.u4.g) (hMul_assoc P.u3.g P.u2.g P.u1.g))
  hEq_trans s3 s4

theorem plaquetteToGaugePath_trans (g0 g1 g2 g3 : SpinFrame) (P : Plaquette) :
    hEq (pathProdTrans (plaquetteToGaugePath g0 g1 g2 g3 P))
        (gaugeTransformPlaquette g0 g1 g2 g3 P).holonomy.g :=
  let P' := gaugeTransformPlaquette g0 g1 g2 g3 P
  have s0 : hEq (hMul hOne P'.u4.g) P'.u4.g := hMul_one_left P'.u4.g
  have s1 : hEq (hMul (hMul hOne P'.u4.g) P'.u3.g) (hMul P'.u4.g P'.u3.g) :=
    hMul_congr s0 (hEq_refl P'.u3.g)
  have s2 : hEq (hMul (hMul (hMul hOne P'.u4.g) P'.u3.g) P'.u2.g) (hMul P'.u4.g (hMul P'.u3.g P'.u2.g)) :=
    hEq_trans (hMul_congr s1 (hEq_refl P'.u2.g)) (hMul_assoc P'.u4.g P'.u3.g P'.u2.g)
  have s3 : hEq (hMul (hMul (hMul (hMul hOne P'.u4.g) P'.u3.g) P'.u2.g) P'.u1.g)
                (hMul (hMul P'.u4.g (hMul P'.u3.g P'.u2.g)) P'.u1.g) :=
    hMul_congr s2 (hEq_refl P'.u1.g)
  have s4 : hEq (hMul (hMul P'.u4.g (hMul P'.u3.g P'.u2.g)) P'.u1.g)
                (hMul P'.u4.g (hMul P'.u3.g (hMul P'.u2.g P'.u1.g))) :=
    hEq_trans (hMul_assoc P'.u4.g (hMul P'.u3.g P'.u2.g) P'.u1.g)
              (hMul_congr (hEq_refl P'.u4.g) (hMul_assoc P'.u3.g P'.u2.g P'.u1.g))
  hEq_trans s3 s4

theorem plaquette_gauge_invariant (g0 g1 g2 g3 : SpinFrame) (P : Plaquette) :
    qEq (gaugeTransformPlaquette g0 g1 g2 g3 P).action P.action :=
  let loop := plaquetteToGaugePath g0 g1 g2 g3 P
  have h1 : qEq (gaugeTransformPlaquette g0 g1 g2 g3 P).action (wilsonAction (pathProdTrans loop)) :=
    qSub_congr (qEq_refl qOne) (hEq_w (hEq_symm (plaquetteToGaugePath_trans g0 g1 g2 g3 P)))
  have h2 : qEq (wilsonAction (pathProdTrans loop)) (wilsonAction (pathProdOrig loop)) :=
    natural_iso_preserves_wilson_action loop
  have h3 : qEq (wilsonAction (pathProdOrig loop)) P.action :=
    qSub_congr (qEq_refl qOne) (hEq_w (plaquetteToGaugePath_orig g0 g1 g2 g3 P))
  qEq_trans h1 (qEq_trans h2 h3)

theorem plaquette_action_nonneg (P : Plaquette) : qNonneg P.action :=
  wilson_action_nonneg P.holonomy.g P.holonomy.unit

theorem plaquette_zero_action_forces_flat (P : Plaquette) (hZ : qEq P.action qZero) :
    hEq P.holonomy.g hOne :=
  have hDist0 : qEq (hNormSq (hSub P.holonomy.g hOne)) qZero :=
    qEq_trans (wilson_dist_sq_eq_two_action P.holonomy.g P.holonomy.unit)
      (qEq_trans (qMul_congr (qEq_refl qTwo) hZ) (qMul_zero_right qTwo))
  have hSub0 : hEq (hSub P.holonomy.g hOne) hZero := hNormSq_eq_zero_imp_zero hDist0
  match hSub0 with
  | .intro hw (.intro hx (.intro hy hz)) =>
    PAnd.intro (qEq_of_sub_zero hw)
      (PAnd.intro (qEq_of_sub_zero hx) (PAnd.intro (qEq_of_sub_zero hy) (qEq_of_sub_zero hz)))

def commPlaquette (a b : SpinFrame) : Plaquette :=
  ⟨a, b, spinFrame_dag a, spinFrame_dag b⟩

def sfI : SpinFrame := ⟨hI, .refl⟩
def sfJ : SpinFrame := ⟨hJ, .refl⟩
def sfK : SpinFrame := ⟨hK, .refl⟩
def sfHurwitz : SpinFrame := ⟨hurwitzHalf, hurwitz_half_spin_is_unit⟩
def sfNegOne : SpinFrame := ⟨hNeg hOne, .refl⟩

theorem su2_comm_plaquette_holonomy :
    hEq (commPlaquette sfI sfJ).holonomy.g (hNeg hOne) :=
  PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl))

theorem su2_comm_plaquette_action_eq_two :
    qEq (commPlaquette sfI sfJ).action qTwo :=
  .refl

theorem su2_comm_plaquette_nonzero_action :
    qPos (commPlaquette sfI sfJ).action :=
  qLt_rw (qEq_refl qZero) (qEq_symm su2_comm_plaquette_action_eq_two) qPos_two

def IsU1Slice (q : HQ) : Prop := PAnd (qEq q.y qZero) (qEq q.z qZero)

theorem u1_mul_comm (a b : HQ) (ha : IsU1Slice a) (hb : IsU1Slice b) :
    hEq (hMul a b) (hMul b a) :=
  match ha, hb with
  | .intro hay haz, .intro hby hbz =>
    have mulZ : ∀ u v : Q, qEq v qZero → qEq (qMul u v) qZero := fun u _ hv =>
      qEq_trans (qMul_congr (qEq_refl u) hv) (qMul_zero_right u)
    have mulZL : ∀ u v : Q, qEq u qZero → qEq (qMul u v) qZero := fun _ v hu =>
      qEq_trans (qMul_congr hu (qEq_refl v)) (qMul_zero_left v)
    have subZ : ∀ u v : Q, qEq v qZero → qEq (qSub u v) u := fun u _ hv =>
      qEq_trans (qSub_congr (qEq_refl u) hv) (qAdd_zero_right u)
    have hwL : qEq (hMul a b).w (qSub (qMul a.w b.w) (qMul a.x b.x)) :=
      qEq_trans (subZ _ _ (mulZ a.z b.z hbz)) (subZ _ _ (mulZ a.y b.y hby))
    have hwR : qEq (hMul b a).w (qSub (qMul b.w a.w) (qMul b.x a.x)) :=
      qEq_trans (subZ _ _ (mulZ b.z a.z haz)) (subZ _ _ (mulZ b.y a.y hay))
    have hw : qEq (hMul a b).w (hMul b a).w :=
      qEq_trans hwL (qEq_trans (qSub_congr (qMul_comm a.w b.w) (qMul_comm a.x b.x)) (qEq_symm hwR))
    have hxL : qEq (hMul a b).x (qAdd (qMul a.w b.x) (qMul a.x b.w)) :=
      qEq_trans (subZ _ _ (mulZ a.z b.y hby))
        (qEq_trans (qAdd_congr (qEq_refl _) (mulZL a.y b.z hay)) (qAdd_zero_right _))
    have hxR : qEq (hMul b a).x (qAdd (qMul b.w a.x) (qMul b.x a.w)) :=
      qEq_trans (subZ _ _ (mulZ b.z a.y hay))
        (qEq_trans (qAdd_congr (qEq_refl _) (mulZL b.y a.z hby)) (qAdd_zero_right _))
    have hx : qEq (hMul a b).x (hMul b a).x :=
      qEq_trans hxL
        (qEq_trans (qAdd_congr (qMul_comm a.w b.x) (qMul_comm a.x b.w))
          (qEq_trans (qAdd_comm _ _) (qEq_symm hxR)))
    have addZZ : ∀ u v : Q, qEq u qZero → qEq v qZero → qEq (qAdd u v) qZero := fun _ _ hu hv =>
      qEq_trans (qAdd_congr hu hv) (qAdd_zero_right qZero)
    have subZZ : ∀ u v : Q, qEq u qZero → qEq v qZero → qEq (qSub u v) qZero := fun _ _ hu hv =>
      qEq_trans (qSub_congr hu hv) (qAdd_neg_self qZero)
    have hyA : qEq (hMul a b).y qZero :=
      addZZ _ _ (subZZ _ _ (addZZ _ _ (mulZ a.w b.y hby) (mulZL a.y b.w hay)) (mulZ a.x b.z hbz)) (mulZL a.z b.x haz)
    have hyB : qEq (hMul b a).y qZero :=
      addZZ _ _ (subZZ _ _ (addZZ _ _ (mulZ b.w a.y hay) (mulZL b.y a.w hby)) (mulZ b.x a.z haz)) (mulZL b.z a.x hbz)
    have hzA : qEq (hMul a b).z qZero :=
      subZZ _ _ (addZZ _ _ (addZZ _ _ (mulZ a.w b.z hbz) (mulZL a.z b.w haz)) (mulZ a.x b.y hby)) (mulZL a.y b.x hay)
    have hzB : qEq (hMul b a).z qZero :=
      subZZ _ _ (addZZ _ _ (addZZ _ _ (mulZ b.w a.z haz) (mulZL b.z a.w hbz)) (mulZ b.x a.y hay)) (mulZL b.y a.x hby)
    PAnd.intro hw (PAnd.intro hx (PAnd.intro (qEq_trans hyA (qEq_symm hyB)) (qEq_trans hzA (qEq_symm hzB))))

theorem barrier1_abelian_commutator_flat (a b : SpinFrame)
    (ha : IsU1Slice a.g) (hb : IsU1Slice b.g) :
    PAnd (hEq (commPlaquette a b).holonomy.g hOne)
         (qEq (commPlaquette a b).action qZero) :=
  have hStep1 : hEq (hMul (hConj a.g) (hMul b.g a.g)) b.g :=
    hEq_trans (hMul_congr (hEq_refl (hConj a.g)) (u1_mul_comm b.g a.g hb ha))
      (hEq_trans (hEq_symm (hMul_assoc (hConj a.g) a.g b.g))
        (hEq_trans (hMul_congr (hConj_mul_unit a.g a.unit) (hEq_refl b.g)) (hMul_one_left b.g)))
  have hHol : hEq (commPlaquette a b).holonomy.g hOne :=
    hEq_trans (hMul_congr (hEq_refl (hConj b.g)) hStep1) (hConj_mul_unit b.g b.unit)
  have hAct : qEq (commPlaquette a b).action qZero :=
    qEq_trans (qSub_congr (qEq_refl qOne) (hEq_w hHol)) (qAdd_neg_self qOne)
  PAnd.intro hHol hAct

theorem barrier1_abelian_massless_refutes_gap :
    PAnd ((k : N) → qPos (qOfPos (unitFrac k)))
         (PNot (PExists fun Δ : Q => PAnd (qPos Δ) ((k : N) → qLe Δ (qOfPos (unitFrac k))))) :=
  PAnd.intro
    (fun k => qPos_ofPos (unitFrac k))
    (fun hGap =>
      match hGap with
      | .intro Δ (.intro hΔ hBound) =>
        qLt_not_le (archimedean_unitFrac_lt Δ hΔ) (hBound Δ.den))

-- ============================================================================
-- 3. Pillar 2 & 3 Primitives & Barriers 2–3: Rank-1 & Renormalization Towers
-- ============================================================================

theorem spinFrame_act_mul (g : SpinFrame) (u v : HQ) :
    hEq (hMul (spinFrame_act g u) (spinFrame_act g v))
        (spinFrame_act g (hMul u v)) :=
  have inner : hEq (hMul (hConj g.g) (hMul (hMul g.g v) (hConj g.g))) (hMul v (hConj g.g)) :=
    have s1 := hEq_symm (hMul_assoc (hConj g.g) (hMul g.g v) (hConj g.g))
    have s2 := hMul_congr
                 (hEq_trans (hEq_symm (hMul_assoc (hConj g.g) g.g v))
                   (hEq_trans (hMul_congr (hConj_mul_unit g.g g.unit) (hEq_refl v)) (hMul_one_left v)))
                 (hEq_refl (hConj g.g))
    hEq_trans s1 s2
  have sA := hMul_assoc (hMul g.g u) (hConj g.g) (spinFrame_act g v)
  have sB := hMul_congr (hEq_refl (hMul g.g u)) inner
  have sC := hEq_symm (hMul_assoc (hMul g.g u) v (hConj g.g))
  have sD := hMul_congr (hMul_assoc g.g u v) (hEq_refl (hConj g.g))
  hEq_trans sA (hEq_trans sB (hEq_trans sC sD))

theorem spinFrame_act_preserves_dot3 (g : SpinFrame) (u v : HQ)
    (hu : IsPureSpin u) (hv : IsPureSpin v) :
    qEq (dot3 (spinFrame_act g u) (spinFrame_act g v)) (dot3 u v) :=
  have hu' : IsPureSpin (spinFrame_act g u) := rotateSpinAxis_pure g.g u g.unit hu
  have hv' : IsPureSpin (spinFrame_act g v) := rotateSpinAxis_pure g.g v g.unit hv
  have hNegEq : qEq (qNeg (dot3 (spinFrame_act g u) (spinFrame_act g v))) (qNeg (dot3 u v)) :=
    have e1 := qEq_symm (pure_mul_w_eq_neg_dot3 (spinFrame_act g u) (spinFrame_act g v) hu' hv')
    have e2 := hEq_w (spinFrame_act_mul g u v)
    have e3 := hRe_conj_invariant g.g (hMul u v) g.unit
    have e4 := pure_mul_w_eq_neg_dot3 u v hu hv
    qEq_trans e1 (qEq_trans e2 (qEq_trans e3 e4))
  qEq_trans (qEq_symm (qNeg_neg _)) (qEq_trans (qNeg_congr hNegEq) (qNeg_neg _))

theorem spinFrame_act_preserves_alignPhi (g : SpinFrame) (u v : HQ)
    (hu : IsPureSpin u) (hv : IsPureSpin v) :
    qEq (alignPhi (spinFrame_act g u) (spinFrame_act g v)) (alignPhi u v) :=
  qSub_congr (qEq_refl qOne) (spinFrame_act_preserves_dot3 g u v hu hv)

structure Rank1Trajectory : Type where
  drive : N → SpinFrame

def rank1Evolve (T : Rank1Trajectory) : N → HQ → HQ
  | .zero, u => u
  | .succ t, u => spinFrame_act (T.drive t) (rank1Evolve T t u)

theorem rank1Evolve_pure (T : Rank1Trajectory) (u : HQ) (hu : IsPureSpin u) :
    (t : N) → IsPureSpin (rank1Evolve T t u)
  | .zero => hu
  | .succ t => rotateSpinAxis_pure (T.drive t).g (rank1Evolve T t u) (T.drive t).unit (rank1Evolve_pure T u hu t)

theorem barrier2_rank1_rigid_crystal (T : Rank1Trajectory) (u v : HQ)
    (hu : IsPureSpin u) (hv : IsPureSpin v) :
    (t : N) → qEq (alignPhi (rank1Evolve T t u) (rank1Evolve T t v)) (alignPhi u v)
  | .zero => qEq_refl (alignPhi u v)
  | .succ t =>
    qEq_trans
      (spinFrame_act_preserves_alignPhi (T.drive t) (rank1Evolve T t u) (rank1Evolve T t v)
        (rank1Evolve_pure T u hu t) (rank1Evolve_pure T v hv t))
      (barrier2_rank1_rigid_crystal T u v hu hv t)

theorem barrier2_rank1_forbids_cluster_separation (T : Rank1Trajectory) (u v : HQ)
    (hu : IsPureSpin u) (hv : IsPureSpin v) (t : N) :
    PNot (qPos (qSub (alignPhi (rank1Evolve T t u) (rank1Evolve T t v)) (alignPhi u v))) :=
  fun hPos =>
    have hZero : qEq (qSub (alignPhi (rank1Evolve T t u) (rank1Evolve T t v)) (alignPhi u v)) qZero :=
      qEq_trans (qSub_congr (barrier2_rank1_rigid_crystal T u v hu hv t) (qEq_refl _)) (qAdd_neg_self _)
    qLt_not_le hPos (qLe_of_eq hZero)

theorem alignPhi_congr {u u' v v' : HQ} (hu : hEq u u') (hv : hEq v v') :
    qEq (alignPhi u v) (alignPhi u' v') :=
  match hu, hv with
  | .intro _ (.intro hux (.intro huy huz)), .intro _ (.intro hvx (.intro hvy hvz)) =>
    qSub_congr (qEq_refl qOne)
      (qAdd_congr (qMul_congr hux hvx) (qAdd_congr (qMul_congr huy hvy) (qMul_congr huz hvz)))

theorem nonlinear_two_cluster_breaks_rank1 :
    PAnd (qEq (alignPhi hI hI) qZero)
         (PAnd (qEq (alignPhi (spinFrame_act sfHurwitz hI) (spinFrame_act spinFrame_id hI)) qOne)
               (qPos (alignPhi (spinFrame_act sfHurwitz hI) (spinFrame_act spinFrame_id hI)))) :=
  have h0 : qEq (alignPhi hI hI) qZero := .refl
  have hA : hEq (spinFrame_act sfHurwitz hI) hJ := hurwitz_cycles_i_to_j
  have hB : hEq (spinFrame_act spinFrame_id hI) hI := spinFrame_id_act hI
  have h1 : qEq (alignPhi (spinFrame_act sfHurwitz hI) (spinFrame_act spinFrame_id hI)) qOne :=
    qEq_trans (alignPhi_congr hA hB) .refl
  have hPos1 : qPos qOne := PExists.intro .zero .refl
  PAnd.intro h0 (PAnd.intro h1 (qLt_rw (qEq_refl qZero) (qEq_symm h1) hPos1))

theorem nonlinear_two_cluster_pos :
    qPos (alignPhi (spinFrame_act sfHurwitz hI) (spinFrame_act spinFrame_id hI)) :=
  match nonlinear_two_cluster_breaks_rank1 with
  | .intro _ (.intro _ hPos) => hPos

def equiFunctor_id (C : EquiCat) : EquiFunctor C C :=
  { mapObj := fun A => A
    mapState := fun s => s
    mapHom := fun f => f
    map_id := fun _ s => C.id_apply s
    map_apply := fun _ _ => .refl
    coarse_le := fun s => qLe_refl (C.phi s) }

structure ScaleTower : Type 2 where
  cat : N → EquiCat
  coarse : (k : N) → EquiFunctor (cat (.succ k)) (cat k)
  scaleGap : N → Q
  finite_gap_pos : (k : N) → qPos (scaleGap k)

def towerCoarse (T : ScaleTower) (k : N) : (m : N) → EquiFunctor (T.cat (nAdd k m)) (T.cat k)
  | .zero => equiFunctor_id (T.cat k)
  | .succ m => equiFunctor_comp (towerCoarse T k m) (T.coarse (nAdd k m))

theorem towerCoarse_exergy_monotone (T : ScaleTower) (k m : N)
    {A : (T.cat (nAdd k m)).Obj} (s : (T.cat (nAdd k m)).State A) :
    qLe ((T.cat k).phi ((towerCoarse T k m).mapState s)) ((T.cat (nAdd k m)).phi s) :=
  (towerCoarse T k m).coarse_le s

def HasUniformContinuumGap (T : ScaleTower) : Prop :=
  PExists fun Δ : Q => PAnd (qPos Δ) ((k : N) → qLe Δ (T.scaleGap k))

def vanishingGapTower (L : LogSystem) : ScaleTower :=
  { cat := fun _ => spinExchCat L
    coarse := fun _ => equiFunctor_id (spinExchCat L)
    scaleGap := fun k => qOfPos (unitFrac k)
    finite_gap_pos := fun k => qPos_ofPos (unitFrac k) }

theorem barrier3_finite_gaps_do_not_imply_continuum_gap (L : LogSystem) :
    PAnd ((k : N) → qPos ((vanishingGapTower L).scaleGap k))
         (PNot (HasUniformContinuumGap (vanishingGapTower L))) :=
  barrier1_abelian_massless_refutes_gap

-- ============================================================================
-- 4. Living Construct `X` (`EmergentTower`, `NearsHypothesis`, `LadderBridge`)
-- ============================================================================

/-- Cross-domain Emergent Multi-Scale Tower over `LogSystem` `L`:
    the unified carrier instantiated by Yang-Mills gauge towers, P vs NP search towers,
    and future Millennium ladders. -/
structure EmergentTower (L : LogSystem) : Type 2 where
  tower : ScaleTower
  plaquette : N → Plaquette
  clusterFrameA : N → SpinFrame
  clusterFrameB : N → SpinFrame
  seedAxis : N → HQ
  seedAxis_pure : (k : N) → IsPureSpin (seedAxis k)
  seedAxis_unit : (k : N) → IsUnitSpin (seedAxis k)
  excitedObj : (k : N) → (tower.cat k).Obj
  excitedState : (k : N) → (tower.cat k).State (excitedObj k)
  relaxStep : (k : N) → (tower.cat k).Hom (excitedObj k) (excitedObj k)
  flow : N → EntropyFlowSystem
  wallet : N → PList PlaceSpin

/-- **Near's Hypothesis (`NearsHypothesis`) — Living Construct `X` (v1)**:
    1. Non-Abelian SU(2) curvature (`S_YM > 0`) at every scale (defeating Barrier 1),
    2. Nonlinear multi-cluster emergence (`alignPhi > 0`) + strict Compass erasure on the
       emergent excited/witness sector at every scale (defeating Barrier 2),
    3. Scale-uniform positive gap `γMin > 0` and SDPI contraction `ηMax < 1` across ALL scales
       (defeating Barrier 3). -/
structure NearsHypothesis (L : LogSystem) (T : EmergentTower L) : Prop where
  nonAbelianCurvature : (k : N) → qPos (T.plaquette k).action
  breaksRank1 : (k : N) →
    qPos (alignPhi (spinFrame_act (T.clusterFrameA k) (T.seedAxis k))
                   (spinFrame_act (T.clusterFrameB k) (T.seedAxis k)))
  excitedStrictErasure : (k : N) →
    qLt ((T.tower.cat k).phi ((T.tower.cat k).apply (T.relaxStep k) (T.excitedState k)))
        ((T.tower.cat k).phi (T.excitedState k))
  uniformScaleBound :
    PExists fun γMin : PosQ =>
    PExists fun ηMax : PosQ =>
      PAnd (qLt (qOfPos ηMax) qOne)
        ((k : N) →
          PAnd (qLe (qOfPos γMin) (T.tower.scaleGap k))
            (PAnd (AllGammaGe (qOfPos γMin) (T.wallet k))
                  (posLe (T.flow k).eta ηMax)))

/-- Standard 3-slot interface every problem ladder fills to plug into `NearsHypothesis`:
    `NearsHypothesis L T → TopRung → TargetRung`. -/
structure LadderBridge (L : LogSystem) (T : EmergentTower L) : Type 1 where
  TopRung : Prop
  TargetRung : Prop
  top_implies_target : TopRung → TargetRung
  x_implies_top : NearsHypothesis L T → TopRung

theorem LadderBridge.x_implies_target {L : LogSystem} {T : EmergentTower L}
    (B : LadderBridge L T) (hNH : NearsHypothesis L T) : B.TargetRung :=
  B.top_implies_target (B.x_implies_top hNH)

-- Core unconditional consequences of `NearsHypothesis`:

theorem nears_implies_uniform_scale_gap {L : LogSystem} {T : EmergentTower L}
    (hNH : NearsHypothesis L T) : HasUniformContinuumGap T.tower :=
  match hNH.uniformScaleBound with
  | .intro γMin (.intro _ (.intro _ hAll)) =>
    PExists.intro (qOfPos γMin)
      (PAnd.intro (qPos_ofPos γMin) (fun k => match hAll k with | .intro hGap _ => hGap))

theorem nears_implies_gauge_invariant_curvature {L : LogSystem} {T : EmergentTower L}
    (hNH : NearsHypothesis L T) (k : N) (g0 g1 g2 g3 : SpinFrame) :
    qPos (gaugeTransformPlaquette g0 g1 g2 g3 (T.plaquette k)).action :=
  qLt_rw (qEq_refl qZero) (qEq_symm (plaquette_gauge_invariant g0 g1 g2 g3 (T.plaquette k)))
    (hNH.nonAbelianCurvature k)

theorem nears_refutes_rank1_explanation {L : LogSystem} {T : EmergentTower L}
    (hNH : NearsHypothesis L T) (k : N) (R : Rank1Trajectory) (t : N) :
    PNot (PAnd (hEq (spinFrame_act (T.clusterFrameA k) (T.seedAxis k)) (rank1Evolve R t (T.seedAxis k)))
               (hEq (spinFrame_act (T.clusterFrameB k) (T.seedAxis k)) (rank1Evolve R t (T.seedAxis k)))) :=
  fun hMatch =>
    match hMatch with
    | .intro hA hB =>
      have hPhiEq : qEq (alignPhi (spinFrame_act (T.clusterFrameA k) (T.seedAxis k))
                                  (spinFrame_act (T.clusterFrameB k) (T.seedAxis k)))
                        qZero :=
        qEq_trans (alignPhi_congr hA hB)
          (qEq_trans
            (barrier2_rank1_rigid_crystal R (T.seedAxis k) (T.seedAxis k)
              (T.seedAxis_pure k) (T.seedAxis_pure k) t)
            (pure_unit_alignPhi_self (T.seedAxis k) (T.seedAxis_pure k) (T.seedAxis_unit k)))
      qLt_not_le (hNH.breaksRank1 k) (qLe_of_eq hPhiEq)

theorem nears_implies_uniform_log_sobolev {L : LogSystem} {T : EmergentTower L}
    (hNH : NearsHypothesis L T) :
    PExists fun Δ : Q =>
      PAnd (qPos Δ)
        ((k : N) →
          qLe (qAdd (qMul Δ (adelicNegentropy L (T.wallet k)))
                    (qMul Δ (qMul qHalf (adelicRadiusSqSum (T.wallet k)))))
              (adelicDissipation L (T.wallet k))) :=
  match hNH.uniformScaleBound with
  | .intro γMin (.intro _ (.intro _ hAll)) =>
    PExists.intro (qOfPos γMin)
      (PAnd.intro (qPos_ofPos γMin)
        (fun k =>
          match hAll k with
          | .intro _ (.intro hWallet _) =>
            adelic_wallet_global_log_sobolev L (qOfPos γMin) (qNonneg_ofPos γMin)
              (T.wallet k) hWallet))

theorem nears_implies_uniform_sdpi_decay {L : LogSystem} {T : EmergentTower L}
    (hNH : NearsHypothesis L T) :
    PExists fun ηMax : PosQ =>
      PAnd (qLt (qOfPos ηMax) qOne)
        (PAnd ((t : N) → qLt (qOfPos (posPow ηMax (.succ t))) (qOfPos (posPow ηMax t)))
              ((k t : N) → (p : (T.flow k).Dist) →
                qLe ((T.flow k).klToEq (iterFlow (T.flow k) t p))
                    (qMul (qOfPos (posPow ηMax t)) ((T.flow k).klToEq p)))) :=
  match hNH.uniformScaleBound with
  | .intro _ (.intro ηMax (.intro hEtaLt1 hAll)) =>
    PExists.intro ηMax
      (PAnd.intro hEtaLt1
        (PAnd.intro (fun t => posPow_strict_decay hEtaLt1 t)
          (fun k t p =>
            match hAll k with
            | .intro _ (.intro _ hEta) =>
              have hScaleDecay := sdpi_exponential_decay (T.flow k) p t
              have hPowLe : qLe (qOfPos (posPow (T.flow k).eta t)) (qOfPos (posPow ηMax t)) :=
                qLe_of_posLe (posPow_mono hEta t)
              qLe_trans hScaleDecay (qLe_mul_nonneg hPowLe ((T.flow k).kl_nonneg p)))))

theorem nears_implies_irreversible_erasure {L : LogSystem} {T : EmergentTower L}
    (hNH : NearsHypothesis L T) (k : N) :
    PNot (PExists fun inv : (T.tower.cat k).Hom (T.excitedObj k) (T.excitedObj k) =>
      (x : (T.tower.cat k).State (T.excitedObj k)) →
        PEq ((T.tower.cat k).apply inv ((T.tower.cat k).apply (T.relaxStep k) x)) x) :=
  strict_erasure_forbids_inverse (T.tower.cat k) (T.relaxStep k) (T.excitedState k)
    (hNH.excitedStrictErasure k)

theorem nears_multi_scale_monotone {L : LogSystem} (T : EmergentTower L)
    (k m : N) {A : (T.tower.cat (nAdd k m)).Obj} (s : (T.tower.cat (nAdd k m)).State A) :
    qLe ((T.tower.cat k).phi ((towerCoarse T.tower k m).mapState s))
        ((T.tower.cat (nAdd k m)).phi s) :=
  towerCoarse_exergy_monotone T.tower k m s

-- ============================================================================
-- 5. Shared Hurwitz-Hecke Pure-Spin Flows & Adelic Wallets (Non-Vacuity Base)
-- ============================================================================

structure PureSpin : Type where
  vec : HQ
  pure : IsPureSpin vec

def posNinth : PosQ := posMul posThird posThird
def posTwoHundredTwentyFifth : PosQ := posMul posFifteenth posFifteenth

theorem hecke3_pure_is_pure (v : HQ) (hp : IsPureSpin v) : IsPureSpin (hecke3 v) :=
  match hecke3_contracts_pure_spin v hp with
  | .intro hw _ =>
    qEq_trans hw (qEq_trans (qMul_congr (qEq_refl qNegThird) hp) (qMul_zero_right qNegThird))

theorem hecke5_pure_is_pure (v : HQ) (hp : IsPureSpin v) : IsPureSpin (hecke5 v) :=
  match hecke5_contracts_pure_spin v hp with
  | .intro hw _ =>
    qEq_trans hw (qEq_trans (qMul_congr (qEq_refl qNegFifteenth) hp) (qMul_zero_right qNegFifteenth))

def hecke3PureFlow : EntropyFlowSystem :=
  { Dist := PureSpin
    step := fun v => ⟨hecke3 v.vec, hecke3_pure_is_pure v.vec v.pure⟩
    klToEq := fun v => hNormSq v.vec
    kl_nonneg := fun v => hNormSq_nonneg v.vec
    eta := posNinth
    erasure_rate := fun v =>
      have hEq1 : qEq (hNormSq (hecke3 v.vec)) (qMul (qSq qNegThird) (hNormSq v.vec)) :=
        qEq_trans (hNormSq_congr (hecke3_contracts_pure_spin v.vec v.pure))
                  (hNormSq_scale qNegThird v.vec)
      have hSq : qEq (qSq qNegThird) (qOfPos posNinth) :=
        qEq_trans (qMul_neg_neg qThird qThird) (qEq_symm (qOfPos_mul posThird posThird))
      qLe_of_eq (qEq_trans hEq1 (qMul_congr hSq (qEq_refl (hNormSq v.vec)))) }

def hecke5PureFlow : EntropyFlowSystem :=
  { Dist := PureSpin
    step := fun v => ⟨hecke5 v.vec, hecke5_pure_is_pure v.vec v.pure⟩
    klToEq := fun v => hNormSq v.vec
    kl_nonneg := fun v => hNormSq_nonneg v.vec
    eta := posTwoHundredTwentyFifth
    erasure_rate := fun v =>
      have hEq1 : qEq (hNormSq (hecke5 v.vec)) (qMul (qSq qNegFifteenth) (hNormSq v.vec)) :=
        qEq_trans (hNormSq_congr (hecke5_contracts_pure_spin v.vec v.pure))
                  (hNormSq_scale qNegFifteenth v.vec)
      have hSq : qEq (qSq qNegFifteenth) (qOfPos posTwoHundredTwentyFifth) :=
        qEq_trans (qMul_neg_neg qFifteenth qFifteenth)
                  (qEq_symm (qOfPos_mul posFifteenth posFifteenth))
      qLe_of_eq (qEq_trans hEq1 (qMul_congr hSq (qEq_refl (hNormSq v.vec)))) }

inductive ScaleParity : Type where
  | even : ScaleParity
  | odd : ScaleParity

def scaleParity : N → ScaleParity
  | .zero => .even
  | .succ k => match scaleParity k with | .even => .odd | .odd => .even

def parityHeckeFlow : ScaleParity → EntropyFlowSystem
  | .even => hecke3PureFlow
  | .odd => hecke5PureFlow

def alternatingHeckeFlow (k : N) : EntropyFlowSystem :=
  parityHeckeFlow (scaleParity k)

def parityScaleGap : ScaleParity → Q
  | .even => qThird
  | .odd => qHalf

theorem parityScaleGap_pos : (p : ScaleParity) → qPos (parityScaleGap p)
  | .even => qPos_ofPos posThird
  | .odd => qPos_half

theorem posFifteenth_le_posThird : posLe posFifteenth posThird :=
  PExists.intro n12 .refl

theorem posTwoHundredTwentyFifth_le_posNinth : posLe posTwoHundredTwentyFifth posNinth :=
  posLe_mul_le posFifteenth_le_posThird posFifteenth_le_posThird

theorem posNinth_lt_one : qLt (qOfPos posNinth) qOne :=
  PExists.intro n7 .refl

theorem parityHeckeFlow_eta_le : (p : ScaleParity) → posLe (parityHeckeFlow p).eta posNinth
  | .even => posLe_refl posNinth
  | .odd => posTwoHundredTwentyFifth_le_posNinth

theorem qThird_le_qHalf : qLe qThird qHalf :=
  PExists.intro n1 .refl

theorem parityScaleGap_ge_third : (p : ScaleParity) → qLe qThird (parityScaleGap p)
  | .even => qLe_refl qThird
  | .odd => qThird_le_qHalf

def hurwitzWallet : N → PList PlaceSpin
  | .zero => .cons ⟨testOrderedSpin, qThird⟩ (.cons ⟨heatDeathSpin, qOne⟩ .nil)
  | .succ k => .cons ⟨testOrderedSpin, qThird⟩ (hurwitzWallet k)

theorem hurwitzWallet_allGammaGe : (k : N) → AllGammaGe qThird (hurwitzWallet k)
  | .zero =>
    have hThirdLeOne : qLe qThird qOne := PExists.intro n2 .refl
    PAnd.intro (qLe_refl qThird) (PAnd.intro hThirdLeOne PTrue.intro)
  | .succ k =>
    PAnd.intro (qLe_refl qThird) (hurwitzWallet_allGammaGe k)

end Near
