prelude
import ToN.Kernel.Primes

/-!
# Theory of N (`ToN`) — Kernel Pillar 2: Time (`ToN/Kernel/Time.lean`)

**Time Equidynamics** (Balance + Squeeze-to-0 + Continuous `dt² = 0` Calculus + Compass of Time):
  1. Continuous `dt² = 0` Dual Quaternions (`DualHQ`), infinitesimal `SU(2)` rotations,
     `d/dt (U(dt) A U(dt)†) = [Ω, A]`, `d/dt ‖A‖² = 0`, and **The Compass of Time**
     (`Ω · V = -⟨Ω, V⟩ · 1 + ½ [Ω, V]`).
  2. Constructive Squeeze-to-0 (`BracketLimit`) & `EquiCalculus` (`ln u := ∫₁ᵘ ds/s`),
     **deducing** `LogSystem` (`ln u ≤ u - 1` with equality iff `u = 1`) with zero extra axioms!
  3. Proof by Entropy & Erasure: Gibbs (`D_KL ≥ 0`), Equality-by-Entropy (`D_KL = 0 ⇒ =`),
     Exact Erasure Conservation (`KL_fine = KL_coarse + Erased`), Data Processing, Strict Arrow
     of Time (`no_undo_after_erasure`), Jaynes Boltzmann Optimality & Uniqueness, Weighted AM–GM,
     and Strong Data Processing (`sdpi_exponential_decay`).
  4. Continuous 4D Hurwitz Spin Equidynamics: Modular Clock `Ω_mod = ω(r) · û`,
     `‖[Ω_mod, B]‖² = 4 ω² ‖B‖²`, `d/dt I(r) = ω(r) · ṙ`, Exact Log-Sobolev Balance
     `-d/dt I(r) = γ I(r) + (γ/2) ln(1/(1-r²)) ≥ γ I(r) + (γ/2) r²`, `SU(2)` gauge covariance.
  5. Spin-Ball Structure Formation: `-d/dt Φ_align(u, v) = 2 ‖Ω‖² = 2 Φ (2 - Φ) ≥ 0`.

ZERO Mathlib. ZERO Lean `Prelude`. ZERO custom elaborator. ZERO axioms (`#print axioms = []`).
-/

namespace ToN

-- ============================================================================
-- 1. Continuous `dt² = 0` Dual Quaternions (`DualHQ`) & The Compass of Time
-- ============================================================================

structure DualQ : Type where
  val : Q
  d : Q

def dualQ_add (a b : DualQ) : DualQ := ⟨qAdd a.val b.val, qAdd a.d b.d⟩
def dualQ_mul (a b : DualQ) : DualQ := ⟨qMul a.val b.val, qAdd (qMul a.val b.d) (qMul a.d b.val)⟩

structure DualHQ : Type where
  val : HQ
  d : HQ

def dualH_one : DualHQ := ⟨hOne, hZero⟩
def dualH_const (a : HQ) : DualHQ := ⟨a, hZero⟩
def dualH_conj (X : DualHQ) : DualHQ := ⟨hConj X.val, hConj X.d⟩
def dualH_mul (X Y : DualHQ) : DualHQ :=
  ⟨hMul X.val Y.val, hAdd (hMul X.val Y.d) (hMul X.d Y.val)⟩
def dualH_eq (X Y : DualHQ) : Prop := PAnd (hEq X.val Y.val) (hEq X.d Y.d)

def spinTurn (Ω : HQ) : DualHQ := ⟨hOne, Ω⟩
def spinEvolve (Ω A : HQ) : DualHQ :=
  dualH_mul (dualH_mul (spinTurn Ω) (dualH_const A)) (dualH_conj (spinTurn Ω))

theorem dual_spin_unitary (Ω : HQ) (hPure : IsPureSpin Ω) :
    dualH_eq (dualH_mul (spinTurn Ω) (dualH_conj (spinTurn Ω))) dualH_one :=
  have hVal : hEq (hMul hOne (hConj hOne)) hOne := hMul_one_left (hConj hOne)
  have hD1 := hAdd_congr (hEq_trans (hMul_one_left (hConj Ω)) (hConj_pure_eq_neg Ω hPure)) (hMul_one_right Ω)
  have hNegAdd : ∀ q : HQ, hEq (hAdd (hNeg q) q) hZero := fun q =>
    PAnd.intro (qNeg_add_self q.w) (PAnd.intro (qNeg_add_self q.x) (PAnd.intro (qNeg_add_self q.y) (qNeg_add_self q.z)))
  PAnd.intro hVal (hEq_trans hD1 (hNegAdd Ω))

theorem continuous_spin_precession_eq_commutator (Ω A : HQ) (hPure : IsPureSpin Ω) :
    dualH_eq (spinEvolve Ω A) ⟨A, hComm Ω A⟩ :=
  have pVal : hEq (hMul hOne A) A := hMul_one_left A
  have pD : hEq (hAdd (hMul hOne hZero) (hMul Ω A)) (hMul Ω A) :=
    hEq_trans (hAdd_congr (hMul_zero_right hOne) (hEq_refl (hMul Ω A))) (hAdd_zero_left (hMul Ω A))
  have hVal : hEq (spinEvolve Ω A).val A := hEq_trans (hMul_congr pVal (hEq_refl (hConj hOne))) (hMul_one_right A)
  have s1 := hEq_trans (hMul_congr pVal (hConj_pure_eq_neg Ω hPure)) (hMul_neg_right A Ω)
  have s2 := hEq_trans (hMul_congr pD (hEq_refl (hConj hOne))) (hMul_one_right (hMul Ω A))
  have s3 : hEq (hAdd (hNeg (hMul A Ω)) (hMul Ω A)) (hComm Ω A) :=
    PAnd.intro (qAdd_comm _ _) (PAnd.intro (qAdd_comm _ _) (PAnd.intro (qAdd_comm _ _) (qAdd_comm _ _)))
  PAnd.intro hVal (hEq_trans (hAdd_congr s1 s2) s3)

theorem continuous_spin_preserves_scalar (Ω A : HQ) : qEq (hComm Ω A).w qZero :=
  qEq_trans (qSub_congr (hRe_mul_comm Ω A) (qEq_refl (hMul A Ω).w)) (qAdd_neg_self (hMul A Ω).w)

theorem hRe_comm_mul_conj_zero (Ω A : HQ) : qEq (hMul (hComm Ω A) (hConj A)).w qZero :=
  have eDist : qEq (hMul (hComm Ω A) (hConj A)).w (qSub (hMul (hMul Ω A) (hConj A)).w (hMul (hMul A Ω) (hConj A)).w) :=
    hEq_w (hMul_sub_left (hMul Ω A) (hMul A Ω) (hConj A))
  have eT1 : qEq (hMul (hMul Ω A) (hConj A)).w (qMul (hNormSq A) Ω.w) :=
    have s1 := hMul_assoc Ω A (hConj A)
    have s2 := hEq_trans (hMul_congr (hEq_refl Ω) (hMul_conj_eq_scale_one A))
      (hEq_trans (hMul_scale_right (hNormSq A) Ω hOne) (hScale_congr (qEq_refl _) (hMul_one_right Ω)))
    hEq_w (hEq_trans s1 s2)
  have eT2 : qEq (hMul (hMul A Ω) (hConj A)).w (qMul (hNormSq A) Ω.w) :=
    have s1 := hRe_mul_comm (hMul A Ω) (hConj A)
    have s2 := hEq_w (hEq_symm (hMul_assoc (hConj A) A Ω))
    have s3 := hEq_w (hEq_trans (hMul_congr (hConj_mul_eq_scale_one A) (hEq_refl Ω))
      (hEq_trans (hMul_scale_left (hNormSq A) hOne Ω) (hScale_congr (qEq_refl _) (hMul_one_left Ω))))
    qEq_trans s1 (qEq_trans s2 s3)
  qEq_trans eDist (qEq_trans (qSub_congr eT1 eT2) (qAdd_neg_self (qMul (hNormSq A) Ω.w)))

theorem dualH_normSq_d_zero_of_comm (X : DualHQ) (Ω A : HQ) (hX : dualH_eq X ⟨A, hComm Ω A⟩) :
    qEq (dualH_mul X (dualH_conj X)).d.w qZero :=
  have hReBA := hRe_comm_mul_conj_zero Ω A
  have hReABc : qEq (hMul A (hConj (hComm Ω A))).w qZero :=
    have s1 := hConj_mul A (hConj (hComm Ω A))
    have s2 := hMul_congr (hConj_conj (hComm Ω A)) (hEq_refl (hConj A))
    have hW : qEq (hConj (hMul A (hConj (hComm Ω A)))).w (hMul (hComm Ω A) (hConj A)).w := hEq_w (hEq_trans s1 s2)
    qEq_trans hW hReBA
  match hX with
  | .intro hV hD =>
    qEq_trans (qAdd_congr (hEq_w (hMul_congr hV (hConj_congr hD))) (hEq_w (hMul_congr hD (hConj_congr hV))))
              (qEq_trans (qAdd_congr hReABc hReBA) (qAdd_zero_right qZero))

theorem continuous_spin_preserves_normSq (Ω A : HQ) (hPure : IsPureSpin Ω) :
    qEq (dualH_mul (spinEvolve Ω A) (dualH_conj (spinEvolve Ω A))).d.w qZero :=
  dualH_normSq_d_zero_of_comm (spinEvolve Ω A) Ω A (continuous_spin_precession_eq_commutator Ω A hPure)

theorem pure_mul_w_eq_neg_dot3 (a b : HQ) (ha : IsPureSpin a) (hb : IsPureSpin b) :
    qEq (hMul a b).w (qNeg (dot3 a b)) :=
  have h0 : qEq (qMul a.w b.w) qZero := qEq_trans (qMul_congr ha hb) (qMul_zero_right qZero)
  have s1 := qEq_trans (qSub_congr h0 (qEq_refl (qMul a.x b.x))) (qAdd_zero_left _)
  have s2 := qSub_congr s1 (qEq_refl (qMul a.y b.y))
  have s3 := qEq_trans (qSub_congr s2 (qEq_refl (qMul a.z b.z))) (qAdd_assoc _ _ _)
  qEq_trans s3 (qEq_trans (qAdd_congr (qEq_refl _) (qEq_symm (qNeg_add _ _))) (qEq_symm (qNeg_add _ _)))

-- THE COMPASS OF TIME (`Ω · V = -⟨Ω, V⟩ · 1 + ½ [Ω, V]`):
theorem compass_of_time_split (Ω V : HQ) (hΩ : IsPureSpin Ω) (hV : IsPureSpin V) :
    hEq (hMul Ω V) (hAdd (hScale (qNeg (dot3 Ω V)) hOne) (hScale qHalf (hComm Ω V))) :=
  have hw : qEq (hMul Ω V).w (qAdd (qMul (qNeg (dot3 Ω V)) qOne) (qMul qHalf (hComm Ω V).w)) :=
    have hR := qEq_trans (qAdd_congr (qMul_one_right _)
                 (qEq_trans (qMul_congr (qEq_refl qHalf) (continuous_spin_preserves_scalar Ω V)) (qMul_zero_right qHalf)))
               (qAdd_zero_right _)
    qEq_trans (pure_mul_w_eq_neg_dot3 Ω V hΩ hV) (qEq_symm hR)
  have halfTwo : ∀ t : Q, qEq t (qAdd (qMul (qNeg (dot3 Ω V)) qZero) (qMul qHalf (qAdd t t))) := fun t =>
    have e2 : qEq (qAdd t t) (qMul qTwo t) :=
      qEq_symm (qEq_trans (qAdd_mul_r qOne qOne t) (qAdd_congr (qMul_one_left t) (qMul_one_left t)))
    have eH : qEq (qMul qHalf (qAdd t t)) t :=
      qEq_trans (qMul_congr (qEq_refl qHalf) e2)
        (qEq_trans (qEq_symm (qMul_assoc qHalf qTwo t))
          (qEq_trans (qMul_congr qMul_half_two (qEq_refl t)) (qMul_one_left t)))
    qEq_symm (qEq_trans (qAdd_congr (qMul_zero_right _) eH) (qAdd_zero_left t))
  have z1 : ∀ t : Q, qEq (qMul Ω.w t) qZero := fun t => qEq_trans (qMul_congr hΩ (qEq_refl t)) (qMul_zero_left t)
  have z2 : ∀ t : Q, qEq (qMul t V.w) qZero := fun t => qEq_trans (qMul_congr (qEq_refl t) hV) (qMul_zero_right t)
  have z3 : ∀ t : Q, qEq (qMul V.w t) qZero := fun t => qEq_trans (qMul_congr hV (qEq_refl t)) (qMul_zero_left t)
  have z4 : ∀ t : Q, qEq (qMul t Ω.w) qZero := fun t => qEq_trans (qMul_congr (qEq_refl t) hΩ) (qMul_zero_right t)
  have eOVx : qEq (hMul Ω V).x (qSub (qMul Ω.y V.z) (qMul Ω.z V.y)) :=
    qSub_congr (qEq_trans (qAdd_congr (qEq_trans (qAdd_congr (z1 V.x) (z2 Ω.x)) (qAdd_zero_right qZero)) (qEq_refl _)) (qAdd_zero_left _)) (qEq_refl _)
  have eVOx : qEq (hMul V Ω).x (qNeg (hMul Ω V).x) :=
    have h1 : qEq (hMul V Ω).x (qSub (qMul V.y Ω.z) (qMul V.z Ω.y)) :=
      qSub_congr (qEq_trans (qAdd_congr (qEq_trans (qAdd_congr (z3 Ω.x) (z4 V.x)) (qAdd_zero_right qZero)) (qEq_refl _)) (qAdd_zero_left _)) (qEq_refl _)
    have h2 : qEq (qSub (qMul V.y Ω.z) (qMul V.z Ω.y)) (qNeg (qSub (qMul Ω.y V.z) (qMul Ω.z V.y))) :=
      qEq_symm (qEq_trans (qNeg_add _ _) (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg _))
        (qEq_trans (qAdd_comm _ _) (qSub_congr (qMul_comm Ω.z V.y) (qMul_comm Ω.y V.z)))))
    qEq_trans h1 (qEq_trans h2 (qNeg_congr (qEq_symm eOVx)))
  have hx :=
    have hCx : qEq (hComm Ω V).x (qAdd (hMul Ω V).x (hMul Ω V).x) :=
      qEq_trans (qSub_congr (qEq_refl _) eVOx) (qAdd_congr (qEq_refl _) (qNeg_neg _))
    qEq_trans (halfTwo (hMul Ω V).x) (qAdd_congr (qEq_refl _) (qMul_congr (qEq_refl qHalf) (qEq_symm hCx)))
  have eOVy : qEq (hMul Ω V).y (qSub (qMul Ω.z V.x) (qMul Ω.x V.z)) :=
    qEq_trans (qAdd_congr (qEq_trans (qSub_congr (qEq_trans (qAdd_congr (z1 V.y) (z2 Ω.y)) (qAdd_zero_right qZero)) (qEq_refl _)) (qAdd_zero_left _)) (qEq_refl _)) (qAdd_comm _ _)
  have eVOy : qEq (hMul V Ω).y (qNeg (hMul Ω V).y) :=
    have h1 : qEq (hMul V Ω).y (qSub (qMul V.z Ω.x) (qMul V.x Ω.z)) :=
      qEq_trans (qAdd_congr (qEq_trans (qSub_congr (qEq_trans (qAdd_congr (z3 Ω.y) (z4 V.y)) (qAdd_zero_right qZero)) (qEq_refl _)) (qAdd_zero_left _)) (qEq_refl _)) (qAdd_comm _ _)
    have h2 : qEq (qSub (qMul V.z Ω.x) (qMul V.x Ω.z)) (qNeg (qSub (qMul Ω.z V.x) (qMul Ω.x V.z))) :=
      qEq_symm (qEq_trans (qNeg_add _ _) (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg _))
        (qEq_trans (qAdd_comm _ _) (qSub_congr (qMul_comm Ω.x V.z) (qMul_comm Ω.z V.x)))))
    qEq_trans h1 (qEq_trans h2 (qNeg_congr (qEq_symm eOVy)))
  have hy :=
    have hCy : qEq (hComm Ω V).y (qAdd (hMul Ω V).y (hMul Ω V).y) :=
      qEq_trans (qSub_congr (qEq_refl _) eVOy) (qAdd_congr (qEq_refl _) (qNeg_neg _))
    qEq_trans (halfTwo (hMul Ω V).y) (qAdd_congr (qEq_refl _) (qMul_congr (qEq_refl qHalf) (qEq_symm hCy)))
  have eOVz : qEq (hMul Ω V).z (qSub (qMul Ω.x V.y) (qMul Ω.y V.x)) :=
    qSub_congr (qEq_trans (qAdd_congr (qEq_trans (qAdd_congr (z1 V.z) (z2 Ω.z)) (qAdd_zero_right qZero)) (qEq_refl _)) (qAdd_zero_left _)) (qEq_refl _)
  have eVOz : qEq (hMul V Ω).z (qNeg (hMul Ω V).z) :=
    have h1 : qEq (hMul V Ω).z (qSub (qMul V.x Ω.y) (qMul V.y Ω.x)) :=
      qSub_congr (qEq_trans (qAdd_congr (qEq_trans (qAdd_congr (z3 Ω.z) (z4 V.z)) (qAdd_zero_right qZero)) (qEq_refl _)) (qAdd_zero_left _)) (qEq_refl _)
    have h2 : qEq (qSub (qMul V.x Ω.y) (qMul V.y Ω.x)) (qNeg (qSub (qMul Ω.x V.y) (qMul Ω.y V.x))) :=
      qEq_symm (qEq_trans (qNeg_add _ _) (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg _))
        (qEq_trans (qAdd_comm _ _) (qSub_congr (qMul_comm Ω.y V.x) (qMul_comm Ω.x V.y)))))
    qEq_trans h1 (qEq_trans h2 (qNeg_congr (qEq_symm eOVz)))
  have hz :=
    have hCz : qEq (hComm Ω V).z (qAdd (hMul Ω V).z (hMul Ω V).z) :=
      qEq_trans (qSub_congr (qEq_refl _) eVOz) (qAdd_congr (qEq_refl _) (qNeg_neg _))
    qEq_trans (halfTwo (hMul Ω V).z) (qAdd_congr (qEq_refl _) (qMul_congr (qEq_refl qHalf) (qEq_symm hCz)))
  PAnd.intro hw (PAnd.intro hx (PAnd.intro hy hz))

-- ============================================================================
-- 2. Squeeze-to-0 (`BracketLimit`) & Calculus (`EquiCalculus` ⇒ `LogSystem`)
-- ============================================================================

structure BracketLimit : Type where
  lo : N → Q
  hi : N → Q
  bracket_le : (k : N) → qLe (lo k) (hi k)
  squeeze : (eps : PosQ) → PExists fun k : N => qLt (qSub (hi k) (lo k)) (qOfPos eps)

-- Uniqueness of any rational trapped inside a `BracketLimit` (Squeeze-to-0 proves Equality!):
theorem bracket_limit_unique (B : BracketLimit) (x y : Q)
    (hx : (k : N) → PAnd (qLe (B.lo k) x) (qLe x (B.hi k)))
    (hy : (k : N) → PAnd (qLe (B.lo k) y) (qLe y (B.hi k))) : qEq x y :=
  have noLt : ∀ a b : Q,
      ((k : N) → PAnd (qLe (B.lo k) a) (qLe a (B.hi k))) →
      ((k : N) → PAnd (qLe (B.lo k) b) (qLe b (B.hi k))) → PNot (qLt a b) := fun a b ha hb hlt =>
    -- b - a > 0 ⇒ build PosQ eps = b - a, squeeze hi k - lo k < b - a, contradicting a ≥ lo k, b ≤ hi k!
    have hPosBA : qPos (qSub b a) :=
      have hLe : qNonneg (qSub b a) :=
        have hAB : qLe a b := match hlt with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
        qLe_trans (qLe_of_eq (qEq_symm (qAdd_neg_self a))) (qLe_add_le hAB (qLe_refl (qNeg a)))
      have hNe : PNot (qEq qZero (qSub b a)) := fun hZ =>
        have hEq : qEq b a := qEq_trans (qEq_symm (qSub_add_cancel b a)) (qEq_trans (qAdd_congr (qEq_symm hZ) (qEq_refl a)) (qAdd_zero_left a))
        qLt_not_le hlt (qLe_of_eq hEq)
      qLt_of_le_ne hLe hNe
    let d := qSub b a
    have hLtN : nLt d.num.n d.num.p :=
      have e0 : PEq (nAdd (nMul .zero d.den) (nMul d.num.n n1)) d.num.n :=
        (PEq.congr (fun t => nAdd t _) (nZero_mul d.den)).trans ((nZero_add _).trans (nMul_one d.num.n))
      have e1 : PEq (nAdd (nMul d.num.p n1) (nMul .zero d.den)) d.num.p :=
        (PEq.congr (fun t => nAdd t _) (nMul_one d.num.p)).trans (PEq.congr (nAdd d.num.p) (nZero_mul d.den))
      nLt_rw e0 e1 hPosBA
    match hLtN with
    | .intro m em =>
      let eps : PosQ := ⟨m, d.denM1⟩
      have eEps : qEq (qOfPos eps) d :=
        -- (m+1) * d.den = (d.p - d.n) * d.den  i.e. (m+1)*d.den + d.n*d.den = d.p*d.den!
        have eAdd : PEq (nAdd d.num.n (.succ m)) d.num.p :=
          (nAdd_comm d.num.n (.succ m)).trans
          ((nSucc_add m d.num.n).trans ((PEq.congr N.succ (nAdd_comm m d.num.n)).trans ((nSucc_add d.num.n m).symm.trans em)))
        have eL : PEq (nAdd (nMul (.succ m) d.den) (nMul d.num.n d.den)) (nMul d.num.p d.den) :=
          (nAdd_mul (.succ m) d.num.n d.den).symm.trans
          (PEq.congr (fun t => nMul t d.den) ((nAdd_comm (.succ m) d.num.n).trans eAdd))
        have eR : PEq (nAdd (nMul d.num.p d.den) (nMul .zero d.den)) (nMul d.num.p d.den) :=
          PEq.congr (nAdd _) (nZero_mul d.den)
        eL.trans eR.symm
      match B.squeeze eps with
      | .intro k hk =>
        have hWidthLt : qLt (qSub (B.hi k) (B.lo k)) d := qLt_rw (qEq_refl _) eEps hk
        have hWidthGe : qLe d (qSub (B.hi k) (B.lo k)) :=
          match ha k, hb k with
          | .intro hLoA _, .intro _ hBHi => qSub_le_sub hBHi hLoA
        qLt_not_le hWidthLt hWidthGe
  match qTri x y with
  | .inl hlt => PFalse.elim (noLt x y hx hy hlt)
  | .inr (.inl heq) => heq
  | .inr (.inr hgt) => PFalse.elim (noLt y x hy hx hgt)

-- Pure Calculus Interface `EquiCalculus` (`∫₁ᵘ (1/s) ds`) ⇒ DEDUCES `LogSystem` (`ln u ≤ u - 1`)!
structure LogSystem : Type where
  ln : PosQ → Q
  ln_congr : {x y : PosQ} → posEq x y → qEq (ln x) (ln y)
  ln_one : qEq (ln posOne) qZero
  ln_mul : (x y : PosQ) → qEq (ln (posMul x y)) (qAdd (ln x) (ln y))
  ln_inv : (x : PosQ) → qEq (ln (posInv x)) (qNeg (ln x))
  ln_le_sub_one : (u : PosQ) → qLe (ln u) (qSub (qOfPos u) qOne)
  ln_eq_sub_one_imp_one : (u : PosQ) → qEq (ln u) (qSub (qOfPos u) qOne) → posEq u posOne

structure EquiCalculus : Type where
  intInv : PosQ → Q
  intInv_congr : {x y : PosQ} → posEq x y → qEq (intInv x) (intInv y)
  intInv_one : qEq (intInv posOne) qZero
  intInv_mul : (x y : PosQ) → qEq (intInv (posMul x y)) (qAdd (intInv x) (intInv y))
  intInv_inv : (x : PosQ) → qEq (intInv (posInv x)) (qNeg (intInv x))
  intInv_lt_sub_one : (u : PosQ) → qLt qOne (qOfPos u) → qLt (intInv u) (qSub (qOfPos u) qOne)
  intInv_gt_one_sub_inv : (u : PosQ) → qLt qOne (qOfPos u) → qLt (qSub qOne (qInvPos u)) (intInv u)

def logSystem_of_calculus (C : EquiCalculus) : LogSystem :=
  have hStrictNe : ∀ u : PosQ, PNot (posEq u posOne) → qLt (C.intInv u) (qSub (qOfPos u) qOne) :=
    fun u hNe =>
      match qTri qOne (qOfPos u) with
      | .inl hGt => C.intInv_lt_sub_one u hGt
      | .inr (.inl hEq) => PFalse.elim (hNe (posEq_of_qEq (qEq_symm hEq)))
      | .inr (.inr hLt) =>
        have hInvGt : qLt qOne (qOfPos (posInv u)) :=
          have hDiff : qPos (qSub qOne (qOfPos u)) :=
            have hULe : qLe (qOfPos u) qOne := match hLt with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
            have hLe : qNonneg (qSub qOne (qOfPos u)) := qLe_trans (qLe_of_eq (qEq_symm (qAdd_neg_self (qOfPos u)))) (qLe_add_le hULe (qLe_refl _))
            have hNe0 : PNot (qEq qZero (qSub qOne (qOfPos u))) := fun hZ =>
              hNe (posEq_of_qEq (qEq_symm (qEq_trans (qEq_symm (qSub_add_cancel qOne (qOfPos u)))
                (qEq_trans (qAdd_congr (qEq_symm hZ) (qEq_refl _)) (qAdd_zero_left _)))))
            qLt_of_le_ne hLe hNe0
          have eMul : qEq (qMul (qSub qOne (qOfPos u)) (qInvPos u)) (qSub (qInvPos u) qOne) :=
            qEq_trans (qSub_mul_r qOne (qOfPos u) (qInvPos u))
              (qSub_congr (qMul_one_left _) (qEq_trans (qEq_symm (qOfPos_mul u (posInv u))) (qEq_of_posEq (posInv_cancel u))))
          have hSubPos := qLt_rw (qEq_refl qZero) eMul (qPos_mul_pos hDiff (qPos_ofPos (posInv u)))
          qLt_rw (qEq_refl qOne) (qEq_trans (qAdd_comm qOne _) (qSub_add_cancel (qInvPos u) qOne)) (qLt_add_pos_right (a := qOne) hSubPos)
        have h1 : qLt (qSub qOne (qOfPos u)) (qNeg (C.intInv u)) :=
          qLt_rw (qSub_congr (qEq_refl qOne) (qEq_of_posEq (posEq_refl u))) (C.intInv_inv u) (C.intInv_gt_one_sub_inv (posInv u) hInvGt)
        have hNegDiff : qPos (qSub (qNeg (C.intInv u)) (qSub qOne (qOfPos u))) :=
          have hL := match h1 with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
          have hLe := qLe_trans (qLe_of_eq (qEq_symm (qAdd_neg_self _))) (qLe_add_le hL (qLe_refl _))
          have hNe0 : PNot (qEq qZero (qSub (qNeg (C.intInv u)) (qSub qOne (qOfPos u)))) := fun hZ =>
            qLt_not_le h1 (qLe_of_eq (qEq_trans (qEq_symm (qSub_add_cancel _ _)) (qEq_trans (qAdd_congr (qEq_symm hZ) (qEq_refl _)) (qAdd_zero_left _))))
          qLt_of_le_ne hLe hNe0
        have eRewrite : qEq (qSub (qNeg (C.intInv u)) (qSub qOne (qOfPos u))) (qSub (qSub (qOfPos u) qOne) (C.intInv u)) :=
          qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qNeg_add qOne (qNeg (qOfPos u))) (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg _)) (qAdd_comm _ _)))) (qAdd_comm _ _)
        qLt_rw (qEq_refl _) (qEq_trans (qAdd_comm _ _) (qSub_add_cancel _ _))
          (qLt_add_pos_right (a := C.intInv u) (qLt_rw (qEq_refl qZero) eRewrite hNegDiff))
  { ln := C.intInv
    ln_congr := fun h => C.intInv_congr h
    ln_one := C.intInv_one
    ln_mul := C.intInv_mul
    ln_inv := C.intInv_inv
    ln_le_sub_one := fun u =>
      match qTri qOne (qOfPos u) with
      | .inl hGt => match C.intInv_lt_sub_one u hGt with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
      | .inr (.inl hEq) =>
        have h0 := qEq_trans (C.intInv_congr (posEq_of_qEq (x := u) (y := posOne) (qEq_symm hEq))) C.intInv_one
        have hR0 := qEq_trans (qSub_congr (qEq_symm hEq) (qEq_refl qOne)) (qAdd_neg_self qOne)
        qLe_of_eq (qEq_trans h0 (qEq_symm hR0))
      | .inr (.inr hLt) =>
        have hNe : PNot (posEq u posOne) := fun h => qLt_not_le hLt (qLe_of_eq (qEq_symm (qEq_of_posEq h)))
        match hStrictNe u hNe with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
    ln_eq_sub_one_imp_one := fun u hEq =>
      match qTri qOne (qOfPos u) with
      | .inl hGt => PFalse.elim (qLt_not_le (C.intInv_lt_sub_one u hGt) (qLe_of_eq (qEq_symm hEq)))
      | .inr (.inl hU1) => posEq_of_qEq (x := u) (y := posOne) (qEq_symm hU1)
      | .inr (.inr hLt) =>
        have hNe : PNot (posEq u posOne) := fun h => qLt_not_le hLt (qLe_of_eq (qEq_symm (qEq_of_posEq h)))
        PFalse.elim (qLt_not_le (hStrictNe u hNe) (qLe_of_eq (qEq_symm hEq))) }

theorem ln_div (L : LogSystem) (a b : PosQ) : qEq (L.ln (posDiv a b)) (qSub (L.ln a) (L.ln b)) :=
  qEq_trans (L.ln_mul a (posInv b)) (qAdd_congr (qEq_refl (L.ln a)) (L.ln_inv b))

theorem ln_div_flip (L : LogSystem) (a b : PosQ) : qEq (L.ln (posDiv a b)) (qNeg (L.ln (posDiv b a))) :=
  have eInv : posEq (posDiv a b) (posInv (posDiv b a)) :=
    (PEq.congr (fun t => nMul t (nMul b.num a.den)) (nMul_comm a.num b.den)).trans
    (PEq.congr (nMul (nMul b.den a.num)) (nMul_comm b.num a.den))
  qEq_trans (L.ln_congr eInv) (L.ln_inv (posDiv b a))

-- ============================================================================
-- 3. Proof by Entropy & Erasure (Gibbs, Equality, DPI, Jaynes, AM-GM, SDPI)
-- ============================================================================

structure PairWeight : Type where
  p : PosQ
  q : PosQ

def sumP : PList PairWeight → Q
  | .nil => qZero
  | .cons w ws => qAdd (qOfPos w.p) (sumP ws)

def sumQ : PList PairWeight → Q
  | .nil => qZero
  | .cons w ws => qAdd (qOfPos w.q) (sumQ ws)

def klTerm (L : LogSystem) (p q : PosQ) : Q := qMul (qOfPos p) (L.ln (posDiv p q))
def klGap (L : LogSystem) (p q : PosQ) : Q := qSub (klTerm L p q) (qSub (qOfPos p) (qOfPos q))

def klDiv (L : LogSystem) : PList PairWeight → Q
  | .nil => qZero
  | .cons w ws => qAdd (klTerm L w.p w.q) (klDiv L ws)

def totalGap (L : LogSystem) : PList PairWeight → Q
  | .nil => qZero
  | .cons w ws => qAdd (klGap L w.p w.q) (totalGap L ws)

def AllSlotsEqual : PList PairWeight → Prop
  | .nil => PTrue
  | .cons w ws => PAnd (posEq w.p w.q) (AllSlotsEqual ws)

theorem klGap_nonneg (L : LogSystem) (p q : PosQ) : qNonneg (klGap L p q) :=
  let u := posDiv q p
  have e1 : qEq (qSub qOne (qOfPos u)) (qNeg (qSub (qOfPos u) qOne)) :=
    qEq_symm (qEq_trans (qNeg_add (qOfPos u) qNegOne) (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg qOne)) (qAdd_comm _ qOne)))
  have hStep : qLe (qSub qOne (qOfPos u)) (L.ln (posDiv p q)) :=
    qLe_trans (qLe_of_eq e1) (qLe_trans (qNeg_le_neg (L.ln_le_sub_one u)) (qLe_of_eq (qEq_symm (ln_div_flip L p q))))
  have hMul : qLe (qMul (qOfPos p) (qSub qOne (qOfPos u))) (klTerm L p q) :=
    qLe_trans (qLe_of_eq (qMul_comm (qOfPos p) _)) (qLe_trans (qLe_mul_nonneg hStep (qNonneg_ofPos p)) (qLe_of_eq (qMul_comm _ (qOfPos p))))
  have eExp : qEq (qSub (qOfPos p) (qOfPos q)) (qMul (qOfPos p) (qSub qOne (qOfPos u))) :=
    qEq_symm (qEq_trans (qMul_sub (qOfPos p) qOne (qOfPos u)) (qSub_congr (qMul_one_right (qOfPos p)) (qOfPos_div_cancel p q)))
  qLe_trans (qLe_of_eq (qEq_symm (qAdd_neg_self (qSub (qOfPos p) (qOfPos q)))))
    (qLe_add_le (qLe_trans (qLe_of_eq eExp) hMul) (qLe_refl _))

theorem klGap_eq_zero_imp_eq (L : LogSystem) (p q : PosQ) (hZ : qEq (klGap L p q) qZero) : posEq p q :=
  let u := posDiv q p
  let d := qSub (qOfPos p) (qOfPos q)
  have hTermEq : qEq (klTerm L p q) d :=
    qEq_trans (qEq_symm (qSub_add_cancel (klTerm L p q) d)) (qEq_trans (qAdd_congr hZ (qEq_refl d)) (qAdd_zero_left d))
  have eExp : qEq d (qMul (qOfPos p) (qSub qOne (qOfPos u))) :=
    qEq_symm (qEq_trans (qMul_sub (qOfPos p) qOne (qOfPos u)) (qSub_congr (qMul_one_right (qOfPos p)) (qOfPos_div_cancel p q)))
  have hSub0 := qMul_pos_eq_zero (qPos_ofPos p)
    (qEq_trans (qMul_sub (qOfPos p) _ _) (qEq_trans (qSub_congr (qEq_trans hTermEq eExp) (qEq_refl _)) (qAdd_neg_self _)))
  have hLnPQ : qEq (L.ln (posDiv p q)) (qSub qOne (qOfPos u)) :=
    qEq_trans (qEq_symm (qSub_add_cancel _ _)) (qEq_trans (qAdd_congr hSub0 (qEq_refl _)) (qAdd_zero_left _))
  have eNeg : qEq (qNeg (qSub qOne (qOfPos u))) (qSub (qOfPos u) qOne) :=
    qEq_trans (qNeg_add qOne (qNeg (qOfPos u))) (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg _)) (qAdd_comm _ _))
  have hLnU : qEq (L.ln u) (qSub (qOfPos u) qOne) :=
    qEq_trans (qEq_trans (qEq_symm (qNeg_neg (L.ln u))) (qNeg_congr (qEq_symm (ln_div_flip L p q))))
              (qEq_trans (qNeg_congr hLnPQ) eNeg)
  posEq_symm (posEq_of_div_eq_one (L.ln_eq_sub_one_imp_one u hLnU))

theorem totalGap_eq_kl_sub_diff (L : LogSystem) :
    (ws : PList PairWeight) → qEq (totalGap L ws) (qSub (klDiv L ws) (qSub (sumP ws) (sumQ ws)))
  | .nil => qEq_refl qZero
  | .cons w ws =>
    have eSub : qEq (qAdd (qSub (qOfPos w.p) (qOfPos w.q)) (qSub (sumP ws) (sumQ ws)))
                    (qSub (qAdd (qOfPos w.p) (sumP ws)) (qAdd (qOfPos w.q) (sumQ ws))) :=
      qEq_trans (qAdd4 _ _ _ _) (qAdd_congr (qEq_refl _) (qEq_symm (qNeg_add _ _)))
    have eNeg := qEq_trans (qEq_symm (qNeg_add _ _)) (qNeg_congr eSub)
    qEq_trans (qAdd_congr (qEq_refl _) (totalGap_eq_kl_sub_diff L ws))
      (qEq_trans (qAdd4 _ _ _ _) (qAdd_congr (qEq_refl _) eNeg))

theorem totalGap_nonneg (L : LogSystem) : (ws : PList PairWeight) → qNonneg (totalGap L ws)
  | .nil => qLe_refl qZero
  | .cons w ws => qAdd_nonneg (klGap_nonneg L w.p w.q) (totalGap_nonneg L ws)

theorem gibbs_kl_nonneg (L : LogSystem) (ws : PList PairWeight) (hNorm : qEq (sumP ws) (sumQ ws)) :
    qNonneg (klDiv L ws) :=
  have eDiff0 := qEq_trans (qSub_congr hNorm (qEq_refl (sumQ ws))) (qAdd_neg_self (sumQ ws))
  have eKl := qEq_trans (totalGap_eq_kl_sub_diff L ws) (qEq_trans (qSub_congr (qEq_refl _) eDiff0) (qAdd_zero_right _))
  qLe_trans (totalGap_nonneg L ws) (qLe_of_eq eKl)

theorem totalGap_zero_imp_all_eq (L : LogSystem) :
    (ws : PList PairWeight) → qEq (totalGap L ws) qZero → AllSlotsEqual ws
  | .nil, _ => PTrue.intro
  | .cons w ws, hZ =>
    PAnd.intro
      (klGap_eq_zero_imp_eq L w.p w.q (qAdd_nonneg_eq_zero_left (klGap_nonneg L w.p w.q) (totalGap_nonneg L ws) hZ))
      (totalGap_zero_imp_all_eq L ws (qAdd_nonneg_eq_zero_right (klGap_nonneg L w.p w.q) (totalGap_nonneg L ws) hZ))

theorem proof_of_equality_by_entropy (L : LogSystem) (ws : PList PairWeight)
    (hNorm : qEq (sumP ws) (sumQ ws)) (hZeroKL : qEq (klDiv L ws) qZero) : AllSlotsEqual ws :=
  have eDiff0 := qEq_trans (qSub_congr hNorm (qEq_refl (sumQ ws))) (qAdd_neg_self (sumQ ws))
  totalGap_zero_imp_all_eq L ws
    (qEq_trans (totalGap_eq_kl_sub_diff L ws) (qEq_trans (qSub_congr hZeroKL eDiff0) (qAdd_zero_right qZero)))

-- Exact Erasure Conservation (`KL_fine = KL_coarse + Erased`) & Strict Arrow of Time!
def erasedInfo (L : LogSystem) (p1 q1 p2 q2 : PosQ) : Q :=
  let P := posAdd p1 p2; let Q_ := posAdd q1 q2
  qMul (qOfPos P) (qAdd (klTerm L (posDiv p1 P) (posDiv q1 Q_)) (klTerm L (posDiv p2 P) (posDiv q2 Q_)))

theorem klTerm_scale (L : LogSystem) (w p q : PosQ) :
    qEq (klTerm L (posMul w p) (posMul w q)) (qMul (qOfPos w) (klTerm L p q)) :=
  qEq_trans (qMul_congr (qOfPos_mul w p) (L.ln_congr (posDiv_cancel_left w p q)))
            (qMul_assoc (qOfPos w) (qOfPos p) (L.ln (posDiv p q)))

theorem chain_rule_single_slot (L : LogSystem) (p q P Q_ : PosQ) :
    qEq (qMul (qOfPos P) (klTerm L (posDiv p P) (posDiv q Q_)))
        (qSub (klTerm L p q) (qMul (qOfPos p) (L.ln (posDiv P Q_)))) :=
  have s1 := qEq_trans (qEq_symm (qMul_assoc (qOfPos P) (qOfPos (posDiv p P)) _)) (qMul_congr (qOfPos_div_cancel P p) (qEq_refl _))
  have r1 := qEq_trans (ln_div L (posDiv p P) (posDiv q Q_)) (qSub_congr (ln_div L p P) (ln_div L q Q_))
  have r2 := qEq_trans (qNeg_add (L.ln q) (qNeg (L.ln Q_))) (qAdd_congr (qEq_refl _) (qNeg_neg (L.ln Q_)))
  have r3 := qEq_symm (qEq_trans (qNeg_add (L.ln P) (qNeg (L.ln Q_))) (qAdd_congr (qEq_refl _) (qNeg_neg (L.ln Q_))))
  have eLn := qEq_trans r1 (qEq_trans (qEq_trans (qAdd_congr (qEq_refl _) r2) (qEq_trans (qAdd4 _ _ _ _) (qAdd_congr (qEq_refl _) r3)))
                                      (qSub_congr (qEq_symm (ln_div L p q)) (qEq_symm (ln_div L P Q_))))
  qEq_trans s1 (qEq_trans (qMul_congr (qEq_refl (qOfPos p)) eLn) (qMul_sub (qOfPos p) (L.ln (posDiv p q)) (L.ln (posDiv P Q_))))

theorem exact_erasure_balance (L : LogSystem) (p1 q1 p2 q2 : PosQ) :
    qEq (qAdd (klTerm L p1 q1) (klTerm L p2 q2))
        (qAdd (klTerm L (posAdd p1 p2) (posAdd q1 q2)) (erasedInfo L p1 q1 p2 q2)) :=
  let P := posAdd p1 p2; let Q_ := posAdd q1 q2; let eLnPQ := L.ln (posDiv P Q_)
  have eSumP : qEq (qAdd (qMul (qOfPos p1) eLnPQ) (qMul (qOfPos p2) eLnPQ)) (klTerm L P Q_) :=
    qEq_trans (qEq_symm (qAdd_mul_r (qOfPos p1) (qOfPos p2) eLnPQ)) (qMul_congr (qEq_symm (qOfPos_add p1 p2)) (qEq_refl eLnPQ))
  have eErased : qEq (erasedInfo L p1 q1 p2 q2) (qSub (qAdd (klTerm L p1 q1) (klTerm L p2 q2)) (klTerm L P Q_)) :=
    qEq_trans (qMul_add (qOfPos P) _ _)
      (qEq_trans (qAdd_congr (chain_rule_single_slot L p1 q1 P Q_) (chain_rule_single_slot L p2 q2 P Q_))
        (qEq_trans (qAdd4 _ _ _ _) (qAdd_congr (qEq_refl _) (qEq_trans (qEq_symm (qNeg_add _ _)) (qNeg_congr eSumP)))))
  qEq_symm (qEq_trans (qAdd_congr (qEq_refl (klTerm L P Q_)) eErased)
    (qEq_trans (qAdd_comm _ _) (qSub_add_cancel _ _)))

theorem sumDivOne (a b : PosQ) :
    qEq (qAdd (qOfPos (posDiv a (posAdd a b))) (qAdd (qOfPos (posDiv b (posAdd a b))) qZero)) qOne :=
  let S := posAdd a b
  have h1 := qAdd_congr (qEq_refl (qOfPos (posDiv a S))) (qAdd_zero_right (qOfPos (posDiv b S)))
  have hMul : qEq (qMul (qOfPos S) (qAdd (qOfPos (posDiv a S)) (qOfPos (posDiv b S)))) (qMul (qOfPos S) qOne) :=
    qEq_trans (qMul_add (qOfPos S) _ _)
      (qEq_trans (qAdd_congr (qOfPos_div_cancel S a) (qOfPos_div_cancel S b))
        (qEq_trans (qEq_symm (qOfPos_add a b)) (qEq_symm (qMul_one_right (qOfPos S)))))
  have hSub0 := qMul_pos_eq_zero (qPos_ofPos S)
    (qEq_trans (qMul_sub (qOfPos S) _ qOne) (qEq_trans (qSub_congr hMul (qEq_refl _)) (qAdd_neg_self _)))
  qEq_trans h1 (qEq_trans (qEq_symm (qSub_add_cancel _ qOne)) (qEq_trans (qAdd_congr hSub0 (qEq_refl qOne)) (qAdd_zero_left qOne)))

theorem erasedInfo_nonneg (L : LogSystem) (p1 q1 p2 q2 : PosQ) : qNonneg (erasedInfo L p1 q1 p2 q2) :=
  let P := posAdd p1 p2; let Q_ := posAdd q1 q2
  let ws : PList PairWeight := .cons ⟨posDiv p1 P, posDiv q1 Q_⟩ (.cons ⟨posDiv p2 P, posDiv q2 Q_⟩ .nil)
  have hKL := gibbs_kl_nonneg L ws (qEq_trans (sumDivOne p1 p2) (qEq_symm (sumDivOne q1 q2)))
  have hInner := qLe_trans hKL (qLe_of_eq (qAdd_congr (qEq_refl _) (qAdd_zero_right _)))
  qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_right (qOfPos P))))
    (qLe_trans (qLe_of_eq (qMul_comm (qOfPos P) qZero))
      (qLe_trans (qLe_mul_nonneg hInner (qNonneg_ofPos P)) (qLe_of_eq (qMul_comm _ (qOfPos P)))))

theorem data_processing_merge_le (L : LogSystem) (p1 q1 p2 q2 : PosQ) :
    qLe (klTerm L (posAdd p1 p2) (posAdd q1 q2)) (qAdd (klTerm L p1 q1) (klTerm L p2 q2)) :=
  qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right _)))
    (qLe_trans (qLe_add_le (qLe_refl _) (erasedInfo_nonneg L p1 q1 p2 q2))
               (qLe_of_eq (qEq_symm (exact_erasure_balance L p1 q1 p2 q2))))

theorem strict_erasure_positive (L : LogSystem) (p1 q1 p2 q2 : PosQ)
    (hDiffRatio : PNot (posEq (posMul p1 q2) (posMul p2 q1))) : qPos (erasedInfo L p1 q1 p2 q2) :=
  let P := posAdd p1 p2; let Q_ := posAdd q1 q2
  have hNeZero : PNot (qEq qZero (erasedInfo L p1 q1 p2 q2)) := fun hZ0 =>
    let ws : PList PairWeight := .cons ⟨posDiv p1 P, posDiv q1 Q_⟩ (.cons ⟨posDiv p2 P, posDiv q2 Q_⟩ .nil)
    have hKL0 : qEq (klDiv L ws) qZero :=
      qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero_right _)) (qMul_pos_eq_zero (qPos_ofPos P) (qEq_symm hZ0))
    match proof_of_equality_by_entropy L ws (qEq_trans (sumDivOne p1 p2) (qEq_symm (sumDivOne q1 q2))) hKL0 with
    | .intro h1 (.intro h2 _) =>
      have hCross : posEq (posMul (posDiv p1 P) (posDiv q2 Q_)) (posMul (posDiv q1 Q_) (posDiv p2 P)) :=
        nLe_antisymm (posLe_mul_le (posLe_of_eq h1) (posLe_of_eq (posEq_symm h2)))
                     (posLe_mul_le (posLe_of_eq (posEq_symm h1)) (posLe_of_eq h2))
      have invCancel : ∀ x Y : PosQ, posEq (posMul (posDiv x Y) Y) x := fun x Y =>
        have s2 : posEq (posMul (posInv Y) Y) posOne :=
          nLe_antisymm (posLe_trans (posLe_of_eq (posMul_comm (posInv Y) Y)) (posLe_of_eq (posInv_cancel Y)))
                       (posLe_trans (posLe_of_eq (posEq_symm (posInv_cancel Y))) (posLe_of_eq (posMul_comm Y (posInv Y))))
        nLe_antisymm
          (posLe_trans (posLe_of_eq (posMul_assoc x (posInv Y) Y)) (posLe_trans (posLe_mul_le (posLe_refl x) (posLe_of_eq s2)) (posLe_of_eq (posMul_one_right x))))
          (posLe_trans (posLe_of_eq (posEq_symm (posMul_one_right x))) (posLe_trans (posLe_mul_le (posLe_refl x) (posLe_of_eq (posEq_symm s2))) (posLe_of_eq (posEq_symm (posMul_assoc x (posInv Y) Y)))))
      have cancelPQ : ∀ a b : PosQ, posEq (posMul (posMul (posDiv a P) (posDiv b Q_)) (posMul P Q_)) (posMul a b) := fun a b =>
        nLe_antisymm
          (posLe_trans (posLe_of_eq (posMul4 (posDiv a P) (posDiv b Q_) P Q_)) (posLe_mul_le (posLe_of_eq (invCancel a P)) (posLe_of_eq (invCancel b Q_))))
          (posLe_trans (posLe_mul_le (posLe_of_eq (posEq_symm (invCancel a P))) (posLe_of_eq (posEq_symm (invCancel b Q_)))) (posLe_of_eq (posEq_symm (posMul4 (posDiv a P) (posDiv b Q_) P Q_))))
      have cancelQP : ∀ a b : PosQ, posEq (posMul (posMul (posDiv a Q_) (posDiv b P)) (posMul P Q_)) (posMul b a) := fun a b =>
        nLe_antisymm
          (posLe_trans (posLe_mul_le (posLe_of_eq (posMul_comm (posDiv a Q_) (posDiv b P))) (posLe_refl (posMul P Q_))) (posLe_of_eq (cancelPQ b a)))
          (posLe_trans (posLe_of_eq (posEq_symm (cancelPQ b a))) (posLe_mul_le (posLe_of_eq (posEq_symm (posMul_comm (posDiv a Q_) (posDiv b P)))) (posLe_refl (posMul P Q_))))
      have hScaled : posEq (posMul (posMul (posDiv p1 P) (posDiv q2 Q_)) (posMul P Q_))
                           (posMul (posMul (posDiv q1 Q_) (posDiv p2 P)) (posMul P Q_)) :=
        nLe_antisymm (posLe_mul_le (posLe_of_eq hCross) (posLe_refl _)) (posLe_mul_le (posLe_of_eq (posEq_symm hCross)) (posLe_refl _))
      hDiffRatio (nLe_antisymm
        (posLe_trans (posLe_of_eq (posEq_symm (cancelPQ p1 q2))) (posLe_trans (posLe_of_eq hScaled) (posLe_of_eq (cancelQP q1 p2))))
        (posLe_trans (posLe_of_eq (posEq_symm (cancelQP q1 p2))) (posLe_trans (posLe_of_eq (posEq_symm hScaled)) (posLe_of_eq (cancelPQ p1 q2)))))
  qLt_of_le_ne (erasedInfo_nonneg L p1 q1 p2 q2) hNeZero

theorem strict_erasure_drop (L : LogSystem) (p1 q1 p2 q2 : PosQ)
    (hDiffRatio : PNot (posEq (posMul p1 q2) (posMul p2 q1))) :
    qLt (klTerm L (posAdd p1 p2) (posAdd q1 q2)) (qAdd (klTerm L p1 q1) (klTerm L p2 q2)) :=
  qLt_rw (qEq_refl _) (qEq_symm (exact_erasure_balance L p1 q1 p2 q2))
    (qLt_add_pos_right (strict_erasure_positive L p1 q1 p2 q2 hDiffRatio))

theorem no_undo_after_erasure (L : LogSystem) (p1 q1 p2 q2 : PosQ) (klRecovered : Q)
    (hDiffRatio : PNot (posEq (posMul p1 q2) (posMul p2 q1)))
    (hDPI : qLe klRecovered (klTerm L (posAdd p1 p2) (posAdd q1 q2))) :
    PNot (qEq klRecovered (qAdd (klTerm L p1 q1) (klTerm L p2 q2))) :=
  fun hRestored => qLt_not_le (strict_erasure_drop L p1 q1 p2 q2 hDiffRatio) (qLe_trans (qLe_of_eq (qEq_symm hRestored)) hDPI)

-- Jaynes Boltzmann Optimality & Uniqueness:
structure EnergySlot : Type where
  p : PosQ
  boltz : PosQ
  betaE : Q

def AllBoltzmann (L : LogSystem) (negLnZ : Q) : PList EnergySlot → Prop
  | .nil => PTrue
  | .cons s rest => PAnd (qEq (qAdd s.betaE (L.ln s.boltz)) negLnZ) (AllBoltzmann L negLnZ rest)

def toPairWeights : PList EnergySlot → PList PairWeight
  | .nil => .nil
  | .cons s rest => .cons ⟨s.p, s.boltz⟩ (toPairWeights rest)

def betaFreeEnergy (L : LogSystem) : PList EnergySlot → Q
  | .nil => qZero
  | .cons s rest => qAdd (qMul (qOfPos s.p) (qAdd s.betaE (L.ln s.p))) (betaFreeEnergy L rest)

theorem jaynes_free_energy_identity (L : LogSystem) (negLnZ : Q) :
    (es : PList EnergySlot) → AllBoltzmann L negLnZ es →
    qEq (betaFreeEnergy L es) (qAdd (klDiv L (toPairWeights es)) (qMul (sumP (toPairWeights es)) negLnZ))
  | .nil, _ => qEq_symm (qEq_trans (qAdd_zero_left _) (qMul_zero_left negLnZ))
  | .cons s rest, .intro hB hRest =>
    have eSlot : qEq (qAdd s.betaE (L.ln s.p)) (qAdd (L.ln (posDiv s.p s.boltz)) negLnZ) :=
      have eSub := qEq_symm (qEq_trans (qAdd_comm _ _) (qSub_add_cancel (L.ln s.p) (L.ln s.boltz)))
      qEq_trans (qAdd_congr (qEq_refl s.betaE) eSub)
        (qEq_trans (qEq_symm (qAdd_assoc s.betaE (L.ln s.boltz) _))
          (qEq_trans (qAdd_congr hB (qEq_symm (ln_div L s.p s.boltz))) (qAdd_comm negLnZ _)))
    have eHead := qEq_trans (qMul_congr (qEq_refl (qOfPos s.p)) eSlot) (qMul_add (qOfPos s.p) _ negLnZ)
    qEq_trans (qAdd_congr eHead (jaynes_free_energy_identity L negLnZ rest hRest))
      (qEq_trans (qAdd4 _ _ _ _) (qAdd_congr (qEq_refl _) (qEq_symm (qAdd_mul_r (qOfPos s.p) _ negLnZ))))

theorem jaynes_boltzmann_optimal (L : LogSystem) (negLnZ : Q) (es : PList EnergySlot)
    (hBoltz : AllBoltzmann L negLnZ es)
    (hSumP1 : qEq (sumP (toPairWeights es)) qOne) (hSumB1 : qEq (sumQ (toPairWeights es)) qOne) :
    qLe negLnZ (betaFreeEnergy L es) :=
  have eRight := qAdd_congr (qEq_refl (klDiv L (toPairWeights es)))
                   (qEq_trans (qMul_congr hSumP1 (qEq_refl negLnZ)) (qMul_one_left negLnZ))
  qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_left negLnZ)))
    (qLe_trans (qLe_add_le (gibbs_kl_nonneg L (toPairWeights es) (qEq_trans hSumP1 (qEq_symm hSumB1))) (qLe_refl negLnZ))
               (qLe_of_eq (qEq_symm (qEq_trans (jaynes_free_energy_identity L negLnZ es hBoltz) eRight))))

theorem jaynes_boltzmann_unique (L : LogSystem) (negLnZ : Q) (es : PList EnergySlot)
    (hBoltz : AllBoltzmann L negLnZ es)
    (hSumP1 : qEq (sumP (toPairWeights es)) qOne) (hSumB1 : qEq (sumQ (toPairWeights es)) qOne)
    (hMin : qEq (betaFreeEnergy L es) negLnZ) : AllSlotsEqual (toPairWeights es) :=
  have eRight := qAdd_congr (qEq_refl (klDiv L (toPairWeights es)))
                   (qEq_trans (qMul_congr hSumP1 (qEq_refl negLnZ)) (qMul_one_left negLnZ))
  have hSumEq := qEq_trans (qEq_symm (qEq_trans (jaynes_free_energy_identity L negLnZ es hBoltz) eRight)) hMin
  have hKL0 := qEq_trans (qEq_symm (qAdd_sub_cancel (klDiv L (toPairWeights es)) negLnZ))
                 (qEq_trans (qSub_congr hSumEq (qEq_refl negLnZ)) (qAdd_neg_self negLnZ))
  proof_of_equality_by_entropy L (toPairWeights es) (qEq_trans hSumP1 (qEq_symm hSumB1)) hKL0

-- Strong Data Processing (SDPI) Exponential Contraction:
structure EntropyFlowSystem : Type 1 where
  Dist : Type
  step : Dist → Dist
  klToEq : Dist → Q
  kl_nonneg : (p : Dist) → qNonneg (klToEq p)
  eta : PosQ
  erasure_rate : (p : Dist) → qLe (klToEq (step p)) (qMul (qOfPos eta) (klToEq p))

def iterFlow (S : EntropyFlowSystem) : N → S.Dist → S.Dist
  | .zero, p => p
  | .succ k, p => S.step (iterFlow S k p)

theorem sdpi_exponential_decay (S : EntropyFlowSystem) (p : S.Dist) :
    (k : N) → qLe (S.klToEq (iterFlow S k p)) (qMul (qOfPos (posPow S.eta k)) (S.klToEq p))
  | .zero => qLe_of_eq (qEq_symm (qMul_one_left (S.klToEq p)))
  | .succ k =>
    have s1 := S.erasure_rate (iterFlow S k p)
    have s2 := qLe_trans (qLe_of_eq (qMul_comm (qOfPos S.eta) _))
      (qLe_trans (qLe_mul_nonneg (sdpi_exponential_decay S p k) (qNonneg_ofPos S.eta)) (qLe_of_eq (qMul_comm _ (qOfPos S.eta))))
    have ePow := qEq_trans (qEq_symm (qMul_assoc (qOfPos S.eta) (qOfPos (posPow S.eta k)) (S.klToEq p)))
      (qMul_congr (qEq_trans (qMul_comm _ _) (qEq_symm (qOfPos_mul (posPow S.eta k) S.eta))) (qEq_refl _))
    qLe_trans s1 (qLe_trans s2 (qLe_of_eq ePow))

-- ============================================================================
-- 4. Continuous 4D Hurwitz Spin Equidynamics, Modular Clock & Log-Sobolev!
-- ============================================================================

structure SpinState : Type where
  axis : HQ
  axis_pure : IsPureSpin axis
  axis_unit : IsUnitSpin axis
  r : Q
  r_nonneg : qNonneg r
  pPlus : PosQ
  pMinus : PosQ
  pPlus_eq : qEq (qOfPos pPlus) (qMul qHalf (qAdd qOne r))
  pMinus_eq : qEq (qOfPos pMinus) (qMul qHalf (qSub qOne r))

def spinDistPairs (s : SpinState) : PList PairWeight :=
  .cons ⟨s.pPlus, posHalf⟩ (.cons ⟨s.pMinus, posHalf⟩ .nil)

def spinNegentropy (L : LogSystem) (s : SpinState) : Q := klDiv L (spinDistPairs s)
def modularSpeed (L : LogSystem) (s : SpinState) : Q := qMul qHalf (L.ln (posDiv s.pPlus s.pMinus))
def modularGenerator (L : LogSystem) (s : SpinState) : HQ := hScale (modularSpeed L s) s.axis

theorem spin_eigen_sum (s : SpinState) : qEq (qAdd (qOfPos s.pPlus) (qOfPos s.pMinus)) qOne :=
  have s3 : qEq (qAdd (qAdd qOne s.r) (qSub qOne s.r)) qTwo :=
    qEq_trans (qAdd4 qOne s.r qOne (qNeg s.r)) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_neg_self s.r)) (qAdd_zero_right qTwo))
  qEq_trans (qAdd_congr s.pPlus_eq s.pMinus_eq)
    (qEq_trans (qEq_symm (qMul_add qHalf _ _)) (qEq_trans (qMul_congr (qEq_refl qHalf) s3) qMul_half_two))

theorem spin_eigen_diff (s : SpinState) : qEq (qSub (qOfPos s.pPlus) (qOfPos s.pMinus)) s.r :=
  have eNeg := qEq_trans (qNeg_add qOne (qNeg s.r)) (qAdd_congr (qEq_refl qNegOne) (qNeg_neg s.r))
  have e2r : qEq (qAdd s.r s.r) (qMul qTwo s.r) :=
    qEq_symm (qEq_trans (qAdd_mul_r qOne qOne s.r) (qAdd_congr (qMul_one_left s.r) (qMul_one_left s.r)))
  have s3 : qEq (qSub (qAdd qOne s.r) (qSub qOne s.r)) (qMul qTwo s.r) :=
    qEq_trans (qAdd_congr (qEq_refl _) eNeg)
      (qEq_trans (qAdd4 qOne s.r qNegOne s.r) (qEq_trans (qAdd_congr (qAdd_neg_self qOne) (qEq_refl _)) (qEq_trans (qAdd_zero_left _) e2r)))
  qEq_trans (qSub_congr s.pPlus_eq s.pMinus_eq)
    (qEq_trans (qEq_symm (qMul_sub qHalf _ _))
      (qEq_trans (qMul_congr (qEq_refl qHalf) s3)
        (qEq_trans (qEq_symm (qMul_assoc qHalf qTwo s.r)) (qEq_trans (qMul_congr qMul_half_two (qEq_refl s.r)) (qMul_one_left s.r)))))

theorem spin_dist_normalized (s : SpinState) : qEq (sumP (spinDistPairs s)) (sumQ (spinDistPairs s)) :=
  qEq_trans (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero_right _)) (spin_eigen_sum s))
            (qEq_symm (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero_right _)) qHalf_add_qHalf))

theorem spin_negentropy_nonneg (L : LogSystem) (s : SpinState) : qNonneg (spinNegentropy L s) :=
  gibbs_kl_nonneg L (spinDistPairs s) (spin_dist_normalized s)

theorem spin_zero_negentropy_forces_heat_death (L : LogSystem) (s : SpinState)
    (hZero : qEq (spinNegentropy L s) qZero) : qEq s.r qZero :=
  match proof_of_equality_by_entropy L (spinDistPairs s) (spin_dist_normalized s) hZero with
  | .intro hP (.intro hM _) =>
    qEq_trans (qEq_symm (spin_eigen_diff s)) (qEq_trans (qSub_congr (qEq_of_posEq hP) (qEq_of_posEq hM)) (qAdd_neg_self qHalf))

theorem modular_clock_pos_of_ordered (L : LogSystem) (s : SpinState) (hOrd : qPos s.r) :
    qPos (modularSpeed L s) :=
  let u := posDiv s.pMinus s.pPlus
  have hMul : qEq (qMul (qOfPos s.pPlus) (qSub (qOfPos u) qOne)) (qNeg s.r) :=
    have s3 := qEq_symm (qEq_trans (qNeg_add (qOfPos s.pPlus) (qNeg (qOfPos s.pMinus))) (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg _)) (qAdd_comm _ _)))
    qEq_trans (qMul_sub (qOfPos s.pPlus) _ qOne)
      (qEq_trans (qSub_congr (qOfPos_div_cancel s.pPlus s.pMinus) (qMul_one_right _)) (qEq_trans s3 (qNeg_congr (spin_eigen_diff s))))
  have hMulR := qEq_trans (qMul_neg_right (qOfPos s.pPlus) (qDivPos s.r s.pPlus)) (qNeg_congr (qDivPos_cancel_left s.pPlus s.r))
  have hSub0 := qMul_pos_eq_zero (qPos_ofPos s.pPlus)
    (qEq_trans (qMul_sub (qOfPos s.pPlus) _ _) (qEq_trans (qSub_congr hMul hMulR) (qAdd_neg_self (qNeg s.r))))
  have eDiff : qEq (qSub (qOfPos u) qOne) (qNeg (qDivPos s.r s.pPlus)) :=
    qEq_trans (qEq_symm (qSub_add_cancel _ _)) (qEq_trans (qAdd_congr hSub0 (qEq_refl _)) (qAdd_zero_left _))
  have hSubNeg := qLt_rw (qEq_symm eDiff) (qEq_refl qZero) (qLt_neg_of_pos (qPos_mul_pos hOrd (qPos_ofPos (posInv s.pPlus))))
  have hLnPos := qLt_rw (qEq_refl qZero) (qEq_symm (ln_div_flip L s.pPlus s.pMinus)) (qPos_of_neg_lt (qLe_lt_trans (L.ln_le_sub_one u) hSubNeg))
  qPos_mul_pos qPos_half hLnPos

theorem modular_clock_zero_imp_heat_death (L : LogSystem) (s : SpinState)
    (hStop : qEq (modularSpeed L s) qZero) : qEq s.r qZero :=
  match qTri qZero s.r with
  | .inl hPos => PFalse.elim (qLt_not_le (modular_clock_pos_of_ordered L s hPos) (qLe_of_eq hStop))
  | .inr (.inl hEq) => qEq_symm hEq
  | .inr (.inr hNeg) => PFalse.elim (qLt_not_le hNeg s.r_nonneg)

theorem modular_clock_heat_death_stops (L : LogSystem) (s : SpinState)
    (hHeatDeath : qEq s.r qZero) : qEq (modularSpeed L s) qZero :=
  have eP := qEq_trans s.pPlus_eq (qEq_trans (qMul_congr (qEq_refl qHalf) (qEq_trans (qAdd_congr (qEq_refl qOne) hHeatDeath) (qAdd_zero_right qOne))) (qMul_one_right qHalf))
  have eM := qEq_trans s.pMinus_eq (qEq_trans (qMul_congr (qEq_refl qHalf) (qEq_trans (qSub_congr (qEq_refl qOne) hHeatDeath) (qAdd_zero_right qOne))) (qMul_one_right qHalf))
  have hPM := posEq_of_qEq (qEq_trans eP (qEq_symm eM))
  have eRatio1 : posEq (posDiv s.pPlus s.pMinus) posOne :=
    (nMul_one _).trans (hPM.trans ((nMul_comm s.pMinus.num s.pPlus.den).trans (nOne_mul _).symm))
  qEq_trans (qMul_congr (qEq_refl qHalf) (qEq_trans (L.ln_congr eRatio1) L.ln_one)) (qMul_zero_right qHalf)

theorem modular_generator_is_pure_spin (L : LogSystem) (s : SpinState) : IsPureSpin (modularGenerator L s) :=
  qEq_trans (qMul_congr (qEq_refl _) s.axis_pure) (qMul_zero_right _)

theorem commutative_observable_frozen (L : LogSystem) (s : SpinState) (a : Q) :
    hEq (hComm (modularGenerator L s) (hScale a hOne)) hZero :=
  let Ω := modularGenerator L s
  have e1 := hEq_trans (hMul_scale_right a Ω hOne) (hScale_congr (qEq_refl a) (hMul_one_right Ω))
  have e2 := hEq_trans (hMul_scale_left a hOne Ω) (hScale_congr (qEq_refl a) (hMul_one_left Ω))
  have hSubSelf : ∀ q : HQ, hEq (hSub q q) hZero := fun q =>
    PAnd.intro (qAdd_neg_self q.w) (PAnd.intro (qAdd_neg_self q.x) (PAnd.intro (qAdd_neg_self q.y) (qAdd_neg_self q.z)))
  hEq_trans (hSub_congr e1 e2) (hSubSelf (hScale a Ω))

theorem pure_orthogonal_comm_eq_two_mul (u b : HQ)
    (hu : IsPureSpin u) (hb : IsPureSpin b) (hOrth : qEq (hMul u b).w qZero) :
    hEq (hComm u b) (hScale qTwo (hMul u b)) :=
  have hNegMulNeg : ∀ p q : HQ, hEq (hMul (hNeg p) (hNeg q)) (hMul p q) := fun p q =>
    hEq_trans (hMul_neg_left p (hNeg q)) (hEq_trans (hNeg_congr (hMul_neg_right p q)) (hNeg_neg (hMul p q)))
  have f : ∀ x : HQ, IsPureSpin x → hEq x (hNeg (hConj x)) := fun x hx =>
    hEq_trans (hEq_symm (hNeg_neg x)) (hNeg_congr (hEq_symm (hConj_pure_eq_neg x hx)))
  have hBU : hEq (hMul b u) (hNeg (hMul u b)) :=
    hEq_trans (hMul_congr (f b hb) (f u hu))
      (hEq_trans (hNegMulNeg (hConj b) (hConj u)) (hEq_trans (hEq_symm (hConj_mul u b)) (hConj_pure_eq_neg (hMul u b) hOrth)))
  have hAddSelf : ∀ q : HQ, hEq (hSub q (hNeg q)) (hScale qTwo q) := fun q =>
    have g : ∀ t : Q, qEq (qSub t (qNeg t)) (qMul qTwo t) := fun t =>
      qEq_trans (qAdd_congr (qEq_refl t) (qNeg_neg t)) (qEq_symm (qEq_trans (qAdd_mul_r qOne qOne t) (qAdd_congr (qMul_one_left t) (qMul_one_left t))))
    PAnd.intro (g q.w) (PAnd.intro (g q.x) (PAnd.intro (g q.y) (g q.z)))
  hEq_trans (hSub_congr (hEq_refl (hMul u b)) hBU) (hAddSelf (hMul u b))

theorem transverse_spin_clock_speed (L : LogSystem) (s : SpinState) (B : HQ)
    (hBPure : IsPureSpin B) (hOrth : qEq (hMul s.axis B).w qZero) :
    qEq (hNormSq (hComm (modularGenerator L s) B))
        (qMul qFour (qMul (qSq (modularSpeed L s)) (hNormSq B))) :=
  let ω := modularSpeed L s
  have hSubScale : ∀ a b : HQ, hEq (hSub (hScale ω a) (hScale ω b)) (hScale ω (hSub a b)) := fun a b =>
    PAnd.intro (qEq_symm (qMul_sub ω a.w b.w)) (PAnd.intro (qEq_symm (qMul_sub ω a.x b.x))
      (PAnd.intro (qEq_symm (qMul_sub ω a.y b.y)) (qEq_symm (qMul_sub ω a.z b.z))))
  have hCommScale : hEq (hComm (modularGenerator L s) B) (hScale (qMul qTwo ω) (hMul s.axis B)) :=
    hEq_trans (hEq_trans (hSub_congr (hMul_scale_left ω s.axis B) (hMul_scale_right ω B s.axis)) (hSubScale _ _))
      (hEq_trans (hScale_congr (qEq_refl ω) (pure_orthogonal_comm_eq_two_mul s.axis B s.axis_pure hBPure hOrth))
        (hEq_trans (hScale_scale ω qTwo _) (hScale_congr (qMul_comm ω qTwo) (hEq_refl _))))
  have eSq2 : qEq (qSq (qMul qTwo ω)) (qMul qFour (qSq ω)) :=
    qEq_trans (qMul_assoc qTwo ω (qMul qTwo ω))
      (qEq_trans (qMul_congr (qEq_refl qTwo)
        (qEq_trans (qEq_symm (qMul_assoc ω qTwo ω)) (qEq_trans (qMul_congr (qMul_comm ω qTwo) (qEq_refl ω)) (qMul_assoc qTwo ω ω))))
        (qEq_symm (qMul_assoc qTwo qTwo (qSq ω))))
  have eNormUB := qEq_trans (hNormSq_mul s.axis B) (qEq_trans (qMul_congr s.axis_unit (qEq_refl _)) (qMul_one_left _))
  qEq_trans (hNormSq_congr hCommScale)
    (qEq_trans (hNormSq_scale (qMul qTwo ω) (hMul s.axis B))
      (qEq_trans (qMul_congr eSq2 eNormUB) (qMul_assoc qFour (qSq ω) (hNormSq B))))

theorem transverse_spin_clock_strictly_ticks (L : LogSystem) (s : SpinState) (B : HQ)
    (hBPure : IsPureSpin B) (hOrth : qEq (hMul s.axis B).w qZero)
    (hOrd : qPos s.r) (hBNonzero : qPos (hNormSq B)) :
    qPos (hNormSq (hComm (modularGenerator L s) B)) :=
  qLt_rw (qEq_refl qZero) (qEq_symm (transverse_spin_clock_speed L s B hBPure hOrth))
    (qPos_mul_pos (qPos_mul_pos qPos_two qPos_two) (qPos_mul_pos (qPos_sq (modular_clock_pos_of_ordered L s hOrd)) hBNonzero))

-- Continuous `dt² = 0` Spin Entropy Derivative & Log-Sobolev Balance:
def dualQ_ln (L : LogSystem) (x : PosQ) (v : Q) : DualQ := ⟨L.ln x, qDivPos v x⟩
def dualQ_klTerm (L : LogSystem) (p : PosQ) (dp : Q) (q : PosQ) : DualQ :=
  dualQ_mul ⟨qOfPos p, dp⟩ (dualQ_ln L (posDiv p q) (qDivPos dp q))
def dualSpinNegentropy (L : LogSystem) (s : SpinState) (rDot : Q) : DualQ :=
  let dp := qMul qHalf rDot
  dualQ_add (dualQ_klTerm L s.pPlus dp posHalf) (dualQ_klTerm L s.pMinus (qNeg dp) posHalf)

def spinDet4 (s : SpinState) : PosQ := posMul (posDiv s.pPlus posHalf) (posDiv s.pMinus posHalf)
def spinGeometricExcess (L : LogSystem) (s : SpinState) : Q := qMul qHalf (L.ln (posInv (spinDet4 s)))

theorem continuous_entropy_derivative_eq_clock_work (L : LogSystem) (s : SpinState) (rDot : Q) :
    qEq (dualSpinNegentropy L s rDot).d (qMul (modularSpeed L s) rDot) :=
  let dp := qMul qHalf rDot
  have slotD : ∀ (p q : PosQ) (v : Q), qEq (dualQ_klTerm L p v q).d (qAdd v (qMul v (L.ln (posDiv p q)))) := fun p q v =>
    qAdd_congr (qEq_trans (qMul_congr (qEq_refl _) (qDivPos_div_cancel v p q)) (qDivPos_cancel_left p v)) (qEq_refl _)
  have eLogDiff : qEq (qSub (L.ln (posDiv s.pPlus posHalf)) (L.ln (posDiv s.pMinus posHalf))) (L.ln (posDiv s.pPlus s.pMinus)) :=
    have r1 := qSub_congr (ln_div L s.pPlus posHalf) (ln_div L s.pMinus posHalf)
    have eNegBC := qEq_trans (qNeg_add (L.ln s.pMinus) (qNeg (L.ln posHalf))) (qAdd_congr (qEq_refl _) (qNeg_neg _))
    have r2 := qEq_trans (qAdd_congr (qEq_refl _) eNegBC) (qAdd4 _ _ _ _)
    qEq_trans r1 (qEq_trans r2 (qEq_trans (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_add_self _)) (qAdd_zero_right _)) (qEq_symm (ln_div L s.pPlus s.pMinus))))
  have eRight :=
    qEq_trans (qAdd_congr (qEq_refl _) (qMul_neg_left dp _))
      (qEq_trans (qEq_symm (qMul_sub dp _ _))
        (qEq_trans (qMul_congr (qEq_refl dp) eLogDiff)
          (qEq_trans (qMul_assoc qHalf rDot _) (qEq_trans (qMul_congr (qEq_refl qHalf) (qMul_comm rDot _)) (qEq_symm (qMul_assoc qHalf _ rDot))))))
  qEq_trans (qAdd_congr (slotD s.pPlus posHalf dp) (slotD s.pMinus posHalf (qNeg dp)))
    (qEq_trans (qAdd4 _ _ _ _) (qEq_trans (qAdd_congr (qAdd_neg_self dp) eRight) (qAdd_zero_left _)))

theorem spinDet4_eq_one_sub_rSq (s : SpinState) : qEq (qOfPos (spinDet4 s)) (qSub qOne (qSq s.r)) :=
  have divHalf_eq : ∀ (p : PosQ) (val : Q), qEq (qOfPos p) (qMul qHalf val) → qEq (qOfPos (posDiv p posHalf)) val := fun p val hp =>
    qEq_trans (qEq_trans (qOfPos_mul p (posInv posHalf)) (qMul_congr (qEq_refl _) (qEq_of_posEq .refl)))
      (qEq_trans (qMul_congr hp (qEq_refl qTwo))
        (qEq_trans (qMul_comm _ qTwo) (qEq_trans (qEq_symm (qMul_assoc qTwo qHalf val)) (qEq_trans (qMul_congr qMul_two_half (qEq_refl val)) (qMul_one_left val)))))
  have eProd : qEq (qMul (qAdd qOne s.r) (qSub qOne s.r)) (qSub qOne (qSq s.r)) :=
    have t2 := qSub_congr (qMul_one_right (qAdd qOne s.r)) (qEq_trans (qAdd_mul_r qOne s.r s.r) (qAdd_congr (qMul_one_left s.r) (qEq_refl (qSq s.r))))
    have tClean := qEq_trans (qAdd_congr (qEq_refl _) (qNeg_add s.r (qSq s.r)))
      (qEq_trans (qAdd_assoc qOne s.r _)
        (qAdd_congr (qEq_refl qOne) (qEq_trans (qEq_symm (qAdd_assoc s.r (qNeg s.r) _)) (qEq_trans (qAdd_congr (qAdd_neg_self s.r) (qEq_refl _)) (qAdd_zero_left _)))))
    qEq_trans (qMul_sub (qAdd qOne s.r) qOne s.r) (qEq_trans t2 tClean)
  qEq_trans (qOfPos_mul _ _) (qEq_trans (qMul_congr (divHalf_eq s.pPlus _ s.pPlus_eq) (divHalf_eq s.pMinus _ s.pMinus_eq)) eProd)

theorem spin_clock_work_exact_balance (L : LogSystem) (s : SpinState) :
    qEq (qMul s.r (modularSpeed L s)) (qAdd (spinNegentropy L s) (spinGeometricExcess L s)) :=
  let a := L.ln (posDiv s.pPlus posHalf); let b := L.ln (posDiv s.pMinus posHalf)
  have eI := qAdd_congr (qEq_refl (klTerm L s.pPlus posHalf)) (qAdd_zero_right (klTerm L s.pMinus posHalf))
  have eG : qEq (spinGeometricExcess L s) (qAdd (qNeg (qMul qHalf a)) (qNeg (qMul qHalf b))) :=
    qEq_trans (qMul_congr (qEq_refl qHalf) (qEq_trans (L.ln_inv (spinDet4 s)) (qNeg_congr (L.ln_mul _ _))))
      (qEq_trans (qMul_neg_right qHalf (qAdd a b)) (qEq_trans (qNeg_congr (qMul_add qHalf a b)) (qNeg_add _ _)))
  have ePlusHalf : qEq (qSub (qOfPos s.pPlus) qHalf) (qMul qHalf s.r) :=
    qEq_trans (qSub_congr s.pPlus_eq (qEq_refl qHalf))
      (qEq_trans (qSub_congr (qEq_trans (qMul_add qHalf qOne s.r) (qAdd_congr (qMul_one_right qHalf) (qEq_refl _))) (qEq_refl qHalf))
        (qEq_trans (qAdd_congr (qAdd_comm qHalf _) (qEq_refl _)) (qAdd_sub_cancel _ qHalf)))
  have eMinusHalf : qEq (qSub (qOfPos s.pMinus) qHalf) (qNeg (qMul qHalf s.r)) :=
    qEq_trans (qSub_congr s.pMinus_eq (qEq_refl qHalf))
      (qEq_trans (qSub_congr (qEq_trans (qMul_sub qHalf qOne s.r) (qSub_congr (qMul_one_right qHalf) (qEq_refl _))) (qEq_refl qHalf))
        (qEq_trans (qAdd_congr (qAdd_comm qHalf _) (qEq_refl _)) (qAdd_sub_cancel _ qHalf)))
  have eSubA := qEq_trans (qEq_symm (qSub_mul_r (qOfPos s.pPlus) qHalf a)) (qMul_congr ePlusHalf (qEq_refl a))
  have eSubB := qEq_trans (qEq_symm (qSub_mul_r (qOfPos s.pMinus) qHalf b)) (qEq_trans (qMul_congr eMinusHalf (qEq_refl b)) (qMul_neg_left _ b))
  have eAB : qEq (qSub a b) (L.ln (posDiv s.pPlus s.pMinus)) :=
    have r1 := qSub_congr (ln_div L s.pPlus posHalf) (ln_div L s.pMinus posHalf)
    have eNegYC := qEq_trans (qNeg_add (L.ln s.pMinus) (qNeg (L.ln posHalf))) (qAdd_congr (qEq_refl _) (qNeg_neg _))
    qEq_trans r1 (qEq_trans (qEq_trans (qAdd_congr (qEq_refl _) eNegYC) (qAdd4 _ _ _ _))
      (qEq_trans (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_add_self _)) (qAdd_zero_right _)) (qEq_symm (ln_div L s.pPlus s.pMinus))))
  qEq_symm (qEq_trans (qAdd_congr eI eG) (qEq_trans (qAdd4 _ _ _ _)
    (qEq_trans (qAdd_congr eSubA eSubB) (qEq_trans (qEq_symm (qMul_sub (qMul qHalf s.r) a b))
      (qEq_trans (qMul_congr (qEq_refl _) eAB) (qEq_trans (qMul_congr (qMul_comm qHalf s.r) (qEq_refl _)) (qMul_assoc s.r qHalf _)))))))

theorem spin_geometric_excess_ge_half_rSq (L : LogSystem) (s : SpinState) :
    qLe (qMul qHalf (qSq s.r)) (spinGeometricExcess L s) :=
  let u := spinDet4 s
  have eU := qEq_trans (qSub_congr (spinDet4_eq_one_sub_rSq s) (qEq_refl qOne))
               (qEq_trans (qAdd_congr (qAdd_comm qOne _) (qEq_refl qNegOne)) (qAdd_sub_cancel (qNeg (qSq s.r)) qOne))
  have hNegGe := qLe_trans (qLe_of_eq (qEq_symm (qNeg_neg (qSq s.r))))
    (qLe_trans (qNeg_le_neg (qLe_trans (L.ln_le_sub_one u) (qLe_of_eq eU))) (qLe_of_eq (qEq_symm (L.ln_inv u))))
  qLe_trans (qLe_of_eq (qMul_comm qHalf (qSq s.r)))
    (qLe_trans (qLe_mul_nonneg hNegGe qNonneg_half) (qLe_of_eq (qMul_comm _ qHalf)))

theorem continuous_spin_dissipation_balance (L : LogSystem) (s : SpinState) (γ : Q) :
    qEq (qNeg (dualSpinNegentropy L s (qNeg (qMul γ s.r))).d)
        (qAdd (qMul γ (spinNegentropy L s)) (qMul γ (spinGeometricExcess L s))) :=
  have s1 := qNeg_congr (continuous_entropy_derivative_eq_clock_work L s (qNeg (qMul γ s.r)))
  have s2 := qEq_trans (qNeg_congr (qMul_neg_right _ _)) (qEq_trans (qNeg_neg _) (qEq_trans (qMul_comm _ _) (qMul_assoc γ s.r _)))
  qEq_trans s1 (qEq_trans s2 (qEq_trans (qMul_congr (qEq_refl γ) (spin_clock_work_exact_balance L s)) (qMul_add γ _ _)))

theorem continuous_spin_log_sobolev (L : LogSystem) (s : SpinState) (γ : Q) (hGamma : qNonneg γ) :
    qLe (qAdd (qMul γ (spinNegentropy L s)) (qMul γ (qMul qHalf (qSq s.r))))
        (qNeg (dualSpinNegentropy L s (qNeg (qMul γ s.r))).d) :=
  have hSurplus := qLe_trans (qLe_of_eq (qMul_comm γ _))
    (qLe_trans (qLe_mul_nonneg (spin_geometric_excess_ge_half_rSq L s) hGamma) (qLe_of_eq (qMul_comm _ γ)))
  qLe_trans (qLe_add_le (qLe_refl _) hSurplus) (qLe_of_eq (qEq_symm (continuous_spin_dissipation_balance L s γ)))

theorem continuous_strict_arrow_of_time (L : LogSystem) (s : SpinState) (γ : Q)
    (hGamma : qPos γ) (hOrd : qPos s.r) : qLt (dualSpinNegentropy L s (qNeg (qMul γ s.r))).d qZero :=
  have hPosWork := qPos_mul_pos hGamma (qPos_mul_pos hOrd (modular_clock_pos_of_ordered L s hOrd))
  have eD := qEq_trans (continuous_entropy_derivative_eq_clock_work L s (qNeg (qMul γ s.r)))
    (qEq_trans (qMul_neg_right _ _) (qNeg_congr (qEq_trans (qMul_comm _ _) (qMul_assoc γ s.r _))))
  qLt_rw (qEq_symm eD) (qEq_refl qZero) (qLt_neg_of_pos hPosWork)

-- `SU(2)` Gauge Covariance of Spin States:
def rotateSpinAxis (g u : HQ) : HQ := hMul (hMul g u) (hConj g)
theorem rotateSpinAxis_pure (g u : HQ) (hg : IsUnitSpin g) (hu : IsPureSpin u) : IsPureSpin (rotateSpinAxis g u) :=
  qEq_trans (hRe_conj_invariant g u hg) hu
theorem rotateSpinAxis_unit (g u : HQ) (hg : IsUnitSpin g) (hu : IsUnitSpin u) : IsUnitSpin (rotateSpinAxis g u) :=
  qEq_trans (hNormSq_mul (hMul g u) (hConj g))
    (qEq_trans (qMul_congr (qEq_trans (hNormSq_mul g u) (qEq_trans (qMul_congr hg hu) (qMul_one_right qOne)))
                           (qEq_trans (hNormSq_conj g) hg)) (qMul_one_right qOne))

def rotateSpinState (g : HQ) (hg : IsUnitSpin g) (s : SpinState) : SpinState :=
  { axis := rotateSpinAxis g s.axis, axis_pure := rotateSpinAxis_pure g s.axis hg s.axis_pure
    axis_unit := rotateSpinAxis_unit g s.axis hg s.axis_unit
    r := s.r, r_nonneg := s.r_nonneg, pPlus := s.pPlus, pMinus := s.pMinus
    pPlus_eq := s.pPlus_eq, pMinus_eq := s.pMinus_eq }

theorem su2_gauge_covariance_of_spin_clock (L : LogSystem) (g : HQ) (hg : IsUnitSpin g) (s : SpinState) :
    hEq (modularGenerator L (rotateSpinState g hg s)) (hMul (hMul g (modularGenerator L s)) (hConj g)) :=
  hEq_symm (hEq_trans (hMul_congr (hMul_scale_right (modularSpeed L s) g s.axis) (hEq_refl (hConj g)))
                      (hMul_scale_left (modularSpeed L s) (hMul g s.axis) (hConj g)))

-- ============================================================================
-- 5. Two Unit Quaternion Spin Balls Aligning & Forming Structure!
-- ============================================================================

def alignPhi (u v : HQ) : Q := qSub qOne (dot3 u v)
def alignTorque (u v : HQ) : HQ := hScale qHalf (hComm u v)

theorem alignTorque_pure (u v : HQ) : IsPureSpin (alignTorque u v) :=
  qEq_trans (qMul_congr (qEq_refl qHalf) (continuous_spin_preserves_scalar u v)) (qMul_zero_right qHalf)

theorem align_dist_sq_eq_two_phi (u v : HQ)
    (huP : IsPureSpin u) (hvP : IsPureSpin v) (huU : IsUnitSpin u) (hvU : IsUnitSpin v) :
    qEq (hNormSq (hSub u v)) (qMul qTwo (alignPhi u v)) :=
  have hUV_unit : IsUnitSpin (hMul u (hConj v)) :=
    qEq_trans (hNormSq_mul u (hConj v)) (qEq_trans (qMul_congr huU (qEq_trans (hNormSq_conj v) hvU)) (qMul_one_right qOne))
  have hFactor : hEq (hSub u v) (hMul (hSub (hMul u (hConj v)) hOne) v) :=
    have s2 : hEq (hMul (hMul u (hConj v)) v) u :=
      hEq_trans (hMul_assoc u (hConj v) v) (hEq_trans (hMul_congr (hEq_refl u) (hConj_mul_unit v hvU)) (hMul_one_right u))
    hEq_symm (hEq_trans (hMul_sub_left (hMul u (hConj v)) hOne v) (hSub_congr s2 (hMul_one_left v)))
  have hNormEq := qEq_trans (hNormSq_congr hFactor) (qEq_trans (hNormSq_mul _ v) (qEq_trans (qMul_congr (qEq_refl _) hvU) (qMul_one_right _)))
  have hReUVc : qEq (hMul u (hConj v)).w (dot3 u v) :=
    qEq_trans (hEq_w (hEq_trans (hMul_congr (hEq_refl u) (hConj_pure_eq_neg v hvP)) (hMul_neg_right u v)))
              (qEq_trans (qNeg_congr (pure_mul_w_eq_neg_dot3 u v huP hvP)) (qNeg_neg (dot3 u v)))
  qEq_trans hNormEq (qEq_trans (wilson_dist_sq_eq_two_action (hMul u (hConj v)) hUV_unit) (qMul_congr (qEq_refl qTwo) (qSub_congr (qEq_refl qOne) hReUVc)))

theorem spin_ball_alignment_nonneg (u v : HQ)
    (huP : IsPureSpin u) (hvP : IsPureSpin v) (huU : IsUnitSpin u) (hvU : IsUnitSpin v) : qNonneg (alignPhi u v) :=
  qLe_mul_pos_cancel_left qPos_two (qLe_trans (qLe_of_eq (qMul_zero_right qTwo))
    (qLe_trans (hNormSq_nonneg (hSub u v)) (qLe_of_eq (align_dist_sq_eq_two_phi u v huP hvP huU hvU))))

theorem spin_ball_pythagoras (u v : HQ)
    (huP : IsPureSpin u) (hvP : IsPureSpin v) (huU : IsUnitSpin u) (hvU : IsUnitSpin v) :
    qEq (qAdd (qSq (dot3 u v)) (hNormSq (alignTorque u v))) qOne :=
  have hNorm1 := qEq_trans (hNormSq_mul u v) (qEq_trans (qMul_congr huU hvU) (qMul_one_right qOne))
  let Ω := alignTorque u v
  have hΩw0 := alignTorque_pure u v
  have hComp : hEq (hAdd (hScale (qNeg (dot3 u v)) hOne) Ω) ⟨qNeg (dot3 u v), Ω.x, Ω.y, Ω.z⟩ :=
    PAnd.intro (qEq_trans (qAdd_congr (qMul_one_right _) hΩw0) (qAdd_zero_right _))
      (PAnd.intro (qEq_trans (qAdd_congr (qMul_zero_right _) (qEq_refl Ω.x)) (qAdd_zero_left Ω.x))
        (PAnd.intro (qEq_trans (qAdd_congr (qMul_zero_right _) (qEq_refl Ω.y)) (qAdd_zero_left Ω.y))
                    (qEq_trans (qAdd_congr (qMul_zero_right _) (qEq_refl Ω.z)) (qAdd_zero_left Ω.z))))
  have h0sq := qEq_trans (qMul_congr hΩw0 hΩw0) (qMul_zero_right qZero)
  have hΩns : qEq (hNormSq Ω) (qAdd (qSq Ω.x) (qAdd (qSq Ω.y) (qSq Ω.z))) :=
    qAdd_congr (qEq_trans (qAdd_congr h0sq (qEq_refl _)) (qAdd_zero_left _)) (qEq_refl _)
  have hNS : qEq (hNormSq ⟨qNeg (dot3 u v), Ω.x, Ω.y, Ω.z⟩) (qAdd (qSq (dot3 u v)) (hNormSq Ω)) :=
    qEq_trans (qAdd_congr (qAdd_congr (qMul_neg_neg _ _) (qEq_refl _)) (qEq_refl _))
      (qEq_trans (qAdd_assoc _ _ _) (qAdd_congr (qEq_refl _) (qEq_symm hΩns)))
  qEq_trans (qEq_symm hNS) (qEq_trans (hNormSq_congr (hEq_symm (hEq_trans (compass_of_time_split u v huP hvP) hComp))) hNorm1)

theorem spin_ball_stays_unit (u v : HQ) :
    qEq (dualH_mul (spinEvolve (alignTorque u v) u) (dualH_conj (spinEvolve (alignTorque u v) u))).d.w qZero :=
  continuous_spin_preserves_normSq (alignTorque u v) u (alignTorque_pure u v)

theorem hRe_comm_mul_eq (Ω u v : HQ) : qEq (hMul (hComm Ω u) v).w (hMul Ω (hComm u v)).w :=
  have hDistL := hEq_w (hMul_sub_left (hMul Ω u) (hMul u Ω) v)
  have hDistR := hEq_w (hMul_sub_right Ω (hMul u v) (hMul v u))
  have hCyc := qEq_trans (hEq_w (hMul_assoc u Ω v)) (qEq_trans (hRe_mul_comm u (hMul Ω v)) (hEq_w (hMul_assoc Ω v u)))
  qEq_trans hDistL (qEq_trans (qSub_congr (hEq_w (hMul_assoc Ω u v)) hCyc) (qEq_symm hDistR))

theorem hRe_pure_sq (Ω : HQ) (hΩP : IsPureSpin Ω) : qEq (hMul Ω Ω).w (qNeg (hNormSq Ω)) :=
  have hΩNegConj := hEq_trans (hEq_symm (hNeg_neg Ω)) (hNeg_congr (hEq_symm (hConj_pure_eq_neg Ω hΩP)))
  qEq_trans (hEq_w (hEq_trans (hMul_congr (hEq_refl Ω) hΩNegConj) (hMul_neg_right Ω (hConj Ω)))) (qNeg_congr (hEq_w (hMul_conj_eq_normSq Ω)))

theorem hRe_mul_two_self (Ω C : HQ) (hΩP : IsPureSpin Ω) (hC : hEq C (hScale qTwo Ω)) :
    qEq (hMul Ω C).w (qNeg (qMul qTwo (hNormSq Ω))) :=
  have t1 := hEq_w (hEq_trans (hMul_congr (hEq_refl Ω) hC) (hMul_scale_right qTwo Ω Ω))
  qEq_trans t1 (qEq_trans (qMul_congr (qEq_refl qTwo) (hRe_pure_sq Ω hΩP)) (qMul_neg_right qTwo (hNormSq Ω)))

theorem spin_ball_alignment_rate_eq_two_torque_sq (u v : HQ) (huP : IsPureSpin u) (hvP : IsPureSpin v) :
    qEq (dot3 (hComm (alignTorque u v) u) v) (qMul qTwo (hNormSq (alignTorque u v))) :=
  have s1 := qEq_trans (qEq_symm (qNeg_neg _)) (qNeg_congr (qEq_symm (pure_mul_w_eq_neg_dot3 _ v (continuous_spin_preserves_scalar _ u) hvP)))
  have hTwoΩ := hEq_symm (hEq_trans (hScale_scale qTwo qHalf (hComm u v)) (hEq_trans (hScale_congr qMul_two_half (hEq_refl _)) (hScale_one_id _)))
  have s3 := hRe_mul_two_self (alignTorque u v) (hComm u v) (alignTorque_pure u v) hTwoΩ
  let _ := huP
  qEq_trans s1 (qEq_trans (qNeg_congr (qEq_trans (hRe_comm_mul_eq (alignTorque u v) u v) s3)) (qNeg_neg _))

theorem spin_ball_alignment_dissipation (u v : HQ)
    (huP : IsPureSpin u) (hvP : IsPureSpin v) (huU : IsUnitSpin u) (hvU : IsUnitSpin v) :
    PAnd (qEq (dot3 (hComm (alignTorque u v) u) v) (qMul qTwo (qMul (alignPhi u v) (qSub qTwo (alignPhi u v)))))
         (qNonneg (dot3 (hComm (alignTorque u v) u) v)) :=
  let d := dot3 u v; let Φ := alignPhi u v
  have hPyth := qEq_trans (qEq_symm (qAdd_sub_cancel (hNormSq (alignTorque u v)) (qSq d)))
                  (qSub_congr (qEq_trans (qAdd_comm _ _) (spin_ball_pythagoras u v huP hvP huU hvU)) (qEq_refl (qSq d)))
  have e2mPhi : qEq (qSub qTwo Φ) (qAdd qOne d) :=
    have eNeg := qEq_trans (qNeg_add qOne (qNeg d)) (qAdd_congr (qEq_refl qNegOne) (qNeg_neg d))
    qEq_trans (qAdd_congr (qEq_refl qTwo) eNeg)
      (qEq_trans (qAdd4 qOne qOne qNegOne d) (qEq_trans (qAdd_congr (qAdd_neg_self qOne) (qEq_refl _)) (qAdd_zero_left _)))
  have eDiffSq : qEq (qMul Φ (qAdd qOne d)) (qSub qOne (qSq d)) :=
    have t2 := qAdd_congr (qMul_one_right Φ) (qEq_trans (qSub_mul_r qOne d d) (qSub_congr (qMul_one_left d) (qEq_refl (qSq d))))
    have t3 := qEq_trans (qAdd_assoc qOne (qNeg d) _) (qAdd_congr (qEq_refl qOne)
      (qEq_trans (qEq_symm (qAdd_assoc (qNeg d) d _)) (qEq_trans (qAdd_congr (qNeg_add_self d) (qEq_refl _)) (qAdd_zero_left _))))
    qEq_trans (qMul_add Φ qOne d) (qEq_trans t2 t3)
  have hRate := spin_ball_alignment_rate_eq_two_torque_sq u v huP hvP
  have hEq := qEq_trans hRate (qMul_congr (qEq_refl qTwo) (qEq_trans hPyth (qEq_symm (qEq_trans (qMul_congr (qEq_refl Φ) e2mPhi) eDiffSq))))
  have hNonneg := qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_right qTwo)))
    (qLe_trans (qLe_of_eq (qMul_comm qTwo qZero))
      (qLe_trans (qLe_mul_nonneg (hNormSq_nonneg (alignTorque u v)) (qNonneg_ofPos posTwo))
        (qLe_trans (qLe_of_eq (qMul_comm _ qTwo)) (qLe_of_eq (qEq_symm hRate)))))
  PAnd.intro hEq hNonneg

theorem spin_ball_strictly_aligns (u v : HQ) (huP : IsPureSpin u) (hvP : IsPureSpin v)
    (hTorquePos : qPos (hNormSq (alignTorque u v))) : qPos (dot3 (hComm (alignTorque u v) u) v) :=
  qLt_rw (qEq_refl qZero) (qEq_symm (spin_ball_alignment_rate_eq_two_torque_sq u v huP hvP)) (qPos_mul_pos qPos_two hTorquePos)

-- ============================================================================
-- 6. The Universal Governing Law of Time (`Governed`, `erased`, `=`, `≤`, `<`, `≠`)
--    Categories define what exists and how it moves; THIS Law governs all of them:
--      `Φ(before) = Φ(after) + erased(before, after)`,  `erased ≥ 0`!
-- ============================================================================

/-- Exact constructive zero-axiom decision procedure on `Q` (`a ≤ b` vs `b < a`). -/
def qLeDec (a b : Q) : Bool :=
  nLeDec (nAdd (nMul a.num.p b.den) (nMul b.num.n a.den))
         (nAdd (nMul b.num.p a.den) (nMul a.num.n b.den))

theorem qLe_of_dec {a b : Q} (h : PEq (qLeDec a b) true) : qLe a b :=
  nLeDec_true _ _ h

theorem qLt_of_dec {a b : Q} (h : PEq (qLeDec b a) false) : qLt a b :=
  nLeDec_false _ _ h

theorem qNonneg_sub_of_qLe {a b : Q} (h : qLe a b) : qNonneg (qSub b a) :=
  qLe_trans (qLe_of_eq (qEq_symm (qAdd_neg_self a))) (qLe_add_le h (qLe_refl (qNeg a)))

theorem qLe_of_qNonneg_sub {a b : Q} (h : qNonneg (qSub b a)) : qLe a b :=
  qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_left a)))
    (qLe_trans (qLe_add_le h (qLe_refl a)) (qLe_of_eq (qSub_add_cancel b a)))

theorem qPos_sub_of_qLt {a b : Q} (h : qLt a b) : qPos (qSub b a) :=
  have hLe : qNonneg (qSub b a) :=
    qNonneg_sub_of_qLe (match h with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek))
  have hNe : PNot (qEq qZero (qSub b a)) := fun hZ =>
    qLt_not_le h (qLe_of_eq (qEq_trans (qEq_symm (qSub_add_cancel b a))
      (qEq_trans (qAdd_congr (qEq_symm hZ) (qEq_refl a)) (qAdd_zero_left a))))
  qLt_of_le_ne hLe hNe

/-- Any category/world governed by the Law of Time (`Φ ≥ 0` exergy / surplus / negentropy).
    Categories specify their carrier `α`, their motion, and their exergy `phi : α → Q`.
    The Law itself fixes ALL proving relations (`=`, `≤`, `<`, `≥`, `>`, `≠`, `≰`, `≱`)
    strictly in the kernel — no stdlib module can alter or bypass the Law. -/
class Governed (α : Type) where
  phi : α → Q
  phi_nonneg : (a : α) → qNonneg (phi a)
  eq : α → α → Prop
  eq_of_peq : {a b : α} → PEq a b → eq a b
  eq_symm : {a b : α} → eq a b → eq b a
  eq_trans : {a b c : α} → eq a b → eq b c → eq a c
  eq_imp_phi : {a b : α} → eq a b → qEq (phi a) (phi b)

/-- Exergy / surplus erased in flowing from `before` down to `after`: `Φ(before) - Φ(after)`. -/
def erased {α : Type} [Governed α] (before after : α) : Q :=
  qSub (Governed.phi before) (Governed.phi after)

/-- Law 1 (Equilibrium / Zero Erasure): `a = b`. -/
def Equilibrium {α : Type} [Governed α] (a b : α) : Prop :=
  Governed.eq a b

/-- Law 2 (No Free Lunch / Valid Flow): `a ≤ b` iff `erased(b, a) = Φ(b) - Φ(a) ≥ 0`. -/
def Flow {α : Type} [Governed α] (a b : α) : Prop :=
  qNonneg (erased b a)

/-- Opposite flow: `a ≥ b` iff `b ≤ a`. -/
def OppFlow {α : Type} [Governed α] (a b : α) : Prop :=
  Flow b a

/-- Law 3 (Strict Arrow of Time): `a < b` iff `erased(b, a) = Φ(b) - Φ(a) > 0`. -/
def StrictFlow {α : Type} [Governed α] (a b : α) : Prop :=
  qPos (erased b a)

/-- Opposite strict Arrow of Time: `a > b` iff `b < a`. -/
def StrictOppFlow {α : Type} [Governed α] (a b : α) : Prop :=
  StrictFlow b a

/-- Law 4 (Obstruction / Free-Lunch Violation): `a ≰ b` iff flow from `b` to `a` is forbidden. -/
def NoFlow {α : Type} [Governed α] (a b : α) : Prop :=
  PNot (Flow a b)

/-- Obstruction to opposite flow: `a ≱ b`. -/
def NoOppFlow {α : Type} [Governed α] (a b : α) : Prop :=
  PNot (Flow b a)

/-- Obstruction to equilibrium: `a ≠ b`. -/
def Apart {α : Type} [Governed α] (a b : α) : Prop :=
  PNot (Equilibrium a b)

-- Universal Kernel Theorems of the Law of Time (hold for EVERY `Governed α` category!):

theorem equilibrium_of_peq {α : Type} [Governed α] {a b : α} (h : PEq a b) : Equilibrium a b :=
  Governed.eq_of_peq h

theorem equilibrium_refl {α : Type} [Governed α] (a : α) : Equilibrium a a :=
  Governed.eq_of_peq .refl

theorem equilibrium_imp_zero_erasure {α : Type} [Governed α] {a b : α} (h : Equilibrium a b) :
    qEq (erased b a) qZero :=
  qEq_trans (qSub_congr (qEq_symm (Governed.eq_imp_phi h)) (qEq_refl _)) (qAdd_neg_self _)

theorem flow_of_eq {α : Type} [Governed α] {a b : α} (h : Equilibrium a b) : Flow a b :=
  qNonneg_sub_of_qLe (qLe_of_eq (Governed.eq_imp_phi h))

theorem flow_refl_law {α : Type} [Governed α] (a : α) : Flow a a :=
  qNonneg_sub_of_qLe (qLe_refl (Governed.phi a))

theorem flow_trans_law {α : Type} [Governed α] {a b c : α} (h1 : Flow a b) (h2 : Flow b c) : Flow a c :=
  qNonneg_sub_of_qLe (qLe_trans (qLe_of_qNonneg_sub h1) (qLe_of_qNonneg_sub h2))

theorem flow_of_phi_dec {α : Type} [Governed α] {a b : α}
    (h : PEq (qLeDec (Governed.phi a) (Governed.phi b)) true) : Flow a b :=
  qNonneg_sub_of_qLe (qLe_of_dec h)

theorem oppFlow_of_flow {α : Type} [Governed α] {a b : α} (h : Flow b a) : OppFlow a b := h

theorem strictFlow_of_phi_dec {α : Type} [Governed α] {a b : α}
    (h : PEq (qLeDec (Governed.phi b) (Governed.phi a)) false) : StrictFlow a b :=
  qPos_sub_of_qLt (qLt_of_dec h)

theorem strictOppFlow_of_strictFlow {α : Type} [Governed α] {a b : α}
    (h : StrictFlow b a) : StrictOppFlow a b := h

theorem noFlow_of_phi_dec {α : Type} [Governed α] {a b : α}
    (h : PEq (qLeDec (Governed.phi a) (Governed.phi b)) false) : NoFlow a b :=
  fun hFlow => qLt_not_le (qLt_of_dec h) (qLe_of_qNonneg_sub hFlow)

theorem noOppFlow_of_noFlow {α : Type} [Governed α] {a b : α} (h : NoFlow b a) : NoOppFlow a b := h

theorem apart_of_noFlow_left {α : Type} [Governed α] {a b : α} (h : NoFlow a b) : Apart a b :=
  fun hEq => h (flow_of_eq hEq)

theorem apart_of_noFlow_right {α : Type} [Governed α] {a b : α} (h : NoFlow b a) : Apart a b :=
  fun hEq => h (flow_of_eq (Governed.eq_symm hEq))

end ToN
