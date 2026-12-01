import grh.Arithmetic

/-! Gaussian theta series and their Mellin transforms. -/

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- The two Gaussian test functions are exp(-πx²) and x exp(-πx²). -/
noncomputable def gaussianMonomial (j : Fin 2) (x : Real) : Real :=
  x^j.val * Real.exp (-Real.pi*x^2)

/-- The n-th summand corresponds to the positive integer n+1. -/
noncomputable def gaussianTheta (j : Fin 2) (c : Nat → Complex) (t : Real) : Complex :=
  tsum (fun n : Nat => c (n+1)*ofReal (gaussianMonomial j (((n+1 : Nat) : Real)*t)))

/-- The tail is integrated after translating the lower endpoint r to 0. -/
noncomputable def thetaTailIntegral (j : Fin 2) (c : Nat → Complex) (r : Real) : Real :=
  (intIoi (fun x => ofReal (cNorm (gaussianTheta j c (r+x))/Real.sqrt (r+x)))).re

noncomputable def gaussianMellin (j : Fin 2) (s : Complex) : Complex :=
  intIoi (fun x => cpow x (s-1) * ofReal (gaussianMonomial j x))

theorem norm_gaussianMonomial_le (j : Fin 2) {t : Real} (ht : 0 ≤ t) :
    cNorm (ofReal (gaussianMonomial j t)) ≤ 3*Real.exp (-t)^2 := by
  have jcases : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
  have hp : 0≤ t^j.val ∧ t^j.val ≤ 1+t := by rcases jcases with h | h <;> rw [h] <;> grind only
  have nonneg := OrderedRing.mul_nonneg hp.1 (Preorder.le_of_lt (Real.exp_pos (-Real.pi*t^2)))
  rw [gaussianMonomial,cNorm_ofReal_nonneg nonneg]
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right
    (IsPreorder.le_trans _ _ _ hp.2 (Real.add_one_le_exp_of_nonneg ht))
    (Preorder.le_of_lt (Real.exp_pos (-Real.pi*t^2)))
  have hπ := OrderedRing.mul_nonneg (show 0≤Real.pi-3 by have := Real.pi_gt_three; grind only)
    (OrderedRing.sq_nonneg (a := t))
  have sq := OrderedRing.sq_nonneg (a := t-1/2)
  have expbound := Real.exp_mono (show t + -Real.pi*t^2 ≤ 1+(-t + -t) by grind only)
  rw [Real.exp_add,Real.exp_add 1,Real.exp_add (-t)] at expbound
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt Real.exp_one_lt_three)
    (OrderedRing.sq_nonneg (a := Real.exp (-t)))
  grind only

/-- A common majorant for the finite subsums bounds the norm of the unconditional sum. -/
theorem HasSum.norm_le_of_majorant {I : Type _} {f : I → Complex} {b : I → Real} {s : Complex} {B : Real}
    (hs : HasSum f s) (hb : HasSum (fun n => ofReal (b n)) (ofReal B))
    (h : ∀ n, cNorm (f n) ≤ b n) : cNorm s ≤ B := by
  change cNorm s ≤ (ofReal B).re
  apply norm_bound_of_limits
  intro ε he
  have hd : 0<ε/2 := by grind only
  obtain ⟨A, ha⟩ := hs (ε/2) hd
  obtain ⟨K, hk⟩ := hb (ε/2) hd
  obtain ⟨J,hJ,cover⟩ := exists_nodup_cover (A++K)
  have finite (L : List I) : cNorm (sumOver f L) ≤ (sumOver (fun n => ofReal (b n)) L).re := by
    induction L with
    | nil => change cNorm 0≤0; rw [cNorm_zero]; grind only
    | cons i L ih =>
      have tri := cNorm_add_le (f i) (sumOver f L)
      have hi := h i
      change cNorm (f i+sumOver f L) ≤ (ofReal (b i)+sumOver (fun n => ofReal (b n)) L).re
      rw [add_re,ofReal_re]; grind only
  exact ⟨_,_,finite J,ha J hJ (fun _ h => cover (List.mem_append.mpr (.inl h))),
    hk J hJ (fun _ h => cover (List.mem_append.mpr (.inr h)))⟩

theorem summable_and_norm_gaussianTheta_le (j : Fin 2) {c : Nat → Complex} {t : Real}
    (hc : ∀ n, cNorm (c n) ≤ 1) (ht : 0<t) :
    Summable (fun n : Nat => c (n+1)*ofReal (gaussianMonomial j (((n+1 : Nat) : Real)*t))) ∧
      cNorm (gaussianTheta j c t) ≤ 3*Real.exp (-t)/t := by
  let q := Real.exp (-t)
  let v := q*q
  let f := fun n : Nat => c (n+1)*ofReal (gaussianMonomial j (((n+1 : Nat) : Real)*t))
  have hq : 0<q := Real.exp_pos _
  have hl : q<1 := by have := Real.exp_strictMono (show -t<0 by grind only); rw [Real.exp_zero] at this; exact this
  have hv : 0<v ∧ v<1 := by
    have p := OrderedRing.mul_pos hq hq
    have l := OrderedRing.mul_lt_mul_of_pos_right hl hq
    dsimp [v]; grind only
  have epow (n : Nat) : Real.exp (-((n : Real)*t))=q^n := by
    induction n with
    | zero => rw [show -(((0 : Nat) : Real)*t)=0 by grind only, Real.exp_zero,Semiring.pow_zero]
    | succ n ih =>
      rw [Semiring.natCast_succ, show -(((n : Real)+1)*t) = -((n : Real)*t)+(-t) by grind only,
        Real.exp_add,ih,Semiring.pow_succ]
  have bound (n : Nat) : cNorm (f n) ≤ 3*v^(n+1) := by
    have nn := OrderedRing.natCast_nonneg (R := Real) (a := n+1)
    have h := norm_gaussianMonomial_le j (OrderedRing.mul_nonneg nn (Preorder.le_of_lt ht))
    rw [epow] at h
    have m := OrderedRing.mul_le_mul_of_nonneg_right (hc (n+1))
      (cNorm_nonneg (ofReal (gaussianMonomial j (((n+1 : Nat) : Real)*t))))
    rw [Semiring.one_mul] at m
    dsimp [f]; rw [cNorm_mul]
    dsimp [v]; rw [CommSemiring.mul_pow]
    exact IsPreorder.le_trans _ _ _ m (by grind only)
  let B := 3*v/(1-v)
  have hn : 1-v≠0 := by grind only
  have geo := hasSum_geometric (z := ofReal v) (by rw [cNorm_ofReal_nonneg (Preorder.le_of_lt hv.1)]; exact hv.2)
  have major := geo.mul_left (ofReal (3*v))
  have rep : (fun k : Nat => ofReal (3*v)*(ofReal v)^k) = fun k => ofReal (3*v^(k+1)) := by
    funext k; rw [← ofReal_pow, ← ofReal_mul,Semiring.pow_succ]; congr 1; grind only
  have total : ofReal (3*v)*(1-ofReal v)⁻¹=ofReal B := by
    have nz : (1:Complex)-ofReal v≠0 := by intro h; have e := congrArg Complex.re h; change 1 + -v=0 at e; grind only
    have d : ofReal B*(1-ofReal v)=ofReal (3*v) := by
      have hc := Field.div_mul_cancel (x := 3*v) hn
      dsimp [B]; apply Complex.ext <;> simp only [mul_re,mul_im,sub_re,sub_im,ofReal_re,ofReal_im,one_re,one_im] <;> grind only
    rw [← d,Semiring.mul_assoc, Field.mul_inv_cancel nz,Semiring.mul_one]
  rw [rep,total] at major
  obtain ⟨s, hs⟩ := summable_of_norm_le bound (show Summable _ from ⟨_,major⟩)
  refine ⟨⟨s,hs⟩, ?_⟩
  change cNorm (tsum f) ≤ _
  rw [hs.tsum_eq]
  have hnorm := hs.norm_le_of_majorant major bound
  apply IsPreorder.le_trans _ _ _ hnorm
  have e := Real.add_one_le_exp_of_nonneg (Preorder.le_of_lt ht)
  have prod : q*Real.exp t=1 := by dsimp [q]; rw [← Real.exp_add,show -t+t=0 by grind only,Real.exp_zero]
  have eq := OrderedRing.mul_le_mul_of_nonneg_left e (Preorder.le_of_lt hq)
  have sq := OrderedRing.mul_lt_mul_of_pos_right hl hq
  have denom : 0<1-v := by grind only
  have matchB : B*(1-v)=3*v := Field.div_mul_cancel hn
  have matchT : (3*q/t)*t=3*q := Field.div_mul_cancel (show t≠0 by grind only)
  have compare : 3*v*t ≤ 3*q*(1-v) := by
    dsimp [v] at *
    have e' : q*t ≤ 1-q*q := by grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left e' (show 0≤3*q by grind only)
    grind only
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right ht).mp
  rw [matchT]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right denom).mp
  rw [show B*t*(1-v)=B*(1-v)*t by grind only,matchB]
  exact compare

end RH.GRH

/-! ## Gaussian Mellin convergence and differentiability -/

namespace RH.GRH
open Kernel.Analysis Lean.Grind Std Complex

/-- Gaussian density in logarithmic coordinates, with a linear exponential weight. -/
noncomputable def gaussianLogWeight (j : Fin 2) (p A v : Real) : Real :=
  Real.exp ((A+(j.val : Real)*p)*v - Real.pi*Real.exp ((2*p)*v))

theorem gaussianLogWeight_eq (j : Fin 2) (p A v : Real) :
    gaussianLogWeight j p A v = Real.exp (A*v)*gaussianMonomial j (Real.exp (p*v)) := by
  have sq : (Real.exp (p*v))^2 = Real.exp ((2*p)*v) := by
    rw [show (2*p)*v = p*v+(p*v) by grind only, Real.exp_add]
    grind only
  have pow : (Real.exp (p*v))^j.val = Real.exp ((j.val : Real)*(p*v)) := by
    have jj : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
    rcases jj with eq|eq
    · rw [eq,Semiring.pow_zero]; change 1=Real.exp (0*(p*v)); rw [Semiring.zero_mul,Real.exp_zero]
    · rw [eq,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
      change Real.exp (p*v)=Real.exp (1*(p*v)); rw [Semiring.one_mul]
  unfold gaussianLogWeight gaussianMonomial
  rw [sq,pow,← Real.exp_add,← Real.exp_add]
  congr 1
  grind only

theorem gaussianLogWeight_lipschitz (j : Fin 2) (p A : Real) :
    Real.LocallyLipschitz (gaussianLogWeight j p A) := by
  have lin := Real.LocallyLipschitz.id.scale (A+(j.val : Real)*p)
  have inner := (Real.LocallyLipschitz.id.scale (2*p)).exp.scale (-Real.pi)
  have h := (lin.add inner).exp
  change Real.LocallyLipschitz (fun v => Real.exp ((A+(j.val : Real)*p)*v - Real.pi*Real.exp ((2*p)*v)))
  simpa only [_root_.id, Ring.neg_mul,Ring.sub_eq_add_neg] using h

theorem gaussianLogWeight_small (j : Fin 2) {v : Real} (hv : 0 ≤ v) :
    Real.abs (gaussianLogWeight j (-1) 1 v) ≤ Real.exp v := by
  rw [gaussianLogWeight,Real.abs_of_nonneg (Preorder.le_of_lt (Real.exp_pos _))]
  apply Real.exp_mono
  have jpos := OrderedRing.natCast_nonneg (R := Real) (a := j.val)
  have JV := OrderedRing.mul_nonneg jpos hv
  have P := OrderedRing.mul_nonneg (show 0≤Real.pi by have := Real.pi_gt_three; grind only)
    (Preorder.le_of_lt (Real.exp_pos ((2*(-1))*v)))
  grind only

theorem gaussianLogWeight_large (j : Fin 2) (M : Real) {v : Real} (hv : 0 ≤ v) :
    Real.abs (gaussianLogWeight j 1 (M+1) v) ≤ Real.exp ((M+(j.val : Real))^2)*Real.exp v := by
  rw [gaussianLogWeight,Real.abs_of_nonneg (Preorder.le_of_lt (Real.exp_pos _)),← Real.exp_add]
  apply Real.exp_mono
  have quad : v^2 ≤ Real.exp (2*v) := by
    by_cases hz : v=0
    · rw [hz,Semiring.mul_zero,Real.exp_zero]; grind only
    have h := Real.pow_le_exp_mul_fact (show 0<2*v by grind only) 2
    have factTwo : (Kernel.Analysis.fact 2 : Real) = 2 := rfl
    rw [factTwo] at h
    have := OrderedRing.sq_nonneg (a := v)
    grind only
  have pi := OrderedRing.mul_le_mul_of_nonneg_right (show 1≤Real.pi by have := Real.pi_gt_three; grind only)
    (Preorder.le_of_lt (Real.exp_pos (2*v)))
  have sq := OrderedRing.sq_nonneg (a := M+(j.val:Real)-v)
  have q0 := OrderedRing.sq_nonneg (a := M+(j.val:Real))
  have v0 := OrderedRing.sq_nonneg (a := v)
  rw [Semiring.mul_one]
  grind only

theorem integrable_gaussianLogWeight_small {s : Complex} (hs : 0 < s.re) (j : Fin 2) (k : Nat) :
    IntegrableIoi (laplaceMomentKernel (gaussianLogWeight j (-1) 1) k (s+2)) := by
  apply integrable_laplaceMomentKernel (C:=1) (by grind only)
    (fun a b _ hab => (gaussianLogWeight_lipschitz j (-1) 1).integrableOn hab)
    (fun v hv => by simpa only [Semiring.one_mul] using gaussianLogWeight_small j hv)
  show 2 < (s+2).re
  rw [add_re]; change 2 < s.re+2; grind only

theorem integrable_gaussianLogWeight_large {s : Complex} {M : Real} (hs : s.re < M) (j : Fin 2) (k : Nat) :
    IntegrableIoi (laplaceMomentKernel (gaussianLogWeight j 1 (M+1)) k (ofReal (M+2)-s)) := by
  apply integrable_laplaceMomentKernel (C:=Real.exp ((M+(j.val:Real))^2)) (Preorder.le_of_lt (Real.exp_pos _))
    (fun a b _ hab => (gaussianLogWeight_lipschitz j 1 (M+1)).integrableOn hab)
    (fun v hv => gaussianLogWeight_large j M hv)
  rw [sub_re,ofReal_re]; grind only

theorem gaussianMonomial_lipschitz (j : Fin 2) : Real.LocallyLipschitz (gaussianMonomial j) := by
  have sq := Real.LocallyLipschitz.id.mul Real.LocallyLipschitz.id
  have e := (sq.scale (-Real.pi)).exp
  have jj : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
  rcases jj with hz|ho
  · change Real.LocallyLipschitz (fun x => x^j.val*Real.exp (-Real.pi*x^2))
    simpa only [hz,Semiring.pow_zero,Semiring.one_mul,Semiring.pow_succ,_root_.id] using e
  · change Real.LocallyLipschitz (fun x => x^j.val*Real.exp (-Real.pi*x^2))
    simpa only [ho,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,_root_.id] using Real.LocallyLipschitz.id.mul e

private noncomputable def gaussianMellinLogKernel (j : Fin 2) (s : Complex) (v : Real) : Complex :=
  exp (s*ofReal v)*ofReal (gaussianMonomial j (Real.exp v))

theorem gaussianMellin_locallyIntegrable (j : Fin 2) (s : Complex) :
    LocallyIntegrableIoi (fun t => cpow t (s-1)*ofReal (gaussianMonomial j t)) := by
  intro a b ha hab
  have hb : 0<b := by grind only
  let A := Real.abs (Real.log a) + Real.abs (Real.log b)
  have bound (t : Real) (hat : a≤t) (htb : t≤b) : Real.abs (Real.log t) ≤ A := by
    have hlo := Real.log_mono_positive ha hat
    have hhi := Real.log_mono_positive (by grind only : 0<t) htb
    have la := (Real.abs_le_iff (Real.log a) _).mp (IsPreorder.le_refl _)
    have lb := (Real.abs_le_iff (Real.log b) _).mp (IsPreorder.le_refl _)
    rw [Real.abs_le_iff]; dsimp [A]; grind only
  have hL : 0≤a⁻¹ := by have := Field.IsOrdered.inv_pos_iff.mpr ha; grind only
  apply integrableOn_exp_real_weight (gaussianMonomial_lipschitz j) hab hL bound
  intro u v hau huv _
  have pos := Real.log_mono_positive (by grind only : 0<u) huv
  rw [Real.abs_of_nonneg (by grind only : 0≤Real.log v-Real.log u)]
  exact Real.log_secant_le ha hau huv

private theorem gaussianMellinLogKernel_proper (j : Fin 2) (s : Complex) (a b : Real) (hab : a≤b) :
    ∃ I, HasIntegralOn (gaussianMellinLogKernel j s) a b I := by
  have reg : Real.LocallyLipschitz (fun t => gaussianMonomial j (Real.exp t)) := by
    have eq (t : Real) : gaussianLogWeight j 1 0 t = gaussianMonomial j (Real.exp t) := by
      rw [gaussianLogWeight_eq,Semiring.zero_mul,Real.exp_zero,Semiring.one_mul,Semiring.one_mul]
    simpa only [show gaussianLogWeight j 1 0=(fun t => gaussianMonomial j (Real.exp t)) by funext t; exact eq t] using gaussianLogWeight_lipschitz j 1 0
  obtain ⟨B,_,bd⟩ := Real.LocallyLipschitz.id.bounded hab
  apply integrableOn_exp_real_weight (G:=id) reg hab (show (0:Real)≤1 by grind only) bd
  intro u v _ huv _
  change Real.abs (v-u)≤1*(v-u)
  rw [Real.abs_of_nonneg (by grind only : 0≤v-u),Semiring.one_mul]
  exact IsPreorder.le_refl _

private theorem gaussianLaplace_lower (j : Fin 2) (s : Complex) (v : Real) :
    laplaceMomentKernel (gaussianLogWeight j (-1) 1) 0 (s+2) v = gaussianMellinLogKernel j s (-v) := by
  unfold laplaceMomentKernel gaussianMellinLogKernel
  rw [Semiring.pow_zero,Semiring.one_mul,gaussianLogWeight_eq,Semiring.one_mul,ofReal_mul,← Complex.exp_ofReal,
    CommSemiring.mul_comm _ (exp ((1-(s+2))*ofReal v)), ← Semiring.mul_assoc,← exp_add]
  have minus : (-1:Real)*v = -v := by grind only
  rw [minus,show (1-(s+2))*ofReal v+ofReal v=s*ofReal (-v) by rw [show ofReal (-v) = -ofReal v by ton_prove]; grind only]

private theorem gaussianLaplace_upper (j : Fin 2) (s : Complex) (M v : Real) :
    laplaceMomentKernel (gaussianLogWeight j 1 (M+1)) 0 (ofReal (M+2)-s) v = gaussianMellinLogKernel j s v := by
  unfold laplaceMomentKernel gaussianMellinLogKernel
  rw [Semiring.pow_zero,Semiring.one_mul,gaussianLogWeight_eq,Semiring.one_mul,ofReal_mul,← Complex.exp_ofReal,
    CommSemiring.mul_comm _ (exp ((1-(ofReal (M+2)-s))*ofReal v)), ← Semiring.mul_assoc,← exp_add]
  congr 2
  rw [ofReal_mul,ofReal_add,ofReal_add]
  change (1-(ofReal M+2-s))*ofReal v+(ofReal M+1)*ofReal v=s*ofReal v
  grind only

/-- Split the Gaussian Mellin integral at one into its two convergent Laplace integrals. -/
theorem hasIntegralIoi_gaussianMellin_split {s : Complex} {M : Real} (hs : 0<s.re) (hM : s.re<M) (j : Fin 2) :
    HasIntegralIoi (fun t => cpow t (s-1)*ofReal (gaussianMonomial j t))
      (intIoi (laplaceMomentKernel (gaussianLogWeight j (-1) 1) 0 (s+2))+
       intIoi (laplaceMomentKernel (gaussianLogWeight j 1 (M+1)) 0 (ofReal (M+2)-s))) := by
  have gaussianMellin_comp_exp (j : Fin 2) (s : Complex) (v : Real) :
      ofReal (Real.exp v)*(cpow (Real.exp v) (s-1)*ofReal (gaussianMonomial j (Real.exp v))) =
        gaussianMellinLogKernel j s v := by
    unfold gaussianMellinLogKernel cpow
    rw [Real.log_exp,← Complex.exp_ofReal,← Semiring.mul_assoc,← exp_add,show ofReal v+(s-1)*ofReal v=s*ofReal v by grind only]
  obtain ⟨X,hX⟩ := integrable_gaussianLogWeight_small hs j 0
  obtain ⟨Y,hY⟩ := integrable_gaussianLogWeight_large hM j 0
  have lo : HasIntegralIoi (fun v => gaussianMellinLogKernel j s (-v)) X := by
    simpa only [show laplaceMomentKernel (gaussianLogWeight j (-1) 1) 0 (s+2)=(fun v => gaussianMellinLogKernel j s (-v))
      by funext v; exact gaussianLaplace_lower j s v] using hX
  have hi : HasIntegralIoi (gaussianMellinLogKernel j s) Y := by
    simpa only [show laplaceMomentKernel (gaussianLogWeight j 1 (M+1)) 0 (ofReal (M+2)-s)=gaussianMellinLogKernel j s
      by funext v; exact gaussianLaplace_upper j s M v] using hY
  have full := HasIntegralLine.of_halves (gaussianMellinLogKernel_proper j s) lo hi
  have m := HasIntegralIoi.of_comp_exp (gaussianMellin_locallyIntegrable j s) (z:=X+Y) (by
    simpa only [gaussianMellin_comp_exp] using full)
  rw [hX.intIoi_eq,hY.intIoi_eq]
  exact m

theorem gaussianMellin_eq_laplace {s : Complex} {M : Real} (hs : 0<s.re) (hM : s.re<M) (j : Fin 2) :
    gaussianMellin j s =
      intIoi (laplaceMomentKernel (gaussianLogWeight j (-1) 1) 0 (s+2)) +
      intIoi (laplaceMomentKernel (gaussianLogWeight j 1 (M+1)) 0 (ofReal (M+2)-s)) :=
  (hasIntegralIoi_gaussianMellin_split hs hM j).intIoi_eq

theorem hasIntegralIoi_gaussianMellin {s : Complex} (hs : 0<s.re) (j : Fin 2) :
    HasIntegralIoi (fun t => cpow t (s-1)*ofReal (gaussianMonomial j t)) (gaussianMellin j s) := by
  have hM : s.re<s.re+1 := by grind only
  rw [gaussianMellin_eq_laplace hs hM j]
  exact hasIntegralIoi_gaussianMellin_split hs hM j

theorem gaussianMellin_hasDerivAt (j : Fin 2) {s : Complex} (hs : 0<s.re) :
    ∃ d, HasDerivAt (gaussianMellin j) d s := by
  let M := s.re+1
  have hM : s.re<M := by dsimp [M]; grind only
  let small := gaussianLogWeight j (-1) 1
  let large := gaussianLogWeight j 1 (M+1)
  let u := s+2
  let v := ofReal (M+2)-s
  have hu : 2<u.re := by change 2<s.re+2; grind only
  have hv : 2<v.re := by change 2<M+2 + (-s.re); grind only
  have p := hasDerivAt_laplaceMoment (E:=small) (C:=1) (show (0:Real)≤1 by grind only)
    (fun a b _ h => (gaussianLogWeight_lipschitz j (-1) 1).integrableOn h)
    (fun t ht => by simpa only [Semiring.one_mul] using gaussianLogWeight_small j ht) hu 0
  have q := hasDerivAt_laplaceMoment (E:=large) (C:=Real.exp ((M+(j.val:Real))^2))
    (Preorder.le_of_lt (Real.exp_pos _)) (fun _ _ _ h => (gaussianLogWeight_lipschitz j 1 (M+1)).integrableOn h)
    (fun t ht => gaussianLogWeight_large j M ht) hv 0
  have deriv := (HasDerivAt.translate (z:=s) 2 p).add (HasDerivAt.reflect (z:=s) (ofReal (M+2)) q)
  obtain ⟨r,hr,hlo,hhi⟩ := common_radius hs (show 0 < M-s.re by grind only)
  refine ⟨_,deriv.congr_ball hr (fun h hn => ?_)⟩
  have coord := (coordinates_le_cNorm h).1
  have low : 0<(s+h).re := by rw [add_re]; grind only
  have high : (s+h).re<M := by rw [add_re]; grind only
  exact (gaussianMellin_eq_laplace low high j).symm

/-- The Gaussian Mellin transform is complex differentiable in the right half-plane
and uniformly bounded on the closed strip one half ≤ Re s ≤ two. -/
theorem gaussianMellin_differentiableOn_and_bdd (j : Fin 2) :
    (∀ s : Complex, 0<s.re → ∃ d, HasDerivAt (gaussianMellin j) d s) ∧
    ∃ G : Real, ∀ s : Complex, (1:Real)/2 ≤ s.re → s.re≤2 → cNorm (gaussianMellin j s) ≤ G := by
  let C := Real.exp ((3+(j.val:Real))^2)
  refine ⟨fun _ h => gaussianMellin_hasDerivAt j h,⟨2+C,fun s low high => ?_⟩⟩
  have hs : 0<s.re := by grind only
  have hM : s.re < (3:Real) := by grind only
  have ul : 2+1/2≤(s+2).re := by change 2+1/2≤s.re+2; grind only
  have ur : 2+1≤(ofReal ((3:Real)+2)-s).re := by change 2+1≤3+2 + (-s.re); grind only
  have l := norm_laplace_zero_le (c := (1:Real)/2) (C:=1) (by grind only) (by grind only) ul
    (fun t ht => by simpa only [Semiring.one_mul] using gaussianLogWeight_small j ht) (integrable_gaussianLogWeight_small hs j 0)
  have r := norm_laplace_zero_le (c:=1) (C:=C) (by grind only) (by dsimp [C]; have := Real.exp_pos ((3+(j.val:Real))^2); grind only) ur
    (fun t ht => gaussianLogWeight_large j 3 ht) (integrable_gaussianLogWeight_large hM j 0)
  rw [gaussianMellin_eq_laplace hs hM]
  have tri := cNorm_add_le (intIoi (laplaceMomentKernel (gaussianLogWeight j (-1) 1) 0 (s+2)))
    (intIoi (laplaceMomentKernel (gaussianLogWeight j 1 (3+1)) 0 (ofReal (3+2)-s)))
  have hfrac : (1/2:Real)⁻¹=2 := by have := Field.mul_inv_cancel (by grind only : (1/2:Real) ≠ 0); grind only
  rw [hfrac,Semiring.one_mul] at l
  rw [Field.inv_one,Semiring.mul_one] at r
  grind only

end RH.GRH

#print axioms RH.GRH.hasIntegralIoi_gaussianMellin
#print axioms RH.GRH.gaussianMellin_eq_laplace
#print axioms RH.GRH.gaussianMellin_differentiableOn_and_bdd
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- Regroup a summable family by its finite fibres. -/
theorem HasSum.finite_fibers {I J : Type _} {f : I → Complex} {v : Complex}
    (h : HasSum f v) (index : I → J) (fiber : J → List I)
    (distinct : ∀ j, (fiber j).Nodup) (partition : ∀ i j, i∈fiber j ↔ index i=j) :
    HasSum (fun j => sumOver f (fiber j)) v := by
  intro ε he
  obtain ⟨K,large⟩ := h ε he
  refine ⟨K.map index,fun L hL covers => ?_⟩
  have enough : K ⊆ L.flatMap fiber := fun i hi => List.mem_flatMap.mpr
    ⟨index i,covers (List.mem_map.mpr ⟨i,hi,rfl⟩),(partition i _).mpr rfl⟩
  have nodup : (L.flatMap fiber).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun j _ => distinct j
    · apply hL.imp
      intro a b ne i hi k hk eq
      subst k
      exact ne (((partition i a).mp hi).symm.trans ((partition i b).mp hk))
  simpa only [sumOver,listSum_flatMap] using large _ nodup enough

@[ton_fold] theorem Complex.cpow_mul_base {x y : Real} (hx : 0<x) (hy : 0<y) (s : Complex) :
    cpow (x*y) s=cpow x s*cpow y s := by
  unfold cpow; rw [Real.log_mul hx hy,ofReal_add,Semiring.left_distrib,exp_add]

@[ton_fold] theorem Complex.cNorm_cpow {x : Real} (hx : 0<x) (s : Complex) :
    cNorm (cpow x s)=x^s.re := by
  rw [cpow,cNorm_exp,Real.rpow_of_pos hx,mul_re,ofReal_re,ofReal_im]
  grind only

noncomputable def dirichletTerm (a : Nat → Complex) (s : Complex) (n : Nat) :=
  a (n+1)*cpow ((n+1 : Nat) : Real) (-s)

def LSeriesHasSum (a : Nat → Complex) (s v : Complex) : Prop := HasSum (dirichletTerm a s) v

noncomputable def dirichletSeries (a : Nat → Complex) (s : Complex) := tsum (dirichletTerm a s)

noncomputable def dirichletConvolution (a b : Nat → Complex) (n : Nat) : Complex :=
  sumOver (fun d => a d*b (n/d)) (positiveDivisors n)

/-- Absolute convergence of a bounded-coefficient Dirichlet series right of one. -/
theorem absolute_dirichletSeries {a : Nat → Complex} {C : Real} {s : Complex}
    (bound : ∀ n, 0<n → cNorm (a n)≤C) (hs : 1<s.re) :
    Summable (fun k => ofReal (cNorm (dirichletTerm a s k))) := by
  have p := summable_pSeries hs
  obtain ⟨v,hv⟩ := p
  have scaled := hv.mul_left (ofReal C)
  have eq : (fun k : Nat => ofReal C*ofReal (((k : Real)+1)^(-s.re)))=
      fun k : Nat => ofReal (C*(((k : Real)+1)^(-s.re))) := funext fun _ => (ofReal_mul ..).symm
  rw [eq] at scaled
  apply summable_of_norm_le (b:=fun k : Nat => C*(((k : Real)+1)^(-s.re))) _ ⟨_,scaled⟩
  intro k
  have pos : 0<(k : Real)+1 := by have := OrderedRing.natCast_nonneg (R:=Real) (a:=k); grind only
  rw [cNorm_ofReal_nonneg (cNorm_nonneg _),dirichletTerm,cNorm_mul,Semiring.natCast_succ,cNorm_cpow pos,neg_re]
  exact OrderedRing.mul_le_mul_of_nonneg_right (bound _ (by omega)) (Preorder.le_of_lt (Real.rpow_pos pos _))

/-- Multiplication of Dirichlet series groups positive factor pairs by their product. -/
theorem LSeriesHasSum.convolution {a b : Nat → Complex} {s x y : Complex}
    (ha : LSeriesHasSum a s x) (hb : LSeriesHasSum b s y)
    (na : Summable (fun k => ofReal (cNorm (dirichletTerm a s k))))
    (nb : Summable (fun k => ofReal (cNorm (dirichletTerm b s k)))) :
    LSeriesHasSum (dirichletConvolution a b) s (x*y) := by
  let index := fun p : Nat × Nat => (p.1+1)*(p.2+1)-1
  let pair := fun n d : Nat => (d-1,(n+1)/d-1)
  let fiber := fun n => (positiveDivisors (n+1)).map (pair n)
  have nodup (n : Nat) : (fiber n).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (positiveDivisors_nodup _)
    intro d e hd he neq eq
    have h₁ := (mem_positiveDivisors.mp hd).2.1
    have h₂ := (mem_positiveDivisors.mp he).2.1
    have equal := congrArg Prod.fst eq
    change d-1=e-1 at equal
    omega
  have partition (p : Nat × Nat) (n : Nat) : p∈fiber n ↔ index p=n := by
    obtain ⟨i,j⟩ := p
    constructor
    · intro h
      obtain ⟨d,hd,eq⟩ := List.mem_map.mp h
      obtain ⟨_,dp,dvd⟩ := mem_positiveDivisors.mp hd
      have pp := Nat.div_pos (Nat.le_of_dvd (by omega) dvd) dp
      have me := Nat.div_mul_cancel dvd
      rw [Nat.mul_comm] at me
      rw [←eq]
      change (d-1+1)*((n+1)/d-1+1)-1=n
      rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),me]; omega
    · intro e
      change (i+1)*(j+1)-1=n at e
      have pos := Nat.mul_pos (Nat.zero_lt_succ i) (Nat.zero_lt_succ j)
      have nn : n+1=(i+1)*(j+1) := by rw [←e,Nat.sub_add_cancel pos]
      apply List.mem_map.mpr
      refine ⟨i+1,mem_positiveDivisors.mpr ⟨by omega,by omega,⟨j+1,nn⟩⟩,?_⟩
      dsimp only [pair]; rw [nn,Nat.mul_div_cancel_left _ (by omega)]; rfl
  have total := (HasSum.product_family (show HasSum _ x from ha) (show HasSum _ y from hb) na nb).finite_fibers index fiber nodup partition
  have row (n : Nat) : sumOver (fun p : Nat × Nat => dirichletTerm a s p.1 * dirichletTerm b s p.2) (fiber n)=dirichletTerm (dirichletConvolution a b) s n := by
    rw [dirichletTerm,dirichletConvolution]
    dsimp only [fiber,sumOver]
    rw [listSum_map,CommSemiring.mul_comm (listSum _ _),←listSum_scale]
    apply listSum_congr_on
    intro d hd
    obtain ⟨_,dp,dvd⟩ := mem_positiveDivisors.mp hd
    have ep := Nat.div_pos (Nat.le_of_dvd (by omega) dvd) dp
    have dpos := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr dp)
    have epos := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr ep)
    dsimp only [pair,dirichletTerm,Function.comp_def]
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    have mul : (n+1 : Nat)=d*((n+1)/d) := by rw [Nat.mul_comm,Nat.div_mul_cancel dvd]
    have pw := congrArg (fun m : Nat => cpow (m : Real) (-s)) mul
    simp only [Semiring.natCast_mul,cpow_mul_base (show 0<(d : Real) from dpos) (show 0<(((n+1)/d : Nat) : Real) from epos)] at pw
    grind only
  change HasSum (dirichletTerm (dirichletConvolution a b) s) (x*y)
  rwa [funext row] at total

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

theorem LSeriesHasSum.of_abs {a : Nat → Complex} {s : Complex}
    (h : Summable (fun k => ofReal (cNorm (dirichletTerm a s k)))) :
    LSeriesHasSum a s (dirichletSeries a s) := by
  obtain ⟨x,hx⟩ := summable_of_summable_norm (f:=dirichletTerm a s) h
  change HasSum (dirichletTerm a s) (tsum (dirichletTerm a s))
  rwa [hx.tsum_eq]

noncomputable def moebiusTwist {M : Nat} (χ : DirichletChar M) (n : Nat) : Complex :=
  (moebius n : Complex)*χ (n : Int)

/-- Möbius inversion and complete multiplicativity give the unit Dirichlet convolution. -/
theorem moebius_convolution_character {M : Nat} (χ : DirichletChar M) (n : Nat) :
    dirichletConvolution (moebiusTwist χ) (fun k => χ (k : Int)) n=if n=1 then 1 else 0 := by
  unfold dirichletConvolution sumOver
  have reps : listSum (fun d => moebiusTwist χ d * χ ((n/d : Nat) : Int)) (positiveDivisors n)=
      χ (n : Int)*listSum (fun d => (moebius d : Complex)) (positiveDivisors n) := by
    rw [←listSum_scale]; apply listSum_congr_on
    intro d hd
    have dvd := (mem_positiveDivisors.mp hd).2.2
    have eq : d*(n/d)=n := by rw [Nat.mul_comm,Nat.div_mul_cancel dvd]
    have mult := χ.map_mul (d : Int) ((n/d : Nat) : Int)
    rw [←Int.natCast_mul,eq] at mult
    change χ (n : Int)=χ (d : Int)*χ ((n/d : Nat) : Int) at mult
    dsimp only [moebiusTwist]
    rw [mult]; grind only
  have hom := listSum_hom (fun x : Int => (x : Complex)) (Ring.intCast_zero (α:=Complex))
    (fun x y => Ring.intCast_add ..) moebius (positiveDivisors n)
  rw [reps,hom,moebius_divisor_sum]
  by_cases e : n=1
  · subst n; simp only [ite_true,Int.natCast_one,Ring.intCast_one,χ.map_one,Semiring.mul_one]
  · simp only [ite_eq_right e,Ring.intCast_zero,Semiring.mul_zero]

theorem lSeriesHasSum_unit (s : Complex) : LSeriesHasSum (fun n => if n=1 then 1 else 0) s 1 := by
  have single := HasSum.single (I:=Nat) 0 (1 : Complex)
  have eq (n : Nat) : dirichletTerm (fun k => if k=1 then 1 else 0) s n = if n=0 then 1 else 0 := by
    cases n with
    | zero => simp only [dirichletTerm,Nat.zero_add,ite_true,Semiring.natCast_one,cpow,Real.log_one,
        show ofReal 0=0 from rfl,Semiring.mul_zero,Complex.exp_zero,Semiring.one_mul]
    | succ n =>
      rw [dirichletTerm,ite_eq_right (by omega : n+1+1≠1),Semiring.zero_mul,ite_eq_right (by omega : n+1≠0)]
  change HasSum _ _
  rwa [funext eq]

/-- On a half-plane of absolute convergence the Möbius twist gives the reciprocal L-series. -/
theorem dirichletSeries_mul_moebiusTwist {M : Nat} (χ : DirichletChar M) {s : Complex}
    (a : Summable (fun k => ofReal (cNorm (dirichletTerm (fun n => χ (n : Int)) s k))))
    (b : Summable (fun k => ofReal (cNorm (dirichletTerm (moebiusTwist χ) s k)))) :
    dirichletSeries (fun n => χ (n : Int)) s*dirichletSeries (moebiusTwist χ) s=1 := by
  have h := (LSeriesHasSum.of_abs b).convolution (LSeriesHasSum.of_abs a) b a
  rw [funext (moebius_convolution_character χ)] at h
  exact (CommSemiring.mul_comm ..).trans (HasSum.unique h (lSeriesHasSum_unit s))

theorem moebiusTwist_norm_le_one {M : Nat} (hM : 0<M) (χ : DirichletChar M) (n : Nat) :
    cNorm (moebiusTwist χ n)≤1 := by
  have hb := DirichletChar.norm_le_one hM χ (n : Int)
  rcases moebius_range n with e | e | e <;>
    simp only [moebiusTwist,e,Ring.intCast_neg,Ring.intCast_one,Ring.intCast_zero,cNorm_mul,
      cNorm_neg,cNorm_one,cNorm_zero,Semiring.zero_mul,Semiring.one_mul] <;> grind only

/-- The absolutely convergent Dirichlet L-series has the Möbius twist as its inverse. -/
theorem dirichletSeries_inverse {M : Nat} (hM : 0<M) (χ : DirichletChar M) {s : Complex} (hs : 1<s.re) :
    dirichletSeries (fun n => χ (n : Int)) s*dirichletSeries (moebiusTwist χ) s=1 :=
  dirichletSeries_mul_moebiusTwist χ (absolute_dirichletSeries (fun n _ => DirichletChar.norm_le_one hM χ (n : Int)) hs)
    (absolute_dirichletSeries (fun n _ => moebiusTwist_norm_le_one hM χ n) hs)

/-- Absolute-convergence half-plane nonvanishing follows from the explicit inverse series. -/
theorem dirichletSeries_ne_zero {M : Nat} (hM : 0<M) (χ : DirichletChar M) {s : Complex} (hs : 1<s.re) :
    dirichletSeries (fun n => χ (n : Int)) s≠0 := by
  intro zero
  have inverse := dirichletSeries_inverse hM χ hs
  rw [zero,Semiring.zero_mul] at inverse
  exact Field.zero_ne_one (α:=Complex) inverse

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

/-- A finite subsum of nonnegative terms is bounded by the sum of the family. -/
theorem HasSum.subsum_le {I : Type _} {f : I → Real} {x : Complex} (hf : ∀ i, 0≤f i)
    (h : HasSum (fun i => ofReal (f i)) x) {L : List I} (hl : L.Nodup) : sumRealOver f L≤x.re := by
  by_cases done : sumRealOver f L≤x.re
  · exact done
  have pos : 0<sumRealOver f L-x.re := by grind only
  obtain ⟨K,near⟩ := h _ pos
  obtain ⟨J,hJ,covers⟩ := exists_nodup_cover (K++L)
  have le := sumRealOver_le_of_subset hf hl (fun _ i => covers (List.mem_append.mpr (.inr i)))
  have close := near J hJ (fun _ i => covers (List.mem_append.mpr (.inl i)))
  have eq := listSum_hom ofReal (show ofReal 0=0 from rfl) ofReal_add f J
  change sumOver (fun i => ofReal (f i)) J=ofReal (sumRealOver f J) at eq
  rw [eq] at close
  have coord := re_le_cNorm (ofReal (sumRealOver f J)-x)
  rw [sub_re,ofReal_re] at coord
  grind only

/-- An absolutely summable family of row bounds controls the entire double sum. -/
theorem summable_prod_of_row_bounds {I J : Type _} {f : I × J → Real} {b : I → Real}
    (nn : ∀ p, 0≤f p) (bn : ∀ i, 0≤b i)
    (rows : ∀ i (S : List J), S.Nodup → sumRealOver (fun j => f (i,j)) S≤b i)
    (sum : Summable (fun i => ofReal (b i))) : Summable (fun p => ofReal (f p)) := by
  obtain ⟨u,hu⟩ := sum
  apply summable_of_nonneg_subsums_bounded nn
  refine ⟨u.re,fun L hL => ?_⟩
  obtain ⟨A,hA,ac⟩ := exists_nodup_cover (L.map Prod.fst)
  obtain ⟨B,hB,bc⟩ := exists_nodup_cover (L.map Prod.snd)
  let rectangle := A.flatMap (fun i => B.map (fun j => (i,j)))
  have covered : L ⊆ rectangle := by
    rintro ⟨i,j⟩ hi
    exact List.mem_flatMap.mpr ⟨i,ac (List.mem_map.mpr ⟨(i,j),hi,rfl⟩),
      List.mem_map.mpr ⟨j,bc (List.mem_map.mpr ⟨(i,j),hi,rfl⟩),rfl⟩⟩
  have upper := sumRealOver_le_of_subset nn hL covered
  simp only [rectangle,sumRealOver,listSum_flatMap,listSum_map] at upper
  have row := listSum_mono (xs:=A) (f:=fun i => listSum (fun j => f (i,j)) B) (g:=b) (fun i _ => rows i B hB)
  exact IsPreorder.le_trans _ _ _ upper (IsPreorder.le_trans _ _ _ row (hu.subsum_le bn hA))

theorem Complex.hasSum_exp_normSeries (z : Complex) :
    HasSum (fun k => ofReal (cNorm (expTerm z k))) (ofReal (Real.exp (cNorm z))) := by
  have base := expSeriesSum_hasSum (ofReal (cNorm z))
  rw [expSeriesSum_eq_exp,exp_ofReal] at base
  have eq (k : Nat) : expTerm (ofReal (cNorm z)) k=ofReal (cNorm (expTerm z k)) := by
    have wp : 0≤Real.ofRat ((fact k : Rat)⁻¹) := (Real.ofRat_le_ofRat 0 _).mpr
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (fact_pos k))))
    rw [expTerm,expTerm,cNorm_mul,cNorm_pow,cNorm_ofReal_nonneg wp,ofReal_mul,ofReal_pow]
  rwa [funext eq] at base

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- The nth finite difference with the sign convention f(k) − f(k+1). -/
private noncomputable def backwardDifference (f : Nat → Complex) : Nat → Nat → Complex
  | 0, k => f k
  | n+1, k => backwardDifference f n k - backwardDifference f n (k+1)

/-- The numerator of Hasse's series for one arithmetic progression.
For the progression a, a+M, … the meromorphic series is this numerator divided by M(s−1). -/
noncomputable def progressionNumerator (M a : Nat) (s : Complex) : Complex :=
  tsum (fun n : Nat => backwardDifference (fun k => cpow ((a+M*k : Nat) : Real) (1-s)) n 0 /
    ((n+1 : Nat) : Complex))

/-- Constant Laurent coefficient at one for the progression a, a+M, … . -/
noncomputable def progressionFinitePart (M a : Nat) : Complex :=
  tsum (fun k : Nat => (((a+M*k : Nat) : Complex))⁻¹ -
    ofReal (Real.log (((k+2 : Nat) : Real)/((k+1 : Nat) : Real))) / (M : Complex)) -
    ofReal (Real.log (M : Real)) / (M : Complex)

private def positiveResidue (M j : Nat) : Nat := if j=0 then M else j

/-- The Euler-subtracted summand at s = 1+h for the progression a+Mk. Its
second term telescopes on a finite interval. -/
noncomputable def eulerProgressionTerm (M a k : Nat) (h : Complex) : Complex :=
  let N := ((a+M*k : Nat) : Real)
  h*ofReal (M:Real)*cpow N (-(1+h)) + (cpow (N+(M:Real)) (-h) - cpow N (-h))

/-- Forward finite difference of a function on the positive real ray, with unit step. -/
noncomputable def unitDifference (f : Real → Complex) : Nat → Real → Complex
  | 0,x => f x
  | r+1,x => unitDifference f r (x+1)-unitDifference f r x

/-- Euler's finite-difference acceleration of a single additive Fourier mode. -/
noncomputable def modeTerm (q : Complex) (r n : Nat) (s : Complex) : Complex :=
  q^n*unitDifference (fun x => cpow x (-s)) r ((n:Real)+1)

noncomputable def modeRow (q : Complex) (r : Nat) (s : Complex) : Complex :=
  tsum (fun n => modeTerm q r n s)

noncomputable def modeStep (q s : Complex) (r : Nat) (tail : Complex) : Complex :=
  (unitDifference (fun u => cpow u (-s)) r 1+q*tail)/(1-q)

noncomputable def modeUnwind (q s : Complex) : Nat → Nat → Complex → Complex
  | 0,_,v => v
  | k+1,i,v => modeStep q s i (modeUnwind q s k (i+1) v)

noncomputable def modePatch (q : Complex) (r : Nat) (s : Complex) : Complex :=
  modeUnwind q s r 0 (modeRow q r s)

private noncomputable def modeOrder (z : Complex) : Nat := (Real.exists_nat_gt (1-z.re)).choose

/-- Entire continuation of the nonconstant additive Dirichlet mode
Σ λ^n (n+1)^(-s), assembled from its convergent finite-difference series. -/
noncomputable def additiveLerch (q s : Complex) : Complex := modePatch q (modeOrder s) s

/-- The alternating Dirichlet series removes the zeta pole after division by this elementary factor. -/
noncomputable def etaDenominator (s : Complex) : Complex := 1-2*cpow 2 (-s)

private noncomputable def fourierRest (M a : Nat) (s : Complex) : Complex :=
  listSum (fun k : Nat => if k=0 then 0 else
    additiveCharacter M ((k:Int)*(1-(a:Int))) * additiveLerch (additiveCharacter M k) s) (List.range M)

private noncomputable def fourierNumerator (M a : Nat) (s : Complex) : Complex :=
  (s-1)*(additiveLerch (-1) s+etaDenominator s*fourierRest M a s)

/-- Euler subtraction at the pole and accelerated additive Fourier series on the left. -/
private noncomputable def continuedNumerator (M a : Nat) (s : Complex) : Complex := by
  classical
  exact if 0<s.re then cpow (a:Real) (1-s) +
    tsum (fun k => eulerProgressionTerm M a k (s-1)) else fourierNumerator M a s / etaDenominator s

private theorem continuedNumerator_one (M a : Nat) : continuedNumerator M a 1 = 1 := by
  classical
  have zero (n : Nat) : eulerProgressionTerm M a n 0=0 := by
    simp only [eulerProgressionTerm,Semiring.zero_mul,AddCommMonoid.zero_add,AddCommGroup.neg_zero,cpow,
      Semiring.zero_mul,exp_zero,AddCommGroup.sub_self]
  rw [continuedNumerator,ite_eq_left (show 0<(1:Complex).re by change (0:Real)<1; grind only),
    show (1:Complex)-1=0 by grind only,cpow,Semiring.zero_mul,exp_zero,funext zero,hasSum_zero.tsum_eq,Semiring.add_zero]

private noncomputable def hurwitzNumerator (M : Nat) (a : Int → Complex) (s : Complex) : Complex :=
  listSum (fun j : Nat => a (j : Int) * continuedNumerator M (positiveResidue M j) s) (List.range M) /
    (M : Complex)

/-- The absolutely convergent Dirichlet series, continued by residue-class Fourier expansion. At the pole use the finite Laurent coefficient. -/
private noncomputable def periodicDirichletL (M : Nat) (a : Int → Complex) (s : Complex) : Complex := by
  classical
  exact if 1<s.re then dirichletSeries (fun n => a (n : Int)) s else if s=1 then
    deriv (hurwitzNumerator M a) 1
  else hurwitzNumerator M a s / (s-1)

noncomputable def dirichletL {M : Nat} (χ : DirichletChar M) : Complex → Complex :=
  periodicDirichletL M χ

noncomputable def riemannZeta (s : Complex) : Complex := dirichletL (1 : DirichletChar 1) s

/-- The principal character requires the pole-regularized numerator at one. -/
private noncomputable def regularizedPeriodicL (M : Nat) (a : Int → Complex) (principal : Prop) (s : Complex) : Complex := by
  classical
  exact if principal then if s=1 then hurwitzNumerator M a s else (s-1)*periodicDirichletL M a s else periodicDirichletL M a s

noncomputable def entireL {M : Nat} (χ : DirichletChar M) : Complex → Complex :=
  regularizedPeriodicL M χ (χ=1)

theorem dirichletL_eq_dirichletSeries {M : Nat} (χ : DirichletChar M) {s : Complex} (hs : 1<s.re) :
    dirichletL χ s = dirichletSeries (fun n => χ (n : Int)) s := by
  classical exact ite_eq_left hs

theorem dirichletL_ne_zero_of_one_lt_re {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    {s : Complex} (hs : 1<s.re) : dirichletL χ s≠0 := by
  rw [dirichletL_eq_dirichletSeries χ hs]
  exact dirichletSeries_ne_zero hM χ hs

theorem entireL_ne_zero_of_one_lt_re {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    {s : Complex} (hs : 1<s.re) : entireL χ s≠0 := by
  have L := dirichletL_ne_zero_of_one_lt_re hM χ hs
  have sn : s≠1 := by intro e; rw [e,one_re] at hs; exact (Preorder.lt_irrefl _ hs)
  classical
  by_cases hc : χ=1
  · rw [entireL,regularizedPeriodicL,ite_eq_left hc,ite_eq_right sn]
    intro e
    change (s-1)*dirichletL χ s=0 at e
    have h := congrArg (fun z : Complex => z * (dirichletL χ s)⁻¹) e
    rw [Semiring.mul_assoc,Field.mul_inv_cancel L,Semiring.mul_one,Semiring.zero_mul] at h
    exact sn (by grind only)
  · simpa only [entireL,regularizedPeriodicL,ite_eq_right hc,dirichletL] using L

theorem progressionNumerator_one (M a : Nat) : progressionNumerator M a 1=1 := by
  have backwardDifference_one_succ (n k : Nat) :
      backwardDifference (fun _ => 1) (n+1) k=0 := by
    induction n generalizing k with
    | zero => change (1 : Complex)-1=0; grind only
    | succ n ih => rw [backwardDifference,ih,ih]; grind only
  have h (k : Nat) : cpow ((a+M*k : Nat) : Real) (1-(1:Complex))=1 := by
    rw [cpow,show (1:Complex)-1=0 by grind only,Semiring.zero_mul,Complex.exp_zero]
  unfold progressionNumerator
  rw [funext h]
  have each (n : Nat) : backwardDifference (fun _ => 1) n 0 / ((n+1 : Nat) : Complex) =
      if n=0 then 1 else 0 := by
    cases n with
    | zero => change (1:Complex)/1 = 1; grind only
    | succ n => rw [backwardDifference_one_succ,Field.div_eq_mul_inv,Semiring.zero_mul,ite_eq_right (by omega)]
  rw [funext each]
  exact (HasSum.single 0 (1 : Complex)).tsum_eq

theorem entireL_principal_one (M : Nat) :
    entireL (1 : DirichletChar M) 1 = (totient M : Complex)/(M : Complex) := by
  classical
  simp only [entireL,regularizedPeriodicL,ite_true,hurwitzNumerator,continuedNumerator_one,Semiring.mul_one]
  have h := listSum_filter (A:=Complex) (fun _ : Nat => 1) (fun n => decide (n.Coprime M)) (List.range M)
  simp only [decide_eq_true_eq] at h
  rw [listSum_const,Semiring.mul_one] at h
  change (listSum (fun j : Nat => if j.Coprime M then (1:Complex) else 0) _)/_ = _
  rw [←h]
  rfl

theorem entireL_one_one : entireL (1 : DirichletChar 1) 1 = 1 := by
  rw [entireL_principal_one]
  change (1:Complex)/1 = 1
  grind only

/-- Regularized L-series of the coefficient χ(n)(n/d), of period Md for prime d. -/
noncomputable def twistedEntireL {M : Nat} (χ : DirichletChar M) (d : Nat) : Complex → Complex :=
  let a := fun n : Int => χ n * (legendreSym d n : Complex)
  regularizedPeriodicL (M*d) a (∀ n, a n = (1 : DirichletChar (M*d)) n)

/-- Euler's constant as the convergent sum of 1/n − log(1+1/n). -/
noncomputable def eulerMascheroni : Real :=
  (tsum (fun k : Nat => ofReal (((k+1 : Nat) : Real)⁻¹ -
    Real.log (((k+2 : Nat) : Real)/((k+1 : Nat) : Real))))).re

noncomputable def chowlaSelbergConst (d : Nat) : Real :=
  eulerMascheroni - (logDeriv (twistedEntireL (1 : DirichletChar 1) d) 1).re

/-- The character average in the normalized prime-counting error. -/
noncomputable def logDerivMean (d M : Nat) (s : Complex) : Complex :=
  (tsum (fun χ : DirichletChar M => logDeriv (twistedEntireL χ d) s - logDeriv (entireL χ) s) - 1) /
    (totient M : Complex)

noncomputable def primeError (d M : Nat) (x : Real) : Real :=
  lambdaSum d M 0 x - lambdaSum d M 1 x - Real.log x/(totient M : Real) - (logDerivMean d M 1).re

/-- Rewrite the two truncated von Mangoldt sums as a single positive-part sum
with any natural cutoff above the evaluation point. -/
theorem lambdaSum_sub_eq_sum (d M A : Nat) {z : Real} (hz : 0 < z) (hA : z ≤ (A : Real)) :
    lambdaSum d M 0 z - lambdaSum d M 1 z =
      listSum (fun i : Nat =>
        let n := ((i+1 : Nat) : Real)
        let gain := (A : Real)/n - (A : Real)/z
        lambdaClass d M (i+1) * (if gain ≤ 0 then 0 else gain) / (A : Real)) (List.range A) := by
  let term := fun i : Nat =>
    let n := ((i+1 : Nat) : Real)
    let gain := (A : Real)/n - (A : Real)/z
    lambdaClass d M (i+1) * (if gain ≤ 0 then 0 else gain) / (A : Real)
  have ha : 0 < (A : Real) := Preorder.lt_of_lt_of_le hz hA
  have floor := Real.floor_spec z (Preorder.le_of_lt hz)
  have hfloor : Real.floor z ≤ A := Rat.natCast_le_natCast.mp
    ((Real.ofRat_le_ofRat _ _).mp (IsPreorder.le_trans _ _ _ floor.1 hA))
  have np (i : Nat) : 0 < ((i+1 : Nat) : Real) :=
    (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (Nat.succ_pos i))
  have gain (i : Nat) : (A : Real)/((i+1 : Nat) : Real) - (A : Real)/z =
      ((A : Real) / ((i+1 : Nat) : Real) / z) * (z - ((i+1 : Nat) : Real)) := by
    have := np i
    grind only [Field.div_eq_mul_inv]
  have coeff (i : Nat) : 0 < (A : Real)/((i+1 : Nat) : Real)/z :=
    Kernel.Ledger.positive_quotient (Kernel.Ledger.positive_quotient ha (np i)) hz
  have outside (i : Nat) (hi : Real.floor z ≤ i) : term i = 0 := by
    have hi' : ((Real.floor z + 1 : Nat) : Real) ≤ ((i+1 : Nat) : Real) :=
      (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (by omega))
    have hn := Preorder.lt_of_lt_of_le floor.2 hi'
    have neg := OrderedRing.mul_le_mul_of_nonneg_left (show z - ((i+1 : Nat) : Real) ≤ 0 by grind only)
      (Preorder.le_of_lt (coeff i))
    dsimp only [term]
    rw [gain, ite_eq_left (by simpa only [Semiring.mul_zero] using neg)]
    grind only
  have extend (n : Nat) (h : Real.floor z ≤ n) :
      listSum term (List.range n) = listSum term (List.range (Real.floor z)) := by
    induction h with
    | refl => rfl
    | @step n h ih => rw [List.range_succ, listSum_append, ih, listSum, outside n h, listSum]; grind only
  change _ = listSum term _
  rw [extend A hfloor]
  unfold lambdaSum
  simp only [Semiring.pow_zero, Semiring.pow_one, Semiring.mul_one, show ∀ x : Real, x/1=x by intro x; grind only]
  rw [← listSum_hom (fun x : Real => x / z) (by grind only) (by intros; grind only [Field.div_eq_mul_inv])]
  rw [Ring.sub_eq_add_neg, ← listSum_hom (fun x : Real => -x) (by grind only) (by intros; grind only), ← listSum_add]
  apply listSum_congr_on
  intro i hi
  have hn := List.mem_range.mp hi
  have le : ((i+1 : Nat) : Real) ≤ (Real.floor z : Real) :=
    (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (by omega))
  have hnz := IsPreorder.le_trans _ _ _ le floor.1
  have hp := OrderedRing.mul_nonneg (Preorder.le_of_lt (coeff i)) (show 0 ≤ z - ((i+1 : Nat) : Real) by grind only)
  rw [← gain] at hp
  dsimp only [term]
  have trim (g : Real) (hg : 0 ≤ g) : (if g ≤ 0 then 0 else g) = g := by split <;> grind only
  rw [trim _ hp]
  have divide (l a n y : Real) (na : a ≠ 0) (nn : n ≠ 0) :
      l/n + -(l/n*n/y) = l*(a/n-a/y)/a := by
    have cn := Field.mul_inv_cancel nn
    have ca := Field.mul_inv_cancel na
    simp only [Field.div_eq_mul_inv] at *
    grind only
  exact divide _ _ _ _ (Preorder.ne_of_gt ha) (Preorder.ne_of_gt (np i))

theorem primeError_eq_sum (d M A : Nat) {z : Real} (hz : 0<z) (hA : z≤(A : Real)) :
    primeError d M z =
      listSum (fun i : Nat =>
        let n := ((i+1 : Nat) : Real)
        let gain := (A : Real)/n - (A : Real)/z
        lambdaClass d M (i+1) * (if gain ≤ 0 then 0 else gain) / (A : Real)) (List.range A) -
      Real.log z/(totient M : Real) - (logDerivMean d M 1).re := by
  rw [primeError,lambdaSum_sub_eq_sum d M A hz hA]

end RH.GRH
namespace RH.GRH
open Std Lean.Grind Kernel.Analysis Kernel.Operators Complex

/-- Transport an unconditional sum along an explicitly invertible reindexing. -/
theorem HasSum.reindex {I J : Type _} {f : I → Complex} {s : Complex} (H : HasSum f s)
    (e : J → I) (d : I → J) (ed : ∀ i, e (d i)=i) (de : ∀ j, d (e j)=j) :
    HasSum (fun j => f (e j)) s := by
  intro ε he
  obtain ⟨K,cover⟩ := H ε he
  refine ⟨K.map d,fun L hL sub => ?_⟩
  have inj : ∀ i j, e i=e j → i=j := fun i j h => by rw [← de i,← de j,h]
  have nd : (L.map e).Nodup := List.Pairwise.map e (fun i j h eq => h (inj i j eq)) hL
  have bound := cover (L.map e) nd (fun i hi => List.mem_map.mpr
    ⟨d i,sub (List.mem_map.mpr ⟨i,hi,rfl⟩),ed i⟩)
  simpa only [sumOver,listSum_map] using bound

theorem HasSum.integer_shift {f : Int → Complex} {s : Complex} (h : HasSum f s) (m : Int) :
    HasSum (fun n => f (n+m)) s :=
  h.reindex (·+m) (·-m) (fun _ => by omega) (fun _ => by omega)

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

/-- Extend a sum by zero from an injectively reindexed subset of its new index type. -/
theorem HasSum.extendZero {I J : Type _} {f : I → Complex} {s : Complex} (H : HasSum f s)
    (e : I → J) (d : J → Option I) (de : ∀ i, d (e i)=some i)
    (ed : ∀ j i, d j=some i → e i=j) :
    HasSum (fun j => match d j with | some i => f i | none => 0) s := by
  intro ε he
  obtain ⟨K,good⟩ := H ε he
  refine ⟨K.map e,fun L hL sub => ?_⟩
  have sums (xs : List J) : sumOver (fun j => match d j with | some i => f i | none => 0) xs =
      sumOver f (xs.filterMap d) := by
    induction xs with
    | nil => rfl
    | cons j js ih =>
      cases h : d j with
      | none => simp only [sumOver,listSum,List.filterMap_cons_none h,h,AddCommMonoid.zero_add] at ih ⊢; exact ih
      | some i => simp only [sumOver,listSum,List.filterMap_cons_some h,h] at ih ⊢; rw [ih]
  have nodup (xs : List J) (nd : xs.Nodup) : (xs.filterMap d).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons j js ih =>
      obtain ⟨unused,tail⟩ := List.nodup_cons.mp nd
      cases h : d j with
      | none => rw [List.filterMap_cons_none h]; exact ih tail
      | some i =>
        rw [List.filterMap_cons_some h]
        apply List.nodup_cons.mpr
        refine ⟨fun mem => ?_,ih tail⟩
        obtain ⟨v,hv,eq⟩ := List.mem_filterMap.mp mem
        exact unused ((ed j i h) ▸ (ed v i eq).symm ▸ hv)
  rw [sums]
  apply good _ (nodup _ hL)
  intro i hi
  exact List.mem_filterMap.mpr ⟨e i,sub (List.mem_map.mpr ⟨i,hi,rfl⟩),de i⟩

theorem HasSum.congrFun {I : Type _} {f g : I → Complex} {s : Complex} (H : HasSum f s)
    (same : ∀ i, f i=g i) : HasSum g s := by rwa [← funext same]

/-- Combine the two natural-index halves of an integer lattice sum. -/
theorem hasSum_integers {f : Int → Complex} {s t : Complex}
    (hp : HasSum (fun n : Nat => f (Int.ofNat n)) s)
    (hn : HasSum (fun n : Nat => f (Int.negSucc n)) t) : HasSum f (s+t) := by
  let pos : Int → Option Nat := fun i => match i with | .ofNat n => some n | .negSucc _ => none
  let neg : Int → Option Nat := fun i => match i with | .ofNat _ => none | .negSucc n => some n
  have pe (j : Int) (i : Nat) (h : pos j=some i) : Int.ofNat i=j := by
    cases j with
    | ofNat k => change some k=some i at h; cases h; rfl
    | negSucc k => change none=some i at h; cases h
  have ne (j : Int) (i : Nat) (h : neg j=some i) : Int.negSucc i=j := by
    cases j with
    | ofNat k => change none=some i at h; cases h
    | negSucc k => change some k=some i at h; cases h; rfl
  have P := hp.extendZero Int.ofNat pos (fun _ => rfl) pe
  have N := hn.extendZero Int.negSucc neg (fun _ => rfl) ne
  apply (P.add N).congrFun
  intro i; cases i <;> simp only [pos,neg,Semiring.add_zero,AddCommMonoid.zero_add]

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

private theorem div_nat_bound (z : Complex) (n : Nat) : cNorm (z/((n+1 : Nat) : Complex))≤cNorm z := by
  have nn := OrderedRing.natCast_nonneg (R:=Real) (a:=n)
  have p : 0<((n+1 : Nat) : Real) := by rw [Semiring.natCast_succ]; grind only
  have ne : ((n+1 : Nat) : Complex) ≠ 0 := by
    intro eq; have q := congrArg cNorm eq; rw [cNorm_natCast,cNorm_zero] at q; grind only
  have mul := congrArg cNorm (Field.div_mul_cancel (x:=z) ne)
  rw [cNorm_mul,cNorm_natCast] at mul
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
  rw [mul]
  have h := OrderedRing.mul_le_mul_of_nonneg_left (show (1 : Real)≤((n+1 : Nat) : Real) by rw [Semiring.natCast_succ]; grind only) (cNorm_nonneg z)
  rwa [Semiring.mul_one] at h

set_option maxHeartbeats 500000 in
/-- Sparse entire power series have a primitive obtained by integrating
    each monomial. Its differences compute integrals along straight segments. -/
theorem exists_primitive_of_entire_series {f : Complex → Complex} {a : Nat → Complex} {m : Nat → Nat}
    (series : ∀ x : Complex, HasSum (fun k => a k*x^(m k)) (f x))
    (coeff : ∀ R : Real, 0<R → ∃ C : Real, 0≤C ∧ ∀ k, cNorm (a k)*R^(m k)≤C*(1/2 : Real)^k) :
    ∃ F : Complex → Complex, ∀ p u : Complex, ∀ A B : Real, A≤B →
      HasIntegralOn (fun t => u*f (p+u*ofReal t)) A B (F (p+u*ofReal B)-F (p+u*ofReal A)) := by
  let b := fun k => a k/((m k+1 : Nat) : Complex)
  let F := fun x : Complex => tsum (fun k => b k*x^(m k+1))
  have bbound {R C : Real} (rp : 0<R) (bound : ∀ k, cNorm (a k)*R^(m k)≤C*(1/2 : Real)^k) (k : Nat) :
      cNorm (b k)*R^(m k+1) ≤ (C*R)*(1/2 : Real)^k := by
    have hb := div_nat_bound (a k) (m k)
    have h := OrderedRing.mul_le_mul_of_nonneg_right hb (Preorder.le_of_lt (Real.pow_pos_of_pos rp (m k)))
    have le := OrderedRing.mul_le_mul_of_nonneg_right (IsPreorder.le_trans _ _ _ h (bound k)) (Preorder.le_of_lt rp)
    rw [Semiring.pow_succ,← Semiring.mul_assoc]; change _ ≤ _
    rwa [show C*(1/2 : Real)^k*R=(C*R)*(1/2 : Real)^k by grind only] at le
  have primitive (x : Complex) : HasSum (fun k => b k*x^(m k+1)) (F x) := by
    let R := cNorm x+1
    have rp : 0<R := by dsimp [R]; have := cNorm_nonneg x; grind only
    obtain ⟨C,_,bound⟩ := coeff R rp
    have mono (n : Nat) : (cNorm x)^n ≤ R^n := by
      induction n with
      | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; exact IsPreorder.le_refl _
      | succ n ih =>
        rw [Semiring.pow_succ,Semiring.pow_succ]
        exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right ih (cNorm_nonneg _))
          (OrderedRing.mul_le_mul_of_nonneg_left (show cNorm x≤R by dsimp [R]; grind only) (Preorder.le_of_lt (Real.pow_pos_of_pos rp _)))
    obtain ⟨v,H⟩ := summable_of_half_bound (C:=C*R) (u:=fun k => b k*x^(m k+1)) (fun k => by
      rw [cNorm_mul,cNorm_pow]
      exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_left (mono _) (cNorm_nonneg _)) (bbound rp bound k))
    change HasSum _ (tsum _); rwa [H.tsum_eq]
  have term (k : Nat) (x : Complex) : b k*monomialDerivative (m k+1) x = a k*x^(m k) := by
    have nn := OrderedRing.natCast_nonneg (R:=Real) (a:=m k)
    have ne : ((m k+1 : Nat) : Complex)≠0 := by
      intro eq; have h := congrArg cNorm eq; rw [cNorm_natCast,cNorm_zero,Semiring.natCast_succ] at h; grind only
    change (a k/((m k+1 : Nat) : Complex))*(((m k+1 : Nat) : Complex)*x^((m k+1)-1))=_
    rw [← Semiring.mul_assoc,Field.div_mul_cancel ne,show (m k+1)-1=m k by omega]
  have remainder {S C : Real} (sp : 0<S) (cp : 0≤C) (hb : ∀ k, cNorm (b k)*(2*S)^(m k+1)≤C*(1/2 : Real)^k)
      {x y : Complex} (hx : cNorm x≤S) (hy : cNorm y≤S) :
      cNorm (F y-F x-f x*(y-x)) ≤ 2*(C*S⁻¹*S⁻¹)*(cNorm (y-x))^2 := by
    let d := y-x
    let rem := fun k => b k*(y^(m k+1)-x^(m k+1)-monomialDerivative (m k+1) x*d)
    have sums := ((primitive y).add ((primitive x).mul_left (-1))).add ((series x).mul_left (-d))
    have eq : (fun k => b k*y^(m k+1)+(-1)*(b k*x^(m k+1))+(-d)*(a k*x^(m k)))=rem := by
      funext k; rw [← term k x]; dsimp only [rem]; grind only
    change HasSum (fun k => b k*y^(m k+1)+(-1)*(b k*x^(m k+1))+(-d)*(a k*x^(m k))) _ at sums
    rw [eq,show F y+(-1)*F x+(-d)*f x=F y-F x-f x*d by grind only] at sums
    have lp := Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr sp)
    let K := S⁻¹*S⁻¹*(cNorm d)^2
    have kp : 0≤K := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg lp lp) (OrderedRing.sq_nonneg)
    have rb (k : Nat) : cNorm (rem k) ≤ (C*K)*(1/2 : Real)^k := by
      have r := (monomial_bounds sp hx hy (m k+1)).2.2.2
      have h := OrderedRing.mul_le_mul_of_nonneg_left r (cNorm_nonneg (b k))
      have h' := OrderedRing.mul_le_mul_of_nonneg_right (hb k) kp
      change cNorm (b k*_)≤_
      rw [cNorm_mul]
      change cNorm (b k)*cNorm (y^(m k+1)-x^(m k+1)-monomialDerivative (m k+1) x*d) ≤ _ at h
      rw [show cNorm (b k)*(S⁻¹*S⁻¹*(2*S)^(m k+1)*(cNorm (y-x))^2)=(cNorm (b k)*(2*S)^(m k+1))*K by dsimp [K,d]; grind only] at h
      rw [show C*(1/2 : Real)^k*K=C*K*(1/2 : Real)^k by grind only] at h'
      exact IsPreorder.le_trans _ _ _ h h'
    have est := sums.norm_le_of_half_bound (OrderedRing.mul_nonneg cp kp) rb
    change cNorm (F y-F x-f x*d)≤_
    rwa [show 2*(C*K)=2*(C*S⁻¹*S⁻¹)*(cNorm d)^2 by dsimp [K]; grind only] at est
  refine ⟨F,fun p u A B hab => ftc_of_uniform_deriv (F:=fun t => F (p+u*ofReal t)) hab ?_⟩
  let S := cNorm p+cNorm u*(Real.abs A+Real.abs B)+1
  have aps := Real.abs_nonneg A
  have bps := Real.abs_nonneg B
  have up := cNorm_nonneg u
  have pp := cNorm_nonneg p
  have nonneg := OrderedRing.mul_nonneg up (show 0≤Real.abs A+Real.abs B by grind only)
  have sp : 0<S := by dsimp [S]; grind only
  have path (t : Real) (at' : A≤t) (tb : t≤B) : cNorm (p+u*ofReal t)≤S := by
    have h : Real.abs t≤Real.abs A+Real.abs B := by
      by_cases ht : 0≤t
      · rw [Real.abs_of_nonneg ht,Real.abs_of_nonneg (show 0≤B by grind only)]; grind only
      · rw [Real.abs_of_neg (by grind only),Real.abs_of_neg (show A<0 by grind only)]; grind only
    have t₁ := cNorm_add_le p (u*ofReal t)
    rw [cNorm_mul,cNorm_ofReal] at t₁
    have t₂ := OrderedRing.mul_le_mul_of_nonneg_left h up
    dsimp only [S]; grind only
  obtain ⟨C,cp,c⟩ := coeff (2*S) (by grind only)
  let D := C*(2*S)
  have dp : 0≤D := OrderedRing.mul_nonneg cp (by grind only)
  let K := 2*(D*S⁻¹*S⁻¹)*(cNorm u)^2
  have ip := Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr sp)
  have kp : 0≤K := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind only : (0 : Real)≤2)
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg dp ip) ip)) (OrderedRing.sq_nonneg)
  intro ε ep
  obtain ⟨δp,δb⟩ := scale_tolerance_choice kp ep
  refine ⟨_,δp,fun x y ax xb ay yb close => ?_⟩
  have h := remainder sp dp (bbound (by grind only) c) (path x ax xb) (path y ay yb)
  have xy : p+u*ofReal y-(p+u*ofReal x)=u*ofReal (y-x) := by rw [ofReal_sub]; grind only
  rw [xy,cNorm_mul,cNorm_ofReal,CommSemiring.mul_pow] at h
  have e := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt close) kp
  have bound := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt (Preorder.lt_of_le_of_lt e δb)) (Real.abs_nonneg (y-x))
  change cNorm (F (p+u*ofReal y)-F (p+u*ofReal x)-ofReal (y-x)*(u*f (p+u*ofReal x))) ≤ _
  rw [show ofReal (y-x)*(u*f (p+u*ofReal x))=f (p+u*ofReal x)*(u*ofReal (y-x)) by grind only]
  rw [show 2*(D*S⁻¹*S⁻¹)*((cNorm u)^2*(Real.abs (y-x))^2)=(Real.abs (y-x)*K)*Real.abs (y-x) by dsimp [K]; grind only] at h
  exact IsPreorder.le_trans _ _ _ h bound

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

private theorem pow_nat_product {K : Type _} [Semiring K] (x : K) (m n : Nat) :
    x^(m*n)=(x^m)^n := by
  induction n with
  | zero => rw [Nat.mul_zero,Semiring.pow_zero,Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ,Semiring.pow_add,ih,Semiring.pow_succ]

noncomputable def complexGaussian (j : Fin 2) (z : Complex) : Complex :=
  z^j.val * exp (-ofReal Real.pi*z^2)

theorem complexGaussian_ofReal (j : Fin 2) (x : Real) :
    complexGaussian j (ofReal x)=ofReal (gaussianMonomial j x) := by
  rw [complexGaussian,gaussianMonomial,ofReal_mul,ofReal_pow,← exp_ofReal]
  have e : -ofReal Real.pi*(ofReal x)^2=ofReal (-Real.pi*x^2) := by rw [ofReal_mul,ofReal_pow,show ofReal (-Real.pi)= -ofReal Real.pi by ton_prove]
  rw [e]

/-- The entire primitive of each of the two Gaussian test functions. -/
theorem exists_gaussian_primitive (j : Fin 2) :
    ∃ F : Complex → Complex, ∀ p u : Complex, ∀ a b : Real, a≤b →
      HasIntegralOn (fun t => u*complexGaussian j (p+u*ofReal t)) a b (F (p+u*ofReal b)-F (p+u*ofReal a)) := by
  let v := -ofReal Real.pi
  let a := fun k => Complex.expTerm v k
  let m := fun k => 2*k+j.val
  have repr (z : Complex) : HasSum (fun k => a k*z^(m k)) (complexGaussian j z) := by
    have hs := (expSeriesSum_hasSum (v*z^2)).mul_left (z^j.val)
    rw [expSeriesSum_eq_exp] at hs
    have e : (fun k : Nat => z^j.val*expTerm (v*z^2) k)=fun k => a k*z^(m k) := by
      funext k
      dsimp only [m,a,expTerm]
      rw [Semiring.pow_add,pow_nat_product,CommSemiring.mul_pow]
      grind only
    rwa [← e]
  apply exists_primitive_of_entire_series repr
  intro R rp
  let q := 2*R^2
  have qp : 0<q := OrderedRing.mul_pos (by grind only) (Real.pow_pos_of_pos rp 2)
  obtain ⟨C,cp,uniform⟩ := (expSeriesSum_hasSum (v*ofReal q)).bounded_terms
  have rj := Preorder.le_of_lt (Real.pow_pos_of_pos rp j.val)
  refine ⟨C*R^j.val,OrderedRing.mul_nonneg (Preorder.le_of_lt cp) rj,fun k => ?_⟩
  have eq : expTerm (v*ofReal q) k = a k*(ofReal q)^k := by
    dsimp only [a,expTerm]; rw [CommSemiring.mul_pow,Semiring.mul_assoc]
  have h := uniform k
  rw [eq,cNorm_mul,cNorm_pow,cNorm_ofReal_nonneg (Preorder.le_of_lt qp)] at h
  have half := Preorder.le_of_lt (Real.pow_pos_of_pos (show (0 : Real)<1/2 by grind only) k)
  have le := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.mul_le_mul_of_nonneg_right h half) rj
  rw [show cNorm (a k)*q^k*(1/2 : Real)^k=cNorm (a k)*(R^2)^k by
    rw [Semiring.mul_assoc,← CommSemiring.mul_pow,show q*(1/2)=R^2 by dsimp [q]; grind only]] at le
  change cNorm (a k)*R^(2*k+j.val)≤_
  rw [Semiring.pow_add,pow_nat_product,← Semiring.mul_assoc]
  rwa [show C*(1/2 : Real)^k*R^j.val=C*R^j.val*(1/2 : Real)^k by grind only] at le

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

theorem HasIntegralLine.mul_left {f : Real → Complex} {s : Complex} (h : HasIntegralLine f s)
    (c : Complex) : HasIntegralLine (fun t => c*f t) (c*s) := by
  refine ⟨fun a b hab => ?_,fun ε ep => ?_⟩
  · obtain ⟨I,hI⟩ := h.1 _ _ hab; exact ⟨_,hI.mul_left c⟩
  · obtain ⟨ηp,scale⟩ := scale_tolerance_choice (cNorm_nonneg c) ep
    obtain ⟨L,R,lr,small⟩ := h.2 _ ηp
    refine ⟨L,R,lr,fun a b ha hb I hI => ?_⟩
    obtain ⟨J,hJ⟩ := h.1 a b (by grind only)
    rw [hI.unique (hJ.mul_left c),show c*J-c*s=c*(J-s) by grind only,cNorm_mul]
    have p := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt (small a b ha hb J hJ)) (cNorm_nonneg c)
    rw [CommSemiring.mul_comm]; exact Preorder.lt_of_le_of_lt p scale

theorem HasIntegralLine.add {f g : Real → Complex} {s t : Complex} (h : HasIntegralLine f s)
    (k : HasIntegralLine g t) : HasIntegralLine (fun v => f v+g v) (s+t) := by
  refine ⟨fun a b ab => ?_,fun ε ep => ?_⟩
  · obtain ⟨I,hI⟩ := h.1 _ _ ab; obtain ⟨J,hJ⟩ := k.1 _ _ ab; exact ⟨_,hI.add hJ⟩
  · have half : 0<ε/2 := by grind only
    obtain ⟨L,R,lr,near⟩ := h.2 _ half
    obtain ⟨L',R',lr',near'⟩ := k.2 _ half
    let lo := if L≤L' then L else L'
    let hi := if R≤R' then R' else R
    have low : lo≤L ∧ lo≤L' := by dsimp [lo]; split <;> grind only
    have high : R≤hi ∧ R'≤hi := by dsimp [hi]; split <;> grind only
    refine ⟨lo,hi,by grind only,fun a b ha hb I hI => ?_⟩
    obtain ⟨U,hU⟩ := h.1 a b (by grind only)
    obtain ⟨V,hV⟩ := k.1 a b (by grind only)
    have hu := near a b (by grind only) (by grind only) _ hU
    have hv := near' a b (by grind only) (by grind only) _ hV
    rw [hI.unique (hU.add hV)]
    have tri := cNorm_add_le (U-s) (V-t)
    rw [show (U-s)+(V-t)=U+V-(s+t) by grind only] at tri; grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

theorem complexGaussian_norm (j : Fin 2) (z : Complex) :
    cNorm (complexGaussian j z)=(cNorm z)^j.val*Real.exp (-Real.pi*(z.re^2-z.im^2)) := by
  rw [complexGaussian,cNorm_mul,cNorm_pow,cNorm_exp]
  have eq : (-ofReal Real.pi*z^2).re = -Real.pi*(z.re^2-z.im^2) := by
    simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,mul_re,neg_re,neg_im,ofReal_re,ofReal_im]; grind only
  rw [eq]

set_option maxHeartbeats 600000 in
theorem gaussian_vertical_bound (j : Fin 2) (F : Complex → Complex)
    (primitive : ∀ p u : Complex, ∀ a b : Real, a≤b →
      HasIntegralOn (fun t => u*complexGaussian j (p+u*ofReal t)) a b (F (p+u*ofReal b)-F (p+u*ofReal a)))
    (x y : Real) : cNorm (F ⟨x,y⟩-F (ofReal x)) ≤
      Real.abs y*(1+Real.abs x+Real.abs y)*Real.exp (Real.pi*y^2)*Real.exp (-Real.pi*x^2) := by
  let u : Complex := ⟨0,y⟩
  have eq (s : Real) : ofReal x+u*ofReal s=⟨x,y*s⟩ := by
    apply Complex.ext <;> simp only [u,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im] <;> grind only
  have un : cNorm u=Real.abs y := by
    have e : u=I*ofReal y := by apply Complex.ext <;> simp only [u,I,mul_re,mul_im,ofReal_re,ofReal_im] <;> grind only
    have normI : cNorm I=1 := by
      have h := cNorm_sq I
      change cNorm I*cNorm I=0^2+(1 : Real)^2 at h
      have nn := cNorm_nonneg I
      have e : (cNorm I-1)*(cNorm I+1)=0 := by grind only
      have := Field.of_mul_eq_zero e
      grind only
    rw [e,cNorm_mul,normI,Semiring.one_mul,cNorm_ofReal]
  let B := Real.abs y*(1+Real.abs x+Real.abs y)*Real.exp (Real.pi*y^2)*Real.exp (-Real.pi*x^2)
  have h := primitive (ofReal x) u 0 1 (by grind only)
  rw [eq 1,eq 0,Semiring.mul_one,Semiring.mul_zero,show (⟨x,0⟩ : Complex)=ofReal x from rfl] at h
  have estimate (t : Real) (ht : 0≤t) (ht' : t≤1) : cNorm (u*complexGaussian j (ofReal x+u*ofReal t))≤B := by
    let z : Complex := ⟨x,y*t⟩
    have yt : Real.abs (y*t) ≤ Real.abs y := by
      by_cases yp : 0≤y
      · rw [Real.abs_of_nonneg (OrderedRing.mul_nonneg yp ht),Real.abs_of_nonneg yp]
        have h := OrderedRing.mul_le_mul_of_nonneg_left ht' yp; rwa [Semiring.mul_one] at h
      · have ny : 0≤ -y := by grind only
        have yl := OrderedRing.mul_nonneg ny ht
        have yu := OrderedRing.mul_le_mul_of_nonneg_left ht' ny
        by_cases atZero : t=0
        · subst t; rw [Semiring.mul_zero,Real.abs_of_nonneg (by grind only)]; exact Real.abs_nonneg _
        rw [Real.abs_of_neg (by have := OrderedRing.mul_pos (show 0< -y by grind only) (show 0<t by grind only); grind only),Real.abs_of_neg (by grind only)]; grind only
    have coord := cNorm_le_abs_coordinates z
    change cNorm z≤Real.abs x+Real.abs (y*t) at coord
    have jcases : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
    have pown : (cNorm z)^j.val≤1+Real.abs x+Real.abs y := by
      obtain h | h := jcases
      · rw [h,Semiring.pow_zero]; have := Real.abs_nonneg x; have := Real.abs_nonneg y; grind only
      · rw [h,Semiring.pow_one]; grind only
    have t2 : t^2 ≤ 1 := by have := OrderedRing.mul_le_mul_of_nonneg_right ht' ht; grind only
    have sq := OrderedRing.mul_le_mul_of_nonneg_left t2 (OrderedRing.sq_nonneg (a:=y))
    have πp : 0≤Real.pi := by have := Real.pi_gt_three; grind only
    have psq := OrderedRing.mul_le_mul_of_nonneg_left (show (y*t)^2≤y^2 by grind only) πp
    have eb := Real.exp_mono (show -Real.pi*(x^2-(y*t)^2)≤Real.pi*y^2+(-Real.pi*x^2) by grind only)
    rw [Real.exp_add] at eb
    have m := OrderedRing.mul_le_mul_of_nonneg_right pown (Preorder.le_of_lt (Real.exp_pos (-Real.pi*(x^2-(y*t)^2))))
    have l := OrderedRing.mul_le_mul_of_nonneg_left eb (show 0≤1+Real.abs x+Real.abs y by have := Real.abs_nonneg x; have := Real.abs_nonneg y; grind only)
    have tt := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ m l) (Real.abs_nonneg y)
    rw [eq,cNorm_mul,un,complexGaussian_norm]
    change Real.abs y*((cNorm z)^j.val*_)≤B
    dsimp only [B]; simpa only [Semiring.mul_assoc] using tt
  have result := h.norm_le_constOn estimate
  change cNorm (F ⟨x,y⟩-F (ofReal x))≤(1-0)*B at result
  rwa [show (1-0 : Real)=1 by grind only,Semiring.one_mul] at result

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

theorem hasIntegralOn_gaussian_primitive (j : Fin 2) (F : Complex → Complex)
    (primitive : ∀ p u : Complex, ∀ a b : Real, a≤b →
      HasIntegralOn (fun t => u*complexGaussian j (p+u*ofReal t)) a b (F (p+u*ofReal b)-F (p+u*ofReal a)))
    (y a b : Real) (hab : a≤b) :
    HasIntegralOn (fun t => complexGaussian j ⟨t,y⟩) a b (F ⟨b,y⟩-F ⟨a,y⟩) := by
  let p : Complex := ⟨0,y⟩
  have eq (t : Real) : p+ofReal t=⟨t,y⟩ := by
    apply Complex.ext <;> simp only [p,add_re,add_im,ofReal_re,ofReal_im] <;> grind only
  have h := primitive p 1 a b hab
  simpa only [eq,Semiring.one_mul] using h

theorem gaussian_real_integralIoi (j : Fin 2) : IntegrableIoi (fun x => ofReal (gaussianMonomial j x)) := by
  obtain ⟨F,primitive⟩ := exists_gaussian_primitive j
  have on (a b : Real) (_ : 0<a) (hab : a≤b) : ∃ I, HasIntegralOn (fun x => ofReal (gaussianMonomial j x)) a b I := by
    have h := hasIntegralOn_gaussian_primitive j F primitive 0 a b hab
    have same : (fun x : Real => complexGaussian j ⟨x,0⟩)=fun x => ofReal (gaussianMonomial j x) :=
      funext (complexGaussian_ofReal j)
    rw [same] at h; exact ⟨_,h⟩
  have h := (hasIntegralIoi_laplace_pow (s := ofReal 2) (show (0 : Real)<2 by grind only) 0).mul_left (ofReal 3)
  have major : (fun v => ofReal 3*((ofReal v)^0*exp (-(ofReal 2*ofReal v)))) =
      fun v => ofReal (3*Real.exp (-v)^2) := by
    funext v
    rw [Semiring.pow_zero,Semiring.one_mul,show -(ofReal 2*ofReal v)=ofReal ((-v)+(-v)) by ton_prove,
      exp_ofReal,Real.exp_add]
    simp only [ofReal_mul,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  change HasIntegralIoi (fun v => ofReal 3*((ofReal v)^0*exp (-(ofReal 2*ofReal v)))) _ at h
  rw [major] at h
  exact integrableIoi_of_dominated on ⟨_,h⟩ (fun t ht => norm_gaussianMonomial_le j (Preorder.le_of_lt ht))

noncomputable def gaussianMass : Complex := intLine (fun x => ofReal (gaussianMonomial 0 x))

theorem hasIntegralLine_gaussian_axis (j : Fin 2) : HasIntegralLine
    (fun x => ofReal (gaussianMonomial j x)) (if j.val=0 then gaussianMass else 0) := by
  obtain ⟨F,primitive⟩ := exists_gaussian_primitive j
  have pr (a b : Real) (hab : a≤b) : ∃ I, HasIntegralOn (fun x => ofReal (gaussianMonomial j x)) a b I := by
    have h := hasIntegralOn_gaussian_primitive j F primitive 0 a b hab
    have same : (fun x : Real => complexGaussian j ⟨x,0⟩)=fun x => ofReal (gaussianMonomial j x) :=
      funext (complexGaussian_ofReal j)
    rw [same] at h; exact ⟨_,h⟩
  obtain ⟨S,proper⟩ := gaussian_real_integralIoi j
  have same : (fun x => (-1 : Complex)^j.val*ofReal (gaussianMonomial j x)) =
      fun x => ofReal (gaussianMonomial j (-x)) := by
    funext x; dsimp only [gaussianMonomial]
    rw [show (-x)^2=x^2 by grind only,show -x=(-1 : Real)*x by grind only,CommSemiring.mul_pow,ofReal_mul,ofReal_mul,ofReal_mul,ofReal_pow,ofReal_pow,
      show ofReal (-1)=(-1 : Complex) by ton_prove,Semiring.mul_assoc]
  have reflected := proper.mul_left ((-1 : Complex)^j.val)
  rw [same] at reflected
  have total := HasIntegralLine.of_halves pr reflected proper
  by_cases e : j.val=0
  · have je : j=0 := Fin.ext e
    subst j; rw [ite_eq_left (by decide)]
    change HasIntegralLine _ (intLine _); rwa [total.intLine_eq]
  · have one : j.val=1 := by have := j.isLt; omega
    rw [ite_eq_right e]
    rw [one,Semiring.pow_one,show (-1)*S+S=0 by grind only] at total; exact total

theorem gaussian_vertical_decay (j : Fin 2) (F : Complex → Complex)
    (primitive : ∀ p u : Complex, ∀ a b : Real, a≤b →
      HasIntegralOn (fun t => u*complexGaussian j (p+u*ofReal t)) a b (F (p+u*ofReal b)-F (p+u*ofReal a)))
    (y : Real) {ε : Real} (ep : 0<ε) : ∃ R : Real, 0<R ∧
      ∀ x, R≤Real.abs x → cNorm (F ⟨x,y⟩-F (ofReal x))<ε := by
  let U := Real.abs y
  let K := U*(2+U)*Real.exp (Real.pi*y^2)
  have up : 0≤U := Real.abs_nonneg _
  have kp : 0≤K := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg up (by grind only)) (Preorder.le_of_lt (Real.exp_pos _))
  obtain ⟨ηp,ηs⟩ := scale_tolerance_choice kp ep
  obtain ⟨R,rp,tail⟩ := Real.pow_mul_exp_neg_eventually_lt (c := 1) (by grind only) ηp 1
  refine ⟨R+1,by grind only,fun x hx => ?_⟩
  let X := Real.abs x
  have xp : 1≤X := by change R+1≤X at hx; grind only
  have sq : x^2=X^2 := by
    by_cases h : 0≤x
    · dsimp [X]; rw [Real.abs_of_nonneg h]
    · dsimp [X]; rw [Real.abs_of_neg (by grind only)]; grind only
  have p : X≤Real.pi*x^2 := by
    have d := OrderedRing.mul_nonneg (show 0≤X-1 by grind only) (show 0≤X by grind only)
    have e := OrderedRing.mul_nonneg (show 0≤Real.pi-1 by have := Real.pi_gt_three; grind only) (OrderedRing.sq_nonneg (a:=X))
    rw [sq]; grind only
  have expb := Real.exp_mono (show -Real.pi*x^2 ≤ -X by grind only)
  have linear : 1+X+U≤(2+U)*X := by have := OrderedRing.mul_nonneg (show 0≤X-1 by grind only) up; grind only
  have factor := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.mul_le_mul_of_nonneg_left linear up)
    (Preorder.le_of_lt (Real.exp_pos (Real.pi*y^2)))
  have fac : U*(1+X+U)*Real.exp (Real.pi*y^2)≤K*X := by dsimp only [K]; grind only
  have a := OrderedRing.mul_le_mul_of_nonneg_right fac (Preorder.le_of_lt (Real.exp_pos (-Real.pi*x^2)))
  have b := OrderedRing.mul_le_mul_of_nonneg_left expb (OrderedRing.mul_nonneg kp (show 0≤X by grind only))
  have small := tail X (by change R+1≤X at hx; grind only)
  rw [Semiring.pow_one,Semiring.one_mul] at small
  have c := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt small) kp
  have est := gaussian_vertical_bound j F primitive x y
  change cNorm (F ⟨x,y⟩-F (ofReal x))≤U*(1+X+U)*Real.exp (Real.pi*y^2)*Real.exp (-Real.pi*x^2) at est
  have abs : cNorm (F ⟨x,y⟩-F (ofReal x))≤K*(X*Real.exp (-X)) :=
    IsPreorder.le_trans _ _ _ est (IsPreorder.le_trans _ _ _ a (by simpa only [Semiring.mul_assoc] using b))
  rw [CommSemiring.mul_comm K] at abs
  exact Preorder.lt_of_le_of_lt (IsPreorder.le_trans _ _ _ abs c) ηs

/-- Horizontal displacement of the integration line leaves either Gaussian moment unchanged. -/
theorem hasIntegralLine_shift_gaussian (j : Fin 2) (y : Real) : HasIntegralLine
    (fun x => complexGaussian j ⟨x,y⟩) (if j.val=0 then gaussianMass else 0) := by
  obtain ⟨F,P⟩ := exists_gaussian_primitive j
  let m := if j.val=0 then gaussianMass else 0
  have H := hasIntegralLine_gaussian_axis j
  refine ⟨fun a b hab => ⟨_,hasIntegralOn_gaussian_primitive j F P y a b hab⟩,fun ε ep => ?_⟩
  have e3 : 0<ε/3 := by grind only
  obtain ⟨L,R,lr,near⟩ := H.2 _ e3
  obtain ⟨T,tp,tail⟩ := gaussian_vertical_decay j F P y e3
  let lo := if L≤ -T then L else -T
  let hi := if R≤T then T else R
  have low : lo≤L ∧ lo≤ -T := by dsimp [lo]; split <;> grind only
  have high : R≤hi ∧ T≤hi := by dsimp [hi]; split <;> grind only
  refine ⟨lo,hi,by grind only,fun a b ha hb I hI => ?_⟩
  have hab : a≤b := by grind only
  have shifted := hasIntegralOn_gaussian_primitive j F P y a b hab
  have straight := hasIntegralOn_gaussian_primitive j F P 0 a b hab
  have same : (fun x : Real => complexGaussian j ⟨x,0⟩)=fun x => ofReal (gaussianMonomial j x) := funext (complexGaussian_ofReal j)
  rw [same] at straight
  have realNear := near a b (by grind only) (by grind only) _ straight
  have left := tail a (by rw [Real.abs_of_neg (by grind only)]; grind only)
  have right := tail b (by rw [Real.abs_of_nonneg (by grind only)]; grind only)
  have h₁ := cNorm_add_le (F ⟨b,y⟩-F (ofReal b)) (-(F ⟨a,y⟩-F (ofReal a)))
  rw [cNorm_neg] at h₁
  have h₂ := cNorm_add_le (F ⟨b,y⟩-F (ofReal b)+ -(F ⟨a,y⟩-F (ofReal a))) (F (ofReal b)-F (ofReal a)-m)
  rw [show F ⟨b,y⟩-F (ofReal b)+ -(F ⟨a,y⟩-F (ofReal a))+(F (ofReal b)-F (ofReal a)-m)=F ⟨b,y⟩-F ⟨a,y⟩-m by grind only] at h₂
  rw [hI.unique shifted]
  change cNorm (F (ofReal b)-F (ofReal a)-m)<ε/3 at realNear
  change cNorm (F ⟨b,y⟩-F ⟨a,y⟩-m)<ε
  grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

private theorem gaussian_shift_phase (x ξ : Real) :
    ofReal (Real.exp (-Real.pi*ξ^2))*complexGaussian 0 ⟨x,ξ⟩ =
    fourierWave (-(ξ*x))*ofReal (gaussianMonomial 0 x) := by
  change ofReal (Real.exp (-Real.pi*ξ^2))*((⟨x,ξ⟩ : Complex)^0*exp (-ofReal Real.pi*(⟨x,ξ⟩ : Complex)^2)) =
    exp (I*ofReal (2*Real.pi*(-(ξ*x))))*ofReal (x^0*Real.exp (-Real.pi*x^2))
  rw [Semiring.pow_zero,Semiring.one_mul,Semiring.pow_zero,Semiring.one_mul,← exp_ofReal,← exp_ofReal,
    ← exp_add,← exp_add]
  apply congrArg exp
  apply Complex.ext <;> simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,add_re,add_im,
    neg_re,neg_im,mul_re,mul_im,ofReal_re,ofReal_im,I] <;> grind only

/-- Completing the square and shifting the entire Gaussian contour computes
    both Fourier transforms, with the common real-axis mass as normalization. -/
theorem gaussian_fourier_mass (j : Fin 2) (ξ : Real) :
    HasIntegralLine (fun x => fourierWave (-(ξ*x))*ofReal (gaussianMonomial j x))
      ((-I)^j.val*gaussianMass*ofReal (gaussianMonomial j ξ)) := by
  let c := ofReal (Real.exp (-Real.pi*ξ^2))
  have even : HasIntegralLine (fun x => fourierWave (-(ξ*x))*ofReal (gaussianMonomial 0 x)) (c*gaussianMass) := by
    have h := (hasIntegralLine_shift_gaussian 0 ξ).mul_left c
    rw [ite_eq_left (by decide : (0 : Fin 2).val=0)] at h
    have eq : (fun x : Real => c*complexGaussian 0 ⟨x,ξ⟩) =
        fun x => fourierWave (-(ξ*x))*ofReal (gaussianMonomial 0 x) := funext fun x => gaussian_shift_phase x ξ
    rwa [eq] at h
  by_cases zero : j.val=0
  · have e : j=0 := Fin.ext zero
    subst j
    change HasIntegralLine _ ((-I)^0*gaussianMass*ofReal (ξ^0*Real.exp (-Real.pi*ξ^2)))
    rw [Semiring.pow_zero,Semiring.one_mul,Semiring.pow_zero,Semiring.one_mul,CommSemiring.mul_comm gaussianMass]
    exact even
  have one : j.val=1 := by have := j.isLt; omega
  have eqj : j=1 := Fin.ext one
  subst j
  have odd := (hasIntegralLine_shift_gaussian 1 ξ).mul_left c
  rw [ite_eq_right (by decide : (1 : Fin 2).val≠0),Semiring.mul_zero] at odd
  let d := -(I*ofReal ξ)
  have h := odd.add (even.mul_left d)
  have eq (x : Real) : c*complexGaussian 1 ⟨x,ξ⟩+d*(fourierWave (-(ξ*x))*ofReal (gaussianMonomial 0 x)) =
      fourierWave (-(ξ*x))*ofReal (gaussianMonomial 1 x) := by
    have z : (⟨x,ξ⟩ : Complex)+d=ofReal x := by
      apply Complex.ext <;> simp only [d,I,add_re,add_im,neg_re,neg_im,mul_re,mul_im,ofReal_re,ofReal_im] <;> grind only
    have g (w : Complex) : complexGaussian 1 w=w*complexGaussian 0 w := by
      change w^1*_ = w*(w^0*_); rw [Semiring.pow_one,Semiring.pow_zero,Semiring.one_mul]
    have ax : ofReal (gaussianMonomial 1 x)=ofReal x*ofReal (gaussianMonomial 0 x) := by
      change ofReal (x^1*_)=ofReal x*ofReal (x^0*_); rw [Semiring.pow_zero,Semiring.one_mul,Semiring.pow_one,ofReal_mul]
    have wave : c*complexGaussian 0 ⟨x,ξ⟩=fourierWave (-(ξ*x))*ofReal (gaussianMonomial 0 x) := gaussian_shift_phase x ξ
    rw [g,ax,← wave,show c*((⟨x,ξ⟩ : Complex)*complexGaussian 0 ⟨x,ξ⟩)+d*(c*complexGaussian 0 ⟨x,ξ⟩)=
      ((⟨x,ξ⟩ : Complex)+d)*(c*complexGaussian 0 ⟨x,ξ⟩) by grind only,z,wave]; grind only
  rw [funext eq,AddCommMonoid.zero_add] at h
  have val : d*(c*gaussianMass)=(-I)^((1 : Fin 2).val)*gaussianMass*ofReal (gaussianMonomial 1 ξ) := by
    change -(I*ofReal ξ)*(c*gaussianMass)=(-I)^1*gaussianMass*ofReal (ξ^1*Real.exp (-Real.pi*ξ^2))
    rw [Semiring.pow_one,Semiring.pow_one,ofReal_mul]; dsimp [c]; grind only
  rwa [val] at h

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

noncomputable def cosineKernel (x : Real) : Real := Real.cos (Real.pi*x)^2

theorem cosineKernel_fourier (x : Real) :
    ofReal (cosineKernel x) = ofReal (1/4)*(2+fourierWave x+fourierWave (-x)) := by
  have fourierWave_coords (x : Real) : fourierWave x=⟨Real.cos (2*Real.pi*x),Real.sin (2*Real.pi*x)⟩ := by
    have e : I*ofReal (2*Real.pi*x) = ⟨0,2*Real.pi*x⟩ := by
      apply Complex.ext <;> simp only [I,mul_re,mul_im,ofReal_re,ofReal_im] <;> grind only
    rw [fourierWave,e]; apply Complex.ext <;> simp only [exp,Real.exp_zero,Semiring.one_mul]
  rw [fourierWave_neg,fourierWave_coords]
  have h := Real.cos_add (Real.pi*x) (Real.pi*x)
  rw [show Real.pi*x+Real.pi*x=2*Real.pi*x by grind only] at h
  have sq := Real.cos_sq_add_sin_sq (Real.pi*x)
  apply Complex.ext <;> simp only [cosineKernel,ofReal_re,ofReal_im,mul_re,mul_im,add_re,add_im,conj] <;>
    simp only [show (2 : Complex).re=2 from rfl,show (2 : Complex).im=0 from rfl] <;> grind only

private theorem cos_nonneg_half {x : Real} (hx : 0≤x) (h : x≤1/2) : 0≤Real.cos (Real.pi*x) := by
  have pp := Real.pi_gt_three
  have bound := OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤Real.pi by grind only)
  have positive := OrderedRing.mul_nonneg (show 0≤Real.pi by grind only) hx
  by_cases e : x=1/2
  · rw [e,show Real.pi*(1/2)=Real.pi/2 by grind only,Real.cos_pi_div_two]; grind only
  have strict := OrderedRing.mul_lt_mul_of_pos_left (show x<1/2 by grind only) (show 0<Real.pi by grind only)
  have lt := Real.cos_strictAnti_of_mem positive (show Real.pi*x<Real.pi/2 by grind only)
    (show Real.pi/2≤2 by have := Real.pi_lt_four; grind only)
  rw [Real.cos_pi_div_two] at lt; exact Preorder.le_of_lt lt

theorem cosineKernel_strictAnti {x y : Real} (hx : 0≤x) (hxy : x<y) (hy : y≤1/2) : cosineKernel y<cosineKernel x := by
  have pp := Real.pi_gt_three
  have h₀ := OrderedRing.mul_nonneg (show 0≤Real.pi by grind only) hx
  have h₁ := OrderedRing.mul_lt_mul_of_pos_left hxy (show 0<Real.pi by grind only)
  have ht := OrderedRing.mul_le_mul_of_nonneg_left hy (show 0≤Real.pi by grind only)
  have c := Real.cos_strictAnti_of_mem h₀ h₁ (show Real.pi*y≤2 by have := Real.pi_lt_four; grind only)
  have cy := cos_nonneg_half (show 0≤y by grind only) hy
  have d := OrderedRing.mul_pos (show 0<Real.cos (Real.pi*x)-Real.cos (Real.pi*y) by grind only)
    (show 0<Real.cos (Real.pi*x)+Real.cos (Real.pi*y) by grind only)
  dsimp only [cosineKernel]; grind only

theorem cosineKernel_antitone {x y : Real} (hx : 0≤x) (hxy : x≤y) (hy : y≤1/2) : cosineKernel y≤cosineKernel x := by
  by_cases e : x=y
  · rw [e]; exact IsPreorder.le_refl _
  · exact Preorder.le_of_lt (cosineKernel_strictAnti hx (by grind only) hy)

theorem cosineKernel_abs (x : Real) : cosineKernel (Real.abs x)=cosineKernel x := by
  by_cases h : 0≤x
  · rw [Real.abs_of_nonneg h]
  · rw [Real.abs_of_neg (by grind only),cosineKernel,show Real.pi* -x= -(Real.pi*x) by grind only,Real.cos_neg]; rfl

theorem Real.natPow_mono_nonneg {a b : Real} (ha : 0≤a) (hab : a≤b) (n : Nat) : a^n≤b^n := by
  have np (i : Nat) : 0≤b^i := by
    induction i with
    | zero => rw [Semiring.pow_zero]; grind only
    | succ i ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih (by grind only)
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; exact IsPreorder.le_refl _
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right ih ha)
      (OrderedRing.mul_le_mul_of_nonneg_left hab (np n))

theorem TaggedPartition.real_lower_bound {a b : Real} (P : TaggedPartition a b) {f : Real → Complex} {C : Real}
    (bound : ∀ t, a≤t → t≤b → C≤(f t).re) : (b-a)*C≤(P.riemannSum f).re := by
  let cell := fun i => ofReal (P.point (i+1)-P.point i)*f (P.tag i)
  have lower (n : Nat) (hn : n≤P.size) : (P.point n-P.point 0)*C≤(prefixSum cell n).re := by
    induction n with
    | zero => change _≤(0 : Complex).re; rw [zero_re]; grind only
    | succ n ih =>
      have h := ih (by omega)
      have ge := bound _ (P.tag_range (i:=n) (by omega)).1 (P.tag_range (i:=n) (by omega)).2
      have width : 0≤P.point (n+1)-P.point n := by have ⟨l,r⟩ := P.tag_mem n (by omega); grind only
      have step := OrderedRing.mul_le_mul_of_nonneg_left ge width
      rw [prefixSum,add_re]
      change _ ≤ (prefixSum cell n).re+(ofReal (P.point (n+1)-P.point n)*f (P.tag n)).re
      rw [mul_re,ofReal_re,ofReal_im]; grind only
  change _ ≤ (prefixSum cell P.size).re
  simpa only [P.first,P.last] using lower P.size (Nat.le_refl _)

/-- A vanishing interval integral cannot have a positive central contribution
    larger than the full interval's negative allowance. -/
theorem integral_zero_central_bound {f : Real → Complex} {a b c d B H : Real}
    (hf : HasIntegralOn f a d 0) (ab : a≤b) (bc : b≤c) (cd : c≤d)
    (lb : ∀ x, a≤x → x≤d → -B≤(f x).re) (core : ∀ x, b≤x → x≤c → H≤(f x).re) :
    (c-b)*H ≤ ((b-a)+(d-c))*B := by
  apply Classical.byContradiction
  intro no
  have ep : 0<(c-b)*H-((b-a)+(d-c))*B := by grind only
  obtain ⟨δ,dp,near⟩ := hf.2 _ ep
  obtain ⟨P,p⟩ := TaggedPartition.exists_fine ab dp
  obtain ⟨Q,q⟩ := TaggedPartition.exists_fine bc dp
  obtain ⟨R,r⟩ := TaggedPartition.exists_fine cd dp
  have a₁ := P.real_lower_bound (fun x hx hx' => lb x hx (by grind only))
  have a₂ := Q.real_lower_bound core
  have a₃ := R.real_lower_bound (fun x hx hx' => lb x (by grind only) hx')
  have h := near ((P.append Q).append R) ((p.append q).append r)
  rw [TaggedPartition.sum_append,TaggedPartition.sum_append] at h
  have coord := (coordinates_le_cNorm ((P.riemannSum f+Q.riemannSum f+R.riemannSum f)-0)).1.2
  rw [sub_re,add_re,add_re,zero_re] at coord
  grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

private noncomputable def localizedMode (f : Real → Complex) (c : Real) (n : Nat) (k : Int) (x : Real) :=
  fourierWave ((k : Real)*x)*f x*(ofReal (cosineKernel (x-c)))^n

private theorem localizedMode_succ (f : Real → Complex) (c : Real) (n : Nat) (k : Int) (x : Real) :
    localizedMode f c (n+1) k x =
      (ofReal (1/4)*2)*localizedMode f c n k x+
      (ofReal (1/4)*fourierWave (-c))*localizedMode f c n (k+1) x+
      (ofReal (1/4)*fourierWave c)*localizedMode f c n (k-1) x := by
  have plus : fourierWave ((k : Real)*x)*fourierWave (x-c) =
      fourierWave (-c)*fourierWave (((k+1 : Int) : Real)*x) := by
    rw [← fourierWave_add,← fourierWave_add,Ring.intCast_add,Ring.intCast_one]
    congr 1; grind only
  have minus : fourierWave ((k : Real)*x)*fourierWave (-(x-c)) =
      fourierWave c*fourierWave (((k-1 : Int) : Real)*x) := by
    rw [← fourierWave_add,← fourierWave_add,Ring.intCast_sub,Ring.intCast_one]
    congr 1; grind only
  dsimp only [localizedMode]
  rw [Semiring.pow_succ]
  generalize (ofReal (cosineKernel (x-c)))^n=g
  rw [cosineKernel_fourier (x-c)]
  grind only

private theorem zero_localizedMode {f : Real → Complex} {a b : Real}
    (zero : ∀ k : Int, HasIntegralOn (fun x => fourierWave ((k : Real)*x)*f x) a b 0)
    (c : Real) (n : Nat) (k : Int) : HasIntegralOn (localizedMode f c n k) a b 0 := by
  induction n generalizing k with
  | zero =>
    change HasIntegralOn (fun x => fourierWave ((k : Real)*x)*f x*(ofReal (cosineKernel (x-c)))^0) a b 0
    simpa only [Semiring.pow_zero,Semiring.mul_one] using zero k
  | succ n ih =>
    have A := (ih k).mul_left (ofReal (1/4)*2)
    have B := (ih (k+1)).mul_left (ofReal (1/4)*fourierWave (-c))
    have C := (ih (k-1)).mul_left (ofReal (1/4)*fourierWave c)
    have sum := (A.add B).add C
    simp only [Semiring.mul_zero,AddCommMonoid.zero_add] at sum
    have eq := funext (localizedMode_succ f c n k)
    rwa [eq]

private theorem integral_zero_weighted {f : Real → Complex} {a b c : Real}
    (zero : ∀ k : Int, HasIntegralOn (fun x => fourierWave ((k : Real)*x)*f x) a b 0)
    (v : Complex) (n : Nat) :
    HasIntegralOn (fun x => v*f x*ofReal ((cosineKernel (x-c))^n)) a b 0 := by
  have h := (zero_localizedMode zero c n 0).mul_left v
  simpa only [localizedMode,Ring.intCast_zero,Semiring.zero_mul,fourierWave_zero,Semiring.one_mul,
    ofReal_pow,Semiring.mul_assoc,Semiring.mul_zero] using h

private theorem nonneg_power {u : Real} (hu : 0≤u) (n : Nat) : 0≤u^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind only
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hu

/-- Vanishing of every integral Fourier coefficient on each period forces
    a continuous, bounded function to vanish. The proof uses powers of the
    finite trigonometric polynomial cos²(πx) concentrated at an arbitrary point. -/
theorem fourier_uniqueness {f : Real → Complex}
    (bounded : ∃ M : Real, ∀ x, cNorm (f x)≤M)
    (continuous : ∀ x, ∀ ε : Real, 0<ε → ∃ d : Real, 0<d ∧
      ∀ t, Real.abs (t-x)<d → cNorm (f t-f x)<ε)
    (zero : ∀ a : Real, ∀ k : Int, HasIntegralOn (fun x => fourierWave ((k : Real)*x)*f x) a (a+1) 0) :
    ∀ x, f x=0 := by
  obtain ⟨M,bound⟩ := bounded
  intro x
  apply Classical.byContradiction
  intro no
  let v := conj (f x)
  let H := normSq (f x)/2
  have vn : 0<cNorm v := by dsimp [v]; rw [cNorm_conj]; have := cNorm_nonneg (f x); have := (cNorm_eq_zero_iff (f x)).mp; grind only
  have hp : 0<H := by
    have p := OrderedRing.mul_pos vn vn
    dsimp only [v] at p; rw [cNorm_conj,cNorm_sq] at p
    dsimp [H]; grind only
  have hx : (v*f x).re=2*H := by
    change (f x).re*(f x).re-(-(f x).im)*(f x).im=2*(((f x).re^2+(f x).im^2)/2); grind only
  obtain ⟨ηp,scale⟩ := scale_tolerance_choice (Preorder.le_of_lt vn) hp
  obtain ⟨δ,dp,near⟩ := continuous x _ ηp
  obtain ⟨d,dpos,dd,dhalf⟩ := common_radius (show 0<δ/2 by grind only) (show (0 : Real)<1/4 by grind only)
  have localPos (t : Real) (ht : Real.abs (t-x)≤d) : H≤(v*f t).re := by
    have h := near t (by grind only)
    have p := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt h) (Preorder.le_of_lt vn)
    have small := Preorder.lt_of_le_of_lt p scale
    have co := (coordinates_le_cNorm (v*f t-v*f x)).1.1
    rw [sub_re,show cNorm (v*f t-v*f x)=cNorm v*cNorm (f t-f x) by rw [show v*f t-v*f x=v*(f t-f x) by grind only,cNorm_mul]] at co
    grind only
  let L := cNorm v*M
  have mp : 0≤M := by have := bound x; have := cNorm_nonneg (f x); grind only
  have lp : 0≤L := OrderedRing.mul_nonneg (Preorder.le_of_lt vn) mp
  have global (t : Real) : -L≤(v*f t).re := by
    have h := (coordinates_le_cNorm (v*f t)).1.1
    rw [cNorm_mul] at h
    have := OrderedRing.mul_le_mul_of_nonneg_left (bound t) (Preorder.le_of_lt vn)
    exact IsPreorder.le_trans _ _ _ (OrderedAdd.neg_le_iff.mpr (by simpa only [AddCommGroup.neg_neg] using this)) h
  let p := cosineKernel d
  let q := cosineKernel (d/2)
  have p0 : 0≤p := OrderedRing.sq_nonneg
  have pq : p<q := cosineKernel_strictAnti (by grind only) (by grind only) (by grind only)
  have qp : 0<q := by grind only
  let ratio := p/q
  have ratioe : ratio*q=p := Field.div_mul_cancel (by grind only)
  have ratp : 0≤ratio := by dsimp [ratio]; rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg p0 (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr qp))
  have rat1 : ratio<1 := by apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right qp).mp; rw [ratioe,Semiring.one_mul]; exact pq
  obtain ⟨N,decay⟩ := polynomial_geometric_decay ratp rat1 lp (OrderedRing.mul_pos dpos hp)
  let n := N
  have raw := decay n (Nat.le_refl _)
  have rn := nonneg_power ratp n
  have small : L*ratio^n<d*H := by
    have nn := OrderedRing.natCast_nonneg (R:=Real) (a:=n)
    have mul := OrderedRing.mul_nonneg nn (OrderedRing.mul_nonneg lp rn)
    grind only
  have comp := OrderedRing.mul_lt_mul_of_pos_right small (Real.pow_pos_of_pos qp n)
  rw [Semiring.mul_assoc L,← CommSemiring.mul_pow,ratioe] at comp
  have ppow := nonneg_power p0 n
  let a := x-1/2
  let b := x-d/2
  let c := x+d/2
  let endp := a+1
  let fN := fun t => v*f t*ofReal ((cosineKernel (t-x))^n)
  have hInt : HasIntegralOn fN a endp 0 := integral_zero_weighted (zero a) v n
  have reF (t : Real) : (fN t).re=(v*f t).re*(cosineKernel (t-x))^n := by
    change ((v*f t)*ofReal _).re = _
    rw [mul_re,ofReal_re,ofReal_im,Semiring.mul_zero]; grind only
  have bounds (t : Real) (lo : a≤t) (hi : t≤endp) : -L*p^n≤(fN t).re := by
    have nearHalf : Real.abs (t-x)≤1/2 := by
      dsimp [a,endp] at lo hi
      by_cases h : 0≤t-x
      · rw [Real.abs_of_nonneg h]; grind only
      · rw [Real.abs_of_neg (by grind only)]; grind only
    have nonneg := nonneg_power (show 0≤cosineKernel (t-x) from OrderedRing.sq_nonneg) n
    rw [reF]
    by_cases small : Real.abs (t-x)≤d
    · have h := OrderedRing.mul_nonneg (show 0≤(v*f t).re by have := localPos t small; grind only) nonneg
      have neg := OrderedRing.mul_nonneg lp ppow; grind only
    · have pBound := cosineKernel_antitone (Preorder.le_of_lt dpos) (show d≤Real.abs (t-x) by grind only) nearHalf
      rw [cosineKernel_abs] at pBound
      have pb := Real.natPow_mono_nonneg (show 0≤cosineKernel (t-x) from OrderedRing.sq_nonneg) pBound n
      have m := OrderedRing.mul_le_mul_of_nonneg_left pb lp
      have l := OrderedRing.mul_le_mul_of_nonneg_right (global t) nonneg
      grind only
  have core (t : Real) (bt : b≤t) (tc : t≤c) : H*q^n≤(fN t).re := by
    have ab : Real.abs (t-x)≤d/2 := by
      dsimp [b,c] at bt tc
      by_cases h : 0≤t-x
      · rw [Real.abs_of_nonneg h]; grind only
      · rw [Real.abs_of_neg (by grind only)]; grind only
    have le := cosineKernel_antitone (Real.abs_nonneg _) ab (by grind only)
    rw [cosineKernel_abs] at le
    have qn := Real.natPow_mono_nonneg (Preorder.le_of_lt qp) le n
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left qn (Preorder.le_of_lt hp)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (localPos t (by grind only))
      (IsPreorder.le_trans _ _ _ (Preorder.le_of_lt (Real.pow_pos_of_pos qp n)) qn)
    rw [reF]; exact IsPreorder.le_trans _ _ _ h₁ h₂
  have h := integral_zero_central_bound (B:=L*p^n) hInt (by dsimp [a,b]; grind only)
    (by dsimp [b,c]; grind only) (by dsimp [c,endp,a]; grind only)
    (fun t ht ht' => by have e := bounds t ht ht'; grind only) core
  have m := OrderedRing.mul_nonneg (Preorder.le_of_lt dpos) (OrderedRing.mul_nonneg lp ppow)
  dsimp only [a,b,c,endp] at h
  grind only

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators Kernel.Analysis

private noncomputable def logFrequency (n : Nat) : Complex :=
  -ofReal (Real.log ((n+1 : Nat) : Real))

private noncomputable def dirichletTaylorTerm (a : Nat → Complex) (z h : Complex) (p : Nat × Nat) : Complex :=
  dirichletTerm a z p.1 * expTerm (h * logFrequency p.1) p.2

private theorem dirichletTaylor_absolute (a : Nat → Complex) {z h : Complex} (hs : 1+cNorm h < z.re)
    (ha : ∀ n, cNorm (a n) ≤ 1) :
    Summable (fun p => ofReal (cNorm (dirichletTaylorTerm a z h p))) := by
  let b := fun n : Nat => ((n : Real)+1) ^ (-(z.re-cNorm h))
  apply summable_prod_of_row_bounds (b:=b) (fun _ => cNorm_nonneg _) (fun n =>
    Preorder.le_of_lt (Real.rpow_pos (by have := OrderedRing.natCast_nonneg (R:=Real) (a:=n); grind only) _))
  · intro n S hS
    let N := (n : Real)+1
    have N1 : 1≤N := by dsimp only [N]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=n); grind only
    have Np : 0<N := by grind only
    have lg := Real.log_mono_positive (by grind only : (0:Real)<1) N1
    rw [Real.log_one] at lg
    let T := cNorm (dirichletTerm a z n)
    have Cp : 0≤T := cNorm_nonneg _
    have hfreq : cNorm (logFrequency n)=Real.log N := by
      rw [logFrequency,Semiring.natCast_succ,cNorm_neg,cNorm_ofReal_nonneg lg]
    have A := (hasSum_exp_normSeries (h*logFrequency n)).subsum_le (fun _ => cNorm_nonneg _) hS
    have ub := OrderedRing.mul_le_mul_of_nonneg_left A Cp
    have eq : sumRealOver (fun j => cNorm (dirichletTaylorTerm a z h (n,j))) S =
        T*sumRealOver (fun j => cNorm (expTerm (h*logFrequency n) j)) S := by
      simp only [sumRealOver,dirichletTaylorTerm,cNorm_mul,listSum_scale,T]
    rw [eq]
    apply IsPreorder.le_trans _ _ _ ub
    rw [ofReal_re,cNorm_mul,hfreq]
    change T*Real.exp (cNorm h*Real.log N) ≤ N^(-(z.re-cNorm h))
    have hb : T ≤ N^(-z.re) := by
      dsimp only [T,dirichletTerm]; rw [cNorm_mul,Semiring.natCast_succ,cNorm_cpow Np,neg_re]
      simpa only [Semiring.one_mul] using OrderedRing.mul_le_mul_of_nonneg_right (ha (n+1)) (Preorder.le_of_lt (Real.rpow_pos Np (-z.re)))
    have p := OrderedRing.mul_le_mul_of_nonneg_right hb (Preorder.le_of_lt (Real.exp_pos (cNorm h*Real.log N)))
    apply IsPreorder.le_trans _ _ _ p
    rw [Real.rpow_of_pos Np,Real.rpow_of_pos Np,←Real.exp_add]
    apply Real.exp_mono
    grind only
  · exact summable_pSeries (σ:=z.re-cNorm h) (by grind only)

private theorem swap_summable_norm {f : Nat × Nat → Complex}
    (t : Summable (fun p => ofReal (cNorm (f p)))) :
    Summable (fun p : Nat × Nat => ofReal (cNorm (f p.swap))) := by
  obtain ⟨u,hu⟩ := t
  exact ⟨u,hu.reindex Prod.swap Prod.swap Prod.swap_swap Prod.swap_swap⟩

private theorem dirichletTaylor_row (a : Nat → Complex) (z h : Complex) (n : Nat) :
    HasSum (fun k => dirichletTaylorTerm a z h (n,k)) (dirichletTerm a (z+h) n) := by
  have exp := (expSeriesSum_hasSum (h*logFrequency n)).mul_left (dirichletTerm a z n)
  rw [expSeriesSum_eq_exp] at exp
  change HasSum _ _
  suffices eq : dirichletTerm a z n * Complex.exp (h*logFrequency n) = dirichletTerm a (z+h) n by
    rw [←eq]; exact exp
  rw [dirichletTerm,dirichletTerm,cpow,cpow,Semiring.mul_assoc,←Complex.exp_add]
  congr 2
  dsimp only [logFrequency]; grind only

/-- The Taylor coefficients of a Dirichlet series are obtained by expanding n⁻ʰ
inside the convergent series on Re z > 1. -/
theorem dirichletSeries_taylor (a : Nat → Complex) {z : Complex}
    (hs : 1 < z.re) (ha : ∀ n, cNorm (a n)≤1) :
    ∃ r : Real, 0<r ∧ ∃ b : Nat → Complex,
      HasPowerSeriesOnBall (dirichletSeries a) b z r ∧
      HasSum (fun n => dirichletTerm a z n * (-ofReal (Real.log ((n+1 : Nat) : Real)))) (b 1) := by
  let r := (z.re-1)/2
  let T := ofReal r
  have rp : 0<r := by dsimp only [r]; grind only
  have norm : cNorm T=r := cNorm_ofReal_nonneg (Preorder.le_of_lt rp)
  have nz : T≠0 := by intro e; rw [e,cNorm_zero] at norm; grind only
  let base := dirichletTaylorTerm a z T
  have absB := dirichletTaylor_absolute (z:=z) (h:=T) a (by rw [norm]; dsimp only [r]; grind only) ha
  let B := fun k => tsum (fun n => base (n,k))
  let b := fun k => (T⁻¹)^k * B k
  have col k : HasSum (fun n => base (n,k)) (B k) :=
    hasSum_tsum_of_summable (f:=fun n => base (n,k)) (summable_prod_row (f:=fun p => base p.swap) (swap_summable_norm absB) k)
  refine ⟨r,rp,b,⟨rp,?_⟩,?_⟩
  · intro w hw
    let h := w-z
    let F := dirichletTaylorTerm a z h
    have rap : 1+cNorm h<z.re := by change cNorm h<r at hw; dsimp only [r] at hw; grind only
    have absF := dirichletTaylor_absolute a rap ha
    obtain ⟨S,sum⟩ := summable_of_summable_norm absF
    have outer := hasSum_prod_rows sum (summable_prod_row absF)
    have inner (n : Nat) : tsum (fun k => F (n,k)) = dirichletTerm a w n := by
      rw [show w=z+h by dsimp only [h]; grind only]
      exact (dirichletTaylor_row a z h n).tsum_eq
    change HasSum (fun n => tsum (fun k => F (n,k))) S at outer
    rw [funext inner] at outer
    have swapped := sum.reindex Prod.swap Prod.swap Prod.swap_swap Prod.swap_swap
    have columns := hasSum_prod_rows swapped (summable_prod_row (f:=fun p => F p.swap) (swap_summable_norm absF))
    have value (k : Nat) : tsum (fun n => F (n,k))=b k*h^k := by
      have scaled := (col k).mul_left ((h*T⁻¹)^k)
      have eq (n : Nat) : (h*T⁻¹)^k*base (n,k) = F (n,k) := by
        have cancel := Field.inv_mul_cancel nz
        have hp : (h*T⁻¹)^k*(T*logFrequency n)^k=(h*logFrequency n)^k := by
          rw [←CommSemiring.mul_pow,show (h*T⁻¹)*(T*logFrequency n)=h*logFrequency n by grind only]
        dsimp only [F,base,dirichletTaylorTerm,expTerm]
        grind only
      rw [funext eq] at scaled
      rw [scaled.tsum_eq,CommSemiring.mul_pow]; dsimp only [b]; grind only
    change HasSum (fun k => tsum (fun n => F (n,k))) S at columns
    rw [funext value] at columns
    change HasSum _ (tsum (dirichletTerm a w))
    rw [outer.tsum_eq]; exact columns
  · have scaled := (col 1).mul_left T⁻¹
    have eq (n : Nat) : T⁻¹ * base (n,1) = dirichletTerm a z n * logFrequency n := by
      have cancel := Field.inv_mul_cancel nz
      dsimp only [base,dirichletTaylorTerm,expTerm]
      change T⁻¹ * (dirichletTerm a z n * (ofReal (Real.ofRat ((1 : Rat)⁻¹)) * (T*logFrequency n)^1)) = _
      rw [Field.inv_one,show ofReal (Real.ofRat 1)=1 by rfl,Semiring.one_mul,Semiring.pow_one]
      grind only
    change HasSum _ ((T⁻¹)^1*B 1); rw [Semiring.pow_one]
    rwa [funext eq] at scaled

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

theorem twistedEntireL_eq {M : Nat} (χ : DirichletChar M) (d : Nat) (hd : Near.IsPrime d) :
    twistedEntireL χ d = entireL (quadTwist χ d hd) := by
  have coeff : (fun n : Int => χ n * (legendreSym d n : Complex)) = (quadTwist χ d hd).toFun :=
    funext (fun n => (quadTwist_apply χ d hd n).symm)
  unfold twistedEntireL entireL
  rw [coeff]
  apply congrArg (regularizedPeriodicL (M*d) (quadTwist χ d hd))
  apply propext
  exact ⟨DirichletChar.ext,fun h n => congrArg (fun ψ : DirichletChar (M*d) => ψ n) h⟩

theorem entireL_eq_of_nonprincipal {M : Nat} {χ : DirichletChar M} (hχ : χ≠1) :
    entireL χ=dirichletL χ := by
  funext s; classical exact ite_eq_right hχ

theorem entireL_principal_eq {M : Nat} {s : Complex} (hs : s ≠ 1) :
    entireL (1 : DirichletChar M) s = (s-1)*dirichletL (1 : DirichletChar M) s := by
  classical
  simp only [entireL,regularizedPeriodicL,ite_true,ite_eq_right hs,dirichletL]

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators
attribute [local instance] Classical.propDecidable

private theorem absolute_vonMangoldtTwist {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    {s : Complex} (hs : 1<s.re) :
    Summable (fun k => ofReal (cNorm (dirichletTerm (fun n => χ (n:Int)*ofReal (vonMangoldt n)) s k))) := by
  let δ := (s.re-1)/2
  have dp : 0<δ := by dsimp [δ]; grind only
  have invp := Field.IsOrdered.inv_pos_iff.mpr dp
  have e : 1 < s.re-δ := by dsimp only [δ]; grind only
  obtain ⟨v,hv⟩ := summable_pSeries e
  have scale := hv.mul_left (ofReal δ⁻¹)
  have re (k : Nat) : ofReal δ⁻¹ * ofReal (((k : Real)+1)^(-(s.re-δ))) =
      ofReal (δ⁻¹*(((k : Real)+1)^(-(s.re-δ)))) := (ofReal_mul ..).symm
  rw [funext re] at scale
  apply summable_of_norm_le (b:=fun k : Nat => δ⁻¹*(((k : Real)+1)^(-(s.re-δ)))) _ ⟨_,scale⟩
  intro k
  let N := (k : Real)+1
  have p1 : 1≤N := by dsimp only [N]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=k); grind only
  have np : 0<N := by grind only
  have le := vonMangoldt_le_log (n:=k+1) (by omega)
  rw [Semiring.natCast_succ] at le
  have norm := DirichletChar.norm_le_one hM χ ((k+1 : Nat) : Int)
  have pos := vonMangoldt_nonneg (k+1)
  rw [cNorm_ofReal_nonneg (cNorm_nonneg _),dirichletTerm,cNorm_mul,cNorm_mul,cNorm_ofReal_nonneg pos,
    show ((k+1 : Nat) : Real)=N from Semiring.natCast_succ _,cNorm_cpow np,neg_re]
  have c := OrderedRing.mul_le_mul_of_nonneg_right norm pos
  rw [Semiring.one_mul] at c
  have sig := Preorder.le_of_lt (Real.rpow_pos np (-s.re))
  apply IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right (IsPreorder.le_trans _ _ _ c le) sig)
  change Real.log N*N^(-s.re) ≤ δ⁻¹*N^(-(s.re-δ))
  have expb := Real.add_one_le_exp (δ*Real.log N)
  have bd : Real.log N ≤ δ⁻¹*N^δ := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left dp).mp
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (Preorder.ne_of_gt dp),Semiring.one_mul,Real.rpow_of_pos np]; grind only
  have result := OrderedRing.mul_le_mul_of_nonneg_right bd sig
  rw [Semiring.mul_assoc,←Real.rpow_add np,show δ + -s.re = -(s.re-δ) by grind only] at result
  exact result

private theorem vonMangoldt_character_convolution {M n : Nat} (χ : DirichletChar M) (hn : 0<n) :
    dirichletConvolution (fun d => χ (d:Int)*ofReal (vonMangoldt d)) (fun d => χ (d:Int)) n =
      χ (n:Int)*ofReal (Real.log (n:Real)) := by
  unfold dirichletConvolution sumOver
  rw [←vonMangoldt_divisor_sum hn,←listSum_hom ofReal (show ofReal 0=0 from rfl) ofReal_add,←listSum_scale]
  apply listSum_congr_on
  intro d hd
  have dr := (mem_positiveDivisors.mp hd).2.2
  have eq : d*(n/d)=n := by rw [Nat.mul_comm,Nat.div_mul_cancel dr]
  have mult := χ.map_mul (d:Int) ((n/d : Nat) : Int)
  rw [←Int.natCast_mul,eq] at mult
  change χ (n:Int)=χ (d:Int)*χ ((n/d : Nat) : Int) at mult
  rw [mult]; grind only

private theorem inside_right_half {s w : Complex} (hw : cNorm (w-s)<s.re-1) : 1<w.re := by
  have coord := (coordinates_le_cNorm (w-s)).1.1
  rw [sub_re] at coord
  grind only

theorem analyticAt_dirichletL_of_one_lt_re {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    {s : Complex} (hs : 1<s.re) : AnalyticAt (dirichletL χ) s := by
  obtain ⟨r,rp,b,T,_⟩ := dirichletSeries_taylor (fun n => χ (n:Int)) hs (fun _ => χ.norm_le_one hM _)
  exact (show AnalyticAt _ s from ⟨r,rp,b,T.2⟩).congrNear (show 0<s.re-1 by grind only)
    (fun w hw => (dirichletL_eq_dirichletSeries χ (inside_right_half hw)).symm)

private theorem logDeriv_entireL_right {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    {s : Complex} (hs : 1<s.re) :
    logDeriv (entireL χ) s =
      (if χ=1 then (1:Complex) else 0) / (s-1) + logDeriv (dirichletL χ) s := by
  classical
  by_cases hc : χ=1
  · subst χ
    let L := dirichletL (1 : DirichletChar M)
    let X := fun w : Complex => w-1
    have Xreg : AnalyticAt X s := (analyticAt_id s).add (analyticAt_const (-1) s)
    have DX : deriv X s=1 := ((hasDerivAt_id s).add (hasDerivAt_const (-1) s)).deriv_eq.trans (Semiring.add_zero _)
    have Lreg := analyticAt_dirichletL_of_one_lt_re hM (1 : DirichletChar M) hs
    have localEq (w : Complex) (hw : cNorm (w-s) < s.re-1) : X w*L w = entireL (1 : DirichletChar M) w := by
      have right := inside_right_half hw
      exact (entireL_principal_eq (fun h => by rw [h,one_re] at right; exact Preorder.lt_irrefl _ right)).symm
    obtain ⟨d,hd⟩ := (Xreg.mul Lreg).exists_deriv
    have de := (hd.congr_ball (show 0<s.re-1 by grind only) (fun h e => localEq _ (by
      rw [show s+h-s=h by grind only]; exact e))).deriv_eq
    have dp := Xreg.deriv_mul Lreg
    rw [hd.deriv_eq,DX,Semiring.one_mul] at dp
    have fg := localEq s (by rw [show s-s=0 by grind only,cNorm_zero]; grind only)
    have sn : X s≠0 := by
      intro eq
      have eq' : s=1 := by change s-1=0 at eq; grind only
      rw [eq',one_re] at hs; exact Preorder.lt_irrefl _ hs
    have nz := dirichletL_ne_zero_of_one_lt_re hM (1 : DirichletChar M) hs
    have enz := entireL_ne_zero_of_one_lt_re hM (1 : DirichletChar M) hs
    have ln := Field.mul_inv_cancel nz
    have xn := Field.mul_inv_cancel sn
    rw [←fg] at enz
    have an := Field.mul_inv_cancel enz
    simp only [logDeriv,de,dp,ite_true,←fg,Field.div_eq_mul_inv]
    change (L s+X s*deriv L s)*(X s*L s)⁻¹ = 1*(X s)⁻¹+deriv L s*(L s)⁻¹
    change L s*(L s)⁻¹=1 at ln
    grind only
  · rw [entireL_eq_of_nonprincipal hc,ite_eq_right hc,Field.div_eq_mul_inv,Semiring.zero_mul,AddCommMonoid.zero_add]

/-- The twisted von Mangoldt series is the negative logarithmic derivative, with
the pole term restored for the principal character. -/
theorem LSeriesHasSum_mul_vonMangoldt {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    {s : Complex} (hs : 1<s.re) :
    LSeriesHasSum (fun n => χ (n:Int)*ofReal (vonMangoldt n)) s
      ((if χ=1 then (1:Complex) else 0)/(s-1) - logDeriv (entireL χ) s) := by
  classical
  let c := fun n : Nat => χ (n:Int)
  let v := fun n : Nat => χ (n:Int)*ofReal (vonMangoldt n)
  let L := dirichletSeries c s
  let V := dirichletSeries v s
  have absV := absolute_vonMangoldtTwist hM χ hs
  have absL := absolute_dirichletSeries (fun n _ => χ.norm_le_one hM (n:Int)) hs
  have con := (LSeriesHasSum.of_abs absV).convolution (LSeriesHasSum.of_abs absL) absV absL
  obtain ⟨r,_,b,T,lin⟩ := dirichletSeries_taylor c hs (fun _ => χ.norm_le_one hM _)
  have neg := (show HasSum _ (V*L) from con).mul_left (-1)
  have e (n : Nat) : -1*dirichletTerm (dirichletConvolution v c) s n =
      dirichletTerm c s n*(-ofReal (Real.log ((n+1 : Nat) : Real))) := by
    unfold dirichletTerm
    rw [show dirichletConvolution v c (n+1)=_ from vonMangoldt_character_convolution χ (by omega : 0<n+1)]
    change -1*(χ _ * _ * _) = χ _ * _ * _
    grind only
  have dl := T.hasDerivAt.congr_ball (show 0<s.re-1 by grind only) (g:=dirichletL χ) (fun h hh =>
    (dirichletL_eq_dirichletSeries χ (inside_right_half (w:=s+h) (by rw [show s+h-s=h by grind only]; exact hh))).symm)
  have ident := (neg.congrFun e).unique lin
  have ls : dirichletL χ s=L := dirichletL_eq_dirichletSeries χ hs
  have nz := dirichletL_ne_zero_of_one_lt_re hM χ hs
  rw [ls] at nz
  have inv := Field.mul_inv_cancel nz
  have vl : (if χ=1 then (1:Complex) else 0)/(s-1)-logDeriv (entireL χ) s = V := by
    rw [logDeriv_entireL_right hM χ hs,logDeriv,dl.deriv_eq,ls,←ident,Field.div_eq_mul_inv (-(1:Complex)*(V*L)) L]
    grind only
  rw [vl]; exact LSeriesHasSum.of_abs absV

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

theorem DirichletChar.level_one (χ : DirichletChar 1) : χ=1 := by
  apply DirichletChar.ext; intro n
  have a := χ.periodic 1 (n-1)
  have b := (1 : DirichletChar 1).periodic 1 (n-1)
  rw [show (1:Int)+(n-1)*(1:Nat)=n by omega,χ.map_one] at a
  rw [show (1:Int)+(n-1)*(1:Nat)=n by omega,DirichletChar.map_one] at b
  exact a.trans b.symm

theorem logDerivMean_one (d : Nat) (s : Complex) :
    logDerivMean d 1 s =
      logDeriv (twistedEntireL (1 : DirichletChar 1) d) s - logDeriv (entireL (1 : DirichletChar 1)) s - 1 := by
  classical
  let v := logDeriv (twistedEntireL (1 : DirichletChar 1) d) s - logDeriv (entireL (1 : DirichletChar 1)) s
  have h := HasSum.single (1 : DirichletChar 1) v
  have eq (χ : DirichletChar 1) : (if χ=1 then v else 0) =
      logDeriv (twistedEntireL χ d) s - logDeriv (entireL χ) s := by
    rw [χ.level_one,ite_eq_left rfl]
  rw [logDerivMean,(h.congrFun eq).tsum_eq]
  change (v-1)/1=v-1
  grind only

theorem progressionFinitePart_one_one : (progressionFinitePart 1 1).re=eulerMascheroni := by
  simp only [progressionFinitePart,eulerMascheroni,Semiring.natCast_one,
    Real.log_one,show ofReal 0=0 from rfl,Field.div_eq_mul_inv,Field.inv_one,Semiring.mul_one,Ring.sub_eq_add_neg,
    AddCommGroup.neg_zero,Semiring.add_zero]
  congr 2; funext n
  rw [Nat.one_mul,Nat.add_comm 1 n]
  rw [ofReal_add,show ofReal (- Real.log _) = -ofReal (Real.log _) by ton_prove,ofReal_inv]
  rfl

end RH.GRH
namespace RH.GRH
open Lean.Grind Std Complex

/-- Each Euler factor removed at a larger modulus. -/
noncomputable def eulerFactor {N : Nat} (χ : DirichletChar N) (p : Nat) (s : Complex) : Complex :=
  1 - χ (p : Int) * cpow (p : Real) (-s)

/-- The removed Euler factors have no zeros off the imaginary axis, for
primitive and imprimitive characters alike. -/
theorem eulerFactor_ne_zero {N p : Nat} (hN : 0<N) (χ : DirichletChar N) (hp : 1<p)
    {s : Complex} (hs : s.re ≠ 0) : eulerFactor χ p s ≠ 0 := by
  intro h
  have factor : χ (p : Int)*cpow (p : Real) (-s) = 1 := by unfold eulerFactor at h; grind only
  by_cases unit : p.Coprime N
  · have norm := congrArg cNorm factor
    rw [cNorm_mul, χ.norm_eq_one_of_coprime hN _ unit, Semiring.one_mul, cNorm_one,
      cpow, cNorm_exp, mul_re, ofReal_re, ofReal_im, Semiring.mul_zero, neg_re] at norm
    have logged := congrArg Real.log norm
    rw [Real.log_exp,Real.log_one] at logged
    have hpR : 1 < (p : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_lt_natCast.mpr hp)
    have pos := Real.log_strictMono (by grind only : (0 : Real) < 1) hpR
    rw [Real.log_one] at pos
    have logged : -s.re * Real.log (p : Real) = 0 := by grind only
    exact (Field.of_mul_eq_zero logged).elim (by intro h; exact hs (by grind only)) (Preorder.ne_of_gt pos)
  · rw [χ.zero_of_nonunit (p : Int) unit, Semiring.zero_mul] at factor
    exact Field.zero_ne_one factor

/-- The finite product of Euler factors for the primes dividing the new modulus. -/
noncomputable def levelEulerProduct {N : Nat} (χ : DirichletChar N) (M : Nat) (s : Complex) : Complex :=
  (((primesBelow (M+1)).filter (fun p => decide (p ∣ M))).map (fun p => eulerFactor χ p s)).prod

theorem prod_euler_factor_ne_zero {N M : Nat} (hN : 0<N) (χ : DirichletChar N) {s : Complex}
    (hs : s.re ≠ 0) : levelEulerProduct χ M s ≠ 0 := by
  have prod (xs : List Nat) (h : ∀ p ∈ xs, 1<p) : (xs.map (fun p => eulerFactor χ p s)).prod ≠ 0 := by
    induction xs with
    | nil => exact Ne.symm Field.zero_ne_one
    | cons p xs ih =>
      intro zero
      exact (Field.of_mul_eq_zero zero).elim (eulerFactor_ne_zero hN χ (h p (by simp)) hs)
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
  exact prod _ (fun p hp => (mem_primesBelow.mp (List.mem_filter.mp hp).1).2.1)
end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem exp_sub_one_global (z : Complex) :
    cNorm (exp z-1) ≤ 2*cNorm z*Real.exp (cNorm z) := by
  let r := cNorm z
  have rn : 0≤r := cNorm_nonneg _
  have en := Real.add_one_le_exp_of_nonneg rn
  by_cases sm : r≤1
  · have b := Complex.exp_sub_linear_le_sq sm
    have tri := cNorm_add_le (exp z-(1+z)) z
    rw [show exp z-(1+z)+z=exp z-1 by grind only] at tri
    have sq := OrderedRing.mul_le_mul_of_nonneg_left sm rn
    have bound := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤Real.exp r by grind only) (show 0≤2*r by grind only)
    change cNorm (exp z-1)≤2*r*Real.exp r
    change cNorm (exp z-(1+z))≤r^2 at b
    change cNorm (exp z-1)≤cNorm (exp z-(1+z))+r at tri
    grind only
  · have tri := cNorm_add_le (exp z) (-1)
    rw [cNorm_neg,cNorm_one,cNorm_exp,←Ring.sub_eq_add_neg] at tri
    have e := Real.exp_mono (coordinates_le_cNorm z).1.2
    have m := OrderedRing.mul_le_mul_of_nonneg_right (show 1≤r by grind only) (Preorder.le_of_lt (Real.exp_pos r))
    change cNorm (exp z-1)≤2*r*Real.exp r
    change Real.exp z.re≤Real.exp r at e
    grind only

private theorem euler_log_gap (k : Nat) :
    let N := ((k+1 : Nat) : Real)
    let D := Real.log (N+1)-Real.log N
    0≤D ∧ D≤N⁻¹ ∧ 0≤N⁻¹-D ∧ N⁻¹-D≤N⁻¹*N⁻¹ := by
  let N := ((k+1 : Nat) : Real)
  let D := Real.log (N+1)-Real.log N
  have np : 1≤N := by dsimp [N]; rw [Semiring.natCast_succ]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=k); grind only
  have Np : 0<N := by grind only
  have ip := Field.IsOrdered.inv_pos_iff.mpr Np
  have cancel := Field.mul_inv_cancel (Preorder.ne_of_gt Np)
  have lo := Real.log_mono_positive Np (show N≤N+1 by grind only)
  have hi := Real.log_secant_le Np (IsPreorder.le_refl _) (show N≤N+1 by grind only)
  have sec := Real.log_succ_gap (k+1) (by omega)
  change 2≤(2*N+1)*D at sec
  change 0≤D ∧ D≤N⁻¹ ∧ 0≤N⁻¹-D ∧ N⁻¹-D≤N⁻¹*N⁻¹
  have hD : 0≤D := by dsimp only [D]; grind only
  have du : D≤N⁻¹ := by dsimp only [D]; grind only
  refine ⟨hD,du,by grind only,?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left Np).mp
  rw [←Semiring.mul_assoc,cancel,Semiring.one_mul]
  grind only

private theorem euler_term_expansion (k : Nat) (h : Complex) :
    let N := ((k+1 : Nat) : Real)
    let D := Real.log (N+1)-Real.log N
    eulerProgressionTerm 1 1 k h =
      exp ((-h)*ofReal (Real.log N)) *
        (h*ofReal N⁻¹ + (exp ((-h)*ofReal D)-1)) := by
  dsimp only
  let N := ((k+1 : Nat) : Real)
  let D := Real.log (N+1)-Real.log N
  have np : 0<N := by dsimp [N]; rw [Semiring.natCast_succ]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=k); grind only
  have base : exp (-ofReal (Real.log N))=ofReal N⁻¹ := by
    rw [show -ofReal (Real.log N)=ofReal (-Real.log N) by ton_prove,exp_ofReal,Real.exp_neg,Real.exp_log np]
  have scale : cpow N (-(1+h)) = exp ((-h)*ofReal (Real.log N))*ofReal N⁻¹ := by
    rw [cpow,show -(1+h)*ofReal (Real.log N)=(-h)*ofReal (Real.log N)+(-ofReal (Real.log N)) by grind only,
      exp_add,base]
  have jump : cpow (N+1) (-h) = cpow N (-h)*exp ((-h)*ofReal D) := by
    rw [cpow,cpow,←exp_add,show (-h)*ofReal (Real.log N)+(-h)*ofReal D =
      (-h)*ofReal (Real.log (N+1)) by dsimp only [D]; rw [ofReal_sub]; grind only]
  rw [eulerProgressionTerm,Nat.one_mul,Nat.add_comm 1 k,Semiring.natCast_one]
  change h*ofReal 1*cpow N (-(1+h))+(cpow (N+1) (-h)-cpow N (-h))=_
  rw [scale,jump,cpow,show ofReal 1=1 from rfl,Semiring.mul_one]
  dsimp only [N,D]
  grind only

private theorem euler_error_factor_bound {N D : Real} {h : Complex}
    (N1 : 1≤N) (lo : 0≤D) (hi : D≤N⁻¹) (gap : N⁻¹-D≤N⁻¹*N⁻¹)
    (small : cNorm h ≤ 1/4) :
    let w := (-h)*ofReal (Real.log N)
    let z := (-h)*ofReal D
    cNorm (exp w*(h*ofReal N⁻¹ + (exp z-1))-h*ofReal (N⁻¹-D)) ≤
      (9*(cNorm h)^2)*N^(-(3/2 : Real)) := by
  let w := (-h)*ofReal (Real.log N)
  let z := (-h)*ofReal D
  let u := N⁻¹-D
  let C := Real.exp (Real.log N/4)
  let t := cNorm h
  have np : 0<N := by grind only
  have ip := Field.IsOrdered.inv_pos_iff.mpr np
  have cancel := Field.mul_inv_cancel (Preorder.ne_of_gt np)
  have inv1 : N⁻¹≤1 := by apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left np).mp; rw [cancel,Semiring.mul_one]; exact N1
  have ln := Real.log_mono_positive (by grind only : (0:Real)<1) N1
  rw [Real.log_one] at ln
  have cp : 0<C := Real.exp_pos _
  have c1 := Real.add_one_le_exp_of_nonneg (show 0≤Real.log N/4 by grind only)
  change 1+Real.log N/4≤C at c1
  have tn : 0≤t := cNorm_nonneg _
  change t≤1/4 at small
  have nw : cNorm w=t*Real.log N := by dsimp only [w]; rw [cNorm_mul,cNorm_neg,cNorm_ofReal_nonneg ln]
  have nz : cNorm z=t*D := by dsimp only [z]; rw [cNorm_mul,cNorm_neg,cNorm_ofReal_nonneg lo]
  have tw := OrderedRing.mul_le_mul_of_nonneg_right small ln
  have mexp : Real.exp (cNorm w)≤C := by apply Real.exp_mono; rw [nw]; grind only
  have ew := (exp_sub_one_global w)
  have ew' : cNorm (exp w-1) ≤ (2*t)*(Real.log N*C) := by
    have hh := OrderedRing.mul_le_mul_of_nonneg_left mexp (show 0≤2*cNorm w by have := cNorm_nonneg w; grind only)
    rw [nw] at hh ew; grind only
  have cs : cNorm (exp w)≤C := IsPreorder.le_trans _ _ _
    (cNorm_exp w ▸ Real.exp_mono (coordinates_le_cNorm w).1.2) mexp
  have zsmall : cNorm z≤1 := by
    rw [nz]; have b := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ hi inv1) tn
    grind only
  have expq := exp_sub_linear_le_sq zsmall
  rw [nz] at expq
  let A := exp w*(h*ofReal N⁻¹ + (exp z-1))-h*ofReal u
  have eq : A = (exp w-1)*(h*ofReal u) + exp w*(exp z-(1+z)) := by
    dsimp only [A,z,u]; rw [ofReal_sub]; grind only
  have triangle := cNorm_add_le ((exp w-1)*(h*ofReal u)) (exp w*(exp z-(1+z)))
  rw [←eq,cNorm_mul,cNorm_mul,cNorm_mul,cNorm_ofReal_nonneg (show 0≤u by dsimp only [u]; grind only)] at triangle
  have s0 := OrderedRing.mul_nonneg tn (show 0≤u by dsimp only [u]; grind only)
  have first := OrderedRing.mul_le_mul_of_nonneg_right ew' s0
  have xu := OrderedRing.mul_le_mul_of_nonneg_left gap tn
  have c2 : Real.log N*C ≤ 4*(C*C) := by
    have l := OrderedRing.mul_le_mul_of_nonneg_right (show Real.log N≤4*C by grind only) (Preorder.le_of_lt cp)
    grind only
  have g1 := OrderedRing.mul_le_mul_of_nonneg_left c2 (show 0≤2*t by grind only)
  have g2 := OrderedRing.mul_le_mul_of_nonneg_right g1 s0
  have g3 := OrderedRing.mul_le_mul_of_nonneg_left xu (show 0≤ (2*t)*(4*(C*C)) by
    have p := OrderedRing.mul_nonneg tn (OrderedRing.sq_nonneg (a:=C)); grind only)
  have sec := OrderedRing.mul_le_mul_of_nonneg_right cs (cNorm_nonneg (exp z-(1+z)))
  have se1 := OrderedRing.mul_le_mul_of_nonneg_left expq (Preorder.le_of_lt cp)
  have du := OrderedRing.mul_le_mul_of_nonneg_right hi lo
  have di := OrderedRing.mul_le_mul_of_nonneg_left hi (Preorder.le_of_lt ip)
  have dn : D^2≤N⁻¹*N⁻¹ := by grind only
  have t2 := OrderedRing.sq_nonneg (a:=t)
  have k0 := OrderedRing.mul_nonneg (Preorder.le_of_lt cp) t2
  have se2 := OrderedRing.mul_le_mul_of_nonneg_left dn k0
  have cc := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤C by grind only) (Preorder.le_of_lt cp)
  have se3 := OrderedRing.mul_le_mul_of_nonneg_right cc (OrderedRing.mul_nonneg t2
    (OrderedRing.mul_nonneg (Preorder.le_of_lt ip) (Preorder.le_of_lt ip)))
  have ii : N⁻¹=Real.exp (-(Real.log N)) := by rw [Real.exp_neg,Real.exp_log np]
  have ep : C*C*(N⁻¹*N⁻¹)=N^(-(3/2 : Real)) := by
    dsimp only [C]; rw [ii,Real.rpow_of_pos np,←Real.exp_add,←Real.exp_add,←Real.exp_add]
    congr 1; grind only
  change cNorm A ≤ (9*t^2)*N^(-(3/2 : Real))
  rw [←ep]
  change t*u≤t*(N⁻¹*N⁻¹) at xu
  change cNorm A ≤ cNorm (exp w-1)*(t*u) + cNorm (exp w)*cNorm (exp z-(1+z)) at triangle
  change t*(N⁻¹-D)≤_ at xu
  dsimp only [u] at first g2 triangle
  grind only

private noncomputable def eulerCoefficient (k : Nat) : Real :=
  let N := ((k+1 : Nat) : Real)
  N⁻¹-(Real.log (N+1)-Real.log N)

private noncomputable def eulerMajorant (k : Nat) : Real :=
  ((k+1 : Nat) : Real)^(-(3/2 : Real))

private theorem euler_majorant_hasSum : ∃ B : Real, HasSum (fun k => ofReal (eulerMajorant k)) (ofReal B) := by
  obtain ⟨t,ht⟩ := summable_pSeries (σ:=(3/2 : Real)) (by grind only)
  have hc := ht.conj
  have real (v : Real) : conj (ofReal v)=ofReal v := by apply Complex.ext <;> simp only [conj,ofReal,AddCommGroup.neg_zero]
  simp only [real] at hc
  have eq := congrArg Complex.im (ht.unique hc)
  change t.im = -t.im at eq
  have rep : t = ofReal t.re := Complex.ext rfl (by change t.im=0; grind only)
  refine ⟨t.re,?_⟩
  simpa only [←rep,eulerMajorant,Semiring.natCast_succ] using ht

private theorem euler_coefficient_hasSum : HasSum (fun k => ofReal (eulerCoefficient k)) (ofReal eulerMascheroni) := by
  obtain ⟨B,hb⟩ := euler_majorant_hasSum
  have bounds (n : Nat) : cNorm (ofReal (eulerCoefficient n)) ≤ eulerMajorant n := by
    let N := ((n+1 : Nat) : Real)
    have N1 : 1≤N := by dsimp only [N]; rw [Semiring.natCast_succ]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=n); grind only
    have np : 0<N := by grind only
    obtain ⟨_,_,nn,le⟩ := euler_log_gap n
    rw [cNorm_ofReal_nonneg (show 0≤eulerCoefficient n from nn)]
    apply IsPreorder.le_trans _ _ _ le
    have ii : N⁻¹=Real.exp (-Real.log N) := by rw [Real.exp_neg,Real.exp_log np]
    change N⁻¹*N⁻¹ ≤ N^(-(3/2 : Real))
    have re : N⁻¹*N⁻¹=N^(-(2:Real)) := by rw [ii,←Real.exp_add,Real.rpow_of_pos np]; congr 1; grind only
    rw [re]; apply Real.rpow_mono_exponent N1; grind only
  obtain ⟨v,hv⟩ := summable_of_norm_le bounds ⟨_,hb⟩
  have real (v : Real) : conj (ofReal v)=ofReal v := by apply Complex.ext <;> simp only [conj,ofReal,AddCommGroup.neg_zero]
  have hc := hv.conj
  simp only [real] at hc
  have eq := congrArg Complex.im (hv.unique hc)
  change v.im = -v.im at eq
  have coef (k : Nat) : ofReal (eulerCoefficient k)=ofReal (((k+1 : Nat) : Real)⁻¹ -
      Real.log (((k+2 : Nat) : Real)/((k+1 : Nat) : Real))) := by
    have pos (n : Nat) : 0<((n+1 : Nat) : Real) := by rw [Semiring.natCast_succ]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=n); grind only
    rw [Real.log_div (pos (k+1)) (pos k),eulerCoefficient,Semiring.natCast_succ (k+1)]
  have val : v.re=eulerMascheroni := by unfold eulerMascheroni; rw [←funext coef,hv.tsum_eq]
  have rep : v=ofReal eulerMascheroni := Complex.ext val (by change v.im=0; grind only)
  rwa [←rep]

private theorem euler_remainder_bound {h : Complex} (small : cNorm h≤1/4) :
    Summable (fun n => eulerProgressionTerm 1 1 n h) ∧
    ∀ {B : Real}, HasSum (fun n => ofReal (eulerMajorant n)) (ofReal B) →
      cNorm (tsum (fun n => eulerProgressionTerm 1 1 n h) - h*ofReal eulerMascheroni) ≤ (9*(cNorm h)^2)*B := by
  let E := fun n => eulerProgressionTerm 1 1 n h
  let V := fun n => ofReal (eulerCoefficient n)
  let C := 9*(cNorm h)^2
  have lim := euler_coefficient_hasSum.mul_left h
  have point (k : Nat) : cNorm (E k-h*V k)≤C*eulerMajorant k := by
    let N := ((k+1 : Nat) : Real)
    have N1 : 1≤N := by dsimp only [N]; rw [Semiring.natCast_succ]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=k); grind only
    obtain ⟨lo,hi,_,gap⟩ := euler_log_gap k
    dsimp only [E,V,eulerCoefficient,eulerMajorant,C]
    rw [euler_term_expansion]
    exact euler_error_factor_bound N1 lo hi gap small
  have major {B : Real} (b : HasSum (fun n => ofReal (eulerMajorant n)) (ofReal B)) :
      HasSum (fun n => ofReal (C*eulerMajorant n)) (ofReal (C*B)) := by
    simpa only [ofReal_mul] using b.mul_left (ofReal C)
  obtain ⟨B,hb⟩ := euler_majorant_hasSum
  obtain ⟨v,hv⟩ := summable_of_norm_le point ⟨_,major hb⟩
  have sum := hv.add lim
  have eq (n : Nat) : (E n-h*V n) + h*V n=E n := by grind only
  change HasSum (fun n => (E n-h*V n)+h*V n) _ at sum
  rw [funext eq] at sum
  refine ⟨⟨_,sum⟩,fun {B} hB => ?_⟩
  change cNorm (tsum E-h*ofReal eulerMascheroni)≤C*B
  rw [sum.tsum_eq,show v+h*ofReal eulerMascheroni-h*ofReal eulerMascheroni=v by grind only]
  exact hv.norm_le_of_majorant (major hB) point

private theorem seqLimit_cpow_neg {h : Complex} (hp : 0<h.re) :
    SeqLimit (fun n : Nat => cpow ((n+1 : Nat) : Real) (-h)) 0 := by
  intro ε he
  let A := (1-Real.log ε)/h.re
  obtain ⟨N,large⟩ := Real.exists_nat_gt (Real.exp A)
  refine ⟨N,fun n hn => ?_⟩
  have nl : (N : Real) ≤ (n : Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr hn)
  have np : 0 < (n:Real)+1 := by have := OrderedRing.natCast_nonneg (R:=Real) (a:=n); grind only
  change Real.exp A<(N:Real) at large
  have gap : Real.exp A < (n:Real)+1 := by grind only
  have lt := Real.log_strictMono (Real.exp_pos A) gap
  rw [Real.log_exp] at lt
  have prod := OrderedRing.mul_lt_mul_of_pos_right lt hp
  have cancel : A*h.re=1-Real.log ε := Field.div_mul_cancel (Preorder.ne_of_gt hp)
  rw [cancel] at prod
  rw [show cpow ((n+1 : Nat) : Real) (-h) - 0 = cpow ((n+1 : Nat) : Real) (-h) by grind only,
    Semiring.natCast_succ,cNorm_cpow np,neg_re,Real.rpow_of_pos np,←Real.exp_log he]
  apply Real.exp_strictMono
  grind only

private theorem euler_sum_on_right {h : Complex} (hp : 0<h.re) (sm : cNorm h≤1/4) :
    1 + tsum (fun n => eulerProgressionTerm 1 1 n h) = h*dirichletL (1 : DirichletChar 1) (1+h) := by
  have hs : 1<(1+h).re := by rw [add_re,one_re]; grind only
  let D := dirichletTerm (fun n => (1 : DirichletChar 1) (n:Int)) (1+h)
  have ds := LSeriesHasSum.of_abs (absolute_dirichletSeries (fun n _ => DirichletChar.norm_le_one (by decide : 0<1) (1 : DirichletChar 1) (n:Int)) hs)
  have hsD : HasSum D (dirichletL (1 : DirichletChar 1) (1+h)) := by rwa [dirichletL_eq_dirichletSeries _ hs]
  let E := fun n => eulerProgressionTerm 1 1 n h
  have hd := (hsD.mul_left h).seqLimit
  have he := (hasSum_tsum_of_summable (euler_remainder_bound sm).1).seqLimit
  have difference := he.sub hd
  have constLimit : SeqLimit (fun _ : Nat => (1 : Complex)) 1 := by
    intro ε pe; exact ⟨0,fun _ _ => by rw [show (1:Complex)-1=0 by grind only,cNorm_zero]; exact pe⟩
  have last := (seqLimit_cpow_neg hp).sub constLimit
  have seq (n : Nat) : sumOver E (List.range n) - sumOver (fun k => h*D k) (List.range n) = cpow ((n+1 : Nat):Real) (-h) - 1 := by
    induction n with
    | zero => change (0:Complex)-0=cpow 1 (-h)-1; rw [cpow,Real.log_one,show ofReal 0=0 from rfl,Semiring.mul_zero,exp_zero]; grind only
    | succ n ih =>
      have next : sumOver E (List.range (n+1))=sumOver E (List.range n)+E n := by rw [List.range_succ]; simp only [sumOver,listSum_append,listSum,Semiring.add_zero]
      have step : sumOver (fun k => h*D k) (List.range (n+1))=sumOver (fun k => h*D k) (List.range n)+h*D n := by rw [List.range_succ]; simp only [sumOver,listSum_append,listSum,Semiring.add_zero]
      have coeff : (1 : DirichletChar 1) ((n+1 : Nat) : Int)=1 := by change (if (n+1).Coprime 1 then (1:Complex) else 0)=1; exact ite_eq_left (Nat.coprime_one_right _)
      have form : E n = h*D n + (cpow ((n+1+1 : Nat) : Real) (-h)-cpow ((n+1 : Nat) : Real) (-h)) := by
        dsimp only [E,D,eulerProgressionTerm,dirichletTerm]
        rw [Nat.one_mul,Nat.add_comm 1 n,Semiring.natCast_one,show ofReal 1=1 from rfl,Semiring.mul_one,coeff,
          Semiring.one_mul,Semiring.natCast_succ (n+1)]
      rw [next,step,form]
      grind only
  change SeqLimit (fun n => sumOver E (List.range n)-sumOver (fun k => h*D k) (List.range n)) _ at difference
  rw [funext seq] at difference
  have eq := difference.unique last
  change tsum E-h*dirichletL (1 : DirichletChar 1) (1+h)=0-1 at eq
  change 1+tsum E=_
  grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

private theorem backwardDifference_linear_succ (n k : Nat) :
    backwardDifference (fun k => ((k+1 : Nat) : Complex)) (n+2) k=0 := by
  induction n generalizing k with
  | zero =>
    change ((k+1 : Nat) : Complex)-((k+1+1 : Nat) : Complex)-
      (((k+1+1 : Nat) : Complex)-((k+1+1+1 : Nat) : Complex))=0
    simp only [Semiring.natCast_succ]; grind only
  | succ n ih =>
    change backwardDifference _ (n+2) k-backwardDifference _ (n+2) (k+1)=0
    rw [ih,ih,AddCommGroup.sub_self]

/-- Hasse's numerator at zero has just two nonzero differences, 1 and −1. -/
theorem progressionNumerator_zeta_zero : progressionNumerator 1 1 0=1+(-(1:Complex)/2) := by
  have h (k : Nat) : cpow ((1+1*k : Nat) : Real) (1-(0:Complex))=((k+1 : Nat) : Complex) := by
    have pos : 0<((k+1 : Nat) : Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (by omega))
    rw [show 1+1*k=k+1 by omega,cpow,show (1:Complex)-0=1 by grind only,Semiring.one_mul,exp_ofReal,Real.exp_log pos]
    rfl
  have sum := (HasSum.single 0 (1 : Complex)).add (HasSum.single 1 (-(1:Complex)/2))
  have term (n : Nat) : backwardDifference (fun k => ((k+1 : Nat) : Complex)) n 0 / ((n+1 : Nat) : Complex)=
      (if n=0 then 1 else 0) + (if n=1 then -(1:Complex)/2 else 0) := by
    cases n with
    | zero =>
      simp only [ite_true,ite_eq_right (by decide : (0:Nat)≠1)]
      change (1:Complex)/1=1+0
      grind only
    | succ n =>
      cases n with
      | zero =>
        change ((1:Complex)-2)/2=(if (1:Nat)=0 then 1 else 0)+(if (1:Nat)=1 then -(1:Complex)/2 else 0)
        simp only [ite_eq_right (by decide : (1:Nat)≠0),ite_true,AddCommMonoid.zero_add]
        grind only
      | succ n =>
        rw [backwardDifference_linear_succ,ite_eq_right (by omega),ite_eq_right (by omega)]
        grind only
  have H : progressionNumerator 1 1 0=1+(-(1:Complex)/2) := by
    unfold progressionNumerator
    rw [funext h, funext term]
    exact sum.tsum_eq
  exact H

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem entireZeta_euler_near {h : Complex} (hn : h≠0) (small : cNorm h≤1/4) :
    entireL (1 : DirichletChar 1) (1+h) = 1 + tsum (fun n => eulerProgressionTerm 1 1 n h) := by
  have sn : 1+h≠1 := by intro e; exact hn (by grind only)
  have diff : 1+h-1=h := by grind only
  rw [entireL_principal_eq sn,diff]
  by_cases hr : 1<(1+h).re
  · exact (euler_sum_on_right (by rw [add_re,one_re] at hr; grind only) small).symm
  have pos : 0<(1+h).re := by have v := (coordinates_le_cNorm h).1.1; rw [add_re,one_re]; grind only
  classical
  unfold dirichletL periodicDirichletL
  rw [ite_eq_right hr,ite_eq_right sn,diff]
  change h*((1*continuedNumerator 1 1 (1+h)+0)/1/h)=_
  rw [continuedNumerator,ite_eq_left pos,diff,cpow,Semiring.natCast_one,Real.log_one,show ofReal 0=0 from rfl,Semiring.mul_zero,exp_zero]
  have c := Field.mul_inv_cancel hn
  simp only [Semiring.one_mul,Semiring.add_zero,Field.div_eq_mul_inv,Field.inv_one,Semiring.mul_one]
  grind only

/-- Euler subtraction gives the derivative of the pole-removed zeta function at one.
Its value is the independently summed harmonic-logarithmic definition of Euler's constant. -/
theorem hasDerivAt_entireZeta_one : HasDerivAt (entireL (1 : DirichletChar 1)) (ofReal eulerMascheroni) 1 := by
  obtain ⟨B,big⟩ := euler_majorant_hasSum
  let C := 9*Real.abs B
  have cp : 0≤C := by dsimp only [C]; have := Real.abs_nonneg B; grind only
  intro ε he
  obtain ⟨δp,δb⟩ := scale_tolerance_choice cp he
  obtain ⟨d,dp,dδ,quarter⟩ := common_radius δp (show (0:Real)<1/4 by grind only)
  refine ⟨d,dp,fun h hn hd => ?_⟩
  have sm : cNorm h ≤ 1/4 := by grind only
  have pred := (euler_remainder_bound sm).2 big
  let v := tsum (fun n => eulerProgressionTerm 1 1 n h)
  let γ := ofReal eulerMascheroni
  let q := (v - h*γ)/h
  have qeq : q*h = v-h*γ := Field.div_mul_cancel hn
  have prod := congrArg cNorm qeq
  rw [cNorm_mul] at prod
  have hp : 0 < cNorm h := by have p := cNorm_nonneg h; have := (cNorm_eq_zero_iff h).mp; grind only
  have t2 := OrderedRing.sq_nonneg (a:=cNorm h)
  have bB := (Real.abs_le_iff B (Real.abs B)).mp (IsPreorder.le_refl _)
  have upper := OrderedRing.mul_le_mul_of_nonneg_left bB.2 (show 0≤9*(cNorm h)^2 by grind only)
  have dl := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt (Preorder.lt_of_lt_of_le hd dδ)) cp
  have limit : cNorm q ≤ cNorm h*C := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
    rw [prod]
    change cNorm (v-h*γ)≤9*(cNorm h)^2*B at pred
    dsimp only [C]; grind only
  rw [entireZeta_euler_near hn sm,entireL_one_one,show 1+v-1=v by grind only]
  have c := Field.mul_inv_cancel hn
  have eq : v/h-γ=q := by dsimp only [q]; simp only [Field.div_eq_mul_inv]; grind only
  change cNorm (v/h-γ)<ε
  rw [eq]; grind only

theorem re_logDerivMean_one (d : Nat) : (logDerivMean d 1 1).re = -1-chowlaSelbergConst d := by
  have value : logDeriv (entireL (1 : DirichletChar 1)) 1 = ofReal eulerMascheroni := by
    rw [logDeriv,hasDerivAt_entireZeta_one.deriv_eq,entireL_one_one,Field.div_eq_mul_inv,Field.inv_one,Semiring.mul_one]
  rw [logDerivMean_one,value,chowlaSelbergConst,sub_re,sub_re,ofReal_re,one_re]
  grind only

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Operators

/-- Removing all multiples of p multiplies the Dirichlet series by its local
Euler factor whenever the coefficients transform multiplicatively by p. -/
theorem LSeriesHasSum.sievePrime {a : Nat → Complex} {s L c : Complex} {p : Nat} (hp : 0<p)
    (H : LSeriesHasSum a s L) (mult : ∀ n, 0<n → a (p*n) = c * a n) :
    LSeriesHasSum (fun n => if p ∣ n then 0 else a n) s ((1-c*cpow (p : Real) (-s))*L) := by
  let e (i : Nat) := p*(i+1)-1
  let f (j : Nat) := if p ∣ j+1 then [(j+1)/p-1] else []
  have pre (i j : Nat) : i ∈ f j ↔ e i=j := by
    have hpos := Nat.mul_pos hp (Nat.succ_pos i)
    dsimp only [f,e]
    by_cases dvd : p ∣ j+1
    · rw [ite_eq_left dvd,List.mem_singleton]
      have divpos := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos j) dvd) hp
      have rem := Nat.mul_div_cancel' dvd
      constructor
      · rintro rfl; rw [Nat.sub_add_cancel divpos,rem]; omega
      · intro h
        have hpq : p*(i+1)=j+1 := by rw [← h, Nat.sub_add_cancel hpos]
        have val : (j+1)/p=i+1 := by rw [←hpq,Nat.mul_div_cancel_left _ hp]
        omega
    · rw [ite_eq_right dvd]; simp only [List.not_mem_nil, false_iff]
      intro eq; apply dvd; exact ⟨i+1,by rw [← eq,Nat.sub_add_cancel hpos]⟩
  let factor := c*cpow (p : Real) (-s)
  have total := ((show HasSum _ L from H).mul_left (-factor)).finite_fibers e f
    (by intro j; dsimp only [f]; split <;> simp) pre
  have both := (show HasSum _ L from H).add total
  have term (j : Nat) : dirichletTerm a s j +
      sumOver (fun i => -factor * dirichletTerm a s i) (f j) =
      dirichletTerm (fun n => if p ∣ n then 0 else a n) s j := by
    by_cases dvd : p ∣ j+1
    · have qp := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos j) dvd) hp
      have eq := Nat.mul_div_cancel' dvd
      have pow : cpow ((j+1 : Nat) : Real) (-s) =
          cpow (p : Real) (-s)*cpow (((j+1)/p : Nat) : Real) (-s) := by
        have prod := congrArg (fun n : Nat => cpow (n : Real) (-s)) eq
        simp only [Semiring.natCast_mul] at prod
        exact prod.symm.trans (cpow_mul_base ((Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hp))
          ((Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr qp)) _)
      have m := mult _ qp
      rw [eq] at m
      simp only [f,ite_eq_left dvd,sumOver,listSum,Semiring.add_zero,dirichletTerm,Nat.sub_add_cancel qp,
        Semiring.zero_mul,pow,m,factor]
      grind only
    · simp only [f,ite_eq_right dvd,sumOver,listSum,Semiring.add_zero,dirichletTerm]
  rw [funext term] at both
  exact (show L + -factor*L = (1-c*cpow (p : Real) (-s))*L by dsimp only [factor]; grind only) ▸ both

private noncomputable def siftedChar {N : Nat} (χ : DirichletChar N) (ps : List Nat) (n : Nat) : Complex := by
  classical exact if ∀ p ∈ ps, ¬p ∣ n then χ (n : Int) else 0

theorem LSeriesHasSum.sievePrimes {N : Nat} (χ : DirichletChar N) {s L}
    (H : LSeriesHasSum (fun n => χ (n : Int)) s L) (ps : List Nat) (nd : ps.Nodup)
    (primes : ∀ p ∈ ps, Near.IsPrime p) :
    LSeriesHasSum (siftedChar χ ps) s ((ps.map (fun p => eulerFactor χ p s)).prod*L) := by
  classical
  induction ps with
  | nil =>
    have eq : siftedChar χ [] = fun n : Nat => χ (n : Int) := funext (fun n => by simp [siftedChar])
    simpa only [eq,List.map_nil,List.prod_nil,Semiring.one_mul] using H
  | cons p ps ih =>
    have rest := ih (List.nodup_cons.mp nd).2 (fun q hq => primes _ (List.mem_cons_of_mem _ hq))
    have prime := primes p (by simp)
    have mult (n : Nat) (_ : 0<n) : siftedChar χ ps (p*n) = χ (p : Int)*siftedChar χ ps n := by
      have test : (∀ q ∈ ps, ¬q ∣ p*n) ↔ (∀ q ∈ ps, ¬q ∣ n) := by
        constructor
        · intro h q hq dvd; exact h q hq (Nat.dvd_mul_left_of_dvd dvd _)
        · intro h q hq dvd
          have pq := primes q (List.mem_cons_of_mem _ hq)
          rcases Near.prime_dvd_mul pq dvd with qp | qn
          · rcases prime.2 q qp with eq | eq
            · have := pq.1; omega
            · exact (List.nodup_cons.mp nd).1 (eq ▸ hq)
          · exact h q hq qn
      unfold siftedChar
      rw [Int.natCast_mul,χ.map_mul]
      by_cases h : ∀ q ∈ ps, ¬q ∣ n
      · rw [ite_eq_left h,ite_eq_left (test.mpr h)]
      · rw [ite_eq_right h,ite_eq_right (mt test.mp h),Semiring.mul_zero]
    have step := rest.sievePrime (Nat.lt_trans (by decide) prime.1) mult
    have same (n : Nat) : (if p ∣ n then 0 else siftedChar χ ps n) = siftedChar χ (p::ps) n := by
      unfold siftedChar
      simp only [List.forall_mem_cons]; by_cases d : p ∣ n <;> simp [d]
    rw [funext same] at step
    change LSeriesHasSum _ _ ((eulerFactor χ p s*(ps.map (fun q => eulerFactor χ q s)).prod)*L)
    rw [Semiring.mul_assoc]
    exact step

/-- Imprimitive level change in the half-plane of absolute convergence. -/
theorem LFunction_changeLevel_of_one_lt_re {N M : Nat} (hN : 0<N) (hM : 0<M)
    (incl : N ∣ M) (χ : DirichletChar N) {s : Complex} (right : 1<s.re) :
    dirichletL (χ.changeLevel incl) s = levelEulerProduct χ M s * dirichletL χ s := by
  classical
  let ps := (primesBelow (M+1)).filter (fun p => decide (p ∣ M))
  have mem (p : Nat) : p ∈ ps ↔ Near.IsPrime p ∧ p ∣ M := by
    simp only [ps,List.mem_filter,mem_primesBelow,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hM h.2),h.1⟩,h.2⟩⟩
  have sift (n : Nat) : (∀ p ∈ ps, ¬p ∣ n) ↔ n.Coprime M := by
    constructor
    · intro h
      change n.gcd M=1
      have pos := Nat.gcd_pos_of_pos_right n hM
      by_cases one : n.gcd M=1
      · exact one
      · obtain ⟨p,prime,dvd⟩ := Near.exists_prime_dvd (show 2≤n.gcd M by omega)
        exact False.elim (h p ((mem p).mpr ⟨prime,Nat.dvd_trans dvd (Nat.gcd_dvd_right _ _)⟩)
          (Nat.dvd_trans dvd (Nat.gcd_dvd_left _ _)))
    · intro cop p hp dvd
      have ⟨prime,div⟩ := (mem p).mp hp
      exact Nat.not_coprime_of_dvd_of_dvd prime.1 dvd div cop
  have sum := LSeriesHasSum.of_abs (absolute_dirichletSeries (C := 1) (fun n _ => χ.norm_le_one hN n) right)
  have all := sum.sievePrimes χ ps (List.Pairwise.filter _ (primesBelow_nodup _)) (fun p hp => ((mem p).mp hp).1)
  have coeff (n : Nat) : siftedChar χ ps n = (χ.changeLevel incl) (n : Int) := by
    unfold siftedChar
    rw [DirichletChar.changeLevel_apply]
    change _ = (if n.Coprime M then χ (n : Int) else 0)
    by_cases c : n.Coprime M
    · rw [ite_eq_left c, ite_eq_left ((sift n).mpr c)]
    · rw [ite_eq_right c, ite_eq_right (mt (sift n).mp c)]
  rw [funext coeff] at all
  rw [dirichletL_eq_dirichletSeries _ right, dirichletL_eq_dirichletSeries _ right]
  exact (show HasSum _ _ from all).tsum_eq
end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

/-- Discrete product rule for multiplication by the coordinate k+1. -/
private theorem difference_mul_linear (f : Nat → Complex) (n k : Nat) :
    backwardDifference (fun j => ((j+1 : Nat) : Complex)*f j) (n+1) k =
      ((k+1 : Nat) : Complex)*backwardDifference f (n+1) k -
        ((n+1 : Nat) : Complex)*backwardDifference f n (k+1) := by
  induction n generalizing k with
  | zero =>
    change ((k+1 : Nat) : Complex)*f k-((k+1+1 : Nat) : Complex)*f (k+1) =
      ((k+1 : Nat) : Complex)*(f k-f (k+1)) - 1*f (k+1)
    rw [Semiring.natCast_succ (k+1)]
    grind only
  | succ n ih =>
    rw [backwardDifference,ih,ih]
    simp only [backwardDifference,Semiring.natCast_succ]
    grind only

/-- The finite differences of the monomial (k+1)^m. -/
private noncomputable def powerDifference (m n k : Nat) : Complex :=
  backwardDifference (fun j => ((j+1 : Nat) : Complex)^m) n k

private theorem powerDifference_step (m n k : Nat) :
    powerDifference (m+1) (n+1) k =
      ((k+1+(n+1) : Nat) : Complex)*powerDifference m (n+1) k -
        ((n+1 : Nat) : Complex)*powerDifference m n k := by
  unfold powerDifference
  let f := fun j : Nat => ((j+1 : Nat) : Complex)^m
  have expr : (fun j : Nat => ((j+1 : Nat) : Complex)^(m+1))=fun j => ((j+1 : Nat) : Complex)*f j := by
    funext j; rw [Semiring.pow_succ,CommSemiring.mul_comm]
  rw [expr,difference_mul_linear]
  change ((k+1 : Nat) : Complex)*backwardDifference f (n+1) k -
      ((n+1 : Nat) : Complex)*backwardDifference f n (k+1) = _
  change _ = ((k+1+(n+1) : Nat) : Complex)*backwardDifference f (n+1) k -
      ((n+1 : Nat) : Complex)*backwardDifference f n k
  rw [backwardDifference,Semiring.natCast_add]
  grind only

private theorem powerDifference_truncate {m n : Nat} (gt : m<n) (k : Nat) :
    powerDifference m n k=0 := by
  induction m generalizing n k with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      induction n generalizing k with
      | zero =>
        change ((k+1 : Nat):Complex)^0-((k+1+1 : Nat) : Complex)^0=0
        simp only [Semiring.pow_zero,AddCommGroup.sub_self]
      | succ n ih =>
        change powerDifference 0 (n+1) k-powerDifference 0 (n+1) (k+1)=0
        rw [ih k (by omega),ih (k+1) (by omega),AddCommGroup.sub_self]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [powerDifference_step,ih (by omega),ih (by omega)]
      grind only

/-- A polynomial's finite differences give identical unrestricted and prefix sums. -/
private theorem hasSum_prefix {u : Nat → Complex} (N : Nat) (zero : ∀ n, N≤n → u n=0) :
    HasSum u (prefixSum u N) := by
  induction N generalizing u with
  | zero =>
    rw [show u=fun _ => 0 from funext (fun n => zero n (by omega))]
    exact hasSum_zero
  | succ N ih =>
    let v := fun k => if k=N then 0 else u k
    have cut : ∀ k, N≤k → v k=0 := by
      intro k hk; dsimp [v]; split <;> first | rfl | exact zero _ (by omega)
    have eq : (fun k => v k+(if k=N then u N else 0))=u := by
      funext k; dsimp [v]; split <;> simp_all [AddCommMonoid.zero_add,Semiring.add_zero]
    have pref : prefixSum v N=prefixSum u N := prefixSum_congr fun k hk => by
      dsimp [v]; rw [ite_eq_right (by omega)]
    have h := (ih cut).add (HasSum.single N (u N))
    rwa [eq,pref] at h

/-- The integer beta moments p!q!/(p+q+1)! of the Bernstein weights. -/
private noncomputable def betaMoment (p q : Nat) : Complex :=
  (fact p : Complex)*(fact q : Complex)/(fact (p+q+1) : Complex)

private theorem betaMoment_parts (p q : Nat) :
    (betaMoment p q-betaMoment (p+1) q=betaMoment p (q+1)) ∧
    (((p+1:Nat):Complex)*betaMoment p (q+1)=((q+1:Nat):Complex)*betaMoment (p+1) q) := by
  have h : (fact (p+q+1) : Complex)≠0 := factCast_ne_zero _
  have hn : ((p+q+1+1 : Nat) : Complex)≠0 := by
    have pos : 0<((p+q+1+1:Nat):Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (by omega))
    intro e; have := congrArg Complex.re e; change ((p+q+1+1:Nat):Real)=0 at this; grind only
  have next : (fact (p+q+1+1):Complex)=((p+q+1+1:Nat):Complex)*(fact (p+q+1):Complex) := by
    rw [fact,Semiring.natCast_mul]
  have hi := Field.mul_inv_cancel hn
  unfold betaMoment
  rw [show p+1+q+1=p+q+1+1 by omega,show p+(q+1)+1=p+q+1+1 by omega,next]
  rw [show fact (p+1)=(p+1)*fact p from rfl,show fact (q+1)=(q+1)*fact q from rfl]
  simp only [Semiring.natCast_mul,Field.div_eq_mul_inv,Field.inv_mul,
    Semiring.natCast_succ,Semiring.natCast_add] at *
  constructor <;> grind only

/-- The beta moments of the Eulerian polynomial formed from the Hasse differences. -/
private noncomputable def hasseMoment (m p q : Nat) : Complex :=
  prefixSum (fun n => powerDifference m n 0*betaMoment (p+n) q) (m+1)

/-- Summation by parts for the Eulerian coefficient recurrence. -/
private theorem moment_summation (a b w : Nat → Complex) (zero : b 0=a 0)
    (step : ∀ n, b (n+1)=((n+2 : Nat) : Complex)*a (n+1)-((n+1 : Nat) : Complex)*a n) (N : Nat) :
    prefixSum (fun n => b n*w n) (N+1) =
      prefixSum (fun n => ((n+1 : Nat) : Complex)*a n*(w n-w (n+1))) N+
      ((N+1 : Nat) : Complex)*a N*w N := by
  induction N with
  | zero => change 0+b 0*w 0=0+1*a 0*w 0; rw [zero,Semiring.one_mul]
  | succ N ih =>
    change prefixSum (fun n => b n*w n) (N+1)+b (N+1)*w (N+1) =
      (prefixSum _ N+((N+1 : Nat) : Complex)*a N*(w N-w (N+1)))+((N+2 : Nat) : Complex)*a (N+1)*w (N+1)
    rw [ih,step]; grind only

private theorem hasseMoment_step (m p q : Nat) :
    hasseMoment (m+1) p q=((q+1:Nat):Complex)*hasseMoment m (p+1) q -
      (p:Complex)*hasseMoment m p (q+1) := by
  let a := fun n => powerDifference m n 0
  let b := fun n => powerDifference (m+1) n 0
  let w := fun n => betaMoment (p+n) q
  have at0 : b 0=a 0 := by change (1:Complex)^(m+1)=1^m; rw [Semiring.one_pow,Semiring.one_pow]
  have step (n : Nat) : b (n+1)=((n+2:Nat):Complex)*a (n+1)-((n+1:Nat):Complex)*a n := by
    simpa only [Nat.zero_add,show 1+(n+1)=n+2 by omega] using powerDifference_step m n 0
  have sum := moment_summation a b w at0 step (m+1)
  have an : a (m+1)=0 := powerDifference_truncate (by omega) _
  rw [an,Semiring.mul_zero,Semiring.zero_mul,Semiring.add_zero] at sum
  unfold hasseMoment
  change prefixSum (fun n => b n*w n) (m+1+1)=_
  rw [sum, Ring.sub_eq_add_neg, ←Ring.neg_mul, ←prefixSum_mul_left,←prefixSum_mul_left,
    ←prefixSum_add_fn]
  apply prefixSum_congr
  intro n _
  dsimp only [w,a]
  have ⟨sub,rec⟩ := betaMoment_parts (p+n) q
  rw [show p+1+n=p+n+1 by omega]
  rw [show p+(n+1)=p+n+1 by omega,sub]
  simp only [Semiring.natCast_succ,Semiring.natCast_add] at rec ⊢
  grind only

private theorem hasseMoment_one (p q : Nat) : hasseMoment 1 p q=betaMoment p (q+1) := by
  change (0+(1:Complex)^1*betaMoment (p+0) q)+
    ((1:Complex)^1-2^1)*betaMoment (p+1) q=_
  rw [Semiring.one_pow,Semiring.pow_one,Nat.add_zero,Semiring.one_mul,AddCommMonoid.zero_add]
  have := (betaMoment_parts p q).1
  grind only

private theorem hasseMoment_reflect (m p q : Nat) :
    hasseMoment (m+1) (p+1) q = (-1 : Complex)^m*hasseMoment (m+1) (q+1) p := by
  have betaMoment_symm (p q : Nat) : betaMoment p q=betaMoment q p := by
    unfold betaMoment; rw [Nat.add_comm p q,CommSemiring.mul_comm]
  induction m generalizing p q with
  | zero => rw [Semiring.pow_zero,Semiring.one_mul,hasseMoment_one,hasseMoment_one,betaMoment_symm]
  | succ m ih =>
    rw [hasseMoment_step,hasseMoment_step (m+1) (q+1) p,ih (p+1) q,ih p (q+1),Semiring.pow_succ]
    grind only

private theorem hasseMoment_odd (k : Nat) : hasseMoment (2*(k+1)+1) 0 0=0 := by
  rw [hasseMoment_step]
  have h := hasseMoment_reflect (2*k+1) 0 0
  have negative : (-1:Complex)^(2*k+1)= -1 := by
    have even (j : Nat) : (-1:Complex)^(2*j)=1 := by
      induction j with
      | zero => exact Semiring.pow_zero _
      | succ j ih =>
        rw [show 2*(j+1)=2*j+1+1 by omega,Semiring.pow_succ,Semiring.pow_succ,ih]
        grind only
    rw [Semiring.pow_succ,even,Semiring.one_mul]
  rw [negative,show 2*k+1+1=2*(k+1) by omega] at h
  change 1*hasseMoment (2*(k+1)) 1 0 - 0*hasseMoment (2*(k+1)) 0 1=0
  grind only

private theorem betaMoment_zero (n : Nat) : betaMoment n 0=(1 : Complex)/((n+1 : Nat) : Complex) := by
  have hinv := Field.mul_inv_cancel (factCast_ne_zero n)
  unfold betaMoment
  rw [Nat.add_zero,show fact 0=1 from rfl,show fact (n+1)=(n+1)*fact n from rfl,
    Semiring.natCast_one,Semiring.natCast_mul,Semiring.mul_one,Field.div_eq_mul_inv,Field.div_eq_mul_inv,
    Field.inv_mul]
  grind only

private theorem cpow_nat_positive {x : Real} (hx : 0<x) (n : Nat) :
    cpow x (n : Complex)=(ofReal x)^n := by
  induction n with
  | zero => rw [Semiring.natCast_zero,cpow,Semiring.zero_mul,Complex.exp_zero,Semiring.pow_zero]
  | succ n ih =>
    rw [Semiring.natCast_succ,cpow_add,ih,cpow,Semiring.one_mul,exp_ofReal,Real.exp_log hx,Semiring.pow_succ]

/-- The Hasse numerator on an integer exponent reduces to a finite beta moment. -/
private theorem progressionNumerator_nat (s : Complex) (m : Nat) (exponent : 1-s=(m : Complex)) :
    progressionNumerator 1 1 s=hasseMoment m 0 0 := by
  let h := fun n => powerDifference m n 0 / ((n+1 : Nat) : Complex)
  have zero {n : Nat} (hn : m+1≤n) : h n=0 := by
    dsimp [h]; rw [powerDifference_truncate (by omega)]; grind only
  have sum := hasSum_prefix (u:=h) (m+1) (fun _ hn => zero hn)
  have term (k : Nat) : cpow ((1+1*k : Nat) : Real) (1-s)= ((k+1 : Nat) : Complex)^m := by
    have pos : 0<((k+1 : Nat) : Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (by omega))
    rw [show 1+1*k=k+1 by omega,exponent,cpow_nat_positive pos]
    rfl
  unfold progressionNumerator
  rw [funext term]
  change tsum h=hasseMoment m 0 0
  rw [sum.tsum_eq]
  apply prefixSum_congr
  intro n _
  dsimp only [h]
  rw [Nat.zero_add,betaMoment_zero]
  grind only [Field.div_eq_mul_inv]

/-- Hasse's finite differences vanish at the negative even zeta arguments. -/
theorem progressionNumerator_zeta_neg_even (k : Nat) : progressionNumerator 1 1 (-2*((k:Complex)+1))=0 := by
  let s := -2*((k:Complex)+1)
  have exponent : 1-s=((2*(k+1)+1 : Nat) : Complex) := by
    dsimp [s]; simp only [Semiring.natCast_succ,Semiring.natCast_mul]; grind only
  exact (progressionNumerator_nat s _ exponent).trans (hasseMoment_odd k)

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private def avoidsFactors (ps : List Nat) (n : Nat) : Prop := ∀ p ∈ ps, ¬p∣n

private noncomputable def siftCount (ps : List Nat) (n : Nat) : Complex := by
  classical exact listSum (fun k => if avoidsFactors ps k then 1 else 0) (List.range n)

private theorem filter_multiples_range (p m : Nat) (hp : 0<p) :
    ((List.range (p*m)).filter (fun k => decide (p∣k))).Perm ((List.range m).map (p*·)) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
    (List.nodup_range.map _ (fun _ _ ne eq => ne (Nat.eq_of_mul_eq_mul_left hp eq)))).mpr
  intro k
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨hi,⟨j,rfl⟩⟩
    exact ⟨j,(Nat.mul_lt_mul_left hp).mp hi,rfl⟩
  · rintro ⟨j,lt,rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hp).mpr lt,⟨j,rfl⟩⟩

private theorem siftCount_cons {p m : Nat} {ps : List Nat} (pr : Near.IsPrime p) (fresh : p∉ps)
    (primes : ∀ q∈ps, Near.IsPrime q) :
    siftCount (p::ps) (p*m) = siftCount ps (p*m)-siftCount ps m := by
  classical
  let f := fun k : Nat => if avoidsFactors ps k then (1:Complex) else 0
  have lift (k : Nat) : avoidsFactors ps (p*k) ↔ avoidsFactors ps k := by
    constructor
    · intro h q mem qr
      exact h q mem (Nat.dvd_trans qr (Nat.dvd_mul_left k p))
    · intro h q mem qp
      rcases Near.prime_dvd_mul (primes q mem) qp with d | d
      · rcases pr.2 q d with one|equal
        · have := (primes q mem).1; omega
        · exact fresh (equal ▸ mem)
      · exact h q mem d
  have dropped : listSum (fun k => if p∣k then f k else 0) (List.range (p*m)) = siftCount ps m := by
    have masked := listSum_filter f (fun k => decide (p∣k)) (List.range (p*m))
    simp only [decide_eq_true_eq] at masked
    rw [←masked,listSum_perm f (filter_multiples_range p m (by have := pr.1; omega)),listSum_map]
    apply listSum_congr_on
    intro k _
    simp only [f,lift]
  have each (k : Nat) : (if avoidsFactors (p::ps) k then 1 else 0) + (if p∣k then f k else 0) = f k := by
    have cons : avoidsFactors (p::ps) k ↔ ¬p∣k ∧ avoidsFactors ps k := by simp [avoidsFactors]
    by_cases d : p∣k <;> by_cases a : avoidsFactors ps k <;> simp only [cons,d,a,f,not_true_eq_false,
      not_false_eq_true,true_and,false_and,ite_true,ite_false,Semiring.add_zero,AddCommMonoid.zero_add]
  have e := listSum_add (fun k : Nat => if avoidsFactors (p::ps) k then (1:Complex) else 0)
    (fun k => if p∣k then f k else 0) (List.range (p*m))
  rw [funext each,dropped] at e
  change siftCount ps (p*m)=siftCount (p::ps) (p*m)+siftCount ps m at e
  grind only

private theorem siftCount_eq_product (ps : List Nat) (nd : ps.Nodup) (pr : ∀ p∈ps, Near.IsPrime p)
    (M : Nat) (dvd : ∀ p∈ps, p∣M) :
    siftCount ps M = (M:Complex)*((ps.map fun p : Nat => 1-1/(p:Complex)).prod) := by
  classical
  induction ps generalizing M with
  | nil =>
    unfold siftCount; simp only [avoidsFactors,List.not_mem_nil,false_implies,implies_true,ite_true,
      listSum_const,List.length_range,Semiring.mul_one,List.map_nil,List.prod_nil]
  | cons p ps ih =>
    have pp := pr p (List.mem_cons_self ..)
    have prime : ∀ q∈ps, Near.IsPrime q := fun q m => pr q (List.mem_cons_of_mem _ m)
    obtain ⟨m,rfl⟩ := dvd p (List.mem_cons_self ..)
    have tail : ∀ q∈ps, q∣p*m := fun q mem => dvd q (List.mem_cons_of_mem _ mem)
    have smaller : ∀ q∈ps, q∣m := by
      intro q mem
      apply (Near.prime_dvd_mul (prime q mem) (tail q mem)).resolve_left
      intro e
      rcases pp.2 q e with one|eq
      · have := (prime q mem).1; omega
      · exact (List.nodup_cons.mp nd).1 (eq ▸ mem)
    rw [siftCount_cons pp (List.nodup_cons.mp nd).1 prime,ih (List.nodup_cons.mp nd).2 prime _ tail,ih (List.nodup_cons.mp nd).2 prime _ smaller,
      List.map_cons,List.prod_cons,Semiring.natCast_mul]
    have nz : (p:Complex)≠0 := by
      intro eq; have h := congrArg Complex.re eq
      change (p:Real)=0 at h
      have hpos : 0<(p:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (by have := pp.1; omega))
      grind only
    have inv := Field.mul_inv_cancel nz
    rw [Field.div_eq_mul_inv]; grind only

/-- The principal residue is the product of the Euler factors 1−1/p over all
distinct prime divisors of the modulus. -/
theorem entireL_principal_one_eq_prod {M : Nat} (hM : 0<M) :
    entireL (1 : DirichletChar M) 1 =
      ((((primesBelow (M+1)).filter (fun p => decide (p∣M))).map
        (fun p : Nat => 1-1/(p:Complex))).prod) := by
  classical
  let ps := (primesBelow (M+1)).filter (fun p => decide (p∣M))
  have mem {p : Nat} : p∈ps ↔ Near.IsPrime p ∧ p∣M := by
    simp only [ps,List.mem_filter,mem_primesBelow,decide_eq_true_eq]
    exact ⟨fun x => ⟨x.1.2,x.2⟩,fun x => ⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hM x.2),x.1⟩,x.2⟩⟩
  have char (k : Nat) : avoidsFactors ps k ↔ k.Coprime M := by
    constructor
    · intro avoid
      by_cases eq : k.gcd M=1
      · exact eq
      have pos := Nat.gcd_pos_of_pos_right k hM
      obtain ⟨p,prime,h⟩ := Near.exists_prime_dvd (show 2≤k.gcd M by omega)
      exact False.elim (avoid p (mem.mpr ⟨prime,Nat.dvd_trans h (Nat.gcd_dvd_right k M)⟩)
        (Nat.dvd_trans h (Nat.gcd_dvd_left k M)))
    · intro cop p inc pk
      have d := Nat.dvd_gcd pk (mem.mp inc).2
      rw [show k.gcd M=1 from cop] at d
      have := Nat.le_of_dvd (by decide : 0<1) d
      have := (mem.mp inc).1.1
      omega
  have e := siftCount_eq_product ps ((primesBelow_nodup _).filter _) (fun _ h => (mem.mp h).1) M (fun _ h => (mem.mp h).2)
  have m := listSum_filter (fun _ : Nat => (1:Complex)) (fun k => decide (k.Coprime M)) (List.range M)
  simp only [decide_eq_true_eq,listSum_const,Semiring.mul_one] at m
  have rep : siftCount ps M = (totient M:Complex) := by unfold siftCount; simp only [char]; exact m.symm
  rw [rep] at e
  have nz : (M:Complex)≠0 := by
    intro e; have z := congrArg Complex.re e; change (M:Real)=0 at z
    have p : 0<(M:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hM)
    grind only
  rw [entireL_principal_one,e,Field.div_eq_mul_inv]
  have inv := Field.mul_inv_cancel nz
  dsimp only [ps] at *
  grind only

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- Normal convergence on a closed disc gives a power series for the sum on its interior. -/
theorem analyticAt_tsum_of_closed_disc {I : Type} {f : I → Complex → Complex} {z : Complex}
    {R : Real} (hr : 0<R) (an : ∀ i, AnalyticOn (f i) (fun w => cNorm (w-z)≤R))
    {C : I → Real} (major : Summable (fun i => ofReal (C i)))
    (bound : ∀ i w, cNorm (w-z)=R → cNorm (f i w)≤C i) :
    AnalyticAt (fun w => tsum (fun i => f i w)) z := by
  classical
  have atZ : cNorm (z-z)≤R := by rw [show z-z=0 by grind only,cNorm_zero]; grind only
  have rep (i : I) : ∃ a : Nat → Complex, HasPowerSeriesOnBall (f i) a z R := by
    obtain ⟨r,rp,a,localSeries⟩ := an i z atZ
    exact ⟨a,(show HasPowerSeriesOnBall (f i) a z r from ⟨rp,localSeries⟩).extend_to_analytic_disc hr
      (fun w hw => an i w (Preorder.le_of_lt hw))⟩
  let a := fun i => (rep i).choose
  have power (i : I) : HasPowerSeriesOnBall (f i) (a i) z R := (rep i).choose_spec
  have coef (i : I) (k : Nat) : cNorm (a i k)*R^k≤C i :=
    (power i).cauchyCoefficientClosed hr (an i) (bound i) k
  have positive (i : I) : 0≤C i := by have h := coef i 0; rw [Semiring.pow_zero,Semiring.mul_one] at h; exact IsPreorder.le_trans _ _ _ (cNorm_nonneg _) h
  obtain ⟨B,bs⟩ := major
  have scaled (k : Nat) : Summable (fun i => a i k) := by
    have pk := Real.pow_pos_of_pos hr k
    have inv := Field.mul_inv_cancel (Preorder.ne_of_gt pk)
    have sum := bs.mul_left (ofReal (R^k)⁻¹)
    apply summable_of_norm_le (b:=fun i => (R^k)⁻¹*C i)
    · intro i; apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pk).mp
      rw [show (R^k)⁻¹*C i*R^k=C i by grind only]
      exact coef i k
    · exact ⟨_,by simpa only [ofReal_mul] using sum⟩
  refine ⟨R,hr,fun k => tsum (fun i => a i k),fun w hw => ?_⟩
  let h := w-z
  let q := cNorm h/R
  have qp : 0≤q := by dsimp only [q]; rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg (cNorm_nonneg _) (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hr))
  have qr : q*R=cNorm h := Field.div_mul_cancel (Preorder.ne_of_gt hr)
  have q1 : q<1 := by apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hr).mp; rw [qr,Semiring.one_mul]; exact hw
  let g := fun k : Nat => ofReal (q^k)
  have qn (k : Nat) : 0≤q^k := by
    induction k with
    | zero => rw [Semiring.pow_zero]; grind only
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih qp
  have geo := hasSum_geometric (z:=ofReal q) (by rw [cNorm_ofReal_nonneg qp]; exact q1)
  have ge : HasSum g (1-ofReal q)⁻¹ := by simpa only [g,ofReal_pow] using geo
  have ag : Summable (fun k => ofReal (cNorm (g k))) := by
    simpa only [g,cNorm_ofReal_nonneg (qn _)] using (show Summable g from ⟨_,ge⟩)
  have absC : Summable (fun i => ofReal (cNorm (ofReal (C i)))) := by simpa only [cNorm_ofReal_nonneg (positive _)] using (show Summable _ from ⟨_,bs⟩)
  have maj := ge.product_family bs ag absC
  let F := fun p : Nat × I => h^p.1*a p.2 p.1
  have total : Summable (fun p => ofReal (cNorm (F p))) := by
    apply summable_of_norm_le (b:=fun p => q^p.1*C p.2)
    · rintro ⟨k,i⟩
      dsimp only [F]; rw [cNorm_ofReal_nonneg (cNorm_nonneg _),cNorm_mul,cNorm_pow,←qr,CommSemiring.mul_pow]
      have eq := OrderedRing.mul_le_mul_of_nonneg_left (coef i k) (qn k)
      grind only
    · exact ⟨_,by simpa only [ofReal_mul,g] using maj⟩
  obtain ⟨S,sum⟩ := summable_of_summable_norm total
  have columns := hasSum_prod_rows sum (summable_prod_row total)
  have linear (k : Nat) : tsum (fun i => F (k,i))=tsum (fun i => a i k)*h^k :=
    ((hasSum_tsum_of_summable (scaled k)).mul_left (h^k)).tsum_eq.trans (CommSemiring.mul_comm ..)
  change HasSum (fun k => tsum (fun i => F (k,i))) S at columns
  rw [funext linear] at columns
  have eq := (tsum_prod_fubini total).2
  have row (i : I) : tsum (fun k => F (k,i))=f i w := by
    have H := (power i).2 w hw
    exact (H.congrFun (fun k => CommSemiring.mul_comm ..)).tsum_eq
  change tsum (fun i => tsum (fun k => F (k,i))) = tsum F at eq
  rw [funext row,sum.tsum_eq] at eq
  change HasSum _ (tsum (fun i => f i w)); rw [eq]; exact columns

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem log_progression_gap {N m : Real} (np : 0<N) (mp : 0<m) :
    let D := Real.log (N+m)-Real.log N
    let q := m*N⁻¹
    0≤D ∧ D≤q ∧ q-D≤q^2 := by
  let D := Real.log (N+m)-Real.log N
  let q := m*N⁻¹
  have nq := Field.mul_inv_cancel (Preorder.ne_of_gt np)
  have ip := Field.IsOrdered.inv_pos_iff.mpr np
  have qp : 0<q := OrderedRing.mul_pos mp ip
  have p : 0<N+m := by grind only
  have ed : Real.exp D=1+q := by
    change Real.exp (Real.log (N+m)-Real.log N)=_
    rw [Ring.sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log np,Real.exp_log p]
    dsimp only [q]; grind only
  have ln := Real.log_mono_positive np (show N≤N+m by grind only)
  have d0 : 0≤D := by dsimp only [D]; grind only
  have e := Real.add_one_le_exp D
  rw [ed] at e
  have ne := Real.add_one_le_exp (-D)
  rw [Real.exp_neg,ed] at ne
  have inv := Field.inv_mul_cancel (show 1+q≠0 by grind only)
  have b := OrderedRing.mul_le_mul_of_nonneg_right ne (show 0≤1+q by grind only)
  have u := OrderedRing.mul_le_mul_of_nonneg_left (show D≤q by grind only) (Preorder.le_of_lt qp)
  change 0≤D ∧ D≤q ∧ q-D≤q^2
  grind only

private theorem progression_expansion {M a k : Nat} (ap : 0<a) (h : Complex) :
    let N := ((a+M*k : Nat) : Real)
    let D := Real.log (N+(M:Real))-Real.log N
    eulerProgressionTerm M a k h = cpow N (-h) *
      (h*ofReal ((M:Real)*N⁻¹)+(exp ((-h)*ofReal D)-1)) := by
  have cpow_neg_one {N : Real} (np : 0<N) : cpow N (-1) = ofReal N⁻¹ := by
    rw [cpow,show (-1:Complex)*ofReal (Real.log N)=ofReal (-Real.log N) by ton_prove,
      exp_ofReal,Real.exp_neg,Real.exp_log np]
  let N := ((a+M*k : Nat) : Real)
  let D := Real.log (N+(M:Real))-Real.log N
  have np : 0<N := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (Nat.add_pos_left ap _))
  have scale : cpow N (-(1+h))=cpow N (-h)*ofReal N⁻¹ := by
    rw [show -(1+h)=(-h)+(-1) by grind only,cpow_add,cpow_neg_one np]
  have jump : cpow (N+(M:Real)) (-h) = cpow N (-h)*exp ((-h)*ofReal D) := by
    rw [cpow,cpow,←exp_add]
    congr 1; dsimp only [D]; rw [ofReal_sub]; grind only
  change h*ofReal (M:Real)*cpow N (-(1+h))+(cpow (N+(M:Real)) (-h)-cpow N (-h))=_
  rw [scale,jump,ofReal_mul]; dsimp only [D,N]; grind only

private theorem progression_exp_bound {h : Complex} {N m H : Real} (np : 1≤N) (mp : 0<m) (hb : cNorm h≤H) :
    let q := m*N⁻¹
    let D := Real.log (N+m)-Real.log N
    cNorm (h*ofReal q + (exp ((-h)*ofReal D)-1)) ≤
      (H+3*H^2*Real.exp (H*m))*q^2 := by
  let q := m*N⁻¹
  let D := Real.log (N+m)-Real.log N
  let z := (-h)*ofReal D
  let t := cNorm h
  have tn : 0≤t := cNorm_nonneg _
  change t≤H at hb
  have pos : 0<N := by grind only
  obtain ⟨d0,du,d2⟩ := log_progression_gap pos mp
  change 0≤D at d0
  change D≤q at du
  change q-D≤q^2 at d2
  have ip := Field.IsOrdered.inv_pos_iff.mpr pos
  have cancel := Field.mul_inv_cancel (Preorder.ne_of_gt pos)
  have inv1 : N⁻¹≤1 := by apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp; rw [cancel,Semiring.mul_one]; exact np
  have qm : q≤m := by have e := OrderedRing.mul_le_mul_of_nonneg_left inv1 (Preorder.le_of_lt mp); simpa only [Semiring.mul_one] using e
  have nz : cNorm z=t*D := by dsimp only [z,t]; rw [cNorm_mul,cNorm_neg,cNorm_ofReal_nonneg d0]
  have h0 : 0≤H := by grind only
  have H2 := OrderedRing.sq_nonneg (a:=H)
  have dt := OrderedRing.mul_le_mul_of_nonneg_right hb d0
  have dq := OrderedRing.mul_le_mul_of_nonneg_left du h0
  have dm := OrderedRing.mul_le_mul_of_nonneg_left qm h0
  have zle : cNorm z≤H*m := by rw [nz]; grind only
  have zq : cNorm z≤H*q := by rw [nz]; grind only
  have zn := cNorm_nonneg z
  have ep := Real.exp_pos (H*m)
  have expb := Real.exp_mono zle
  have expo := exp_sub_linear_le (z:=z)
  have sqb : (cNorm z)^2 ≤ (H*q)^2 := by
    have a := OrderedRing.mul_le_mul_of_nonneg_left zq zn
    have b := OrderedRing.mul_le_mul_of_nonneg_right zq (show 0≤H*q by grind only)
    grind only
  have e1 := OrderedRing.mul_le_mul_of_nonneg_left expb (OrderedRing.sq_nonneg (a:=cNorm z))
  have e2 := OrderedRing.mul_le_mul_of_nonneg_right sqb (Preorder.le_of_lt ep)
  have e3 := OrderedRing.mul_le_mul_of_nonneg_right hb (show 0≤q-D by grind only)
  have e4 := OrderedRing.mul_le_mul_of_nonneg_left d2 h0
  have triangle := cNorm_add_le (h*ofReal (q-D)) (exp z-(1+z))
  rw [show h*ofReal (q-D)+(exp z-(1+z))=h*ofReal q+(exp z-1) by dsimp only [z]; rw [ofReal_sub]; grind only,
    cNorm_mul,cNorm_ofReal_nonneg (show 0≤q-D by grind only)] at triangle
  change cNorm (h*ofReal q+(exp z-1))≤(H+3*H^2*Real.exp (H*m))*q^2
  change cNorm (h*ofReal q+(exp z-1))≤t*(q-D)+cNorm (exp z-(1+z)) at triangle
  grind only

/-- The Euler-subtracted series converges normally wherever Re s is positive. -/
theorem eulerProgression_normal {M a : Nat} (mp : 0<M) (ap : 0<a) {s : Complex} (sp : 0<s.re) :
    ∃ R : Real, 0<R ∧ ∃ C : Nat → Real, Summable (fun n => ofReal (C n)) ∧
      ∀ n w, cNorm (w-s)≤R → cNorm (eulerProgressionTerm M a n (w-1))≤C n := by
  let R := s.re/2
  let H := cNorm (s-1)+R
  let m := (M:Real)
  let K := (H+3*H^2*Real.exp (H*m))*m^2
  have rp : 0<R := by dsimp only [R]; grind only
  have mp' : 0<m := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr mp)
  have hpos : 0<H := by dsimp only [H]; have := cNorm_nonneg (s-1); grind only
  have kpos : 0≤K := by
    have e := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=H)) (Preorder.le_of_lt (Real.exp_pos (H*m)))
    exact OrderedRing.mul_nonneg (by grind only) (OrderedRing.sq_nonneg (a:=m))
  obtain ⟨B,pseries⟩ := summable_pSeries (σ:=1+R) (by grind only)
  refine ⟨R,rp,fun n => K*(((n:Real)+1)^(-(1+R))),⟨ofReal K*B,?_⟩,?_⟩
  · simpa only [ofReal_mul] using pseries.mul_left (ofReal K)
  intro k w small
  let N := ((a+M*k : Nat) : Real)
  let h := w-1
  let D := Real.log (N+m)-Real.log N
  have lb : k+1≤a+M*k := by have := Nat.mul_le_mul_right k (show 1≤M by omega); omega
  have Nbase : (k:Real)+1 ≤ N := by
    rw [←Semiring.natCast_succ]
    exact (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr lb)
  have k1 := OrderedRing.natCast_nonneg (R:=Real) (a:=k)
  have np : 1≤N := by grind only
  have pN : 0<N := by grind only
  have nlog := Real.log_mono_positive (show 0<(k:Real)+1 by grind only) Nbase
  have tr := cNorm_add_le (w-s) (s-1)
  rw [show w-s+(s-1)=h by dsimp only [h]; grind only] at tr
  have hb : cNorm h≤H := by dsimp only [H]; grind only
  have estimate := progression_exp_bound np mp' hb
  have rpow := cNorm_cpow pN (-h)
  have n0 := cNorm_nonneg (cpow N (-h))
  have er := OrderedRing.mul_le_mul_of_nonneg_left estimate n0
  rw [progression_expansion ap,cNorm_mul]
  apply IsPreorder.le_trans _ _ _ er
  rw [rpow,neg_re]
  have inv : N⁻¹=Real.exp (-Real.log N) := by rw [Real.exp_neg,Real.exp_log pN]
  have factor : N^(-h.re)*((H+3*H^2*Real.exp (H*m))*(m*N⁻¹)^2)=K*N^(-h.re-2) := by
    rw [Real.rpow_of_pos pN,Real.rpow_of_pos pN,inv]
    have pow : Real.exp ((-h.re-2)*Real.log N) =
        Real.exp (-h.re*Real.log N)*(Real.exp (-Real.log N))^2 := by
      rw [show (-h.re-2)*Real.log N=(-h.re)*Real.log N+((-Real.log N)+(-Real.log N)) by grind only,
        Real.exp_add,Real.exp_add]; grind only
    rw [pow]; dsimp only [K]; grind only
  rw [factor]
  apply OrderedRing.mul_le_mul_of_nonneg_left _ kpos
  have co := (coordinates_le_cNorm (w-s)).1.1
  rw [sub_re] at co
  have wh : R≤w.re := by dsimp only [R] at small ⊢; grind only
  have power : -h.re-2≤-(1+R) := by dsimp only [h]; rw [sub_re,one_re]; grind only
  apply IsPreorder.le_trans _ _ _ (Real.rpow_mono_exponent np power)
  rw [Real.rpow_of_pos pN,Real.rpow_of_pos (show 0<(k:Real)+1 by grind only)]
  apply Real.exp_mono
  have ml := OrderedRing.mul_le_mul_of_nonneg_left nlog (show 0≤1+R by grind only)
  grind only

private theorem analyticAt_cpow_affine (x : Real) (u v z : Complex) :
    AnalyticAt (fun w => cpow x (u*w+v)) z := by
  let l := ofReal (Real.log x)
  have h := (analyticAt_exp (((u*l)*z)+(v*l))).comp_affine (u*l) (v*l)
  have eq (w : Complex) : (u*l)*w+v*l=(u*w+v)*l := by grind only
  simpa only [eq,cpow,l] using h

private theorem analyticAt_eulerProgressionTerm (M a n : Nat) (s : Complex) :
    AnalyticAt (fun w => eulerProgressionTerm M a n (w-1)) s := by
  let N := ((a+M*n : Nat) : Real)
  let x := analyticAt_cpow_affine N (-1) 0 s
  let y := analyticAt_cpow_affine (N+(M:Real)) (-1) 1 s
  let z := analyticAt_cpow_affine N (-1) 1 s
  have neg := z.mul_left (-1)
  have h := (((analyticAt_id s).add (analyticAt_const (-1) s)).mul (analyticAt_const (ofReal (M:Real)) s)).mul x
  have combined := h.add (y.add neg)
  have eq (w : Complex) : (w+(-1))*ofReal (M:Real)*cpow N (-1*w+0) +
      (cpow (N+(M:Real)) (-1*w+1)+(-1)*cpow N (-1*w+1)) = eulerProgressionTerm M a n (w-1) := by
    change _=(w-1)*ofReal (M:Real)*cpow N (-(1+(w-1))) + (cpow (N+(M:Real)) (-(w-1))-cpow N (-(w-1)))
    have a : (-1:Complex)*w+0=-(1+(w-1)) := by grind only
    have b : (-1:Complex)*w+1=-(w-1) := by grind only
    rw [a,b]; grind only
  simpa only [id,eq] using combined

theorem analyticAt_eulerProgression {M a : Nat} (mp : 0<M) (ap : 0<a) {s : Complex} (sp : 0<s.re) :
    AnalyticAt (fun w => tsum (fun n => eulerProgressionTerm M a n (w-1))) s := by
  obtain ⟨R,rp,C,sum,b⟩ := eulerProgression_normal mp ap sp
  exact analyticAt_tsum_of_closed_disc rp (fun i w _ => analyticAt_eulerProgressionTerm M a i w)
    sum (fun i w e => b i w (by rw [e]; exact IsPreorder.le_refl _))
end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem continuedNumerator_analytic {M a : Nat} (mp : 0<M) (ap : 0<a) {s : Complex} (sp : 0<s.re) :
    AnalyticAt (continuedNumerator M a) s := by
  have normal := analyticAt_eulerProgression mp ap sp
  have power := analyticAt_cpow_affine (a:Real) (-1) 1 s
  apply (power.add normal).congrNear sp
  intro w hw
  have co := (coordinates_le_cNorm (w-s)).1.1
  rw [sub_re] at co
  have pos : 0<w.re := by grind only
  classical
  rw [continuedNumerator,ite_eq_left pos,show (-1:Complex)*w+1=1-w by grind only]

private theorem hurwitzNumerator_analytic {M : Nat} (mp : 0<M) (u : Int → Complex) {s : Complex} (sp : 0<s.re) :
    AnalyticAt (hurwitzNumerator M u) s := by
  have sum (L : List Nat) : AnalyticAt (fun w => listSum (fun j : Nat =>
      u (j:Int)*continuedNumerator M (positiveResidue M j) w) L) s := by
    induction L with
    | nil => exact analyticAt_const 0 s
    | cons j L ih =>
      have pos : 0<positiveResidue M j := by unfold positiveResidue; split <;> omega
      exact ((continuedNumerator_analytic mp pos sp).mul_left (u j)).add ih
  exact (sum (List.range M)).mul (analyticAt_const ((M:Complex)⁻¹) s)

/-- In the critical strip the continued L-function has an ordinary power
series at each point, obtained by Euler subtraction on every progression. -/
theorem analyticAt_entireL_in_strip {M : Nat} (hM : 0<M) (χ : DirichletChar M) {s : Complex}
    (sp : 0<s.re) (left : s.re<1) : AnalyticAt (entireL χ) s := by
  have hn : s≠1 := by intro e; rw [e,one_re] at left; exact Preorder.lt_irrefl _ left
  have reg := hurwitzNumerator_analytic hM χ sp
  have room : 0<1-s.re := by grind only
  have side (w : Complex) (hw : cNorm (w-s)<1-s.re) : w.re<1 := by
    have coord := (coordinates_le_cNorm (w-s)).1.2
    rw [sub_re] at coord; grind only
  have near (w : Complex) (hw : cNorm (w-s)<1-s.re) : dirichletL χ w = hurwitzNumerator M χ w/(w-1) := by
    classical
    have a := side w hw
    have no : w≠1 := by intro e; rw [e,one_re] at a; exact Preorder.lt_irrefl _ a
    rw [dirichletL,periodicDirichletL,ite_eq_right (show ¬1<w.re by grind only),ite_eq_right no]
  by_cases p : χ=1
  · subst χ
    apply reg.congrNear room
    intro w hw
    have a := side w hw
    have no : w≠1 := by intro e; rw [e,one_re] at a; exact Preorder.lt_irrefl _ a
    rw [entireL_principal_eq no,near w hw,CommSemiring.mul_comm,Field.div_mul_cancel (show w-1≠0 by intro e; exact no (by grind only))]
  · rw [entireL_eq_of_nonprincipal p]
    exact (reg.div_linear hn).congrNear room (fun w hw => (near w hw).symm)

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

-- The following lemmas regroup the ordinary Dirichlet series by its finite period.
private theorem next_residue_perm {M : Nat} (mp : 0<M) :
    ((List.range M).map (fun k => (k+1)%M)).Perm (List.range M) := by
  have small (k : Nat) (h : k<M) : (k+1)%M = if k+1=M then 0 else k+1 := by
    by_cases e : k+1=M
    · rw [e,Nat.mod_self,ite_eq_left rfl]
    · rw [Nat.mod_eq_of_lt (by omega),ite_eq_right e]
  have nd : ((List.range M).map (fun k => (k+1)%M)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro x y hx hy ne eq
    rw [small _ (List.mem_range.mp hx),small _ (List.mem_range.mp hy)] at eq
    split at eq <;> split at eq <;> omega
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro j
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨k,_,rfl⟩; exact Nat.mod_lt _ mp
  · intro hj
    by_cases z : j=0
    · subst j; refine ⟨M-1,by omega,?_⟩; rw [small _ (by omega),ite_eq_left (by omega)]
    · refine ⟨j-1,by omega,?_⟩; rw [small _ (by omega),ite_eq_right (by omega)]; omega

private theorem sum_blocks {M : Nat} (mp : 0<M) (χ : DirichletChar M) (s : Complex) (l : Nat) :
    sumOver (dirichletTerm (fun n => χ (n:Int)) s) (List.range (l*M)) =
    listSum (fun j : Nat => χ (j:Int)*sumOver (fun k : Nat => cpow ((positiveResidue M j+M*k : Nat):Real) (-s))
      (List.range l)) (List.range M) := by
  let X := fun j k : Nat => cpow ((positiveResidue M j+M*k : Nat):Real) (-s)
  let c := fun j : Nat => χ (j:Int)
  let D := dirichletTerm (fun n => χ (n:Int)) s
  change sumOver D _=listSum (fun j => c j*sumOver (X j) _) _
  induction l with
  | zero =>
    simp only [Nat.zero_mul,List.range_zero,sumOver,listSum,Semiring.mul_zero,listSum_zero]
  | succ l ih =>
    have step (i : Nat) (hi : i∈List.range M) : D (l*M+i)=c ((i+1)%M)*X ((i+1)%M) l := by
      have hi' := List.mem_range.mp hi
      have rep : positiveResidue M ((i+1)%M) = i+1 := by
        by_cases he : i+1=M
        · rw [he,Nat.mod_self,positiveResidue,ite_eq_left rfl]
        · rw [Nat.mod_eq_of_lt (by omega : i+1<M),positiveResidue,ite_eq_right (by omega)]
      dsimp only [X,c,D,dirichletTerm]
      rw [rep,show l*M+i+1=i+1+M*l by grind only]
      congr 1
      rw [Int.natCast_emod,χ.apply_emod,show ((i+1+M*l : Nat):Int)=(i+1:Nat)+(l:Int)*M by
        simp only [Int.natCast_add,Int.natCast_mul]; grind only,χ.periodic]
    have block : listSum (fun i => D (l*M+i)) (List.range M)=listSum (fun j => c j*X j l) (List.range M) := by
      rw [listSum_congr_on step,←listSum_map (fun j => c j*X j l) (fun i => (i+1)%M) (List.range M)]
      exact listSum_perm _ (next_residue_perm mp)
    have eq (j : Nat) : c j*sumOver (X j) (List.range (l+1)) =
        c j*sumOver (X j) (List.range l)+c j*X j l := by
      rw [List.range_succ]; simp only [sumOver,listSum_append,listSum,Semiring.add_zero,Semiring.left_distrib]
    rw [funext eq,listSum_add,←ih,Nat.succ_mul,List.range_add]
    change listSum D _=listSum D _+_
    rw [listSum_append,listSum_map,block]

private theorem seqLimit_const (a : Complex) : SeqLimit (fun _ : Nat => a) a := by
  intro ε pe; exact ⟨0,fun _ _ => by rw [show a-a=0 by grind only,cNorm_zero]; exact pe⟩

private theorem seqLimit_listSum {I : Type} (f : I → Nat → Complex) (x : I → Complex) (L : List I)
    (hf : ∀ i∈L, SeqLimit (f i) (x i)) :
    SeqLimit (fun n => listSum (fun i => f i n) L) (listSum x L) := by
  induction L with
  | nil => exact seqLimit_const 0
  | cons i L ih => exact (hf i (List.mem_cons_self ..)).add (ih (fun j m => hf j (List.mem_cons_of_mem _ m)))

private theorem progression_partial_limit {M a : Nat} (mp : 0<M) (ap : 0<a) {h : Complex} (right : 0<h.re) :
    SeqLimit (fun l : Nat => (h*(M:Complex))*sumOver (fun k : Nat => cpow ((a+M*k:Nat):Real) (-(1+h))) (List.range l))
      (cpow (a:Real) (-h) + tsum (fun n => eulerProgressionTerm M a n h)) := by
  let E := fun n => eulerProgressionTerm M a n h
  let Q := fun n : Nat => cpow ((a+M*n : Nat):Real) (-h)
  let D := fun n : Nat => cpow ((a+M*n : Nat):Real) (-(1+h))
  have hs : 0<(1+h).re := by rw [add_re,one_re]; grind only
  obtain ⟨R,rp,C,hC,bound⟩ := eulerProgression_normal mp ap hs
  have abs : Summable E := summable_of_norm_le (b:=C) (fun n => by
    have e := bound n (1+h) (show cNorm (1+h-(1+h))≤R by rw [show 1+h-(1+h)=0 by grind only,cNorm_zero]; grind only)
    rwa [show 1+h-1=h by grind only] at e) hC
  have eq (l : Nat) : sumOver E (List.range l) = (h*(M:Complex))*sumOver D (List.range l) + (Q l-Q 0) := by
    induction l with
    | zero => change (0:Complex) = _*0+(Q 0-Q 0); grind only
    | succ l ih =>
      have step (f : Nat → Complex) : sumOver f (List.range (l+1))=sumOver f (List.range l)+f l := by
        rw [List.range_succ]; simp only [sumOver,listSum_append,listSum,Semiring.add_zero]
      rw [step,step,ih]
      have term : E l = h*(M:Complex)*D l + (Q (l+1)-Q l) := by
        dsimp only [E,D,Q,eulerProgressionTerm]
        rw [Nat.mul_succ,show a+(M*l+M)=(a+M*l)+M by omega,Semiring.natCast_add (a+M*l)]
        rfl
      rw [term]; grind only
  have qLim : SeqLimit Q 0 := by
    intro ε pe
    obtain ⟨k,small⟩ := seqLimit_cpow_neg right ε pe
    refine ⟨k,fun n hn => ?_⟩
    have nk : n≤a+M*n-1 := by have := Nat.mul_le_mul_right n (show 1≤M by omega); omega
    have lim := small (a+M*n-1) (by omega)
    dsimp only at lim
    rw [show a+M*n-1+1=a+M*n by omega] at lim; exact lim
  have limit := ((hasSum_tsum_of_summable abs).seqLimit.sub (qLim.sub (seqLimit_const (Q 0))))
  have rep (n : Nat) : sumOver E (List.range n) - (Q n-Q 0)=h*(M:Complex)*sumOver D (List.range n) := by rw [eq]; grind only
  change SeqLimit (fun n => sumOver E (List.range n) - (Q n-Q 0)) (tsum E-(0-Q 0)) at limit
  rw [funext rep] at limit
  have start : Q 0=cpow (a:Real) (-h) := by dsimp only [Q]; rw [Nat.mul_zero,Nat.add_zero]
  rw [start,show tsum E-(0-cpow (a:Real) (-h))=cpow (a:Real) (-h)+tsum E by grind only] at limit
  exact limit

/-- On Re s > 1 the Euler-subtracted continuation of every residue class,
summed with the actual character coefficients, equals the pole-scaled Dirichlet series. -/
private theorem eulerProgressions_eq_dirichletL {M : Nat} (mp : 0<M) (χ : DirichletChar M) {s : Complex} (right : 1<s.re) :
    listSum (fun j : Nat => χ (j:Int) *
      (cpow ((positiveResidue M j):Real) (1-s) +
       tsum (fun k => eulerProgressionTerm M (positiveResidue M j) k (s-1)))) (List.range M) =
    ((s-1)*(M:Complex))*dirichletL χ s := by
  let h := s-1
  let c := fun j : Nat => χ (j:Int)
  let P := positiveResidue M
  let A := fun j : Nat => cpow (P j:Real) (-h) + tsum (fun k => eulerProgressionTerm M (P j) k h)
  let D := dirichletTerm (fun n => χ (n:Int)) s
  let rows := fun j l : Nat => sumOver (fun k : Nat => cpow ((P j+M*k:Nat):Real) (-s)) (List.range l)
  have hp : 0<h.re := by dsimp only [h]; rw [sub_re,one_re]; grind only
  have pos (j : Nat) : 0<P j := by dsimp [P,positiveResidue]; split <;> omega
  have per (j : Nat) : SeqLimit (fun l => c j*((h*(M:Complex))*rows j l)) (c j*A j) := by
    have q := progression_partial_limit mp (pos j) hp
    rw [show 1+h=s by dsimp only [h]; grind only] at q
    exact (seqLimit_const (c j)).mul q
  have grouped := seqLimit_listSum _ _ (List.range M) (fun j _ => per j)
  have sum := LSeriesHasSum.of_abs (absolute_dirichletSeries (fun n _ => DirichletChar.norm_le_one mp χ (n:Int)) right)
  have raw : SeqLimit (fun l => sumOver D (List.range (l*M))) (dirichletL χ s) := by
    rw [dirichletL_eq_dirichletSeries χ right]
    intro ε pe
    obtain ⟨n,large⟩ := sum.seqLimit ε pe
    exact ⟨n,fun l hl => large (l*M) (by have := Nat.mul_le_mul_left l (show 1≤M by omega); omega)⟩
  have calcSum := (seqLimit_const (h*(M:Complex))).mul raw
  have eq (l : Nat) : listSum (fun j => c j*((h*(M:Complex))*rows j l)) (List.range M) =
      (h*(M:Complex))*sumOver D (List.range (l*M)) := by
    rw [show sumOver D (List.range (l*M)) = listSum (fun j => c j*rows j l) (List.range M) from sum_blocks mp χ s l,
      ←listSum_scale]
    apply listSum_congr_on
    intro j _; grind only
  change SeqLimit (fun l => listSum (fun j => c j*((h*(M:Complex))*rows j l)) (List.range M)) _ at grouped
  rw [funext eq] at grouped
  have result := grouped.unique calcSum
  change listSum (fun j => c j*(cpow ((P j):Real) (1-s) + _)) _=_
  rwa [show 1-s= -h by dsimp only [h]; grind only]

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem hurwitzNumerator_right {M : Nat} (mp : 0<M) (χ : DirichletChar M) {s : Complex} (hr : 1<s.re) :
    hurwitzNumerator M χ s = (s-1)*dirichletL χ s := by
  classical
  dsimp only [hurwitzNumerator,continuedNumerator]
  simp only [ite_eq_left (show 0<s.re by grind only)]
  rw [eulerProgressions_eq_dirichletL mp χ hr]
  have nz : (M:Complex)≠0 := by
    intro eq; have h := congrArg Complex.re eq
    change (M:Real)=0 at h
    have p : 0<(M:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr mp)
    grind only
  have inv := Field.mul_inv_cancel nz
  rw [Field.div_eq_mul_inv]; grind only

private theorem hurwitzNumerator_eq {M : Nat} (mp : 0<M) (χ : DirichletChar M) {s : Complex} (ne : s≠1) :
    hurwitzNumerator M χ s = (s-1)*dirichletL χ s := by
  by_cases hs : 1<s.re
  · exact hurwitzNumerator_right mp χ hs
  classical
  rw [dirichletL,periodicDirichletL,ite_eq_right hs,ite_eq_right ne,CommSemiring.mul_comm,
    Field.div_mul_cancel (show s-1≠0 by intro e; exact ne (by grind only))]

private theorem principalEntireL_eq_hurwitz {M : Nat} (mp : 0<M) :
    entireL (1 : DirichletChar M) = hurwitzNumerator M (1 : DirichletChar M) := by
  classical
  funext s
  by_cases eq : s=1
  · subst s; rw [entireL,regularizedPeriodicL,ite_eq_left rfl,ite_eq_left rfl]
  · rw [entireL_principal_eq eq,←hurwitzNumerator_eq mp _ eq]

theorem riemannZeta_one_re : (riemannZeta 1).re=eulerMascheroni := by
  classical
  rw [riemannZeta,dirichletL,periodicDirichletL,ite_eq_right (show ¬1<(1:Complex).re from Preorder.lt_irrefl _),
    ite_eq_left rfl,←principalEntireL_eq_hurwitz (by decide : 0<1),hasDerivAt_entireZeta_one.deriv_eq,ofReal_re]

/-- The pole-regularized Dirichlet L-function is analytic everywhere in the positive
half-plane, including the point s=1 for every positive modulus. -/
theorem analyticAt_entireL_of_pos_re {M : Nat} (hM : 0<M) (χ : DirichletChar M) {s : Complex}
    (sp : 0<s.re) : AnalyticAt (entireL χ) s := by
  by_cases principal : χ=1
  · subst χ; rw [principalEntireL_eq_hurwitz hM]
    exact hurwitzNumerator_analytic hM _ sp
  rw [entireL_eq_of_nonprincipal principal]
  let f := hurwitzNumerator M χ
  have regular : AnalyticAt f s := hurwitzNumerator_analytic hM χ sp
  have quotient (w : Complex) (ne : w≠1) : f w/(w-1)=dirichletL χ w := by
    have nz : w-1 ≠ 0 := fun eq => ne (by grind only)
    dsimp only [f]; rw [hurwitzNumerator_eq hM χ ne,CommSemiring.mul_comm,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.mul_inv_cancel nz,Semiring.mul_one]
  by_cases same : s=1
  · subst s
    have van : f 1=0 := by
      classical
      have char := χ.sum_eq_zero_of_ne_one hM principal
      simp only [f,hurwitzNumerator,continuedNumerator_one,Semiring.mul_one,char,Field.div_eq_mul_inv,Semiring.zero_mul]
    obtain ⟨r,rp,a,series⟩ := regular
    have T : HasPowerSeriesOnBall f a 1 r := ⟨rp,series⟩
    obtain ⟨g,G,relation,_⟩ := T.firstRemainder
    have val : a 0=0 := T.center.symm.trans van
    have eq (w : Complex) : g w = dirichletL χ w := by
      by_cases e : w=1
      · subst w
        classical
        rw [dirichletL,periodicDirichletL,ite_eq_right (show ¬1<(1:Complex).re from Preorder.lt_irrefl _),ite_eq_left rfl]
        exact G.center.trans T.hasDerivAt.deriv_eq.symm
      · have rep := relation w
        rw [val,AddCommMonoid.zero_add] at rep
        have nz : w-1≠0 := fun z => e (by grind only)
        rw [←quotient w e,rep,CommSemiring.mul_comm,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.mul_inv_cancel nz,Semiring.mul_one]
    rw [←funext eq]; exact ⟨r,G.1,_,G.2⟩
  · have non : 0<cNorm (s-1) := by
      have nn := cNorm_nonneg (s-1)
      have e := (cNorm_eq_zero_iff (s-1)).mp
      grind only
    apply (regular.div_linear same).congrNear non
    intro w near
    apply quotient w
    intro e; subst w
    have flip : cNorm (1-s)=cNorm (s-1) := by rw [show 1-s= -(s-1) by grind only,cNorm_neg]
    rw [flip] at near; exact Preorder.lt_irrefl _ near

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem levelEulerProduct_analytic {N : Nat} (χ : DirichletChar N) (M : Nat) (s : Complex) :
    AnalyticAt (levelEulerProduct χ M) s := by
  have factor (p : Nat) : AnalyticAt (eulerFactor χ p) s := by
    have a := (analyticAt_cpow_affine (p:Real) (-1) 0 s).mul_left (-(χ (p:Int)))
    have h := (analyticAt_const 1 s).add a
    have ident (w : Complex) : 1+ -(χ (p:Int))*cpow (p:Real) (-1*w+0)=eulerFactor χ p w := by
      rw [show (-1:Complex)*w+0= -w by grind only,eulerFactor]; grind only
    simpa only [ident] using h
  have factors (ps : List Nat) : AnalyticAt (fun z => (ps.map (fun p => eulerFactor χ p z)).prod) s := by
    induction ps with
    | nil => exact analyticAt_const 1 s
    | cons p ps ih => exact (factor p).mul ih
  exact factors _

private theorem hurwitzNumerator_changeLevel {N M : Nat} (hN : 0<N) (hM : 0<M) (incl : N∣M)
    (χ : DirichletChar N) {s : Complex} (sp : 0<s.re) :
    hurwitzNumerator M (χ.changeLevel incl) s = levelEulerProduct χ M s * hurwitzNumerator N χ s := by
  let f := fun w => hurwitzNumerator M (χ.changeLevel incl) w-levelEulerProduct χ M w*hurwitzNumerator N χ w
  have an : AnalyticOn f (fun w => 0<w.re) := by
    intro w hw
    have p := (levelEulerProduct_analytic χ M w).mul (hurwitzNumerator_analytic hN χ hw)
    have s := (hurwitzNumerator_analytic hM (χ.changeLevel incl) hw).add (p.mul_left (-1))
    have eq (v : Complex) : hurwitzNumerator M (χ.changeLevel incl) v+
        -1*(levelEulerProduct χ M v*hurwitzNumerator N χ v) = f v := by dsimp [f]; grind only
    simpa only [eq] using s
  have zero : LocallyZeroAt f 2 := by
    refine ⟨1,by grind only,fun w hw => ?_⟩
    have co := (coordinates_le_cNorm (w-2)).1.1
    rw [sub_re] at co
    change -(cNorm (w-2))≤w.re-2 at co
    have right : 1<w.re := by grind only
    dsimp only [f]
    rw [hurwitzNumerator_right hM _ right,hurwitzNumerator_right hN _ right,
      LFunction_changeLevel_of_one_lt_re hN hM incl χ right]; grind only
  have out := identity_on_halfPlane an (z:=2) (by change (0:Real)<2; grind only) zero s sp
  dsimp only [f] at out; grind only

/-- Removing Euler factors at a higher modulus on Re s > 0, including s=1
for all nonprincipal characters. -/
theorem LFunction_changeLevel_of_pos_re {N M : Nat} (hN : 0<N) (hM : 0<M) (incl : N∣M)
    (χ : DirichletChar N) {s : Complex} (sp : 0<s.re) (hpole : χ≠1 ∨ s≠1) :
    dirichletL (χ.changeLevel incl) s = levelEulerProduct χ M s * dirichletL χ s := by
  by_cases ne : s=1
  · subst s
    have hc : χ≠1 := hpole.resolve_right (fun no => no rfl)
    have van : hurwitzNumerator N χ 1=0 := by
      classical
      have cs := χ.sum_eq_zero_of_ne_one hN hc
      simp only [hurwitzNumerator,continuedNumerator_one,Semiring.mul_one,cs,Field.div_eq_mul_inv,Semiring.zero_mul]
    let f := hurwitzNumerator M (χ.changeLevel incl)
    let g := fun v => levelEulerProduct χ M v * hurwitzNumerator N χ v
    have an := (levelEulerProduct_analytic χ M 1).mul (hurwitzNumerator_analytic hN χ sp)
    obtain ⟨x,hx⟩ := an.exists_deriv
    have comp : HasDerivAt f x 1 := hx.congr_ball (R:=1) (by grind only) (fun h hh => by
      have co := (coordinates_le_cNorm h).1.1
      have pos : 0<(1+h).re := by rw [add_re,one_re]; grind only
      exact (hurwitzNumerator_changeLevel hN hM incl χ pos).symm)
    have dx := (levelEulerProduct_analytic χ M 1).deriv_mul (hurwitzNumerator_analytic hN χ sp)
    rw [hx.deriv_eq,van,Semiring.mul_zero,AddCommMonoid.zero_add] at dx
    classical
    simp only [dirichletL,periodicDirichletL,ite_eq_right (show ¬1<(1:Complex).re from Preorder.lt_irrefl _),
      ite_true]
    exact comp.deriv_eq.trans dx
  · have product := hurwitzNumerator_changeLevel hN hM incl χ sp
    rw [hurwitzNumerator_eq hM _ ne,hurwitzNumerator_eq hN _ ne] at product
    have inv := Field.mul_inv_cancel (show s-1≠0 by intro e; exact ne (by grind only))
    grind only

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

/-- Positive affine substitution transports tagged Riemann integrals. -/
theorem HasIntegralOn.comp_affine {f : Real → Complex} {I : Complex} {a b u : Real}
    (v : Real) (up : 0<u) (ab : a≤b) (h : HasIntegralOn f (u*a+v) (u*b+v) I) :
    HasIntegralOn (fun x => ofReal u*f (u*x+v)) a b I := by
  let φ := fun x : Real => u*x+v
  apply HasIntegralOn.comp_monotone (φ:=φ) (d:=fun _ => u) ab (Preorder.le_of_lt up)
  · intro x y _ xy _
    have := OrderedRing.mul_le_mul_of_nonneg_left xy (Preorder.le_of_lt up)
    dsimp [φ]; grind only
  · intro x y _ _ _; dsimp [φ]; grind only
  · intro η hη; refine ⟨1,by grind only,fun x y _ _ _ _ _ => ?_⟩
    have eq : ofReal (φ y)-ofReal (φ x)-ofReal (y-x)*ofReal u=0 := by
      dsimp only [φ]; simp only [ofReal_add,ofReal_sub,ofReal_mul]; grind only
    rw [eq,cNorm_zero]
    exact OrderedRing.mul_nonneg (Preorder.le_of_lt hη) (Real.abs_nonneg _)
  · exact h

theorem HasIntegralOn.translate {f : Real → Complex} {I : Complex} {a b : Real} (v : Real)
    (ab : a≤b) (h : HasIntegralOn f (a+v) (b+v) I) : HasIntegralOn (fun x => f (x+v)) a b I := by
  have hh : HasIntegralOn f (1*a+v) (1*b+v) I := by simpa only [Semiring.one_mul] using h
  simpa only [show ofReal 1=(1:Complex) from rfl,Semiring.one_mul] using hh.comp_affine v (by grind only) ab

theorem HasIntegralLine.comp_pos_scale {f : Real → Complex} {I : Complex} {u : Real}
    (h : HasIntegralLine f I) (up : 0<u) : HasIntegralLine (fun x => ofReal u*f (u*x)) I := by
  have transport (a b : Real) (ab : a≤b) (J : Complex) (hJ : HasIntegralOn f (u*a) (u*b) J) :
      HasIntegralOn (fun x => ofReal u*f (u*x)) a b J := by
    have hh : HasIntegralOn f (u*a+0) (u*b+0) J := by simpa only [Semiring.add_zero] using hJ
    simpa only [Semiring.add_zero] using hh.comp_affine 0 up ab
  constructor
  · intro a b ab
    obtain ⟨J,hJ⟩ := h.1 _ _ (OrderedRing.mul_le_mul_of_nonneg_left ab (Preorder.le_of_lt up))
    exact ⟨_,transport a b ab J hJ⟩
  · intro ε hp
    obtain ⟨l,r,lr,lim⟩ := h.2 ε hp
    have left : l/u*u=l := Field.div_mul_cancel (Preorder.ne_of_gt up)
    have right : r/u*u=r := Field.div_mul_cancel (Preorder.ne_of_gt up)
    have ord : l/u≤r/u := (Field.IsOrdered.mul_le_mul_iff_of_pos_right up).mp (by rwa [left,right])
    refine ⟨l/u,r/u,ord,fun a b al rb J near => ?_⟩
    have aL := OrderedRing.mul_le_mul_of_nonneg_right al (Preorder.le_of_lt up)
    have bR := OrderedRing.mul_le_mul_of_nonneg_right rb (Preorder.le_of_lt up)
    obtain ⟨V,hV⟩ := h.1 (u*a) (u*b) (by rw [left] at aL; rw [right] at bR; grind only)
    rw [near.unique (transport a b near.1 V hV)]
    apply lim _ _ (by grind only) (by grind only) _ hV

/-- Block of 2N lattice translates, indexed from -N through N-1. -/
noncomputable def latticeBlock (f : Real → Complex) (N : Nat) (x : Real) :=
  prefixSum (fun n => f (x+(n : Real))+f (x-((n+1 : Nat) : Real))) N

/-- Integrating one block over a period unfolds to the full interval of 2N cells. -/
theorem integral_latticeBlock (f : Real → Complex) (a : Real)
    (proper : ∀ l r : Real, l≤r → ∃ I, HasIntegralOn f l r I) (N : Nat) :
    HasIntegralOn (latticeBlock f N) a (a+1) (intOn f (a-(N : Real)) (a+(N : Real))) := by
  have ab : a≤a+1 := by grind only
  have cell (l r : Real) (lr : l≤r) : HasIntegralOn f l r (intOn f l r) := by
    obtain ⟨v,h⟩ := proper _ _ lr; rwa [h.intOn_eq]
  induction N with
  | zero =>
    have h := cell a a (IsPreorder.le_refl _)
    have size := h.norm_le_constOn (B:=cNorm (f a)) (fun y hy hy' => by
      have ey : y=a := by grind only
      rw [ey]; exact IsPreorder.le_refl _)
    have hz := cNorm_nonneg (intOn f a a)
    have eq := (cNorm_eq_zero_iff _).mp (show cNorm (intOn f a a)=0 by grind only)
    change HasIntegralOn (fun _ => 0) a (a+1) (intOn f (a-0) (a+0))
    rw [show a-0=a by grind only,Semiring.add_zero,eq]; exact hasIntegralOn_zero ab
  | succ n ih =>
    let d := (n : Real)
    have nn : 0≤d := OrderedRing.natCast_nonneg
    let A := a-d-1
    let B := a-d
    let C := a+d
    let D := a+d+1
    have AB := cell A B (by dsimp [A,B]; grind only)
    have BC := cell B C (by dsimp [B,C]; grind only)
    have CD := cell C D (by dsimp [C,D]; grind only)
    have AC := cell A C (by dsimp [A,C]; grind only)
    have AD := cell A D (by dsimp [A,D]; grind only)
    have E := AB.endpoint_add BC AC
    have H := AC.endpoint_add CD AD
    have lo : HasIntegralOn (fun x => f (x-((n+1 : Nat) : Real))) a (a+1) (intOn f A B) := by
      have lo' := HasIntegralOn.translate (v:= -(d+1)) ab (f:=f) (I:=intOn f A B) (by
        rw [show a+ -(d+1)=A by dsimp [A]; grind only,show a+1+ -(d+1)=B by dsimp [B]; grind only]; exact AB)
      simpa only [Semiring.natCast_succ,AddCommGroup.sub_eq_add_neg,d] using lo'
    have hi : HasIntegralOn (fun x => f (x+(n : Real))) a (a+1) (intOn f C D) := by
      apply HasIntegralOn.translate _ ab
      rw [show a+1+(n:Real)=D by dsimp [D,d]; grind only]; exact CD
    have block := ih.add (hi.add lo)
    have endpoints : intOn f B C+(intOn f C D+intOn f A B) = intOn f A D := by grind only
    change HasIntegralOn _ _ _ (intOn f B C+(intOn f C D+intOn f A B)) at block
    rw [endpoints] at block
    have left : a-((n+1 : Nat) : Real)=A := by rw [Semiring.natCast_succ]; dsimp [A,d]; grind only
    have right : a+((n+1 : Nat) : Real)=D := by rw [Semiring.natCast_succ]; dsimp [D,d]; grind only
    rw [left,right]; exact block

/-- Uniform convergence of the lattice blocks on a period identifies its
    integral with the improper integral on the entire line. -/
theorem integral_periodize_of_uniform {f F : Real → Complex} {I : Complex} (a : Real)
    (h : HasIntegralLine f I)
    (uniform : ∀ ε : Real, 0<ε → ∃ N : Nat, ∀ n, N≤n → ∀ x, a≤x → x≤a+1 →
      cNorm (F x-latticeBlock f n x)≤ε) : HasIntegralOn F a (a+1) I := by
  refine ⟨by grind only,fun ε he => ?_⟩
  have ep : 0<ε/4 := by grind only
  obtain ⟨N,good⟩ := uniform _ ep
  obtain ⟨l,r,_,near⟩ := h.2 _ ep
  obtain ⟨m,hm⟩ := Real.exists_nat_gt (Real.abs (a-l)+Real.abs (r-a))
  change Real.abs (a-l)+Real.abs (r-a)<(m : Real) at hm
  let n := N+m
  have nn : N≤n := by dsimp [n]; omega
  have bound : (m : Real)≤(n : Real) := by dsimp only [n]; rw [Semiring.natCast_add]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=N); grind only
  let size := (n : Real)
  have pos : 0≤size := OrderedRing.natCast_nonneg
  have al : a-size≤l := by have := ((Real.abs_le_iff (a-l) _).mp (IsPreorder.le_refl _)).2; have := Real.abs_nonneg (r-a); dsimp [size]; grind only
  have rb : r≤a+size := by have := ((Real.abs_le_iff (r-a) _).mp (IsPreorder.le_refl _)).2; have := Real.abs_nonneg (a-l); dsimp [size]; grind only
  obtain ⟨J,hJ⟩ := h.1 (a-size) (a+size) (by grind only)
  have far := near _ _ al rb J hJ
  have compact := integral_latticeBlock f a h.1 n
  change HasIntegralOn (latticeBlock f n) _ _ (intOn f (a-size) (a+size)) at compact
  rw [hJ.intOn_eq] at compact
  obtain ⟨δ,dp,small⟩ := compact.2 _ ep
  refine ⟨δ,dp,fun P fine => ?_⟩
  let diff := fun x => F x-latticeBlock f n x
  have bd := P.norm_sum_le_constOn (f:=diff) (good n nn)
  have e := P.sum_add diff (latticeBlock f n)
  have fn : (fun t => diff t+latticeBlock f n t)=F := by funext t; dsimp [diff]; grind only
  rw [fn] at e
  have y := small P fine
  have tri := cNorm_add_le (P.riemannSum diff) (P.riemannSum (latticeBlock f n)-J)
  have tr := cNorm_add_le (P.riemannSum F-J) (J-I)
  rw [show P.riemannSum diff+(P.riemannSum (latticeBlock f n)-J)=P.riemannSum F-J by grind only] at tri
  rw [show P.riemannSum F-J+(J-I)=P.riemannSum F-I by grind only] at tr
  grind only

private theorem gaussian_abs_decay (j : Fin 2) (t : Real) :
    cNorm (ofReal (gaussianMonomial j t))≤3*Real.exp (-2*Real.abs t) := by
  have decay := norm_gaussianMonomial_le j (Real.abs_nonneg t)
  have norm : cNorm (ofReal (gaussianMonomial j t))=cNorm (ofReal (gaussianMonomial j (Real.abs t))) := by
    by_cases p : 0≤t
    · rw [Real.abs_of_nonneg p]
    rw [Real.abs_of_neg (by grind only),gaussianMonomial,gaussianMonomial,show (-t)^2=t^2 by grind only]
    have cases : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
    rcases cases with e | e
    · rw [e,Semiring.pow_zero,Semiring.pow_zero]
    · rw [e,Semiring.pow_one,Semiring.pow_one,show -t*Real.exp (-Real.pi*t^2)= -(t*Real.exp (-Real.pi*t^2)) by grind only,show ∀ y : Real, ofReal (-y)= -ofReal y by intro y; ton_prove,cNorm_neg]
  rw [norm,show -2*Real.abs t= -Real.abs t+ -Real.abs t by grind only,Real.exp_add]
  grind only

private theorem uniform_range_sum {F : Nat → Real → Complex} {b : Nat → Real} {l r : Real}
    (hb : Summable (fun n => ofReal (b n))) (pos : ∀ n, 0≤b n)
    (bound : ∀ n x, l≤x → x≤r → cNorm (F n x)≤b n) (ε : Real) (ep : 0<ε) :
    ∃ N : Nat, ∀ n, N≤n → ∀ x, l≤x → x≤r →
      cNorm (tsum (fun i => F i x)-prefixSum (fun i => F i x) n)≤ε := by
  let A := fun i (t : Real) => if l≤t+l-1 ∧ t+l-1≤r then F i (t+l-1) else 0
  have estimate (i : Nat) (t : Real) (_ : 0<t) : cNorm (A i t) ≤ b i*1 := by
    rw [Semiring.mul_one]; dsimp only [A]; split
    next h => exact bound i _ h.1 h.2
    next => rw [cNorm_zero]; exact pos i
  obtain ⟨K,good⟩ := weighted_subsum_bounds hb (g:=fun _ => 1) (fun _ _ => by grind only) estimate ε ep
  obtain ⟨N,hN⟩ := exists_range_cover K
  refine ⟨N,fun n hn x lx xr => ?_⟩
  let t := x-l+1
  have tp : 0<t := by dsimp [t]; grind only
  have eq : t+l-1=x := by dsimp [t]; grind only
  have B := good (List.range n) List.nodup_range (fun _ hi => List.range_subset.mpr hn (hN hi)) t tp
  simp only [A,eq,lx,xr,true_and,ite_true,Semiring.mul_one] at B
  have bridge (f : Nat → Complex) (m : Nat) : sumOver f (List.range m)=prefixSum f m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [List.range_succ,sumOver,listSum_append,listSum,Semiring.add_zero,ih,prefixSum]
  rw [bridge] at B
  rwa [show tsum (fun i => F i x)-prefixSum (fun i => F i x) n =
    -(prefixSum (fun i => F i x) n-tsum (fun i => F i x)) by grind only,cNorm_neg]

/-- A geometric majorant for both half-lattices, uniform over any bounded interval. -/
theorem gaussian_lattice_majorant (j : Fin 2) {u : Real} (up : 0<u) (l r : Real) :
    ∃ b : Nat → Real, Summable (fun n => ofReal (b n)) ∧ (∀ n, 0≤b n) ∧
    ∀ (n : Nat) (x : Real), l≤x → x≤r →
      cNorm (ofReal (gaussianMonomial j (u*(x+(n : Real)))))≤b n ∧
      cNorm (ofReal (gaussianMonomial j (u*(x-((n+1 : Nat) : Real)))))≤b n := by
  let M := Real.abs l+Real.abs r
  let q := Real.exp (-2*u)
  let C := 3*Real.exp (2*u*M)
  have qp : 0<q := Real.exp_pos _
  have ql : q<1 := by
    have := Real.exp_strictMono (show -2*u<0 by grind only); rw [Real.exp_zero] at this; exact this
  have Cp : 0≤C := Preorder.le_of_lt (OrderedRing.mul_pos (show (0:Real)<3 by grind only) (Real.exp_pos _))
  have geo := (hasSum_geometric (z:=ofReal q) (by rw [cNorm_ofReal_nonneg (Preorder.le_of_lt qp)]; exact ql)).mul_left (ofReal C)
  refine ⟨fun n => C*q^n,⟨_,by simpa only [ofReal_mul,ofReal_pow] using geo⟩,
    fun n => OrderedRing.mul_nonneg Cp (Preorder.le_of_lt (Real.pow_pos_of_pos qp n)),fun n x lx xr => ?_⟩
  have ll := (Real.abs_le_iff l _).mp (IsPreorder.le_refl _)
  have rr := (Real.abs_le_iff r _).mp (IsPreorder.le_refl _)
  have lo : -M≤x := by have := Real.abs_nonneg r; dsimp [M]; grind only
  have hi : x≤M := by have := Real.abs_nonneg l; dsimp [M]; grind only
  have epow (k : Nat) : Real.exp (-2*u*(k : Real))=q^k := by
    induction k with
    | zero => rw [Semiring.natCast_zero,Semiring.mul_zero,Real.exp_zero,Semiring.pow_zero]
    | succ k ih =>
      rw [Semiring.natCast_succ,show -2*u*((k:Real)+1)= -2*u*(k:Real)+(-2*u) by grind only,Real.exp_add,ih,Semiring.pow_succ]
  have decay (y : Real) (h : u*((n:Real)-M)≤Real.abs y) : cNorm (ofReal (gaussianMonomial j y))≤C*q^n := by
    have ex := Real.exp_mono (show -2*Real.abs y ≤ 2*u*M + (-2*u*(n:Real)) by grind only)
    rw [Real.exp_add,epow] at ex
    have m := OrderedRing.mul_le_mul_of_nonneg_left ex (show (0:Real)≤3 by grind only)
    have g := gaussian_abs_decay j y
    dsimp only [C]; grind only
  constructor
  · apply decay
    have h := (Real.abs_le_iff (u*(x+(n:Real))) _).mp (IsPreorder.le_refl _)
    have p := OrderedRing.mul_le_mul_of_nonneg_left lo (Preorder.le_of_lt up)
    grind only
  · apply decay
    have h := (Real.abs_le_iff (u*(x-((n+1:Nat):Real))) _).mp (IsPreorder.le_refl _)
    have p := OrderedRing.mul_le_mul_of_nonneg_left hi (Preorder.le_of_lt up)
    rw [Semiring.natCast_succ] at h ⊢
    grind only

/-- Integer-lattice periodization of the scaled even or odd Gaussian. -/
noncomputable def gaussianPeriod (j : Fin 2) (u x : Real) : Complex :=
  tsum (fun m : Int => ofReal (gaussianMonomial j (u*(x+(m : Real)))))

theorem gaussian_lattice_sums (j : Fin 2) {u : Real} (up : 0<u) (x : Real) :
    HasSum (fun m : Int => ofReal (gaussianMonomial j (u*(x+(m : Real))))) (gaussianPeriod j u x) ∧
    HasSum (fun n : Nat => ofReal (gaussianMonomial j (u*(x+(n : Real))))+
      ofReal (gaussianMonomial j (u*(x-((n+1 : Nat) : Real)))) ) (gaussianPeriod j u x) := by
  obtain ⟨b,hb,_,bound⟩ := gaussian_lattice_majorant j up x x
  let f := fun m : Int => ofReal (gaussianMonomial j (u*(x+(m : Real))))
  have p : Summable (fun n : Nat => f (Int.ofNat n)) := by
    apply summable_of_norm_le (b:=b) _ hb
    intro n
    change cNorm (ofReal (gaussianMonomial j (u*(x+((n:Int):Real)))))≤b n
    rw [Ring.intCast_natCast]; exact (bound n x (IsPreorder.le_refl _) (IsPreorder.le_refl _)).1
  have eq (n : Nat) : x+(Int.negSucc n : Real)=x-((n+1 : Nat) : Real) := by
    change x+((-((n:Int)+1):Int):Real)=_
    rw [Ring.intCast_negSucc,Semiring.natCast_succ]; grind only
  have m : Summable (fun n : Nat => f (Int.negSucc n)) := by
    apply summable_of_norm_le (b:=b) _ hb
    intro n; dsimp only [f]; rw [eq]
    exact (bound n x (IsPreorder.le_refl _) (IsPreorder.le_refl _)).2
  obtain ⟨P,ps⟩ := p; obtain ⟨M,ms⟩ := m
  have full := hasSum_integers (f:=f) ps ms
  change HasSum f (tsum f) ∧ HasSum _ (tsum f)
  rw [full.tsum_eq]
  refine ⟨full,(ps.add ms).congrFun (fun n => ?_)⟩
  dsimp only [f]; rw [eq]
  change ofReal (gaussianMonomial j (u*(x+((n:Int):Real))))+_ = _
  rw [Ring.intCast_natCast]

theorem gaussianPeriod_periodic (j : Fin 2) {u : Real} (up : 0<u) (x : Real) (k : Int) :
    gaussianPeriod j u (x+(k : Real))=gaussianPeriod j u x := by
  apply HasSum.tsum_eq
  apply ((gaussian_lattice_sums j up x).1.integer_shift k).congrFun
  intro m; rw [Ring.intCast_add]; congr 3; grind only

theorem gaussianPeriod_modulated_uniform (j : Fin 2) {u : Real} (up : 0<u) (a b : Real) (k : Int)
    (ε : Real) (ep : 0<ε) : ∃ N : Nat, ∀ n, N≤n → ∀ x, a≤x → x≤b →
      cNorm (fourierWave ((k : Real)*x)*gaussianPeriod j u x-
        latticeBlock (fun t => fourierWave ((k : Real)*t)*ofReal (gaussianMonomial j (u*t))) n x)≤ε := by
  obtain ⟨B,bs,bn,bound⟩ := gaussian_lattice_majorant j up a b
  let f := fun x : Real => fourierWave ((k : Real)*x)*ofReal (gaussianMonomial j (u*x))
  let F := fun (n : Nat) x => f (x+(n:Real))+f (x-((n+1:Nat):Real))
  have sum := (hasSum_tsum_of_summable bs).add (hasSum_tsum_of_summable bs)
  have major : Summable (fun n => ofReal (B n+B n)) := ⟨_,by simpa only [ofReal_add] using sum⟩
  have dom (n : Nat) (x : Real) (ax : a≤x) (xb : x≤b) : cNorm (F n x)≤B n+B n := by
    have h := bound n x ax xb
    have t := cNorm_add_le (f (x+(n:Real))) (f (x-((n+1:Nat):Real)))
    dsimp only [f] at t
    simp only [cNorm_mul,fourierWave_norm,Semiring.one_mul] at t
    exact IsPreorder.le_trans _ _ _ t (by grind only)
  obtain ⟨N,S⟩ := uniform_range_sum major (fun n => by have := bn n; grind only) dom ε ep
  refine ⟨N,fun n hn x ax xb => ?_⟩
  have phase (t : Real) (m : Int) : fourierWave ((k : Real)*(t+(m : Real)))=fourierWave ((k : Real)*t) := by
    rw [Semiring.left_distrib,← Ring.intCast_mul,fourierWave_period]
  have plus (i : Nat) : fourierWave ((k:Real)*(x+(i:Real)))=fourierWave ((k:Real)*x) := by
    simpa only [Ring.intCast_natCast] using phase x (i:Int)
  have minus (i : Nat) : fourierWave ((k:Real)*(x-((i+1:Nat):Real)))=fourierWave ((k:Real)*x) := by
    have h := phase x (Int.negSucc i)
    change fourierWave ((k:Real)*(x+((-((i:Int)+1):Int):Real)))=_ at h
    rw [Ring.intCast_negSucc] at h
    simpa only [Semiring.natCast_succ,Ring.sub_eq_add_neg] using h
  have H := (gaussian_lattice_sums j up x).2.mul_left (fourierWave ((k:Real)*x))
  have eq (i : Nat) : fourierWave ((k:Real)*x)*(ofReal (gaussianMonomial j (u*(x+(i:Real))))+
      ofReal (gaussianMonomial j (u*(x-((i+1:Nat):Real)))))=F i x := by
    dsimp only [F,f]; rw [plus,minus,Semiring.left_distrib]
  have hh := (H.congrFun eq).tsum_eq
  have applied := S n hn x ax xb
  rwa [hh] at applied

/-- The Fourier coefficients of the Gaussian periodization are its sampled
    whole-line Fourier transform, with the full positive dilation factor. -/
theorem gaussianPeriod_coefficient (j : Fin 2) {u : Real} (up : 0<u) (k : Int) (a : Real) :
    HasIntegralOn (fun x => fourierWave ((k:Real)*x)*gaussianPeriod j u x) a (a+1)
      ((ofReal u)⁻¹*((-I)^j.val*gaussianMass*ofReal (gaussianMonomial j (-(k:Real)/u)))) := by
  apply integral_periodize_of_uniform (f:=fun t => fourierWave ((k:Real)*t)*ofReal (gaussianMonomial j (u*t)))
  · have H := ((gaussian_fourier_mass j (-(k:Real)/u)).comp_pos_scale up).mul_left ((ofReal u)⁻¹)
    have un : ofReal u≠0 := by intro e; have q := congrArg Complex.re e; change u=0 at q; grind only
    have P := Field.div_mul_cancel (x:= -(k:Real)) (Preorder.ne_of_gt up)
    have fn : (fun x : Real => (ofReal u)⁻¹*(ofReal u*(fourierWave (-((-(k:Real)/u)*(u*x)))*ofReal (gaussianMonomial j (u*x))))) =
        fun x => fourierWave ((k:Real)*x)*ofReal (gaussianMonomial j (u*x)) := by
      funext x
      rw [show -((-(k:Real)/u)*(u*x))=(k:Real)*x by grind only,← Semiring.mul_assoc,Field.inv_mul_cancel un,Semiring.one_mul]
    rwa [fn] at H
  · exact gaussianPeriod_modulated_uniform j up a (a+1) k

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

attribute [local instance] Classical.propDecidable

private theorem re_sum_nonneg {I : Type} {a : I → Complex} {v : Complex}
    (pos : ∀ i, 0≤(a i).re) (hs : HasSum a v) : 0≤v.re := by
  by_cases ok : 0≤v.re
  · exact ok
  obtain ⟨K,near⟩ := hs (-v.re) (by grind only)
  obtain ⟨J,nd,all⟩ := exists_nodup_cover K
  have bound := near J nd all
  have finite (L : List I) : 0≤(sumOver a L).re := by
    induction L with
    | nil => exact IsPreorder.le_refl _
    | cons x xs ih => change 0≤(a x+sumOver a xs).re; rw [add_re]; have := pos x; grind only
  have := re_le_cNorm (sumOver a J-v)
  rw [sub_re] at this
  have := finite J
  grind only

/-- The de la Vallée Poussin polynomial on the complex unit circle. -/
theorem three_four_one_nonneg {z : Complex} (norm : cNorm z=1) :
    0 ≤ 3 + 4*z.re + (z*z).re := by
  have square := cNorm_sq z
  rw [norm,Semiring.one_mul] at square
  unfold normSq at square
  rw [mul_re]
  have pos : 0 ≤ (1+z.re)^2 := OrderedRing.sq_nonneg
  grind only

private noncomputable def mangoldtTerm {M : Nat} (χ : DirichletChar M) (s : Complex) (k : Nat) : Complex :=
  dirichletTerm (fun n => χ (n:Int)*ofReal (vonMangoldt n)) s k

private theorem mangoldt_three_four_one_term {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    (σ : Real) (u : Complex) (hu : u.re=0) (k : Nat) :
    0 ≤ (3*mangoldtTerm (1 : DirichletChar M) (ofReal σ) k +
      4*mangoldtTerm χ (ofReal σ+u) k + mangoldtTerm (χ*χ) (ofReal σ+(u+u)) k).re := by
  let n := k+1
  let phase := cpow (n:Real) (-u)
  let z := χ (n:Int)*phase
  let weight := vonMangoldt n * Real.exp (-σ*Real.log (n:Real))
  have wp : 0≤weight := OrderedRing.mul_nonneg (vonMangoldt_nonneg n) (Preorder.le_of_lt (Real.exp_pos _))
  have ph : cNorm phase=1 := by
    unfold phase cpow
    rw [cNorm_exp,mul_re,neg_re,hu,ofReal_im,show -(0:Real)=0 by grind only,Semiring.zero_mul,Semiring.mul_zero,
      show (0:Real)-0=0 by grind only, Real.exp_zero] <;> grind only
  have base : cpow (n:Real) (-(ofReal σ))=ofReal (Real.exp (-σ*Real.log (n:Real))) := by
    unfold cpow
    rw [show -(ofReal σ)*ofReal (Real.log (n:Real))=ofReal (-σ*Real.log (n:Real)) by ton_prove,exp_ofReal]
  have t₁ : cpow (n:Real) (-(ofReal σ+u))=cpow (n:Real) (-(ofReal σ))*phase := by
    rw [show -(ofReal σ+u)= -(ofReal σ)+ -u by grind only,cpow_add]
  have t₂ : cpow (n:Real) (-(ofReal σ+(u+u)))=cpow (n:Real) (-(ofReal σ))*(phase*phase) := by
    rw [show -(ofReal σ+(u+u))= -(ofReal σ)+ (-u+ -u) by grind only,cpow_add,cpow_add]
  unfold mangoldtTerm dirichletTerm
  change 0 ≤ (3*((1 : DirichletChar M) (n:Int)*ofReal (vonMangoldt n)*cpow (n:Real) (-(ofReal σ))) +
    4*(χ (n:Int)*ofReal (vonMangoldt n)*cpow (n:Real) (-(ofReal σ+u))) +
    (χ*χ) (n:Int)*ofReal (vonMangoldt n)*cpow (n:Real) (-(ofReal σ+(u+u)))).re
  rw [t₁,t₂,base,DirichletChar.mul_apply,DirichletChar.one_apply]
  by_cases co : (n:Int).natAbs.Coprime M
  · rw [ite_eq_left co]
    have norm : cNorm z=1 := by unfold z; rw [cNorm_mul,DirichletChar.norm_eq_one_of_coprime hM χ n co,ph,Semiring.one_mul]
    have eq : 3*(1*ofReal (vonMangoldt n)*ofReal (Real.exp (-σ*Real.log (n:Real)))) +
        4*(χ (n:Int)*ofReal (vonMangoldt n)*(ofReal (Real.exp (-σ*Real.log (n:Real)))*phase))+
        χ (n:Int)*χ (n:Int)*ofReal (vonMangoldt n)*(ofReal (Real.exp (-σ*Real.log (n:Real)))*(phase*phase))
        = ofReal weight*(3+4*z+z*z) := by dsimp only [z,weight]; rw [ofReal_mul]; grind only
    rw [eq,mul_re,ofReal_re,ofReal_im,Semiring.zero_mul,add_re,add_re,mul_re]
    change 0 ≤ weight * (3+(4*z.re-0*z.im)+(z*z).re)-0
    have := OrderedRing.mul_nonneg wp (three_four_one_nonneg norm)
    grind only
  · rw [ite_eq_right co,χ.zero_of_nonunit _ co]
    simp only [Semiring.zero_mul,Semiring.mul_zero,Semiring.add_zero,zero_re]; exact IsPreorder.le_refl _

/-- Nonnegative logarithmic-derivative combination to the right of one. -/
theorem logDeriv_three_four_one {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    {σ : Real} (right : 1<σ) (u : Complex) (hu : u.re=0) :
    let v (ψ : DirichletChar M) (s : Complex) :=
      (if ψ=1 then (1:Complex) else 0)/(s-1)-logDeriv (entireL ψ) s
    0 ≤ (3*v 1 (ofReal σ)+4*v χ (ofReal σ+u)+v (χ*χ) (ofReal σ+(u+u))).re := by
  let h₀ := LSeriesHasSum_mul_vonMangoldt hM (1 : DirichletChar M) (s:=ofReal σ) right
  have h₁ := LSeriesHasSum_mul_vonMangoldt hM χ (s:=ofReal σ+u) (by rw [add_re,ofReal_re,hu]; grind only)
  have h₂ := LSeriesHasSum_mul_vonMangoldt hM (χ*χ) (s:=ofReal σ+(u+u)) (by rw [add_re,ofReal_re,add_re,hu]; grind only)
  exact re_sum_nonneg (mangoldt_three_four_one_term hM χ σ u hu) ((((show HasSum _ _ from h₀).mul_left 3).add ((show HasSum _ _ from h₁).mul_left 4)).add h₂)


noncomputable def mangoldtValue {M : Nat} (χ : DirichletChar M) (s : Complex) :=
  (if χ=1 then (1:Complex) else 0)/(s-1)-logDeriv (entireL χ) s

noncomputable def principalPole {M : Nat} (χ : DirichletChar M) (z : Complex) : Complex :=
  if χ=1 ∧ z=1 then 1 else 0

private theorem scaled_pole {M : Nat} (χ : DirichletChar M) (z : Complex) {ε : Real} (ep : 0<ε) :
    ∃ δ : Real, 0<δ ∧ ∀ x : Real, 0<x → x<δ →
      cNorm (ofReal x*((if χ=1 then (1:Complex) else 0)/(z+ofReal x-1))-principalPole χ z)<ε := by
  classical
  by_cases princ : χ=1
  · rw [ite_eq_left princ]
    by_cases pole : z=1
    · refine ⟨1,by grind only,fun x hp _ => ?_⟩
      have xn : ofReal x≠0 := by intro e; have h := congrArg re e; change x=0 at h; grind only
      rw [principalPole,ite_eq_left ⟨princ,pole⟩,pole,show (1:Complex)+ofReal x-1=ofReal x by grind only,
        Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel xn,show (1:Complex)-1=0 by grind only,cNorm_zero]
      exact ep
    · let a := cNorm (z-1)
      have ap : 0<a := by
        have h := cNorm_nonneg (z-1)
        have hn : z-1≠0 := fun e => pole (by grind only)
        have nz : cNorm (z-1)≠0 := fun eq => hn ((cNorm_eq_zero_iff _).mp eq)
        dsimp [a]; grind only
      obtain ⟨δ,dp,d₁,d₂⟩ := common_radius (show 0<a/2 by grind only) (show 0<ε*(a/2) by
        exact OrderedRing.mul_pos ep (by grind only))
      refine ⟨δ,dp,fun x xp xd => ?_⟩
      let b := cNorm (z+ofReal x-1)
      have tri := cNorm_add_le (z+ofReal x-1) (-(ofReal x))
      rw [show z+ofReal x-1+ -(ofReal x)=z-1 by grind only,cNorm_neg,
        cNorm_ofReal_nonneg (Preorder.le_of_lt xp)] at tri
      change a≤b+x at tri
      have lower : a/2 < b := by grind only
      have bp : 0<b := by grind only
      have small := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt lower) (Preorder.le_of_lt ep)
      have cover : x<ε*b := by grind only
      have norm : cNorm (ofReal x*(1/(z+ofReal x-1)))=x*b⁻¹ := by
        rw [Field.div_eq_mul_inv,Semiring.one_mul,cNorm_mul,cNorm_inv,cNorm_ofReal_nonneg (Preorder.le_of_lt xp)]
      rw [principalPole,ite_eq_right (fun h => pole h.2),show ofReal x*(1/(z+ofReal x-1))-0=ofReal x*(1/(z+ofReal x-1)) by grind only,norm]
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right bp).mp
      rw [Semiring.mul_assoc,CommSemiring.mul_comm b⁻¹ b,Field.mul_inv_cancel (Preorder.ne_of_gt bp),Semiring.mul_one]
      exact cover
  · refine ⟨1,by grind only,fun _ _ _ => ?_⟩
    rw [ite_eq_right princ,principalPole,ite_eq_right (fun h => princ h.1),Field.div_eq_mul_inv,
      Semiring.zero_mul,Semiring.mul_zero,show (0:Complex)-0=0 by grind only,cNorm_zero]
    exact ep

theorem scaled_mangoldt_limit {M : Nat} (χ : DirichletChar M) (z : Complex)
    {n : Nat} (order : HasAnalyticOrderAt (entireL χ) z n) {ε : Real} (ep : 0<ε) :
    ∃ δ : Real, 0<δ ∧ ∀ x : Real, 0<x → x<δ →
      cNorm (ofReal x*mangoldtValue χ (z+ofReal x) - (principalPole χ z - (n:Complex)))<ε := by
  have e₂ : 0<ε/2 := by grind only
  obtain ⟨a,ap,nearA⟩ := scaled_pole χ z e₂
  obtain ⟨b,bp,nearB⟩ := order.tendsto_sub_mul_logDeriv _ e₂
  obtain ⟨d,dp,da,db⟩ := common_radius ap bp
  refine ⟨d,dp,fun x xp xd => ?_⟩
  have w : z+ofReal x≠z := by intro eq; have := congrArg re eq; simp only [add_re,ofReal_re] at this; grind only
  have diff : z+ofReal x-z=ofReal x := by grind only
  have na := nearA x xp (by grind only)
  have nb := nearB _ w (by rw [diff,cNorm_ofReal_nonneg (Preorder.le_of_lt xp)]; grind only)
  rw [diff] at nb
  let A := ofReal x*((if χ=1 then (1:Complex) else 0)/(z+ofReal x-1))-principalPole χ z
  let B := ofReal x*logDeriv (entireL χ) (z+ofReal x)-(n:Complex)
  have tri := cNorm_add_le A (-B)
  rw [cNorm_neg] at tri
  have eq : ofReal x*mangoldtValue χ (z+ofReal x)-(principalPole χ z-(n:Complex))= A+ -B := by
    unfold A B mangoldtValue; grind only
  rw [eq]; change cNorm A<ε/2 at na; change cNorm B<ε/2 at nb; grind only

private theorem finite_order_on_one {M : Nat} (hM : 0<M) (χ : DirichletChar M) (z : Complex) (line : z.re=1)
    (hol : AnalyticAt (entireL χ) z) : ∃ n, HasAnalyticOrderAt (entireL χ) z n := by
  apply hol.exists_order_of_not_locallyZero
  rintro ⟨r,rp,near⟩
  let x := r/2
  have xp : 0<x := by dsimp only [x]; grind only
  have right : 1<(z+ofReal x).re := by rw [add_re,ofReal_re,line]; grind only
  apply entireL_ne_zero_of_one_lt_re hM χ right
  apply near
  rw [show z+ofReal x-z=ofReal x by grind only,cNorm_ofReal_nonneg (Preorder.le_of_lt xp)]
  dsimp only [x]; grind only


/-- At the boundary of absolute convergence the multiplicities obey the
de la Vallée Poussin inequality, including all principal pole contributions. -/
theorem boundary_order_three_four_one {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    (u : Complex) (hu : u.re=0) {a b c : Nat}
    (ha : HasAnalyticOrderAt (entireL (1 : DirichletChar M)) 1 a)
    (hb : HasAnalyticOrderAt (entireL χ) (1+u) b)
    (hc : HasAnalyticOrderAt (entireL (χ*χ)) (1+(u+u)) c) :
    (3 : Real)*a + 4*b + c ≤
      3 + 4*(principalPole χ (1+u)).re + (principalPole (χ*χ) (1+(u+u))).re := by
  let R := 3+4*(principalPole χ (1+u)).re+(principalPole (χ*χ) (1+(u+u))).re
  let L := (3:Real)*a + 4*b+c
  by_cases done : L≤R
  · exact done
  let ε := (L-R)/16
  have ep : 0<ε := by dsimp only [ε]; grind only
  obtain ⟨da,ap,A⟩ := scaled_mangoldt_limit _ _ ha ep
  obtain ⟨db,bp,B⟩ := scaled_mangoldt_limit _ _ hb ep
  obtain ⟨dc,cp,C⟩ := scaled_mangoldt_limit _ _ hc ep
  obtain ⟨p,pp,pa,pb⟩ := common_radius ap bp
  obtain ⟨q,qp,qa,qc⟩ := common_radius pp cp
  let x := q/2
  have xp : 0<x := by dsimp only [x]; grind only
  have xq : x<q := by dsimp only [x]; grind only
  have ea := A x xp (by grind only)
  have eb := B x xp (by grind only)
  have ec := C x xp (by grind only)
  have near {v w : Complex} (h : cNorm (ofReal x*v-w)<ε) : x*v.re < w.re+ε := by
    have e := re_le_cNorm (ofReal x*v-w)
    rw [sub_re,mul_re,ofReal_re,ofReal_im] at e
    grind only
  have oa := near ea
  have ob := near eb
  have oc := near ec
  rw [principalPole,ite_eq_left ⟨rfl,rfl⟩,sub_re,one_re] at oa
  rw [sub_re] at ob oc
  let va := mangoldtValue (1 : DirichletChar M) (1+ofReal x)
  let vb := mangoldtValue χ ((1+u)+ofReal x)
  let vc := mangoldtValue (χ*χ) ((1+(u+u))+ofReal x)
  change x*va.re < 1-(a:Real)+ε at oa
  change x*vb.re < (principalPole χ (1+u)).re-(b:Real)+ε at ob
  change x*vc.re < (principalPole (χ*χ) (1+(u+u))).re-(c:Real)+ε at oc
  have pos := logDeriv_three_four_one hM χ (σ:=1+x) (by grind only) u hu
  have es : ofReal (1+x)=1+ofReal x := ofReal_add 1 x
  change 0≤(3*mangoldtValue (1 : DirichletChar M) (ofReal (1+x))+
    4*mangoldtValue χ (ofReal (1+x)+u)+mangoldtValue (χ*χ) (ofReal (1+x)+(u+u))).re at pos
  rw [es,show 1+ofReal x+u=1+u+ofReal x by grind only,
    show 1+ofReal x+(u+u)=1+(u+u)+ofReal x by grind only] at pos
  change 0≤(3*va+4*vb+vc).re at pos
  simp only [add_re,mul_re] at pos
  change 0 ≤ 3*va.re-0*va.im+(4*vb.re-0*vb.im)+vc.re at pos
  have scale := OrderedRing.mul_nonneg (Preorder.le_of_lt xp) pos
  dsimp only [ε,L,R] at *
  grind only

/-- A zero on the line Re(s)=1 forces s=1 and the character to be real.
The analytic hypotheses are local at the three arguments of the inequality. -/
private theorem entireL_ne_zero_on_one_of_analytic {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    (s : Complex) (line : s.re=1) (ordinary : s≠1 ∨ χ*χ≠1)
    (ha : AnalyticAt (entireL (1 : DirichletChar M)) 1)
    (hb : AnalyticAt (entireL χ) s)
    (hc : AnalyticAt (entireL (χ*χ)) (1+(s-1+(s-1)))) : entireL χ s≠0 := by
  classical
  let u := s-1
  have hu : u.re=0 := by dsimp only [u]; rw [sub_re,line,one_re]; grind only
  have z : 1+u=s := by dsimp only [u]; grind only
  obtain ⟨a,A⟩ := finite_order_on_one hM (1 : DirichletChar M) 1 rfl ha
  obtain ⟨b,B⟩ := finite_order_on_one hM χ s line hb
  obtain ⟨c,C⟩ := finite_order_on_one hM (χ*χ) (1+(u+u)) (by rw [add_re,add_re,hu,one_re]; grind only) hc
  intro zero
  have bn : b≠0 := fun eq => B.zero_iff.mp eq zero
  have lb : 1≤(b:Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (show (1:Nat)≤b by omega))
  have pp : ¬(χ=1 ∧ 1+u=1) := by
    rintro ⟨rfl,es⟩
    have sq : (1 : DirichletChar M)*1=1 := by
      apply DirichletChar.ext; intro k
      rw [DirichletChar.mul_apply,DirichletChar.one_apply]; split <;> grind only
    exact ordinary.elim (fun sn => sn (z.symm.trans es)) (fun h => h sq)
  have pq : ¬(χ*χ=1 ∧ 1+(u+u)=1) := by
    rintro ⟨sq,eq⟩
    have eqs : s=1 := by dsimp only [u] at eq; grind only
    exact ordinary.elim (fun h => h eqs) (fun h => h sq)
  rw [←z] at B
  have bound := boundary_order_three_four_one hM χ u hu A B C
  rw [principalPole,ite_eq_right pp,principalPole,ite_eq_right pq,zero_re] at bound
  have ap : 0≤(a:Real) := OrderedRing.natCast_nonneg
  have cp : 0≤(c:Real) := OrderedRing.natCast_nonneg
  grind only


/-- The line Re(s)=1 is zero-free away from the exceptional real-character case at s=1. -/
theorem entireL_ne_zero_of_one_le_re_nonquadratic {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    {s : Complex} (right : 1≤s.re) (ordinary : s≠1 ∨ χ*χ≠1) : entireL χ s≠0 := by
  by_cases strict : 1<s.re
  · exact entireL_ne_zero_of_one_lt_re hM χ strict
  have line : s.re=1 := by grind only
  apply entireL_ne_zero_on_one_of_analytic hM χ s line ordinary
  · exact analyticAt_entireL_of_pos_re hM _ (show (0:Real)<1 by grind only)
  · exact analyticAt_entireL_of_pos_re hM _ (by grind only)
  · apply analyticAt_entireL_of_pos_re hM
    simp only [add_re,sub_re,one_re,line]; grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

/-- The nonzero Dirichlet series on the right excludes a zero germ anywhere
in the connected half-plane of Euler subtraction. -/
theorem entireL_hasOrder_of_pos_re {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    {z : Complex} (zp : 0<z.re) :
    HasAnalyticOrderAt (entireL χ) z (analyticOrderNatAt (entireL χ) z) := by
  have analytic : AnalyticOn (entireL χ) (fun w => 0<w.re) := fun _ p => analyticAt_entireL_of_pos_re hM χ p
  have nonflat : ¬ LocallyZeroAt (entireL χ) z := by
    intro flat
    apply entireL_ne_zero_of_one_lt_re hM χ (s:=ofReal 2) (by rw [ofReal_re]; grind only)
    exact identity_on_halfPlane analytic zp flat _ (by rw [ofReal_re]; grind only)
  obtain ⟨n,order⟩ := (analytic z zp).exists_order_of_not_locallyZero nonflat
  rwa [order.order_eq]

/-- The scaled logarithmic derivative tends to the zero multiplicity throughout
the positive half-plane. -/
theorem tendsto_sub_mul_logDeriv_entireL_of_pos_re {M : Nat} (hM : 0<M) (χ : DirichletChar M)
    {z : Complex} (zp : 0<z.re) :
    (analyticOrderNatAt (entireL χ) z = 0 ↔ entireL χ z ≠ 0) ∧
    ∀ ε : Real, 0<ε → ∃ δ : Real, 0<δ ∧ ∀ w : Complex, w≠z → cNorm (w-z)<δ →
      cNorm ((w-z)*logDeriv (entireL χ) w-(analyticOrderNatAt (entireL χ) z : Complex))<ε := by
  have order := entireL_hasOrder_of_pos_re hM χ zp
  exact ⟨order.zero_iff,order.tendsto_sub_mul_logDeriv⟩

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

private abbrev ContinuousRealAt (f : Real → Complex) (x : Real) :=
  ∀ ε : Real, 0<ε → ∃ d : Real, 0<d ∧ ∀ t, Real.abs (t-x)<d → cNorm (f t-f x)<ε

private theorem continuousRealAt_add {f g : Real → Complex} {x : Real}
    (F : ContinuousRealAt f x) (G : ContinuousRealAt g x) : ContinuousRealAt (fun t => f t+g t) x := by
  intro ε he
  have ep : 0<ε/2 := by grind only
  obtain ⟨r,rp,rf⟩ := F _ ep
  obtain ⟨s,sp,sf⟩ := G _ ep
  obtain ⟨d,dp,dr,ds⟩ := common_radius rp sp
  refine ⟨d,dp,fun t td => ?_⟩
  have h := cNorm_add_le (f t-f x) (g t-g x)
  have a := rf t (by grind only); have b := sf t (by grind only)
  rw [show f t-f x+(g t-g x)=f t+g t-(f x+g x) by grind only] at h; grind only

private theorem continuousRealAt_mul_left {f : Real → Complex} {x : Real} (F : ContinuousRealAt f x) (c : Complex) :
    ContinuousRealAt (fun t => c*f t) x := by
  intro ε he
  obtain ⟨ep,small⟩ := scale_tolerance_choice (cNorm_nonneg c) he
  obtain ⟨d,dp,near⟩ := F _ ep
  refine ⟨d,dp,fun t e => ?_⟩
  have p := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt (near t e)) (cNorm_nonneg c)
  rw [show c*f t-c*f x=c*(f t-f x) by grind only,cNorm_mul]; grind only

private theorem continuousRealAt_of_approx {f : Real → Complex} (x : Real)
    (approx : ∀ ε : Real, 0<ε → ∃ g : Real → Complex, ContinuousRealAt g x ∧
      ∀ t, x-1≤t → t≤x+1 → cNorm (f t-g t)≤ε) : ContinuousRealAt f x := by
  intro ε he
  have ep : 0<ε/4 := by grind only
  obtain ⟨g,c,bound⟩ := approx _ ep
  obtain ⟨r,rp,near⟩ := c _ ep
  obtain ⟨d,dp,dr,d1⟩ := common_radius rp (show (0:Real)<1 by grind only)
  refine ⟨d,dp,fun t td => ?_⟩
  have range := (Real.abs_lt_iff (t-x) d).mp td
  have t0 := bound t (by grind only) (by grind only)
  have x0 := bound x (by grind only) (by grind only)
  have tg := near t (by grind only)
  have h₁ := cNorm_add_le (f t-g t) (g t-g x)
  rw [show f t-g t+(g t-g x)=f t-g x by grind only] at h₁
  have h₂ := cNorm_add_le (f t-g x) (-(f x-g x))
  rw [show f t-g x+ -(f x-g x)=f t-f x by grind only,cNorm_neg] at h₂
  grind only

private theorem continuousRealAt_lipschitz {f : Real → Real} (hf : Real.LocallyLipschitz f) (x : Real) :
    ContinuousRealAt (fun t => ofReal (f t)) x := by
  obtain ⟨L,Lp,lip⟩ := hf (x-1) (x+1) (by grind only)
  intro ε he
  obtain ⟨ep,small⟩ := scale_tolerance_choice Lp he
  obtain ⟨d,dp,de,d1⟩ := common_radius ep (show (0:Real)<1 by grind only)
  refine ⟨d,dp,fun t td => ?_⟩
  have dist := (Real.abs_lt_iff _ _).mp td
  have bound := OrderedRing.mul_le_mul_of_nonneg_left (show Real.abs (t-x)≤d by grind only) Lp
  have step := OrderedRing.mul_le_mul_of_nonneg_left de Lp
  rw [← ofReal_sub,cNorm_ofReal,Real.abs_lt_iff]
  by_cases p : x≤t
  · have near := lip x t (by grind only) p (by grind only)
    rw [Real.abs_of_nonneg (show 0≤t-x by grind only)] at bound; grind only
  · have near := lip t x (by grind only) (by grind only) (by grind only)
    rw [Real.abs_of_neg (show t-x<0 by grind only)] at bound; grind only

private theorem gaussianShift_continuous (j : Fin 2) (u v x : Real) :
    ContinuousRealAt (fun t => ofReal (gaussianMonomial j (u*(t+v)))) x := by
  apply continuousRealAt_lipschitz
  let z := fun t : Real => u*(t+v)
  have A : Real.LocallyLipschitz z := (Real.LocallyLipschitz.id.add (Real.LocallyLipschitz.const v)).scale u
  have square : Real.LocallyLipschitz (fun t => z t^2) := by
    simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using A.mul A
  have G := (square.scale (-Real.pi)).exp
  by_cases h : j.val=0
  · simpa only [gaussianMonomial,h,Semiring.pow_zero,Semiring.one_mul,z] using G
  have j1 : j.val=1 := by have := j.isLt; omega
  simpa only [gaussianMonomial,j1,Semiring.pow_one,z] using A.mul G

private theorem fourierWave_rate (k : Int) :
    ∃ s : Complex, (k≠0 → s≠0) ∧ ∀ x : Real, fourierWave ((k:Real)*x)=exp (s*ofReal x) := by
  let s := I*ofReal (2*Real.pi*(k:Real))
  refine ⟨s,fun nk e => ?_,fun x => ?_⟩
  · have kR : (k:Real)≠0 := by
      intro eq
      have eqQ := Real.ofRat_inj.mp (show Real.ofRat (k:Rat)=Real.ofRat 0 from eq)
      apply nk; exact_mod_cast eqQ
    have im := congrArg Complex.im e
    change 0*0+1*(2*Real.pi*(k:Real))=0 at im
    have pp : 2*Real.pi≠0 := by have := Real.pi_gt_three; grind only
    have inv := Field.mul_inv_cancel pp
    grind only
  · unfold fourierWave; congr 1
    rw [show 2*Real.pi*((k:Real)*x)=(2*Real.pi*(k:Real))*x by grind only,ofReal_mul]
    dsimp only [s]; grind only

private theorem wave_continuous (k : Int) (x : Real) : ContinuousRealAt (fun t => fourierWave ((k:Real)*t)) x := by
  obtain ⟨s,_,h⟩ := fourierWave_rate k
  have analytic := (analyticAt_exp (s*ofReal x+0)).comp_affine s 0
  intro ε he
  obtain ⟨d,dp,small⟩ := analytic.continuousAt ε he
  refine ⟨d,dp,fun t ht => ?_⟩
  have near := small (ofReal t) (by rwa [← ofReal_sub,cNorm_ofReal])
  simpa only [h,Semiring.add_zero] using near

/-- Exact orthogonality of continuous additive characters integrated over one period. -/
theorem integral_fourierWave_integer (k : Int) (a : Real) :
    HasIntegralOn (fun x => fourierWave ((k:Real)*x)) a (a+1) (if k=0 then 1 else 0) := by
  have ab : a≤a+1 := by grind only
  by_cases kz : k=0
  · subst k
    simpa only [Ring.intCast_zero,Semiring.zero_mul,fourierWave_zero,ite_true,show a+1-a=1 by grind only,
      show ofReal 1=(1:Complex) from rfl,Semiring.one_mul] using hasIntegralOn_const ab (1:Complex)
  obtain ⟨s,s0,wave⟩ := fourierWave_rate k
  have z := s0 kz
  let W := fun x : Real => exp (s*ofReal x)
  have norm (x : Real) : cNorm (W x)=1 := by dsimp only [W]; rw [←wave,fourierWave_norm]
  have periodic : W (a+1)=W a := by
    dsimp only [W]; rw [← wave,← wave,show (k:Real)*(a+1)=(k:Real)*a+(k:Real) by grind only,fourierWave_period]
  have primitive : HasUniformDerivOn W (fun t => s*W t) a (a+1) := by
    intro η hp
    let S := cNorm s
    have sp : 0≤S := cNorm_nonneg _
    have ss := OrderedRing.mul_nonneg sp sp
    obtain ⟨rp,m1⟩ := scale_tolerance_choice sp (show (0:Real)<1 by grind only)
    obtain ⟨tp,m2⟩ := scale_tolerance_choice ss hp
    obtain ⟨d,dp,dr,dt⟩ := common_radius rp tp
    refine ⟨d,dp,fun x y _ _ _ _ near => ?_⟩
    let v := s*ofReal (y-x)
    let r := Real.abs (y-x)
    have vn : cNorm v=S*r := cNorm_mul _ _ |>.trans (by rw [cNorm_ofReal])
    have b1 := OrderedRing.mul_le_mul_of_nonneg_left (show r≤1/(S+1) by change Real.abs (y-x)≤_; grind only) sp
    have b2 := OrderedRing.mul_le_mul_of_nonneg_left (show r≤η/(S*S+1) by change Real.abs (y-x)≤_; grind only) ss
    have q := exp_sub_linear_le_sq (z:=v) (by rw [vn]; grind only)
    have p := OrderedRing.mul_le_mul_of_nonneg_right (show S*S*r≤η by grind only) (Real.abs_nonneg (y-x))
    change S*S*r*r≤η*r at p
    have split : W y=W x*exp v := by
      dsimp only [W,v]; rw [←exp_add,ofReal_sub]; congr 1; grind only
    rw [split,show W x*exp v-W x-ofReal (y-x)*(s*W x)=W x*(exp v-(1+v)) by dsimp [v]; grind only,
      cNorm_mul,norm,Semiring.one_mul]
    change _≤η*r
    rw [vn] at q; grind only
  have H := (ftc_of_uniform_deriv ab primitive).mul_left s⁻¹
  rw [periodic,show W a-W a=0 by grind only,Semiring.mul_zero] at H
  have eq (x : Real) : s⁻¹*(s*W x)=fourierWave ((k:Real)*x) := by rw [←Semiring.mul_assoc,Field.inv_mul_cancel z,Semiring.one_mul,wave]
  rw [ite_eq_right kz]; rwa [funext eq] at H

private theorem uniform_family_on {ι : Type} {f : ι → Real → Complex} {b : ι → Real} {l r : Real}
    (hb : Summable (fun i => ofReal (b i))) (bn : ∀ i, 0≤b i)
    (bd : ∀ i x, l≤x → x≤r → cNorm (f i x)≤b i) (ε : Real) (ep : 0<ε) :
    ∃ K : List ι, ∀ J : List ι, J.Nodup → K⊆J → ∀ x, l≤x → x≤r →
      cNorm (tsum (fun i => f i x)-sumOver (fun i => f i x) J)≤ε := by
  let A := fun i (t : Real) => if l≤t+l-1 ∧ t+l-1≤r then f i (t+l-1) else 0
  have estimate (i : ι) (t : Real) (_ : 0<t) : cNorm (A i t) ≤ b i*1 := by
    rw [Semiring.mul_one]; dsimp only [A]; split
    next h => exact bd i _ h.1 h.2
    next => rw [cNorm_zero]; exact bn i
  obtain ⟨K,good⟩ := weighted_subsum_bounds hb (g:=fun _ => 1) (fun _ _ => by grind only) estimate ε ep
  refine ⟨K,fun J nd sub x lx xr => ?_⟩
  let t := x-l+1
  have tp : 0<t := by dsimp [t]; grind only
  have eq : t+l-1=x := by dsimp [t]; grind only
  have B := good J nd sub t tp
  simp only [A,eq,lx,xr,true_and,ite_true,Semiring.mul_one] at B
  rwa [show tsum (fun i => f i x)-sumOver (fun i => f i x) J =
    -(sumOver (fun i => f i x) J-tsum (fun i => f i x)) by grind only,cNorm_neg]

private theorem majorant_bounds_tsum {ι : Type} {b : ι → Real} (n : ∀ i, 0≤b i)
    (summ : Summable (fun i => ofReal (b i))) :
    ∃ C : Real, ∀ f : ι → Complex, (∀ i, cNorm (f i)≤b i) → cNorm (tsum f)≤C := by
  obtain ⟨B,bound⟩ := subsums_bdd_of_summable n summ
  refine ⟨B+1,fun f h => ?_⟩
  obtain ⟨K,near⟩ := (hasSum_tsum_of_summable (summable_of_norm_le h summ)) 1 (by grind only)
  obtain ⟨J,nd,sub⟩ := exists_nodup_cover K
  have e := near J nd sub
  have s (L : List ι) : cNorm (sumOver f L)≤sumRealOver b L := by
    induction L with
    | nil => exact (cNorm_zero ▸ IsPreorder.le_refl _)
    | cons i L ih =>
      have tri := cNorm_add_le (f i) (sumOver f L)
      change _ ≤ b i+sumRealOver b L
      exact IsPreorder.le_trans _ _ _ tri (by have := h i; grind only)
  have bnd := bound J nd
  have x := s J
  have tr := cNorm_add_le (sumOver f J) (-(sumOver f J-tsum f))
  rw [show sumOver f J+ -(sumOver f J-tsum f)=tsum f by grind only,cNorm_neg] at tr
  grind only

/-- The Fourier series of an absolutely summable sequence of lattice coefficients. -/
noncomputable def latticeFourierSeries (c : Int → Complex) (x : Real) : Complex :=
  tsum (fun m : Int => c m*fourierWave ((m:Real)*x))

private theorem continuous_latticeFourierSeries {c : Int → Complex} (s : Summable (fun i => ofReal (cNorm (c i)))) (x : Real) :
    ContinuousRealAt (latticeFourierSeries c) x := by
  apply continuousRealAt_of_approx
  intro ε ep
  let f := fun (m : Int) (x : Real) => c m*fourierWave ((m:Real)*x)
  have bound (m : Int) (t : Real) (_ : x-1≤t) (_ : t≤x+1) : cNorm (f m t)≤cNorm (c m) := by
    dsimp only [f]; rw [cNorm_mul,fourierWave_norm,Semiring.mul_one]; exact IsPreorder.le_refl _
  obtain ⟨K,good⟩ := uniform_family_on s (fun _ => cNorm_nonneg _) bound ε ep
  obtain ⟨J,nd,sub⟩ := exists_nodup_cover K
  refine ⟨fun t => sumOver (fun i => f i t) J,?_,good J nd sub⟩
  clear good sub nd
  induction J with
  | nil => exact fun _ e => ⟨1,by grind only,fun _ _ => by change cNorm (0-0)<_; rw [show (0:Complex)-0=0 by grind only,cNorm_zero]; exact e⟩
  | cons i J ih =>
    apply continuousRealAt_add (continuousRealAt_mul_left (wave_continuous i x) (c i))
    exact ih

private theorem int_shift_in_unit_interval (x : Real) : ∃ i : Int, -1≤x+(i:Real) ∧ x+(i:Real)≤1 := by
  by_cases p : 0≤x
  · obtain ⟨l,r⟩ := Real.floor_spec x p
    change (Real.floor x:Real)≤x at l; change x<((Real.floor x+1:Nat):Real) at r
    refine ⟨-(Real.floor x : Int),?_⟩
    rw [Ring.intCast_neg,Ring.intCast_natCast,Semiring.natCast_succ] at *
    grind only
  · obtain ⟨l,r⟩ := Real.floor_spec (-x) (by grind only)
    change (Real.floor (-x):Real)≤ -x at l; change -x<((Real.floor (-x)+1:Nat):Real) at r
    refine ⟨(Real.floor (-x) : Int),?_⟩
    rw [Ring.intCast_natCast]; rw [Semiring.natCast_succ] at r
    grind only

private theorem bounded_gaussianPeriod (j : Fin 2) {u : Real} (up : 0<u) :
    ∃ B : Real, ∀ x, cNorm (gaussianPeriod j u x)≤B := by
  obtain ⟨b,sm,_,bound⟩ := gaussian_lattice_majorant j up (-1) 1
  obtain ⟨N,good⟩ := gaussianPeriod_modulated_uniform j up (-1) 1 0 1 (by grind only)
  simp only [Ring.intCast_zero,Semiring.zero_mul,fourierWave_zero,Semiring.one_mul] at good
  refine ⟨prefixSum (fun n => b n+b n) N+1,fun x => ?_⟩
  obtain ⟨i,lo,hi⟩ := int_shift_in_unit_interval x
  let t := x+(i:Real)
  have e := good N (Nat.le_refl _) t lo hi
  let f := fun t => ofReal (gaussianMonomial j (u*t))
  have bd (k : Nat) : cNorm (latticeBlock f k t)≤prefixSum (fun n => b n+b n) k := by
    induction k with
    | zero => change cNorm 0≤0; rw [cNorm_zero]; exact IsPreorder.le_refl _
    | succ k ih =>
      have h := bound k t lo hi
      have term := cNorm_add_le (f (t+(k:Real))) (f (t-((k+1:Nat):Real)))
      have tr := cNorm_add_le (latticeBlock f k t) (f (t+(k:Real))+f (t-((k+1:Nat):Real)))
      change _ ≤ prefixSum (fun n => b n+b n) k+(b k+b k)
      apply IsPreorder.le_trans _ _ _ tr
      change cNorm (f (t+(k:Real)))≤b k ∧ cNorm (f (t-((k+1:Nat):Real)))≤b k at h
      grind only
  have tri := cNorm_add_le (gaussianPeriod j u t-latticeBlock f N t) (latticeBlock f N t)
  rw [show gaussianPeriod j u t-latticeBlock f N t+latticeBlock f N t=gaussianPeriod j u t by grind only] at tri
  have bN := bd N
  change cNorm (gaussianPeriod j u t-latticeBlock f N t)≤1 at e
  rw [←gaussianPeriod_periodic j up x i]; change cNorm (gaussianPeriod j u t)≤_
  grind only

private theorem continuous_gaussianPeriod (j : Fin 2) {u : Real} (up : 0<u) (x : Real) :
    ContinuousRealAt (gaussianPeriod j u) x := by
  apply continuousRealAt_of_approx
  intro ε ep
  obtain ⟨N,good⟩ := gaussianPeriod_modulated_uniform j up (x-1) (x+1) 0 ε ep
  simp only [Ring.intCast_zero,Semiring.zero_mul,fourierWave_zero,Semiring.one_mul] at good
  let f := fun t => ofReal (gaussianMonomial j (u*t))
  have cnt (n : Nat) : ContinuousRealAt (latticeBlock f n) x := by
    induction n with
    | zero => exact fun _ e => ⟨1,by grind only,fun _ _ => by change cNorm (0-0)<_; rw [show (0:Complex)-0=0 by grind only,cNorm_zero]; exact e⟩
    | succ n ih =>
      apply continuousRealAt_add ih
      apply continuousRealAt_add (gaussianShift_continuous j u (n:Real) x)
      exact gaussianShift_continuous j u (-((n+1:Nat):Real)) x
  exact ⟨_,cnt N,good N (Nat.le_refl _)⟩

private theorem hasIntegralOn_of_period_approx {F : Real → Complex} {I : Complex} (a : Real)
    (approx : ∀ ε : Real, 0<ε → ∃ g : Real → Complex, HasIntegralOn g a (a+1) I ∧
      ∀ x, a≤x → x≤a+1 → cNorm (F x-g x)≤ε) : HasIntegralOn F a (a+1) I := by
  refine ⟨by grind only, fun ε ep => ?_⟩
  have e : 0<ε/3 := by grind only
  obtain ⟨g,integ,bound⟩ := approx _ e
  obtain ⟨d,dp,good⟩ := integ.2 _ e
  refine ⟨d,dp,fun P fine => ?_⟩
  let h := fun x => F x-g x
  have control := P.norm_sum_le_constOn (f:=h) bound
  have eq := P.sum_add h g
  rw [show (fun t => h t+g t)=F by funext t; dsimp only [h]; grind only] at eq
  have tri := cNorm_add_le (P.riemannSum h) (P.riemannSum g-I)
  rw [show P.riemannSum h+(P.riemannSum g-I)=P.riemannSum F-I by grind only] at tri
  have near := good P fine; grind only

/-- The coefficient at frequency k of an absolutely convergent Fourier series
    is recovered by integration against the opposite character. -/
theorem latticeFourierSeries_coefficient {c : Int → Complex} (s : Summable (fun i => ofReal (cNorm (c i)))) (k : Int) (a : Real) :
    HasIntegralOn (fun x => fourierWave ((k:Real)*x)*latticeFourierSeries c x) a (a+1) (c (-k)) := by
  let f := fun (m : Int) (x : Real) => c m*fourierWave ((m:Real)*x)
  let G := fun (m : Int) (x : Real) => fourierWave ((k:Real)*x)*f m x
  let val := fun m : Int => if m= -k then c (-k) else 0
  have each (m : Int) : HasIntegralOn (G m) a (a+1) (val m) := by
    have h := (integral_fourierWave_integer (k+m) a).mul_left (c m)
    have eq (x : Real) : c m*fourierWave (((k+m:Int):Real)*x)=G m x := by
      dsimp only [G,f]; rw [Ring.intCast_add,Semiring.right_distrib,fourierWave_add]; grind only
    rw [funext eq] at h
    by_cases z : m= -k
    · have km : k+m=0 := by omega
      subst m; simpa only [val,km,ite_true,Semiring.mul_one] using h
    · simpa only [ite_eq_right (show k+m≠0 by omega),val,ite_eq_right z,Semiring.mul_zero] using h
  have fin (L : List Int) :
      HasIntegralOn (fun x => sumOver (fun i => G i x) L) a (a+1) (sumOver val L) := by
    induction L with
    | nil => exact hasIntegralOn_zero (by grind only)
    | cons j L ih => exact (each j).add ih
  apply hasIntegralOn_of_period_approx
  intro ε ep
  have B (i : Int) (x : Real) (_ : a≤x) (_ : x≤a+1) : cNorm (f i x)≤cNorm (c i) := by
    dsimp only [f]; rw [cNorm_mul,fourierWave_norm,Semiring.mul_one]; exact IsPreorder.le_refl _
  obtain ⟨K,near⟩ := uniform_family_on s (fun _ => cNorm_nonneg _) B ε ep
  obtain ⟨J,nd,sub⟩ := exists_nodup_cover (-k::K)
  have sum (L : List Int) (n : L.Nodup) : sumOver val L=if -k∈L then c (-k) else 0 := by
    induction L with
    | nil => simp only [sumOver,listSum,List.not_mem_nil,ite_false]
    | cons i L ih =>
      obtain ⟨ni,nd⟩ := List.nodup_cons.mp n
      change val i+sumOver val L=_
      rw [ih nd]
      by_cases e : i= -k
      · subst i; simp only [val,ite_true,List.mem_cons_self,ite_eq_right ni,Semiring.add_zero]
      · simp only [val,ite_eq_right e,List.mem_cons,Ne.symm e,false_or,AddCommMonoid.zero_add]
  have u := fin J
  rw [sum J nd,ite_eq_left (sub List.mem_cons_self)] at u
  refine ⟨_,u,fun x ax xa => ?_⟩
  have h := near J nd (fun i hi => sub (List.mem_cons_of_mem _ hi)) x ax xa
  have smul (L : List Int) : sumOver (fun i => G i x) L =fourierWave ((k:Real)*x)*sumOver (fun i => f i x) L := by
    induction L with
    | nil => change 0=_*0; rw [Semiring.mul_zero]
    | cons i L ih => change _+sumOver (fun i => G i x) L=_*(_+_); rw [ih,Semiring.left_distrib]
  change cNorm (fourierWave ((k:Real)*x)*tsum (fun i => f i x)-sumOver (fun i => G i x) J)≤ε
  rw [smul,show ∀ A B : Complex, fourierWave ((k:Real)*x)*A-fourierWave ((k:Real)*x)*B=fourierWave ((k:Real)*x)*(A-B) by intros; grind only,cNorm_mul,fourierWave_norm,Semiring.one_mul]
  exact h

theorem gaussian_lattice_abs (j : Fin 2) {u : Real} (up : 0<u) (C : Complex) :
    Summable (fun m : Int => ofReal (cNorm (C*ofReal (gaussianMonomial j (u*(m:Real)))))) := by
  let g := fun m : Int => C*ofReal (gaussianMonomial j (u*(m:Real)))
  obtain ⟨b,bs,_,bound⟩ := gaussian_lattice_majorant j up 0 0
  have sm := (hasSum_tsum_of_summable bs).mul_left (ofReal (cNorm C))
  have major : Summable (fun n => ofReal (cNorm C*b n)) := ⟨_,by simpa only [ofReal_mul] using sm⟩
  have hplus (n : Nat) : cNorm (g (Int.ofNat n))≤cNorm C*b n := by
    have q := (bound n 0 (IsPreorder.le_refl _) (IsPreorder.le_refl _)).1
    rw [AddCommMonoid.zero_add] at q
    change cNorm (C*ofReal (gaussianMonomial j (u*((n:Int):Real))))≤_
    rw [Ring.intCast_natCast,cNorm_mul]; exact OrderedRing.mul_le_mul_of_nonneg_left q (cNorm_nonneg _)
  have hminus (n : Nat) : cNorm (g (Int.negSucc n))≤cNorm C*b n := by
    have q := (bound n 0 (IsPreorder.le_refl _) (IsPreorder.le_refl _)).2
    change cNorm (C*ofReal (gaussianMonomial j (u*((-((n:Int)+1):Int):Real))))≤_
    rw [Ring.intCast_negSucc,cNorm_mul]
    rw [Semiring.natCast_succ,show (0:Real)-((n:Real)+1)= -((n:Real)+1) by grind only] at q
    exact OrderedRing.mul_le_mul_of_nonneg_left q (cNorm_nonneg _)
  obtain ⟨P,H⟩ := summable_of_norm_le (fun n => by rw [cNorm_ofReal_nonneg (cNorm_nonneg _)]; exact hplus n) major
  obtain ⟨Q,K⟩ := summable_of_norm_le (fun n => by rw [cNorm_ofReal_nonneg (cNorm_nonneg _)]; exact hminus n) major
  exact ⟨_,hasSum_integers (f:=fun m => ofReal (cNorm (g m))) H K⟩

/-- Poisson summation for each scaled Gaussian monomial on every translate of ℤ. -/
theorem gaussian_poisson_mass (j : Fin 2) {u : Real} (up : 0<u) (x : Real) :
    gaussianPeriod j u x = latticeFourierSeries
      (fun m => (ofReal u)⁻¹*((-I)^j.val*gaussianMass)*ofReal (gaussianMonomial j ((m:Real)/u))) x := by
  have bounded_latticeFourierSeries {c : Int → Complex} (s : Summable (fun i => ofReal (cNorm (c i)))) :
      ∃ B : Real, ∀ x, cNorm (latticeFourierSeries c x)≤B := by
    obtain ⟨B,bd⟩ := majorant_bounds_tsum (fun _ => cNorm_nonneg _) s
    exact ⟨B, fun x => bd _ (fun m => by rw [cNorm_mul,fourierWave_norm,Semiring.mul_one]; exact IsPreorder.le_refl _)⟩
  let C := (ofReal u)⁻¹*((-I)^j.val*gaussianMass)
  let c := fun m : Int => C*ofReal (gaussianMonomial j ((m:Real)/u))
  have uip := Field.IsOrdered.inv_pos_iff.mpr up
  have summ : Summable (fun m => ofReal (cNorm (c m))) := by
    have h := gaussian_lattice_abs j uip C
    simpa only [c,Field.div_eq_mul_inv,CommSemiring.mul_comm u⁻¹] using h
  let G := gaussianPeriod j u
  let S := latticeFourierSeries c
  let D := fun t => G t-S t
  have vanish := fourier_uniqueness (f:=D) (by
    obtain ⟨A,bA⟩ := bounded_gaussianPeriod j up
    obtain ⟨B,bB⟩ := bounded_latticeFourierSeries summ
    refine ⟨A+B,fun t => ?_⟩
    have h := cNorm_add_le (G t) (-(S t)); rw [cNorm_neg] at h
    have a := bA t; have b := bB t
    change cNorm (G t)≤A at a; change cNorm (S t)≤B at b
    exact IsPreorder.le_trans _ _ _ h (by grind only)) (by
    intro t
    have h := continuousRealAt_add (continuous_gaussianPeriod j up t)
      (continuousRealAt_mul_left (continuous_latticeFourierSeries summ t) (-1))
    simpa only [show (fun v => gaussianPeriod j u v+(-1)*latticeFourierSeries c v)=D by funext v; change G v+(-1)*S v=G v-S v; grind only] using h) (by
    intro a k
    have Q := gaussianPeriod_coefficient j up k a
    have R := (latticeFourierSeries_coefficient summ k a).mul_left (-1)
    have pair := Q.add R
    have eq : (ofReal u)⁻¹*((-I)^j.val*gaussianMass*ofReal (gaussianMonomial j (-(k:Real)/u)))+
      (-1)*c (-k)=0 := by dsimp only [c,C]; rw [Ring.intCast_neg]; grind only
    rw [eq] at pair
    have fn (t : Real) : fourierWave ((k:Real)*t)*gaussianPeriod j u t+(-1)*(fourierWave ((k:Real)*t)*latticeFourierSeries c t)
      =fourierWave ((k:Real)*t)*D t := by change _*G t+(-1)*(_*S t)=_*(G t-S t); grind only
    rwa [funext fn] at pair)
  have e := vanish x
  change G x-S x=0 at e
  change G x=S x
  grind only

/-- The even Gaussian is self-dual with mass one: Poisson at unit scale
    identifies its strictly positive lattice sum with the mass times itself. -/
theorem gaussianMass_one : gaussianMass=1 := by
  let g := fun m : Int => gaussianMonomial 0 (m:Real)
  let P := tsum (fun i => ofReal (g i))
  have abs := gaussian_lattice_abs 0 (u:=1) (by grind only) 1
  have summ : Summable (fun i => ofReal (g i)) := by
    apply summable_of_summable_norm
    simpa only [g,Semiring.one_mul] using abs
  have H := hasSum_tsum_of_summable summ
  have pos (m : Int) : 0≤g m := by
    change 0≤(m:Real)^0*Real.exp _
    rw [Semiring.pow_zero,Semiring.one_mul]; exact Preorder.le_of_lt (Real.exp_pos _)
  have lower := H.subsum_le pos (L:=[(0:Int)]) (by simp)
  have atZero : g 0=1 := by
    simp only [g,gaussianMonomial,show (0:Fin 2).val=0 from rfl,Semiring.pow_zero,Semiring.one_mul,Ring.intCast_zero,Semiring.pow_succ,Semiring.mul_zero,Real.exp_zero]
  change g 0+0≤P.re at lower
  have nz : P≠0 := by
    intro e; rw [e,zero_re,atZero] at lower; grind only
  have p := gaussian_poisson_mass 0 (u:=1) (by grind only) 0
  have fold : gaussianPeriod 0 1 0=P := by
    simp only [gaussianPeriod,g,P,Semiring.one_mul,AddCommMonoid.zero_add]
  rw [fold] at p
  have sum := H.mul_left gaussianMass
  change HasSum (fun i => gaussianMass*ofReal (g i)) (gaussianMass*P) at sum
  change P=tsum _ at p
  simp only [show (0:Fin 2).val=0 from rfl,Semiring.pow_zero,Semiring.one_mul,show ofReal 1=(1:Complex) from rfl,
    Field.inv_one,Semiring.mul_zero,fourierWave_zero,Semiring.mul_one,Field.div_eq_mul_inv,Field.inv_one] at p
  change P=tsum (fun i => gaussianMass*ofReal (g i)) at p
  rw [sum.tsum_eq] at p
  have inv := Field.mul_inv_cancel nz
  grind only

/-- Poisson summation for the normalized real Gaussian and its linear multiple. -/
theorem gaussian_poisson (j : Fin 2) {u : Real} (up : 0<u) (x : Real) :
    gaussianPeriod j u x = latticeFourierSeries
      (fun m => (ofReal u)⁻¹*(-I)^j.val*ofReal (gaussianMonomial j ((m:Real)/u))) x := by
  simpa only [gaussianMass_one,Semiring.mul_one] using gaussian_poisson_mass j up x

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem exp_linear_uniformDeriv (s : Complex) (a b : Real) :
    HasUniformDerivOn (fun t => exp (s*ofReal t)) (fun t => s*exp (s*ofReal t)) a b := by
  let S := cNorm s
  let B := Real.exp (S*(Real.abs a+Real.abs b))
  let K := B*S^2
  have sn : 0≤S := cNorm_nonneg _
  have bp : 0<B := Real.exp_pos _
  have kn : 0≤K := OrderedRing.mul_nonneg (Preorder.le_of_lt bp) OrderedRing.sq_nonneg
  intro ε ep
  obtain ⟨r,rp,rS,rK⟩ := common_radius (scale_tolerance_choice sn (by grind only : (0:Real)<1)).1
    (scale_tolerance_choice kn ep).1
  refine ⟨r,rp,fun x y ax xb _ _ near => ?_⟩
  let t := Real.abs (y-x)
  let v := s*ofReal (y-x)
  let e := exp (s*ofReal x)
  have tn : 0≤t := Real.abs_nonneg _
  have vn : cNorm v=S*t := by rw [cNorm_mul,cNorm_ofReal]
  have tS : S*t≤1 := by
    have H := OrderedRing.mul_le_mul_of_nonneg_right (show t≤1/(S+1) by change Real.abs (y-x)≤_; grind only) sn
    have h := (scale_tolerance_choice sn (by grind only : (0:Real)<1)).2
    grind only
  have xabs : Real.abs x≤Real.abs a+Real.abs b := by
    have aa := (Real.abs_le_iff a _).mp (IsPreorder.le_refl _)
    have bb := (Real.abs_le_iff b _).mp (IsPreorder.le_refl _)
    rw [Real.abs_le_iff]; grind only
  have bound : cNorm e≤B := by
    rw [cNorm_exp]; apply Real.exp_mono
    have c := (coordinates_le_cNorm (s*ofReal x)).1.2
    rw [cNorm_mul,cNorm_ofReal] at c
    have := OrderedRing.mul_le_mul_of_nonneg_left xabs sn
    change _ ≤ S*(Real.abs a+Real.abs b)
    grind only
  have split : exp (s*ofReal y) = e*exp v := by
    rw [←exp_add,show s*ofReal x+v=s*ofReal y by dsimp only [v]; rw [ofReal_sub]; grind only]
  have rem := exp_sub_linear_le_sq (z:=v) (by rw [vn]; exact tS)
  have m₁ := OrderedRing.mul_le_mul_of_nonneg_right bound (cNorm_nonneg (exp v-(1+v)))
  have m₂ := OrderedRing.mul_le_mul_of_nonneg_left rem (Preorder.le_of_lt bp)
  have m₃ := OrderedRing.mul_le_mul_of_nonneg_right (show t≤ε/(K+1) by change Real.abs (y-x)≤_; grind only) kn
  have m₄ := (scale_tolerance_choice kn ep).2
  have m₅ := OrderedRing.mul_le_mul_of_nonneg_right (show K*t≤ε by grind only) tn
  change cNorm (exp (s*ofReal y)-e-ofReal (y-x)*(s*e))≤ε*t
  rw [split,show e*exp v-e-ofReal (y-x)*(s*e)=e*(exp v-(1+v)) by dsimp only [v]; grind only,cNorm_mul]
  rw [vn] at m₂
  dsimp only [K] at m₅
  grind only

/-- The tagged integral of the derivative of a complex power, on any positive interval. -/
theorem hasIntegralOn_cpow_slope (s : Complex) {a b : Real} (ap : 0<a) (ab : a≤b) :
    HasIntegralOn (fun t => s*cpow t (s-1)) a b (cpow b s-cpow a s) := by
  have bp : 0<b := by grind only
  let A := Real.abs (Real.log a)+Real.abs (Real.log b)
  have bound (t : Real) (at' : a≤t) (tb : t≤b) : Real.abs (Real.log t)≤A := by
    have lo := Real.log_mono_positive ap at'
    have hi := Real.log_mono_positive (by grind only : 0<t) tb
    have aa := (Real.abs_le_iff (Real.log a) _).mp (IsPreorder.le_refl _)
    have bb := (Real.abs_le_iff (Real.log b) _).mp (IsPreorder.le_refl _)
    rw [Real.abs_le_iff]; dsimp only [A]; grind only
  have slope (u v : Real) (au : a≤u) (uv : u≤v) (_ : v≤b) :
      Real.abs (Real.log v-Real.log u)≤a⁻¹*(v-u) := by
    have le := Real.log_mono_positive (by grind only : 0<u) uv
    rw [Real.abs_of_nonneg (by grind only : 0≤Real.log v-Real.log u)]
    exact Real.log_secant_le ap au uv
  obtain ⟨I,hI⟩ := integrableOn_exp_real_weight (Real.LocallyLipschitz.const 1) ab
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ap)) bound slope (s-1)
  have J : HasIntegralOn (fun t => s*cpow t (s-1)) a b (s*I) := by
    apply HasIntegralOn.mul_left
    simpa only [cpow,show ofReal 1=(1:Complex) from rfl,Semiring.mul_one] using hI
  have input : HasIntegralOn (fun t => s*cpow t (s-1)) (Real.exp (Real.log a)) (Real.exp (Real.log b)) (s*I) := by
    simpa only [Real.exp_log ap,Real.exp_log bp] using J
  have reordered (v : Real) : ofReal (Real.exp v)*(s*cpow (Real.exp v) (s-1))=s*exp (s*ofReal v) := by
    rw [cpow,Real.log_exp,←exp_ofReal,show exp (ofReal v)*(s*exp ((s-1)*ofReal v))=
      s*(exp (ofReal v)*exp ((s-1)*ofReal v)) by grind only,←exp_add,
      show ofReal v+(s-1)*ofReal v=s*ofReal v by grind only]
  have changeVar := input.comp_exp (Real.log_mono_positive ap ab)
  change HasIntegralOn (fun v => ofReal (Real.exp v)*(s*cpow (Real.exp v) (s-1))) _ _ _ at changeVar
  simp only [reordered] at changeVar
  have FTC := ftc_of_uniform_deriv (Real.log_mono_positive ap ab) (exp_linear_uniformDeriv s _ _)
  rw [changeVar.unique FTC] at J
  exact J

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators
attribute [local instance] Classical.propDecidable

private theorem mod_mul_cancel_unit {M a b : Nat} (inverse : (a*b)%M=1%M) (n : Nat) :
    (n*b)%M=1%M ↔ n%M=a%M := by
  have cancel (v : Nat) : (v*b*a)%M=v%M := by
    rw [show v*b*a=v*(a*b) by grind only,Nat.mul_mod, inverse,←Nat.mul_mod, Nat.mul_one]
  constructor
  · intro eq
    rw [←cancel n,Nat.mul_mod,eq,←Nat.mul_mod,Nat.one_mul]
  · intro eq
    rw [Nat.mul_mod,eq,←Nat.mul_mod,inverse]

/-- Fourier projection onto an arbitrary invertible residue class. -/
theorem DirichletChar.dual_orthogonality_at {M a b : Nat} (hm : 0<M) (inv : (a*b)%M=1%M) (n : Nat)
    {U : List (DirichletChar M)} (nd : U.Nodup) (full : ∀ χ, χ∈U) :
    listSum (fun χ : DirichletChar M => χ (b:Int)*χ (n:Int)) U =
      if n%M=a%M then (totient M:Complex) else 0 := by
  have e := (DirichletChar.hasSum_enum nd full (fun χ : DirichletChar M => χ ((n*b:Nat):Int))).tsum_eq.symm.trans
    (DirichletChar.dual_orthogonality hm (n*b))
  simp only [Int.natCast_mul,DirichletChar.map_mul] at e
  simp only [mod_mul_cancel_unit inv] at e
  rw [←e]; exact listSum_congr_on fun _ _ => CommSemiring.mul_comm ..

private law hasSum_list_family {I K : Type} (U : List I) {f : I → K → Complex} {v : I → Complex}
    (hs : ∀ i, HasSum (f i) (v i)) : HasSum (fun n => listSum (fun i => f i n) U) (listSum v U)

private noncomputable def residueValue {M : Nat} (U : List (DirichletChar M)) (b : Nat) (s : Complex) :=
  listSum (fun χ : DirichletChar M => χ (b:Int)*mangoldtValue χ s) U

/-- The prime-power sum for one residue class is a finite character sum. -/
theorem lSeriesHasSum_mangoldtResidue {M a b : Nat} (hm : 0<M) (inv : (a*b)%M=1%M)
    {U : List (DirichletChar M)} (nd : U.Nodup) (full : ∀ χ, χ∈U) {s : Complex} (right : 1<s.re) :
    LSeriesHasSum (fun n => if n%M=a%M then (totient M:Complex)*ofReal (vonMangoldt n) else 0) s
      (residueValue U b s) := by
  let T (χ : DirichletChar M) (n : Nat) := χ (b:Int)*dirichletTerm (fun k => χ (k:Int)*ofReal (vonMangoldt k)) s n
  have each (χ : DirichletChar M) : HasSum (T χ) (χ (b:Int)*mangoldtValue χ s) :=
    (show HasSum _ _ from LSeriesHasSum_mul_vonMangoldt hm χ right).mul_left _
  have total := hasSum_list_family U each
  apply total.congrFun
  intro n
  have eq := DirichletChar.dual_orthogonality_at hm inv (n+1) nd full
  let w := ofReal (vonMangoldt (n+1))*cpow ((n+1:Nat):Real) (-s)
  have trans (χ : DirichletChar M) : T χ n=w*(χ (b:Int)*χ ((n+1:Nat):Int)) := by
    unfold T w dirichletTerm; grind only
  rw [funext trans,listSum_scale,eq]
  unfold dirichletTerm
  split <;> dsimp only [w] <;> grind only

private theorem small_list_sum {I : Type} (U : List I) (v : I → Real → Complex) (res : I → Complex)
    (near : ∀ i, ∀ ε : Real, 0<ε → ∃ δ : Real, 0<δ ∧ ∀ x : Real, 0<x → x<δ → cNorm (v i x-res i)<ε)
    {ε : Real} (ep : 0<ε) :
    ∃ δ : Real, 0<δ ∧ ∀ x : Real, 0<x → x<δ → cNorm (listSum (fun i => v i x) U-listSum res U)<ε := by
  induction U generalizing ε with
  | nil => exact ⟨1,by grind only, fun _ _ _ => by simpa only [listSum,AddCommGroup.sub_self,cNorm_zero] using ep⟩
  | cons i U ih =>
    have e₂ : 0<ε/2 := by grind only
    obtain ⟨a,ap,A⟩ := near i _ e₂
    obtain ⟨b,bp,B⟩ := ih e₂
    obtain ⟨d,dp,da,db⟩ := common_radius ap bp
    refine ⟨d,dp,fun x xp xd => ?_⟩
    have va := A x xp (by grind only)
    have vb := B x xp (by grind only)
    have tri := cNorm_add_le (v i x-res i) (listSum (fun i => v i x) U-listSum res U)
    change cNorm (v i x+listSum (fun i => v i x) U-(res i+listSum res U))<ε
    rw [show v i x+listSum (fun i => v i x) U-(res i+listSum res U)=
       v i x-res i+(listSum (fun i => v i x) U-listSum res U) by grind only]
    grind only

private theorem residue_pole {M b : Nat} (hm : 0<M) (cop : b.Coprime M)
    {U : List (DirichletChar M)} (nd : U.Nodup) (full : ∀ χ, χ∈U)
    (nonzero : ∀ χ : DirichletChar M, entireL χ 1≠0) {ε : Real} (ep : 0<ε) :
    ∃ δ : Real, 0<δ ∧ ∀ x : Real, 0<x → x<δ →
      cNorm (ofReal x*residueValue U b (1+ofReal x)-1)<ε := by
  let v := fun (χ : DirichletChar M) (x : Real) => χ (b:Int)*(ofReal x*mangoldtValue χ (1+ofReal x))
  let res := fun χ : DirichletChar M => if χ=1 then (1:Complex) else 0
  have once : listSum res U=1 := by
    have total := DirichletChar.hasSum_enum nd full res
    exact total.unique (HasSum.single (1:DirichletChar M) 1)
  have near (χ : DirichletChar M) (η : Real) (hp : 0<η) :
      ∃ δ : Real, 0<δ ∧ ∀ x : Real, 0<x → x<δ → cNorm (v χ x-res χ)<η := by
    have hol := analyticAt_entireL_of_pos_re hm χ (s:=1) (show (0:Real)<1 by grind only)
    have order : HasAnalyticOrderAt (entireL χ) 1 0 := by
      refine ⟨_,hol,nonzero χ,1,by grind only, fun _ _ => ?_⟩
      rw [Semiring.pow_zero,Semiring.one_mul]
    obtain ⟨δ,dp,N⟩ := scaled_mangoldt_limit χ _ order hp
    refine ⟨δ,dp,fun x xp xd => ?_⟩
    have n := N x xp xd
    have eq : χ (b:Int)*principalPole χ 1=res χ := by
      unfold principalPole res
      by_cases id : χ=1
      · rw [ite_eq_left ⟨id,rfl⟩,ite_eq_left id,id,DirichletChar.one_apply,ite_eq_left (show (b:Int).natAbs.Coprime M from cop),Semiring.one_mul]
      · rw [ite_eq_right (fun e => id e.1),ite_eq_right id,Semiring.mul_zero]
    have norm := DirichletChar.norm_eq_one_of_coprime hm χ b cop
    rw [←eq,show v χ x-χ (b:Int)*principalPole χ 1=χ (b:Int)*(ofReal x*mangoldtValue χ (1+ofReal x)-principalPole χ 1) by dsimp only [v]; grind only,
      cNorm_mul,norm,Semiring.one_mul]
    simpa only [Semiring.natCast_zero,Ring.sub_eq_add_neg,AddCommGroup.neg_zero,Semiring.add_zero] using n
  obtain ⟨δ,dp,N⟩ := small_list_sum U v res near ep
  refine ⟨δ,dp,fun x xp xd => ?_⟩
  have h := N x xp xd
  have eq (χ : DirichletChar M) : v χ x=ofReal x*(χ (b:Int)*mangoldtValue χ (1+ofReal x)) := by dsimp only [v]; grind only
  rwa [funext eq,listSum_scale,once] at h

private theorem real_sum_value {I : Type} {f : I → Real} {s : Complex}
    (hs : HasSum (fun i => ofReal (f i)) s) : s=ofReal s.re := by
  have other := hs.conj.congrFun (fun i => show conj (ofReal (f i))=ofReal (f i) from
    Complex.ext rfl (by change -(0:Real)=0; grind only))
  have e := congrArg im (hs.unique other)
  change s.im = -s.im at e
  exact Complex.ext rfl (by change s.im=0; grind only)

/-- One prime-power Dirichlet term on the real axis is bounded by its critical value. -/
private theorem norm_residueTerm {M a : Nat} {x : Real} (xp : 0<x) (k : Nat) :
    cNorm (dirichletTerm (fun n => if n%M=a%M then (totient M:Complex)*ofReal (vonMangoldt n) else 0)
      (1+ofReal x) k) ≤ (totient M:Real)*(if (k+1)%M=a%M then vonMangoldt (k+1)/((k+1:Nat):Real) else 0) := by
  let N := ((k+1:Nat):Real)
  have one : 1≤N := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (show (1:Nat)≤k+1 by omega))
  have np : 0<N := by grind only
  have exp : N^(-(1:Real))=N⁻¹ := by
    rw [Real.rpow_of_pos np,show -(1:Real)*Real.log N= -Real.log N by grind only,Real.exp_neg, Real.exp_log np]
  have p := Real.rpow_mono_exponent one (show -(1+x)≤ -(1:Real) by grind only)
  rw [exp] at p
  simp only [dirichletTerm]
  by_cases matchClass : (k+1)%M=a%M
  · simp only [ite_eq_left matchClass]
    rw [cNorm_mul,cNorm_mul,cNorm_natCast,
      cNorm_ofReal_nonneg (vonMangoldt_nonneg _),cNorm_cpow np,neg_re,add_re,one_re,ofReal_re]
    have pos := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R:=Real) (a:=totient M)) (vonMangoldt_nonneg (k+1))
    rw [Field.div_eq_mul_inv,←Semiring.mul_assoc]
    exact OrderedRing.mul_le_mul_of_nonneg_left p pos
  · simp only [ite_eq_right matchClass,Semiring.zero_mul,cNorm_zero,Semiring.mul_zero]; exact IsPreorder.le_refl _

/-- The von Mangoldt series over an invertible class diverges at one if the
regularized L-functions at that level are nonzero there. -/
theorem not_summable_mangoldtResidue_div_of_nonvanishing {M a : Nat} (hm : 0<M) (ha : a.Coprime M)
    (nonzero : ∀ χ : DirichletChar M, entireL χ 1≠0) :
    ¬Summable (fun k : Nat => ofReal (if (k+1)%M=a%M then vonMangoldt (k+1)/((k+1:Nat):Real) else 0)) := by
  obtain ⟨b,inv⟩ := exists_modular_inverse ha
  have cop : b.Coprime M := by
    change b.gcd M=1
    have divB := Nat.gcd_dvd_left b M
    have divM := Nat.gcd_dvd_right b M
    have e := congrArg (fun t : Nat => t%(b.gcd M)) inv
    rw [Nat.mod_mod_of_dvd _ divM,Nat.mod_mod_of_dvd _ divM,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans divB (Nat.dvd_mul_left b a))] at e
    exact Nat.dvd_one.mp (Nat.dvd_of_mod_eq_zero e.symm)
  obtain ⟨U,nd,full⟩ := DirichletChar.exists_enumeration hm
  let f (k : Nat) := if (k+1)%M=a%M then vonMangoldt (k+1)/((k+1:Nat):Real) else 0
  rintro ⟨S,ser⟩
  change HasSum (fun k => ofReal (f k)) S at ser
  have re := real_sum_value ser
  let B := (totient M:Real)*S.re
  have bound (x : Real) (xp : 0<x) : cNorm (residueValue U b (1+ofReal x))≤B := by
    have hs := lSeriesHasSum_mangoldtResidue hm inv nd full (s:=1+ofReal x) (by rw [add_re,one_re,ofReal_re]; grind only)
    have major := ser.mul_left (ofReal (totient M:Real))
    rw [re] at major
    simp only [←ofReal_mul] at major
    exact (show HasSum _ _ from hs).norm_le_of_majorant major (norm_residueTerm xp)
  have bn := IsPreorder.le_trans _ _ _ (cNorm_nonneg _) (bound 1 (by grind only))
  have bp : 0 < 4*(B+1) := by grind only
  obtain ⟨r,rp,near⟩ := residue_pole hm cop nd full nonzero (show (0:Real)<1/2 by grind only)
  obtain ⟨d,dp,dr,db⟩ := common_radius rp (Field.IsOrdered.inv_pos_iff.mpr bp)
  let x := d/2
  have xp : 0<x := by dsimp only [x]; grind only
  have xd : x<d := by dsimp only [x]; grind only
  have small := near x xp (by grind only)
  let v := residueValue U b (1+ofReal x)
  have tri := cNorm_add_le (-(ofReal x*v-1)) (ofReal x*v)
  rw [show -(ofReal x*v-1)+(ofReal x*v)=1 by grind only,cNorm_one,cNorm_neg,cNorm_mul,
    cNorm_ofReal_nonneg (Preorder.le_of_lt xp)] at tri
  change cNorm (ofReal x*v-1)<1/2 at small
  have ub := OrderedRing.mul_le_mul_of_nonneg_left (bound x xp) (Preorder.le_of_lt xp)
  change x*cNorm v≤x*B at ub
  have xn : x<(4*(B+1))⁻¹ := by grind only
  have big := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right bp).mpr xn
  rw [CommSemiring.mul_comm (4*(B+1))⁻¹,Field.mul_inv_cancel (Preorder.ne_of_gt bp)] at big
  grind only


private noncomputable def pairWeight (q : Nat × Nat) : Real :=
  (2*((q.1:Real)+1)^(-(3/2:Real)))*(1/2:Real)^q.2

private theorem pairWeight_nonneg (q : Nat × Nat) : 0≤pairWeight q := by
  have pos : 0<(q.1:Real)+1 := by have := OrderedRing.natCast_nonneg (R:=Real) (a:=q.1); grind only
  exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind only) (Preorder.le_of_lt (Real.rpow_pos pos _)))
    (Preorder.le_of_lt (Real.pow_pos_of_pos (show (0:Real)<1/2 by grind only) _))

private theorem pairWeight_summable : Summable (fun q : Nat × Nat => ofReal (pairWeight q)) := by
  obtain ⟨z,h⟩ := summable_pSeries (show (1:Real)<3/2 by grind only)
  obtain ⟨w,g⟩ := summable_geometric (z:=ofReal (1/2)) (by rw [cNorm_ofReal_nonneg (by grind only)]; grind only)
  let A := fun j : Nat => 2*((j:Real)+1)^(-(3/2:Real))
  let B := fun k : Nat => (1/2:Real)^k
  have H : HasSum (fun j => ofReal (A j)) (ofReal 2*z) := by
    simpa only [A,ofReal_mul] using h.mul_left (ofReal 2)
  have G : HasSum (fun k => ofReal (B k)) w := by simpa only [B,ofReal_pow] using g
  have ab (j : Nat) : 0≤A j := by
    have p : 0<(j:Real)+1 := by have := OrderedRing.natCast_nonneg (R:=Real) (a:=j); grind only
    exact OrderedRing.mul_nonneg (by grind only) (Preorder.le_of_lt (Real.rpow_pos p _))
  have bb (k : Nat) : 0≤B k := Preorder.le_of_lt (Real.pow_pos_of_pos (by grind only) k)
  have ha : Summable (fun j => ofReal (cNorm (ofReal (A j)))) := by simpa only [cNorm_ofReal_nonneg (ab _)] using (show Summable _ from ⟨_,H⟩)
  have gb : Summable (fun j => ofReal (cNorm (ofReal (B j)))) := by simpa only [cNorm_ofReal_nonneg (bb _)] using (show Summable _ from ⟨_,G⟩)
  exact ⟨_,(H.product_family G ha gb).congrFun (fun _ => (ofReal_mul ..).symm)⟩

private theorem vonMangoldt_on_power {p : Nat} (prime : Near.IsPrime p) (k : Nat) :
    vonMangoldt (p^(k+1))=Real.log p := by
  let L := primesBelow (p^(k+1)+1)
  have mem : p∈L := mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pow_pos (by have := prime.1; omega)) (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..)),prime⟩
  let F := fun q : Nat => if 1<p^(k+1) ∧ q^(padicValNat q (p^(k+1)))=p^(k+1) then Real.log q else 0
  have head : F p=Real.log p := ite_eq_left ((primePower_test_iff prime).mpr ⟨k,rfl⟩)
  have tail : ∀ q∈L.erase p, F q=0 := by
    intro q hq
    have nd : L.Nodup := primesBelow_nodup _
    have neq : q≠p := by intro e; subst q; exact (List.Nodup.not_mem_erase nd) hq
    have pq := (mem_primesBelow.mp (List.mem_of_mem_erase hq)).2
    apply ite_eq_right
    intro eq; obtain ⟨j,jq⟩ := (primePower_test_iff pq).mp eq
    exact neq (prime_power_base_unique pq prime jq.symm)
  change listSum F L=Real.log p
  rw [listSum_perm F (List.perm_cons_erase mem),listSum,head,listSum_congr_on tail,listSum_zero,Semiring.add_zero]

/-- Nonzero von Mangoldt weight on a nonprime comes from a unique higher prime power. -/
private theorem exists_higher_power {n : Nat} (np : ¬Near.IsPrime n) (hn : vonMangoldt n≠0) :
    ∃ q : Nat × Nat, Near.IsPrime (q.1+1) ∧ n=(q.1+1)^(q.2+2) := by
  by_cases e : ∃ p∈primesBelow (n+1), 1<n ∧ p^(padicValNat p n)=n
  · obtain ⟨p,mem,h⟩ := e
    have pp := (mem_primesBelow.mp mem).2
    obtain ⟨j,jq⟩ := (primePower_test_iff pp).mp h
    cases j with
    | zero => rw [Nat.pow_one] at jq; exact False.elim (np (jq ▸ pp))
    | succ k =>
      have pr : p-1+1=p := by have := pp.1; omega
      exact ⟨(p-1,k),pr ▸ pp,by rw [←pr] at jq; exact jq⟩
  · apply False.elim; apply hn
    unfold vonMangoldt
    have h (p : Nat) (inc : p∈primesBelow (n+1)) :
        (if 1<n ∧ p^(padicValNat p n)=n then Real.log p else 0)=0 :=
      ite_eq_right (fun hp => e ⟨p,inc,hp⟩)
    rw [listSum_congr_on h,listSum_zero]

private theorem higherWeight_le (q : Nat × Nat) (prime : Near.IsPrime (q.1+1)) :
    vonMangoldt ((q.1+1)^(q.2+2)) / (((q.1+1)^(q.2+2):Nat):Real) ≤ pairWeight q := by
  let P := (q.1:Real)+1
  have two : 2≤P := by
    have h : ((2:Nat):Real)≤((q.1+1:Nat):Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr prime.1)
    change (2:Real)≤((q.1+1:Nat):Real) at h
    rwa [Semiring.natCast_succ q.1] at h
  have pp : 0<P := by grind only
  have ip := Field.IsOrdered.inv_pos_iff.mpr pp
  have ih : P⁻¹≤1/2 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pp).mp
    rw [CommSemiring.mul_comm P⁻¹ P,Field.mul_inv_cancel (Preorder.ne_of_gt pp)]
    grind only
  have geom := Real.natPow_mono_nonneg (Preorder.le_of_lt ip) ih q.2
  have log₂ : Real.log P ≤ 2*P^(1/2:Real) := by
    have e := Real.add_one_le_exp ((1/2:Real)*Real.log P)
    rw [Real.rpow_of_pos pp]; grind only
  have r : P^(-(2:Real))=(P⁻¹)^2 := by
    rw [Real.rpow_of_pos pp,show -(2:Real)*Real.log P= -(Real.log P+Real.log P) by grind only,
      Real.exp_neg,Real.exp_add,Real.exp_log pp,Field.inv_mul,Semiring.pow_succ,Semiring.pow_one]
  have left := OrderedRing.mul_le_mul_of_nonneg_right log₂ (Preorder.le_of_lt (Real.pow_pos_of_pos ip 2))
  rw [←r,Semiring.mul_assoc 2,←Real.rpow_add pp,show (1/2:Real)+ -2= -(3/2:Real) by grind only] at left
  have lpos : 0≤Real.log P := by rw [←Real.log_one]; apply Real.log_mono_positive (by grind only); grind only
  have coeff := OrderedRing.mul_nonneg lpos (Preorder.le_of_lt (Real.pow_pos_of_pos ip 2))
  have z := OrderedRing.mul_le_mul_of_nonneg_left geom coeff
  have w := OrderedRing.mul_le_mul_of_nonneg_right left (Preorder.le_of_lt (Real.pow_pos_of_pos (show (0:Real)<1/2 by grind only) q.2))
  rw [vonMangoldt_on_power prime (q.2+1),Semiring.natCast_pow,Semiring.natCast_succ,Field.div_eq_mul_inv]
  change Real.log P*(P^(q.2+2))⁻¹ ≤ _
  have pw (k : Nat) : (P^k)⁻¹=P⁻¹^k := by
    induction k with
    | zero => rw [Semiring.pow_zero,Semiring.pow_zero,Field.inv_one]
    | succ k ih => rw [Semiring.pow_succ,Semiring.pow_succ,Field.inv_mul,ih]
  rw [pw,Semiring.pow_add]; rw [r] at w; unfold pairWeight
  dsimp only [P] at *; grind only

/-- Summability transfers from a nonnegative family that dominates a sparse
family under an injection of its nonzero support. -/
private theorem summable_sparse {I J : Type} {f : I → Real} {g : J → Real}
    (pos : ∀ i, 0≤f i) (gp : ∀ j, 0≤g j) (sum : Summable (fun j => ofReal (g j)))
    (e : I → J) (inj : ∀ i k, f i≠0 → f k≠0 → e i=e k → i=k)
    (le : ∀ i, f i≠0 → f i≤g (e i)) : Summable (fun i => ofReal (f i)) := by
  classical
  obtain ⟨B,bound⟩ := subsums_bdd_of_summable gp sum
  apply summable_of_nonneg_subsums_bounded pos
  refine ⟨B,fun L nd => ?_⟩
  let K := L.filter (fun i => decide (f i≠0))
  have support {i : I} (h : i∈K) : f i≠0 := of_decide_eq_true (List.mem_filter.mp h).2
  have same : listSum f K=listSum f L := by
    rw [listSum_filter]
    apply listSum_congr_on
    intro i _
    by_cases nz : f i=0 <;> simp [nz]
  have mapped : (K.map e).Nodup := by
    apply List.pairwise_map.mpr
    exact ((List.pairwise_iff_getElem.mp (nd.filter _)) |> fun distinct =>
      List.pairwise_iff_getElem.mpr (fun i j hi hj lt eq =>
        distinct i j hi hj lt (inj _ _ (support (List.getElem_mem ..)) (support (List.getElem_mem ..)) eq)))
  have order (Z : List I) (all : ∀ i∈Z, f i≠0) : listSum f Z≤listSum (fun i => g (e i)) Z := by
    induction Z with
    | nil => exact IsPreorder.le_refl _
    | cons i Z ih =>
      have t := ih (fun j h => all j (List.mem_cons_of_mem _ h))
      have head := le i (all _ (List.mem_cons_self ..))
      change f i+listSum f Z≤g (e i)+listSum (fun j => g (e j)) Z
      grind only
  have b := bound _ mapped
  change listSum g (K.map e)≤ B at b
  rw [listSum_map] at b
  change listSum f L≤B
  rw [←same]
  exact IsPreorder.le_trans _ _ _ (order K (fun _ h => support h)) b

private noncomputable def higherResidue (M a k : Nat) : Real := by
  classical
  exact if (k+1)%M=a%M ∧ ¬Near.IsPrime (k+1) then vonMangoldt (k+1)/((k+1:Nat):Real) else 0

private theorem summable_higherResidue (M a : Nat) : Summable (fun k => ofReal (higherResidue M a k)) := by
  let f := higherResidue M a
  have repr (k : Nat) (nz : f k≠0) : ∃ q : Nat × Nat,
      Near.IsPrime (q.1+1) ∧ k+1=(q.1+1)^(q.2+2) := by
    dsimp only [f,higherResidue] at nz
    split at nz
    next h =>
      apply exists_higher_power h.2
      intro zero; rw [zero,Field.div_eq_mul_inv,Semiring.zero_mul] at nz; exact nz rfl
    next _ => exact False.elim (nz rfl)
  let e (k : Nat) := if h : f k≠0 then (repr k h).choose else (0,0)
  have props {k : Nat} (nz : f k≠0) : Near.IsPrime ((e k).1+1) ∧ k+1=((e k).1+1)^((e k).2+2) := by
    dsimp only [e]; rw [dite_eq_left nz]; exact (repr k nz).choose_spec
  refine summable_sparse (f:=f) (g:=pairWeight) ?_ pairWeight_nonneg pairWeight_summable e ?_ ?_
  · intro k
    dsimp only [f,higherResidue]
    split
    · have p : 0<((k+1:Nat):Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (by omega))
      rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg (vonMangoldt_nonneg _) (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr p))
    · exact IsPreorder.le_refl _
  · intro i k hI hK matchPair
    have x := (props hI).2; have y := (props hK).2
    rw [matchPair,←y] at x; omega
  · intro k nz
    obtain ⟨prime,kq⟩ := props nz
    have ub := higherWeight_le _ prime
    rw [←kq] at ub
    dsimp only [f,higherResidue]
    split
    · exact ub
    · exact pairWeight_nonneg _

/-- Removing higher prime powers leaves a divergent prime series in each unit class.
The coefficient on a prime p is log(p)/p. -/
theorem not_summable_residueClass_prime_div_of_nonvanishing {M a : Nat} (hm : 0<M) (ha : a.Coprime M)
    (nonzero : ∀ χ : DirichletChar M, entireL χ 1≠0) :
    ¬Summable (fun k : Nat => ofReal (if (k+1)%M=a%M ∧ Near.IsPrime (k+1)
      then Real.log ((k+1:Nat):Real)/((k+1:Nat):Real) else 0)) := by
  rintro ⟨X,hX⟩
  obtain ⟨Y,hY⟩ := summable_higherResidue M a
  apply not_summable_mangoldtResidue_div_of_nonvanishing hm ha nonzero
  refine ⟨_,(hX.add hY).congrFun (fun k => ?_)⟩
  rw [←ofReal_add]
  apply congrArg ofReal
  by_cases inc : (k+1)%M=a%M
  · by_cases prime : Near.IsPrime (k+1)
    · have log := vonMangoldt_on_power prime 0
      rw [Nat.pow_one] at log
      simp only [higherResidue,inc,prime,not_true_eq_false,true_and,ite_true,ite_false,Semiring.add_zero,log]
    · simp only [higherResidue,inc,prime,not_false_eq_true,true_and,ite_true,ite_false,AddCommMonoid.zero_add]
  · simp only [higherResidue,inc,false_and,ite_false,Semiring.add_zero]

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

noncomputable def quadraticDivisorSum {M : Nat} (χ : DirichletChar M) (n : Nat) : Complex :=
  listSum (fun d : Nat => χ d) (positiveDivisors n)

theorem quadraticDivisorSum_eq_convolution {M : Nat} (χ : DirichletChar M) :
    quadraticDivisorSum χ = dirichletConvolution (fun d => χ d) (fun _ => 1) := by
  funext n; simp only [dirichletConvolution,quadraticDivisorSum,sumOver,Semiring.mul_one]

private theorem quadratic_values {M : Nat} (χ : DirichletChar M) (sq : χ*χ=1) (p : Nat) :
    χ p=0 ∨ χ p=1 ∨ χ p= -1 := by
  by_cases h : (p:Int).natAbs.Coprime M
  · have e := congrArg (fun c : DirichletChar M => c p) sq
    change χ p * χ p = (1 : DirichletChar M) p at e
    rw [DirichletChar.one_apply,ite_eq_left h] at e
    by_cases one : χ p=1
    · exact .inr (.inl one)
    · have nz : χ p-1≠0 := by intro z; apply one; grind only
      have cancel := Field.mul_inv_cancel nz
      have both : (χ p+1)*(χ p-1)=0 := by grind only
      have mul := congrArg (fun z : Complex => z*(χ p-1)⁻¹) both
      simp only [Semiring.mul_assoc,cancel,Semiring.mul_one,Semiring.zero_mul] at mul
      exact .inr (.inr (by grind only))
  · exact .inl (χ.zero_of_nonunit _ h)

private def localGeom (x : Complex) : Nat → Complex
  | 0 => 1
  | j+1 => 1+x*localGeom x j

private theorem geom_nat {x : Complex} (h : x=0 ∨ x=1 ∨ x= -1) (j : Nat) :
    ∃ v : Nat, localGeom x j=(v:Complex) ∧ (j%2=0 → 0<v) := by
  rcases h with rfl|rfl|rfl
  · refine ⟨1,?_,by omega⟩; cases j <;> simp [localGeom,Semiring.zero_mul,Semiring.add_zero,Semiring.natCast_one]
  · refine ⟨j+1,?_,by omega⟩
    induction j with
    | zero => rfl
    | succ j ih => rw [localGeom,Semiring.one_mul,ih,Semiring.natCast_succ (j+1)]; grind only
  · have value (n : Nat) : localGeom (-1) n = if n%2=0 then 1 else 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [localGeom,ih]; by_cases e : n%2=0
        · rw [ite_eq_left e,ite_eq_right (by omega)]; grind only
        · rw [ite_eq_right e,ite_eq_left (by omega)]; grind only
    by_cases e : j%2=0
    · exact ⟨1,by rw [value,ite_eq_left e]; rfl,by omega⟩
    · exact ⟨0,by rw [value,ite_eq_right e]; rfl,by omega⟩

private theorem quadraticDivisorSum_powers {M p m : Nat} (χ : DirichletChar M)
    (hp : Near.IsPrime p) (hm : 0<m) (pc : ¬p∣m) (j : Nat) :
    quadraticDivisorSum χ (p^j*m)=localGeom (χ p) j*quadraticDivisorSum χ m := by
  have pp : 0<p := by have := hp.1; omega
  have nonmult (j : Nat) : ((positiveDivisors (p^j*m)).filter (fun d => decide (¬p∣d))).Perm
      (positiveDivisors m) := by
    apply (List.perm_ext_iff_of_nodup ((positiveDivisors_nodup _).filter _) (positiveDivisors_nodup _)).mpr
    intro d
    simp only [List.mem_filter,decide_eq_true_eq,mem_positiveDivisors]
    have fpos := Nat.mul_pos (Nat.pow_pos pp (n:=j)) hm
    constructor
    · rintro ⟨⟨_,dp,dd⟩,nd⟩
      have cp : d.Coprime p := by
        rcases hp.2 (d.gcd p) (Nat.gcd_dvd_right ..) with e|e
        · exact e
        · exact False.elim (nd (e ▸ Nat.gcd_dvd_left ..))
      exact ⟨by omega,dp,(cp.pow_right j).dvd_of_dvd_mul_left dd⟩
    · rintro ⟨_,dp,dd⟩
      exact ⟨⟨by omega,dp,Nat.dvd_trans dd ⟨_,Nat.mul_comm ..⟩⟩,fun pd=>pc (Nat.dvd_trans pd dd)⟩
  induction j with
  | zero => simp only [Nat.pow_zero,localGeom,Semiring.one_mul]
  | succ j ih =>
    have pos := Nat.mul_pos (Nat.pow_pos pp (n:=j)) hm
    rw [show p^(j+1)*m=p*(p^j*m) by rw [Nat.pow_succ]; grind only]
    unfold quadraticDivisorSum
    rw [listSum_perm _ (divisors_prime_mul hp pos),listSum_append,listSum_perm _ (nonmult j),listSum_map]
    simp only [Int.natCast_mul,χ.map_mul,listSum_scale]
    change quadraticDivisorSum χ m + χ p*quadraticDivisorSum χ (p^j*m) = _
    rw [ih,localGeom]; unfold quadraticDivisorSum; grind only

/-- A real-character divisor sum is a nonnegative integer and is positive at every square. -/
theorem quadraticDivisorSum_natural {M : Nat} (χ : DirichletChar M) (sq : χ*χ=1) (n : Nat)
    (hn : 0<n) : (∃ t : Nat, quadraticDivisorSum χ n=(t:Complex)) ∧
      (∃ u : Nat, 0<u ∧ quadraticDivisorSum χ (n*n)=(u:Complex)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n=1
    · subst n
      have val : quadraticDivisorSum χ 1=1 := by
        change listSum (fun d : Nat => χ d) [1]=1
        rw [listSum,listSum,Semiring.add_zero]; exact χ.map_one
      exact ⟨⟨1,val⟩,⟨1,by decide,val⟩⟩
    obtain ⟨p,hp,pd⟩ := Near.exists_prime_dvd (by omega : 2≤n)
    let j := padicValNat p n
    have j1 : 1≤j := (prime_pow_dvd_iff_le_padicValNat hp.1 hn 1).mp (by simpa using pd)
    have dvd := (prime_pow_dvd_iff_le_padicValNat hp.1 hn j).mpr (Nat.le_refl j)
    obtain ⟨m,fac⟩ := dvd
    have mp : 0<m := Nat.pos_of_ne_zero (fun z => by rw [z,Nat.mul_zero] at fac; omega)
    have pc : ¬p∣m := by
      rintro ⟨t,rfl⟩
      have e : p^(j+1)∣n := ⟨t,by rw [fac,Nat.pow_succ,Nat.mul_assoc]⟩
      have := (prime_pow_dvd_iff_le_padicValNat hp.1 hn _).mp e
      change j+1≤j at this; omega
    have mlt : m<n := by
      have greater : 1<p^j := Nat.one_lt_pow (by omega) hp.1
      rw [fac]; simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right greater mp
    obtain ⟨⟨a,ea⟩,⟨b,bp,eb⟩⟩ := ih m mlt mp
    obtain ⟨v,ev,_⟩ := geom_nat (quadratic_values χ sq p) j
    obtain ⟨w,ew,wp⟩ := geom_nat (quadratic_values χ sq p) (j+j)
    refine ⟨⟨v*a,?_⟩,⟨w*b,Nat.mul_pos (wp (by omega)) bp,?_⟩⟩
    · rw [fac,quadraticDivisorSum_powers χ hp mp pc,ev,ea,Semiring.natCast_mul]
    · have pc' : ¬p∣m*m := fun h => (Near.prime_dvd_mul hp h).elim pc pc
      rw [fac,show (p^j*m)*(p^j*m)=p^(j+j)*(m*m) by rw [Nat.pow_add]; grind only,
        quadraticDivisorSum_powers χ hp (Nat.mul_pos mp mp) pc',ew,eb,Semiring.natCast_mul]

private def excPrefix (f : Nat → Complex) (n : Nat) := listSum (fun i => f (i+1)) (List.range n)

private theorem prefix_add_shift (f : Nat → Complex) (Y k : Nat) :
    excPrefix f (Y+k)=excPrefix f Y+excPrefix (fun n=>f (Y+n)) k := by
  simp only [excPrefix,List.range_add,listSum_append,listSum_map,Nat.add_assoc]

private theorem prefix_succ (f : Nat → Complex) (k : Nat) : excPrefix f (k+1)=excPrefix f k+f (k+1) := by
  simp only [excPrefix,List.range_succ,listSum_append,listSum,Semiring.add_zero]

private theorem prefix_sub_norm (a b : Complex) : cNorm (a-b)≤cNorm a+cNorm b := by
  simpa only [Ring.sub_eq_add_neg,cNorm_neg] using cNorm_add_le a (-b)

/-- Abel partial summation with monotone nonnegative weights. -/
private theorem prefix_abel (f : Nat → Complex) {C : Real} (bound : ∀ k, cNorm (excPrefix f k)≤C)
    (w : Nat → Real) (pos : ∀ i, 0≤w i) (dec : ∀ i, w (i+1)≤w i) (k : Nat) :
    cNorm (excPrefix (fun i=>f i*ofReal (w i)) k) ≤ C*w 0 := by
  let F := excPrefix f
  let T := excPrefix (fun i=>f i*ofReal (w i))
  have rem (n : Nat) : cNorm (T n-F n*ofReal (w n)) ≤ C*(w 0-w n) := by
    induction n with
    | zero =>
      change cNorm (0-0*ofReal (w 0))≤_
      rw [Semiring.zero_mul,show (0:Complex)-0=0 by grind only,cNorm_zero]; grind only
    | succ n ih =>
      have hT : T (n+1)=T n+f (n+1)*ofReal (w (n+1)) := prefix_succ .. 
      have hF : F (n+1)=F n+f (n+1) := prefix_succ ..
      have e : T (n+1)-F (n+1)*ofReal (w (n+1)) = (T n-F n*ofReal (w n))+F n*ofReal (w n-w (n+1)) := by
        rw [hT,hF,ofReal_sub]; grind only
      have d : 0≤w n-w (n+1) := by have := dec n; grind only
      have h := cNorm_add_le (T n-F n*ofReal (w n)) (F n*ofReal (w n-w (n+1)))
      rw [e]; rw [cNorm_mul,cNorm_ofReal_nonneg d] at h
      have upper := OrderedRing.mul_le_mul_of_nonneg_right (bound n) d
      change cNorm (F n)*(w n-w (n+1))≤_ at upper
      grind only
  have tri := cNorm_add_le (T k-F k*ofReal (w k)) (F k*ofReal (w k))
  rw [show T k-F k*ofReal (w k)+F k*ofReal (w k)=T k by grind only,cNorm_mul,cNorm_ofReal_nonneg (pos k)] at tri
  have major := OrderedRing.mul_le_mul_of_nonneg_right (bound k) (pos k)
  change cNorm (F k)*w k≤_ at major
  change cNorm (T k)≤_; have := rem k; grind only

private theorem shift_prefix_bound {f : Nat → Complex} {C : Real} (bound : ∀ k, cNorm (excPrefix f k)≤C)
    (Y k : Nat) : cNorm (excPrefix (fun n=>f (Y+n)) k)≤2*C := by
  have e := prefix_add_shift f Y k
  rw [show excPrefix (fun n=>f (Y+n)) k = excPrefix f (Y+k)-excPrefix f Y by grind only]
  have := prefix_sub_norm (excPrefix f (Y+k)) (excPrefix f Y)
  have := bound (Y+k); have := bound Y; grind only

private theorem excCast {n : Nat} (hn : 0<n) : 0<(n:Real) :=
  (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hn)

private theorem excCastLe {m n : Nat} (h : m≤n) : (m:Real)≤(n:Real) :=
  (Real.ofRat_le_ofRat _ _).mpr (by exact Rat.natCast_le_natCast.mpr h)

private theorem partialAnalytic {M : Nat} (χ : DirichletChar M) (n : Nat) (z : Complex) :
    AnalyticAt (fun s => excPrefix (fun i=>χ i*cpow (i:Real) (-s)) n) z := by
  induction n with
  | zero => exact analyticAt_const 0 z
  | succ n ih =>
    let l := ofReal (Real.log ((n+1:Nat):Real))
    have h := (analyticAt_exp ((-l)*z+0)).comp_affine (-l) 0
    have e (w : Complex) : (-l)*w+0=(-w)*l := by grind only
    rw [show (fun w => exp ((-l)*w+0))=fun w=>cpow ((n+1:Nat):Real) (-w) from funext (fun w=>congrArg exp (e w))] at h
    simpa only [prefix_succ] using ih.add (h.mul_left (χ (n+1:Nat)))

/-- If the central value vanishes, every initial harmonic sum is O(1/Y). -/
private theorem central_harmonic_estimate {M : Nat} (mp : 0<M) (χ : DirichletChar M) (nc : χ≠1)
    (van : entireL χ 1=0) {C : Real} (bound : ∀ k, cNorm (excPrefix (fun n=>χ n) k)≤C)
    (Y : Nat) (yp : 0<Y) :
    cNorm (excPrefix (fun i => χ i*ofReal (i:Real)⁻¹) Y) ≤ (2*C+3)*(Y:Real)⁻¹ := by
  have y := excCast yp
  let ε := (Y:Real)⁻¹
  have ep : 0<ε := by dsimp [ε]; ton_prove
  have op : 0<(1:Complex).re := by change (0:Real)<1; grind only
  let P (s : Complex) := excPrefix (fun i=>χ i*cpow (i:Real) (-s)) Y
  obtain ⟨δ,dpos,nearP⟩ := (partialAnalytic χ Y 1).continuousAt ε ep
  obtain ⟨δ',dpos',nearL⟩ := (analyticAt_entireL_of_pos_re mp χ op).continuousAt ε ep
  obtain ⟨h,hp,hd,hd'⟩ := common_radius dpos dpos'
  let σ : Real := 1+h/2
  have right : 1<σ := by dsimp [σ]; grind only
  have close : cNorm (ofReal σ-1)=h/2 := by
    rw [show ofReal σ-1=ofReal (h/2) by dsimp [σ]; rw [ofReal_add]; change (1:Complex)+_-1=_; grind only,
      cNorm_ofReal_nonneg (by grind only)]
  have diff := nearP (ofReal σ) (by rw [close]; grind only)
  have small := nearL (ofReal σ) (by rw [close]; grind only)
  rw [van,show entireL χ (ofReal σ)-0=entireL χ (ofReal σ) by grind only] at small
  have s : 1<(ofReal σ).re := right
  have H := (LSeriesHasSum.of_abs (absolute_dirichletSeries (s:=ofReal σ)
    (fun n _ => χ.norm_le_one mp (n:Int)) s)).seqLimit
  rw [←dirichletL_eq_dirichletSeries χ s,←entireL_eq_of_nonprincipal nc] at H
  obtain ⟨N,large⟩ := H ε ep
  let K := max Y N-Y
  have Nk : N≤Y+K := by dsimp [K]; omega
  have approx := large (Y+K) Nk
  let w (d : Nat) := Real.exp (-σ*Real.log ((Y+d:Nat):Real))
  have pos (d : Nat) : 0≤w d := Preorder.le_of_lt (Real.exp_pos _)
  have dec (d : Nat) : w (d+1)≤w d := by
    apply Real.exp_mono
    have inc := Real.log_mono_positive (excCast (by omega : 0<Y+d)) (excCastLe (by omega : Y+d≤Y+(d+1)))
    have := OrderedRing.mul_le_mul_of_nonneg_left inc (by grind only : 0≤σ)
    grind only
  have tail := prefix_abel (fun d=>χ (Y+d:Nat)) (shift_prefix_bound bound Y) w pos dec K
  have wp : w 0≤ε := by
    change Real.exp (-σ*Real.log ((Y+0:Nat):Real))≤(Y:Real)⁻¹
    rw [Nat.add_zero,← Real.exp_log y,← Real.exp_neg,Real.log_exp]
    apply Real.exp_mono
    have logpos := Real.log_mono_positive (by grind only : (0:Real)<1) (show 1≤(Y:Real) from excCastLe (by omega : 1≤Y))
    rw [Real.log_one] at logpos
    have := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt right) logpos
    grind only
  have func (i : Nat) : cpow (i:Real) (-ofReal σ)=ofReal (Real.exp (-σ*Real.log (i:Real))) := by
    unfold cpow
    rw [show -ofReal σ*ofReal (Real.log (i:Real))=ofReal (-σ*Real.log (i:Real)) by ton_prove,exp_ofReal]
  let f (i : Nat) := χ i*cpow (i:Real) (-ofReal σ)
  change cNorm (excPrefix f (Y+K)-entireL χ (ofReal σ))<ε at approx
  rw [prefix_add_shift] at approx
  have tailEq : excPrefix (fun n=>f (Y+n)) K=excPrefix (fun n => χ (Y+n:Nat)*ofReal (w n)) K := by
    unfold f w; simp only [func]
  rw [tailEq] at approx
  have cz : 0≤C := Std.le_trans (cNorm_nonneg _) (bound 0)
  have tailB := Std.le_trans tail (OrderedRing.mul_le_mul_of_nonneg_left wp (by grind only : 0≤2*C))
  have a : cNorm (excPrefix f Y-P 1)<ε := diff
  let T := excPrefix (fun n=>χ (Y+n:Nat)*ofReal (w n)) K
  change cNorm (T)≤_ at tailB
  change cNorm (excPrefix f Y+T-entireL χ (ofReal σ))<ε at approx
  have tri1 := cNorm_add_le (excPrefix f Y+T-entireL χ (ofReal σ)) (entireL χ (ofReal σ))
  rw [show excPrefix f Y+T-entireL χ (ofReal σ)+entireL χ (ofReal σ)=excPrefix f Y+T by grind only] at tri1
  have tri2 := prefix_sub_norm (excPrefix f Y+T) T
  rw [show excPrefix f Y+T-T=excPrefix f Y by grind only] at tri2
  have tri3 := prefix_sub_norm (excPrefix f Y) (excPrefix f Y-P 1)
  rw [show excPrefix f Y-(excPrefix f Y-P 1)=P 1 by grind only] at tri3
  have upper : cNorm (P 1)≤(2*C+3)*ε := by grind only
  have atOne (i : Nat) (ip : 0<i) : cpow (i:Real) (-1)=ofReal (i:Real)⁻¹ := by
    rw [cpow,show (-1:Complex)*ofReal (Real.log (i:Real))=ofReal (-Real.log (i:Real)) by ton_prove,
      exp_ofReal,Real.exp_neg,Real.exp_log (excCast ip)]
  have eq : P 1=excPrefix (fun i => χ i*ofReal (i:Real)⁻¹) Y := by
    apply listSum_congr_on; intro i _; exact congrArg (fun z : Complex => χ (i+1:Nat)*z) (atOne (i+1) (by omega))
  rwa [eq] at upper

private def upto (n : Nat) := (List.range n).map (fun i=>i+1)
private theorem upto_mem {i n : Nat} : i∈upto n ↔ 0<i ∧ i≤n := by
  simp only [upto,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  · rintro ⟨a,b⟩; exact ⟨i-1,by omega,by omega⟩
private theorem upto_nodup (n : Nat) : (upto n).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp (fun e h=>e (Nat.add_right_cancel h)))
private theorem excPrefix_upto (f : Nat → Complex) (n : Nat) : excPrefix f n=listSum f (upto n) :=
  (listSum_map ..).symm
private theorem upto_len (n : Nat) : (upto n).length=n := by simp [upto]

private theorem upto_cut {d X : Nat} (dp : 0<d) :
    ((upto X).filter (fun k=>decide (d*k≤X))).Perm (upto (X/d)) := by
  apply (List.perm_ext_iff_of_nodup ((upto_nodup _).filter _) (upto_nodup _)).mpr
  intro k
  simp only [List.mem_filter,decide_eq_true_eq,upto_mem,Nat.le_div_iff_mul_le dp,Nat.mul_comm k d]
  have := Nat.div_le_self X d
  constructor
  · grind only
  · rintro ⟨kpos,dk⟩
    have small := (Nat.le_div_iff_mul_le dp).mpr (by rwa [Nat.mul_comm] : k*d≤X)
    exact ⟨⟨kpos,by omega⟩,dk⟩

private theorem smooth_regroup {M : Nat} (χ : DirichletChar M) (w : Nat → Complex) (X : Nat) :
    excPrefix (fun n => w n * quadraticDivisorSum χ n) X =
      listSum (fun d : Nat => χ d * listSum (fun k => if d*k≤X then w (d*k) else 0) (upto X)) (upto X) := by
  rw [excPrefix_upto]
  have divs (n : Nat) (mem : n∈upto X) : (positiveDivisors n).Perm ((upto X).filter (fun d=>decide (d∣n))) := by
    apply (List.perm_ext_iff_of_nodup (positiveDivisors_nodup _) ((upto_nodup _).filter _)).mpr
    intro d; rw [mem_positiveDivisors,List.mem_filter,upto_mem,decide_eq_true_eq]
    have h := upto_mem.mp mem
    constructor
    · rintro ⟨_,dp,dr⟩; exact ⟨⟨dp,Nat.le_trans (Nat.le_of_dvd h.1 dr) h.2⟩,dr⟩
    · grind only
  have r (n : Nat) (mem : n∈upto X) : w n*quadraticDivisorSum χ n =
      listSum (fun d : Nat => if d∣n then w n*χ d else 0) (upto X) := by
    rw [quadraticDivisorSum,listSum_perm _ (divs n mem),←listSum_scale,listSum_filter]; simp only [decide_eq_true_eq]
  rw [listSum_congr_on r,listSum_swap]
  apply listSum_congr_on; intro d mem
  have dp := (upto_mem.mp mem).1
  have perm : ((upto X).filter (fun n=>decide (d∣n))).Perm
      (((upto X).filter (fun k=>decide (d*k≤X))).map (fun k=>d*k)) := by
    apply (List.perm_ext_iff_of_nodup ((upto_nodup _).filter _) (List.pairwise_map.mpr
      (((upto_nodup _).filter _).imp (fun ne same=>ne (Nat.eq_of_mul_eq_mul_left dp same))))).mpr
    intro n
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_map,upto_mem]
    constructor
    · rintro ⟨⟨np,nx⟩,k,rfl⟩
      have kp : 0<k := by by_cases z : k=0 <;> simp_all <;> omega
      have le := Nat.le_of_dvd np (show k∣d*k from ⟨d,Nat.mul_comm ..⟩)
      exact ⟨k,⟨⟨kp,by omega⟩,nx⟩,rfl⟩
    · rintro ⟨k,⟨⟨kp,_⟩,le⟩,rfl⟩; exact ⟨⟨Nat.mul_pos dp kp,le⟩,⟨_,rfl⟩⟩
  have l := listSum_filter (fun n=>w n*χ d) (fun n=>decide (d∣n)) (upto X)
  have rr := listSum_filter (fun k=>w (d*k)) (fun k=>decide (d*k≤X)) (upto X)
  simp only [decide_eq_true_eq] at l rr
  rw [←l,listSum_perm _ perm,listSum_map,←rr,←listSum_scale]
  exact listSum_congr_on (fun _ _=>CommSemiring.mul_comm ..)

private noncomputable def triWeight (X n : Nat) : Real :=
  if n≤X then 1-(n:Real)*(X:Real)⁻¹ else 0

private theorem triWeight_range {X : Nat} (xp : 0<X) (n : Nat) :
    0≤triWeight X n ∧ triWeight X n≤1 := by
  by_cases nx : n≤X
  · have pos := excCast xp
    have inv : 0≤(X:Real)⁻¹ := by ton_prove
    have nn := OrderedRing.natCast_nonneg (R:=Real) (a:=n)
    have lo := OrderedRing.mul_le_mul_of_nonneg_right (excCastLe nx) inv
    rw [Field.mul_inv_cancel (Preorder.ne_of_gt pos)] at lo
    have hi := OrderedRing.mul_nonneg nn inv
    rw [triWeight,ite_eq_left nx]; grind only
  · rw [triWeight,ite_eq_right nx]; grind only

private theorem triWeight_dec {X : Nat} (xp : 0<X) {i j : Nat} (h : i≤j) : triWeight X j≤triWeight X i := by
  by_cases jx : j≤X
  · rw [triWeight,ite_eq_left jx,triWeight,ite_eq_left (Nat.le_trans h jx)]
    have := excCast xp
    have := OrderedRing.mul_le_mul_of_nonneg_right (excCastLe h) (by ton_prove : 0≤(X:Real)⁻¹)
    grind only
  · rw [triWeight,ite_eq_right jx]; exact (triWeight_range xp i).1

private noncomputable def triRow (X d : Nat) := listSum (fun k => triWeight X (d*k)) (upto X)

private theorem smooth_rows {M : Nat} (χ : DirichletChar M) (X : Nat) :
    excPrefix (fun n => ofReal (triWeight X n) * quadraticDivisorSum χ n) X =
      excPrefix (fun d => χ d*ofReal (triRow X d)) X := by
  rw [smooth_regroup,excPrefix_upto]
  apply listSum_congr_on; intro d _; congr 1
  unfold triRow; rw [← listSum_hom ofReal rfl ofReal_add]
  apply listSum_congr_on; intro k _
  by_cases h : d*k≤X
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,triWeight,ite_eq_right h]; rfl

private theorem upto_sum (Q : Nat) : 2*listSum (fun k : Nat => (k:Real)) (upto Q)=(Q:Real)*((Q:Real)+1) := by
  induction Q with
  | zero => change 2*0=(0:Real)*(0+1); grind only
  | succ Q ih =>
    simp only [upto,listSum_map] at ih ⊢
    rw [List.range_succ,listSum_append]
    simp only [listSum,Semiring.add_zero,Semiring.natCast_succ]; grind only

/-- Rounding the triangular kernel in each row costs at most d/X. -/
private theorem triRow_remainder {X d : Nat} (xp : 0<X) (dp : 0<d) :
    ∃ E : Real, 0≤E ∧ E≤(d:Real)*(X:Real)⁻¹ ∧
      triRow X d = (X:Real)*(d:Real)⁻¹/2-1/2+E := by
  let q := X/d
  let r := X%d
  have ra := Nat.mod_lt X dp
  have fac : (X:Real)=(d:Real)*(q:Real)+(r:Real) := by
    have := congrArg (fun n : Nat => (n:Real)) (Nat.div_add_mod X d)
    simp only [Semiring.natCast_add,Semiring.natCast_mul] at this
    exact this.symm
  have px := excCast xp; have pd := excCast dp
  have xd := Field.mul_inv_cancel (Preorder.ne_of_gt px)
  have dd := Field.mul_inv_cancel (Preorder.ne_of_gt pd)
  have rn := OrderedRing.natCast_nonneg (R:=Real) (a:=r)
  have rd := excCastLe (Nat.le_of_lt ra)
  let e := (r:Real)*((d:Real)-(r:Real))*(d:Real)⁻¹*(X:Real)⁻¹/2
  have base : 0≤(r:Real)*((d:Real)-(r:Real)) := OrderedRing.mul_nonneg rn (by change (r:Real)≤(d:Real) at rd; grind only)
  have dx : 0≤(d:Real)⁻¹*(X:Real)⁻¹ := by ton_prove
  have e0 : 0≤e := by dsimp only [e]; have := OrderedRing.mul_nonneg base dx; grind only
  have cmp := OrderedRing.mul_le_mul_of_nonneg_right rd (by grind only : 0≤(d:Real)-(r:Real))
  have dr := OrderedRing.mul_nonneg (Std.le_of_lt pd) rn
  have raw : (r:Real)*((d:Real)-(r:Real))≤(d:Real)*(d:Real) := by grind only
  have upper := OrderedRing.mul_le_mul_of_nonneg_right raw dx
  have rightEq : (d:Real)*d*((d:Real)⁻¹*(X:Real)⁻¹)=(d:Real)*(X:Real)⁻¹ := by rw [Semiring.mul_assoc (d:Real),←Semiring.mul_assoc (d:Real) (d:Real)⁻¹,dd,Semiring.one_mul]
  have leftEq : (r:Real)*((d:Real)-r)*((d:Real)⁻¹*(X:Real)⁻¹)=2*e := by dsimp only [e]; grind only
  rw [rightEq,leftEq] at upper
  refine ⟨e,e0,by grind only,?_⟩
  let g (k : Nat) := 1-(d:Real)*(k:Real)*(X:Real)⁻¹
  have rrow : triRow X d = listSum g (upto q) := by
    rw [←listSum_perm g (upto_cut (X:=X) dp),listSum_filter]; unfold triRow
    apply listSum_congr_on; intro k _
    simp only [decide_eq_true_eq,triWeight,g,Semiring.natCast_mul]
  have eSum (k : Nat) : g k=1+(-((d:Real)*(X:Real)⁻¹))*(k:Real) := by dsimp only [g]; grind only
  rw [rrow,funext eSum,listSum_add,listSum_const,upto_len,listSum_scale]
  have Q := upto_sum q
  dsimp only [e]
  grind only

private theorem smooth_norm_sum {I : Type} (f : I→Complex) (b : I→Real) (L : List I)
    (hb : ∀ i∈L, cNorm (f i)≤b i) : cNorm (listSum f L)≤listSum b L := by
  induction L with
  | nil => exact Std.le_of_eq cNorm_zero
  | cons i L ih =>
    have tri := cNorm_add_le (f i) (listSum f L)
    have first := hb i (List.mem_cons_self ..); have last := ih (fun j h=>hb j (List.mem_cons_of_mem _ h))
    change cNorm (f i+listSum f L)≤b i+listSum b L; grind only

private theorem smooth_large {M : Nat} (χ : DirichletChar M) {C : Real}
    (bound : ∀ k, cNorm (excPrefix (fun n=>χ n) k)≤C) {X Y : Nat} (xp : 0<X) (yp : 0<Y) :
    cNorm (excPrefix (fun n=>χ (Y+n:Nat)*ofReal (triRow X (Y+n))) (X-Y)) ≤ (X/Y:Nat)* (2*C) := by
  let K := X-Y
  let h (k : Nat) := excPrefix (fun n=>χ (Y+n:Nat)*ofReal (triWeight X ((Y+n)*k))) K
  have eq : excPrefix (fun n=>χ (Y+n:Nat)*ofReal (triRow X (Y+n))) K = listSum h (upto X) := by
    rw [excPrefix_upto]
    have row (n : Nat) : χ (Y+n:Nat)*ofReal (triRow X (Y+n)) =
        listSum (fun k=>χ (Y+n:Nat)*ofReal (triWeight X ((Y+n)*k))) (upto X) := by
      rw [triRow,←listSum_hom ofReal rfl ofReal_add,listSum_scale]
    rw [funext row,listSum_swap]; apply listSum_congr_on; intro _ _; exact (excPrefix_upto ..).symm
  have C0 : 0≤C := Std.le_trans (cNorm_nonneg _) (bound 0)
  have single (k : Nat) (hk : k∈upto X) : cNorm (h k)≤if k≤X/Y then 2*C else 0 := by
    by_cases small : k≤X/Y
    · rw [ite_eq_left small]
      let w (n : Nat) := triWeight X ((Y+n)*k)
      have b := prefix_abel (fun n=>χ (Y+n:Nat)) (shift_prefix_bound bound Y) w (fun i=>(triWeight_range xp _).1)
        (fun i=>triWeight_dec xp (Nat.mul_le_mul_right k (by omega : Y+i≤Y+(i+1)))) K
      exact Std.le_trans b (by have t:=OrderedRing.mul_le_mul_of_nonneg_left (triWeight_range xp ((Y+0)*k)).2 (by grind only : 0≤2*C); rwa [Semiring.mul_one] at t)
    · rw [ite_eq_right small]
      have big : ¬ Y*k≤X := fun e => small ((Nat.le_div_iff_mul_le yp).mpr (by rwa [Nat.mul_comm] : k*Y≤X))
      have vanish (n : Nat) : χ (Y+n:Nat)*ofReal (triWeight X ((Y+n)*k))=0 := by
        have nk := Nat.mul_le_mul_right k (Nat.le_add_right Y n)
        rw [triWeight,ite_eq_right (by omega),show ofReal 0=0 from rfl,Semiring.mul_zero]
      change cNorm (listSum _ _)≤_
      simp only [vanish,listSum_zero,cNorm_zero]; exact Std.le_refl _
  let z : Nat := X/Y
  have filter : ((upto X).filter (fun k=>decide (k≤z))).Perm (upto z) := by
    apply (List.perm_ext_iff_of_nodup ((upto_nodup _).filter _) (upto_nodup _)).mpr
    intro k; simp only [List.mem_filter,decide_eq_true_eq,upto_mem]; have := Nat.div_le_self X Y; change z≤X at this; grind only
  have sum := smooth_norm_sum h (fun k=>if k≤z then 2*C else 0) (upto X) single
  have v := listSum_filter (fun _=>(2*C)) (fun k=>decide (k≤z)) (upto X)
  simp only [decide_eq_true_eq] at v
  rw [←v,listSum_perm _ filter,listSum_const,upto_len] at sum
  rw [eq]; exact sum

private theorem smooth_small {M : Nat} (mp : 0<M) (χ : DirichletChar M) (nc : χ≠1)
    (van : entireL χ 1=0) {C : Real} (bound : ∀ k, cNorm (excPrefix (fun n=>χ n) k)≤C)
    {X Y : Nat} (xp : 0<X) (yp : 0<Y) :
    cNorm (excPrefix (fun n=>χ n*ofReal (triRow X n)) Y) ≤
      ((X:Real)/2)*((2*C+3)*(Y:Real)⁻¹) + C/2 + (Y:Real)*((Y:Real)*(X:Real)⁻¹) := by
  classical
  let e (d : Nat) := triRow X d - ((X:Real)*(d:Real)⁻¹/2-1/2)
  let V := excPrefix (fun n => χ n*ofReal (n:Real)⁻¹) Y
  let S := excPrefix (fun n => χ n) Y
  let U := excPrefix (fun n => χ n*ofReal (e n)) Y
  let p := ofReal ((X:Real)/2)
  let q := ofReal (-(1/2:Real))
  have eq : excPrefix (fun n=>χ n*ofReal (triRow X n)) Y=p*V+q*S+U := by
    dsimp only [V,S,U,excPrefix]
    rw [←listSum_scale,← listSum_scale,←listSum_add,←listSum_add]
    apply listSum_congr_on; intro i _
    change χ (i+1:Nat)*ofReal (triRow X (i+1))= p*(χ (i+1:Nat)*ofReal ((i+1:Nat):Real)⁻¹)+q*χ (i+1:Nat)+χ (i+1:Nat)*ofReal (e (i+1))
    rw [show triRow X (i+1)=((X:Real)/2)*((i+1:Nat):Real)⁻¹+(-(1/2:Real))+e (i+1) by dsimp only [e]; grind only,
      ofReal_add,ofReal_add,ofReal_mul]
    dsimp only [p,q]; grind only
  have xi := excCast xp
  have uterm (n : Nat) (hn : n∈upto Y) : cNorm (χ n*ofReal (e n))≤(Y:Real)*(X:Real)⁻¹ := by
    have np := upto_mem.mp hn
    obtain ⟨r,rl,ru,t⟩ := triRow_remainder xp np.1
    have er : e n=r := by dsimp only [e]; rw [t]; grind only
    rw [cNorm_mul,er,cNorm_ofReal_nonneg rl]
    have b := OrderedRing.mul_le_mul_of_nonneg_right (χ.norm_le_one mp n) rl
    have c := OrderedRing.mul_le_mul_of_nonneg_right (excCastLe np.2) (by ton_prove : 0≤(X:Real)⁻¹)
    rw [Semiring.one_mul] at b
    exact Std.le_trans b (Std.le_trans ru c)
  have ur := smooth_norm_sum _ (fun _=>(Y:Real)*(X:Real)⁻¹) _ uterm
  rw [listSum_const,upto_len,←excPrefix_upto] at ur
  have vp := central_harmonic_estimate mp χ nc van bound Y yp
  have pp : cNorm p=(X:Real)/2 := cNorm_ofReal_nonneg (by grind only)
  have qp : cNorm q=1/2 := by
    rw [show q= -ofReal (1/2) by dsimp only [q]; ton_prove,cNorm_neg,cNorm_ofReal_nonneg (by grind only)]
  have vl := OrderedRing.mul_le_mul_of_nonneg_left vp (by grind only : 0≤(X:Real)/2)
  have sl := OrderedRing.mul_le_mul_of_nonneg_left (bound Y) (by grind only : 0≤(1/2:Real))
  have t := cNorm_add_le (p*V) (q*S); rw [cNorm_mul,cNorm_mul,pp,qp] at t
  have t2 := cNorm_add_le (p*V+q*S) U
  change cNorm U≤_ at ur; change (X:Real)/2*cNorm V≤_ at vl; change 1/2*cNorm S≤_ at sl
  rw [eq]; grind only

private theorem smooth_square_lower {M X V : Nat} (χ : DirichletChar M) (sq : χ*χ=1)
    (xp : 0<X) (size : 2*(V*V)≤X) :
    (V:Real)/2 ≤ cNorm (excPrefix (fun n=>ofReal (triWeight X n)*quadraticDivisorSum χ n) X) := by
  let f (n : Nat) := (ofReal (triWeight X n)*quadraticDivisorSum χ n).re
  have represent (n a : Nat) (e : quadraticDivisorSum χ n=(a:Complex)) : f n=triWeight X n*(a:Real) := by
    dsimp only [f]; rw [e,mul_re,ofReal_re,ofReal_im,Semiring.zero_mul]
    change triWeight X n*(a:Real)-0=triWeight X n*(a:Real); grind only
  have nn (n : Nat) : 0≤f n := by
    by_cases z : n=0
    · subst n; dsimp only [f]; rw [show quadraticDivisorSum χ 0=0 from rfl,Semiring.mul_zero]; exact Std.le_refl _
    obtain ⟨a,e⟩ := (quadraticDivisorSum_natural χ sq n (by omega)).1
    rw [represent n a e]
    exact OrderedRing.mul_nonneg (triWeight_range xp n).1 (OrderedRing.natCast_nonneg (R:=Real) (a:=a))
  let J := (upto V).map (fun i=>i*i)
  have nd : J.Nodup := List.pairwise_map.mpr ((upto_nodup V).imp (fun ne same=>ne (Nat.mul_self_inj.mp same)))
  have sub : J⊆upto X := by
    intro d hd; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    have h := upto_mem.mp hi
    have le := Nat.mul_self_le_mul_self_iff.mpr h.2
    exact upto_mem.mpr ⟨Nat.mul_pos h.1 h.1,by omega⟩
  have order := sumRealOver_le_of_subset nn nd sub
  have value (i : Nat) (hi : i∈upto V) : 1/2≤f (i*i) := by
    have h := upto_mem.mp hi
    obtain ⟨a,ap,e⟩ := (quadraticDivisorSum_natural χ sq i h.1).2
    have le := Nat.mul_self_le_mul_self_iff.mpr h.2
    have b := excCastLe (show 2*(i*i)≤X by omega)
    have x := excCast xp
    have upper := OrderedRing.mul_le_mul_of_nonneg_right b (by ton_prove : 0≤(X:Real)⁻¹)
    rw [Field.mul_inv_cancel (Preorder.ne_of_gt x),Semiring.natCast_mul] at upper
    change 2*((i*i:Nat):Real)*(X:Real)⁻¹≤1 at upper
    have t : 1/2≤triWeight X (i*i) := by rw [triWeight,ite_eq_left (by omega)]; grind only
    have aa : (1:Real)≤(a:Real) := excCastLe (by omega : 1≤a)
    have c := OrderedRing.mul_le_mul_of_nonneg_left aa (triWeight_range xp (i*i)).1
    rw [Semiring.mul_one] at c
    rw [represent _ _ e]; exact Std.le_trans t c
  have lower := listSum_mono (f:=fun _ => (1/2:Real)) (g:=fun i=>f (i*i)) (upto V) value
  rw [listSum_const,upto_len] at lower
  change listSum f ((upto V).map (fun i=>i*i))≤listSum f (upto X) at order
  rw [listSum_map] at order
  have realSum := listSum_hom Complex.re (show (0:Complex).re=0 from rfl) Complex.add_re
    (fun n=>ofReal (triWeight X n)*quadraticDivisorSum χ n) (upto X)
  change listSum f (upto X)=_ at realSum
  rw [realSum] at order; rw [excPrefix_upto]
  have norm := re_le_cNorm (listSum (fun n=>ofReal (triWeight X n)*quadraticDivisorSum χ n) (upto X))
  grind only

/-- A nonprincipal real Dirichlet character has nonzero value at one. -/
theorem entireL_one_ne_zero_of_quadratic {M : Nat} (mp : 0<M) (χ : DirichletChar M)
    (nc : χ≠1) (sq : χ*χ=1) : entireL χ 1≠0 := by
  intro van
  let C := 2*Real.sqrt (M:Real)*(1+Real.log (M:Real))
  have bd (k : Nat) : cNorm (excPrefix (fun n=>χ n) k)≤C := polya_vinogradov mp χ nc k
  have c0 : 0≤C := Std.le_trans (cNorm_nonneg _) (bd 0)
  obtain ⟨t,big⟩ := Real.exists_nat_gt (20*C+20)
  change 20*C+20<(t:Real) at big
  have tp : 0<t := Nat.pos_of_ne_zero (fun z => by
    rw [z,Semiring.natCast_zero] at big; grind only)
  let u := t*t
  let v := u*t
  let Y := u*u
  let X := 2*(v*v)
  have up : 0<u := Nat.mul_pos tp tp
  have vp : 0<v := Nat.mul_pos up tp
  have yp : 0<Y := Nat.mul_pos up up
  have xp : 0<X := Nat.mul_pos (by decide) (Nat.mul_pos vp vp)
  have fac : X=(2*u)*Y := by dsimp only [X,Y,u,v]; grind only
  have yx : Y≤X := Nat.le_of_dvd xp ⟨2*u,fac.trans (Nat.mul_comm ..)⟩
  let F (n : Nat) := χ n*ofReal (triRow X n)
  have lower : (v:Real)/2≤cNorm (excPrefix F X) := by
    have h := smooth_square_lower (M:=M) (V:=v) χ sq xp (Nat.le_refl X)
    rw [smooth_rows] at h; exact h
  have small := smooth_small mp χ nc van bd (X:=X) (Y:=Y) xp yp
  have large := smooth_large χ bd (X:=X) (Y:=Y) xp yp
  have split : excPrefix F X=excPrefix F Y+excPrefix (fun n=>F (Y+n)) (X-Y) := by
    conv => lhs; arg 2; rw [show X=Y+(X-Y) by omega]
    exact prefix_add_shift F Y (X-Y)
  have tri := cNorm_add_le (excPrefix F Y) (excPrefix (fun n=>F (Y+n)) (X-Y))
  rw [←split] at tri
  change cNorm (excPrefix F Y)≤_ at small
  change cNorm (excPrefix (fun n=>F (Y+n)) (X-Y))≤_ at large
  have div : X/Y=2*u := by rw [fac,Nat.mul_div_cancel _ yp]
  have ry := excCast yp; have rx := excCast xp
  have iy := Field.mul_inv_cancel (Preorder.ne_of_gt ry); have ix := Field.mul_inv_cancel (Preorder.ne_of_gt rx)
  have rf : (X:Real)=2*(u:Real)*(Y:Real) := by rw [fac,Semiring.natCast_mul,Semiring.natCast_mul]; rfl
  have ry2 : (Y:Real)*(Y:Real)=((u:Real)/2)*(X:Real) := by
    rw [rf,show (Y:Real)=(u:Real)*(u:Real) from Semiring.natCast_mul ..]; grind only
  have aux : (X:Real)/2*((2*C+3)*(Y:Real)⁻¹)=(u:Real)*(2*C+3) := by
    rw [rf]; grind only
  have aux2 : (Y:Real)*((Y:Real)*(X:Real)⁻¹)=(u:Real)/2 := by
    rw [←Semiring.mul_assoc,ry2,Semiring.mul_assoc,ix,Semiring.mul_one]
  rw [aux,aux2] at small
  rw [div,Semiring.natCast_mul] at large
  change cNorm (excPrefix (fun n => F (Y+n)) (X-Y))≤2*(u:Real)*(2*C) at large
  have uv : (v:Real)=(u:Real)*(t:Real) := Semiring.natCast_mul ..
  have u1 : 1≤(u:Real) := excCastLe (by omega : 1≤u)
  have cb := OrderedRing.mul_le_mul_of_nonneg_right u1 c0
  have tb := OrderedRing.mul_lt_mul_of_pos_left big (excCast up)
  rw [uv] at lower
  grind only

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

private theorem hasSum_listSum {ι α : Type} (L : List α) {f : α → ι → Complex} {a : α → Complex}
    (row : ∀ i, i∈L → HasSum (f i) (a i)) :
    HasSum (fun n => listSum (fun i => f i n) L) (listSum a L) := by
  induction L with
  | nil => exact hasSum_zero
  | cons i L ih => exact (row i List.mem_cons_self).add (ih (fun k h => row k (List.mem_cons_of_mem i h)))

private theorem sum_residue_ite (q : Nat) {r : Nat} (hr : r<q) (z : Complex) :
    listSum (fun i => if i=r then z else 0) (List.range q)=z := by
  have aux (L : List Nat) (hL : L.Nodup) : listSum (fun i => if i=r then z else 0) L = if r∈L then z else 0 := by
    induction L with
    | nil => simp only [listSum,List.not_mem_nil,ite_false]
    | cons i L ih =>
      obtain ⟨nn,nd⟩ := List.nodup_cons.mp hL
      rw [listSum,ih nd]
      by_cases e : i=r
      · subst i; simp only [ite_true,List.mem_cons_self,ite_eq_right nn,Semiring.add_zero]
      · simp only [ite_eq_right e,List.mem_cons,Ne.symm e,false_or,AddCommMonoid.zero_add]
  rw [aux _ List.nodup_range,ite_eq_left (List.mem_range.mpr hr)]

/-- Recombine the q residue-class lattice sums into one integer sum. -/
private theorem hasSum_integer_residues {q : Nat} (hq : 0<q) {f : Int → Complex} {A : Nat → Complex}
    (rows : ∀ a, a<q → HasSum (fun t : Int => f ((a:Int)+t*q)) (A a)) :
    HasSum f (listSum A (List.range q)) := by
  let F := fun (a : Nat) (t : Int) => if a=(t%q).toNat then f t else 0
  have qz : (q:Int)≠0 := by omega
  have row (a : Nat) (ha : a∈List.range q) : HasSum (F a) (A a) := by
    have aq := List.mem_range.mp ha
    let e := fun t : Int => (a:Int)+t*q
    let d := fun t : Int => if a=(t%q).toNat then some (t/q) else none
    have inv (i : Int) : d (e i)=some i := by
      have small : (a:Int)%(q:Int)=a := Int.emod_eq_of_lt (by omega) (by omega)
      dsimp only [e,d]
      rw [Int.add_mul_emod_self_right,small,Int.toNat_natCast,ite_eq_left rfl,Int.add_mul_ediv_right _ _ qz,
        Int.ediv_eq_zero_of_lt (by omega) (by omega),Int.zero_add]
    have eq (t i : Int) (hi : d t=some i) : e i=t := by
      dsimp only [d] at hi
      split at hi
      next h =>
        have aI : (a:Int)=t%q := by rw [h,Int.toNat_of_nonneg (Int.emod_nonneg _ qz)]
        have k : t/q=i := Option.some.inj hi
        dsimp only [e]; rw [←k,aI,Int.emod_add_ediv_mul]
      next => contradiction
    apply ((rows a aq).extendZero e d inv eq).congrFun
    intro t; dsimp only [d,F]
    by_cases h : a=(t%q).toNat
    · rw [ite_eq_left h,ite_eq_left h]
      exact congrArg f (eq t (t/q) (by dsimp only [d]; rw [ite_eq_left h]))
    · rw [ite_eq_right h,ite_eq_right h]
  apply (hasSum_listSum (List.range q) row).congrFun
  intro t; exact sum_residue_ite q (r:=(t%q).toNat) (by have := Int.emod_lt_of_pos t (show 0<(q:Int) by omega); omega) (f t)

/-- Poisson transformation for a Dirichlet character, before replacing its
    finite Fourier transform by the primitive Gauss sum. Both lattice sums are unconditional. -/
theorem character_gaussian_poisson {q : Nat} (hq : 0<q) (χ : DirichletChar q) (j : Fin 2)
    {t : Real} (ht : 0<t) :
    ∃ V : Complex, HasSum (fun n : Int => χ n*ofReal (gaussianMonomial j (t*(n:Real)))) V ∧
      HasSum (fun m : Int => (ofReal ((q:Real)*t))⁻¹*(-I)^j.val*gaussSumAt χ m*
        ofReal (gaussianMonomial j ((m:Real)/((q:Real)*t)))) V := by
  have qR : 0<(q:Real) := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show 1≤q by omega)
    rw [e,Semiring.natCast_add,Semiring.natCast_one]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=d); grind only
  let u := (q:Real)*t
  have up : 0<u := OrderedRing.mul_pos qR ht
  let C := (ofReal u)⁻¹*(-I)^j.val
  let g := fun m : Int => ofReal (gaussianMonomial j ((m:Real)/u))
  let A := fun a : Nat => χ a*gaussianPeriod j u ((a:Real)/q)
  refine ⟨listSum A (List.range q),?_,?_⟩
  · apply hasSum_integer_residues hq
    intro a _
    have row := (gaussian_lattice_sums j up ((a:Real)/q)).1.mul_left (χ a)
    apply row.congrFun
    intro n
    rw [χ.periodic]
    have id := Field.div_mul_cancel (x:=(a:Real)) (Preorder.ne_of_gt qR)
    rw [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast,Ring.intCast_natCast]
    dsimp only [u]; congr 3; grind only
  · let F := fun (a : Nat) (m : Int) => χ a*(C*g m*fourierWave ((m:Real)*((a:Real)/q)))
    have row (a : Nat) (_ : a∈List.range q) : HasSum (F a) (A a) := by
      have abs := gaussian_lattice_abs j (Field.IsOrdered.inv_pos_iff.mpr up) C
      have base : Summable (fun i => ofReal (cNorm (C*g i))) := by
        simpa only [g,Field.div_eq_mul_inv,CommSemiring.mul_comm u⁻¹] using abs
      have sm : Summable (fun m : Int => C*g m*fourierWave ((m:Real)*((a:Real)/q))) := by
        apply summable_of_norm_le (b:=fun i => cNorm (C*g i)) _ base
        intro i; rw [cNorm_mul,fourierWave_norm,Semiring.mul_one]; exact IsPreorder.le_refl _
      have h := (hasSum_tsum_of_summable sm).mul_left (χ a)
      change HasSum (F a) (χ a*latticeFourierSeries (fun m => C*g m) ((a:Real)/q)) at h
      rwa [←gaussian_poisson j up] at h
    apply (hasSum_listSum (List.range q) row).congrFun
    intro m
    have eq (a : Nat) : F a m = (C*g m)*(χ a*additiveCharacter q (m*a)) := by
      dsimp only [F,additiveCharacter]
      rw [Ring.intCast_mul,Ring.intCast_natCast,show (m:Real)*(((a:Real)/(q:Real)))=((m:Real)*(a:Real))/q by rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]; grind only]
      grind only
    rw [listSum_congr_on (fun a _ => eq a),listSum_scale]
    change (C*g m)*gaussSumAt χ m=C*gaussSumAt χ m*g m
    grind only

/-- At every integer frequency, the primitive finite Fourier transform is the
    conjugate character times its Gauss sum, including nonunit frequencies. -/
theorem gaussSumAt_primitive {q : Nat} (hq : 0<q) (χ : DirichletChar q) (prim : χ.IsPrimitive) (m : Int) :
    gaussSumAt χ m=gaussSum χ*χ.conjugate m := by
  have conjugate : χ.conjugate m=conj (χ m) := rfl
  rw [conjugate]
  by_cases p : m.natAbs.Coprime q
  · have h := gaussSumAt_mul_unit hq χ 1 m p
    rw [Int.one_mul,gaussSumAt_one] at h
    have one := χ.mul_conjugate_self hq m
    rw [DirichletChar.one_apply,ite_eq_left p] at one
    grind only
  · let r := (m%q).toNat
    have eq : (r:Int)=m%q := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have fr : m%q=m+(-(m/q))*q := by have := Int.emod_add_ediv_mul m q; grind only
    have np : ¬r.Coprime q := by
      change ¬(r:Int).natAbs.Coprime q
      rwa [eq,fr,DirichletChar.coprime_periodic]
    have h := gaussSumAt_nonunit hq χ prim np
    rw [eq,gaussSumAt_emod hq] at h
    rw [h,χ.zero_of_nonunit m p,show conj 0=0 by ton_prove,Semiring.mul_zero]

private theorem gaussianMonomial_reflect (j : Fin 2) (x : Real) :
    ofReal (gaussianMonomial j (-x))=(-1:Complex)^j.val*ofReal (gaussianMonomial j x) := by
  unfold gaussianMonomial
  rw [show (-x)^2=x^2 by grind only,show -x=(-1:Real)*x by grind only,CommSemiring.mul_pow,
    ofReal_mul,ofReal_mul,ofReal_mul,ofReal_pow,show ofReal (-1)=(-1:Complex) by ton_prove,Semiring.mul_assoc]

private theorem negOne_squared (j : Fin 2) : (-1:Complex)^j.val*(-1)^j.val=1 := by
  have cases : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
  rcases cases with zero|one
  · rw [zero,Semiring.pow_zero,Semiring.one_mul]
  · rw [one,Semiring.pow_one]; grind only

private theorem two_sided_theta {q : Nat} (hq : 0<q) (χ : DirichletChar q) (j : Fin 2)
    (parity : χ (-1)=(-1)^j.val) {t : Real} (ht : 0<t) :
    HasSum (fun n : Int => χ n*ofReal (gaussianMonomial j (t*(n:Real))))
      (χ 0*ofReal (gaussianMonomial j 0)+2*gaussianTheta j (fun n => χ (n:Int)) t) := by
  let f := fun n : Int => χ n*ofReal (gaussianMonomial j (t*(n:Real)))
  let T := gaussianTheta j (fun n => χ (n:Int)) t
  let Z := χ 0*ofReal (gaussianMonomial j 0)
  obtain ⟨b,bs,_,bound⟩ := gaussian_lattice_majorant j ht 0 0
  have pos : Summable (fun n : Nat => f (n:Int)) := by
    apply summable_of_norm_le (b:=b) _ bs
    intro n
    have h := (bound n 0 (IsPreorder.le_refl _) (IsPreorder.le_refl _)).1
    rw [AddCommMonoid.zero_add] at h
    have p := OrderedRing.mul_le_mul_of_nonneg_right (χ.norm_le_one hq (n:Int))
      (cNorm_nonneg (ofReal (gaussianMonomial j (t*(n:Real)))))
    change cNorm (χ (n:Int)*ofReal (gaussianMonomial j (t*((n:Int):Real))))≤b n
    rw [Ring.intCast_natCast,cNorm_mul]; rw [Semiring.one_mul] at p; grind only
  obtain ⟨P,hs⟩ := pos
  have hT : HasSum (fun n : Nat => f ((n+1:Nat):Int)) T := by
    have h := hasSum_tsum_of_summable (summable_and_norm_gaussianTheta_le j (c:=fun n => χ (n:Int)) (fun n => χ.norm_le_one hq _) ht).1
    apply h.congrFun; intro n
    dsimp only [f]; rw [Ring.intCast_natCast,CommSemiring.mul_comm t]
  have drop := hs.drop 1
  have e (n : Nat) : f ((1+n:Nat):Int)=f ((n+1:Nat):Int) := by rw [Nat.add_comm]
  have pval := (drop.congrFun e).unique hT
  have zval : sumOver (fun n : Nat => f (n:Int)) (List.range 1)=Z := by
    change χ (0:Int)*ofReal (gaussianMonomial j (t*((0:Int):Real)))+0=Z
    rw [Ring.intCast_zero,Semiring.mul_zero,Semiring.add_zero]
  rw [zval] at pval
  have odd (n : Nat) : f ((n+1:Nat):Int)=f (Int.negSucc n) := by
    change _=f (-((n+1:Nat):Int))
    let a : Int := ((n+1:Nat):Int)
    have m : χ (-a)=χ (-1)*χ a := by rw [←χ.map_mul,Int.neg_one_mul]
    change χ a*ofReal (gaussianMonomial j (t*(a:Real)))=χ (-a)*ofReal (gaussianMonomial j (t*((-a:Int):Real)))
    rw [m,parity,Ring.intCast_neg,show t* -(a:Real)= -(t*(a:Real)) by grind only,gaussianMonomial_reflect]
    have := negOne_squared j; grind only
  have all := hasSum_integers (f:=f) hs (hT.congrFun odd)
  change HasSum f (Z+2*T)
  rwa [show Z+2*T=P+T by grind only]

/-- The primitive character transformation of the positive-index theta series.
    The origin terms cover the even principal character at modulus one. -/
theorem primitive_gaussianTheta_functional_equation {q : Nat} (hq : 0<q) (χ : DirichletChar q)
    (prim : χ.IsPrimitive) (j : Fin 2) (parity : χ (-1)=(-1)^j.val) {t : Real} (ht : 0<t) :
    χ 0*ofReal (gaussianMonomial j 0)+2*gaussianTheta j (fun n => χ (n:Int)) t =
      ((ofReal ((q:Real)*t))⁻¹*(-I)^j.val*gaussSum χ) *
        (χ.conjugate 0*ofReal (gaussianMonomial j 0)+
          2*gaussianTheta j (fun n => χ.conjugate (n:Int)) ((q:Real)*t)⁻¹) := by
  have qR : 0<(q:Real) := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show 1≤q by omega)
    rw [e,Semiring.natCast_add,Semiring.natCast_one]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=d); grind only
  let u := (q:Real)*t
  have up : 0<u := OrderedRing.mul_pos qR ht
  have pconj : χ.conjugate (-1)=(-1)^j.val := by
    change conj (χ (-1))=_
    rw [parity]
    have cases : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
    rcases cases with z|o
    · rw [z,Semiring.pow_zero]; ton_prove
    · rw [o,Semiring.pow_one]; ton_prove
  obtain ⟨_,lhs,rhs⟩ := character_gaussian_poisson hq χ j ht
  have base := two_sided_theta hq χ j parity ht
  have dual := (two_sided_theta hq χ.conjugate j pconj (Field.IsOrdered.inv_pos_iff.mpr up)).mul_left
    ((ofReal u)⁻¹*(-I)^j.val*gaussSum χ)
  apply (base.unique lhs).trans
  apply rhs.unique
  apply dual.congrFun
  intro m
  rw [gaussSumAt_primitive hq χ prim,Field.div_eq_mul_inv,show (m:Real)*((q:Real)*t)⁻¹=u⁻¹*(m:Real) by dsimp only [u]; grind only]
  dsimp only [u]; grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators



private theorem unitDifference_integral (s : Complex) (r : Nat) {x : Real} (xp : 0<x) :
    HasIntegralOn (fun t => s*unitDifference (fun u => cpow u (s-1)) r t) x (x+1)
      (unitDifference (fun u => cpow u s) (r+1) x) := by
  induction r generalizing x with
  | zero => exact hasIntegralOn_cpow_slope s xp (by grind only)
  | succ r ih =>
    have shifted := HasIntegralOn.translate 1 (show x≤x+1 by grind only)
      (ih (x:=x+1) (by grind only))
    have comb := shifted.add ((ih xp).mul_left (-1))
    have eq (t : Real) : s*unitDifference (fun u => cpow u (s-1)) r (t+1)+
        (-1)*(s*unitDifference (fun u => cpow u (s-1)) r t)=
        s*unitDifference (fun u => cpow u (s-1)) (r+1) t := by rw [unitDifference]; grind only
    change HasIntegralOn (fun t => s*unitDifference (fun u => cpow u (s-1)) r (t+1)+
      (-1)*(s*unitDifference (fun u => cpow u (s-1)) r t)) _ _ _ at comb
    rw [funext eq] at comb
    have val : unitDifference (fun u => cpow u s) (r+1) (x+1)+
        (-1)*unitDifference (fun u => cpow u s) (r+1) x = unitDifference (fun u => cpow u s) (r+1+1) x := by
      change _ = unitDifference _ (r+1) (x+1)-unitDifference _ (r+1) x; grind only
    rw [val] at comb
    exact comb

/-- Successive integer translates realize the usual falling factorial. -/
noncomputable def fallingFactor : Complex → Nat → Complex
  | _,0 => 1
  | s,n+1 => s*fallingFactor (s-1) n

/-- The rth forward difference is bounded by the rth derivative on the
interval from x to x+r. -/
theorem unitDifference_cpow_le (r : Nat) (s : Complex) {x B : Real} (xp : 0<x)
    (bounded : ∀ u, x≤u → u≤x+(r:Real) → cNorm (cpow u (s-(r:Complex)))≤B) :
    cNorm (unitDifference (fun u => cpow u s) r x) ≤ cNorm (fallingFactor s r)*B := by
  induction r generalizing s x with
  | zero =>
    simpa only [unitDifference,fallingFactor,cNorm_one,Semiring.one_mul,Semiring.natCast_zero,
      show s-0=s by grind only] using bounded x (IsPreorder.le_refl _) (by rw [Semiring.natCast_zero,Semiring.add_zero]; exact IsPreorder.le_refl _)
  | succ r ih =>
    have I := unitDifference_integral s r xp
    have bound (t : Real) (xt : x≤t) (tx : t≤x+1) :
        cNorm (s*unitDifference (fun u => cpow u (s-1)) r t) ≤ cNorm s*(cNorm (fallingFactor (s-1) r)*B) := by
      rw [cNorm_mul]
      apply OrderedRing.mul_le_mul_of_nonneg_left _ (cNorm_nonneg _)
      apply ih (s-1) (by grind only : 0<t)
      intro u tu ut
      have power : s-1-(r:Complex)=s-((r+1:Nat):Complex) := by rw [Semiring.natCast_succ]; grind only
      rw [power]
      apply bounded u (by grind only)
      rw [Semiring.natCast_succ]; grind only
    have size := I.norm_le_constOn bound
    rw [show x+1-x=1 by grind only,Semiring.one_mul,←Semiring.mul_assoc,←cNorm_mul] at size
    exact size

/-- A locally uniform polynomial estimate for the falling factorial. -/
private theorem fallingFactor_bound (r : Nat) (H : Real) (hp : 0≤H) :
    ∃ K : Real, 0≤K ∧ ∀ s : Complex, cNorm s≤H → cNorm (fallingFactor s r)≤K := by
  induction r generalizing H with
  | zero => exact ⟨1,by grind only,fun _ _ => by rw [fallingFactor,cNorm_one]; exact IsPreorder.le_refl _⟩
  | succ r ih =>
    obtain ⟨K,kp,b⟩ := ih (H+1) (by grind only)
    refine ⟨H*K,OrderedRing.mul_nonneg hp kp,fun s h => ?_⟩
    have sub := cNorm_add_le s (-1)
    rw [←Ring.sub_eq_add_neg,cNorm_neg,cNorm_one] at sub
    have q := b (s-1) (by grind only)
    have x := OrderedRing.mul_le_mul_of_nonneg_right h (cNorm_nonneg (fallingFactor (s-1) r))
    have y := OrderedRing.mul_le_mul_of_nonneg_left q hp
    rw [fallingFactor,cNorm_mul]; grind only

/-- Arbitrarily high finite differences of complex powers have summable tails,
uniformly on each bounded exponent disc after the order exceeds its right edge by one. -/
theorem unitDifference_cpow_decay (r : Nat) {A H : Real} (hr : A≤(r:Real)) (hp : 0≤H) :
    ∃ K : Real, 0≤K ∧ ∀ s : Complex, cNorm s≤H → s.re≤A → ∀ x : Real, 1≤x →
      cNorm (unitDifference (fun u => cpow u s) r x) ≤ K*x^(A-(r:Real)) := by
  obtain ⟨K,kp,fac⟩ := fallingFactor_bound r H hp
  refine ⟨K,kp,fun s hn hs x hx => ?_⟩
  have xp : 0<x := by grind only
  have bound (u : Real) (xu : x≤u) (_ : u≤x+(r:Real)) :
      cNorm (cpow u (s-(r:Complex))) ≤ x^(A-(r:Real)) := by
    have up : 0<u := by grind only
    have ll := Real.log_mono_positive xp xu
    have lo := Real.log_mono_positive (by grind only : (0:Real)<1) hx
    rw [Real.log_one] at lo
    have m₁ := OrderedRing.mul_le_mul_of_nonneg_right (show s.re-(r:Real)≤A-(r:Real) by grind only) (show 0≤Real.log u by grind only)
    have m₂ := OrderedRing.mul_le_mul_of_nonneg_right ll (show 0≤(r:Real)-A by grind only)
    rw [cpow,cNorm_exp,mul_re,ofReal_re,ofReal_im,Semiring.mul_zero,show (s-↑r).re*Real.log u-0=(s-↑r).re*Real.log u by grind only,sub_re,Real.rpow_of_pos xp]
    apply Real.exp_mono; change (s.re-(r:Real))*Real.log u≤_; grind only
  have first := unitDifference_cpow_le r s xp bound
  exact IsPreorder.le_trans _ _ _ first (OrderedRing.mul_le_mul_of_nonneg_right (fac s hn)
    (Preorder.le_of_lt (Real.rpow_pos xp _)))

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std

/-- No pole-regularized Dirichlet L-function vanishes on the closed right half-plane. -/
theorem entireL_ne_zero {M : Nat} (hm : 0<M) (χ : DirichletChar M) {s : Complex} (hs : 1≤s.re) :
    entireL χ s≠0 := by
  by_cases ordinary : s≠1 ∨ χ*χ≠1
  · exact entireL_ne_zero_of_one_le_re_nonquadratic hm χ hs ordinary
  have same : s=1 := by grind only
  subst s
  by_cases principal : χ=1
  · subst χ
    rw [entireL_principal_one,Field.div_eq_mul_inv]
    have phi : 0<totient M := by
      by_cases one : M=1
      · subst M; decide
      exact List.length_pos_of_mem (List.mem_filter.mpr
        ⟨List.mem_range.mpr (show 1<M by omega),_root_.decide_eq_true (Nat.coprime_one_left M)⟩)
    have nz {k : Nat} (hp : 0<k) : (k:Complex)≠0 := by
      intro e
      have c := congrArg Complex.re e
      change (k:Real)=0 at c
      have positive : 0<(k:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hp)
      grind only
    intro e
    have d := congrArg (fun z : Complex => z*(M:Complex)) e
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (nz hm),Semiring.mul_one,Semiring.zero_mul] at d
    exact nz phi d
  exact entireL_one_ne_zero_of_quadratic hm χ principal (by grind only)

/-- The logarithmically weighted sum over primes diverges in every reduced residue class. -/
theorem not_summable_residueClass_prime_div {M a : Nat} (hm : 0<M) (ha : a.Coprime M) :
    ¬Summable (fun k : Nat => ofReal (if (k+1)%M=a%M ∧ Near.IsPrime (k+1)
      then Real.log ((k+1:Nat):Real)/((k+1:Nat):Real) else 0)) :=
  not_summable_residueClass_prime_div_of_nonvanishing hm ha (fun χ => entireL_ne_zero hm χ (IsPreorder.le_refl _))

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators Kernel.Analysis

theorem HasIntegralIoi.comp_pos_scale {f : Real → Complex} {I : Complex} {u : Real}
    (h : HasIntegralIoi f I) (up : 0<u) : HasIntegralIoi (fun x => ofReal u*f (u*x)) I := by
  have transport (a b : Real) (ab : a≤b) (J : Complex) (hJ : HasIntegralOn f (u*a) (u*b) J) :
      HasIntegralOn (fun x => ofReal u*f (u*x)) a b J := by
    have hh : HasIntegralOn f (u*a+0) (u*b+0) J := by simpa only [Semiring.add_zero] using hJ
    simpa only [Semiring.add_zero] using hh.comp_affine 0 up ab
  constructor
  · intro a b ap ab
    obtain ⟨J,hJ⟩ := h.1 _ _ (OrderedRing.mul_pos up ap) (OrderedRing.mul_le_mul_of_nonneg_left ab (Preorder.le_of_lt up))
    exact ⟨_,transport a b ab J hJ⟩
  · intro ε hp
    obtain ⟨l,r,lp,lr,lim⟩ := h.2 ε hp
    have left : l/u*u=l := Field.div_mul_cancel (Preorder.ne_of_gt up)
    have right : r/u*u=r := Field.div_mul_cancel (Preorder.ne_of_gt up)
    have ord : l/u≤r/u := (Field.IsOrdered.mul_le_mul_iff_of_pos_right up).mp (by rwa [left,right])
    refine ⟨l/u,r/u,(by rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos lp (Field.IsOrdered.inv_pos_iff.mpr up)),ord,fun a b ap al rb J near => ?_⟩
    have aL := OrderedRing.mul_le_mul_of_nonneg_right al (Preorder.le_of_lt up)
    have bR := OrderedRing.mul_le_mul_of_nonneg_right rb (Preorder.le_of_lt up)
    obtain ⟨V,hV⟩ := h.1 (u*a) (u*b) (OrderedRing.mul_pos up ap)
      (OrderedRing.mul_le_mul_of_nonneg_left near.1 (Preorder.le_of_lt up))
    rw [near.unique (transport a b near.1 V hV)]
    apply lim _ _ (OrderedRing.mul_pos up ap) (by grind only) (by grind only) _ hV

theorem HasIntegralIoi.congr_pos {f g : Real → Complex} {z} (h : HasIntegralIoi f z)
    (eq : ∀ x, 0<x → f x=g x) : HasIntegralIoi g z := by
  have proper (a b : Real) (ap : 0<a) (P : TaggedPartition a b) : P.riemannSum f=P.riemannSum g := by
    unfold TaggedPartition.riemannSum
    apply prefixSum_congr; intro i hi
    rw [eq _ (Preorder.lt_of_lt_of_le ap (P.tag_range hi).1)]
  have iffI (a b : Real) (ap : 0<a) (I : Complex) : HasIntegralOn f a b I ↔ HasIntegralOn g a b I := by
    constructor <;> rintro ⟨ab,bounds⟩ <;> refine ⟨ab,fun ε ep => ?_⟩ <;> obtain ⟨d,dp,near⟩ := bounds _ ep <;>
      refine ⟨d,dp,fun P fine => ?_⟩
    · rw [←proper a b ap P]; exact near P fine
    · rw [proper a b ap P]; exact near P fine
  refine ⟨fun a b ap ab => ?_,fun ε ep => ?_⟩
  · obtain ⟨I,hi⟩ := h.1 a b ap ab; exact ⟨I,(iffI _ _ ap _).mp hi⟩
  · obtain ⟨r,R,rp,rR,near⟩ := h.2 _ ep
    exact ⟨r,R,rp,rR,fun a b ap ar Rb I H => near a b ap ar Rb I ((iffI a b ap I).mpr H)⟩


end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

private law hasIntegralOn_finite_sum {ι : Type} {f : ι → Real → Complex} {z : ι → Complex} {a b : Real} (ab : a≤b)
    (h : ∀ i, HasIntegralOn (f i) a b (z i)) (L : List ι) :
    HasIntegralOn (fun t => sumOver (fun i => f i t) L) a b (sumOver z L)

private law hasIntegralIoi_finite_sum {ι : Type} {f : ι → Real → Complex} {z : ι → Complex}
    (h : ∀ i, HasIntegralIoi (f i) (z i)) (L : List ι) :
    HasIntegralIoi (fun t => sumOver (fun i => f i t) L) (sumOver z L)

/-- A uniformly dominated family of proper Riemann integrals sums term by term. -/
theorem hasIntegralOn_tsum {ι : Type} {f : ι → Real → Complex} {z : ι → Complex} {a b : Real}
    (ab : a≤b) (hf : ∀ i, HasIntegralOn (f i) a b (z i))
    {B : ι → Real} (sB : Summable (fun i => ofReal (B i))) (bound : ∀ i x, a≤x → x≤b → cNorm (f i x)≤B i) :
    HasIntegralOn (fun x => tsum (fun i => f i x)) a b (tsum z) := by
  let W := b-a
  have Wn : 0≤W := by dsimp [W]; grind only
  have C := (hasSum_tsum_of_summable sB).mul_left (ofReal W)
  have summ : Summable z := summable_of_norm_le (fun i => (hf i).norm_le_constOn (bound i))
    ⟨_,by simpa only [ofReal_mul,W] using C⟩
  refine ⟨ab, fun ε ep => ?_⟩
  have e : 0<ε/4 := by grind only
  obtain ⟨hp,small⟩ := scale_tolerance_choice Wn e
  obtain ⟨K,approx⟩ := weighted_subsum_bounds_on (D:=fun x => a≤x ∧ x≤b) (g:=fun _ => 1) sB
    (fun _ _ => by grind only) (fun i t h => by rw [Semiring.mul_one]; exact bound i t h.1 h.2) _ hp
  obtain ⟨Z,close⟩ := (hasSum_tsum_of_summable summ) _ e
  obtain ⟨J,nd,sub⟩ := exists_nodup_cover (K++Z)
  have A := approx J nd (fun _ h => sub (List.mem_append.mpr (.inl h)))
  have zJ := close J nd (fun _ h => sub (List.mem_append.mpr (.inr h)))
  have F := hasIntegralOn_finite_sum ab hf J
  obtain ⟨d,dp,near⟩ := F.2 _ e
  refine ⟨d,dp,fun P fine => ?_⟩
  let s := fun t => tsum (fun i => f i t)
  let g := fun t => sumOver (fun i => f i t) J
  let r := fun t => g t-s t
  have err := P.norm_sum_le_constOn (f:=r) (fun t at' tb => by simpa only [Semiring.mul_one] using A t ⟨at',tb⟩)
  have eq := P.sum_add r s
  rw [show (fun t => r t+s t)=g by funext t; dsimp only [r]; grind only] at eq
  have base := near P fine
  change cNorm (P.riemannSum g-sumOver z J)<ε/4 at base
  have tr₁ := cNorm_add_le (P.riemannSum g-sumOver z J) (sumOver z J-tsum z)
  have tr₂ := cNorm_add_le (-(P.riemannSum r)) (P.riemannSum g-tsum z)
  rw [show P.riemannSum g-sumOver z J+(sumOver z J-tsum z)=P.riemannSum g-tsum z by grind only] at tr₁
  rw [show -(P.riemannSum r)+(P.riemannSum g-tsum z)=P.riemannSum s-tsum z by grind only,cNorm_neg] at tr₂
  dsimp only [W] at small
  change cNorm (P.riemannSum s-tsum z)<ε
  grind only

/-- A nonnegative integrable majorant bounds its integral on every positive compact subinterval. -/
private theorem interval_re_le_full {g : Real → Real} {G : Complex}
    (h : HasIntegralIoi (fun t => ofReal (g t)) G) (pos : ∀ t, 0<t → 0≤g t)
    {a b : Real} (ap : 0<a) (ab : a≤b) {v : Complex} (hv : HasIntegralOn (fun t => ofReal (g t)) a b v) :
    v.re≤G.re := by
  by_cases ok : v.re≤G.re
  · exact ok
  obtain ⟨l,r,lp,lr,lim⟩ := h.2 (v.re-G.re) (by grind only)
  obtain ⟨k,kp,kl,ka⟩ := common_radius lp ap
  let R := r+b
  have br : b≤R := by dsimp [R]; grind only
  obtain ⟨L,hL⟩ := h.1 k a kp ka
  obtain ⟨U,hU⟩ := h.1 b R (by grind only) br
  obtain ⟨M,hM⟩ := h.1 k b kp (by grind only)
  obtain ⟨T,hT⟩ := h.1 k R kp (by grind only)
  have leL := hL.nonneg (fun t h => pos t (by grind only))
  have leU := hU.nonneg (fun t h => pos t (by grind only))
  have left := congrArg Complex.re (hL.endpoint_add hv hM)
  have right := congrArg Complex.re (hM.endpoint_add hU hT)
  rw [add_re] at left right
  have near := lim k R kp kl (by dsimp [R]; grind only) T hT
  have cor := (coordinates_le_cNorm (T-G)).1.2
  rw [sub_re] at cor; grind only

/-- Interchange an improper Riemann integral and an infinite sum using the
    summability of integrals of nonnegative termwise majorants. -/
theorem hasIntegralIoi_tsum_of_abs_integrals {ι : Type} {f : ι → Real → Complex}
    {g : ι → Real → Real} {z G : ι → Complex}
    (hf : ∀ i, HasIntegralIoi (f i) (z i)) (hg : ∀ i, HasIntegralIoi (fun t => ofReal (g i t)) (G i))
    (dom : ∀ i t, 0<t → cNorm (f i t)≤g i t)
    (sumG : Summable (fun i => ofReal (G i).re))
    (localBound : ∀ a b : Real, 0<a → a≤b → ∃ B : ι → Real, Summable (fun i => ofReal (B i)) ∧
      ∀ i x, a≤x → x≤b → cNorm (f i x)≤B i) :
    HasIntegralIoi (fun x => tsum (fun i => f i x)) (tsum z) := by
  let v := fun i (p : Real×Real) => intOn (f i) p.1 p.2
  let D := fun p : Real×Real => 0<p.1 ∧ p.1≤p.2
  have proper (i : ι) (a b : Real) (ap : 0<a) (ab : a≤b) : HasIntegralOn (f i) a b (v i (a,b)) := by
    obtain ⟨V,H⟩ := (hf i).1 a b ap ab
    change HasIntegralOn _ _ _ (intOn _ _ _); rwa [H.intOn_eq]
  have part (i : ι) (p : Real×Real) (dp : D p) : cNorm (v i p)≤(G i).re := by
    obtain ⟨B,hB⟩ := (hg i).1 p.1 p.2 dp.1 dp.2
    have low := (proper i p.1 p.2 dp.1 dp.2).norm_le_of_bound hB (fun t ht => dom i t (by have := dp.1; grind only))
    exact IsPreorder.le_trans _ _ _ low (interval_re_le_full (hg i)
      (fun t ht => by have := dom i t ht; have := cNorm_nonneg (f i t); grind only) dp.1 dp.2 hB)
  have integral (a b : Real) (ap : 0<a) (ab : a≤b) :
      HasIntegralOn (fun t => tsum (fun i => f i t)) a b (tsum (fun i => v i (a,b))) := by
    obtain ⟨B,s,bd⟩ := localBound a b ap ab
    exact hasIntegralOn_tsum ab (fun i => proper i a b ap ab) s bd
  have sumZ : Summable z := summable_of_norm_le (fun i => (hf i).norm_le_of_bound (hg i) (dom i)) sumG
  refine ⟨fun a b ap ab => ⟨_,integral a b ap ab⟩,fun ε ep => ?_⟩
  have E : 0<ε/4 := by grind only
  obtain ⟨K,approx⟩ := weighted_subsum_bounds_on (D:=D) (g:=fun _ => 1) sumG (fun _ _ => by grind only)
    (fun i p dp => by rw [Semiring.mul_one]; exact part i p dp) _ E
  obtain ⟨Z,sum⟩ := (hasSum_tsum_of_summable sumZ) _ E
  obtain ⟨J,nd,sub⟩ := exists_nodup_cover (K++Z)
  have A := approx J nd (fun _ h => sub (List.mem_append.mpr (.inl h)))
  have B := sum J nd (fun _ h => sub (List.mem_append.mpr (.inr h)))
  obtain ⟨l,r,lp,lr,lim⟩ := (hasIntegralIoi_finite_sum hf J).2 _ E
  refine ⟨l,r,lp,lr,fun a b ap al rb S hS => ?_⟩
  have ab : a≤b := by grind only
  have C := lim a b ap al rb _ (hasIntegralOn_finite_sum ab (fun i => proper i a b ap ab) J)
  have near := A (a,b) ⟨ap,ab⟩
  rw [Semiring.mul_one] at near
  rw [hS.unique (integral a b ap ab)]
  let x := sumOver (fun i => v i (a,b)) J
  let y := sumOver z J
  let Y := tsum (fun i => v i (a,b))
  change cNorm (x-Y)≤ε/4 at near; change cNorm (x-y)<ε/4 at C
  change cNorm (y-tsum z)<ε/4 at B; change cNorm (Y-tsum z)<ε
  have h₁ := cNorm_add_le (x-y) (y-tsum z)
  rw [show x-y+(y-tsum z)=x-tsum z by grind only] at h₁
  have h₂ := cNorm_add_le (-(x-Y)) (x-tsum z)
  rw [show -(x-Y)+(x-tsum z)=Y-tsum z by grind only,cNorm_neg] at h₂; grind only

/-- The Gaussian series has a summable termwise majorant uniformly for t≥a>0. -/
theorem gaussianTheta_majorant (j : Fin 2) {c : Nat → Complex} (hc : ∀ n, cNorm (c n)≤1) {a : Real} (ap : 0<a) :
    ∃ B : Nat → Real, Summable (fun n => ofReal (B n)) ∧ ∀ (n : Nat) (t : Real), a≤t →
      cNorm (c (n+1)*ofReal (gaussianMonomial j (((n+1:Nat):Real)*t)))≤B n := by
  let q := Real.exp (-2*a)
  have qp : 0<q := Real.exp_pos _
  have ql : q<1 := by have h := Real.exp_strictMono (show -2*a<0 by grind only); rwa [Real.exp_zero] at h
  have S := (hasSum_geometric (z:=ofReal q) (by rw [cNorm_ofReal_nonneg (Preorder.le_of_lt qp)]; exact ql)).mul_left (ofReal 3)
  refine ⟨fun n => 3*q^n,⟨_,by simpa only [ofReal_mul,ofReal_pow] using S⟩,fun n t at' => ?_⟩
  have nn := OrderedRing.natCast_nonneg (R:=Real) (a:=n)
  have N : 0<((n+1:Nat):Real) := by rw [Semiring.natCast_succ]; grind only
  have b := norm_gaussianMonomial_le j (Preorder.le_of_lt (OrderedRing.mul_pos N (show 0<t by grind only)))
  let x := ((n+1:Nat):Real)*t
  change cNorm (ofReal (gaussianMonomial j x))≤3*Real.exp (-x)^2 at b
  have U := OrderedRing.mul_le_mul_of_nonneg_right (hc (n+1)) (cNorm_nonneg (ofReal (gaussianMonomial j x)))
  rw [Semiring.one_mul] at U
  have m := OrderedRing.mul_le_mul_of_nonneg_left at' nn
  have lower : (n:Real)*a≤x := by dsimp only [x]; rw [Semiring.natCast_succ]; grind only
  have exp := Real.exp_mono (show -x+ -x≤(-2*a)*(n:Real) by grind only)
  have power (k : Nat) : Real.exp ((-2*a)*(k:Real))=q^k := by
    induction k with
    | zero => rw [Semiring.natCast_zero,Semiring.mul_zero,Real.exp_zero,Semiring.pow_zero]
    | succ k ih => rw [Semiring.natCast_succ,Semiring.left_distrib,Semiring.mul_one,Real.exp_add,ih,Semiring.pow_succ]
  rw [Real.exp_add,power] at exp
  have bound := OrderedRing.mul_le_mul_of_nonneg_left exp (show (0:Real)≤3 by grind only)
  change cNorm (c (n+1)*ofReal (gaussianMonomial j x))≤_
  rw [cNorm_mul]; grind only

private abbrev IntervalUC (f : Real → Complex) (a b : Real) :=
  ∀ ε : Real, 0<ε → ∃ d : Real, 0<d ∧ ∀ x y, a≤x → x≤b → a≤y → y≤b → Real.abs (y-x)<d → cNorm (f y-f x)<ε

private theorem IntervalUC.add {f g : Real → Complex} {a b : Real} (F : IntervalUC f a b) (G : IntervalUC g a b) :
    IntervalUC (fun t => f t+g t) a b := by
  intro ε he
  have ep : 0<ε/2 := by grind only
  obtain ⟨r,rp,rf⟩ := F _ ep
  obtain ⟨s,sp,sf⟩ := G _ ep
  obtain ⟨d,dp,dr,ds⟩ := common_radius rp sp
  refine ⟨d,dp,fun x y ax xb ay yb h => ?_⟩
  have h₁ := rf x y ax xb ay yb (by grind only)
  have h₂ := sf x y ax xb ay yb (by grind only)
  have tr := cNorm_add_le (f y-f x) (g y-g x)
  rw [show f y-f x+(g y-g x)=f y+g y-(f x+g x) by grind only] at tr; grind only

private theorem IntervalUC.mul_left {f : Real → Complex} {a b : Real} (F : IntervalUC f a b) (c : Complex) :
    IntervalUC (fun t => c*f t) a b := by
  intro ε he
  obtain ⟨ep,small⟩ := scale_tolerance_choice (cNorm_nonneg c) he
  obtain ⟨d,dp,near⟩ := F _ ep
  refine ⟨d,dp,fun x y ax xb ay yb h => ?_⟩
  have p := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt (near x y ax xb ay yb h)) (cNorm_nonneg c)
  rw [show c*f y-c*f x=c*(f y-f x) by grind only,cNorm_mul]; grind only

private theorem gaussian_lipschitz_scaled (j : Fin 2) (N : Real) :
    Real.LocallyLipschitz (fun x => gaussianMonomial j (N*x)) := by
  let f := fun x : Real => N*x
  have n : Real.LocallyLipschitz f := Real.LocallyLipschitz.id.scale N
  have sq : Real.LocallyLipschitz (fun x => f x^2) := by
    simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using n.mul n
  have e := (sq.scale (-Real.pi)).exp
  by_cases h : j.val=0
  · simpa only [gaussianMonomial,h,Semiring.pow_zero,Semiring.one_mul,f] using e
  have j1 : j.val=1 := by have := j.isLt; omega
  simpa only [gaussianMonomial,j1,Semiring.pow_one,f] using n.mul e

private theorem uniformOn_lipschitz {f : Real → Real} (hf : Real.LocallyLipschitz f) {a b : Real} (ab : a≤b) :
    IntervalUC (fun t => ofReal (f t)) a b := by
  obtain ⟨L,Lp,lip⟩ := hf a b ab
  intro ε ep
  obtain ⟨dp,small⟩ := scale_tolerance_choice Lp ep
  refine ⟨_,dp,fun x y ax xb ay yb h => ?_⟩
  have bound := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt h) Lp
  rw [←ofReal_sub,cNorm_ofReal,Real.abs_lt_iff]
  by_cases p : x≤y
  · have near := lip x y ax p yb
    rw [Real.abs_of_nonneg (show 0≤y-x by grind only)] at bound; grind only
  · have near := lip y x ay (by grind only) xb
    rw [Real.abs_of_neg (show y-x<0 by grind only)] at bound; grind only

/-- A bounded-coefficient theta series is uniformly continuous on each compact
    subinterval of the positive real axis. -/
theorem gaussianTheta_uniformOn (j : Fin 2) {c : Nat → Complex} (hc : ∀ n, cNorm (c n)≤1)
    {a b : Real} (ap : 0<a) (ab : a≤b) :
    ∀ ε : Real, 0<ε → ∃ d : Real, 0<d ∧ ∀ x y, a≤x → x≤b → a≤y → y≤b →
      Real.abs (y-x)<d → cNorm (gaussianTheta j c y-gaussianTheta j c x)<ε := by
  let f := fun (n : Nat) (x : Real) => c (n+1)*ofReal (gaussianMonomial j (((n+1:Nat):Real)*x))
  obtain ⟨B,sB,bound⟩ := gaussianTheta_majorant j hc ap
  intro ε ep
  have e : 0<ε/4 := by grind only
  obtain ⟨K,approx⟩ := weighted_subsum_bounds_on (D:=fun t => a≤t) (g:=fun _ => 1) sB (fun _ _ => by grind only)
    (fun i t at' => by rw [Semiring.mul_one]; exact bound i t at') (ε/4) e
  obtain ⟨J,nd,sub⟩ := exists_nodup_cover K
  let S := fun t => sumOver (fun i => f i t) J
  have finite (L : List Nat) : IntervalUC (fun t => sumOver (fun i => f i t) L) a b := by
    induction L with
    | nil => exact fun _ h => ⟨1,by grind only,fun _ _ _ _ _ _ _ => by change cNorm (0-0)<_; rw [show (0:Complex)-0=0 by grind only,cNorm_zero]; exact h⟩
    | cons i L ih => exact ((uniformOn_lipschitz (gaussian_lipschitz_scaled j _) ab).mul_left (c (i+1))).add ih
  obtain ⟨d,dp,near⟩ := finite J (ε/4) e
  refine ⟨d,dp,fun x y ax xb ay yb h => ?_⟩
  have good (t : Real) (at' : a≤t) : cNorm (S t-gaussianTheta j c t)≤ε/4 := by
    simpa only [S,f,gaussianTheta,Semiring.mul_one] using approx J nd sub t at'
  have ex := good x ax; have ey := good y ay
  have diff := near x y ax xb ay yb h
  change cNorm (S y-S x)<_ at diff
  have one := cNorm_add_le (S y-S x) (S x-gaussianTheta j c x)
  rw [show S y-S x+(S x-gaussianTheta j c x)=S y-gaussianTheta j c x by grind only] at one
  have two := cNorm_add_le (-(S y-gaussianTheta j c y)) (S y-gaussianTheta j c x)
  rw [show -(S y-gaussianTheta j c y)+(S y-gaussianTheta j c x)=gaussianTheta j c y-gaussianTheta j c x by grind only,cNorm_neg] at two
  grind only

private theorem hasIntegralIoi_gaussian_scaled (j : Fin 2) {s : Complex} (hs : 0<s.re) {N : Real} (Np : 0<N) :
    HasIntegralIoi (fun x => cpow x (s-1)*ofReal (gaussianMonomial j (N*x)))
      (cpow N (-s)*gaussianMellin j s) := by
  have h := ((hasIntegralIoi_gaussianMellin hs j).comp_pos_scale Np).mul_left (cpow N (-s))
  apply h.congr_pos
  intro x xp
  have N1 : cpow N 1=ofReal N := by rw [cpow,Semiring.one_mul,exp_ofReal,Real.exp_log Np]
  have cancel : cpow N (-s)*ofReal N*cpow N (s-1)=1 := by
    rw [←N1,←cpow_add,←cpow_add,show -s+1+(s-1)=0 by grind only,cpow,Semiring.zero_mul,exp_zero]
  rw [cpow_mul_base Np xp]
  grind only

/-- For bounded coefficients and Re(s)>1 the Mellin transform of the positive
    theta series factors as the Gaussian Mellin integral times the Dirichlet series. -/
theorem mellin_gaussianTheta {c : Nat → Complex} (hc : ∀ n, cNorm (c n)≤1) (j : Fin 2)
    {s : Complex} (hs : 1<s.re) :
    HasIntegralIoi (fun x => cpow x (s-1)*gaussianTheta j c x) (gaussianMellin j s*dirichletSeries c s) := by
  have cpow_real_exp {t : Real} (tp : 0<t) (r : Real) : cpow t (ofReal r)=ofReal (t^r) := by
    rw [cpow,←ofReal_mul,exp_ofReal,Real.rpow_of_pos tp]
  have gaussian_positive_input (j : Fin 2) {x : Real} (xp : 0<x) : 0≤gaussianMonomial j x :=
    OrderedRing.mul_nonneg (Preorder.le_of_lt (Real.pow_pos_of_pos xp j.val)) (Preorder.le_of_lt (Real.exp_pos _))
  let N := fun n : Nat => ((n+1:Nat):Real)
  have Np (n : Nat) : 0<N n := by dsimp only [N]; rw [Semiring.natCast_succ]; have := OrderedRing.natCast_nonneg (R:=Real) (a:=n); grind only
  let A := fun n x => ofReal (gaussianMonomial j (N n*x))
  let f := fun n x => cpow x (s-1)*(c (n+1)*A n x)
  let g := fun n (x : Real) => x^(s.re-1)*gaussianMonomial j (N n*x)
  let z := fun n => (c (n+1)*cpow (N n) (-s))*gaussianMellin j s
  let G := fun n => cpow (N n) (-(ofReal s.re))*gaussianMellin j (ofReal s.re)
  have proper (n : Nat) : HasIntegralIoi (f n) (z n) := by
    have h := (hasIntegralIoi_gaussian_scaled j (show 0<s.re by grind only) (Np n)).mul_left (c (n+1))
    rw [show c (n+1)*(cpow (N n) (-s)*gaussianMellin j s)=z n by dsimp only [z]; grind only] at h
    apply h.congr_pos
    intro x _; dsimp only [f,A]; grind only
  have absInt (n : Nat) : HasIntegralIoi (fun x => ofReal (g n x)) (G n) := by
    apply (hasIntegralIoi_gaussian_scaled j (s:=ofReal s.re) (show 0<s.re by grind only) (Np n)).congr_pos
    intro x xp
    rw [show ofReal s.re-1=ofReal (s.re-1) by ton_prove,cpow_real_exp xp,←ofReal_mul]
  have dom (i : Nat) (t : Real) (tp : 0<t) : cNorm (f i t)≤g i t := by
    have p := Preorder.le_of_lt (Real.rpow_pos tp (s.re-1))
    have n := gaussian_positive_input j (OrderedRing.mul_pos (Np i) tp)
    have cb := OrderedRing.mul_le_mul_of_nonneg_right (hc (i+1)) n
    rw [Semiring.one_mul] at cb
    dsimp only [f,A,g]
    rw [cNorm_mul,cNorm_mul,cNorm_ofReal_nonneg n,cNorm_cpow tp,sub_re,one_re]
    exact OrderedRing.mul_le_mul_of_nonneg_left cb p
  have sumG : Summable (fun i => ofReal (G i).re) := by
    let B := cNorm (gaussianMellin j (ofReal s.re))
    have p := (hasSum_tsum_of_summable (summable_pSeries hs)).mul_left (ofReal B)
    apply summable_of_norm_le (b:=fun i => B*(N i)^(-s.re)) _ ⟨_,by simpa only [N,Semiring.natCast_succ,ofReal_mul] using p⟩
    intro i
    have co := (coordinates_le_cNorm (G i)).1
    rw [cNorm_ofReal,Real.abs_le_iff]
    have norm : cNorm (G i)=B*(N i)^(-s.re) := by
      dsimp only [G,B]; rw [cNorm_mul,cNorm_cpow (Np i),neg_re,ofReal_re,CommSemiring.mul_comm]
    rwa [norm] at co
  have loc (a b : Real) (ap : 0<a) (ab : a≤b) : ∃ B : Nat → Real, Summable (fun i => ofReal (B i)) ∧
      ∀ i x, a≤x → x≤b → cNorm (f i x)≤B i := by
    obtain ⟨B,sB,bd⟩ := gaussianTheta_majorant j hc ap
    let v := b^(s.re-1)
    have V := (hasSum_tsum_of_summable sB).mul_left (ofReal v)
    refine ⟨fun i => v*B i,⟨_,by simpa only [ofReal_mul] using V⟩,fun i x ax xb => ?_⟩
    have xp : 0<x := by grind only
    have cp : cNorm (cpow x (s-1))≤v := by
      rw [cNorm_cpow xp,sub_re,one_re]
      exact Real.rpow_mono_base xp xb (by grind only)
    have v0 := Preorder.le_of_lt (Real.rpow_pos (show 0<b by grind only) (s.re-1))
    have first := OrderedRing.mul_le_mul_of_nonneg_right cp (cNorm_nonneg (c (i+1)*A i x))
    have next := OrderedRing.mul_le_mul_of_nonneg_left (bd i x ax) v0
    dsimp only [f]; rw [cNorm_mul]
    exact IsPreorder.le_trans _ _ _ first next
  have total := hasIntegralIoi_tsum_of_abs_integrals proper absInt dom sumG loc
  have D := (LSeriesHasSum.of_abs (absolute_dirichletSeries (s:=s) (C:=1) (fun i _ => hc i) hs)).mul_left (gaussianMellin j s)
  have res := (D.congrFun (g:=z) (fun n => by dsimp only [dirichletTerm,z,N]; grind only)).tsum_eq
  rw [res] at total
  apply total.congr_pos
  intro x xp
  have sum := (hasSum_tsum_of_summable (summable_and_norm_gaussianTheta_le j hc xp).1).mul_left (cpow x (s-1))
  exact sum.tsum_eq

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators Kernel.Analysis

/-- The real part of a positive-half-line integral captures a lower bound on a fixed interval. -/
theorem HasIntegralIoi.central_lower {F : Real → Complex} {V : Complex} (hv : HasIntegralIoi F V)
    {b c h : Real} (bp : 0<b) (bc : b≤c) (outside : ∀ x, 0<x → 0≤(F x).re)
    (central : ∀ x, b≤x → x≤c → h≤(F x).re) : (c-b)*h≤V.re := by
  apply Classical.byContradiction
  intro no
  let ε := ((c-b)*h-V.re)/3
  have ep : 0<ε := by dsimp only [ε]; grind only
  obtain ⟨r,R,rp,rR,limits⟩ := hv.2 _ ep
  obtain ⟨a,ap,ar,ab⟩ := common_radius rp bp
  let d := R+c+1
  have cd : c≤d := by dsimp only [d]; grind only
  have Rd : R≤d := by dsimp only [d]; grind only
  obtain ⟨I,hI⟩ := hv.1 a d ap (by grind only)
  have close := limits a d ap ar Rd I hI
  obtain ⟨δ,dp,near⟩ := hI.2 _ ep
  obtain ⟨P,p⟩ := TaggedPartition.exists_fine ab dp
  obtain ⟨Q,q⟩ := TaggedPartition.exists_fine bc dp
  obtain ⟨T,t⟩ := TaggedPartition.exists_fine cd dp
  have p₀ := P.real_lower_bound (fun x hx _ => outside x (by grind only))
  have q₀ := Q.real_lower_bound central
  have t₀ := T.real_lower_bound (fun x hx _ => outside x (by grind only))
  have tr := near ((P.append Q).append T) ((p.append q).append t)
  rw [TaggedPartition.sum_append,TaggedPartition.sum_append] at tr
  have u := re_le_cNorm (P.riemannSum F+Q.riemannSum F+T.riemannSum F-I)
  have v := re_le_cNorm (I-V)
  simp only [sub_re,add_re] at u v
  dsimp only [ε] at *; grind only

/-- Dependence of a Gaussian Mellin integral on its positive quadratic coefficient. -/
private law positiveQuotient {a b : Real} (ha : 0<a) (hb : 0<b) : 0<a/b

private noncomputable def mellinDensity (j : Fin 2) (s : Complex) (b x : Real) :=
  cpow x (s-1)*ofReal (x^j.val*Real.exp (-(b*x^2)))

private theorem hasIntegralIoi_mellinDensity (j : Fin 2) (s : Complex) (sp : 0<s.re) {b : Real} (bp : 0<b) :
    ∃ C : Complex, HasIntegralIoi (mellinDensity j s b) (C*gaussianMellin j s) := by
  let u := Real.sqrt (b/Real.pi)
  have pi := Real.pi_gt_three
  have pp : 0<Real.pi := by grind only
  have term := positiveQuotient bp pp
  have up : 0<u := by
    have sq := Real.sqrt_sq (Preorder.le_of_lt term)
    have nn := Real.sqrt_nonneg (b/Real.pi)
    dsimp only [u]; grind only
  have coeff : Real.pi*(u*u)=b := by
    rw [show u*u=b/Real.pi from Real.sqrt_sq (Preorder.le_of_lt term),CommSemiring.mul_comm,Field.div_mul_cancel (Preorder.ne_of_gt pp)]
  let A := ofReal u*cpow u (s-1)*ofReal (u^j.val)
  have au : A≠0 := by
    have un : ofReal u≠0 := by intro e; have := congrArg re e; change u=0 at this; grind only
    have cp : cpow u (s-1)≠0 := by
      intro e
      have k := congrArg cNorm e
      rw [cNorm_cpow up,cNorm_zero] at k; have := Real.rpow_pos up (s-1).re; grind only
    have pn : ofReal (u^j.val)≠0 := by
      intro e; have k := congrArg re e; change u^j.val=0 at k; have := Real.pow_pos_of_pos up j.val; grind only
    exact fun h => (Field.of_mul_eq_zero h).elim (fun v => (Field.of_mul_eq_zero v).elim un cp) pn
  have int := ((hasIntegralIoi_gaussianMellin sp j).comp_pos_scale up).mul_left A⁻¹
  refine ⟨A⁻¹,HasIntegralIoi.congr_pos int (fun x xp => ?_)⟩
  have ex : -Real.pi*(u*x)^2= -(b*x^2) := by grind only
  change A⁻¹*(ofReal u*(cpow (u*x) (s-1)*ofReal (gaussianMonomial j (u*x))))=mellinDensity j s b x
  rw [cpow_mul_base up xp,gaussianMonomial,ex,CommSemiring.mul_pow,ofReal_mul,ofReal_mul]
  unfold mellinDensity
  rw [ofReal_mul]
  have cancel := Field.inv_mul_cancel au
  dsimp only [A] at *; grind only


private noncomputable def gaussCut (x : Real) := Real.exp (-(Real.log 2*x^2))
private noncomputable def gaussCutKernel (x : Real) := gaussCut x*(1-gaussCut x)

private theorem logTwo_pos : 0<Real.log 2 := by
  have := Real.log_strictMono (show (0:Real)<1 by grind only) (show (1:Real)<2 by grind only)
  rwa [Real.log_one] at this

private theorem cut_one : gaussCut 1=1/2 := by
  unfold gaussCut
  rw [Semiring.one_pow,Semiring.mul_one,Real.exp_neg,Real.exp_log (show (0:Real)<2 by grind only),Field.div_eq_mul_inv,Semiring.one_mul]

private theorem cut_anti {x y : Real} (xp : 0≤x) (xy : x<y) : gaussCut y<gaussCut x := by
  apply Real.exp_strictMono
  have wide := OrderedRing.mul_pos (show 0<y-x by grind only) (show 0<y+x by grind only)
  have := OrderedRing.mul_lt_mul_of_pos_left (show x^2<y^2 by grind only) logTwo_pos
  grind only

private theorem cutKernel_nonneg (x : Real) : 0≤gaussCutKernel x := by
  have sq : 0≤x^2 := OrderedRing.sq_nonneg
  have ex := OrderedRing.mul_nonneg (Preorder.le_of_lt logTwo_pos) sq
  have small := Real.exp_mono (show -(Real.log 2*x^2)≤0 by grind only)
  rw [Real.exp_zero] at small
  exact OrderedRing.mul_nonneg (Preorder.le_of_lt (Real.exp_pos _)) (show 0≤1-Real.exp (-(Real.log 2*x^2)) by grind only)

private theorem cut_invert {y : Real} (yp : 0<y) (yh : y<1) : ∃ x : Real, 0<x ∧ gaussCut x=y := by
  have lg := Real.log_strictMono yp yh
  rw [Real.log_one] at lg
  let v := -Real.log y / Real.log 2
  have vp : 0<v := positiveQuotient (by grind only) logTwo_pos
  let x := Real.sqrt v
  have sq : x*x=v := Real.sqrt_sq (Preorder.le_of_lt vp)
  have xp : 0<x := by have nn := Real.sqrt_nonneg v; dsimp only [x] at *; grind only
  refine ⟨x,xp,?_⟩
  have cancel : v*Real.log 2= -Real.log y := Field.div_mul_cancel (Preorder.ne_of_gt logTwo_pos)
  unfold gaussCut
  rw [show -(Real.log 2*x^2)=Real.log y by grind only,Real.exp_log yp]

private theorem cpow_positive_near_one (s : Complex) :
    ∃ a b : Real, 0<a ∧ a<1 ∧ 1<b ∧ ∀ x, a≤x → x≤b → 1/2≤(cpow x (s-1)).re := by
  obtain ⟨δ,dp,near⟩ := (analyticAt_exp 0).continuousAt (1/2) (by grind only)
  let t := δ/(2*(cNorm (s-1)+1))
  have nn := cNorm_nonneg (s-1)
  have den : 0<2*(cNorm (s-1)+1) := by grind only
  have tp : 0<t := positiveQuotient dp den
  have cancel : t*(2*(cNorm (s-1)+1))=δ := Field.div_mul_cancel (Preorder.ne_of_gt den)
  have al := Real.exp_strictMono (show -t<0 by grind only)
  have bl := Real.exp_strictMono tp
  rw [Real.exp_zero] at al bl
  refine ⟨Real.exp (-t),Real.exp t,Real.exp_pos _,al,bl,fun x lo hi => ?_⟩
  have xp := Preorder.lt_of_lt_of_le (Real.exp_pos _) lo
  have l := Real.log_mono_positive (Real.exp_pos _) lo
  have r := Real.log_mono_positive xp hi
  rw [Real.log_exp] at l r
  have ab := (Real.abs_le_iff (Real.log x) t).mpr ⟨l,r⟩
  have mul := OrderedRing.mul_le_mul_of_nonneg_left ab nn
  let w := (s-1)*ofReal (Real.log x)
  have wd : cNorm (w-0)<δ := by
    rw [show w-0=w by grind only]; unfold w
    rw [cNorm_mul,cNorm_ofReal]; grind only
  have wt := near w wd
  rw [exp_zero] at wt
  have e := (coordinates_le_cNorm (exp w-1)).1.1
  rw [sub_re,one_re] at e
  change 1/2≤(exp w).re
  grind only

/-- A fixed interval of positive phase separates the central Gaussian weight from its exterior. -/
private theorem mellin_peak_window (j : Fin 2) (s : Complex) :
    ∃ c p q H : Real, 1<c ∧ 0≤p ∧ p<q ∧ 0<H ∧
      (∀ x, 0<x → (mellinDensity j s (Real.log 2) x).re<0 → gaussCutKernel x≤p) ∧
      (∀ x, 1≤x → x≤c → H≤(mellinDensity j s (Real.log 2) x).re ∧ q≤gaussCutKernel x) := by
  obtain ⟨a,b,ap,al,bl,window⟩ := cpow_positive_near_one s
  have left := cut_anti (Preorder.le_of_lt ap) al
  have right := cut_anti (show (0:Real)≤1 by grind only) bl
  rw [cut_one] at left right
  obtain ⟨d,dp,da,db⟩ := common_radius (show 0<gaussCut a-1/2 by grind only) (show 0<1/2-gaussCut b by grind only)
  let e := d/2
  have fpos : 0<gaussCut b := Real.exp_pos _
  have ep : 0<e := by dsimp [e]; grind only
  have small : 0<1/2-e := by dsimp [e]; grind only
  obtain ⟨c,cp,ce⟩ := cut_invert small (show 1/2-e<1 by grind only)
  have monotone {x y : Real} (xp : 0<x) (le : x≤y) : gaussCut y≤gaussCut x := by
    by_cases eq : x=y
    · rw [eq]; exact IsPreorder.le_refl _
    · exact Preorder.le_of_lt (cut_anti (Preorder.le_of_lt xp) (by grind only))
  have cl : 1<c := by
    apply LinearOrder.lt_of_not_le; intro no
    have h := monotone cp no; rw [cut_one,ce] at h; grind only
  have cb : c≤b := by
    apply LinearOrder.le_of_not_lt; intro wrong
    have h := cut_anti (show 0≤b by grind only) wrong
    rw [ce] at h; dsimp [e] at *; grind only
  let p := 1/4-d^2
  let q := 1/4-e^2
  let H := (1/2)*(1/2-e)
  have hpos : 0<H := OrderedRing.mul_pos (by grind only) small
  have pp : 0≤p := by
    have h := OrderedRing.mul_pos (show 0<1/2-d by grind only) (show 0<1/2+d by grind only)
    dsimp [p]; grind only
  have pq : p<q := by
    have h := OrderedRing.mul_pos (show 0<d-e by dsimp [e]; grind only) (show 0<d+e by grind only)
    dsimp only [p,q]; grind only
  refine ⟨c,p,q,H,cl,pp,pq,hpos,?_,?_⟩
  · intro x xp neg
    have outside : x<a ∨ b<x := by
      by_cases lo : x<a
      · exact .inl lo
      · right; apply LinearOrder.lt_of_not_le; intro hi
        have h := window x (by grind only) hi
        have pos := OrderedRing.mul_pos (Real.pow_pos_of_pos xp j.val) (Real.exp_pos (-(Real.log 2*x^2)))
        have good := OrderedRing.mul_nonneg (show 0≤(cpow x (s-1)).re by grind only) (Preorder.le_of_lt pos)
        simp only [mellinDensity,mul_re,ofReal_re,ofReal_im,Semiring.mul_zero] at neg
        grind only
    have large : d≤gaussCut x-1/2 ∨ d≤1/2-gaussCut x := by
      rcases outside with lo|hi
      · left; have := cut_anti (Preorder.le_of_lt xp) lo; grind only
      · right; have := cut_anti (show 0≤b by grind only) hi; grind only
    have sq : d^2≤(gaussCut x-1/2)^2 := by
      rcases large with h|h
      · have := Real.natPow_mono_nonneg (Preorder.le_of_lt dp) h 2; grind only
      · have := Real.natPow_mono_nonneg (Preorder.le_of_lt dp) h 2; grind only
    unfold gaussCutKernel; dsimp only [p]; grind only
  · intro x lx xc
    have xp : 0<x := by grind only
    have low := monotone xp xc
    have high := monotone (show (0:Real)<1 by grind only) lx
    rw [ce] at low; rw [cut_one] at high
    have sm := Real.natPow_mono_nonneg (show 0≤1/2-gaussCut x by grind only) (show 1/2-gaussCut x≤e by grind only) 2
    have pos := window x (by grind only) (by grind only)
    have power := Real.natPow_mono_nonneg (show (0:Real)≤1 by grind only) lx j.val
    rw [Semiring.one_pow] at power
    have gr := OrderedRing.mul_le_mul_of_nonneg_right power (Preorder.le_of_lt (Real.exp_pos (-(Real.log 2*x^2))))
    have hcut : gaussCut x≤ x^j.val*gaussCut x := by simpa only [Semiring.one_mul,gaussCut] using gr
    have lo₂ := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ low hcut) (show (0:Real)≤1/2 by grind only)
    have lo₃ := OrderedRing.mul_le_mul_of_nonneg_right pos (OrderedRing.mul_nonneg (Preorder.le_of_lt (Real.pow_pos_of_pos xp j.val)) (Preorder.le_of_lt (Real.exp_pos (-(Real.log 2*x^2)))))
    constructor
    · simp only [mellinDensity,mul_re,ofReal_re,ofReal_im,Semiring.mul_zero]
      dsimp only [H,gaussCut] at *; grind only
    · dsimp only [q,gaussCutKernel]; grind only


private theorem gaussianMode_zero (j : Fin 2) {s : Complex} (sp : 0<s.re) (zero : gaussianMellin j s=0)
    (n m : Nat) :
    HasIntegralIoi (fun x => mellinDensity j s (Real.log 2*((m+1:Nat):Real)) x * ofReal ((gaussCutKernel x)^n)) 0 := by
  induction n generalizing m with
  | zero =>
    have pos : 0<((m+1:Nat):Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (by omega))
    obtain ⟨A,h⟩ := hasIntegralIoi_mellinDensity j s sp (OrderedRing.mul_pos logTwo_pos pos)
    rw [zero,Semiring.mul_zero] at h
    exact HasIntegralIoi.congr_pos h fun _ _ => by rw [Semiring.pow_zero,show ofReal 1=1 from rfl,Semiring.mul_one]
  | succ n ih =>
    have diff := (ih (m+1)).sub (ih (m+2))
    rw [show (0:Complex)-0=0 by grind only] at diff
    apply HasIntegralIoi.congr_pos diff
    intro x _
    let E := gaussCut x
    let F := mellinDensity j s (Real.log 2*((m+1:Nat):Real)) x
    have shift (k : Nat) : mellinDensity j s (Real.log 2*((k+1+1:Nat):Real)) x =
        mellinDensity j s (Real.log 2*((k+1:Nat):Real)) x * ofReal E := by
      unfold mellinDensity
      rw [Semiring.natCast_succ (k+1),show -(Real.log 2*(((k+1:Nat):Real)+1)*x^2)=
        -(Real.log 2*((k+1:Nat):Real)*x^2)+ -(Real.log 2*x^2) by grind only,Real.exp_add,ofReal_mul,ofReal_mul,ofReal_mul]
      dsimp only [E,gaussCut]; grind only
    rw [shift (m+1),shift m,Semiring.pow_succ,ofReal_mul]
    change (F*ofReal E)*ofReal (gaussCutKernel x^n)-(F*ofReal E*ofReal E)*ofReal (gaussCutKernel x^n)=
      F*(ofReal (gaussCutKernel x^n)*ofReal (E*(1-E)))
    rw [ofReal_mul,ofReal_sub]; change _=F*(ofReal (_^n)*(ofReal E*(1-ofReal E))); grind only

private theorem mellinDensity_norm_integral (j : Fin 2) {s : Complex} (sp : 0<s.re) :
    IntegrableIoi (fun x => ofReal (cNorm (mellinDensity j s (Real.log 2) x))) := by
  obtain ⟨A,h⟩ := hasIntegralIoi_mellinDensity j (ofReal s.re) sp logTwo_pos
  refine ⟨_,HasIntegralIoi.congr_pos h (fun x xp => ?_)⟩
  have nz := OrderedRing.mul_pos (Real.pow_pos_of_pos xp j.val) (Real.exp_pos (-(Real.log 2*x^2)))
  rw [mellinDensity,mellinDensity,cNorm_mul,cNorm_ofReal_nonneg (Preorder.le_of_lt nz),cNorm_cpow xp,ofReal_mul]
  have e : cpow x (ofReal s.re-1) = ofReal (x^((s-1).re)) := by
    rw [cpow,Real.rpow_of_pos xp,sub_re,one_re, ←exp_ofReal]
    have r : (ofReal s.re-1)*ofReal (Real.log x)=ofReal ((s.re-1)*Real.log x) := by ton_prove
    rw [r]
  rw [e,ofReal_mul,ofReal_mul]

/-- The Gaussian Mellin transform has no zeros in the positive half-plane. -/
theorem gaussianMellin_ne_zero (j : Fin 2) {s : Complex} (sp : 0<s.re) : gaussianMellin j s≠0 := by
  intro zero
  obtain ⟨c,p,q,H,cl,p0,pq,hp,outside,inside⟩ := mellin_peak_window j s
  let F := mellinDensity j s (Real.log 2)
  let K := gaussCutKernel
  obtain ⟨Z,major⟩ := mellinDensity_norm_integral j sp
  have zp := major.central_lower (b:=1) (c:=1) (h:=0) (by grind only) (IsPreorder.le_refl _)
    (fun x _ => cNorm_nonneg _) (fun x _ _ => cNorm_nonneg _)
  have nn : 0≤Z.re := by grind only
  have qp : 0<q := by grind only
  let ratio := p/q
  have eq : ratio*q=p := Field.div_mul_cancel (Preorder.ne_of_gt qp)
  have rp : 0≤ratio := by dsimp only [ratio]; rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg p0 (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr qp))
  have r₁ : ratio<1 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right qp).mp (by rw [eq,Semiring.one_mul]; exact pq)
  have mass := OrderedRing.mul_pos (show 0<c-1 by grind only) hp
  obtain ⟨n,N⟩ := polynomial_geometric_decay rp r₁ nn mass
  have small := N n (Nat.le_refl _)
  have power {u : Real} (up : 0≤u) : 0≤u^n := by
    have h := Real.natPow_mono_nonneg up (IsPreorder.le_refl _) n
    by_cases z : u=0
    · subst u; cases n <;> simp [Semiring.pow_succ,Semiring.mul_zero] <;> grind only
    · exact Preorder.le_of_lt (Real.pow_pos_of_pos (by grind only) n)
  have sm : Z.re*ratio^n < (c-1)*H := by
    have v := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R:=Real) (a:=n)) (OrderedRing.mul_nonneg nn (power rp))
    grind only
  have comp := OrderedRing.mul_lt_mul_of_pos_right sm (Real.pow_pos_of_pos qp n)
  rw [Semiring.mul_assoc Z.re,←CommSemiring.mul_pow,eq] at comp
  have vanish : HasIntegralIoi (fun x => F x*ofReal ((K x)^n)) 0 := by
    have h := gaussianMode_zero j sp zero n 0
    simpa only [F,K,show (0+1:Nat)=1 from rfl,Semiring.natCast_one,Semiring.mul_one] using h
  let G := fun x => F x*ofReal ((K x)^n)+ofReal (p^n)*ofReal (cNorm (F x))
  have sum : HasIntegralIoi G (0+ofReal (p^n)*Z) := vanish.add (major.mul_left _)
  have pos (x : Real) (xp : 0<x) : 0≤(G x).re := by
    have kp := power (cutKernel_nonneg x); have pp := power p0
    have zn := cNorm_nonneg (F x)
    have neg := (coordinates_le_cNorm (F x)).1.1
    have lb := OrderedRing.mul_le_mul_of_nonneg_right neg kp
    change 0≤(F x*ofReal (K x ^n)+ofReal (p^n)*ofReal (cNorm (F x))).re
    simp only [add_re,mul_re,ofReal_re,ofReal_im,Semiring.mul_zero]
    by_cases sign : (F x).re<0
    · have kb := Real.natPow_mono_nonneg (cutKernel_nonneg x) (outside x xp sign) n
      have d := OrderedRing.mul_le_mul_of_nonneg_left kb zn
      change 0≤K x^n at kp; change (K x)^n≤p^n at kb; change cNorm (F x)*K x^n≤cNorm (F x)*p^n at d
      change -(cNorm (F x))*(K x)^n≤(F x).re*(K x)^n at lb
      grind only
    · have a := OrderedRing.mul_nonneg (show 0≤(F x).re by grind only) kp
      have b := OrderedRing.mul_nonneg pp zn
      change 0≤(F x).re*(K x)^n at a; grind only
  have center (x : Real) (lo : 1≤x) (hi : x≤c) : H*q^n≤(G x).re := by
    obtain ⟨re,k⟩ := inside x lo hi
    have b := Real.natPow_mono_nonneg (Preorder.le_of_lt qp) k n
    have kr := power (cutKernel_nonneg x)
    have d := OrderedRing.mul_le_mul_of_nonneg_left b (Preorder.le_of_lt hp)
    have e := OrderedRing.mul_le_mul_of_nonneg_right re kr
    have f := OrderedRing.mul_nonneg (power p0) (cNorm_nonneg (F x))
    change H*q^n≤H*(K x)^n at d; change H*(K x)^n≤(F x).re*(K x)^n at e
    simp only [G,add_re,mul_re,ofReal_re,ofReal_im,Semiring.mul_zero]; grind only
  have lower := sum.central_lower (by grind only) (Preorder.le_of_lt cl) pos center
  rw [AddCommMonoid.zero_add,mul_re,ofReal_re,ofReal_im,Semiring.zero_mul] at lower
  grind only


end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators





private theorem modeTerm_analytic (q : Complex) (r n : Nat) (s : Complex) :
    AnalyticAt (modeTerm q r n) s := by
  have diff (k : Nat) (x : Real) : AnalyticAt (fun z => unitDifference (fun u => cpow u (-z)) k x) s := by
    induction k generalizing x with
    | zero =>
      let l := ofReal (Real.log x)
      have g := (analyticAt_exp ((-l)*s+0)).comp_affine (-l) 0
      have eq (z : Complex) : (-l)*z+0=(-z)*l := by grind only
      simpa only [eq,l,unitDifference,cpow] using g
    | succ k ih =>
      have h := (ih (x+1)).add ((ih x).mul_left (-1))
      have eq (z : Complex) : unitDifference (fun u => cpow u (-z)) k (x+1)+
          (-1)*unitDifference (fun u => cpow u (-z)) k x=unitDifference (fun u => cpow u (-z)) (k+1) x := by
        rw [unitDifference]; grind only
      simpa only [eq] using h
  exact (diff r _).mul_left _

private theorem modeTerm_normal {q : Complex} (hn : cNorm q=1) (r : Nat) {s : Complex}
    (hr : 1<s.re+(r:Real)) :
    ∃ R : Real, 0<R ∧ ∃ C : Nat → Real, Summable (fun i => ofReal (C i)) ∧
      ∀ i w, cNorm (w-s)≤R → cNorm (modeTerm q r i w)≤C i := by
  let R := (s.re+(r:Real)-1)/2
  let A := -s.re+R
  let H := cNorm s+R
  have rp : 0<R := by dsimp [R]; grind only
  obtain ⟨K,_,bound⟩ := unitDifference_cpow_decay r (A:=A) (H:=H) (by dsimp [A,R]; grind only)
    (by dsimp only [H]; have := cNorm_nonneg s; grind only)
  obtain ⟨v,sum⟩ := summable_pSeries (σ:=1+R) (by grind only)
  refine ⟨R,rp,fun n => K*(((n:Real)+1)^(-(1+R))),⟨ofReal K*v,?_⟩,?_⟩
  · simpa only [ofReal_mul] using sum.mul_left (ofReal K)
  intro i w near
  have norm : cNorm w≤H := by
    have t := cNorm_add_le (w-s) s
    rw [show w-s+s=w by grind only] at t
    dsimp only [H]; grind only
  have co := (coordinates_le_cNorm (w-s)).1.1
  rw [sub_re] at co
  have e : (-w).re≤A := by rw [neg_re]; dsimp only [A]; grind only
  have ok := bound (-w) (by rwa [cNorm_neg]) e ((i:Real)+1) (by have := OrderedRing.natCast_nonneg (R:=Real) (a:=i); grind only)
  rw [modeTerm,cNorm_mul,cNorm_pow,hn,Semiring.one_pow,Semiring.one_mul]
  rwa [show A-(r:Real)= -(1+R) by dsimp [A,R]; grind only] at ok

private theorem modeRow_analytic {q : Complex} (hn : cNorm q=1) (r : Nat) {s : Complex}
    (hr : 1<s.re+(r:Real)) : AnalyticAt (modeRow q r) s := by
  obtain ⟨R,rp,C,sum,bound⟩ := modeTerm_normal hn r hr
  exact analyticAt_tsum_of_closed_disc rp (fun i w _ => modeTerm_analytic q r i w) sum
    (fun i w eq => bound i w (by rw [eq]; exact IsPreorder.le_refl _))

private theorem modeRow_sum {q : Complex} (hn : cNorm q=1) (r : Nat) {s : Complex} (hr : 1<s.re+(r:Real)) :
    HasSum (fun n => modeTerm q r n s) (modeRow q r s) := by
  obtain ⟨R,rp,C,sum,bound⟩ := modeTerm_normal hn r hr
  exact hasSum_tsum_of_summable (summable_of_norm_le (fun i => bound i s (by rw [show s-s=0 by grind only,cNorm_zero]; grind only)) sum)



private theorem modeRow_step {q : Complex} (hn : cNorm q=1) (ne : q≠1) (r : Nat) {s : Complex}
    (hr : 1<s.re+(r:Real)) : modeRow q r s = modeStep q s r (modeRow q (r+1) s) := by
  let f := fun u => cpow u (-s)
  let d := unitDifference f r
  have row := modeRow_sum hn r hr
  have next := (modeRow_sum hn (r+1) (s:=s) (by rw [Semiring.natCast_succ]; grind only)).mul_left q
  have tail := row.drop 1
  have eq (n : Nat) : q*modeTerm q (r+1) n s+q*modeTerm q r n s=modeTerm q r (1+n) s := by
    rw [Nat.add_comm 1 n]; dsimp only [modeTerm,unitDifference]
    rw [Semiring.pow_succ,Semiring.natCast_succ]; grind only
  have comb := (next.add (row.mul_left q)).congrFun eq
  have val := comb.unique tail
  have head : sumOver (fun n => modeTerm q r n s) (List.range 1)=d 1 := by
    change modeTerm q r 0 s+0=_
    simp only [modeTerm,Semiring.pow_zero,Semiring.one_mul,Semiring.natCast_zero,AddCommMonoid.zero_add,Semiring.add_zero,d,f]
  rw [head] at val
  dsimp only [modeStep]
  have eqn : unitDifference (fun u => cpow u (-s)) r 1 + q*modeRow q (r+1) s=modeRow q r s*(1-q) := by
    change d 1+_=_
    grind only
  rw [eqn,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.mul_inv_cancel (show 1-q≠0 by grind only),Semiring.mul_one]



private theorem modeUnwind_succ (q s : Complex) (m i : Nat) (v : Complex) :
    modeUnwind q s (m+1) i v=modeUnwind q s m i (modeStep q s (i+m) v) := by
  induction m generalizing i with
  | zero => simp only [modeUnwind,Nat.add_zero]
  | succ m ih =>
    change modeStep q s i (modeUnwind q s (m+1) (i+1) v)=modeStep q s i _
    rw [ih (i+1),show i+1+m=i+(m+1) by omega]



private theorem modePatch_eq {q : Complex} (hn : cNorm q=1) (ne : q≠1) (r t : Nat) {s : Complex}
    (hr : 1<s.re+(r:Real)) (ht : r≤t) : modePatch q r s=modePatch q t s := by
  induction t with
  | zero =>
    have h : r=0 := by omega
    rw [h]
  | succ t ih =>
    by_cases same : r=t+1
    · rw [same]
    have le : r≤t := by omega
    rw [ih le]
    change modeUnwind q s t 0 (modeRow q t s)=modeUnwind q s (t+1) 0 (modeRow q (t+1) s)
    rw [modeUnwind_succ,Nat.zero_add,←modeRow_step hn ne t]
    have lt : (r:Real)≤(t:Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr le)
    grind only



private theorem modeOrder_spec (z : Complex) : 1<z.re+(modeOrder z:Real) := by
  have h := (Real.exists_nat_gt (1-z.re)).choose_spec
  change 1-z.re<(modeOrder z:Real) at h; grind only



theorem additiveLerch_eq_patch {q : Complex} (hn : cNorm q=1) (ne : q≠1)
    (r : Nat) {s : Complex} (hr : 1<s.re+(r:Real)) : additiveLerch q s=modePatch q r s := by
  unfold additiveLerch
  by_cases le : modeOrder s≤r
  · exact modePatch_eq hn ne _ _ (modeOrder_spec s) le
  exact (modePatch_eq hn ne _ _ hr (by omega)).symm

private theorem modeUnwind_analytic (q : Complex) (r i : Nat) (g : Complex → Complex) {z : Complex}
    (an : AnalyticAt g z) : AnalyticAt (fun w => modeUnwind q w r i (g w)) z := by
  induction r generalizing i with
  | zero => exact an
  | succ r ih =>
    have small := modeTerm_analytic (1:Complex) i 0 z
    have head : AnalyticAt (fun w => unitDifference (fun u => cpow u (-w)) i 1) z := by
      change AnalyticAt (fun w => (1:Complex)^0*unitDifference (fun u => cpow u (-w)) i ((0:Real)+1)) z at small
      simpa only [Semiring.pow_zero,Semiring.one_mul,Semiring.natCast_zero,AddCommMonoid.zero_add] using small
    exact (head.add ((ih (i+1)).mul_left q)).mul (analyticAt_const ((1-q)⁻¹) z)

/-- An additive character different from one gives an everywhere analytic Lerch series. -/
theorem analyticAt_additiveLerch {q : Complex} (hn : cNorm q=1) (ne : q≠1) (z : Complex) :
    AnalyticAt (additiveLerch q) z := by
  let r := modeOrder z
  have hr : 1<z.re+(r:Real) := modeOrder_spec z
  have an := modeUnwind_analytic q r 0 (modeRow q r) (modeRow_analytic hn r hr)
  apply an.congrNear (R:=z.re+(r:Real)-1) (by grind only)
  intro w near
  apply (additiveLerch_eq_patch hn ne r _).symm
  have lo := (coordinates_le_cNorm (w-z)).1.1
  rw [sub_re] at lo
  grind only

theorem hasSum_additiveLerch {q : Complex} (hn : cNorm q=1) (ne : q≠1) {s : Complex} (hs : 1<s.re) :
    HasSum (fun n : Nat => q^n*cpow ((n:Real)+1) (-s)) (additiveLerch q s) := by
  have ok : 1<s.re+(0:Nat) := by change 1<s.re+(0:Real); grind only
  rw [additiveLerch_eq_patch hn ne 0 ok]
  exact modeRow_sum hn 0 ok

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators Kernel.Analysis

private theorem norm_cexpTerm_le_geometric (z : Complex) (n : Nat) :
    cNorm (expTerm z n) ≤ (1/2:Real)^n * Real.exp (2*cNorm z) := by
  have major := (hasSum_exp_normSeries (ofReal 2*z)).subsum_le (fun _ => cNorm_nonneg _) (L:=[n]) (by simp)
  change cNorm (expTerm (ofReal 2*z) n)+0≤Real.exp (cNorm (ofReal 2*z)) at major
  rw [Semiring.add_zero,cNorm_mul,cNorm_ofReal_nonneg (show (0:Real)≤2 by grind only)] at major
  have h := OrderedRing.mul_le_mul_of_nonneg_left major (Preorder.le_of_lt (Real.pow_pos_of_pos (show (0:Real)<1/2 by grind only) n))
  have eq : ofReal (1/2:Real)^n*expTerm (ofReal 2*z) n=expTerm z n := by
    unfold expTerm
    rw [CommSemiring.mul_pow,show (ofReal (1/2:Real))^n*(ofReal (Real.ofRat ((fact n:Rat)⁻¹))*(ofReal 2^n*z^n))=
      ofReal (Real.ofRat ((fact n:Rat)⁻¹))*((ofReal (1/2:Real)^n*ofReal 2^n)*z^n) by grind only,
      ←CommSemiring.mul_pow,←ofReal_mul,show (1/2:Real)*2=1 by grind only,show ofReal 1=1 from rfl,Semiring.one_pow,Semiring.one_mul]
  have norm := congrArg cNorm eq
  rw [cNorm_mul,cNorm_pow,cNorm_ofReal_nonneg (show (0:Real)≤1/2 by grind only)] at norm
  rwa [norm] at h

/-- Taylor expansion of the Laplace transform from its convergent exponential moments. -/
theorem analyticAt_laplaceTransform {E : Real → Real} {C : Real} (hC : 0≤C)
    (regular : LocallyIntegrableIoi (fun v => ofReal (E v)))
    (growth : ∀ v, 0≤v → Real.abs (E v)≤C*Real.exp v) {s : Complex} (hs : 2<s.re) :
    AnalyticAt (fun z => intIoi (laplaceMomentKernel E 0 z)) s := by
  let r := (s.re-2)/4
  have rp : 0<r := by dsimp only [r]; grind only
  let L := fun n => intIoi (laplaceMomentKernel E n s)
  let c := fun n => ofReal (Real.ofRat ((fact n:Rat)⁻¹))
  refine ⟨r,rp,fun n => c n*L n,fun w room => ?_⟩
  let h := w-s
  have lower := (coordinates_le_cNorm (w-s)).1.1
  rw [sub_re] at lower
  have wr : 2<w.re := by dsimp only [r] at room; grind only
  let b := s.re-2-2*cNorm h
  have bp : 0<b := by dsimp only [b,h,r] at *; grind only
  let B (v : Real) := ofReal (E v)*exp ((1-s)*ofReal v)
  let F (n : Nat) (v : Real) := B v * expTerm (h*(-ofReal v)) n
  have prod (n : Nat) (v : Real) : F n v = (c n*h^n)*laplaceMomentKernel E n s v := by
    dsimp only [F,B,c,expTerm,laplaceMomentKernel]; rw [CommSemiring.mul_pow]; grind only
  have term (n : Nat) : HasIntegralIoi (F n) ((c n*h^n)*L n) := by
    obtain ⟨I,H⟩ := integrable_laplaceMomentKernel hC regular growth hs n
    have t := H.mul_left (c n*h^n)
    rw [←H.intIoi_eq] at t
    exact (funext (prod n)) ▸ t
  have sums (v : Real) : HasSum (fun n => F n v) (laplaceMomentKernel E 0 w v) := by
    have H := (expSeriesSum_hasSum (h*(-ofReal v))).mul_left (B v)
    rw [expSeriesSum_eq_exp] at H
    have eq : B v*exp (h*(-ofReal v))=laplaceMomentKernel E 0 w v := by
      dsimp only [B,laplaceMomentKernel]; rw [Semiring.pow_zero,Semiring.one_mul,Semiring.mul_assoc,← exp_add]
      dsimp only [h]; rw [show (1-s)*ofReal v+(w-s)*(-ofReal v)=(1-w)*ofReal v by grind only]
    rwa [eq] at H
  have all (v : Real) : tsum (fun n => F n v)=laplaceMomentKernel E 0 w v := (sums v).tsum_eq
  have integ := integrable_laplaceMomentKernel hC regular growth wr 0
  let β := fun n : Nat => (1/2:Real)^n
  have summable : Summable (fun n => ofReal (β n)) := by
    obtain ⟨z,H⟩ := summable_geometric (z:=ofReal (1/2)) (by rw [cNorm_ofReal_nonneg (by grind only)]; grind only)
    exact ⟨z,by simpa only [β,ofReal_pow] using H⟩
  let g := fun v => C*Real.exp (-(b*v))
  have intg := (hasIntegralIoi_real_exp_neg_mul bp).mul_left (ofReal C)
  have big (n : Nat) (v : Real) (vp : 0<v) : cNorm (F n v) ≤ β n*g v := by
    have scalar := norm_cexpTerm_le_geometric (h*(-ofReal v)) n
    rw [cNorm_mul,cNorm_neg,cNorm_ofReal_nonneg (Preorder.le_of_lt vp)] at scalar
    have ex : ((1-s)*ofReal v).re=(1-s.re)*v := by rw [mul_re,ofReal_re,ofReal_im,sub_re,one_re]; grind only
    have base : cNorm (B v)≤ C*Real.exp v *Real.exp ((1-s.re)*v) := by
      dsimp only [B]; rw [cNorm_mul,cNorm_ofReal,cNorm_exp,ex]
      exact OrderedRing.mul_le_mul_of_nonneg_right (growth v (Preorder.le_of_lt vp)) (Preorder.le_of_lt (Real.exp_pos _))
    have d := OrderedRing.mul_le_mul_of_nonneg_right base (cNorm_nonneg (expTerm (h*(-ofReal v)) n))
    have d' := OrderedRing.mul_le_mul_of_nonneg_left scalar (OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg hC (Preorder.le_of_lt (Real.exp_pos v))) (Preorder.le_of_lt (Real.exp_pos ((1-s.re)*v))))
    have eq : C*Real.exp v*Real.exp ((1-s.re)*v)*((1/2:Real)^n*Real.exp (2*(cNorm h*v)))=β n*g v := by
      unfold β g
      rw [show C*Real.exp v*Real.exp ((1-s.re)*v)*((1/2:Real)^n*Real.exp (2*(cNorm h*v)))=
        (1/2:Real)^n*(C*((Real.exp v*Real.exp ((1-s.re)*v))*Real.exp (2*(cNorm h*v)))) by grind only,
        ←Real.exp_add,←Real.exp_add,show v+(1-s.re)*v+2*(cNorm h*v)= -(b*v) by dsimp only [b]; grind only]
    rw [←eq]; unfold F; rw [cNorm_mul]; exact IsPreorder.le_trans _ _ _ d d'
  have exchange := hasSum_intIoi_of_summable_majorant (f:=F) (fun n => ⟨_,term n⟩)
    (by simpa only [all] using integ) (show IntegrableIoi (fun v => ofReal (g v)) from
      ⟨_,by simpa only [g,ofReal_mul] using intg⟩)
    (fun v _ => OrderedRing.mul_nonneg hC (Preorder.le_of_lt (Real.exp_pos _))) summable big
  rw [funext all] at exchange
  apply exchange.congrFun
  intro k; rw [(term k).intIoi_eq]; dsimp only [h]; grind only

/-- Holomorphy of the Mellin transform of either Gaussian in Re(s)>0. -/
theorem analyticAt_gaussianMellin (j : Fin 2) {s : Complex} (hs : 0<s.re) : AnalyticAt (gaussianMellin j) s := by
  let M := s.re+1
  let small := gaussianLogWeight j (-1) 1
  let large := gaussianLogWeight j 1 (M+1)
  have hu : 2<(1*s+2).re := by rw [Semiring.one_mul,add_re]; change 2<s.re+2; grind only
  have hv : 2<((-1)*s+ofReal (M+2)).re := by
    rw [Ring.neg_mul,Semiring.one_mul,add_re,neg_re,ofReal_re]; dsimp only [M]; grind only
  have p := AnalyticAt.comp_affine (z:=s) 1 2 (analyticAt_laplaceTransform (E:=small) (C:=1)
    (show (0:Real)≤1 by grind only) (fun a b _ h => (gaussianLogWeight_lipschitz j (-1) 1).integrableOn h)
    (fun t ht => by simpa only [Semiring.one_mul] using gaussianLogWeight_small j ht) hu)
  have q := AnalyticAt.comp_affine (z:=s) (-1) (ofReal (M+2)) (analyticAt_laplaceTransform (E:=large)
    (C:=Real.exp ((M+(j.val:Real))^2)) (Preorder.le_of_lt (Real.exp_pos _))
    (fun a b _ h => (gaussianLogWeight_lipschitz j 1 (M+1)).integrableOn h)
    (fun t ht => gaussianLogWeight_large j M ht) hv)
  obtain ⟨r,rp,lo,hi⟩ := common_radius hs (show 0<M-s.re by dsimp only [M]; grind only)
  apply (p.add q).congrNear rp
  intro w hw
  have coords := (coordinates_le_cNorm (w-s)).1
  rw [sub_re] at coords
  have low : 0<w.re := by grind only
  have high : w.re<M := by grind only
  rw [gaussianMellin_eq_laplace low high j]
  change intIoi (laplaceMomentKernel small 0 (1*w+2))+intIoi (laplaceMomentKernel large 0 ((-1)*w+ofReal (M+2)))=_
  rw [Semiring.one_mul,show (-1)*w+ofReal (M+2)=ofReal (M+2)-w by grind only]

/-- Uniform lower bound for the Gaussian Mellin transform on any closed bounded
set in the positive half-plane. -/
theorem exists_pos_le_norm_gaussianMellin (j : Fin 2) (K : Complex → Prop)
    (bounded : ∃ B : Real, ∀ z, K z → -B≤z.re ∧ z.re≤B ∧ -B≤z.im ∧ z.im≤B)
    (closed : ∀ z, ¬K z → ∃ r : Real, 0<r ∧ ∀ w, cNorm (w-z)<r → ¬K w)
    (domain : ∀ z, K z → 0<z.re) :
    ∃ c : Real, 0<c ∧ ∀ z, K z → c≤cNorm (gaussianMellin j z) := by
  by_cases empty : ¬∃ z, K z
  · exact ⟨1,by grind only,fun z hz => False.elim (empty ⟨z,hz⟩)⟩
  have ne : ∃ z, K z := Classical.byContradiction empty
  let S := {t : Real // 0<t}
  let F := gaussianMellin j
  have cover (z : Complex) (hz : K z) : ∃ t : S, ∃ r : Real, 0<r ∧
      ∀ w, K w → cNorm (w-z)<r → t.val≤cNorm (F w) := by
    have nz := gaussianMellin_ne_zero j (domain z hz)
    have pos : 0<cNorm (F z) := by
      have nn := cNorm_nonneg (F z)
      have ne : cNorm (F z)≠0 := fun q => nz ((cNorm_eq_zero_iff _).mp q)
      grind only
    have hp : 0<cNorm (F z)/2 := by grind only
    obtain ⟨r,rp,near⟩ := (analyticAt_gaussianMellin j (domain z hz)).continuousAt _ hp
    refine ⟨⟨_,hp⟩,r,rp,fun w _ hw => ?_⟩
    have n := near w hw
    have tri := cNorm_add_le (-(F w-F z)) (F w)
    rw [show -(F w-F z)+F w=F z by grind only,cNorm_neg] at tri
    change cNorm (F w-F z)<cNorm (F z)/2 at n
    change cNorm (F z)/2≤cNorm (F w); grind only
  obtain ⟨L,all⟩ := finite_subcover_closed_bounded ne bounded closed (fun t : S => fun w => t.val≤cNorm (F w)) cover
  have lower (A : List S) : ∃ c : Real, 0<c ∧ ∀ t∈A, c≤t.val := by
    induction A with
    | nil => exact ⟨1,by grind only,fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons t A ih =>
      obtain ⟨a,ap,small⟩ := ih
      obtain ⟨c,cp,ca,ct⟩ := common_radius ap t.property
      refine ⟨c,cp,fun u hu => (List.mem_cons.mp hu).elim (fun eq => eq ▸ ct) (fun inc => IsPreorder.le_trans _ _ _ ca (small u inc))⟩
  obtain ⟨c,cp,low⟩ := lower L
  refine ⟨c,cp,fun z hz => ?_⟩
  obtain ⟨t,inc,w⟩ := all z hz
  exact IsPreorder.le_trans _ _ _ (low t inc) w

/-- The compact box for the quadratic-twist zero-density estimate. -/
theorem gaussianMellin_lower_in_box (j : Fin 2) (y : Real) :
    ∃ c : Real, 0<c ∧ ∀ z : Complex, 1/2≤z.re → z.re≤1 → Real.abs z.im≤y →
      c≤cNorm (gaussianMellin j z) := by
  let K := fun z : Complex => 1/2≤z.re ∧ z.re≤1 ∧ -y≤z.im ∧ z.im≤y
  have bounds := (Real.abs_le_iff y (Real.abs y)).mp (IsPreorder.le_refl _)
  have bounded : ∃ B : Real, ∀ z, K z → -B≤z.re ∧ z.re≤B ∧ -B≤z.im ∧ z.im≤B := by
    refine ⟨Real.abs y+1,fun z hz => ?_⟩
    obtain ⟨lo,hi,ilo,ihi⟩ := hz
    have nn := Real.abs_nonneg y; exact ⟨by grind only,by grind only,by grind only,by grind only⟩
  have closed (z : Complex) (bad : ¬K z) : ∃ r : Real, 0<r ∧ ∀ w, cNorm (w-z)<r → ¬K w := by
    have run (r : Real) (rp : 0<r) (miss : ∀ w : Complex, -r<w.re-z.re → w.re-z.re<r →
        -r<w.im-z.im → w.im-z.im<r → ¬K w) : ∃ r : Real, 0<r ∧ ∀ w, cNorm (w-z)<r → ¬K w := by
      refine ⟨r,rp,fun w near => ?_⟩
      have ⟨a,b⟩ := coordinates_le_cNorm (w-z)
      rw [sub_re] at a; rw [sub_im] at b
      exact miss w (by grind only) (by grind only) (by grind only) (by grind only)
    by_cases lo : z.re<1/2
    · exact run _ (show 0<1/2-z.re by grind only) (fun w _ high _ _ kw => by have := kw.1; grind only)
    by_cases hi : 1<z.re
    · exact run _ (show 0<z.re-1 by grind only) (fun w low _ _ _ kw => by have := kw.2.1; grind only)
    by_cases ilo : z.im< -y
    · exact run _ (show 0< -y-z.im by grind only) (fun w _ _ _ high kw => by have := kw.2.2.1; grind only)
    have ihi : y<z.im := by
      apply LinearOrder.lt_of_not_le; intro h; exact bad ⟨by grind only,by grind only,by grind only,h⟩
    exact run _ (show 0<z.im-y by grind only) (fun w _ _ low _ kw => by have := kw.2.2.2; grind only)
  obtain ⟨c,cp,lb⟩ := exists_pos_le_norm_gaussianMellin j K bounded closed (fun _ hz => by have := hz.1; grind only)
  exact ⟨c,cp,fun z lo hi im => lb z ⟨lo,hi,(Real.abs_le_iff ..).mp im⟩⟩

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators Kernel.Analysis

private law tail_pos_div {x y : Real} (xp : 0<x) (yp : 0<y) : 0<x/y

private def intervalUC (f : Real → Complex) (a b : Real) : Prop :=
  ∃ A : Real, 0≤A ∧ (∀ x, a≤x → x≤b → cNorm (f x)≤A) ∧
    ∀ e : Real, 0<e → ∃ d : Real, 0<d ∧ ∀ x y, a≤x → x≤y → y≤b → y-x<d → cNorm (f y-f x)≤e

private theorem intervalUC.const (c : Complex) (a b : Real) : intervalUC (fun _=>c) a b := by
  refine ⟨cNorm c,cNorm_nonneg _,fun _ _ _=>Std.le_refl _,fun e ep=>⟨1,by grind only,fun _ _ _ _ _ _=>?_⟩⟩
  rw [AddCommGroup.sub_self,cNorm_zero]; grind only

private theorem intervalUC.mul {f g : Real → Complex} {a b : Real} (hf : intervalUC f a b) (hg : intervalUC g a b) :
    intervalUC (fun x=>f x*g x) a b := by
  obtain ⟨A,ap,ab,ac⟩ := hf; obtain ⟨B,bp,bb,bc⟩ := hg
  refine ⟨A*B,OrderedRing.mul_nonneg ap bp,fun x ax xb=>?_,fun e ep=>?_⟩
  · rw [cNorm_mul]; exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right (ab x ax xb) (cNorm_nonneg _))
      (OrderedRing.mul_le_mul_of_nonneg_left (bb x ax xb) ap)
  · let h := e/(A+B+1)
    have hp : 0<h := tail_pos_div ep (by grind only)
    obtain ⟨d,dp,df⟩ := ac h hp; obtain ⟨t,tp,dg⟩ := bc h hp
    obtain ⟨s,sp,sd,st⟩ := common_radius dp tp
    refine ⟨s,sp,fun x y ax xy yb dif=>?_⟩
    have aF := df x y ax xy yb (by grind only); have aG := dg x y ax xy yb (by grind only)
    have left := OrderedRing.mul_le_mul_of_nonneg_right aF (cNorm_nonneg (g y))
    have right := OrderedRing.mul_le_mul_of_nonneg_left aG (cNorm_nonneg (f x))
    have bleft := OrderedRing.mul_le_mul_of_nonneg_left (bb y (Std.le_trans ax xy) yb) (Std.le_of_lt hp)
    have bright := OrderedRing.mul_le_mul_of_nonneg_right (ab x ax (Std.le_trans xy yb)) (Std.le_of_lt hp)
    have tri := cNorm_add_le ((f y-f x)*g y) (f x*(g y-g x))
    rw [show (f y-f x)*g y+f x*(g y-g x)=f y*g y-f x*g x by grind only,cNorm_mul,cNorm_mul] at tri
    have eq : h*(A+B+1)=e := Field.div_mul_cancel (by grind only)
    grind only

private theorem intervalUC.pow {f : Real → Complex} {a b : Real} (hf : intervalUC f a b) (k : Nat) :
    intervalUC (fun t=>f t^k) a b := by
  induction k with
  | zero => simpa only [Semiring.pow_zero] using intervalUC.const 1 a b
  | succ k ih => simpa only [Semiring.pow_succ] using ih.mul hf

private theorem intervalUC.norm {f : Real → Complex} {a b : Real} (hf : intervalUC f a b) :
    intervalUC (fun x=>ofReal (cNorm (f x))) a b := by
  obtain ⟨A,ap,ab,ac⟩ := hf
  refine ⟨A,ap,fun x ax xb=>by rw [cNorm_ofReal_nonneg (cNorm_nonneg _)]; exact ab x ax xb,fun e ep=>?_⟩
  obtain ⟨d,dp,close⟩ := ac e ep
  refine ⟨d,dp,fun x y ax xy yb dif=>?_⟩
  rw [←ofReal_sub,cNorm_ofReal,Real.abs_le_iff]
  have t := close x y ax xy yb dif
  have l := cNorm_add_le (f y-f x) (f x)
  have r := cNorm_add_le (-(f y-f x)) (f y)
  rw [show f y-f x+f x=f y by grind only] at l
  rw [show -(f y-f x)+f y=f x by grind only,cNorm_neg] at r
  grind only

private theorem intervalUC.integrable {f : Real → Complex} {a b : Real} (hf : intervalUC f a b) (hab : a≤b) :
    ∃ z, HasIntegralOn f a b z := by
  obtain ⟨A,ap,ab,ac⟩ := hf
  have res := integrableOn_mul_of_uniformlyContinuous (F:=fun _=>1) hab (by grind only : (0:Real)≤1) ap
    (fun _ _ _ h _=>⟨_,hasIntegralOn_const h 1⟩) (fun _ _ _=>by rw [cNorm_one]; grind only) ab ac
  simpa only [Semiring.mul_one] using res

private theorem tail_log_bounds {r a b : Real} (rp : 0<r) (ap : 0<a) :
    ∃ A L : Real, 0≤A ∧ 0≤L ∧ (∀ t, a≤t → t≤b → Real.abs (Real.log (r+t))≤A) ∧
    (∀ u v, a≤u → u≤v → v≤b → Real.abs (Real.log (r+v)-Real.log (r+u))≤L*(v-u)) := by
  let A := Real.abs (Real.log r)+Real.abs (Real.log (r+b))
  have ap' : 0≤A := by dsimp [A]; have := Real.abs_nonneg (Real.log r); have := Real.abs_nonneg (Real.log (r+b)); grind only
  refine ⟨A,r⁻¹,ap',Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr rp),fun t at' tb=>?_,fun u v au uv vb=>?_⟩
  · have left := Real.log_mono_positive rp (show r≤r+t by grind only)
    have right := Real.log_mono_positive (by grind only : 0<r+t) (show r+t≤r+b by grind only)
    have ra := (Real.abs_le_iff (Real.log r) _).mp (Std.le_refl _)
    have rb := (Real.abs_le_iff (Real.log (r+b)) _).mp (Std.le_refl _)
    have := Real.abs_nonneg (Real.log r); have := Real.abs_nonneg (Real.log (r+b))
    rw [Real.abs_le_iff]; dsimp [A]; grind only
  · have m := Real.log_mono_positive (by grind only : 0<r+u) (show r+u≤r+v by grind only)
    have hi := Real.log_secant_le rp (show r≤r+u by grind only) (show r+u≤r+v by grind only)
    rw [Real.abs_of_nonneg (by grind only : 0≤Real.log (r+v)-Real.log (r+u))]
    grind only

private theorem tail_log_uc {r a b : Real} (rp : 0<r) (ap : 0<a) :
    intervalUC (fun t=>ofReal (Real.log (r+t))) a b := by
  obtain ⟨A,L,ap',lp,bnd,lip⟩ := tail_log_bounds (b:=b) rp ap
  refine ⟨A,ap',fun t ax xb=>by rw [cNorm_ofReal]; exact bnd t ax xb,fun e ep=>?_⟩
  let d := e/(L+1)
  have dp : 0<d := tail_pos_div ep (by grind only)
  refine ⟨d,dp,fun x y ax xy yb dist=>?_⟩
  rw [←ofReal_sub,cNorm_ofReal]
  have k := lip x y ax xy yb
  have lim := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt dist) lp
  have eq : d*(L+1)=e := Field.div_mul_cancel (by grind only)
  grind only

private theorem tail_cpow_uc {r a b : Real} (rp : 0<r) (ap : 0<a) (s : Complex) :
    intervalUC (fun t=>cpow (r+t) s) a b := by
  obtain ⟨A,L,_,lp,bnd,lip⟩ := tail_log_bounds (b:=b) rp ap
  exact complexExp_weight_bounds s lp bnd lip

private theorem tail_exp_bound {r B : Real} (rp : 0<r) (bp : 0<B) :
    ∃ D : Real, 0<D ∧ ∀ x : Real, r≤x → Real.exp (B*Real.abs (Real.log x)-x) ≤ D*Real.exp (-x/2) := by
  let K := Real.abs (Real.log (2*B))+Real.abs (Real.log r)
  refine ⟨Real.exp (B*K),Real.exp_pos _,fun x rx=>?_⟩
  have xp := Preorder.lt_of_lt_of_le rp rx
  have b2 : 0<2*B := by grind only
  have lp := Real.log_le_self (tail_pos_div xp b2)
  rw [Real.log_div xp b2] at lp
  have hi := OrderedRing.mul_le_mul_of_nonneg_left lp (Std.le_of_lt bp)
  have div := Field.div_mul_cancel (x:=x) (Preorder.ne_of_gt b2)
  have low := Real.log_mono_positive rp rx
  have lB := (Real.abs_le_iff (Real.log (2*B)) _).mp (Std.le_refl _)
  have lr := (Real.abs_le_iff (Real.log r) _).mp (Std.le_refl _)
  have l0 := Real.abs_nonneg (Real.log r); have b0 := Real.abs_nonneg (Real.log (2*B))
  have a : Real.log (2*B)≤K := by dsimp [K]; grind only
  have l : -Real.log x≤K := by dsimp [K]; grind only
  rw [←Real.exp_add]
  apply Real.exp_mono
  by_cases pos : 0≤Real.log x
  · rw [Real.abs_of_nonneg pos]; have := OrderedRing.mul_le_mul_of_nonneg_left a (Std.le_of_lt bp); grind only
  · rw [Real.abs_of_neg (by grind only)]; have := OrderedRing.mul_le_mul_of_nonneg_left l (Std.le_of_lt bp); grind only

noncomputable def thetaMellinTail (j : Fin 2) (c : Nat → Complex) (r : Real) (s : Complex) :=
  intIoi (fun t=>cpow (r+t) (s-1)*gaussianTheta j c (r+t))

private def locallyUC_on_pos (F : Real → Complex) := ∀ {a b : Real}, 0<a → a≤b → intervalUC F a b

private theorem tail_gaussian_uc (j : Fin 2) (c : Nat → Complex) (hc : ∀ n, cNorm (c n)≤1)
    (uniform : ∀ {a b : Real}, 0<a → a≤b → ∀ e : Real, 0<e → ∃ d : Real, 0<d ∧
      ∀ x y, a≤x → x≤b → a≤y → y≤b → Real.abs (y-x)<d → cNorm (gaussianTheta j c y-gaussianTheta j c x)<e)
    {r : Real} (rp : 0<r) : locallyUC_on_pos (fun t=>gaussianTheta j c (r+t)) := by
  intro a b ap ab
  refine ⟨3*r⁻¹,OrderedRing.mul_nonneg (by grind only) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr rp)),fun x ax xb=>?_,fun e ep=>?_⟩
  · have xp : 0<r+x := by grind only
    have est := (summable_and_norm_gaussianTheta_le j hc xp).2
    have decay := Real.exp_mono (show -(r+x)≤0 by grind only); rw [Real.exp_zero] at decay
    have cap := Field.div_mul_cancel (x:=3*Real.exp (-(r+x))) (Preorder.ne_of_gt xp)
    have eq := Field.mul_inv_cancel (Preorder.ne_of_gt rp)
    have inv := Field.IsOrdered.inv_pos_iff.mpr rp
    have h := OrderedRing.mul_le_mul_of_nonneg_left (show r≤r+x by grind only) (show 0≤3*r⁻¹ by grind only)
    have bnd : 3*Real.exp (-(r+x))≤(3*r⁻¹)*(r+x) := by grind only
    exact Std.le_trans est (by
      apply Classical.byContradiction; intro no
      have := OrderedRing.mul_lt_mul_of_pos_right (show 3*r⁻¹<3*Real.exp (-(r+x))/(r+x) by grind only) xp
      grind only)
  · obtain ⟨d,dp,close⟩ := uniform (show 0<r+a by grind only) (show r+a≤r+b by grind only) e ep
    refine ⟨d,dp,fun x y ax xy yb dist=>Std.le_of_lt (close (r+x) (r+y) (by grind only) (by grind only)
      (by grind only) (by grind only) ?_)⟩
    rw [show r+y-(r+x)=y-x by grind only,Real.abs_of_nonneg (by grind only)]; exact dist
private theorem rescale_expTerm (u z : Complex) (k : Nat) : expTerm (u*z) k=u^k*expTerm z k := by
  rw [expTerm,expTerm,CommSemiring.mul_pow]; grind only

private theorem norm_expTerm_geometric (z : Complex) (k : Nat) :
    cNorm (expTerm z k) ≤ ((1/2:Real)^k)*Real.exp (2*cNorm z) := by
  have A := (hasSum_exp_normSeries (2*z)).subsum_le (fun _=>cNorm_nonneg _) (show [k].Nodup by simp)
  change cNorm (expTerm (2*z) k)+0 ≤ Real.exp (cNorm (2*z)) at A
  have n2 : cNorm (2:Complex)=2 := cNorm_ofReal_nonneg (by grind only : (0:Real)≤2)
  rw [Semiring.add_zero,rescale_expTerm,cNorm_mul,cNorm_pow,cNorm_mul,n2] at A
  have half : (0:Real)≤1/2 := by grind only
  have hp : 0≤(1/2:Real)^k := Std.le_of_lt (Real.pow_pos_of_pos (by grind only) k)
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left A hp
  rw [←Semiring.mul_assoc,←CommSemiring.mul_pow,show (1/2:Real)*2=1 by grind only,Semiring.one_pow,Semiring.one_mul] at scaled
  exact scaled

/-- A dominated exponential kernel has a local Taylor series obtained by integrating its monomials. -/
theorem analyticAt_integral_exponential_family {F : Complex → Complex} {z : Complex}
    (A L : Real → Complex) (g : Real → Real)
    (eq : ∀ w, cNorm (w-z)<1 → F w=intIoi (fun t=>A t*exp ((w-z)*L t)))
    (properA : ∀ k, LocallyIntegrableIoi (fun t=>A t*expTerm (L t) k))
    (properF : ∀ w, cNorm (w-z)<1 → LocallyIntegrableIoi (fun t=>A t*exp ((w-z)*L t)))
    (integral : IntegrableIoi (fun t=>ofReal (g t)))
    (dom : ∀ t, 0<t → cNorm (A t)*Real.exp (2*cNorm (L t))≤g t) : AnalyticAt F z := by
  let b (k : Nat) : Real := (1/2:Real)^k
  have bp (k : Nat) : 0≤b k := Std.le_of_lt (Real.pow_pos_of_pos (by grind only : (0:Real)<1/2) k)
  have b1 (k : Nat) : b k≤1 := by
    induction k with
    | zero => exact Std.le_refl _
    | succ k ih =>
      have h := OrderedRing.mul_le_mul_of_nonneg_right ih (by grind only : (0:Real)≤1/2)
      change (1/2:Real)^(k+1)≤1; rw [Semiring.pow_succ]; dsimp only [b] at h; grind only
  have gn (t : Real) (tp : 0<t) : 0≤g t := Std.le_trans (OrderedRing.mul_nonneg (cNorm_nonneg _) (Std.le_of_lt (Real.exp_pos _))) (dom t tp)
  let U (k : Nat) (t : Real) := A t*expTerm (L t) k
  have bd (k : Nat) (t : Real) (tp : 0<t) : cNorm (U k t)≤b k*g t := by
    have x := OrderedRing.mul_le_mul_of_nonneg_left (norm_expTerm_geometric (L t) k) (cNorm_nonneg (A t))
    have y := OrderedRing.mul_le_mul_of_nonneg_left (dom t tp) (bp k)
    rw [show cNorm (U k t)=cNorm (A t)*cNorm (expTerm (L t) k) from cNorm_mul ..]
    apply Std.le_trans x
    exact Std.le_trans (Std.le_of_eq (by dsimp only [b]; grind only :
      cNorm (A t)*((1/2:Real)^k*Real.exp (2*cNorm (L t)))=b k*(cNorm (A t)*Real.exp (2*cNorm (L t))))) y
  have iU (k : Nat) : IntegrableIoi (U k) := integrableIoi_of_dominated (properA k) integral (fun t tp=>
    Std.le_trans (bd k t tp) (by simpa only [Semiring.one_mul] using OrderedRing.mul_le_mul_of_nonneg_right (b1 k) (gn t tp)))
  refine ⟨1,by grind only,fun k=>intIoi (U k),fun w near=>?_⟩
  let h := w-z
  let P (k : Nat) (t : Real) := h^k*U k t
  let V (t : Real) := A t*exp (h*L t)
  have point (t : Real) : HasSum (fun k=>P k t) (V t) := by
    have s := (expSeriesSum_hasSum (h*L t)).mul_left (A t)
    rw [expSeriesSum_eq_exp] at s
    exact s.congrFun (fun k=>by dsimp only [P,U]; rw [rescale_expTerm]; grind only)
  have iP (k : Nat) : IntegrableIoi (P k) := by
    obtain ⟨x,hx⟩ := iU k; exact ⟨_,hx.mul_left (h^k)⟩
  have hp (k : Nat) : cNorm (h^k)≤1 := by
    rw [cNorm_pow]
    induction k with
    | zero => rw [Semiring.pow_zero]; exact Std.le_refl _
    | succ k ih =>
      have := OrderedRing.mul_le_mul_of_nonneg_right ih (cNorm_nonneg h)
      change cNorm h<1 at near; rw [Semiring.pow_succ]; grind only
  have bound (k : Nat) (t : Real) (tp : 0<t) : cNorm (P k t)≤b k*g t := by
    change cNorm (h^k*U k t)≤_; rw [cNorm_mul]
    have e := OrderedRing.mul_le_mul_of_nonneg_right (hp k) (cNorm_nonneg (U k t))
    rw [Semiring.one_mul] at e; exact Std.le_trans e (bd k t tp)
  have iV : IntegrableIoi V := integrableIoi_of_dominated (properF w near) integral (fun t tp=>by
    have norm := re_le_cNorm (h*L t)
    rw [cNorm_mul] at norm
    have mul := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt near) (cNorm_nonneg (L t))
    change cNorm h*cNorm (L t)≤1*cNorm (L t) at mul
    have comp := Real.exp_mono (show (h*L t).re≤2*cNorm (L t) by have := cNorm_nonneg (L t); grind only)
    exact Std.le_trans (by simpa only [V,cNorm_mul,cNorm_exp] using OrderedRing.mul_le_mul_of_nonneg_left comp (cNorm_nonneg (A t))) (dom t tp))
  have vals : (fun t=>tsum (fun k=>P k t))=V := funext (fun t=>(point t).tsum_eq)
  have bs : Summable (fun k=>ofReal (b k)) := by
    have geom := summable_geometric (z:=ofReal (1/2)) (by rw [cNorm_ofReal_nonneg (by grind only)]; grind only)
    simpa only [b,ofReal_pow] using geom
  have H := hasSum_intIoi_of_summable_majorant iP (vals ▸ iV) integral gn bs bound
  rw [vals,←eq w near] at H
  apply H.congrFun
  intro k
  exact (intIoi_mul_left (iU k) (h^k)).trans (CommSemiring.mul_comm ..)

private theorem tail_dom {r M : Real} (rp : 0<r) (mp : 0≤M)
    {j : Fin 2} {c : Nat → Complex} (hc : ∀ n, cNorm (c n)≤1) :
    ∃ D : Real, 0<D ∧ ∀ s : Complex, Real.abs (s-1).re≤M → ∀ t, 0<t →
      cNorm (cpow (r+t) (s-1)*gaussianTheta j c (r+t))*Real.exp (2*Real.abs (Real.log (r+t)))≤D*Real.exp (-(t/2)) := by
  obtain ⟨K,kp,expK⟩ := tail_exp_bound rp (by grind only : 0<M+2)
  have inv := Field.IsOrdered.inv_pos_iff.mpr rp
  refine ⟨3*r⁻¹*K,OrderedRing.mul_pos (OrderedRing.mul_pos (by grind only) inv) kp,fun s ms t tp=>?_⟩
  let x := r+t
  let l := Real.log x
  have xp : 0<x := by dsimp only [x]; grind only
  have rx : r≤x := by dsimp only [x]; grind only
  have invx := Field.IsOrdered.inv_pos_iff.mpr xp
  have invComp : x⁻¹≤r⁻¹ := by
    have xr := OrderedRing.mul_le_mul_of_nonneg_left rx (Std.le_of_lt invx)
    have both := OrderedRing.mul_le_mul_of_nonneg_right xr (Std.le_of_lt inv)
    rw [Semiring.mul_assoc x⁻¹ r,Field.mul_inv_cancel (Preorder.ne_of_gt rp),Semiring.mul_one,
      Field.inv_mul_cancel (Preorder.ne_of_gt xp),Semiring.one_mul] at both; exact both
  have θ := (summable_and_norm_gaussianTheta_le j hc xp).2
  rw [Field.div_eq_mul_inv] at θ
  have ei := OrderedRing.mul_le_mul_of_nonneg_left invComp (by have := Real.exp_pos (-x); grind only : 0≤3*Real.exp (-x))
  have tb := Std.le_trans θ ei
  let z := (s-1).re
  have ma := (Real.abs_le_iff _ _).mp ms
  change -M≤z ∧ z≤M at ma
  have zz : z*l≤M*Real.abs l := by
    by_cases lp : 0≤l
    · rw [Real.abs_of_nonneg lp]; exact OrderedRing.mul_le_mul_of_nonneg_right ma.2 lp
    · rw [Real.abs_of_neg (by grind only)]; have := OrderedRing.mul_le_mul_of_nonneg_right ma.1 (by grind only : 0≤-l); grind only
  have cap := expK x rx
  have ee := Real.exp_mono (show z*l+(-x)+2*Real.abs l≤(M+2)*Real.abs l-x by grind only)
  have sumE := Std.le_trans ee cap
  have expEnd := Real.exp_mono (show -x/2≤ -(t/2) by dsimp only [x]; grind only)
  have e2 := OrderedRing.mul_le_mul_of_nonneg_left expEnd (Std.le_of_lt kp)
  have ef := Std.le_trans sumE e2
  rw [Real.exp_add,Real.exp_add] at ef
  have eb := OrderedRing.mul_le_mul_of_nonneg_left ef (by grind only : 0≤3*r⁻¹)
  have sE := Real.exp_pos (z*l)
  have lE := Real.exp_pos (2*Real.abs l)
  have b1 := OrderedRing.mul_le_mul_of_nonneg_left tb (Std.le_of_lt sE)
  have b2 := OrderedRing.mul_le_mul_of_nonneg_right b1 (Std.le_of_lt lE)
  rw [cNorm_mul,cNorm_cpow xp,Real.rpow_of_pos xp]
  change Real.exp (z*l)*cNorm (gaussianTheta j c x)*Real.exp (2*Real.abs l)≤_
  apply Std.le_trans b2
  have rearrange : Real.exp (z*l)*(3*Real.exp (-x)*r⁻¹)*Real.exp (2*Real.abs l) =
    3*r⁻¹*(Real.exp (z*l)*Real.exp (-x)*Real.exp (2*Real.abs l)) := by grind only
  rw [rearrange]; exact Std.le_trans eb (Std.le_of_eq (by grind only))

private theorem tail_exp_integrable {D : Real} : HasIntegralIoi (fun t=>ofReal (D*Real.exp (-(t/2)))) (ofReal (D*2)) := by
  have h := (hasIntegralIoi_real_exp_neg_mul (by grind only : (0:Real)<1/2)).mul_left (ofReal D)
  simpa only [←ofReal_mul,show (1/2:Real)⁻¹=2 by have := Field.mul_inv_cancel (by grind only : (1/2:Real)≠0); grind only,
    show ∀ t : Real, -((1/2)*t)= -(t/2) from fun _=>by grind only] using h

private law tail_dom_weak {A e D : Real} (nn : 0≤A) (en : 0≤e) (h : A*Real.exp e≤D) : A≤D

theorem analyticAt_thetaMellinTail (j : Fin 2) {c : Nat → Complex} (hc : ∀ n,cNorm (c n)≤1) {r : Real} (rp : 0<r)
    (z : Complex) : AnalyticAt (thetaMellinTail j c r) z := by
  let A (t : Real) := cpow (r+t) (z-1)*gaussianTheta j c (r+t)
  let L (t : Real) := ofReal (Real.log (r+t))
  obtain ⟨D,_,db⟩ := tail_dom (j:=j) rp (Real.abs_nonneg (z-1).re) hc
  let g (t : Real) := D*Real.exp (-(t/2))
  have U : locallyUC_on_pos (fun t=>gaussianTheta j c (r+t)) := @tail_gaussian_uc j c hc (gaussianTheta_uniformOn j hc) r rp
  have eq (w : Complex) (t : Real) : cpow (r+t) (w-1)*gaussianTheta j c (r+t)=A t*exp ((w-z)*L t) := by
    dsimp only [A,L,cpow]
    rw [show (w-1)*ofReal (Real.log (r+t))=(z-1)*ofReal (Real.log (r+t))+(w-z)*ofReal (Real.log (r+t)) by grind only,
      exp_add]; grind only
  apply analyticAt_integral_exponential_family A L g
  · intro w _; exact congrArg intIoi (funext (eq w))
  · intro k a b ap ab
    have aUC := (tail_cpow_uc (b:=b) rp ap (z-1)).mul (U ap ab)
    have lUC := (tail_log_uc (b:=b) rp ap).pow k
    have cUC := (intervalUC.const (ofReal (Real.ofRat ((fact k:Rat)⁻¹))) a b).mul lUC
    exact (aUC.mul cUC).integrable ab
  · intro w _ a b ap ab
    rw [←funext (eq w)]
    exact ((tail_cpow_uc rp ap (w-1)).mul (U ap ab)).integrable ab
  · exact ⟨_,tail_exp_integrable⟩
  · intro t tp
    simpa only [A,L,g,cNorm_ofReal] using db z (Std.le_refl _) t tp

theorem hasIntegralIoi_thetaMellinTail (j : Fin 2) {c : Nat → Complex} (hc : ∀ n,cNorm (c n)≤1)
    {r : Real} (rp : 0<r) (s : Complex) :
    HasIntegralIoi (fun t=>cpow (r+t) (s-1)*gaussianTheta j c (r+t)) (thetaMellinTail j c r s) := by
  obtain ⟨D,_,db⟩ := tail_dom (j:=j) rp (Real.abs_nonneg (s-1).re) hc
  have proper : locallyUC_on_pos (fun t=>gaussianTheta j c (r+t)) := @tail_gaussian_uc j c hc (gaussianTheta_uniformOn j hc) r rp
  obtain ⟨v,hv⟩ := integrableIoi_of_dominated (fun a b ap ab=>((tail_cpow_uc rp ap (s-1)).mul (proper ap ab)).integrable ab)
    (show IntegrableIoi (fun t=>ofReal (D*Real.exp (-(t/2)))) from ⟨_,tail_exp_integrable⟩)
    (fun t tp=>tail_dom_weak (e:=2*Real.abs (Real.log (r+t))) (cNorm_nonneg _) (by have := Real.abs_nonneg (Real.log (r+t)); grind only) (db s (Std.le_refl _) t tp))
  rw [thetaMellinTail,hv.intIoi_eq]; exact hv

theorem bounded_thetaMellinTail (j : Fin 2) {c : Nat → Complex} (hc : ∀ n,cNorm (c n)≤1)
    {r : Real} (rp : 0<r) :
    ∃ B : Real, ∀ s : Complex, 1/2≤s.re → s.re≤2 → cNorm (thetaMellinTail j c r s)≤B := by
  obtain ⟨D,_,db⟩ := tail_dom (j:=j) rp (by grind only : (0:Real)≤2) hc
  refine ⟨D*2,fun s low high=>?_⟩
  apply (hasIntegralIoi_thetaMellinTail j hc rp s).norm_le_of_bound (tail_exp_integrable (D:=D))
  intro t tp; apply tail_dom_weak (e:=2*Real.abs (Real.log (r+t))) (cNorm_nonneg _) (by have := Real.abs_nonneg (Real.log (r+t)); grind only)
  apply db s _ t tp; rw [Real.abs_le_iff,sub_re,one_re]; grind only

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

/-- Split an improper integral at r. The lower interval is inverted by x↦1/(qx)
    and both contributions are expressed by upper-tail integrals from zero. -/
theorem hasIntegralIoi_split_inversion {q r : Real} (qp : 0<q) (rp : 0<r) {f : Real → Complex} {U V : Complex}
    (proper : LocallyIntegrableIoi f)
    (upper : HasIntegralIoi (fun t => f (r+t)) U)
    (lower : HasIntegralIoi (fun t => ofReal (q⁻¹*(q⁻¹*r⁻¹+t)⁻¹*(q⁻¹*r⁻¹+t)⁻¹)*
      f (q⁻¹*(q⁻¹*r⁻¹+t)⁻¹)) V) :
    HasIntegralIoi f (U+V) := by
  let T := fun t : Real => q⁻¹*t⁻¹
  let R := T r
  let F := fun y : Real => ofReal (q⁻¹*y⁻¹*y⁻¹)*f (T y)
  have qi := Field.IsOrdered.inv_pos_iff.mpr qp
  have tpos {t : Real} (p : 0<t) : 0<T t := OrderedRing.mul_pos qi (Field.IsOrdered.inv_pos_iff.mpr p)
  have anti {x y : Real} (p : 0<x) (ord : x≤y) : T y≤T x :=
    OrderedRing.mul_le_mul_of_nonneg_left (Real.inv_antitone_pos p ord) (Preorder.le_of_lt qi)
  have inv (t : Real) : T (T t)=t := by
    dsimp only [T]; rw [Field.inv_mul,Field.inv_inv,Field.inv_inv,←Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt qp),Semiring.one_mul]
  have shift (g : Real → Complex) (c v : Real) (vp : 0≤v) (I : Complex) (h : HasIntegralOn g c (c+v) I) :
      HasIntegralOn (fun x => g (c+x)) 0 v I := by
    have ht : HasIntegralOn g (0+c) (v+c) I := by simpa only [AddCommMonoid.zero_add,AddCommMonoid.add_comm v c] using h
    simpa only [AddCommMonoid.add_comm c] using ht.translate c vp
  have pr : 0<R := tpos rp
  have top (v : Real) (vp : 0≤v) : ∃ I, HasIntegralOn (fun x => f (r+x)) 0 v I := by
    obtain ⟨I,hI⟩ := proper r (r+v) rp (by grind only); exact ⟨I,shift f r v vp I hI⟩
  have bottom (v : Real) (vp : 0≤v) : ∃ I, HasIntegralOn (fun x => F (R+x)) 0 v I := by
    have rv : R≤R+v := by grind only
    obtain ⟨I,hI⟩ := proper (T (R+v)) (T R) (tpos (by grind only)) (anti pr rv)
    exact ⟨I,shift F R v vp I (hI.inv_mul qp pr rv)⟩
  refine ⟨proper,fun ε ep => ?_⟩
  have E : 0<ε/2 := by grind only
  obtain ⟨L,Lp,hL⟩ := upper.fromZero top E
  obtain ⟨K,Kp,hK⟩ := lower.fromZero bottom E
  have rk : 0<R+K := by grind only
  obtain ⟨d,dp,dr,dK⟩ := common_radius rp (tpos rk)
  refine ⟨d,r+L,dp,by grind only,fun a b ap ad lb J hJ => ?_⟩
  have ar : a≤r := by grind only
  have rb : r≤b := by grind only
  have high := inv (R+K)
  have large := anti ap (show a≤T (R+K) by grind only)
  have order : R≤T a := anti ap ar
  obtain ⟨A,hA⟩ := proper a r ap ar
  obtain ⟨B,hB⟩ := proper r b rp rb
  have more : HasIntegralOn F R (T a) A := by
    apply HasIntegralOn.inv_mul qp pr order
    change HasIntegralOn f (T (T a)) (T (T r)) A; rwa [inv,inv]
  have upperI := shift f r (b-r) (by grind only) B (by rw [show r+(b-r)=b by grind only]; exact hB)
  have lowerI := shift F R (T a-R) (by grind only) A (by rw [show R+(T a-R)=T a by grind only]; exact more)
  have u := hL (b-r) (by grind only) B upperI
  have v := hK (T a-R) (by grind only) A lowerI
  have sum := hA.endpoint_add hB hJ
  have tri := cNorm_add_le (B-U) (A-V)
  rw [show B-U+(A-V)=J-(U+V) by grind only] at tri
  grind only

private theorem mellin_inversion_weight {q y : Real} (qp : 0<q) (yp : 0<y) (s : Complex) :
    ofReal (q⁻¹*y⁻¹*y⁻¹)*cpow (q⁻¹*y⁻¹) (s-1) =
      cpow q (-s)*cpow y (-s)*ofReal y⁻¹ := by
  have logInv {v : Real} (vp : 0<v) : Real.log v⁻¹= -Real.log v := by
    have p := Real.log_mul (Field.IsOrdered.inv_pos_iff.mpr vp) vp
    rw [Field.inv_mul_cancel (Preorder.ne_of_gt vp),Real.log_one] at p; grind only
  have invpow (v : Real) (vp : 0<v) : cpow v⁻¹ (s-1)=ofReal v*cpow v (-s) := by
    have a : cpow v⁻¹ (s-1)=cpow v (1-s) := by
      unfold cpow
      rw [logInv vp,show ofReal (-Real.log v)= -ofReal (Real.log v) by ton_prove]
      congr 1; grind only
    have b : cpow v 1=ofReal v := by rw [cpow,Semiring.one_mul,exp_ofReal,Real.exp_log vp]
    rw [a,show 1-s=1+(-s) by grind only,cpow_add,b]
  have qcancel : ofReal q⁻¹*ofReal q=1 := by rw [←ofReal_mul,Field.inv_mul_cancel (Preorder.ne_of_gt qp)]; rfl
  have ycancel : ofReal y⁻¹*ofReal y=1 := by rw [←ofReal_mul,Field.inv_mul_cancel (Preorder.ne_of_gt yp)]; rfl
  rw [cpow_mul_base (Field.IsOrdered.inv_pos_iff.mpr qp) (Field.IsOrdered.inv_pos_iff.mpr yp),invpow q qp,invpow y yp,ofReal_mul,ofReal_mul]
  grind only

private theorem primitive_theta_inverted {q : Nat} (hq : 0<q) (χ : DirichletChar q) (prim : χ.IsPrimitive)
    (j : Fin 2) (parity : χ (-1)=(-1)^j.val) {y : Real} (yp : 0<y) :
    χ 0*ofReal (gaussianMonomial j 0)+2*gaussianTheta j (fun n => χ (n:Int)) ((q:Real)⁻¹*y⁻¹)=
      ((-I)^j.val*gaussSum χ)*ofReal y*
        (χ.conjugate 0*ofReal (gaussianMonomial j 0)+2*gaussianTheta j (fun n => χ.conjugate (n:Int)) y) := by
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hq)
  have p := primitive_gaussianTheta_functional_equation hq χ prim j parity
    (OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr qp) (Field.IsOrdered.inv_pos_iff.mpr yp))
  have yid : (q:Real)*((q:Real)⁻¹*y⁻¹)=y⁻¹ := by rw [←Semiring.mul_assoc,Field.mul_inv_cancel (Preorder.ne_of_gt qp),Semiring.one_mul]
  have orn : ofReal y⁻¹≠0 := by
    intro e; have h := congrArg Complex.re e; change y⁻¹=0 at h
    have := Field.IsOrdered.inv_pos_iff.mpr yp; grind only
  have cancel : ofReal y⁻¹*ofReal y=1 := by rw [←ofReal_mul,Field.inv_mul_cancel (Preorder.ne_of_gt yp)]; rfl
  have replace : (ofReal y⁻¹)⁻¹=ofReal y := by have := Field.inv_mul_cancel orn; grind only
  rw [yid,Field.inv_inv,replace] at p
  rw [p]; grind only

theorem primitive_theta_mellin_substitution {q : Nat} (hq : 1<q) (χ : DirichletChar q) (prim : χ.IsPrimitive)
    (j : Fin 2) (parity : χ (-1)=(-1)^j.val) (s : Complex) {y : Real} (yp : 0<y) :
    ofReal ((q:Real)⁻¹*y⁻¹*y⁻¹) *
        (cpow ((q:Real)⁻¹*y⁻¹) (s-1)*gaussianTheta j (fun n => χ (n:Int)) ((q:Real)⁻¹*y⁻¹)) =
      (cpow (q:Real) (-s)*(-I)^j.val*gaussSum χ)*
        (cpow y ((1-s)-1)*gaussianTheta j (fun n => χ.conjugate (n:Int)) y) := by
  have qpos : 0<q := by omega
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr qpos)
  have z : ¬(0:Int).natAbs.Coprime q := by change ¬Nat.Coprime 0 q; simp only [Nat.coprime_zero_left]; omega
  have h := primitive_theta_inverted qpos χ prim j parity yp
  rw [χ.zero_of_nonunit 0 z,χ.conjugate.zero_of_nonunit 0 z] at h
  simp only [Semiring.zero_mul,AddCommMonoid.zero_add] at h
  have simpθ : gaussianTheta j (fun n => χ (n:Int)) ((q:Real)⁻¹*y⁻¹) =
      ((-I)^j.val*gaussSum χ)*ofReal y*gaussianTheta j (fun n => χ.conjugate (n:Int)) y := by grind only
  have cancel : ofReal y⁻¹*ofReal y=1 := by rw [←ofReal_mul,Field.inv_mul_cancel (Preorder.ne_of_gt yp)]; rfl
  rw [←Semiring.mul_assoc,mellin_inversion_weight qp yp,simpθ,show (1-s)-1= -s by grind only]
  grind only

/-- The Cauchy limit of compact integrals starting at zero is the improper
    integral when the integrand is integrable on every compact interval from zero. -/
private theorem hasIntegralIoi_of_fromZero {f : Real → Complex} {S : Complex}
    (proper : ∀ a b, 0≤a → a≤b → ∃ I, HasIntegralOn f a b I)
    (lim : ∀ ε : Real, 0<ε → ∃ R : Real, 0<R ∧ ∀ b, R≤b → ∀ J, HasIntegralOn f 0 b J → cNorm (J-S)<ε) :
    HasIntegralIoi f S := by
  refine ⟨fun a b ap ab => proper a b (Preorder.le_of_lt ap) ab,fun ε ep => ?_⟩
  have e : 0<ε/2 := by grind only
  obtain ⟨R,Rp,near⟩ := lim _ e
  obtain ⟨K,hK⟩ := proper 0 1 (by grind only) (by grind only)
  obtain ⟨C,Cp,bd⟩ := hK.bounded
  obtain ⟨p,small⟩ := scale_tolerance_choice Cp e
  obtain ⟨a,ap,aR,ah⟩ := common_radius Rp p
  obtain ⟨d,dp,da,d1⟩ := common_radius ap (show (0:Real)<1 by grind only)
  refine ⟨d,R,dp,by grind only,fun l r lp ld Rr I hI => ?_⟩
  obtain ⟨A,hA⟩ := proper 0 l (by grind only) (by grind only)
  obtain ⟨J,hJ⟩ := proper 0 r (by grind only) (by grind only)
  have h := hA.norm_le_constOn (fun x hx xl => bd x hx (by grind only))
  have m := OrderedRing.mul_le_mul_of_nonneg_right (show l≤(ε/2)/(C+1) by grind only) Cp
  have sum := hA.endpoint_add hI hJ
  have diff := near r Rr J hJ
  have tri := cNorm_add_le (-A) (J-S)
  rw [show -A+(J-S)=I-S by grind only,cNorm_neg] at tri
  grind only

/-- The elementary subtractions in zeta's theta functional equation. -/
theorem hasIntegralIoi_cpow_one_add {s : Complex} (neg : s.re<0) :
    HasIntegralIoi (fun t : Real => cpow (1+t) (s-1)) (-(s⁻¹)) := by
  have nz : s≠0 := by intro e; rw [e,zero_re] at neg; exact Preorder.lt_irrefl _ neg
  have slope (a b : Real) (ap : 0≤a) (ab : a≤b) :
      HasIntegralOn (fun t : Real => cpow (1+t) (s-1)) a b (s⁻¹*(cpow (1+b) s-cpow (1+a) s)) := by
    have h := (hasIntegralOn_cpow_slope s (a:=a+1) (b:=b+1) (by grind only) (by grind only)).translate 1 ab
    have m := h.mul_left s⁻¹
    have eq (t : Real) : s⁻¹*(s*cpow (t+1) (s-1))=cpow (1+t) (s-1) := by rw [←Semiring.mul_assoc,Field.inv_mul_cancel nz,Semiring.one_mul,AddCommMonoid.add_comm]
    rw [funext eq,AddCommMonoid.add_comm a 1,AddCommMonoid.add_comm b 1] at m; exact m
  apply hasIntegralIoi_of_fromZero (fun a b ap ab => ⟨_,slope a b ap ab⟩)
  intro ε ep
  obtain ⟨dp,small⟩ := scale_tolerance_choice (cNorm_nonneg s⁻¹) ep
  let δ := ε/(cNorm s⁻¹+1)
  let R := Real.exp (Real.log δ/s.re)
  have rp : 0<R := Real.exp_pos _
  refine ⟨R,rp,fun b rb J hJ => ?_⟩
  have bp : 0≤b := by grind only
  have ex := Real.log_strictMono rp (show R<1+b by grind only)
  change Real.log (Real.exp (Real.log δ/s.re))<_ at ex
  rw [Real.log_exp] at ex
  have pp := OrderedRing.mul_lt_mul_of_pos_left ex (show 0< -s.re by grind only)
  have cancel := Field.div_mul_cancel (x:=Real.log δ) (Preorder.ne_of_lt neg)
  have lt := Real.exp_strictMono (show s.re*Real.log (1+b)<Real.log δ by grind only)
  rw [Real.exp_log dp] at lt
  have nr : cNorm (cpow (1+b) s)<δ := by rw [cNorm_cpow (show 0<1+b by grind only),Real.rpow_of_pos (show 0<1+b by grind only)]; exact lt
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt nr) (cNorm_nonneg s⁻¹)
  have one : cpow 1 s=1 := by rw [cpow,Real.log_one,show ofReal 0=0 from rfl,Semiring.mul_zero,exp_zero]
  rw [hJ.unique (slope 0 b (by grind only) bp),Semiring.add_zero,one,
    show s⁻¹*(cpow (1+b) s-1)- -(s⁻¹)=s⁻¹*cpow (1+b) s by grind only,cNorm_mul]
  dsimp only [δ] at scaled; grind only

private theorem principal_one_all (n : Int) : (1:DirichletChar 1) n=1 := by rw [DirichletChar.one_apply,ite_eq_left (by simp)]

theorem zetaTheta_substitution (s : Complex) {y : Real} (yp : 0<y) :
    let θ := gaussianTheta 0 (fun _ => 1)
    ofReal (y⁻¹*y⁻¹)*(cpow y⁻¹ (s-1)*θ y⁻¹) =
      cpow y ((1-s)-1)*θ y + (1/2)*(cpow y (-s)-cpow y (-s-1)) := by
  have gaussSum_principal_one : gaussSum (1:DirichletChar 1)=1 := by
    change (1:DirichletChar 1) 0*additiveCharacter 1 0+0=1
    rw [principal_one_all,additiveCharacter,Ring.intCast_zero,Field.div_eq_mul_inv,Semiring.zero_mul,fourierWave_zero]; grind only
  let θ := gaussianTheta 0 (fun _ => 1)
  have p : (1:DirichletChar 1).IsPrimitive := by
    intro d ⟨dd,_⟩; exact Nat.eq_one_of_dvd_one dd
  have par : (1:DirichletChar 1) (-1)=(-1:Complex)^(0:Fin 2).val := by rw [principal_one_all]; rfl
  have trans := primitive_theta_inverted (q:=1) (by decide) (1:DirichletChar 1) p 0 par yp
  have cval (n : Int) : (1:DirichletChar 1).conjugate n=1 := by change conj ((1:DirichletChar 1) n)=1; rw [principal_one_all]; ton_prove
  have origin : ofReal (gaussianMonomial 0 0)=1 := by
    change ofReal ((0:Real)^0*Real.exp (-Real.pi*(0:Real)^2))=1
    rw [Semiring.pow_zero,Semiring.one_mul,show -Real.pi*(0:Real)^2=0 by grind only,Real.exp_zero]; rfl
  simp only [principal_one_all,cval,origin,Semiring.natCast_one,Field.inv_one,Semiring.one_mul,Semiring.mul_one,
    show (0:Fin 2).val=0 from rfl,Semiring.pow_zero,gaussSum_principal_one] at trans
  change 1+2*θ y⁻¹=ofReal y*(1+2*θ y) at trans
  have invW := mellin_inversion_weight (q:=1) (by grind only) yp s
  have one : cpow 1 (-s)=1 := by rw [cpow,Real.log_one,show ofReal 0=0 from rfl,Semiring.mul_zero,exp_zero]
  simp only [one,Field.inv_one,Semiring.one_mul] at invW
  have negOne : cpow y (-1)=ofReal y⁻¹ := by
    rw [cpow,show (-1:Complex)*ofReal (Real.log y)=ofReal (-(Real.log y)) by ton_prove,exp_ofReal,Real.exp_neg,Real.exp_log yp]
  have cp : cpow y (-s-1)=cpow y (-s)*ofReal y⁻¹ := by rw [show -s-1= -s+(-1) by grind only,cpow_add,negOne]
  have cancel : ofReal y⁻¹*ofReal y=1 := by rw [←ofReal_mul,Field.inv_mul_cancel (Preorder.ne_of_gt yp)]; rfl
  change ofReal (y⁻¹*y⁻¹)*(cpow y⁻¹ (s-1)*θ y⁻¹)=_
  rw [←Semiring.mul_assoc,invW,cp,show 1-s-1= -s by grind only]
  change _=cpow y (-s)*θ y+(1/2)*(cpow y (-s)-cpow y (-s)*ofReal y⁻¹)
  grind only

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators



private theorem neg_one_parity (n : Nat) : (-1:Complex)^n=if 2∣n+1 then -1 else 1 := by
  induction n with
  | zero => rw [Semiring.pow_zero,ite_eq_right (by decide)]
  | succ n ih =>
    rw [Semiring.pow_succ,ih]
    by_cases e : 2∣n+1
    · rw [ite_eq_left e,ite_eq_right (by omega)]; grind only
    · rw [ite_eq_right e,ite_eq_left (by omega)]; grind only

private theorem eta_eq_zeta_right {s : Complex} (right : 1<s.re) :
    additiveLerch (-1) s = etaDenominator s*riemannZeta s := by
  let a := fun _ : Nat => (1:Complex)
  have all : LSeriesHasSum a s (riemannZeta s) := by
    rw [riemannZeta,dirichletL_eq_dirichletSeries _ right]
    have one : (fun n : Nat => (1:DirichletChar 1) (n:Int))=a := by funext n; simp [a,DirichletChar.one_apply]
    rw [one]
    exact LSeriesHasSum.of_abs (absolute_dirichletSeries (C:=1) (fun _ _ => by rw [cNorm_one]; exact IsPreorder.le_refl _) right)
  have odds := all.sievePrime (p:=2) (c:=1) (by decide) (fun _ _ => (Semiring.one_mul _).symm)
  have mixed := ((show HasSum _ _ from odds).mul_left 2).add ((show HasSum _ _ from all).mul_left (-1))
  have per (n : Nat) : 2*dirichletTerm (fun n => if 2∣n then 0 else a n) s n+
      (-1)*dirichletTerm a s n=(-1:Complex)^n*cpow ((n:Real)+1) (-s) := by
    rw [neg_one_parity,dirichletTerm,dirichletTerm,Semiring.natCast_succ]
    by_cases e : 2∣n+1 <;> simp only [e,ite_true,ite_false,a] <;> grind only
  have eq := (hasSum_additiveLerch (q:=-1) (by rw [cNorm_neg,cNorm_one]) (by intro z; have h := congrArg Complex.re z; change -(1:Real)=1 at h; grind only) right).unique (mixed.congrFun per)
  change additiveLerch (-1) s=2*((1-1*cpow 2 (-s))*riemannZeta s)+(-1)*riemannZeta s at eq
  rw [eq,etaDenominator]; grind only

private theorem etaDenominator_analytic (s : Complex) : AnalyticAt etaDenominator s := by
  let l := ofReal (Real.log 2)
  have a := (analyticAt_exp ((-l)*s+0)).comp_affine (-l) 0
  have e (w : Complex) : (-l)*w+0=(-w)*l := by grind only
  have h : AnalyticAt (fun w => cpow 2 (-w)) s := by simpa only [e,l,cpow] using a
  have sum := (analyticAt_const 1 s).add (h.mul_left (-2))
  have f (w : Complex) : 1+(-2)*cpow 2 (-w)=etaDenominator w := by dsimp [etaDenominator]; grind only
  simpa only [f] using sum

theorem etaDenominator_ne_zero {s : Complex} (left : s.re<1) : etaDenominator s≠0 := by
  intro vanished
  have eq : (2:Complex)*cpow 2 (-s)=1 := by dsimp [etaDenominator] at vanished; grind only
  have prod := congrArg cNorm eq
  rw [cNorm_mul,cNorm_one,cNorm_cpow (by grind only : (0:Real)<2),neg_re,Real.rpow_of_pos (by grind only : (0:Real)<2)] at prod
  have two : cNorm (2:Complex)=2 := by change cNorm (ofReal 2)=2; rw [cNorm_ofReal_nonneg (by grind only)]
  rw [two] at prod
  have log2 : 0<Real.log 2 := by have h := Real.log_strictMono (by grind only : (0:Real)<1) (by grind only : (1:Real)<2); rwa [Real.log_one] at h
  have p := OrderedRing.mul_pos (show 0<1-s.re by grind only) log2
  have inc := Real.exp_strictMono (show 0<Real.log 2+ -s.re*Real.log 2 by grind only)
  rw [Real.exp_zero,Real.exp_add] at inc
  have e2 := Real.exp_log (by grind only : (0:Real)<2)
  rw [e2] at inc
  grind only



private theorem activeMode {M k : Nat} (mp : 0<M) (k0 : k≠0) (km : k<M) :
    cNorm (additiveCharacter M k)=1 ∧ additiveCharacter M k≠1 := by
  refine ⟨fourierWave_norm _,fun eq => ?_⟩
  have v := (additiveCharacter_eq_one_iff mp _).mp eq
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at v
  omega

private theorem fourierRest_analytic {M : Nat} (mp : 0<M) (a : Nat) (s : Complex) :
    AnalyticAt (fourierRest M a) s := by
  let term := fun (k : Nat) (w : Complex) => if k=0 then 0 else
    additiveCharacter M ((k:Int)*(1-(a:Int))) * additiveLerch (additiveCharacter M k) w
  have sum (L : List Nat) (h : ∀ k∈L, k<M) : AnalyticAt (fun w => listSum (fun k => term k w) L) s := by
    induction L with
    | nil => exact analyticAt_const 0 s
    | cons k L ih =>
      have tail := ih (fun j hj => h j (List.mem_cons_of_mem k hj))
      have head : AnalyticAt (term k) s := by
        by_cases zero : k=0
        · simp only [term,zero,ite_true]; exact analyticAt_const 0 s
        · obtain ⟨hn,ne⟩ := activeMode mp zero (h _ (List.mem_cons_self ..))
          simpa only [term,ite_eq_right zero] using (analyticAt_additiveLerch hn ne s).mul_left (additiveCharacter M ((k:Int)*(1-(a:Int))))
      exact head.add tail
  exact sum _ (fun _ => List.mem_range.mp)

private theorem fourierRest_right {M : Nat} (mp : 0<M) (a : Nat) {s : Complex} (right : 1<s.re) :
    HasSum (fun n : Nat => (if (n+1)%M=a%M then (M:Complex) else 0)*cpow ((n:Real)+1) (-s))
      (riemannZeta s+fourierRest M a s) := by
  let f := fun (k n : Nat) => additiveCharacter M (((n:Int)+1-(a:Int))*k)*cpow ((n:Real)+1) (-s)
  let g := fun (k : Nat) => if k=0 then riemannZeta s else
    additiveCharacter M ((k:Int)*(1-(a:Int))) * additiveLerch (additiveCharacter M k) s
  have row (k : Nat) (km : k<M) : HasSum (f k) (g k) := by
    by_cases zero : k=0
    · subst k
      have val := LSeriesHasSum.of_abs (absolute_dirichletSeries (a:=fun n : Nat => (1:DirichletChar 1) n) (C:=1)
        (fun n _ => DirichletChar.norm_le_one (by decide : 0<1) _ n) right)
      rw [←dirichletL_eq_dirichletSeries _ right] at val
      change HasSum _ (riemannZeta s) at val
      rw [show g 0=riemannZeta s by simp [g]]
      apply val.congrFun
      intro n
      have zeroWave : additiveCharacter M 0=1 := (additiveCharacter_eq_one_iff mp _).mpr (by simp)
      simp only [f,Int.natCast_zero,Int.mul_zero,zeroWave,dirichletTerm,DirichletChar.one_apply,Semiring.natCast_succ]
      rw [ite_eq_left (Nat.coprime_one_right _)]
    · obtain ⟨hn,ne⟩ := activeMode mp zero km
      have t := (hasSum_additiveLerch hn ne right).mul_left (additiveCharacter M ((k:Int)*(1-(a:Int))))
      rw [show g k=_ from ite_eq_right zero]
      apply t.congrFun
      intro n
      dsimp only [f]; rw [←additiveCharacter_nat_mul,←Semiring.mul_assoc,←additiveCharacter_add]
      congr 2
      grind only
  have rows (L : List Nat) (ok : ∀ k∈L, k<M) : HasSum (fun n => listSum (fun k => f k n) L) (listSum g L) := by
    induction L with
    | nil => exact hasSum_zero
    | cons k L ih => exact (row k (ok _ (List.mem_cons_self ..))).add (ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)))
  have total := rows (List.range M) (fun _ => List.mem_range.mp)
  have eq (n : Nat) : listSum (fun k => f k n) (List.range M)=
      (if (n+1)%M=a%M then (M:Complex) else 0)*cpow ((n:Real)+1) (-s) := by
    have div : ((n:Int)+1-(a:Int))%(M:Int)=0 ↔ (n+1)%M=a%M := by
      rw [←Int.emod_eq_emod_iff_emod_sub_eq_zero]
      change (((n+1:Nat):Int)%(M:Int)=(a:Int)%(M:Int)) ↔ _
      rw [←Int.natCast_emod,←Int.natCast_emod]; omega
    rw [show listSum (fun k => f k n) (List.range M)=
      (listSum (fun k : Nat => additiveCharacter M (((n:Int)+1-(a:Int))*k)) (List.range M))*cpow ((n:Real)+1) (-s) by
        unfold f; exact listSum_hom (fun z : Complex => z*cpow ((n:Real)+1) (-s)) (by grind only) (by intros; grind only) _ _,sum_additiveCharacter mp]
    simp only [div]
  have decom (L : List Nat) (nd : L.Nodup) : listSum g L =
      (if 0∈L then riemannZeta s else 0)+listSum (fun k : Nat => if k=0 then 0 else
        additiveCharacter M ((k:Int)*(1-(a:Int)))*additiveLerch (additiveCharacter M k) s) L := by
    induction L with
    | nil => simp only [listSum,List.not_mem_nil,ite_false,Semiring.add_zero]
    | cons k L ih =>
      rw [listSum,listSum,ih (List.nodup_cons.mp nd).2]
      by_cases h : k=0
      · subst k; have absent := (List.nodup_cons.mp nd).1
        simp only [g,ite_true,List.mem_cons_self,absent,ite_false,AddCommMonoid.zero_add]
      · simp only [g,ite_eq_right h,List.mem_cons,show ¬(0=k) by omega,false_or]; grind only
  rw [decom _ List.nodup_range,ite_eq_left (List.mem_range.mpr mp)] at total
  exact total.congrFun eq

private theorem progression_mask_blocks {M a : Nat} (mp : 0<M) (ap : 0<a) (am : a≤M) (s : Complex) (l : Nat) :
    sumOver (fun n : Nat => (if (n+1)%M=a%M then (M:Complex) else 0)*cpow ((n:Real)+1) (-s)) (List.range (l*M)) =
      (M:Complex)*sumOver (fun k : Nat => cpow ((a+M*k:Nat):Real) (-s)) (List.range l) := by
  let D := fun n : Nat => (if (n+1)%M=a%M then (M:Complex) else 0)*cpow ((n:Real)+1) (-s)
  let c := fun k : Nat => cpow ((a+M*k:Nat):Real) (-s)
  change sumOver D _=(M:Complex)*sumOver c _
  induction l with
  | zero => simp only [Nat.zero_mul,List.range_zero,sumOver,listSum,Semiring.mul_zero]
  | succ l ih =>
    have delta (L : List Nat) (nd : L.Nodup) (v : Complex) : listSum (fun j => if j=a-1 then v else 0) L =
        if a-1∈L then v else 0 := by
      induction L with
      | nil => rfl
      | cons j L ih =>
        have n := List.nodup_cons.mp nd
        rw [listSum,ih n.2]
        by_cases t : j=a-1
        · subst j; simp only [ite_true,n.1,ite_false,List.mem_cons_self,Semiring.add_zero]
        · simp only [ite_eq_right t,List.mem_cons,Ne.symm t,false_or,AddCommMonoid.zero_add]
    have term (i : Nat) (hi : i∈List.range M) : D (l*M+i) = if i=a-1 then (M:Complex)*c l else 0 := by
      have im := List.mem_range.mp hi
      have iffR : (i+1)%M=a%M ↔ i=a-1 := by
        by_cases io : i+1=M
        · rw [io,Nat.mod_self]; by_cases ao : a=M
          · rw [ao,Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega : a<M)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i+1<M)]; by_cases ao : a=M
          · rw [ao,Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega : a<M)]; omega
      dsimp only [D,c]
      rw [Nat.add_assoc (l*M) i 1,Nat.mul_add_mod_self_right]
      by_cases e : i=a-1
      · rw [ite_eq_left (iffR.mpr e),ite_eq_left e]
        have val : l*M+i+1=a+M*l := by rw [Nat.mul_comm l M]; omega
        rw [←Semiring.natCast_succ,val]
      · rw [ite_eq_right (fun q => e (iffR.mp q)),ite_eq_right e,Semiring.zero_mul]
    have block : listSum (fun i => D (l*M+i)) (List.range M)=(M:Complex)*c l := by
      rw [listSum_congr_on term,delta _ List.nodup_range,ite_eq_left (List.mem_range.mpr (by omega))]
    rw [Nat.succ_mul,List.range_add,List.range_succ]
    simp only [sumOver,listSum_append,listSum_map,listSum,Semiring.add_zero,Semiring.left_distrib] at ih ⊢
    rw [ih,block]

/-- On the original half-plane, the holomorphic Fourier numerator equals
the Euler-subtracted numerator times the alternating-series denominator. -/
private theorem progression_fourier_right {M a : Nat} (mp : 0<M) (ap : 0<a) (am : a≤M) {s : Complex}
    (right : 1<s.re) :
    etaDenominator s*(cpow (a:Real) (1-s)+tsum (fun k => eulerProgressionTerm M a k (s-1))) =
      (s-1)*(additiveLerch (-1) s+etaDenominator s*fourierRest M a s) := by
  let f := fun n : Nat => (if (n+1)%M=a%M then (M:Complex) else 0)*cpow ((n:Real)+1) (-s)
  have sum := (fourierRest_right mp a right).seqLimit
  have subseq : SeqLimit (fun l => sumOver f (List.range (l*M))) (riemannZeta s+fourierRest M a s) := by
    intro ε ep
    obtain ⟨N,large⟩ := sum ε ep
    exact ⟨N,fun l hl => large (l*M) (by have := Nat.mul_le_mul_left l (show 1≤M by omega); omega)⟩
  let h := s-1
  have hp : 0<h.re := by dsimp only [h]; rw [sub_re,one_re]; grind only
  have ref := progression_partial_limit mp ap hp
  rw [show 1+h=s by dsimp only [h]; grind only] at ref
  have limit := (seqLimit_const h).mul subseq
  have eq (l : Nat) : h*sumOver f (List.range (l*M))=
      (h*(M:Complex))*sumOver (fun k : Nat => cpow ((a+M*k:Nat):Real) (-s)) (List.range l) := by
    rw [show sumOver f (List.range (l*M))=_ from progression_mask_blocks mp ap am s l,Semiring.mul_assoc]
  change SeqLimit (fun l => h*sumOver f (List.range (l*M))) _ at limit
  rw [funext eq] at limit
  have ev := ref.unique limit
  rw [eta_eq_zeta_right right,show 1-s= -h by dsimp only [h]; grind only,ev]
  dsimp only [h]; grind only

private noncomputable def eulerNumerator (M a : Nat) (s : Complex) : Complex :=
  cpow (a:Real) (1-s)+tsum (fun k => eulerProgressionTerm M a k (s-1))



private theorem fourierNumerator_analytic {M : Nat} (mp : 0<M) (a : Nat) (s : Complex) :
    AnalyticAt (fourierNumerator M a) s := by
  have alt := analyticAt_additiveLerch (q:=-1) (by rw [cNorm_neg,cNorm_one]) (by intro z; have := congrArg Complex.re z; change -(1:Real)=1 at this; grind only) s
  have comb := alt.add ((etaDenominator_analytic s).mul (fourierRest_analytic mp a s))
  have shift := (analyticAt_id s).add (analyticAt_const (-1) s)
  change AnalyticAt (fun w => (w-1)*(additiveLerch (-1) w+etaDenominator w*fourierRest M a w)) s
  simpa only [id,←Ring.sub_eq_add_neg] using shift.mul comb

private theorem eulerNumerator_analytic {M a : Nat} (mp : 0<M) (ap : 0<a) {s : Complex} (sp : 0<s.re) :
    AnalyticAt (eulerNumerator M a) s := by
  let l := ofReal (Real.log (a:Real))
  have e := (analyticAt_exp ((-l)*s+l)).comp_affine (-l) l
  have eq (w : Complex) : (-l)*w+l=(1-w)*l := by grind only
  have p : AnalyticAt (fun w => cpow (a:Real) (1-w)) s := by simpa only [eq,l,cpow] using e
  exact p.add (analyticAt_eulerProgression mp ap sp)

private theorem progression_fourier_agreement {M a : Nat} (mp : 0<M) (ap : 0<a) (am : a≤M) {s : Complex}
    (sp : 0<s.re) : etaDenominator s*eulerNumerator M a s=fourierNumerator M a s := by
  let D := fun w => etaDenominator w*eulerNumerator M a w-fourierNumerator M a w
  have analytic : AnalyticOn D (fun w => 0<w.re) := by
    intro w wp
    have L := (etaDenominator_analytic w).mul (eulerNumerator_analytic mp ap wp)
    have R := (fourierNumerator_analytic mp a w).mul_left (-1)
    have eq (t : Complex) : etaDenominator t*eulerNumerator M a t+(-1)*fourierNumerator M a t=D t := by dsimp only [D]; grind only
    simpa only [eq] using L.add R
  have loc : LocallyZeroAt D (ofReal 2) := by
    refine ⟨1,by grind only,fun w near => ?_⟩
    have co := (coordinates_le_cNorm (w-ofReal 2)).1.1
    rw [sub_re,ofReal_re] at co
    have eq := progression_fourier_right mp ap am (s:=w) (by grind only)
    dsimp only [D,eulerNumerator,fourierNumerator]; rw [eq]; grind only
  have eq := identity_on_halfPlane analytic (z:=ofReal 2) (by rw [ofReal_re]; grind only) loc s sp
  dsimp only [D] at eq; grind only

/-- Every positive arithmetic progression has an entire pole-scaled numerator.
Euler subtraction at the pole and additive Fourier acceleration on the left
agree in the intervening strip. -/
theorem analyticAt_continuedNumerator {M a : Nat} (mp : 0<M) (ap : 0<a) (am : a≤M) (s : Complex) :
    AnalyticAt (continuedNumerator M a) s := by
  classical
  by_cases good : 0<s.re
  · apply (eulerNumerator_analytic mp ap good).congrNear good
    intro w near
    have h := (coordinates_le_cNorm (w-s)).1.1
    rw [sub_re] at h
    rw [continuedNumerator,ite_eq_left (show 0<w.re by grind only)]
    rfl
  · have left : s.re<1 := by grind only
    have den := (etaDenominator_analytic s).inv (etaDenominator_ne_zero left)
    apply ((fourierNumerator_analytic mp a s).mul den).congrNear (R:=1-s.re) (by grind only)
    intro w near
    have up := (coordinates_le_cNorm (w-s)).1.2
    rw [sub_re] at up
    have wl : w.re<1 := by grind only
    rw [continuedNumerator]
    by_cases wp : 0<w.re
    · rw [ite_eq_left wp,←progression_fourier_agreement mp ap am wp]
      have cancel := Field.mul_inv_cancel (etaDenominator_ne_zero wl)
      change etaDenominator w*eulerNumerator M a w*(etaDenominator w)⁻¹=eulerNumerator M a w
      grind only
    · rw [ite_eq_right wp,Field.div_eq_mul_inv]

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem hurwitzNumerator_analytic_everywhere {M : Nat} (mp : 0<M) (c : Int → Complex) (s : Complex) :
    AnalyticAt (hurwitzNumerator M c) s := by
  have sum (L : List Nat) (h : ∀ j∈L, j<M) :
      AnalyticAt (fun w => listSum (fun j : Nat => c (j:Int)*continuedNumerator M (positiveResidue M j) w) L) s := by
    induction L with
    | nil => exact analyticAt_const 0 s
    | cons j L ih =>
      have p : 0<positiveResidue M j := by unfold positiveResidue; split <;> omega
      have b : positiveResidue M j≤M := by have m := h j (List.mem_cons_self ..); unfold positiveResidue; split <;> omega
      have term := (analyticAt_continuedNumerator mp p b s).mul_left (c j)
      exact term.add (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))
  exact (sum (List.range M) (fun _ => List.mem_range.mp)).mul (analyticAt_const ((M:Complex)⁻¹) s)

/-- The pole-regularized L-function of each Dirichlet character has a convergent
complex power series at every point of the plane. -/
theorem analyticAt_entireL {M : Nat} (mp : 0<M) (χ : DirichletChar M) (s : Complex) : AnalyticAt (entireL χ) s := by
  by_cases pos : 0<s.re
  · exact analyticAt_entireL_of_pos_re mp χ pos
  by_cases principal : χ=1
  · subst χ; rw [principalEntireL_eq_hurwitz mp]; exact hurwitzNumerator_analytic_everywhere mp _ s
  have ne : s≠1 := by intro h; rw [h,one_re] at pos; grind only
  have large : 0<cNorm (s-1) := by
    have nn := cNorm_nonneg (s-1)
    have e := (cNorm_eq_zero_iff (s-1)).mp
    grind only
  rw [entireL_eq_of_nonprincipal principal]
  apply ((hurwitzNumerator_analytic_everywhere mp χ s).div_linear ne).congrNear large
  intro w close
  have w1 : w≠1 := by
    intro e; subst w
    rw [show 1-s= -(s-1) by grind only,cNorm_neg] at close
    exact Preorder.lt_irrefl _ close
  rw [hurwitzNumerator_eq mp χ w1,CommSemiring.mul_comm,Field.div_eq_mul_inv,Semiring.mul_assoc,
    Field.mul_inv_cancel (show w-1≠0 by grind only),Semiring.mul_one]

/-- The local residue of the logarithmic derivative is the multiplicity of the zero. -/
theorem tendsto_sub_mul_logDeriv_entireL {M : Nat} (mp : 0<M) (χ : DirichletChar M) (s : Complex) :
    (analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0) ∧
    ∀ ε : Real, 0<ε → ∃ δ : Real, 0<δ ∧ ∀ w : Complex, w≠s → cNorm (w-s)<δ →
      cNorm ((w-s)*logDeriv (entireL χ) w-(analyticOrderNatAt (entireL χ) s : Complex))<ε := by
  have hol : AnalyticOn (entireL χ) (fun _ => True) := fun w _ => analyticAt_entireL mp χ w
  exact hol.tendsto_sub_mul_logDeriv (entireL_ne_zero_of_one_lt_re mp χ (s:=ofReal 2) (by rw [ofReal_re]; grind only)) s

/-- Removing local Euler factors under a change of modulus, throughout the
plane away from the principal pole. -/
theorem LFunction_changeLevel {N M : Nat} (hN : 0<N) (hM : 0<M) (incl : N∣M)
    (χ : DirichletChar N) (s : Complex) (hpole : χ≠1 ∨ s≠1) :
    dirichletL (χ.changeLevel incl) s = levelEulerProduct χ M s * dirichletL χ s := by
  by_cases pos : 0<s.re
  · exact LFunction_changeLevel_of_pos_re hN hM incl χ pos hpole
  let f := fun w => hurwitzNumerator M (χ.changeLevel incl) w-levelEulerProduct χ M w*hurwitzNumerator N χ w
  have an (w : Complex) : AnalyticAt f w := by
    have p := (levelEulerProduct_analytic χ M w).mul (hurwitzNumerator_analytic_everywhere hN χ w)
    have a := (hurwitzNumerator_analytic_everywhere hM (χ.changeLevel incl) w).add (p.mul_left (-1))
    have eq (v : Complex) : hurwitzNumerator M (χ.changeLevel incl) v+
        -1*(levelEulerProduct χ M v*hurwitzNumerator N χ v)=f v := by dsimp [f]; grind only
    simpa only [eq] using a
  have zero : LocallyZeroAt f (ofReal 2) := by
    refine ⟨1,by grind only,fun w near => ?_⟩
    have lo := (coordinates_le_cNorm (w-ofReal 2)).1.1
    rw [sub_re,ofReal_re] at lo
    dsimp only [f]; rw [hurwitzNumerator_changeLevel hN hM incl χ (by grind only : 0<w.re)]; grind only
  have eq := (identity_on_segment (w:=s) (fun t _ _ => an _) zero).value
  have ne : s≠1 := by intro e; rw [e,one_re] at pos; grind only
  dsimp only [f] at eq
  rw [hurwitzNumerator_eq hM _ ne,hurwitzNumerator_eq hN _ ne] at eq
  have inv := Field.mul_inv_cancel (show s-1≠0 by grind only)
  grind only

/-- The negative half-plane is computed by the entire alternating Lerch series. -/
theorem riemannZeta_eq_additiveLerch {s : Complex} (left : s.re≤0) :
    riemannZeta s=additiveLerch (-1) s/etaDenominator s := by
  classical
  have ne : s≠1 := by intro e; rw [e,one_re] at left; grind only
  have rest : fourierRest 1 1 s=0 := by
    change (if (0:Nat)=0 then (0:Complex) else _)+0=0
    rw [ite_eq_left rfl,Semiring.add_zero]
  unfold riemannZeta dirichletL periodicDirichletL
  rw [ite_eq_right (show ¬1<s.re by grind only),ite_eq_right ne]
  change (1*continuedNumerator 1 1 s+0)/1/(s-1)=_
  rw [continuedNumerator,ite_eq_right (show ¬0<s.re by grind only),fourierNumerator,rest,Semiring.mul_zero,
    Semiring.add_zero,Semiring.one_mul,Semiring.add_zero]
  have cancel := Field.mul_inv_cancel (show s-1≠0 by grind only)
  simp only [Field.div_eq_mul_inv,Field.inv_one,Semiring.mul_one]; grind only

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

private theorem diff_linear_product (f : Real → Complex) (n : Nat) (x : Real) :
    unitDifference (fun v => ofReal v*f v) (n+1) x =
      ofReal x*unitDifference f (n+1) x + ((n+1:Nat):Complex)*unitDifference f n (x+1) := by
  induction n generalizing x with
  | zero =>
    simp only [unitDifference,ofReal_add]
    change ((ofReal x+1)*f (x+1)-ofReal x*f x)=_
    grind only
  | succ n ih =>
    rw [unitDifference,ih,ih]
    simp only [unitDifference,ofReal_add,Semiring.natCast_succ]
    change (ofReal x+1)*_+_ - _ = _
    grind only

private theorem difference_monomial_zero {n r : Nat} (less : n<r) (x : Real) :
    unitDifference (fun v => (ofReal v)^n) r x = 0 := by
  induction n generalizing r x with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    have const (m : Nat) (y : Real) : unitDifference (fun _ : Real => (1:Complex)) (m+1) y=0 := by
      induction m generalizing y with
      | zero => change 1-1=0; grind only
      | succ m ih => rw [unitDifference,ih,ih]; grind only
    simpa only [Semiring.pow_zero] using const k x
  | succ n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    have eq : (fun v : Real => ofReal v^(n+1))= fun v => ofReal v*(ofReal v)^n := by
      funext v; rw [Semiring.pow_succ,CommSemiring.mul_comm]
    rw [eq,diff_linear_product,ih (by omega),ih (by omega)]
    grind only

private noncomputable def altPolynomial (f : Real → Complex) : Nat → Nat → Real → Complex
  | 0,_,_ => 0
  | r+1,i,x => (unitDifference f i x-altPolynomial f r (i+1) x)/2

private theorem alt_step (f : Real → Complex) (r i : Nat) (x : Real) :
    altPolynomial f r i (x+1)-altPolynomial f r i x=altPolynomial f r (i+1) x := by
  induction r generalizing i x with
  | zero => change 0-0=0; grind only
  | succ r ih =>
    simp only [altPolynomial,unitDifference]
    have h := ih (i+1) x
    grind only [Field.div_eq_mul_inv]

private theorem alt_zero_tail (f : Real → Complex) (r i : Nat)
    (zero : ∀ k, i≤k → ∀ v, unitDifference f k v=0) (x : Real) : altPolynomial f r i x=0 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [altPolynomial,zero i (by omega),ih (i+1) (fun k hk => zero k (by omega))]
    grind only [Field.div_eq_mul_inv]

private theorem alt_functional (f : Real → Complex) (r i : Nat)
    (van : ∀ x, unitDifference f (i+r) x=0) (x : Real) :
    altPolynomial f r i x+altPolynomial f r i (x+1)=unitDifference f i x := by
  induction r generalizing i with
  | zero => rw [Nat.add_zero] at van; rw [van]; exact Semiring.add_zero _
  | succ r ih =>
    have recStep := ih (i+1) (by simpa only [show i+1+r=i+(r+1) by omega] using van)
    rw [altPolynomial,altPolynomial]
    have d : unitDifference f (i+1) x=unitDifference f i (x+1)-unitDifference f i x := rfl
    have norm : (2:Complex)≠0 := by intro e; have h := congrArg re e; change (2:Real)=0 at h; grind only
    have inv := Field.mul_inv_cancel norm
    grind only [Field.div_eq_mul_inv]

private theorem diff_reflect (f : Real → Complex) (r : Nat) (x : Real) :
    unitDifference (fun t => f (1-t)) r x = (-1:Complex)^r*unitDifference f r (1-x-(r:Real)) := by
  induction r generalizing x with
  | zero => rw [Semiring.natCast_zero,Semiring.pow_zero,Semiring.one_mul,show 1-x-0=1-x by grind only]; rfl
  | succ r ih =>
    rw [unitDifference,ih,ih,Semiring.pow_succ,Semiring.natCast_succ]
    simp only [unitDifference]
    rw [show 1-(x+1)-(r:Real)=1-x-((r:Real)+1) by grind only,
      show 1-x-((r:Real)+1)+1=1-x-(r:Real) by grind only]
    grind only

private theorem altPolynomial_even_zero {m : Nat} (pos : 0<m) :
    altPolynomial (fun x : Real => (ofReal x)^(2*m)) (2*m+2) 0 1=0 := by
  have diff_sub (f g : Real → Complex) (r : Nat) (x : Real) :
      unitDifference (fun t => f t-g t) r x=unitDifference f r x-unitDifference g r x := by
    induction r generalizing x with
    | zero => rfl
    | succ r ih => rw [unitDifference,ih,ih]; simp only [unitDifference]; grind only
  have alt_diff (f : Real → Complex) (r i k : Nat) (x : Real) :
      unitDifference (altPolynomial f r i) k x=altPolynomial f r (i+k) x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [unitDifference,ih,ih,alt_step,Nat.add_assoc]
  let f := fun x : Real => (ofReal x)^(2*m)
  let R := 2*m+2
  let P := altPolynomial f R 0
  have poly (k : Nat) (hk : 2*m<k) (x : Real) : unitDifference f k x=0 := difference_monomial_zero hk x
  have recurrence (x : Real) : P x+P (x+1)=f x := alt_functional f R 0
    (fun v => poly _ (by dsimp only [R]; omega) v) x
  have reflected (x : Real) : f (-x)=f x := by
    have neg : ofReal (-x)=(-1)*ofReal x := by ton_prove
    dsimp only [f]; rw [neg,CommSemiring.mul_pow,show (-1:Complex)^(2*m)=1 from
      (show ∀ i : Nat, (-1:Complex)^(2*i)=1 by
        intro i; induction i with
        | zero => rw [Nat.mul_zero,Semiring.pow_zero]
        | succ i ih => rw [show 2*(i+1)=2*i+1+1 by omega,Semiring.pow_succ,Semiring.pow_succ,ih]; grind only) m,Semiring.one_mul]
  let D := fun x : Real => P x-P (1-x)
  have anti (x : Real) : D (x+1)= -D x := by
    have a := recurrence x; have b := recurrence (-x); rw [reflected] at b
    dsimp only [D]; rw [show 1-(x+1)= -x by grind only,show 1-x= -x+1 by grind only]; grind only
  have antiDiff (k : Nat) (x : Real) : unitDifference D k x=(-2:Complex)^k*D x := by
    induction k generalizing x with
    | zero => rw [Semiring.pow_zero,Semiring.one_mul]; rfl
    | succ k ih => rw [unitDifference,ih,ih,anti,Semiring.pow_succ]; grind only
  have trunc (x : Real) : unitDifference P R x=0 := by
    dsimp only [P]; rw [alt_diff]; apply alt_zero_tail
    intro k hk v; apply poly; dsimp only [R] at hk; omega
  have fin : unitDifference D R 1=0 := by
    dsimp only [D]; rw [diff_sub,diff_reflect,trunc,trunc]; grind only
  rw [antiDiff] at fin
  have nz : (-2:Complex)^R≠0 := by
    intro e; have ec := Field.of_pow_eq_zero _ _ e
    have h := congrArg re ec; change -(2:Real)=0 at h; grind only
  have d := (Field.of_mul_eq_zero fin).resolve_left nz
  change P 1-P (1-1)=0 at d
  rw [show (1:Real)-1=0 by grind only] at d
  have v := recurrence 0
  have f0 : f 0=0 := by
    obtain ⟨a,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*m≠0)
    change (0:Complex)^(2*m)=0
    rw [h,Semiring.pow_succ,Semiring.mul_zero]
  rw [AddCommMonoid.zero_add,f0] at v
  change P 1=0
  have two : (2:Complex)≠0 := by intro e; have h := congrArg re e; change (2:Real)=0 at h; grind only
  exact (Field.of_mul_eq_zero (show 2*P 1=0 by grind only)).resolve_left two

private theorem additiveLerch_neg_nat (m : Nat) :
    additiveLerch (-1) (-(m:Complex))=altPolynomial (fun x => ofReal x^m) (m+2) 0 1 := by
  have diff_congr_pos (f g : Real → Complex) (eq : ∀ x, 0<x → f x=g x)
      (r : Nat) (x : Real) (xp : 0<x) : unitDifference f r x=unitDifference g r x := by
    induction r generalizing x with
    | zero => exact eq x xp
    | succ r ih => rw [unitDifference,unitDifference,ih (x+1) (by grind only),ih x xp]
  let s := -(m:Complex)
  let r := m+2
  let f := fun x : Real => ofReal x^m
  have hn : cNorm (-(1:Complex))=1 := by rw [cNorm_neg,cNorm_one]
  have ne : -(1:Complex)≠1 := by intro e; have h := congrArg re e; change -(1:Real)=1 at h; grind only
  have cpow_eq (x : Real) (xp : 0<x) : cpow x (-s)=f x := by
    dsimp only [s,f]; rw [AddCommGroup.neg_neg]
    induction m with
    | zero => rw [Semiring.natCast_zero,cpow,Semiring.zero_mul,exp_zero,Semiring.pow_zero]
    | succ m ih => rw [Semiring.natCast_succ,cpow_add,ih,cpow,Semiring.one_mul,exp_ofReal,Real.exp_log xp,Semiring.pow_succ]
  have co (k : Nat) (x : Real) (xp : 0<x) : unitDifference (fun v => cpow v (-s)) k x=unitDifference f k x :=
    diff_congr_pos _ _ cpow_eq k x xp
  have wzero (n : Nat) : modeTerm (-1) r n s=0 := by
    unfold modeTerm
    rw [co r _ (by have := OrderedRing.natCast_nonneg (R:=Real) (a:=n); grind only),
      show unitDifference f r ((n:Real)+1)=0 from difference_monomial_zero (by dsimp only [r]; omega) _,
      Semiring.mul_zero]
  have vn : modeRow (-1) r s=0 := by rw [modeRow,funext wzero,hasSum_zero.tsum_eq]
  have unwind (k i : Nat) : modeUnwind (-1) s k i 0=altPolynomial f k i 1 := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [modeUnwind,ih,altPolynomial,modeStep,co i 1 (by grind only)]
      rw [show (1:Complex)- -1=2 by grind only]
      grind only [Field.div_eq_mul_inv]
  have right : 1<s.re+(r:Real) := by
    dsimp only [s,r]; rw [neg_re,Semiring.natCast_add]
    change 1< -(m:Real)+((m:Real)+2); grind only
  rw [additiveLerch_eq_patch hn ne r right,modePatch,vn,unwind]

/-- Abel continuation of the constant alternating sequence has value one half. -/
theorem additiveLerch_neg_one_zero : additiveLerch (-1) 0=1/2 := by
  have h := additiveLerch_neg_nat 0
  rw [Semiring.natCast_zero,AddCommGroup.neg_zero] at h
  rw [h]
  change (((ofReal 1)^0-(((ofReal (1+1))^0-(ofReal 1)^0)-0)/2)/2)=(1:Complex)/2
  grind only [Field.div_eq_mul_inv]

/-- Alternating even positive powers vanish under analytic continuation. -/
theorem additiveLerch_neg_one_neg_even (k : Nat) : additiveLerch (-1) (-2*((k:Complex)+1))=0 := by
  have cast : (-2:Complex)*((k:Complex)+1)= -((2*(k+1):Nat):Complex) := by
    rw [Semiring.natCast_mul,Semiring.natCast_succ k]; change _= -(2*((k:Complex)+1)); grind only
  rw [cast,additiveLerch_neg_nat]
  exact altPolynomial_even_zero (Nat.zero_lt_succ k)

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std

/-- The Fourier continuation gives the zeta value −1/2 at zero. -/
theorem riemannZeta_zero : riemannZeta 0=ofReal (-1/2) := by
  rw [riemannZeta_eq_additiveLerch (show (0:Complex).re≤0 by change (0:Real)≤0; exact IsPreorder.le_refl _),
    additiveLerch_neg_one_zero,etaDenominator,AddCommGroup.neg_zero,cpow,Semiring.zero_mul,exp_zero,
    Semiring.mul_one,show (1:Complex)-2= -1 by grind only]
  have cast : ofReal (-1/2 : Real) = (-1:Complex)/2 := by
    simp only [Field.div_eq_mul_inv,ofReal_mul,ofReal_inv]; rfl
  rw [cast,Field.div_eq_mul_inv,Field.inv_neg,Field.inv_one]; grind only [Field.div_eq_mul_inv]

/-- All negative even integers are trivial zeros of the analytic continuation. -/
theorem riemannZeta_neg_even (k : Nat) : riemannZeta (-2*((k:Complex)+1))=0 := by
  have kp := OrderedRing.natCast_nonneg (R:=Real) (a:=k)
  have hr : (-2*((k:Complex)+1)).re≤0 := by
    rw [mul_re,add_re,add_im]
    change -(2:Real)*((k:Real)+1)-(-0)*(0+0)≤0
    grind only
  rw [riemannZeta_eq_additiveLerch hr,additiveLerch_neg_one_neg_even,Field.div_eq_mul_inv,Semiring.zero_mul]

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

private theorem local_theta_kernel (j : Fin 2) {c : Nat → Complex} (hc : ∀ n, cNorm (c n)≤1) (s : Complex) :
    LocallyIntegrableIoi (fun t => cpow t (s-1)*gaussianTheta j c t) := by
  intro a b ap ab
  let r := a/2
  have rp : 0<r := by dsimp [r]; grind only
  have T := hasIntegralIoi_thetaMellinTail j hc rp s
  obtain ⟨I,hI⟩ := T.1 (a-r) (b-r) (by dsimp [r]; grind only) (by grind only)
  let f := fun t => cpow t (s-1)*gaussianTheta j c t
  let g := fun t => f (r+t)
  have hh : HasIntegralOn g (a+ -r) (b+ -r) I := hI
  have h := hh.translate (-r) ab
  refine ⟨I,?_⟩
  have eq (t : Real) : g (t+ -r)=f t := by dsimp only [g]; rw [show r+(t+ -r)=t by grind only]
  rwa [funext eq] at h

private noncomputable def primitiveThetaCompleted {q : Nat} (χ : DirichletChar q) (j : Fin 2) (r : Real) (s : Complex) :=
  thetaMellinTail j (fun n => χ (n:Int)) r s +
    (cpow (q:Real) (-s)*(-I)^j.val*gaussSum χ)*
      thetaMellinTail j (fun n => χ.conjugate (n:Int)) ((q:Real)⁻¹*r⁻¹) (1-s)

/-- The full primitive nonprincipal theta integral is the sum of two entire upper-tail integrals. -/
theorem hasIntegralIoi_primitiveTheta_split {q : Nat} (hq : 1<q) (χ : DirichletChar q) (prim : χ.IsPrimitive)
    (j : Fin 2) (parity : χ (-1)=(-1)^j.val) {r : Real} (rp : 0<r) (s : Complex) :
    HasIntegralIoi (fun t => cpow t (s-1)*gaussianTheta j (fun n => χ (n:Int)) t)
      (thetaMellinTail j (fun n => χ (n:Int)) r s +
        (cpow (q:Real) (-s)*(-I)^j.val*gaussSum χ)*thetaMellinTail j (fun n => χ.conjugate (n:Int)) ((q:Real)⁻¹*r⁻¹) (1-s)) := by
  have qpos : 0<q := by omega
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr qpos)
  have Cp := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr qp) (Field.IsOrdered.inv_pos_iff.mpr rp)
  apply hasIntegralIoi_split_inversion qp rp (local_theta_kernel j (fun n => χ.norm_le_one qpos (n:Int)) s)
    (hasIntegralIoi_thetaMellinTail j (fun n => χ.norm_le_one qpos (n:Int)) rp s)
  have h := (hasIntegralIoi_thetaMellinTail j (fun n => χ.conjugate.norm_le_one qpos (n:Int)) Cp (1-s)).mul_left
    (cpow (q:Real) (-s)*(-I)^j.val*gaussSum χ)
  apply h.congr_pos
  intro t tp; exact (primitive_theta_mellin_substitution hq χ prim j parity s (show 0<(q:Real)⁻¹*r⁻¹+t by grind only)).symm

private theorem primitiveThetaCompleted_analytic {q : Nat} (hq : 0<q) (χ : DirichletChar q) (j : Fin 2) {r : Real} (rp : 0<r)
    (s : Complex) : AnalyticAt (primitiveThetaCompleted χ j r) s := by
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hq)
  have Cp := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr qp) (Field.IsOrdered.inv_pos_iff.mpr rp)
  let l := ofReal (Real.log (q:Real))
  have a := (analyticAt_exp ((-l)*s+0)).comp_affine (-l) 0
  have A : AnalyticAt (fun w => cpow (q:Real) (-w)) s := by
    have eq (w : Complex) : exp ((-l)*w+0)=cpow (q:Real) (-w) := by dsimp only [cpow,l]; congr 1; grind only
    rwa [funext eq] at a
  have b := (analyticAt_thetaMellinTail j (fun n => χ.conjugate.norm_le_one hq (n:Int)) Cp ((-1)*s+1)).comp_affine (-1) 1
  have B : AnalyticAt (fun w => thetaMellinTail j (fun n => χ.conjugate (n:Int)) ((q:Real)⁻¹*r⁻¹) (1-w)) s := by
    have eq (w : Complex) : (-1)*w+1=1-w := by grind only
    simpa only [eq] using b
  exact (analyticAt_thetaMellinTail j (fun n => χ.norm_le_one hq (n:Int)) rp s).add
    (((A.mul (analyticAt_const ((-I)^j.val) s)).mul (analyticAt_const (gaussSum χ) s)).mul B)

private theorem primitive_nonprincipal_of_one_lt {q : Nat} (hq : 1<q) (χ : DirichletChar q) (prim : χ.IsPrimitive) : χ≠1 := by
  intro eq; subst χ
  have e := prim 1 ⟨Nat.one_dvd _,1,by
    apply DirichletChar.ext; intro a
    simp only [DirichletChar.changeLevel_apply,DirichletChar.one_apply]
    rw [ite_eq_left (show a.natAbs.Coprime 1 by simp)]
    ⟩
  omega

private theorem analytic_equal_on_right {f g : Complex → Complex} (hF : AnalyticOn f (fun z => 0<z.re))
    (hG : AnalyticOn g (fun z => 0<z.re)) (right : ∀ z : Complex, 1<z.re → f z=g z) :
    ∀ z : Complex, 0<z.re → f z=g z := by
  let D := fun z => f z+(-1)*g z
  have analytic : AnalyticOn D (fun z => 0<z.re) := fun z p => (hF z p).add ((hG z p).mul_left (-1))
  have vanish : LocallyZeroAt D (ofReal 2) := by
    refine ⟨1/2,by grind only,fun w h => ?_⟩
    have coord := (coordinates_le_cNorm (w-ofReal 2)).1.1
    rw [sub_re,ofReal_re] at coord
    dsimp only [D]; rw [right w (by grind only)]; grind only
  intro z p
  have eq := identity_on_halfPlane analytic (z:=ofReal 2) (show (0:Real)<2 by grind only) vanish z p
  dsimp only [D] at eq; grind only

/-- On the entire positive half-plane the primitive theta Mellin integral equals
    the Gaussian Mellin factor times the actual continued Dirichlet L-function. -/
theorem mellin_gaussianTheta_primitive {q : Nat} (hq : 1<q) (χ : DirichletChar q) (prim : χ.IsPrimitive)
    (j : Fin 2) (parity : χ (-1)=(-1)^j.val) {s : Complex} (sp : 0<s.re) :
    HasIntegralIoi (fun t => cpow t (s-1)*gaussianTheta j (fun n => χ (n:Int)) t)
      (gaussianMellin j s*dirichletL χ s) := by
  have qpos : 0<q := by omega
  have hx := primitive_nonprincipal_of_one_lt hq χ prim
  have hp := show (0:Real)<1 by grind only
  let F := primitiveThetaCompleted χ j 1
  let G := fun w => gaussianMellin j w*dirichletL χ w
  have a : AnalyticOn F (fun z => 0<z.re) := fun w _ => primitiveThetaCompleted_analytic qpos χ j hp w
  have b : AnalyticOn G (fun z => 0<z.re) := by
    intro w p
    have L := analyticAt_entireL_of_pos_re qpos χ p
    rw [entireL_eq_of_nonprincipal hx] at L
    exact (analyticAt_gaussianMellin j p).mul L
  have split (w : Complex) : HasIntegralIoi (fun t => cpow t (w-1)*gaussianTheta j (fun n => χ (n:Int)) t) (F w) :=
    hasIntegralIoi_primitiveTheta_split hq χ prim j parity hp w
  have eq := analytic_equal_on_right a b (fun w p => by
    have H := mellin_gaussianTheta (fun n => χ.norm_le_one qpos (n:Int)) j p
    dsimp only [G]; rw [dirichletL_eq_dirichletSeries χ p]; exact (split w).unique H) s sp
  have H := split s
  rwa [eq] at H

private theorem conjugate_primitive {q : Nat} (χ : DirichletChar q) (prim : χ.IsPrimitive) : χ.conjugate.IsPrimitive := by
  intro d h
  obtain ⟨dv,ψ,eq⟩ := h
  apply prim d
  refine ⟨dv,ψ.conjugate,?_⟩
  apply DirichletChar.ext; intro n
  have v := congrArg (fun σ : DirichletChar q => σ n) eq
  change DirichletChar.changeLevel dv ψ n=conj (χ n) at v
  rw [DirichletChar.changeLevel_apply] at v ⊢
  by_cases p : n.natAbs.Coprime q
  · rw [ite_eq_left p] at v ⊢
    change conj (ψ n)=χ n
    rw [v,conj_conj]
  · rw [ite_eq_right p,χ.zero_of_nonunit n p]

private theorem character_parity {q : Nat} (χ : DirichletChar q) : ∃ j : Fin 2, χ (-1)=(-1)^j.val := by
  have m := χ.map_mul (-1) (-1)
  rw [show (-1:Int)*(-1)=1 by decide,χ.map_one] at m
  have h : (χ (-1)-1)*(χ (-1)+1)=0 := by grind only
  rcases Field.of_mul_eq_zero h with a|a
  · refine ⟨0,?_⟩; change _=(-1:Complex)^0; rw [Semiring.pow_zero]; grind only
  · refine ⟨1,?_⟩; change _=(-1:Complex)^1; rw [Semiring.pow_one]; grind only

/-- Zeros in the open critical strip reflect to zeros of the primitive conjugate character. -/
theorem primitive_dirichletL_one_sub_eq_zero {q : Nat} (hq : 1<q) (χ : DirichletChar q) (prim : χ.IsPrimitive)
    {s : Complex} (sp : 0<s.re) (s1 : s.re<1) (van : dirichletL χ s=0) : dirichletL χ.conjugate (1-s)=0 := by
  obtain ⟨j,p⟩ := character_parity χ
  have pc : χ.conjugate (-1)=(-1)^j.val := by
    change conj (χ (-1))=_
    rw [p]
    have cases : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
    rcases cases with z|o
    · rw [z,Semiring.pow_zero]; ton_prove
    · rw [o,Semiring.pow_one]; ton_prove
  have pos : 0<(1-s).re := by rw [sub_re,one_re]; grind only
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (show 0<q by omega))
  have T := (mellin_gaussianTheta_primitive hq χ prim j p sp).inv_mul qp
  have H := (mellin_gaussianTheta_primitive hq χ.conjugate (conjugate_primitive χ prim) j pc pos).mul_left
    (cpow (q:Real) (-s)*(-I)^j.val*gaussSum χ)
  have eq := (T.congr_pos (fun y yp => primitive_theta_mellin_substitution hq χ prim j p s yp)).unique H
  rw [van,Semiring.mul_zero] at eq
  have C : cpow (q:Real) (-s)≠0 := by
    intro e; have h := congrArg cNorm e
    rw [cNorm_cpow qp,cNorm_zero] at h
    exact Preorder.ne_of_gt (Real.rpow_pos qp _) h
  have Ipow : (-I)^j.val≠0 := by
    intro h; have e := Field.of_pow_eq_zero _ _ h
    have c := congrArg Complex.im e
    change -1=(0:Real) at c; grind only
  have gs : gaussSum χ≠0 := by
    intro e
    have h := norm_gaussSum_of_isPrimitive (show 0<q by omega) χ prim
    rw [e,cNorm_zero] at h
    have sq := Real.sqrt_sq (Preorder.le_of_lt qp)
    rw [←h] at sq; grind only
  have factor : cpow (q:Real) (-s)*(-I)^j.val*gaussSum χ≠0 := fun e =>
    (Field.of_mul_eq_zero e).elim (fun v => (Field.of_mul_eq_zero v).elim C Ipow) gs
  exact (Field.of_mul_eq_zero ((Field.of_mul_eq_zero eq.symm).resolve_left factor)).resolve_left (gaussianMellin_ne_zero j pos)

private noncomputable def zetaThetaTail := thetaMellinTail 0 (fun _ => 1) 1

private theorem zeta_theta_factorization_right {s : Complex} (sr : 1<s.re) :
    gaussianMellin 0 s*riemannZeta s =
      zetaThetaTail s+zetaThetaTail (1-s)+(1/2)*(-((1-s)⁻¹)+(-1)*(-((-s)⁻¹))) := by
  let θ := gaussianTheta 0 (fun _ => 1)
  have hc (n : Nat) : cNorm (1:Complex)≤1 := by rw [cNorm_one]; exact IsPreorder.le_refl _
  have p := show (0:Real)<1 by grind only
  have neg₁ : (1-s).re<0 := by rw [sub_re,one_re]; grind only
  have neg₂ : (-s).re<0 := by rw [neg_re]; grind only
  have upper := hasIntegralIoi_thetaMellinTail 0 hc p s
  have dual := hasIntegralIoi_thetaMellinTail 0 hc p (1-s)
  have A := hasIntegralIoi_cpow_one_add neg₁
  have B := (hasIntegralIoi_cpow_one_add neg₂).mul_left (-1)
  have lower := dual.add ((A.add B).mul_left (1/2))
  change HasIntegralIoi _ (zetaThetaTail (1-s)+(1/2)*(-((1-s)⁻¹)+(-1)*(-((-s)⁻¹)))) at lower
  have lit : HasIntegralIoi (fun t => ofReal ((1+t)⁻¹*(1+t)⁻¹)*
      (cpow (1+t)⁻¹ (s-1)*θ (1+t)⁻¹)) (zetaThetaTail (1-s)+(1/2)*(-((1-s)⁻¹)+(-1)*(-((-s)⁻¹)))) := by
    apply lower.congr_pos
    intro t tp
    have e := zetaTheta_substitution s (show 0<1+t by grind only)
    change cpow (1+t) (1-s-1)*θ (1+t)+(1/2)*(cpow (1+t) (1-s-1)+(-1)*cpow (1+t) (-s-1))=_
    change _=cpow (1+t) (1-s-1)*θ (1+t)+(1/2)*(cpow (1+t) (-s)-cpow (1+t) (-s-1)) at e
    rw [e,show 1-s-1= -s by grind only]; grind only
  have L : HasIntegralIoi (fun t => ofReal ((1:Real)⁻¹*((1:Real)⁻¹*(1:Real)⁻¹+t)⁻¹*((1:Real)⁻¹*(1:Real)⁻¹+t)⁻¹)*
      (cpow ((1:Real)⁻¹*((1:Real)⁻¹*(1:Real)⁻¹+t)⁻¹) (s-1)*θ ((1:Real)⁻¹*((1:Real)⁻¹*(1:Real)⁻¹+t)⁻¹))) (zetaThetaTail (1-s)+(1/2)*(-((1-s)⁻¹)+(-1)*(-((-s)⁻¹)))) := by
    simpa only [Field.inv_one,Semiring.one_mul] using lit
  have split := hasIntegralIoi_split_inversion p p (local_theta_kernel 0 hc s) upper L
  have dir := mellin_gaussianTheta hc 0 sr
  have value := dir.unique split
  have one (n : Nat) : (1:DirichletChar 1) (n:Int)=1 := by rw [DirichletChar.one_apply,ite_eq_left (by simp)]
  rw [riemannZeta,dirichletL_eq_dirichletSeries _ sr,funext one]
  change gaussianMellin 0 s*dirichletSeries (fun _ => 1) s=zetaThetaTail s+_ at value
  rw [value]; grind only

/-- A symmetric theta formula for the pole-cleared completed zeta function. -/
theorem zeta_completed_theta_identity {s : Complex} (sp : 0<s.re) :
    s*gaussianMellin 0 s*entireL (1:DirichletChar 1) s =
      s*(s-1)*(thetaMellinTail 0 (fun _ => 1) 1 s+thetaMellinTail 0 (fun _ => 1) 1 (1-s))+1/2 := by
  let F := fun w : Complex => w*gaussianMellin 0 w*entireL (1:DirichletChar 1) w
  let G := fun w : Complex => w*(w-1)*(zetaThetaTail w+zetaThetaTail (1-w))+1/2
  have a : AnalyticOn F (fun z => 0<z.re) := fun w p =>
    ((analyticAt_id w).mul (analyticAt_gaussianMellin 0 p)).mul (analyticAt_entireL_of_pos_re (by decide) _ p)
  have hb (w : Complex) : AnalyticAt zetaThetaTail w := analyticAt_thetaMellinTail 0 (fun _ => by rw [cNorm_one]; exact IsPreorder.le_refl _) (by grind only) w
  have b : AnalyticOn G (fun z => 0<z.re) := by
    intro w _
    have h := (hb ((-1)*w+1)).comp_affine (-1) 1
    have rev : AnalyticAt (fun v => zetaThetaTail (1-v)) w := by
      simpa only [show ∀ v : Complex, (-1)*v+1=1-v by intro v; grind only] using h
    exact (((analyticAt_id w).mul ((analyticAt_id w).add (analyticAt_const (-1) w))).mul ((hb w).add rev)).add (analyticAt_const (1/2) w)
  apply analytic_equal_on_right a b _ s sp
  intro w wp
  have wn : w≠0 := by intro e; rw [e,zero_re] at wp; grind only
  have w1 : w≠1 := by intro e; rw [e,one_re] at wp; grind only
  have s0 : -w≠0 := by intro e; apply wn; grind only
  have s1 : 1-w≠0 := by intro e; apply w1; grind only
  have a0 := Field.mul_inv_cancel s0; have a1 := Field.mul_inv_cancel s1
  have fact := zeta_theta_factorization_right wp
  change gaussianMellin 0 w*dirichletL (1:DirichletChar 1) w=_ at fact
  dsimp only [F,G]; rw [entireL_principal_eq w1]
  grind only

/-- Reflection across the critical line for the completed zeta function. -/
theorem zeta_completed_reflection_of_strip {s : Complex} (sp : 0<s.re) (s1 : s.re<1) :
    gaussianMellin 0 s*riemannZeta s=gaussianMellin 0 (1-s)*riemannZeta (1-s) := by
  have tpos : 0<(1-s).re := by rw [sub_re,one_re]; grind only
  have a := zeta_completed_theta_identity sp
  have b := zeta_completed_theta_identity tpos
  have sn : s≠1 := by intro e; rw [e,one_re] at s1; grind only
  have tn : 1-s≠1 := by
    intro e
    have v : s=0 := by grind only
    rw [v,zero_re] at sp; grind only
  have nz : s≠0 := by intro e; rw [e,zero_re] at sp; grind only
  have diff : s-1≠0 := by intro e; apply sn; grind only
  rw [entireL_principal_eq sn] at a; rw [entireL_principal_eq tn,show 1-(1-s)=s by grind only] at b
  have h₁ := Field.mul_inv_cancel nz; have h₂ := Field.mul_inv_cancel diff
  change gaussianMellin 0 s*dirichletL (1:DirichletChar 1) s=gaussianMellin 0 (1-s)*dirichletL (1:DirichletChar 1) (1-s)
  grind only

theorem riemannZeta_one_sub_eq_zero_of_strip {s : Complex} (sp : 0<s.re) (s1 : s.re<1) (h : riemannZeta s=0) :
    riemannZeta (1-s)=0 := by
  have e := zeta_completed_reflection_of_strip sp s1
  rw [h,Semiring.mul_zero] at e
  exact (Field.of_mul_eq_zero e.symm).resolve_left (gaussianMellin_ne_zero 0 (show 0<(1-s).re by rw [sub_re,one_re]; grind only))

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators Kernel.Analysis

private theorem theta_half_root {x : Real} (xp : 0<x) : Real.sqrt x=x^((1:Real)/2) := by
  let a := x^((1:Real)/2)
  have ap : 0<a := Real.rpow_pos xp _
  have sq : a*a=x := by
    dsimp only [a]; rw [←Real.rpow_add xp,show (1:Real)/2+1/2=1 by grind only,
      Real.rpow_of_pos xp,Semiring.one_mul,Real.exp_log xp]
  have rs := Real.sqrt_sq (Preorder.le_of_lt xp)
  have rp := Real.sqrt_nonneg x
  have prod : (Real.sqrt x-a)*(Real.sqrt x+a)=0 := by grind only
  exact (Field.of_mul_eq_zero prod).elim (fun _ => by change Real.sqrt x=a; grind only) (fun _ => by grind only)

private theorem theta_half_kernel (j : Fin 2) (c : Nat → Complex) {s : Complex} (hs : s.re=1/2)
    {x : Real} (xp : 0<x) :
    cNorm (cpow x (s-1)*gaussianTheta j c x)=cNorm (gaussianTheta j c x)/Real.sqrt x := by
  rw [cNorm_mul,cNorm_cpow xp,sub_re,one_re,hs,theta_half_root xp,Real.rpow_of_pos xp,Real.rpow_of_pos xp,
    Field.div_eq_mul_inv (cNorm _) _,←Real.exp_neg,show (1/2-1)*Real.log x= -(1/2*Real.log x) by grind only,CommSemiring.mul_comm]

/-- The integral controlling the critical-line tail is absolutely convergent. -/
theorem hasIntegralIoi_thetaTailIntegral (j : Fin 2) {c : Nat → Complex} (hc : ∀ n,cNorm (c n)≤1)
    {r : Real} (rp : 0<r) :
    ∃ J : Complex, HasIntegralIoi (fun t=>ofReal (cNorm (gaussianTheta j c (r+t))/Real.sqrt (r+t))) J ∧
      thetaTailIntegral j c r=J.re := by
  let s := ofReal ((1:Real)/2)
  let F (t : Real) := cpow (r+t) (s-1)*gaussianTheta j c (r+t)
  have uc : locallyUC_on_pos (fun t=>gaussianTheta j c (r+t)) := @tail_gaussian_uc j c hc (gaussianTheta_uniformOn j hc) r rp
  obtain ⟨D,_,db⟩ := tail_dom (j:=j) rp (Real.abs_nonneg (s-1).re) hc
  have dom (t : Real) (tp : 0<t) : cNorm (ofReal (cNorm (F t)))≤D*Real.exp (-(t/2)) := by
    rw [cNorm_ofReal_nonneg (cNorm_nonneg _)]
    exact tail_dom_weak (cNorm_nonneg _) (by have := Real.abs_nonneg (Real.log (r+t)); grind only : 0≤2*Real.abs (Real.log (r+t))) (db s (Std.le_refl _) t tp)
  obtain ⟨J,hJ⟩ := integrableIoi_of_dominated (f:=fun t=>ofReal (cNorm (F t)))
    (fun a b ap ab=>((tail_cpow_uc rp ap (s-1)).mul (uc ap ab)).norm.integrable ab)
    (show IntegrableIoi (fun t=>ofReal (D*Real.exp (-(t/2)))) from ⟨_,tail_exp_integrable⟩) dom
  have H := HasIntegralIoi.congr_pos hJ (g:=fun t=>ofReal (cNorm (gaussianTheta j c (r+t))/Real.sqrt (r+t))) (fun t tp=>
    congrArg ofReal (theta_half_kernel j c (s:=s) rfl (by grind only : 0<r+t)))
  exact ⟨J,H,congrArg Complex.re H.intIoi_eq⟩

theorem norm_thetaMellinTail_half (j : Fin 2) {c : Nat → Complex} (hc : ∀ n,cNorm (c n)≤1)
    {r : Real} (rp : 0<r) {s : Complex} (hs : s.re=1/2) : cNorm (thetaMellinTail j c r s)≤thetaTailIntegral j c r := by
  obtain ⟨J,hJ,rJ⟩ := hasIntegralIoi_thetaTailIntegral j hc rp
  rw [rJ]
  exact (hasIntegralIoi_thetaMellinTail j hc rp s).norm_le_of_bound hJ (fun t tp=>
    Std.le_of_eq (theta_half_kernel j c hs (by grind only : 0<r+t)))

private theorem missing_initial_piece {f : Real → Complex} {A B : Complex} {r K : Real}
    (rp : 0<r) (all : HasIntegralIoi f A) (tail : HasIntegralIoi (fun t=>f (r+t)) B)
    (bound : ∀ t, 0<t → cNorm (f t)≤K) : cNorm (A-B)≤K*r := by
  apply Classical.byContradiction; intro failed
  have gt : K*r<cNorm (A-B) := by grind only
  let e := (cNorm (A-B)-K*r)/4
  have ep : 0<e := by dsimp [e]; grind only
  obtain ⟨u,U,up,uU,convA⟩ := all.2 e ep
  obtain ⟨v,V,vp,vV,convB⟩ := tail.2 e ep
  obtain ⟨a,ap,au,av⟩ := common_radius up vp
  let b := U+V+r
  have high : U≤r+b := by dsimp [b]; grind only
  have high' : V≤b := by dsimp [b]; grind only
  have ab : a≤b := by dsimp [b]; grind only
  obtain ⟨I,hI⟩ := all.1 a (r+a) ap (by grind only)
  obtain ⟨J,hJ⟩ := all.1 (r+a) (r+b) (by grind only) (by grind only)
  obtain ⟨W,hW⟩ := all.1 a (r+b) ap (by grind only)
  have translated : HasIntegralOn (fun t=>f (r+t)) a b J := by
    have H : HasIntegralOn f (a+r) (b+r) J := by simpa only [AddCommMonoid.add_comm a r,AddCommMonoid.add_comm b r] using hJ
    simpa only [AddCommMonoid.add_comm r] using HasIntegralOn.translate r ab H
  have c1 := convA a (r+b) ap au high W hW
  have c2 := convB a b ap av high' J translated
  have split := hI.endpoint_add hJ hW
  have cap := hI.norm_le_of_bound (hasIntegralOn_const (show a≤r+a by grind only) (ofReal K))
    (fun t ht=>bound t (Preorder.lt_of_lt_of_le ap ht))
  rw [← ofReal_mul,ofReal_re] at cap
  have l := cNorm_add_le (-(W-A)) I
  have h := cNorm_add_le (-(W-A)+I) (J-B)
  rw [cNorm_neg] at l
  rw [show -(W-A)+I+(J-B)=A-B by grind only] at h
  dsimp only [e] at c1 c2; grind only

private theorem theta_two_kernel (j : Fin 2) {c : Nat → Complex} (hc : ∀ n,cNorm (c n)≤1)
    {s : Complex} (hs : s.re=2) (x : Real) (xp : 0<x) :
    cNorm (cpow x (s-1)*gaussianTheta j c x)≤3*Real.exp (-x) := by
  rw [cNorm_mul,cNorm_cpow xp,sub_re,one_re,hs,show (2:Real)-1=1 by grind only,Real.rpow_of_pos xp,Semiring.one_mul,Real.exp_log xp]
  have b := OrderedRing.mul_le_mul_of_nonneg_left (summable_and_norm_gaussianTheta_le j hc xp).2 (Std.le_of_lt xp)
  rw [CommSemiring.mul_comm x (3*Real.exp (-x)/x),Field.div_mul_cancel (Preorder.ne_of_gt xp)] at b
  exact b

theorem thetaMellinTail_two_bounds (j : Fin 2) {c : Nat → Complex} (hc : ∀ n,cNorm (c n)≤1)
    {r : Real} (rp : 0<r) {s : Complex} (hs : s.re=2) :
    cNorm (gaussianMellin j s*dirichletSeries c s)≤3 ∧
    cNorm (gaussianMellin j s*dirichletSeries c s-thetaMellinTail j c r s)≤3*r := by
  have h := mellin_gaussianTheta hc j (by rw [hs]; grind only : 1<s.re)
  have major := (hasIntegralIoi_real_exp_neg_mul (by grind only : (0:Real)<1)).mul_left (ofReal 3)
  simp only [Semiring.one_mul,Field.inv_one,←ofReal_mul,Semiring.mul_one] at major
  refine ⟨h.norm_le_of_bound major (theta_two_kernel j hc hs),missing_initial_piece rp h (hasIntegralIoi_thetaMellinTail j hc rp s) ?_⟩
  intro t tp
  have exp := Real.exp_mono (show -t≤0 by grind only); rw [Real.exp_zero] at exp
  have step := theta_two_kernel j hc hs t tp
  grind only

theorem bounded_thetaMellinTail_of_abs (j : Fin 2) {c : Nat → Complex} (hc : ∀ n,cNorm (c n)≤1)
    {r M : Real} (rp : 0<r) (mp : 0≤M) :
    ∃ B : Real, ∀ s : Complex, Real.abs (s-1).re≤M → cNorm (thetaMellinTail j c r s)≤B := by
  obtain ⟨D,_,db⟩ := tail_dom (j:=j) rp mp hc
  refine ⟨D*2,fun s hs=>?_⟩
  apply (hasIntegralIoi_thetaMellinTail j hc rp s).norm_le_of_bound (tail_exp_integrable (D:=D))
  intro t tp; exact tail_dom_weak (cNorm_nonneg _) (by have := Real.abs_nonneg (Real.log (r+t)); grind only : 0≤2*Real.abs (Real.log (r+t))) (db s hs t tp)

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

theorem DirichletChar.conjugate_changeLevel {d M : Nat} (incl : d∣M) (χ : DirichletChar d) :
    (χ.changeLevel incl).conjugate=χ.conjugate.changeLevel incl := by
  apply DirichletChar.ext; intro a
  change conj (χ.changeLevel incl a)=(χ.conjugate.changeLevel incl) a
  rw [DirichletChar.changeLevel_apply,DirichletChar.changeLevel_apply]
  by_cases p : a.natAbs.Coprime M
  · rw [ite_eq_left p,ite_eq_left p]; rfl
  · rw [ite_eq_right p,ite_eq_right p]; ton_prove

/-- A zero of any primitive or induced Dirichlet character in the open critical
    strip reflects to a zero of its conjugate character. -/
theorem LFunction_one_sub_eq_zero {M : Nat} (hm : 0<M) (χ : DirichletChar M) {s : Complex}
    (sp : 0<s.re) (s1 : s.re<1) (zero : dirichletL χ s=0) : dirichletL χ.conjugate (1-s)=0 := by
  obtain ⟨d,dv,ψ,prim,eq⟩ : ∃ d : Nat, ∃ dv : d∣M, ∃ ψ : DirichletChar d, ψ.IsPrimitive ∧ ψ.changeLevel dv=χ := by
    obtain ⟨dv,ψ,prim,eq⟩ := χ.exists_isPrimitive_changeLevel_eq
    exact ⟨_,dv,ψ,prim,eq⟩
  have dp : 0<d := by
    by_cases dz : d=0
    · subst d; have e : M=0 := Nat.zero_dvd.mp dv; omega
    · omega
  have sn : s≠1 := by intro e; rw [e,one_re] at s1; grind only
  have tp : 0<(1-s).re := by rw [sub_re,one_re]; grind only
  have tn : 1-s≠1 := by
    intro e; have h := congrArg Complex.re e; rw [sub_re,one_re] at h; grind only
  rw [←eq,LFunction_changeLevel_of_pos_re dp hm dv ψ sp (Or.inr sn)] at zero
  have van := (Field.of_mul_eq_zero zero).resolve_left (prod_euler_factor_ne_zero dp ψ (Preorder.ne_of_gt sp))
  have reflect : dirichletL ψ.conjugate (1-s)=0 := by
    by_cases d1 : d=1
    · subst d; rw [ψ.level_one] at van ⊢
      have eqc : (1:DirichletChar 1).conjugate=1 := DirichletChar.level_one _
      rw [eqc]; exact riemannZeta_one_sub_eq_zero_of_strip sp s1 van
    · exact primitive_dirichletL_one_sub_eq_zero (by omega) ψ prim sp s1 van
  rw [←eq,DirichletChar.conjugate_changeLevel,LFunction_changeLevel_of_pos_re dp hm dv ψ.conjugate tp (Or.inr tn),
    reflect,Semiring.mul_zero]

end RH.GRH
namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis

private noncomputable def gaussMomentTerm (j : Fin 2) (s : Complex) (x : Real) :=
  cpow x (s-1)*ofReal (gaussianMonomial j x)

private theorem cexp_integer_real_multiple (t : Real) (m : Nat) :
    exp (ofReal (m:Real)*ofReal t)=ofReal (Real.exp t)^m := by
  induction m with
  | zero => rw [Semiring.natCast_zero,show ofReal 0=0 from rfl,Semiring.zero_mul,exp_zero,Semiring.pow_zero]
  | succ m ih => rw [Semiring.natCast_succ,ofReal_add,show ofReal 1=1 from rfl,Semiring.right_distrib,Semiring.one_mul,
      exp_add,ih,exp_ofReal,Semiring.pow_succ]

private theorem gaussianScale_change (j : Fin 2) {s : Complex} (sp : 0<s.re) (v : Real) :
    let h := Real.pi*(Real.exp (2*v)-1)
    let a := s+ofReal (j.val:Real)
    HasIntegralIoi (fun x => gaussMomentTerm j s x * ofReal (Real.exp (-(h*x^2))))
      (exp (-(a*ofReal v))*gaussianMellin j s) := by
  let h := Real.pi*(Real.exp (2*v)-1)
  let a := s+ofReal (j.val:Real)
  let u := Real.exp v
  have up : 0<u := Real.exp_pos _
  have int := ((hasIntegralIoi_gaussianMellin sp j).comp_pos_scale up).mul_left (exp (-(a*ofReal v)))
  apply HasIntegralIoi.congr_pos int
  intro x xp
  have sq : u^2=Real.exp (2*v) := by dsimp only [u]; rw [show 2*v=v+v by grind only,Real.exp_add]; grind only
  have p : cpow u (s-1)=exp ((s-1)*ofReal v) := by unfold cpow u; rw [Real.log_exp]
  have factor : ofReal u*cpow u (s-1)*ofReal (u^j.val)=exp (a*ofReal v) := by
    rw [p,ofReal_pow,←cexp_integer_real_multiple,←exp_ofReal,←exp_add,←exp_add]
    unfold a; congr 1; grind only
  have ex : Real.exp (-Real.pi*(u*x)^2) = Real.exp (-Real.pi*x^2)*Real.exp (-(h*x^2)) := by
    rw [←Real.exp_add,CommSemiring.mul_pow,sq]; unfold h; congr 1; grind only
  have cancel : exp (-(a*ofReal v))*exp (a*ofReal v)=1 := by rw [←exp_add,show -(a*ofReal v)+a*ofReal v=0 by grind only,exp_zero]
  change exp (-(a*ofReal v))*(ofReal u*(cpow (u*x) (s-1)*ofReal (gaussianMonomial j (u*x))))=
    gaussMomentTerm j s x*ofReal (Real.exp (-(h*x^2)))
  rw [cpow_mul_base up xp,gaussMomentTerm,gaussianMonomial,gaussianMonomial,ex,CommSemiring.mul_pow]
  simp only [ofReal_mul]
  rw [←factor] at cancel
  grind only

private theorem momentTerm_shift (j : Fin 2) (s : Complex) (m : Nat) {x : Real} (xp : 0<x) :
    gaussMomentTerm j (s+(m:Complex)) x = gaussMomentTerm j s x * ofReal (x^m) := by
  have p (k : Nat) : cpow x (k:Complex)=ofReal (x^k) := by
    induction k with
    | zero => rw [Semiring.natCast_zero,cpow,Semiring.zero_mul,exp_zero,Semiring.pow_zero]; rfl
    | succ k ih => rw [Semiring.natCast_succ,cpow_add,ih,cpow,Semiring.one_mul,exp_ofReal,Real.exp_log xp,Semiring.pow_succ,ofReal_mul]
  unfold gaussMomentTerm
  rw [show s+(m:Complex)-1=(s-1)+(m:Complex) by grind only,cpow_add,p]; grind only

private theorem gaussianMoment_abs (j : Fin 2) {s : Complex} (sp : 0<s.re) :
    IntegrableIoi (fun x => ofReal (cNorm (gaussMomentTerm j s x))) := by
  refine ⟨_,HasIntegralIoi.congr_pos (hasIntegralIoi_gaussianMellin (s:=ofReal s.re) sp j) ?_⟩
  intro x xp
  have nn : 0≤gaussianMonomial j x := Preorder.le_of_lt (OrderedRing.mul_pos (Real.pow_pos_of_pos xp _) (Real.exp_pos _))
  rw [gaussMomentTerm,cNorm_mul,cNorm_ofReal_nonneg nn,cNorm_cpow xp,ofReal_mul,cpow,sub_re,one_re,
    Real.rpow_of_pos xp,←exp_ofReal]
  rw [show (ofReal s.re-1)*ofReal (Real.log x)=ofReal ((s.re-1)*Real.log x) by ton_prove]

private theorem exp_neg_quadratic {u : Real} (up : 0≤u) :
    0 ≤ Real.exp (-u)-(1-u) ∧ Real.exp (-u)-(1-u) ≤ u^2 := by
  have h := Real.add_one_le_exp (-u)
  refine ⟨by grind only,?_⟩
  by_cases small : u≤1
  · have tr := exp_sub_linear_le_sq (z:=ofReal (-u)) (by rw [cNorm_ofReal,show Real.abs (-u)=u by unfold Real.abs; split <;> grind only]; exact small)
    have re := re_le_cNorm (exp (ofReal (-u))-(1+ofReal (-u)))
    rw [exp_ofReal,sub_re,ofReal_re,add_re,one_re,ofReal_re] at re
    rw [cNorm_ofReal,show Real.abs (-u)=u by unfold Real.abs; split <;> grind only] at tr
    rw [exp_ofReal] at tr
    grind only
  · have exp := Real.exp_mono (show -u≤0 by grind only); rw [Real.exp_zero] at exp
    have rise := OrderedRing.mul_nonneg up (show 0≤u-1 by grind only)
    grind only

private theorem gaussianScale_quadratic (j : Fin 2) {s : Complex} (sp : 0<s.re) :
    ∃ B : Real, 0≤B ∧ ∀ v : Real, 0<v →
    let h := Real.pi*(Real.exp (2*v)-1)
    let a := s+ofReal (j.val:Real)
    cNorm (exp (-(a*ofReal v))*gaussianMellin j s - gaussianMellin j s +
      ofReal h*gaussianMellin j (s+2)) ≤ h^2*B := by
  have sp2 : 0<(s+2).re := by rw [add_re]; change 0<s.re+2; grind only
  have sp4 : 0<(s+4).re := by rw [add_re]; change 0<s.re+4; grind only
  obtain ⟨J,major⟩ := gaussianMoment_abs j sp4
  have Bpos := cNorm_nonneg J
  refine ⟨cNorm J,Bpos,fun v vp => ?_⟩
  let h := Real.pi*(Real.exp (2*v)-1)
  let a := s+ofReal (j.val:Real)
  have gt := Real.exp_strictMono (show 0<2*v by grind only); rw [Real.exp_zero] at gt
  have hp : 0<h := OrderedRing.mul_pos (show 0<Real.pi by have := Real.pi_gt_three; grind only) (by grind only)
  have norm := gaussianScale_change j sp v
  have diff := (norm.sub (hasIntegralIoi_gaussianMellin sp j)).add ((hasIntegralIoi_gaussianMellin sp2 j).mul_left (ofReal h))
  have scaled := major.mul_left (ofReal (h^2))
  simp only [←ofReal_mul] at scaled
  have hb (x : Real) (xp : 0<x) :
      cNorm (gaussMomentTerm j s x*ofReal (Real.exp (-(h*x^2)))-gaussMomentTerm j s x+
        ofReal h*gaussMomentTerm j (s+2) x) ≤ h^2*cNorm (gaussMomentTerm j (s+4) x) := by
    have x2 := momentTerm_shift j s 2 xp
    have x4 := momentTerm_shift j s 4 xp
    change gaussMomentTerm j (s+2) x = _ at x2
    change gaussMomentTerm j (s+4) x = _ at x4
    rw [x2,x4]
    have rem := exp_neg_quadratic (OrderedRing.mul_nonneg (Preorder.le_of_lt hp) (OrderedRing.sq_nonneg (a:=x)))
    let e := Real.exp (-(h*x^2))-(1-h*x^2)
    have cast : ofReal e=ofReal (Real.exp (-(h*x^2)))-(1-ofReal h*ofReal (x^2)) := by
      dsimp only [e]; rw [ofReal_sub,ofReal_sub,ofReal_mul]; rfl
    rw [show gaussMomentTerm j s x*ofReal (Real.exp (-(h*x^2)))-gaussMomentTerm j s x+ofReal h*(gaussMomentTerm j s x*ofReal (x^2))=
      gaussMomentTerm j s x*ofReal e by rw [cast]; grind only,cNorm_mul,cNorm_mul,
      cNorm_ofReal_nonneg (show 0≤e from rem.1),cNorm_ofReal_nonneg (Preorder.le_of_lt (Real.pow_pos_of_pos xp 4))]
    have m := OrderedRing.mul_le_mul_of_nonneg_left rem.2 (cNorm_nonneg (gaussMomentTerm j s x))
    dsimp only [e]; grind only
  have R := diff.norm_le_of_bound scaled hb
  have re := re_le_cNorm J
  have bound := OrderedRing.mul_le_mul_of_nonneg_left re (OrderedRing.sq_nonneg (a:=h))
  rw [mul_re,ofReal_re,ofReal_im,Semiring.zero_mul] at R
  change cNorm (_ - _ + ofReal h*gaussianMellin j (s+2))≤h^2*cNorm J
  grind only

/-- Shifting the Mellin exponent by two differentiates the Gaussian scale. -/
theorem gaussianMellin_shift_two (j : Fin 2) {s : Complex} (sp : 0<s.re) :
    ofReal (2*Real.pi)*gaussianMellin j (s+2) = (s+ofReal (j.val:Real))*gaussianMellin j s := by
  obtain ⟨B,bp,scale⟩ := gaussianScale_quadratic j sp
  let a := s+ofReal (j.val:Real)
  let F := gaussianMellin j s
  let G := gaussianMellin j (s+2)
  let D := ofReal (2*Real.pi)*G-a*F
  let A := cNorm a
  let K := (4*Real.pi)^2*B+A^2*cNorm F+(4*Real.pi)*cNorm G
  have pp : 0<Real.pi := by have := Real.pi_gt_three; grind only
  have ann : 0≤A := cNorm_nonneg _
  have t₀ := OrderedRing.mul_nonneg (show 0≤(4*Real.pi)^2 from OrderedRing.sq_nonneg) bp
  have t₁ := OrderedRing.mul_nonneg (show 0≤A^2 from OrderedRing.sq_nonneg) (cNorm_nonneg F)
  have t₂ := OrderedRing.mul_nonneg (show 0≤4*Real.pi by grind only) (cNorm_nonneg G)
  have kp : 0<K+1 := by dsimp only [K]; grind only
  apply Classical.byContradiction
  intro notEqual
  have ne : D≠0 := by intro eq; apply notEqual; change ofReal (2*Real.pi)*G=a*F; dsimp only [D] at eq; grind only
  have norm : 0<cNorm D := by have := cNorm_nonneg D; have nz : cNorm D≠0 := fun e => ne ((cNorm_eq_zero_iff _).mp e); grind only
  let T := cNorm D/(K+1)
  have Tp : 0<T := by dsimp only [T]; rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos norm (Field.IsOrdered.inv_pos_iff.mpr kp)
  have te : T*(K+1)=cNorm D := Field.div_mul_cancel (Preorder.ne_of_gt kp)
  obtain ⟨r,rp,rt,ra⟩ := common_radius Tp (Field.IsOrdered.inv_pos_iff.mpr (show 0<A+1 by grind only))
  obtain ⟨v,vp,vr,half⟩ := common_radius rp (show (0:Real)<1/2 by grind only)
  have va₀ := OrderedRing.mul_le_mul_of_nonneg_right (IsPreorder.le_trans _ _ _ vr ra) (show 0≤A+1 by grind only)
  rw [Field.inv_mul_cancel (show A+1≠0 by grind only)] at va₀
  have va : A*v≤1 := by grind only
  let h := Real.pi*(Real.exp (2*v)-1)
  let e := Real.exp (2*v)-(1+2*v)
  have expErr := exp_sub_linear_le_sq (z:=ofReal (2*v)) (by rw [cNorm_ofReal_nonneg (by grind only)]; grind only)
  have eqE : exp (ofReal (2*v))-(1+ofReal (2*v))=ofReal e := by
    dsimp only [e]; rw [exp_ofReal,ofReal_sub,ofReal_add]; rfl
  rw [eqE,cNorm_ofReal,cNorm_ofReal_nonneg (show 0≤2*v by grind only)] at expErr
  have errp : 0≤e := by have := Real.add_one_le_exp (2*v); dsimp only [e]; grind only
  rw [Real.abs_of_nonneg errp] at expErr
  have hval : h=Real.pi*(2*v+e) := by dsimp only [h,e]; grind only
  have hp : 0<h := by rw [hval]; exact OrderedRing.mul_pos pp (by grind only)
  have smallx := OrderedRing.mul_le_mul_of_nonneg_right half (Preorder.le_of_lt vp)
  have hmax : h≤4*Real.pi*v := by
    have bounds : 2*v+e≤4*v := by grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left bounds (Preorder.le_of_lt pp)
    rw [hval]; grind only
  let w := -(a*ofReal v)
  let c := exp w-(1+w)
  have wn : cNorm w=A*v := by dsimp only [w,A]; rw [cNorm_neg,cNorm_mul,cNorm_ofReal_nonneg (Preorder.le_of_lt vp)]
  have ce := exp_sub_linear_le_sq (z:=w) (by rw [wn]; exact va)
  rw [wn] at ce
  change cNorm c ≤ (A*v)^2 at ce
  have estimate := scale v vp
  let R := exp w*F-F+ofReal h*G
  change cNorm R≤h^2*B at estimate
  have hsq := Real.natPow_mono_nonneg (Preorder.le_of_lt hp) hmax 2
  have Rb := OrderedRing.mul_le_mul_of_nonneg_right hsq bp
  let d := ofReal (Real.pi*e)*G
  have dn : cNorm d=(Real.pi*e)*cNorm G := by
    dsimp only [d]; rw [cNorm_mul,cNorm_ofReal_nonneg (OrderedRing.mul_nonneg (Preorder.le_of_lt pp) errp)]
  have db₀ := OrderedRing.mul_le_mul_of_nonneg_left expErr (Preorder.le_of_lt pp)
  have db := OrderedRing.mul_le_mul_of_nonneg_right db₀ (cNorm_nonneg G)
  have cb := OrderedRing.mul_le_mul_of_nonneg_right ce (cNorm_nonneg F)
  have scaleD : ofReal v*D = R+ -(c*F)+ -d := by
    dsimp only [D,R,c,w,d]
    rw [hval]
    simp only [ofReal_mul,ofReal_add]
    change ofReal v*(ofReal 2*ofReal Real.pi*G-a*F)=_
    grind only
  have triA := cNorm_add_le (R+ -(c*F)) (-d)
  have triB := cNorm_add_le R (-(c*F))
  rw [←scaleD,cNorm_mul,cNorm_ofReal_nonneg (Preorder.le_of_lt vp),cNorm_neg,dn] at triA
  rw [cNorm_neg,cNorm_mul] at triB
  have bound : v*cNorm D≤v*(v*K) := by dsimp only [K]; grind only
  have lower := (Field.IsOrdered.mul_le_mul_iff_of_pos_left vp).mp bound
  have vt := OrderedRing.mul_le_mul_of_nonneg_right (IsPreorder.le_trans _ _ _ vr rt) (Preorder.le_of_lt kp)
  rw [te] at vt
  grind only


end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private noncomputable def gammaShiftFactor (s : Complex) : Nat → Complex
  | 0 => 1
  | k+1 => (s+2*(k:Complex))*gammaShiftFactor s k

private theorem gammaShiftFactor_analytic (k : Nat) (s : Complex) :
    AnalyticAt (fun w => gammaShiftFactor w k) s := by
  induction k with
  | zero => exact analyticAt_const 1 s
  | succ k ih => exact ((analyticAt_id s).add (analyticAt_const (2*(k:Complex)) s)).mul ih

private theorem gammaShiftFactor_ne {s : Complex} (zero : s≠0) (even : ¬∃ n : Nat, s= -2*((n:Complex)+1)) (k : Nat) :
    gammaShiftFactor s k≠0 := by
  induction k with
  | zero => exact fun no => Field.zero_ne_one no.symm
  | succ k ih =>
    intro e
    have root := (Field.of_mul_eq_zero e).resolve_right ih
    cases k with
    | zero => exact zero (by simpa only [Semiring.natCast_zero,Semiring.mul_zero,Semiring.add_zero] using root)
    | succ k =>
      apply even; refine ⟨k,?_⟩
      rw [Semiring.natCast_succ] at root; grind only

private theorem gammaShiftFactors_eval
    (k : Nat) {s : Complex} (sp : 0<s.re) : (ofReal (2*Real.pi))^k*gaussianMellin 0 (s+2*(k:Complex))=
      gammaShiftFactor s k*gaussianMellin 0 s := by
  induction k with
  | zero => simp only [Semiring.natCast_zero,Semiring.mul_zero,Semiring.add_zero,Semiring.pow_zero,gammaShiftFactor]
  | succ k ih =>
    have nonneg := OrderedRing.natCast_nonneg (R:=Real) (a:=k)
    have kp : 0<(s+2*(k:Complex)).re := by rw [add_re,mul_re]; change 0<s.re+(2*(k:Real)-0*0); grind only
    have q := gaussianMellin_shift_two (0:Fin 2) kp
    change ofReal (2*Real.pi)*gaussianMellin 0 (s+2*(k:Complex)+2)=(s+2*(k:Complex)+ofReal (0:Real))*gaussianMellin 0 (s+2*(k:Complex)) at q
    rw [show ofReal (0:Real)=(0:Complex) from rfl,Semiring.add_zero] at q
    rw [Semiring.natCast_succ,show s+2*((k:Complex)+1)=s+2*(k:Complex)+2 by grind only,
      Semiring.pow_succ,Semiring.mul_assoc,q,gammaShiftFactor]
    grind only

private theorem analytic_shift_gaussian (k : Nat) {w : Complex} (h : 0<w.re+2*(k:Real)) :
    AnalyticAt (fun s => gaussianMellin 0 (s+2*(k:Complex))) w := by
  have p : 0<((1:Complex)*w+2*(k:Complex)).re := by
    rw [Semiring.one_mul,add_re,mul_re]; change 0<w.re+(2*(k:Real)-0*0); grind only
  simpa only [Semiring.one_mul] using (analyticAt_gaussianMellin 0 p).comp_affine 1 (2*(k:Complex))

private theorem analytic_flip {f : Complex → Complex} (s : Complex) (h : AnalyticAt f (1-s)) :
    AnalyticAt (fun w => f (1-w)) s := by
  have p (z : Complex) : (-1:Complex)*z+1=1-z := by grind only
  have a : AnalyticAt f ((-1)*s+1) := by rwa [p]
  simpa only [p] using a.comp_affine (-1) 1

private theorem interval_segment {a b : Real} {z w : Complex} (za : a<z.re) (zb : z.re<b)
    (wa : a<w.re) (wb : w.re<b) {t : Real} (t0 : 0≤t) (t1 : t≤1) :
    a<(z+ofReal t*(w-z)).re ∧ (z+ofReal t*(w-z)).re<b := by
  rw [add_re,mul_re,ofReal_re,ofReal_im,Semiring.zero_mul,sub_re]
  by_cases same : t=0
  · rw [same]; grind only
  have tp : 0<t := by grind only
  have low := OrderedRing.mul_pos tp (show 0<w.re-a by grind only)
  have low' := OrderedRing.mul_nonneg (show 0≤1-t by grind only) (show 0≤z.re-a by grind only)
  have high := OrderedRing.mul_pos tp (show 0<b-w.re by grind only)
  have high' := OrderedRing.mul_nonneg (show 0≤1-t by grind only) (show 0≤b-z.re by grind only)
  grind only

/-- Clearing both zeta poles continues the completed functional equation
through every strip −2k < Re s < 1. -/
private theorem zeta_shifted_reflection
    (k : Nat) {s : Complex} (left : 0<s.re+2*(k:Real)) (right : s.re<1) :
    s*(ofReal (2*Real.pi))^k*gaussianMellin 0 (s+2*(k:Complex))*entireL (1:DirichletChar 1) s+
      (s-1)*gammaShiftFactor s k*gaussianMellin 0 (1-s)*entireL (1:DirichletChar 1) (1-s)=0 := by
  let E := entireL (1:DirichletChar 1)
  let C := (ofReal (2*Real.pi))^k
  let F := fun z : Complex => z*C*gaussianMellin 0 (z+2*(k:Complex))*E z+
    (z-1)*gammaShiftFactor z k*gaussianMellin 0 (1-z)*E (1-z)
  have an (w : Complex) (l : 0<w.re+2*(k:Real)) (r : w.re<1) : AnalyticAt F w := by
    have xe : AnalyticAt E w := analyticAt_entireL (by decide : 0<1) _ _
    have e1 : AnalyticAt (fun v => E (1-v)) w := analytic_flip w (analyticAt_entireL (by decide : 0<1) _ _)
    have A := ((((analyticAt_id w).mul (analyticAt_const C w)).mul (analytic_shift_gaussian k l)).mul xe)
    have B := ((((analyticAt_id w).add (analyticAt_const (-1) w)).mul (gammaShiftFactor_analytic k w)).mul
      (analytic_flip w (analyticAt_gaussianMellin 0 (by rw [sub_re,one_re]; grind only : 0<(1-w).re)))).mul e1
    simpa only [F,id,←Ring.sub_eq_add_neg] using A.add B
  let z := ofReal (1/2)
  have localZero : LocallyZeroAt F z := by
    refine ⟨1/2,by grind only,fun w near => ?_⟩
    have lo := (coordinates_le_cNorm (w-z)).1
    dsimp only [z] at lo
    rw [sub_re,ofReal_re] at lo
    have wp : 0<w.re := by grind only
    have wr : w.re<1 := by grind only
    have nw : w≠1 := by intro e; rw [e,one_re] at wr; grind only
    have nt : 1-w≠1 := by intro e; have h := congrArg Complex.re e; rw [sub_re,one_re] at h; grind only
    have g := gammaShiftFactors_eval k wp
    have r := zeta_completed_reflection_of_strip wp wr
    have ev : E w=(w-1)*riemannZeta w := entireL_principal_eq nw
    have et : E (1-w)=(-w)*riemannZeta (1-w) := by rw [show -w=(1-w)-1 by grind only]; exact entireL_principal_eq nt
    dsimp only [F,C]; rw [ev,et]
    grind only
  have kpos := OrderedRing.natCast_nonneg (R:=Real) (a:=k)
  have seg (t : Real) (ht : 0≤t) (ht' : t≤1) : AnalyticAt F (z+ofReal t*(s-z)) := by
    obtain ⟨lp,rp⟩ := interval_segment (a:= -(2*(k:Real))) (b:=1) (z:=z) (w:=s)
      (by change -(2*(k:Real))<1/2; grind only) (by change (1:Real)/2<1; grind only) (by grind only) right ht ht'
    exact an _ (by grind only) rp
  exact (identity_on_segment seg localZero).value

/-- Symmetry of every nontrivial zeta zero in the half-plane Re s < 1,
including the imaginary axis and the negative half-plane. -/
theorem zeta_one_sub_eq_zero_of_re_lt_one
    {s : Complex} (right : s.re<1) (van : riemannZeta s=0) (trivialZeros : ¬∃ n : Nat, s= -2*((n:Complex)+1)) :
    riemannZeta (1-s)=0 := by
  have z0 : s≠0 := by
    intro same
    rw [same,riemannZeta_zero] at van
    have eq := congrArg Complex.re van
    rw [ofReal_re,zero_re] at eq; grind only
  have z1 : s≠1 := by intro e; rw [e,one_re] at right; grind only
  have nt : 1-s≠1 := by intro e; exact z0 (by grind only)
  obtain ⟨k,big⟩ := Real.exists_nat_gt (1-s.re)
  have kn := OrderedRing.natCast_nonneg (R:=Real) (a:=k)
  change 1-s.re<(k:Real) at big
  have prod := zeta_shifted_reflection k (s:=s) (by grind only) right
  have zero : entireL (1:DirichletChar 1) s=0 := by rw [entireL_principal_eq z1]; change (s-1)*riemannZeta s=_; rw [van,Semiring.mul_zero]
  rw [zero,Semiring.mul_zero,AddCommMonoid.zero_add] at prod
  have ev : entireL (1:DirichletChar 1) (1-s)=0 := by
    rcases Field.of_mul_eq_zero prod with h|h
    · rcases Field.of_mul_eq_zero h with g|g
      · rcases Field.of_mul_eq_zero g with f|f
        · exact False.elim (z1 (by grind only))
        · exact False.elim (gammaShiftFactor_ne z0 trivialZeros k f)
      · exact False.elim (gaussianMellin_ne_zero 0 (by rw [sub_re,one_re]; grind only : 0<(1-s).re) g)
    · exact h
  rw [entireL_principal_eq nt] at ev
  exact (Field.of_mul_eq_zero ev).resolve_left (by intro e; apply z0; grind only)

/-- Every zeta zero away from the pole lies left of the closed zero-free half-plane. -/
theorem re_lt_one_of_zeta_zero {s : Complex} (sn : s≠1) (van : riemannZeta s=0) : s.re<1 := by
  apply Classical.byContradiction
  intro right
  apply entireL_ne_zero (by decide : 0<1) (1:DirichletChar 1) (s:=s) (by grind only)
  rw [entireL_principal_eq sn]
  change (s-1)*riemannZeta s=0
  rw [van,Semiring.mul_zero]

/-- Every nontrivial zeta zero away from the pole reflects to a zero at 1−s. -/
theorem zeta_one_sub_eq_zero {s : Complex} (sn : s≠1) (van : riemannZeta s=0)
    (trivialZeros : ¬∃ n : Nat, s= -2*((n:Complex)+1)) : riemannZeta (1-s)=0 :=
  zeta_one_sub_eq_zero_of_re_lt_one (re_lt_one_of_zeta_zero sn van) van trivialZeros

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- Möbius inversion expresses an induced theta series as a finite sum of dilated theta series. -/
private theorem gaussianTheta_changeLevel {M r : Nat} (mp : 0<M) (rp : 0<r) (ψ : DirichletChar M)
    (j : Fin 2) {x : Real} (xp : 0<x) :
    gaussianTheta j (fun n : Nat => (ψ.changeLevel (Nat.dvd_mul_right M r)) (n:Int)) x =
      listSum (fun d : Nat => (moebius d:Complex)*ψ (d:Int)*gaussianTheta j (fun n : Nat => ψ (n:Int)) ((d:Real)*x)) (positiveDivisors r) := by
  let f := fun (d n : Nat) => (if d∣n+1 then (moebius d:Complex)*ψ (n+1:Nat) else 0)*
    ofReal (gaussianMonomial j (((n+1:Nat):Real)*x))
  let acc := fun (d : Nat) => (moebius d:Complex)*ψ (d:Int)*gaussianTheta j (fun n : Nat => ψ (n:Int)) ((d:Real)*x)
  have row (d : Nat) (hd : d∈positiveDivisors r) : HasSum (f d) (acc d) := by
    have dp := (mem_positiveDivisors.mp hd).2.1
    have dp' : 0<(d:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr dp)
    have sum := (hasSum_tsum_of_summable (summable_and_norm_gaussianTheta_le j (c:=fun n => ψ (n:Int))
      (fun n => ψ.norm_le_one mp n) (OrderedRing.mul_pos dp' xp)).1).mul_left ((moebius d:Complex)*ψ (d:Int))
    let emb := fun k : Nat => d*(k+1)-1
    let decode := fun n : Nat => if d∣n+1 then some ((n+1)/d-1) else none
    have head (k : Nat) : emb k+1=d*(k+1) := Nat.sub_add_cancel (Nat.mul_pos dp (Nat.succ_pos k))
    have de (k : Nat) : decode (emb k)=some k := by
      dsimp only [decode]; rw [head,ite_eq_left (Nat.dvd_mul_right ..),Nat.mul_div_cancel_left _ dp]; rfl
    have ed (n k : Nat) (e : decode n=some k) : emb k=n := by
      dsimp only [decode] at e
      split at e
      next ok =>
        have dpn := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) ok) dp
        have di : (n+1)/d-1=k := Option.some.inj e
        dsimp only [emb]; rw [←di,Nat.sub_add_cancel dpn,Nat.mul_div_cancel' ok]; rfl
      next => contradiction
    apply (sum.extendZero emb decode de ed).congrFun
    intro n
    dsimp only [decode,f]
    by_cases ok : d∣n+1
    · rw [ite_eq_left ok,ite_eq_left ok]
      have dpn := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) ok) dp
      have p := Nat.mul_div_cancel' ok
      simp only [Nat.sub_add_cancel dpn]
      have chi : ψ (n+1:Nat)=ψ (d:Int)*ψ ((n+1)/d:Nat) := by
        rw [← p,Int.natCast_mul,ψ.map_mul,p]
      have place : (((n+1)/d:Nat):Real)*((d:Real)*x)=((n+1:Nat):Real)*x := by
        have c := congrArg (fun k : Nat => (k:Real)) p
        rw [Semiring.natCast_mul] at c; grind only
      rw [chi,place]; grind only
    · rw [ite_eq_right ok,ite_eq_right ok,Semiring.zero_mul]
  have total := hasSum_listSum (positiveDivisors r) row
  have coefficient (n : Nat) : listSum (fun d => f d n) (positiveDivisors r)=
      (ψ.changeLevel (Nat.dvd_mul_right M r)) (n+1:Nat)*ofReal (gaussianMonomial j (((n+1:Nat):Real)*x)) := by
    dsimp only [f]
    rw [listSum_hom (fun z : Complex => z*ofReal (gaussianMonomial j (((n+1:Nat):Real)*x))) (by grind only)
      (by intros; grind only) _ _,moebius_sieve rp ψ (n+1)]
  exact (total.congrFun coefficient).tsum_eq

private theorem HasIntegralIoi.mellin_scale {f : Real → Complex} {I s : Complex}
    (h : HasIntegralIoi (fun x => cpow x (s-1)*f x) I) {D : Real} (dp : 0<D) :
    HasIntegralIoi (fun x => cpow x (s-1)*f (D*x)) (cpow D (-s)*I) := by
  apply ((h.comp_pos_scale dp).mul_left (cpow D (-s))).congr_pos
  intro x xp
  have D1 : cpow D 1=ofReal D := by rw [cpow,Semiring.one_mul,exp_ofReal,Real.exp_log dp]
  have cancel : cpow D (-s)*ofReal D*cpow D (s-1)=1 := by
    rw [←D1,←cpow_add,←cpow_add,show -s+1+(s-1)=0 by grind only,cpow,Semiring.zero_mul,exp_zero]
  rw [cpow_mul_base dp xp]; grind only

/-- The Mellin transform of a matching-parity nonprincipal Dirichlet theta
series equals the continued L-function times its Gaussian Mellin factor on Re s > 0. -/
theorem mellin_gaussianTheta_char {q : Nat} (qp : 0<q) (χ : DirichletChar q) (nc : χ≠1)
    (j : Fin 2) (parity : χ (-1)=(-1)^j.val) {s : Complex} (sp : 0<s.re) :
    HasIntegralIoi (fun x => cpow x (s-1)*gaussianTheta j (fun n : Nat => χ (n:Int)) x)
      (gaussianMellin j s*dirichletL χ s) := by
  obtain ⟨M,r,eq,ψ,prim,induced⟩ : ∃ M r, ∃ eq : q=M*r, ∃ ψ : DirichletChar M,
      ψ.IsPrimitive ∧ ψ.changeLevel ⟨r,eq⟩=χ := by
    obtain ⟨⟨r,eq⟩,ψ,prim,ind⟩ := χ.exists_isPrimitive_changeLevel_eq
    exact ⟨_,r,eq,ψ,prim,ind⟩
  subst q
  have mp : 0<M := by by_cases z : M=0 <;> simp_all <;> omega
  have rp : 0<r := by by_cases z : r=0 <;> simp_all <;> omega
  have np : ψ≠1 := by
    intro e
    apply nc
    rw [←induced,e]
    apply DirichletChar.ext; intro v
    rw [DirichletChar.changeLevel_apply,DirichletChar.one_apply,DirichletChar.one_apply]
    by_cases hc : v.natAbs.Coprime (M*r)
    · rw [ite_eq_left hc,ite_eq_left (hc.coprime_dvd_right (Nat.dvd_mul_right M r)),ite_eq_left hc]
    · rw [ite_eq_right hc,ite_eq_right hc]
  have hp : 1<M := by
    by_cases one : M=1
    · subst M; exact False.elim (np ψ.level_one)
    omega
  have par : ψ (-1)=(-1)^j.val := by
    rw [←induced,DirichletChar.changeLevel_apply,ite_eq_left (show (-1:Int).natAbs.Coprime (M*r) from Nat.coprime_one_left _)] at parity
    exact parity
  let a := fun (d : Nat) => (moebius d:Complex)*ψ (d:Int)
  let F := fun z : Complex => listSum (fun d : Nat => a d*(cpow (d:Real) (-z)*(gaussianMellin j z*dirichletL ψ z))) (positiveDivisors r)
  have integral (z : Complex) (zp : 0<z.re) : HasIntegralIoi
      (fun x => cpow x (z-1)*gaussianTheta j (fun n : Nat => χ (n:Int)) x) (F z) := by
    let f := fun (d : Nat) (x : Real) => a d*(cpow x (z-1)*gaussianTheta j (fun n : Nat => ψ (n:Int)) ((d:Real)*x))
    let u := fun d : Nat => a d*(cpow (d:Real) (-z)*(gaussianMellin j z*dirichletL ψ z))
    have row (d : Nat) (hd : d∈positiveDivisors r) : HasIntegralIoi (f d) (u d) := by
      have dp : 0<(d:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (mem_positiveDivisors.mp hd).2.1)
      exact ((mellin_gaussianTheta_primitive hp ψ prim j par zp).mellin_scale dp).mul_left (a d)
    have sum (L : List Nat) (ok : ∀ d∈L, d∈positiveDivisors r) :
        HasIntegralIoi (fun x => listSum (fun d => f d x) L) (listSum u L) := by
      induction L with
      | nil => exact hasIntegralIoi_zero
      | cons d L ih => exact (row d (ok _ List.mem_cons_self)).add (ih (fun k inc => ok k (List.mem_cons_of_mem _ inc)))
    apply (sum _ (fun _ inc => inc)).congr_pos
    intro x xp
    rw [←induced,gaussianTheta_changeLevel mp rp ψ j xp,←listSum_scale]
    apply listSum_congr_on
    intro d _; dsimp only [f,a]; grind only
  have hol (z : Complex) (zp : 0<z.re) : AnalyticAt F z := by
    have hψ := analyticAt_entireL mp ψ z
    rw [entireL_eq_of_nonprincipal np] at hψ
    have base := (analyticAt_gaussianMellin j zp).mul hψ
    have per (d : Nat) : AnalyticAt (fun w => a d*(cpow (d:Real) (-w)*(gaussianMellin j w*dirichletL ψ w))) z := by
      have p := analyticAt_cpow_affine (d:Real) (-1) 0 z
      have eq (w : Complex) : (-1:Complex)*w+0= -w := by grind only
      simp only [eq] at p
      exact (p.mul base).mul_left (a d)
    have sums (L : List Nat) : AnalyticAt (fun w => listSum (fun d => a d*(cpow (d:Real) (-w)*(gaussianMellin j w*dirichletL ψ w))) L) z := by
      induction L with
      | nil => exact analyticAt_const 0 z
      | cons k L ih => exact (per k).add ih
    exact sums _
  have target (z : Complex) (zp : 0<z.re) : AnalyticAt (fun w => gaussianMellin j w*dirichletL χ w) z := by
    have hc := analyticAt_entireL qp χ z
    rw [entireL_eq_of_nonprincipal nc] at hc
    exact (analyticAt_gaussianMellin j zp).mul hc
  have agree := analytic_equal_on_right hol target (fun w wr => by
    have hp' : 0<w.re := by grind only
    have H := mellin_gaussianTheta (fun n => χ.norm_le_one qp (n:Int)) j wr
    rw [dirichletL_eq_dirichletSeries _ wr]
    exact (integral w hp').unique H) s sp
  exact agree ▸ integral s sp

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- The normalized finite Fourier coefficient of a Dirichlet character. -/
noncomputable def inverseCharacterTransform {q : Nat} (χ : DirichletChar q) (m : Int) : Complex :=
  (ofReal (q:Real))⁻¹*gaussSumAt χ m

private theorem inverseCharacterTransform_bound {q : Nat} (hq : 0<q) (χ : DirichletChar q) (m : Int) :
    cNorm (inverseCharacterTransform χ m)≤1 := by
  let f := fun a : Nat => χ a*additiveCharacter q (m*a)
  have limit (L : List Nat) : cNorm (listSum f L)≤(L.length:Real) := by
    induction L with
    | nil => change cNorm 0≤0; rw [cNorm_zero]; exact IsPreorder.le_refl _
    | cons a L ih =>
      have tri := cNorm_add_le (f a) (listSum f L)
      have head : cNorm (f a)≤1 := by
        dsimp only [f,additiveCharacter]; rw [cNorm_mul,fourierWave_norm,Semiring.mul_one]
        exact χ.norm_le_one hq _
      rw [listSum,List.length_cons,Semiring.natCast_succ]; grind only
  have bound := limit (List.range q)
  rw [List.length_range] at bound
  change cNorm (gaussSumAt χ m)≤(q:Real) at bound
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hq)
  rw [inverseCharacterTransform,cNorm_mul,cNorm_inv,cNorm_ofReal_nonneg (Preorder.le_of_lt qp)]
  have h := OrderedRing.mul_le_mul_of_nonneg_left bound (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr qp))
  rwa [Field.inv_mul_cancel (Preorder.ne_of_gt qp)] at h

private theorem bilateral_theta_zero_origin (j : Fin 2) (c : Int → Complex)
    (zero : c 0=0) (parity : ∀ m, c (-m)=(-1)^j.val*c m)
    (bound : ∀ m, cNorm (c m)≤1) {t : Real} (tp : 0<t) :
    HasSum (fun m : Int => c m*ofReal (gaussianMonomial j (t*(m:Real))))
      (2*gaussianTheta j (fun n : Nat => c (n:Int)) t) := by
  let f := fun m : Int => c m*ofReal (gaussianMonomial j (t*(m:Real)))
  let T := gaussianTheta j (fun n : Nat => c (n:Int)) t
  have P : HasSum (fun n : Nat => f ((n+1:Nat):Int)) T := by
    apply (hasSum_tsum_of_summable (summable_and_norm_gaussianTheta_le j (c:=fun n => c (n:Int)) (fun n => bound (n:Int)) tp).1).congrFun
    intro n; dsimp only [f]; rw [Ring.intCast_natCast,CommSemiring.mul_comm t]
  let prev : Nat → Option Nat := fun n => match n with | 0 => none | i+1 => some i
  have extend := P.extendZero Nat.succ prev (fun _ => rfl) (fun n i e => by cases n <;> simp_all [prev])
  have pos : HasSum (fun n : Nat => f (Int.ofNat n)) T := by
    apply extend.congrFun; intro n; cases n with
    | zero => change 0=c 0*_; rw [zero,Semiring.zero_mul]
    | succ n => rfl
  have negative : HasSum (fun n : Nat => f (Int.negSucc n)) T := by
    apply P.congrFun; intro n
    let m : Int := ((n+1:Nat):Int)
    change f m=f (-m)
    dsimp only [f]
    rw [parity,Ring.intCast_neg,show t* -(m:Real)= -(t*(m:Real)) by grind only,gaussianMonomial_reflect]
    have := negOne_squared j; grind only
  have h := hasSum_integers pos negative
  change HasSum f (2*T); rwa [show 2*T=T+T by grind only]

/-- Poisson summation after removing the zero terms of a nonprincipal character
and its normalized finite Fourier transform. -/
theorem gaussianTheta_poisson_summation {q : Nat} (hq : 0<q) (χ : DirichletChar q) (np : χ≠1)
    (j : Fin 2) (parity : χ (-1)=(-1)^j.val) {t : Real} (ht : 0<t) :
    t*cNorm (gaussianTheta j (fun n => χ (n:Int)) t)=
      cNorm (gaussianTheta j (fun n => inverseCharacterTransform χ (n:Int)) ((q:Real)*t)⁻¹) := by
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hq)
  have up := OrderedRing.mul_pos qp ht
  have q1 : q≠1 := by intro e; subst q; exact np χ.level_one
  have cz : χ 0=0 := χ.zero_of_nonunit 0 (by change ¬Nat.Coprime 0 q; simpa only [Nat.coprime_zero_left] using q1)
  have gz : inverseCharacterTransform χ 0=0 := by
    have wave : additiveCharacter q 0=1 := (additiveCharacter_eq_one_iff hq _).mpr (by simp)
    have g : gaussSumAt χ 0=0 := by
      simpa only [gaussSumAt,Int.zero_mul,wave,Semiring.mul_one] using χ.sum_eq_zero_of_ne_one hq np
    rw [inverseCharacterTransform,g,Semiring.mul_zero]
  have pe (m : Int) : χ (-m)=(-1)^j.val*χ m := by rw [←parity,←χ.map_mul,Int.neg_one_mul]
  have ge (m : Int) : inverseCharacterTransform χ (-m)=(-1)^j.val*inverseCharacterTransform χ m := by
    have h := gaussSumAt_mul_unit hq χ (-m) (-1) (by change Nat.Coprime 1 q; simp)
    rw [Int.mul_neg_one,Int.neg_neg,parity] at h
    dsimp only [inverseCharacterTransform]; grind only
  obtain ⟨_,lhs,rhs⟩ := character_gaussian_poisson hq χ j ht
  have a := bilateral_theta_zero_origin j χ cz pe (χ.norm_le_one hq) ht
  have b := (bilateral_theta_zero_origin j (inverseCharacterTransform χ) gz ge
    (inverseCharacterTransform_bound hq χ) (Field.IsOrdered.inv_pos_iff.mpr up)).mul_left ((ofReal t)⁻¹*(-I)^j.val)
  have flow := (a.unique lhs).trans (rhs.unique (b.congrFun (fun m => by
    dsimp only [inverseCharacterTransform]; simp only [ofReal_mul,Field.div_eq_mul_inv,Field.inv_mul]
    rw [show (q:Real)⁻¹*t⁻¹*(m:Real)=(m:Real)*((q:Real)⁻¹*t⁻¹) by grind only]; grind only)))
  have normI : cNorm I=1 := by
    have h := cNorm_sq I
    change cNorm I*cNorm I=0^2+(1 : Real)^2 at h
    have nn := cNorm_nonneg I
    have e : (cNorm I-1)*(cNorm I+1)=0 := by grind only
    have := Field.of_mul_eq_zero e
    grind only
  have e := congrArg cNorm flow
  simp only [cNorm_mul,cNorm_neg,cNorm_inv,cNorm_ofReal_nonneg (Preorder.le_of_lt ht),cNorm_pow,normI,Semiring.one_pow,
    Semiring.mul_one,show cNorm (2:Complex)=2 from cNorm_natCast 2] at e
  have a := congrArg (fun x : Real => t*x) e
  have tc := Field.mul_inv_cancel (Preorder.ne_of_gt ht)
  grind only

/-- Exponential decay, including small positive scales, for a nonprincipal
character of the parity of the Gaussian test function. -/
theorem norm_gaussianTheta_char_le {q : Nat} (hq : 0<q) (χ : DirichletChar q) (np : χ≠1)
    (j : Fin 2) (parity : χ (-1)=(-1)^j.val) {t : Real} (ht : 0<t) :
    cNorm (gaussianTheta j (fun n => χ (n:Int)) t) ≤ 3*(q:Real)*Real.exp 1*Real.exp (-t) := by
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hq)
  have q1 : (1:Real)≤(q:Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr hq)
  have e1 : (1:Real)≤Real.exp 1 := by have h := Real.exp_mono (show (0:Real)≤1 by grind only); rwa [Real.exp_zero] at h
  have en := Preorder.le_of_lt (Real.exp_pos (-t))
  by_cases large : 1≤t
  · have e := (summable_and_norm_gaussianTheta_le j (fun n : Nat => χ.norm_le_one hq (n:Int)) ht).2
    have div := Field.div_mul_cancel (x:=3*Real.exp (-t)) (Preorder.ne_of_gt ht)
    have mono := OrderedRing.mul_le_mul_of_nonneg_left large (cNorm_nonneg (gaussianTheta j (fun n => χ (n:Int)) t))
    have scaled := OrderedRing.mul_le_mul_of_nonneg_right e (Preorder.le_of_lt ht)
    have qE := OrderedRing.mul_le_mul_of_nonneg_right q1 (Preorder.le_of_lt (Real.exp_pos 1))
    have final := OrderedRing.mul_le_mul_of_nonneg_right (show (1:Real)≤(q:Real)*Real.exp 1 by grind only) en
    grind only
  · let v := ((q:Real)*t)⁻¹
    have vp : 0<v := Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos qp ht)
    have b := (summable_and_norm_gaussianTheta_le j (fun n : Nat => inverseCharacterTransform_bound hq χ (n:Int)) vp).2
    rw [←gaussianTheta_poisson_summation hq χ np j parity ht] at b
    have scaled := OrderedRing.mul_le_mul_of_nonneg_right b (Preorder.le_of_lt vp)
    have prod := Field.div_mul_cancel (x:=3*Real.exp (-v)) (Preorder.ne_of_gt vp)
    have bound : Real.exp (-v)≤1 := by have eq := Real.exp_mono (show -v≤0 by grind only); rwa [Real.exp_zero] at eq
    have qu := Field.mul_inv_cancel (Preorder.ne_of_gt (OrderedRing.mul_pos qp ht))
    change ((q:Real)*t)*v=1 at qu
    let N := cNorm (gaussianTheta j (fun n => χ (n:Int)) t)
    have cancel : (q:Real)*(t*N*v)=N := calc
      _ = ((q:Real)*t*v)*N := by grind only
      _ = N := by rw [qu,Semiring.one_mul]
    have mult := OrderedRing.mul_le_mul_of_nonneg_left (show t*cNorm (gaussianTheta j (fun n => χ (n:Int)) t)*v≤3 by grind only) (Preorder.le_of_lt qp)
    change (q:Real)*(t*N*v)≤(q:Real)*3 at mult
    rw [cancel] at mult
    change N≤_
    have one : 1≤Real.exp 1*Real.exp (-t) := by
      rw [←Real.exp_add]; have k := Real.exp_mono (show (0:Real)≤1+ -t by grind only); rwa [Real.exp_zero] at k
    have fin := OrderedRing.mul_le_mul_of_nonneg_left one (Preorder.le_of_lt qp)
    grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- Absolute theta inversion for a primitive nonprincipal character. -/
theorem norm_gaussianTheta_functional_equation {q : Nat} (hq : 0<q) (χ : DirichletChar q) (np : χ≠1)
    (prim : χ.IsPrimitive) (j : Fin 2) (parity : χ (-1)=(-1)^j.val) {t : Real} (tp : 0<t) :
    Real.sqrt (q:Real)*t*cNorm (gaussianTheta j (fun n => χ (n:Int)) t)=
      cNorm (gaussianTheta j (fun n => χ (n:Int)) ((q:Real)*t)⁻¹) := by
  let v := ((q:Real)*t)⁻¹
  let c (n : Nat) := χ (n:Int)
  let G := (ofReal (q:Real))⁻¹*gaussSum χ
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hq)
  have vp : 0<v := Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos qp tp)
  have H := (hasSum_tsum_of_summable (summable_and_norm_gaussianTheta_le j (c:=c) (fun n => χ.norm_le_one hq (n:Int)) vp).1).conj.mul_left G
  have dual : gaussianTheta j (fun n => inverseCharacterTransform χ (n:Int)) v=G*conj (gaussianTheta j c v) := by
    apply HasSum.tsum_eq
    apply H.congrFun; intro n
    dsimp only [G,c,inverseCharacterTransform]
    rw [conj_mul,gaussSumAt_primitive hq χ prim]
    have real (a : Real) : conj (ofReal a)=ofReal a := by apply Complex.ext rfl; change -(0:Real)=0; grind only
    rw [real]; change _=(ofReal (q:Real))⁻¹*(gaussSum χ*conj (χ (n+1:Nat)))*_
    grind only
  have p := gaussianTheta_poisson_summation hq χ np j parity tp
  change t*cNorm (gaussianTheta j c t)=cNorm (gaussianTheta j (fun n => inverseCharacterTransform χ (n:Int)) v) at p
  rw [dual,cNorm_mul,cNorm_conj] at p
  have nG : cNorm G=(q:Real)⁻¹*Real.sqrt (q:Real) := by
    dsimp only [G]; rw [cNorm_mul,cNorm_inv,cNorm_ofReal_nonneg (Preorder.le_of_lt qp),norm_gaussSum_of_isPrimitive hq χ prim]
  rw [nG] at p
  let S := Real.sqrt (q:Real)
  have sq : S*S=(q:Real) := Real.sqrt_sq (Preorder.le_of_lt qp)
  have inv : (S*S)*(q:Real)⁻¹=1 := by rw [sq,Field.mul_inv_cancel (Preorder.ne_of_gt qp)]
  change S*t*cNorm (gaussianTheta j c t)=cNorm (gaussianTheta j c v)
  rw [Semiring.mul_assoc,p]
  change S*(((q:Real)⁻¹*S)*cNorm (gaussianTheta j c v))=_
  rw [show S*(((q:Real)⁻¹*S)*cNorm (gaussianTheta j c v))=(S*S)*(q:Real)⁻¹*cNorm (gaussianTheta j c v) by grind only,
    inv,Semiring.one_mul]

end RH.GRH

#print axioms RH.GRH.zeta_one_sub_eq_zero
#print axioms RH.GRH.analyticAt_entireL
