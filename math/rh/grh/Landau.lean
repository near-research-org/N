import grh.LFunctions

/-! Meromorphic Laplace transforms and polar moments. -/

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

/-- Each point of an open complex domain contains a positive-radius disc in the domain. -/
def OpenDomain (U : Complex → Prop) : Prop :=
  ∀ z, U z → ∃ δ : Real, 0<δ ∧ ∀ w, cNorm (w-z)<δ → U w

/-- The value of a limit on a punctured complex neighbourhood. -/
def PuncturedLimit (f : Complex → Complex) (z value : Complex) : Prop :=
  ∀ ε : Real, 0<ε → ∃ δ : Real, 0<δ ∧ ∀ w, w≠z → cNorm (w-z)<δ → cNorm (f w-value)<ε

/-- The five conditions on the meromorphic continuation of the Laplace transform:
    local integrability, exponential growth, agreement with the integral,
    regularity after multiplication by s−1, and the residues in the positive half-plane. -/
def IsPolarOn (D : Complex → Prop) (E : Real → Real) (r : Complex → Complex) : Prop :=
  LocallyIntegrableIoi (fun v => ofReal (E v)) ∧ ∃ (C : Real) (Φ : Complex → Complex),
    MeromorphicOn Φ D ∧
    (∀ v, 0≤v → Real.abs (E v)≤C*Real.exp v) ∧
    (∀ s : Complex, 2<s.re → Φ s=intIoi (fun v => ofReal (E v)*exp ((1-s)*ofReal v))) ∧
    (∃ U : Complex → Prop, OpenDomain U ∧ (∀ s : Complex, 1≤s.re → U s) ∧
      AnalyticOn (fun s => (s-1)*Φ s) U) ∧
    ∀ ρ : Complex, 0<ρ.re → PuncturedLimit (fun z => (z-ρ)*Φ z) ρ (r ρ)

/-- A polar transform admits a meromorphic continuation on the entire complex plane. -/
def IsPolar (E : Real → Real) (r : Complex → Complex) : Prop := IsPolarOn (fun _ => True) E r

theorem iteratedDeriv_congr_on_open {f g : Complex → Complex} {U : Complex → Prop} (op : OpenDomain U)
    (eq : ∀ w, U w → f w=g w) (k : Nat) {z : Complex} (hz : U z) :
    iteratedDeriv k f z=iteratedDeriv k g z := by
  induction k generalizing z with
  | zero => exact eq z hz
  | succ k ih =>
    let F := iteratedDeriv k f
    let G := iteratedDeriv k g
    obtain ⟨d,hd,inside⟩ := op z hz
    have same (w : Complex) (h : cNorm (w-z)<d) : F w=G w := ih (inside w h)
    have center : F z=G z := ih hz
    have move {A B : Complex → Complex} (c : A z=B z)
        (s : ∀ w, cNorm (w-z)<d → A w=B w) {v : Complex} (h : HasDerivAt A v z) : HasDerivAt B v z := by
      intro ε he
      obtain ⟨b,hb,close⟩ := h ε he
      obtain ⟨t,ht,tb,td⟩ := common_radius hb hd
      refine ⟨t,ht,fun u un hu => ?_⟩
      rw [← c,← s (z+u) (by rw [show z+u-z=u by grind only]; grind only)]
      exact close u un (by grind only)
    change deriv F z=deriv G z
    by_cases ex : ∃ v, HasDerivAt F v z
    · obtain ⟨v,h⟩ := ex
      exact h.deriv_eq.trans (move center same h).deriv_eq.symm
    have no : ¬ ∃ v, HasDerivAt G v z := fun ⟨v,h⟩ => ex ⟨v,move center.symm (fun w hw => (same w hw).symm) h⟩
    rw [deriv,deriv,dite_eq_right ex,dite_eq_right no]

private theorem thickened_tangent_disc {U : Complex → Prop} (op : OpenDomain U)
    (right : ∀ w : Complex, 1≤w.re → U w) :
    ∃ e : Real, 0<e ∧ ∀ w : Complex, cNorm (w-4)<3+e → U w := by
  obtain ⟨d,hd,near⟩ := op 1 (right 1 (by change (1 : Real)≤1; exact IsPreorder.le_refl _))
  obtain ⟨e,he,e1,ed⟩ := common_radius (show (0 : Real)<1 by grind only)
    (show 0<d*d/8 by have := OrderedRing.mul_pos hd hd; ton_prove)
  refine ⟨e,he,fun w hw => ?_⟩
  by_cases h : 1≤w.re
  · exact right w h
  apply near w
  have big := cNorm_sq (w-4)
  have little := cNorm_sq (w-1)
  change cNorm (w-4)*cNorm (w-4)=(w.re-4)^2+(w.im-0)^2 at big
  change cNorm (w-1)*cNorm (w-1)=(w.re-1)^2+(w.im-0)^2 at little
  have upper := OrderedRing.mul_lt_mul_of_pos_right hw (show 0<3+e by grind only)
  have upper' := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt hw) (cNorm_nonneg (w-4))
  have sq := OrderedRing.mul_le_mul_of_nonneg_left e1 (Preorder.le_of_lt he)
  by_cases good : cNorm (w-1)<d
  · exact good
  have low₁ := OrderedRing.mul_le_mul_of_nonneg_left (show d≤cNorm (w-1) by grind only) (Preorder.le_of_lt hd)
  have low₂ := OrderedRing.mul_le_mul_of_nonneg_right (show d≤cNorm (w-1) by grind only) (cNorm_nonneg (w-1))
  grind only

/-- For radii just above three the absolute moments at s=4 satisfy one common factorial bound. -/
theorem IsPolarOn.eventually_moment_le {D : Complex → Prop} {E : Real → Real} {r : Complex → Complex} (polar : IsPolarOn D E r) :
    ∃ δ : Real, 0<δ ∧ ∀ R : Real, 3<R → R<3+δ → ∃ T : Real, ∀ t : Real, T≤t →
      (∀ v : Real, 0≤v → Real.abs (E v)≤t*Real.exp v) ∧ ∀ k : Nat,
      let F := fun v : Real => ofReal (v^k*Real.exp (-(3*v))*E v)
      IntegrableIoi F ∧ cNorm (intIoi F)≤(fact k : Real)*t/R^k := by
  obtain ⟨regular,C,Φ,_,growth,agree,⟨U,op,right,an⟩,_⟩ := polar
  obtain ⟨δ,hδ,thick⟩ := thickened_tangent_disc op right
  refine ⟨δ,hδ,fun R h3 hδR => ?_⟩
  let z := ofReal 4
  let σ := z+ofReal R
  have hr : 0<R := by grind only
  have subtract : σ-z=ofReal R := by dsimp [σ]; grind only
  have taylor := summable_taylor_of_removable (Ψ:=Φ) (z:=z) (ε:=3+δ) (a:=1) σ
    (fun w hw => an w (thick w hw)) ⟨by intro h; have eq := congrArg Complex.re h; change (4 : Real)=1 at eq; grind only,
    by rw [show 1-z=ofReal (-3) by dsimp [z]; ton_prove,cNorm_ofReal,Real.abs_of_neg (by grind only)]; grind only,
    by rw [subtract,cNorm_ofReal_nonneg (Preorder.le_of_lt hr)]; exact hδR⟩
  obtain ⟨u,hu⟩ := taylor
  obtain ⟨B,hB,bound⟩ := hu.bounded_terms
  have hC : 0≤C := by
    have h := growth 0 (by grind only); rw [Real.exp_zero,Semiring.mul_one] at h
    exact IsPreorder.le_trans _ _ _ (Real.abs_nonneg _) h
  refine ⟨B+C,fun t ht => ⟨fun v hv => IsPreorder.le_trans _ _ _ (growth v hv)
    (OrderedRing.mul_le_mul_of_nonneg_right (by grind only) (Preorder.le_of_lt (Real.exp_pos v))),fun k => ?_⟩⟩
  let F := fun v : Real => ofReal (v^k*Real.exp (-(3*v))*E v)
  let G := laplaceMomentKernel E k z
  have openRight : OpenDomain (fun w : Complex => 2<w.re) := by
    intro w hw
    exact ⟨w.re-2,by grind only,fun v near => by have h := (coordinates_le_cNorm (v-w)).1.1; rw [sub_re] at h; grind only⟩
  have zR : 2<z.re := by change (2 : Real)<4; grind only
  have derivEq := (iteratedDeriv_congr_on_open openRight agree k zR).trans (iteratedDeriv_laplace regular growth zR k)
  have ih := integrable_laplaceMomentKernel hC regular growth zR k
  obtain ⟨I,hI⟩ := ih
  have idG : intIoi G=I := hI.intIoi_eq
  have scale (v : Real) : (-1 : Complex)^k*G v=F v := by
    have e : (1-z)*ofReal v=ofReal (-(3*v)) := by dsimp [z]; ton_prove
    dsimp only [G,F,laplaceMomentKernel]
    rw [e,exp_ofReal,← Semiring.mul_assoc,← Semiring.mul_assoc,← CommSemiring.mul_pow,
      show (-1 : Complex)*(-ofReal v)=ofReal v by grind only,←ofReal_pow,ofReal_mul,ofReal_mul]
    grind only
  have hF := hI.mul_left ((-1 : Complex)^k)
  change HasIntegralIoi (fun v => (-1 : Complex)^k*G v) _ at hF
  rw [funext scale] at hF
  refine ⟨⟨_,hF⟩,?_⟩
  have nF : cNorm (intIoi F)=cNorm (iteratedDeriv k Φ z) := by
    rw [hF.intIoi_eq,cNorm_mul,cNorm_pow,cNorm_neg,cNorm_one,Semiring.one_pow,Semiring.one_mul,derivEq,idG]
  have b := bound k
  rw [subtract,cNorm_mul,cNorm_mul,cNorm_inv,cNorm_natCast,cNorm_pow,cNorm_ofReal_nonneg (Preorder.le_of_lt hr)] at b
  have fp : 0<(fact k : Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (fact_pos k))
  have rp := Real.pow_pos_of_pos hr k
  have scaleB := OrderedRing.mul_le_mul_of_nonneg_left b (Preorder.le_of_lt fp)
  rw [show (fact k : Real)*((fact k : Real)⁻¹*R^k*cNorm (iteratedDeriv k Φ z))=
      R^k*cNorm (iteratedDeriv k Φ z) by have := Field.mul_inv_cancel (show (fact k : Real)≠0 by grind only); grind only] at scaleB
  have bt := OrderedRing.mul_le_mul_of_nonneg_left (show B≤t by grind only) (Preorder.le_of_lt fp)
  change cNorm (intIoi F)≤_
  rw [nF]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right rp).mp
  rw [Field.div_mul_cancel (show R^k≠0 by grind only)]
  grind only

theorem IsPolar.eventually_moment_le {E : Real → Real} {r : Complex → Complex} (polar : IsPolar E r) :
    ∃ δ : Real, 0<δ ∧ ∀ R : Real, 3<R → R<3+δ → ∃ T : Real, ∀ t : Real, T≤t →
      (∀ v : Real, 0≤v → Real.abs (E v)≤t*Real.exp v) ∧ ∀ k : Nat,
      let F := fun v : Real => ofReal (v^k*Real.exp (-(3*v))*E v)
      IntegrableIoi F ∧ cNorm (intIoi F)≤(fact k : Real)*t/R^k :=
  IsPolarOn.eventually_moment_le polar


end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

theorem Real.ceil_lt_add_one {x : Real} (hx : 0≤x) : (ceil x : Real)<x+1 := by
  obtain ⟨_,minimal⟩ := ceil_spec x
  cases eq : ceil x with
  | zero => rw [Semiring.natCast_zero]; grind only
  | succ k =>
    have lt : (k : Real)<x := by
      by_cases h : x≤(k : Real)
      · have b := minimal k h; omega
      · grind only
    rw [Semiring.natCast_succ]; grind only

@[ton_fold] theorem Complex.ofReal_div (x y : Real) : ofReal (x/y)=ofReal x/ofReal y := by
  by_cases h : y=0
  · subst y; rw [Field.div_eq_mul_inv,Field.inv_zero,Semiring.mul_zero,show ofReal 0=0 from rfl,
      Field.div_eq_mul_inv,Field.inv_zero,Semiring.mul_zero]
  have hn : ofReal y≠0 := by intro e; exact h (congrArg Complex.re e)
  have eq : ofReal (x/y)*ofReal y=ofReal x := by rw [←ofReal_mul,Field.div_mul_cancel h]
  conv => rhs; rw [Field.div_eq_mul_inv,←eq,Semiring.mul_assoc,Field.mul_inv_cancel hn,Semiring.mul_one]

theorem hasIntegralIoi_real_laplace_pow {R : Real} (hR : 0<R) (k : Nat) :
    HasIntegralIoi (fun v : Real => ofReal (v^k*Real.exp (-(R*v)))) (ofReal ((fact k : Real)/R^(k+1))) := by
  have h := hasIntegralIoi_laplace_pow (s:=ofReal R) hR k
  have cast (n : Nat) : ofReal (n : Real)=(n : Complex) := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Semiring.natCast_succ,Semiring.natCast_succ,ofReal_add,ih]; rfl
  rw [ofReal_div,ofReal_pow,cast]
  have funEq (v : Real) : ofReal (v^k*Real.exp (-(R*v)))=(ofReal v)^k*exp (-(ofReal R*ofReal v)) := by
    rw [ofReal_mul,ofReal_pow,←exp_ofReal,show ofReal (-(R*v))= -(ofReal R*ofReal v) by ton_prove]
  rwa [funext funEq]

private theorem polar_window_majorant {t X R : Real} {E F : Real → Real} (ht : 9≤t)
    (hX : 0≤X) (hXe : X≤Real.exp t) (hR : R<4)
    (growth : ∀ v, 0≤v → Real.abs (E v)≤t*Real.exp v)
    (growth' : ∀ v, 0≤v → Real.abs (F v)≤t*Real.exp v)
    (window : ∀ v, t≤v → v≤t^2 → Real.exp (-t)<E v-X*F v)
    (v : Real) (hv : 0<v) :
    0≤Real.exp (7*t)*Real.exp (-(R*v)) + Real.exp (2*t-t^2)*Real.exp (-v) +
      Real.exp (-(3*v))*(E v-X*F v-Real.exp (-t)) := by
  have pos := Real.exp_pos (-(3*v))
  have p := OrderedRing.mul_pos (Real.exp_pos (7*t)) (Real.exp_pos (-(R*v)))
  have q := OrderedRing.mul_pos (Real.exp_pos (2*t-t^2)) (Real.exp_pos (-v))
  by_cases inside : t≤v ∧ v≤t^2
  · have := OrderedRing.mul_pos pos (show 0<E v-X*F v-Real.exp (-t) by have := window v inside.1 inside.2; grind only)
    grind only
  have top := Real.add_one_le_exp t
  have ex := Real.exp_pos t
  have tnon : 0≤t := by grind only
  have g := growth v (Preorder.le_of_lt hv)
  have g' := growth' v (Preorder.le_of_lt hv)
  have s₁ : -t*Real.exp v≤E v := by unfold Real.abs at g; split at g <;> have := OrderedRing.mul_nonneg tnon (Preorder.le_of_lt (Real.exp_pos v)) <;> grind only
  have s₂ : F v≤t*Real.exp v := by unfold Real.abs at g'; split at g' <;> grind only
  have s₃ := OrderedRing.mul_le_mul_of_nonneg_left s₂ hX
  have s₄ := Real.exp_mono (show -t≤v by grind only)
  have s₅ := OrderedRing.mul_le_mul_of_nonneg_left hXe tnon
  have s₆ := OrderedRing.mul_le_mul_of_nonneg_left top (Preorder.le_of_lt ex)
  have coeff : t+t*X+1≤Real.exp t*Real.exp t := by grind only
  have estimate := OrderedRing.mul_le_mul_of_nonneg_right coeff (Preorder.le_of_lt (Real.exp_pos v))
  have est := OrderedRing.mul_le_mul_of_nonneg_left
    (show -(Real.exp t*Real.exp t*Real.exp v)≤E v-X*F v-Real.exp (-t) by grind only) (Preorder.le_of_lt pos)
  have identity : Real.exp (-(3*v))*(-(Real.exp t*Real.exp t*Real.exp v))= -Real.exp (2*t-2*v) := by
    rw [show Real.exp (-(3*v))*(-(Real.exp t*Real.exp t*Real.exp v))= -((Real.exp t*Real.exp t*Real.exp v)*Real.exp (-(3*v))) by grind only]
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,show t+t+v+ -(3*v)=2*t-2*v by grind only]
  rw [identity] at est
  by_cases small : v<t
  · have rv := OrderedRing.mul_lt_mul_of_pos_right hR hv
    have lo := Real.exp_mono (show 2*t-2*v≤7*t+ -(R*v) by grind only)
    rw [Real.exp_add] at lo
    grind only
  have lo := Real.exp_mono (show 2*t-2*v≤2*t-t^2+ -v by grind only)
  rw [Real.exp_add] at lo
  grind only

theorem Real.exp_sub_nat_mul_log {a : Real} (ha : 0<a) (x : Real) (n : Nat) :
    exp (x-(n : Real)*log a)=exp x/a^n := by
  rw [←log_pow ha,Ring.sub_eq_add_neg,exp_add,exp_neg,exp_log (pow_pos_of_pos ha n),Field.div_eq_mul_inv]

/-- With the moment order nearest t²/9 from above, all three positive errors
    together are smaller than the negative Laplace moment. -/
private theorem polar_window_budget {t R X : Real} (ht : 9≤t) (hR : 3<R)
    (hscale : 100≤t*(Real.log R-Real.log 3)) (hX : X≤Real.exp t) :
    let k := Real.ceil (t^2/9)
    Real.exp (7*t)/R^(k+1) + Real.exp (2*t-t^2) + (t+t*X)/R^k < Real.exp (-t)/(3 : Real)^(k+1) := by
  let k := Real.ceil (t^2/9)
  let d := Real.log R-Real.log 3
  have h3 : (0 : Real)<3 := by grind only
  have hr : 0<R := by grind only
  have dp := Real.log_strictMono h3 hR
  have kk : t^2/9≤(k : Real) := (Real.ceil_spec _).1
  have kp := OrderedRing.natCast_nonneg (R:=Real) (a:=k)
  have ku : (k : Real)<t^2/9+1 := Real.ceil_lt_add_one (by have := OrderedRing.sq_nonneg (a:=t); grind only)
  have lower := OrderedRing.mul_le_mul_of_nonneg_right kk (show 0≤d by dsimp [d]; grind only)
  have larg := OrderedRing.mul_le_mul_of_nonneg_left hscale (show 0≤t by grind only)
  have drift : 9*t≤(k : Real)*d := by change 100≤t*d at hscale; change t*100≤t*(t*d) at larg; grind only
  have l3 := Real.log_le_self h3
  have lr := Real.log_strictMono (show (0 : Real)<1 by grind only) (show 1<R by grind only)
  rw [Real.log_one] at lr
  let B := Real.exp (-2*t-(k : Real)*Real.log 3)
  have e1 : Real.exp (7*t)/R^(k+1)≤B := by
    rw [←Real.exp_sub_nat_mul_log hr]
    apply Real.exp_mono
    rw [Semiring.natCast_succ]
    dsimp only [d] at drift
    grind only
  have e2 : Real.exp (2*t-t^2)≤B := by
    apply Real.exp_mono
    have x := OrderedRing.mul_le_mul_of_nonneg_left l3 kp
    have y := OrderedRing.mul_le_mul_of_nonneg_right ht (show 0≤t by grind only)
    grind only
  have tnon : 0≤t := by grind only
  have ex := Real.exp_pos t
  have xx := OrderedRing.mul_le_mul_of_nonneg_left hX tnon
  have texp := Real.add_one_le_exp t
  have prod := OrderedRing.mul_le_mul_of_nonneg_left texp (Preorder.le_of_lt ex)
  have Xupper : t+t*X≤Real.exp (2*t) := by rw [show 2*t=t+t by grind only,Real.exp_add]; grind only
  have e3 : (t+t*X)/R^k≤B := by
    have le := OrderedRing.mul_le_mul_of_nonneg_right Xupper (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (Real.pow_pos_of_pos hr k)))
    rw [←Field.div_eq_mul_inv,←Field.div_eq_mul_inv,←Real.exp_sub_nat_mul_log hr] at le
    apply IsPreorder.le_trans _ _ _ le
    apply Real.exp_mono
    dsimp only [d] at drift
    grind only
  have target : 3*B<Real.exp (-t)/(3 : Real)^(k+1) := by
    have bpos : 0<B := Real.exp_pos _
    have nine := OrderedRing.mul_lt_mul_of_pos_right (show 9<Real.exp t by grind only) bpos
    have exactScale : Real.exp t*B=Real.exp (-t)/(3 : Real)^k := by
      dsimp only [B]; rw [←Real.exp_add,show t+(-2*t-(k : Real)*Real.log 3)= -t-(k : Real)*Real.log 3 by grind only,Real.exp_sub_nat_mul_log h3]
    rw [exactScale] at nine
    have ne := Real.pow_pos_of_pos h3 k
    rw [Semiring.pow_succ,Field.div_eq_mul_inv,Field.inv_mul,←Semiring.mul_assoc,←Field.div_eq_mul_inv]
    ton_prove
  change Real.exp (7*t)/R^(k+1) + Real.exp (2*t-t^2) + (t+t*X)/R^k < Real.exp (-t)/(3 : Real)^(k+1)
  grind only

/-- A polar pair has a second scale in every sufficiently large window [t,t²]. -/
theorem IsPolarOn.exists_window_sub_mul_le {D D' : Complex → Prop} {E E' : Real → Real} {r r' : Complex → Complex}
    (h : IsPolarOn D E r) (h' : IsPolarOn D' E' r') :
    ∃ T : Real, ∀ t : Real, T≤t → ∀ X : Real, 0≤X → X≤Real.exp t →
      ∃ u : Real, t≤u ∧ u≤t^2 ∧ E u-X*E' u≤Real.exp (-t) := by
  obtain ⟨a,ha,A⟩ := h.eventually_moment_le
  obtain ⟨b,hb,B⟩ := h'.eventually_moment_le
  obtain ⟨s,hs,sa,sb⟩ := common_radius ha hb
  obtain ⟨d,hd,ds,d1⟩ := common_radius hs (show (0 : Real)<1 by grind only)
  let R := 3+d/2
  have lo : 3<R := by dsimp [R]; grind only
  have hi : R<4 := by dsimp [R]; grind only
  obtain ⟨p,P⟩ := A R lo (by dsimp [R]; grind only)
  obtain ⟨q,Q⟩ := B R lo (by dsimp [R]; grind only)
  let Δ := Real.log R-Real.log 3
  have dpos : 0<Δ := by have := Real.log_strictMono (show (0 : Real)<3 by grind only) lo; dsimp only [Δ]; grind only
  let T := Real.abs p+Real.abs q+100/Δ+9
  have absLe (x : Real) : x≤Real.abs x := by unfold Real.abs; split <;> grind only
  have ft : 0<100/Δ := by rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr dpos)
  have np := Real.abs_nonneg p
  have nq := Real.abs_nonneg q
  refine ⟨T,fun t ht X hx htX => ?_⟩
  change Real.abs p+Real.abs q+100/Δ+9≤t at ht
  have pt : p≤t := by have := absLe p; grind only
  have qt : q≤t := by have := absLe q; grind only
  have large : 9≤t := by grind only
  have gap : 100≤t*Δ := by
    have u := OrderedRing.mul_le_mul_of_nonneg_right (show 100/Δ≤t by grind only) (Preorder.le_of_lt dpos)
    rwa [Field.div_mul_cancel (show Δ≠0 by grind only)] at u
  obtain ⟨mE,mk⟩ := P t pt
  obtain ⟨mE',mk'⟩ := Q t qt
  by_cases yes : ∃ u : Real, t≤u ∧ u≤t^2 ∧ E u-X*E' u≤Real.exp (-t)
  · exact yes
  have fail (v : Real) (h₁ : t≤v) (h₂ : v≤t^2) : Real.exp (-t)<E v-X*E' v := by
    by_cases le : E v-X*E' v≤Real.exp (-t)
    · exact (yes ⟨v,h₁,h₂,le⟩).elim
    · grind only
  let k := Real.ceil (t^2/9)
  let lf (v a : Real) := v^k*Real.exp (-(a*v))
  let factR := (fact k : Real)
  let J (a : Real) := factR/a^(k+1)
  have integral (a : Real) (ha : 0<a) : HasIntegralIoi (fun v => ofReal (lf v a)) (ofReal (J a)) :=
    hasIntegralIoi_real_laplace_pow ha k
  obtain ⟨⟨I,hiE⟩,normE⟩ := mk k
  obtain ⟨⟨I',hiE'⟩,normE'⟩ := mk' k
  rw [hiE.intIoi_eq] at normE
  rw [hiE'.intIoi_eq] at normE'
  have h₁ := (integral R (by grind only)).mul_left (ofReal (Real.exp (7*t)))
  have h₂ := (integral 1 (by grind only)).mul_left (ofReal (Real.exp (2*t-t^2)))
  have h₃ := hiE.sub (hiE'.mul_left (ofReal X))
  have h₄ := (integral 3 (by grind only)).mul_left (ofReal (Real.exp (-t)))
  let G := fun v => v^k*(Real.exp (7*t)*Real.exp (-(R*v))+Real.exp (2*t-t^2)*Real.exp (-v)+
    Real.exp (-(3*v))*(E v-X*E' v-Real.exp (-t)))
  have sum := (((h₁.add h₂).add h₃).sub h₄)
  have eq (v : Real) :
      ofReal (Real.exp (7*t))*ofReal (lf v R)+ofReal (Real.exp (2*t-t^2))*ofReal (lf v 1)+
        (ofReal (lf v 3*E v)-ofReal X*ofReal (lf v 3*E' v))-ofReal (Real.exp (-t))*ofReal (lf v 3)=ofReal (G v) := by
    dsimp only [lf,G]
    rw [Semiring.one_mul]
    apply Complex.ext <;> simp only [ofReal_re,ofReal_im,sub_re,sub_im,add_re,add_im,mul_re,mul_im] <;> grind only
  change HasIntegralIoi (fun v => ofReal (Real.exp (7*t))*ofReal (lf v R)+ofReal (Real.exp (2*t-t^2))*ofReal (lf v 1)+
        (ofReal (lf v 3*E v)-ofReal X*ofReal (lf v 3*E' v))-ofReal (Real.exp (-t))*ofReal (lf v 3)) _ at sum
  rw [funext eq] at sum
  have positive := intIoi_nonneg (f:=G) ⟨_,sum⟩ (fun v hv => OrderedRing.mul_nonneg
    (Preorder.le_of_lt (Real.pow_pos_of_pos hv k)) (polar_window_majorant large hx htX hi mE mE' fail v hv))
  rw [sum.intIoi_eq] at positive
  simp only [add_re,sub_re,mul_re,ofReal_re,ofReal_im,Semiring.zero_mul,Semiring.mul_zero] at positive
  have j1 : J 1=factR := by dsimp [J]; rw [Semiring.one_pow,Field.div_eq_mul_inv,Field.inv_one,Semiring.mul_one]
  rw [j1] at positive
  have i₁ := re_le_cNorm I
  have i₂ := (coordinates_le_cNorm I').1.1
  have i₃ := OrderedRing.mul_le_mul_of_nonneg_left (show -I'.re≤factR*t/R^k by change cNorm I'≤factR*t/R^k at normE'; grind only) hx
  have upper := polar_window_budget large lo gap htX
  change Real.exp (7*t)/R^(k+1)+Real.exp (2*t-t^2)+(t+t*X)/R^k < Real.exp (-t)/(3 : Real)^(k+1) at upper
  have fp : 0<factR := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (fact_pos k))
  have total := OrderedRing.mul_lt_mul_of_pos_left upper fp
  change cNorm I≤factR*t/R^k at normE
  dsimp only [J] at positive
  simp only [Field.div_eq_mul_inv] at positive normE i₃ total
  grind only

theorem IsPolar.exists_window_sub_mul_le {E E' : Real → Real} {r r' : Complex → Complex}
    (h : IsPolar E r) (h' : IsPolar E' r') :
    ∃ T : Real, ∀ t : Real, T≤t → ∀ X : Real, 0≤X → X≤Real.exp t →
      ∃ u : Real, t≤u ∧ u≤t^2 ∧ E u-X*E' u≤Real.exp (-t) :=
  IsPolarOn.exists_window_sub_mul_le h h'


end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

/-- A limit on a punctured complex disc has a unique value. -/
theorem PuncturedLimit.unique {f : Complex → Complex} {z x y : Complex}
    (hx : PuncturedLimit f z x) (hy : PuncturedLimit f z y) : x=y := by
  apply Classical.byContradiction
  intro h
  have pos : 0<cNorm (x-y) := by have := cNorm_nonneg (x-y); have := cNorm_eq_zero_iff (x-y); grind only
  let e := cNorm (x-y)/3
  have ep : 0<e := by dsimp [e]; grind only
  obtain ⟨a,ha,hA⟩ := hx e ep
  obtain ⟨b,hb,hB⟩ := hy e ep
  obtain ⟨d,hd,da,db⟩ := common_radius ha hb
  let w := z+ofReal (d/2)
  have dw : w-z=ofReal (d/2) := by dsimp [w]; grind only
  have dist : cNorm (w-z)=d/2 := by rw [dw,cNorm_ofReal_nonneg (by grind only)]
  have nz : w≠z := by intro eq; rw [eq,show z-z=0 by grind only,cNorm_zero] at dist; grind only
  have u := hA w nz (by grind only)
  have v := hB w nz (by grind only)
  have tr := cNorm_add_le (-(f w-x)) (f w-y)
  rw [show -(f w-x)+(f w-y)=x-y by grind only,cNorm_neg] at tr
  dsimp only [e] at u v
  grind only

theorem AnalyticAt.puncturedLimit {f : Complex → Complex} {z : Complex}
    (h : AnalyticAt f z) : PuncturedLimit f z (f z) := by
  intro e he
  obtain ⟨r,hr,H⟩ := h.continuousAt e he
  exact ⟨r,hr,fun w _ hw => H w hw⟩

/-- At a regular point multiplication by the centered coordinate gives residue zero. -/
theorem AnalyticAt.zero_residue {f : Complex → Complex} {z : Complex} (h : AnalyticAt f z) :
    PuncturedLimit (fun w => (w-z)*f w) z 0 := by
  have H := ((analyticAt_id z).add (analyticAt_const (-z) z)).mul h
  change AnalyticAt (fun w => (w-z)*f w) z at H
  simpa only [AddCommGroup.sub_self,Semiring.zero_mul] using H.puncturedLimit

/-- The regularity condition in a polar datum kills every residue in the closed right half-plane. -/
theorem IsPolar.residue_zero_of_one_le_re {E : Real → Real} {r : Complex → Complex}
    (hp : IsPolar E r) {z : Complex} (hz : 1≤z.re) : r z=0 := by
  obtain ⟨_,_,F,_,_,_,⟨U,_,right,analytic⟩,res⟩ := hp
  have A := analytic z (right z hz)
  have P := res z (by grind only)
  apply P.unique
  by_cases eq : z=1
  · subst z
    simpa only [AddCommGroup.sub_self,Semiring.zero_mul] using A.puncturedLimit
  have nz : z-1≠0 := by intro h; apply eq; grind only
  apply AnalyticAt.zero_residue
  apply (A.div_linear eq).congrNear (R:=cNorm (z-1)) (by have := cNorm_nonneg (z-1); have := cNorm_eq_zero_iff (z-1); grind only)
  intro w hw
  have hn : w-1≠0 := by
    intro h
    have e : w=1 := by grind only
    rw [e,show (1:Complex)-z= -(z-1) by grind only,cNorm_neg] at hw
    grind only
  change (w-1)*F w/(w-1)=F w
  rw [CommSemiring.mul_comm,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.mul_inv_cancel hn,Semiring.mul_one]

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

/-- Two germs may agree away from the center even if their assigned values differ there. -/
def PuncturedEqAt (f g : Complex → Complex) (z : Complex) : Prop :=
  ∃ R : Real, 0<R ∧ ∀ w, w≠z → cNorm (w-z)<R → f w=g w

private theorem exists_other_point {z : Complex} {r : Real} (hr : 0<r) :
    ∃ w : Complex, w≠z ∧ cNorm (w-z)<r := by
  let w := z+ofReal (r/2)
  have dist : cNorm (w-z)=r/2 := by
    rw [show w-z=ofReal (r/2) by dsimp [w]; grind only,cNorm_ofReal_nonneg (by grind only)]
  refine ⟨w,fun h => ?_,by grind only⟩
  rw [h,AddCommGroup.sub_self,cNorm_zero] at dist
  grind only

private theorem puncturedEq_or_ne {f : Complex → Complex} {z : Complex} (h : MeromorphicAt f z) :
    PuncturedEqAt f (fun _ => 0) z ∨ ∃ R : Real, 0<R ∧ ∀ w, w≠z → cNorm (w-z)<R → f w≠0 := by
  obtain ⟨n,g,hg,r,hr,agree⟩ := h
  rcases hg.isolated_or_locallyZero with ⟨s,hs,zero⟩ | ⟨s,hs,nonzero⟩
  · obtain ⟨d,hd,dr,ds⟩ := common_radius hr hs
    refine Or.inl ⟨d,hd,fun w hw close => ?_⟩
    have h0 := agree w hw (by grind only)
    rw [zero w (by grind only)] at h0
    have nz : w-z≠0 := by intro e; exact hw (by grind only)
    exact (Field.of_mul_eq_zero h0).resolve_left (fun hp => nz (Field.of_pow_eq_zero _ _ hp))
  · obtain ⟨d,hd,dr,ds⟩ := common_radius hr hs
    exact Or.inr ⟨d,hd,fun w hw close eq => nonzero w hw (by grind only) (by
      rw [← agree w hw (by grind only),eq,Semiring.mul_zero])⟩

private theorem MeromorphicAt.localPuncturedVanishing {f : Complex → Complex} {z : Complex}
    (h : MeromorphicAt f z) : ∃ d : Real, 0<d ∧ ∀ w, cNorm (w-z)<d →
      (PuncturedEqAt f (fun _ => 0) w ↔ PuncturedEqAt f (fun _ => 0) z) := by
  rcases puncturedEq_or_ne h with ⟨r,hr,zero⟩ | ⟨r,hr,nz⟩
  · refine ⟨r/2,by grind only,fun w near => ⟨fun _ => ⟨r,hr,zero⟩,fun _ => ?_⟩⟩
    by_cases same : w=z
    · exact same ▸ ⟨r,hr,zero⟩
    obtain ⟨b,hb,away⟩ := radius_avoiding same
    obtain ⟨d,hd,db,dr⟩ := common_radius hb (show 0<r/2 by grind only)
    refine ⟨d,hd,fun u _ close => zero u (away u (by grind only)) ?_⟩
    have tr := cNorm_add_le (u-w) (w-z)
    rw [show u-w+(w-z)=u-z by grind only] at tr
    grind only
  · have no (w : Complex) (near : cNorm (w-z)<r/2) : ¬ PuncturedEqAt f (fun _ => 0) w := by
      rintro ⟨a,ha,zero⟩
      by_cases same : w=z
      · subst w
        obtain ⟨d,hd,da,dr⟩ := common_radius ha hr
        obtain ⟨u,un,small⟩ := exists_other_point (z:=z) hd
        exact nz u un (by grind only) (zero u un (by grind only))
      obtain ⟨b,hb,away⟩ := radius_avoiding same
      obtain ⟨s,hs,sa,sb⟩ := common_radius ha hb
      obtain ⟨d,hd,ds,dr⟩ := common_radius hs (show 0<r/2 by grind only)
      obtain ⟨u,un,small⟩ := exists_other_point (z:=w) hd
      have tr := cNorm_add_le (u-w) (w-z)
      rw [show u-w+(w-z)=u-z by grind only] at tr
      exact nz u (away u (by grind only)) (by grind only) (zero u un (by grind only))
    refine ⟨r/2,by grind only,fun w near => ⟨fun h => (no w near h).elim,fun h => ?_⟩⟩
    exact (no z (by rw [AddCommGroup.sub_self,cNorm_zero]; grind only) h).elim

/-- Equality of meromorphic germs propagates along a segment in their common domain. -/
theorem meromorphic_zero_on_segment {f : Complex → Complex} {z w : Complex}
    (mer : ∀ t : Real, 0≤t → t≤1 → MeromorphicAt f (z+ofReal t*(w-z)))
    (hz : PuncturedEqAt f (fun _ => 0) z) : PuncturedEqAt f (fun _ => 0) w := by
  classical
  let p := fun t : Real => z+ofReal t*(w-z)
  have p0 : p 0=z := by dsimp [p]; ton_prove
  have p1 : p 1=w := by dsimp [p]; ton_prove
  have dist (t u : Real) : cNorm (p t-p u)=Real.abs (t-u)*cNorm (w-z) := by
    rw [show p t-p u=ofReal (t-u)*(w-z) by dsimp [p]; ton_prove,cNorm_mul,cNorm_ofReal]
  by_cases hw : PuncturedEqAt f (fun _ => 0) w
  · exact hw
  let sign := fun t : Real => if PuncturedEqAt f (fun _ => 0) (p t) then (1:Real) else -1
  have hc (c : Real) (hc : 0≤c) (hc' : c≤1) (ε : Real) (he : 0<ε) :
      ∃ δ : Real, 0<δ ∧ ∀ t : Real, 0≤t → t≤1 → Real.abs (t-c)<δ → Real.abs (sign t-sign c)<ε := by
    obtain ⟨r,hr,agree⟩ := (mer c hc hc').localPuncturedVanishing
    have hb := cNorm_nonneg (w-z)
    obtain ⟨hd,hm⟩ := scale_tolerance_choice hb hr
    refine ⟨r/(cNorm (w-z)+1),hd,fun t _ _ near => ?_⟩
    have bound := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt near) hb
    have eq := agree (p t) (by rw [dist]; exact Preorder.lt_of_le_of_lt bound hm)
    have same : sign t=sign c := by dsimp [sign]; rw [eq]
    rw [same,AddCommGroup.sub_self,Real.abs_of_nonneg (by grind only)]
    exact he
  have left : 0≤sign 0 := by dsimp [sign]; rw [p0,ite_eq_left hz]; grind only
  have right : sign 1≤0 := by dsimp [sign]; rw [p1,ite_eq_right hw]; grind only
  obtain ⟨c,_,_,eq⟩ := Real.exists_zero_of_sign_change (by grind only) left right hc
  dsimp [sign] at eq
  split at eq <;> grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

/-- The difference with an analytic germ is meromorphic wherever the first germ is. -/
theorem MeromorphicAt.sub_analytic {f g : Complex → Complex} {z : Complex}
    (hf : MeromorphicAt f z) (hg : AnalyticAt g z) : MeromorphicAt (fun w => f w-g w) z := by
  obtain ⟨n,u,hu,r,hr,agree⟩ := hf
  have lin := (analyticAt_id z).add (analyticAt_const (-z) z)
  change AnalyticAt (fun w => w-z) z at lin
  have pow (k : Nat) : AnalyticAt (fun w => (w-z)^k) z := by
    induction k with
    | zero => simpa only [Semiring.pow_zero] using analyticAt_const 1 z
    | succ k ih => simpa only [Semiring.pow_succ] using ih.mul lin
  have neg := ((pow n).mul hg).mul_left (-1)
  refine ⟨n,_,hu.add neg,r,hr,fun w ne near => ?_⟩
  change (w-z)^n*(f w-g w)=u w + (-1)*((w-z)^n*g w)
  rw [← agree w ne near]
  grind only

/-- A meromorphic continuation that agrees with an analytic function on one disc
in a right half-plane agrees on punctured neighborhoods throughout the half-plane. -/
theorem meromorphic_identity_on_halfPlane {f g : Complex → Complex} {a : Real} {z : Complex}
    (hf : MeromorphicOn f (fun w => a<w.re)) (hg : AnalyticOn g (fun w => a<w.re))
    (hz : a<z.re) (agree : PuncturedEqAt f g z) {w : Complex} (hw : a<w.re) :
    PuncturedEqAt f g w := by
  have subeq (v : Complex) :
      PuncturedEqAt (fun u => f u-g u) (fun _ => 0) v ↔ PuncturedEqAt f g v := by
    constructor <;> rintro ⟨r,hr,h⟩ <;> refine ⟨r,hr,fun u hu near => ?_⟩ <;>
      have val := h u hu near <;> dsimp only at val ⊢ <;> grind only
  apply (subeq w).mp
  apply meromorphic_zero_on_segment (z:=z) _ ((subeq z).mpr agree)
  intro t ht ht'
  have interior : a<(z+ofReal t*(w-z)).re := by
    simp only [add_re,mul_re,ofReal_re,ofReal_im,sub_re]
    have h₁ := OrderedRing.mul_nonneg (show 0≤1-t by grind only) (show 0≤z.re-a by grind only)
    have h₂ := OrderedRing.mul_nonneg ht (show 0≤w.re-a by grind only)
    by_cases eq : t=0
    · rw [eq]; grind only
    have pos := OrderedRing.mul_pos (show 0<t by grind only) (show 0<w.re-a by grind only)
    grind only
  exact (hf _ interior).sub_analytic (hg _ interior)

theorem PuncturedLimit.congr {f g : Complex → Complex} {z v : Complex}
    (hf : PuncturedLimit f z v) (agree : PuncturedEqAt f g z) : PuncturedLimit g z v := by
  obtain ⟨r,hr,eq⟩ := agree
  intro ε he
  obtain ⟨s,hs,close⟩ := hf ε he
  obtain ⟨d,hd,dr,ds⟩ := common_radius hr hs
  exact ⟨d,hd,fun w hw near => by rw [← eq w hw (by grind only)]; exact close w hw (by grind only)⟩

/-- Holomorphic continuation of the polar Laplace integral across a half-plane
forces every residue there to vanish. -/
theorem IsPolar.residue_zero_of_analytic_laplace {E : Real → Real} {r : Complex → Complex}
    (polar : IsPolar E r) {a : Real} {L : Complex → Complex}
    (hol : AnalyticOn L (fun z => a<z.re))
    (agree : ∀ z : Complex, a<z.re → 2<z.re →
      L z=intIoi (fun v => ofReal (E v)*exp ((1-z)*ofReal v))) {w : Complex}
    (hw : a<w.re) (pos : 0<w.re) : r w=0 := by
  obtain ⟨_,_,F,mero,_,orig,_,res⟩ := polar
  let z := ofReal (Real.abs a+4)
  have bounds := (Real.abs_le_iff a (Real.abs a)).mp (IsPreorder.le_refl _)
  have start : a<z.re := by change a<Real.abs a+4; grind only
  have h : PuncturedEqAt F L z := by
    refine ⟨1,by grind only,fun v _ near => ?_⟩
    have d := (coordinates_le_cNorm (v-z)).1.1
    rw [sub_re] at d
    change -cNorm (v-z)≤v.re-(Real.abs a+4) at d
    have h2 : 2<v.re := by have := Real.abs_nonneg a; grind only
    rw [orig v h2,agree v (by grind only) h2]
  obtain ⟨d,hd,eq⟩ := meromorphic_identity_on_halfPlane (fun s _ => mero s trivial) hol start h hw
  apply (res w pos).unique
  apply (hol w hw).zero_residue.congr
  exact ⟨d,hd,fun u hn near => congrArg ((u-w)*·) (eq u hn near).symm⟩

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

/-- An eventual one-sided exponential bound can be made global on the
positive half-line by a single positive constant. -/
theorem exists_laplace_majorant {E : Real → Real} {C β : Real} (hβ : 0<β)
    (growth : ∀ v, 0≤v → Real.abs (E v)≤C*Real.exp v)
    (eventual : ∃ Y : Real, ∀ v, Y≤v → E v≤Real.exp ((β-1)*v)) :
    ∃ K : Real, 1≤K ∧ ∀ v, 0≤v → E v≤K*Real.exp ((β-1)*v) := by
  obtain ⟨Y,after⟩ := eventual
  have cpos : 0≤C := by
    have h := growth 0 (by grind only)
    rw [Real.exp_zero,Semiring.mul_one] at h
    exact IsPreorder.le_trans _ _ _ (Real.abs_nonneg _) h
  let K := 1+C*Real.exp (2*Real.abs Y)
  have cp := OrderedRing.mul_nonneg cpos (Preorder.le_of_lt (Real.exp_pos (2*Real.abs Y)))
  have hK : 1≤K := by dsimp [K]; grind only
  refine ⟨K,hK,fun v hv => ?_⟩
  let p := Real.exp ((β-1)*v)
  have hp : 0≤p := Preorder.le_of_lt (Real.exp_pos _)
  by_cases hy : Y≤v
  · have k := OrderedRing.mul_le_mul_of_nonneg_right hK hp
    have bound := after v hy
    change E v≤p at bound
    change E v≤K*p
    grind only
  have vb : v≤Real.abs Y := by
    have b := (Real.abs_le_iff Y (Real.abs Y)).mp (IsPreorder.le_refl _)
    grind only
  have non := OrderedRing.mul_nonneg (Preorder.le_of_lt hβ) hv
  have eb := Real.exp_mono (show (2-β)*v≤2*Real.abs Y by grind only)
  have b₁ := OrderedRing.mul_le_mul_of_nonneg_right eb hp
  change Real.exp ((2-β)*v)*Real.exp ((β-1)*v)≤_ at b₁
  rw [←Real.exp_add,show (2-β)*v+(β-1)*v=v by grind only] at b₁
  have b₂ := OrderedRing.mul_le_mul_of_nonneg_left b₁ cpos
  have b₃ := (Real.abs_le_iff _ _).mp (growth v hv)
  change E v≤K*p
  dsimp only [K]; grind only

/-- The positive comparison transform has nonnegative real moments at every
real center strictly to the right of both original convergence bounds. -/
theorem landau_nonnegative_moments {E : Real → Real} {C β K x : Real}
    (regular : LocallyIntegrableIoi (fun v => ofReal (E v)))
    (growth : ∀ v, 0≤v → Real.abs (E v)≤C*Real.exp v)
    (bound : ∀ v, 0≤v → E v≤K*Real.exp ((β-1)*v))
    (hx : 2<x) (hβx : β<x) (k : Nat) :
    ∃ m : Real, 0≤m ∧ ofReal (K*((fact k : Real)/(x-β)^(k+1))) -
      (-1 : Complex)^k*intIoi (laplaceMomentKernel E k (ofReal x))=ofReal m := by
  have hC : 0≤C := by
    have h := growth 0 (by grind only); rw [Real.exp_zero,Semiring.mul_one] at h
    exact IsPreorder.le_trans _ _ _ (Real.abs_nonneg _) h
  obtain ⟨I,hI⟩ := integrable_laplaceMomentKernel (s:=ofReal x) hC regular growth hx k
  have hP := (hasIntegralIoi_real_laplace_pow (R:=x-β) (by grind only) k).mul_left (ofReal K)
  have hE := hI.mul_left ((-1 : Complex)^k)
  let f := fun v : Real => v^k*Real.exp ((1-x)*v)*(K*Real.exp ((β-1)*v)-E v)
  have fn (v : Real) :
      ofReal K*ofReal (v^k*Real.exp (-((x-β)*v))) -
        (-1 : Complex)^k*laplaceMomentKernel E k (ofReal x) v = ofReal (f v) := by
    dsimp only [f,laplaceMomentKernel]
    rw [show (1-ofReal x)*ofReal v=ofReal ((1-x)*v) by ton_prove,exp_ofReal,
      show -ofReal v=(-1)*ofReal v by grind only,CommSemiring.mul_pow,
      show -((x-β)*v)=(1-x)*v+(β-1)*v by grind only,Real.exp_add]
    have sq : (-1:Complex)^k*(-1:Complex)^k=1 := by
      rw [←CommSemiring.mul_pow,show (-1:Complex)*(-1)=1 by grind only,Semiring.one_pow]
    simp only [ofReal_sub,ofReal_mul,ofReal_pow]
    grind only
  have both := hP.sub hE
  change HasIntegralIoi (fun v => ofReal K*ofReal (v^k*Real.exp (-((x-β)*v))) -
    (-1:Complex)^k*laplaceMomentKernel E k (ofReal x) v) _ at both
  rw [funext fn] at both
  let I₀ := ofReal K * ofReal ((fact k : Real)/(x-β)^(k+1)) - (-1:Complex)^k*I
  have nrm : cNorm I₀≤I₀.re := both.norm_le_of_bound both (fun v hv => by
    rw [cNorm_ofReal_nonneg ?_]
    · exact IsPreorder.le_refl _
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Preorder.le_of_lt (Real.pow_pos_of_pos hv k))
      (Preorder.le_of_lt (Real.exp_pos _))) (by have := bound v (Preorder.le_of_lt hv); grind only))
  have eq : cNorm I₀=I₀.re := by have := re_le_cNorm I₀; grind only
  have square := cNorm_sq I₀
  rw [eq] at square
  change I₀.re*I₀.re=I₀.re^2+I₀.im^2 at square
  have im := Field.of_pow_eq_zero I₀.im 2 (show I₀.im^2=0 by grind only)
  refine ⟨I₀.re,by rw [←eq]; exact cNorm_nonneg _,?_⟩
  rw [hI.intIoi_eq,ofReal_mul]
  change I₀=ofReal I₀.re
  exact Complex.ext rfl im

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

/-- Multiplication by a vanishing analytic factor kills a function with a finite limit. -/
theorem PuncturedLimit.analytic_zero_mul {f g : Complex → Complex} {z l : Complex}
    (hf : PuncturedLimit f z l) (hg : AnalyticAt g z) (zero : g z=0) :
    PuncturedLimit (fun w => g w*f w) z 0 := by
  intro ε he
  obtain ⟨b,hb,bound⟩ := hf 1 (by grind only)
  let B := cNorm l+1
  have hB : 0≤B := by dsimp [B]; have := cNorm_nonneg l; grind only
  obtain ⟨ηp,ηB⟩ := scale_tolerance_choice hB he
  obtain ⟨a,ha,small⟩ := hg.continuousAt _ ηp
  obtain ⟨d,hd,da,db⟩ := common_radius ha hb
  refine ⟨d,hd,fun w hw close => ?_⟩
  have lim := small w (by grind only)
  rw [zero,show g w-0=g w by grind only] at lim
  have bd := bound w hw (by grind only)
  have tr := cNorm_add_le (f w-l) l
  rw [show f w-l+l=f w by grind only] at tr
  have n : cNorm (f w)≤B := by dsimp [B]; grind only
  have p := OrderedRing.mul_le_mul_of_nonneg_left n (cNorm_nonneg (g w))
  have q := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt lim) hB
  change cNorm (g w*f w-0)<ε
  rw [show g w*f w-0=g w*f w by grind only,cNorm_mul]
  grind only

/-- A meromorphic germ with finite punctured limit has a holomorphic extension
whose value at the center is that limit. -/
theorem MeromorphicAt.extend_of_puncturedLimit {f : Complex → Complex} {z l : Complex}
    (hf : MeromorphicAt f z) (hl : PuncturedLimit f z l) :
    ∃ g : Complex → Complex, AnalyticAt g z ∧ g z=l ∧ PuncturedEqAt f g z := by
  obtain ⟨n,u,hu,r,hr,agree⟩ := hf
  have factor : PuncturedEqAt (fun w => (w-z)^n*f w) u z := ⟨r,hr,agree⟩
  clear agree
  induction n generalizing u with
  | zero =>
    have eq : PuncturedEqAt f u z := by simpa only [Semiring.pow_zero,Semiring.one_mul] using factor
    exact ⟨u,hu,(hu.puncturedLimit.unique (hl.congr eq)),eq⟩
  | succ n ih =>
    have pow (k : Nat) : AnalyticAt (fun w => (w-z)^k) z := by
      induction k with
      | zero => simpa only [Semiring.pow_zero] using analyticAt_const 1 z
      | succ k hk =>
        have lin := (analyticAt_id z).add (analyticAt_const (-z) z)
        change AnalyticAt (fun w => w-z) z at lin
        simpa only [Semiring.pow_succ] using hk.mul lin
    have cen : (fun w => (w-z)^(n+1)) z=0 := by
      simp only [AddCommGroup.sub_self,Semiring.pow_succ,Semiring.mul_zero]
    have uz : u z=0 := hu.puncturedLimit.unique ((hl.analytic_zero_mul (pow _) cen).congr factor)
    obtain ⟨d,hd,eq⟩ := factor
    have an : AnalyticAt (fun w => (w-z)*((w-z)^n*f w)) z := by
      apply hu.congrNear hd
      intro w near
      by_cases h : w=z
      · subst w
        rw [uz,AddCommGroup.sub_self,Semiring.zero_mul]
      · have step := eq w h near
        change (w-z)^(n+1)*f w=u w at step
        rw [Semiring.pow_succ] at step
        grind only
    obtain ⟨v,hv,b,hb,e⟩ := analytic_removable_linear an
    exact ih v hv ⟨b,hb,fun w hw near => (e w hw near).symm⟩

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

/-- Multiplying a meromorphic germ by its centered coordinate preserves meromorphy. -/
theorem MeromorphicAt.center_mul {f : Complex → Complex} {z : Complex} (hf : MeromorphicAt f z) :
    MeromorphicAt (fun w => (w-z)*f w) z := by
  obtain ⟨n,u,hu,r,hr,h⟩ := hf
  have lin := (analyticAt_id z).add (analyticAt_const (-z) z)
  refine ⟨n,fun w => (w-z)*u w,lin.mul hu,r,hr,fun w ne near => ?_⟩
  change (w-z)^n*((w-z)*f w)=(w-z)*u w
  rw [←h w ne near]; grind only

/-- A meromorphic singularity whose centered product tends to zero is removable. -/
theorem MeromorphicAt.extend_of_zero_residue {f : Complex → Complex} {z : Complex}
    (hf : MeromorphicAt f z) (zero : PuncturedLimit (fun w => (w-z)*f w) z 0) :
    ∃ g : Complex → Complex, AnalyticAt g z ∧ PuncturedEqAt f g z := by
  obtain ⟨u,hu,uz,d,hd,eq⟩ := hf.center_mul.extend_of_puncturedLimit zero
  have h : AnalyticAt (fun w => (w-z)*f w) z := by
    apply hu.congrNear hd
    intro w near
    by_cases same : w=z
    · subst w; rw [uz,AddCommGroup.sub_self,Semiring.zero_mul]
    · exact (eq w same near).symm
  obtain ⟨g,hg,s,hs,agree⟩ := analytic_removable_linear h
  exact ⟨g,hg,s,hs,fun w ne near => (agree w ne near).symm⟩

/-- At a real left endpoint, nonnegative real values arbitrarily close from
the right force the residue of a simple pole to be real and nonnegative. -/
theorem PuncturedLimit.real_residue_of_right_nonneg {f : Complex → Complex} {a : Real} {r : Complex}
    (limit : PuncturedLimit (fun w => (w-ofReal a)*f w) (ofReal a) r)
    (right : ∀ d : Real, 0<d → ∃ x y : Real, a<x ∧ x<a+d ∧ 0≤y ∧ f (ofReal x)=ofReal y) :
    r.im=0 ∧ 0≤r.re := by
  have near (ε : Real) (he : 0<ε) : ∃ v : Real, 0≤v ∧ cNorm (ofReal v-r)<ε := by
    obtain ⟨d,hd,small⟩ := limit ε he
    obtain ⟨x,y,hx,xd,hy,val⟩ := right d hd
    have dist : cNorm (ofReal x-ofReal a)=x-a := by
      rw [←ofReal_sub,cNorm_ofReal_nonneg (by grind only)]
    have ne : ofReal x ≠ ofReal a := fun e => by have := congrArg Complex.re e; change x=a at this; grind only
    have lp := small (ofReal x) ne (by grind only)
    change cNorm ((ofReal x-ofReal a)*f (ofReal x)-r)<ε at lp
    rw [val,←ofReal_sub,←ofReal_mul] at lp
    exact ⟨_,OrderedRing.mul_nonneg (by grind only) hy,lp⟩
  constructor
  · by_cases pos : 0<r.im
    · obtain ⟨v,_,s⟩ := near r.im pos
      have := (coordinates_le_cNorm (ofReal v-r)).2.1
      rw [sub_im,ofReal_im] at this; grind only
    by_cases neg : r.im<0
    · obtain ⟨v,_,s⟩ := near (-r.im) (by grind only)
      have := (coordinates_le_cNorm (ofReal v-r)).2.2
      rw [sub_im,ofReal_im] at this; grind only
    grind only
  · by_cases neg : r.re<0
    · obtain ⟨v,hv,s⟩ := near (-r.re) (by grind only)
      have := re_le_cNorm (ofReal v-r)
      rw [sub_re,ofReal_re] at this; grind only
    grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

theorem MeromorphicAt.reflect {f : Complex → Complex} {b z : Complex} (hf : MeromorphicAt f (b-z)) :
    MeromorphicAt (fun w => f (b-w)) z := by
  obtain ⟨n,u,hu,r,hr,eq⟩ := hf
  have ah := hu
  rw [show b-z=(-1)*z+b by grind only] at ah
  have an := (ah.comp_affine (-1) b).mul_left ((-1:Complex)^n)
  refine ⟨n,_,an,r,hr,fun w ne near => ?_⟩
  have d : b-w-(b-z)=(-1)*(w-z) := by grind only
  have e := eq (b-w) (by intro h; exact ne (by grind only)) (by
    rw [show b-w-(b-z)= -(w-z) by grind only,cNorm_neg]; exact near)
  rw [d,CommSemiring.mul_pow] at e
  change (w-z)^n*f (b-w)=(-1:Complex)^n*u ((-1)*w+b)
  rw [show (-1)*w+b=b-w by grind only,←e]
  have sq : (-1:Complex)^n*(-1:Complex)^n=1 := by
    rw [←CommSemiring.mul_pow,show (-1:Complex)*(-1)=1 by grind only,Semiring.one_pow]
  grind only

theorem MeromorphicAt.neg {f : Complex → Complex} {z : Complex} (hf : MeromorphicAt f z) :
    MeromorphicAt (fun w => -f w) z := by
  obtain ⟨n,g,hg,r,hr,e⟩ := hf
  refine ⟨n,_,hg.mul_left (-1),r,hr,fun w ne near => ?_⟩
  change (w-z)^n*(-f w)=(-1)*g w
  rw [←e w ne near]; grind only

theorem AnalyticAt.sub_meromorphic {f g : Complex → Complex} {z : Complex}
    (hf : AnalyticAt f z) (hg : MeromorphicAt g z) : MeromorphicAt (fun w => f w-g w) z := by
  have h := (hg.sub_analytic hf).neg
  have eq (w : Complex) : -(g w-f w)=f w-g w := by grind only
  rwa [show (fun w => -(g w-f w))= (fun w => f w-g w) from funext eq] at h

theorem PuncturedLimit.reflect {f : Complex → Complex} {b z l : Complex}
    (h : PuncturedLimit f (b-z) l) : PuncturedLimit (fun w => f (b-w)) z l := by
  intro ε he
  obtain ⟨d,hd,small⟩ := h ε he
  refine ⟨d,hd,fun w ne near => small (b-w) (by intro e; exact ne (by grind only)) ?_⟩
  rw [show b-w-(b-z)= -(w-z) by grind only,cNorm_neg]
  exact near

theorem PuncturedLimit.add {f g : Complex → Complex} {z x y : Complex}
    (hf : PuncturedLimit f z x) (hg : PuncturedLimit g z y) :
    PuncturedLimit (fun w => f w+g w) z (x+y) := by
  intro ε he
  have hp : 0<ε/2 := by grind only
  obtain ⟨a,ha,small⟩ := hf _ hp
  obtain ⟨b,hb,small'⟩ := hg _ hp
  obtain ⟨d,hd,da,db⟩ := common_radius ha hb
  refine ⟨d,hd,fun w ne near => ?_⟩
  have A := small w ne (by grind only)
  have B := small' w ne (by grind only)
  have tr := cNorm_add_le (f w-x) (g w-y)
  change cNorm (f w+g w-(x+y))<ε
  rw [show f w+g w-(x+y)=f w-x+(g w-y) by grind only]
  grind only

/-- Equality of a meromorphic and an analytic germ propagates through their common open disc. -/
theorem meromorphic_identity_on_disc {f g : Complex → Complex} {c : Complex} {R : Real}
    (hf : MeromorphicOn f (fun w => cNorm (w-c)<R)) (hg : AnalyticOn g (fun w => cNorm (w-c)<R))
    (agree : PuncturedEqAt f g c) {w : Complex} (hw : cNorm (w-c)<R) :
    PuncturedEqAt f g w := by
  have subeq (v : Complex) :
      PuncturedEqAt (fun u => f u-g u) (fun _ => 0) v ↔ PuncturedEqAt f g v := by
    constructor <;> rintro ⟨r,hr,h⟩ <;> refine ⟨r,hr,fun u hu near => ?_⟩ <;>
      have val := h u hu near <;> dsimp only at val ⊢ <;> grind only
  apply (subeq w).mp
  apply meromorphic_zero_on_segment (z:=c) _ ((subeq c).mpr agree)
  intro t ht ht'
  have near : cNorm (c+ofReal t*(w-c)-c)<R := by
    rw [show c+ofReal t*(w-c)-c=ofReal t*(w-c) by grind only,cNorm_mul,cNorm_ofReal_nonneg ht]
    have := OrderedRing.mul_le_mul_of_nonneg_right ht' (cNorm_nonneg (w-c))
    grind only
  exact (hf _ near).sub_analytic (hg _ near)

end RH.GRH


namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis Kernel.Operators

private theorem binomialTaylorTerm_of_nonneg {a : Nat → Real} (ha : ∀ n, 0≤a n) {x y : Real}
    (hx : 0<x) (hy : 0<y) (p : Nat × Nat) :
    let v := binomialTaylorTerm (fun n => ofReal (a n)) (ofReal x) (ofReal y) p
    ofReal (cNorm v)=v := by
  have e (j : Nat) : 0≤Real.ofRat ((fact j : Rat)⁻¹) := (Real.ofRat_le_ofRat 0 _).mpr
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (fact_pos j))))
  let scalar := a (p.1+p.2)*(fact (p.1+p.2) : Real)*
    ((Real.ofRat ((fact p.1 : Rat)⁻¹)*x^p.1)*(Real.ofRat ((fact p.2 : Rat)⁻¹)*y^p.2))
  have positive : 0≤scalar := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (ha _) (OrderedRing.natCast_nonneg (R:=Real)))
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (e _) (Preorder.le_of_lt (Real.pow_pos_of_pos hx _)))
      (OrderedRing.mul_nonneg (e _) (Preorder.le_of_lt (Real.pow_pos_of_pos hy _))))
  have rep : binomialTaylorTerm (fun n => ofReal (a n)) (ofReal x) (ofReal y) p=ofReal scalar := by
    dsimp only [scalar,binomialTaylorTerm,expTerm]
    simp only [ofReal_pow,ofReal_mul]
    rfl
  dsimp only
  rw [rep,cNorm_ofReal_nonneg positive]

/-- A Taylor series with nonnegative coefficients converges strictly past a positive
    boundary point if its sum has an analytic continuation there from the left. -/
theorem pringsheim_of_analytic_continuation {a : Nat → Real} {F G : Complex → Complex} {R η : Real}
    (nonneg : ∀ n, 0≤a n) (H : HasPowerSeriesOnBall F (fun n => ofReal (a n)) 0 R)
    (hG : AnalyticAt G (ofReal R)) (hη : 0<η)
    (agree : ∀ v : Real, R-η<v → v<R → F (ofReal v)=G (ofReal v)) :
    ∃ S : Real, R<S ∧ Summable (fun n => ofReal (a n*S^n)) := by
  obtain ⟨r,hr,coeff,rep⟩ := hG
  have GR : HasPowerSeriesOnBall G coeff (ofReal R) r := ⟨hr,rep⟩
  have GA : AnalyticOn G (fun w => cNorm (w-ofReal R)<r) := fun _ hw => GR.analyticAt_inside hw
  have Rp := H.1
  obtain ⟨q,hq,qη,qR⟩ := common_radius hη Rp
  obtain ⟨k,hk,kr,kq⟩ := common_radius hr hq
  let d := k/8
  let x := R-d
  let z := ofReal x
  let y := 2*d
  have dp : 0<d := by dsimp [d]; grind only
  have room : 4*d<r ∧ 2*d<η ∧ 2*d<R := by dsimp [d]; grind only
  have xp : 0<x := by dsimp [x]; grind only
  have yp : 0<y := by dsimp [y]; grind only
  have zr : cNorm (z-ofReal R)=d := by
    change cNorm (ofReal x-ofReal R)=d
    rw [←ofReal_sub,show x-R= -d by dsimp [x]; grind only,show ofReal (-d)= -(ofReal d) by ton_prove,cNorm_neg,cNorm_ofReal_nonneg (Preorder.le_of_lt dp)]
  have analyticG : AnalyticOn G (fun w => cNorm (w-z)<3*d) := by
    intro w hw
    apply GA
    have tr := cNorm_add_le (w-z) (z-ofReal R)
    rw [show w-z+(z-ofReal R)=w-ofReal R by grind only,zr] at tr
    change cNorm (w-z)<3*d at hw
    grind only
  have zn : cNorm (z-0)=x := by rw [show z-0=z by grind only]; exact cNorm_ofReal_nonneg (Preorder.le_of_lt xp)
  have inside : cNorm (z-0)<R := by rw [zn]; dsimp [x]; grind only
  obtain ⟨t,b,B,rows⟩ := H.recenter inside
  have af : AnalyticAt F z := ⟨t,B.1,b,B.2⟩
  have ag : AnalyticAt G z := analyticG z (by change cNorm (z-z)<3*d; rw [AddCommGroup.sub_self,cNorm_zero]; grind only)
  have sub : AnalyticAt (fun w => F w-G w) z := by
    have h := af.add (ag.mul_left (-1))
    simpa only [Ring.neg_mul,Semiring.one_mul,Ring.sub_eq_add_neg] using h
  have equal : LocallyZeroAt (fun w => F w-G w) z := by
    apply sub.locallyZero_of_accumulation
    intro e he
    obtain ⟨l,hl,le,ld⟩ := common_radius he dp
    let m := l/2
    have mp : 0<m := by dsimp [m]; grind only
    have diff : z+ofReal m=ofReal (x+m) := (ofReal_add ..).symm
    refine ⟨ofReal m,?_,?_,?_⟩
    · intro bad; have eq := congrArg Complex.re bad; change m=0 at eq; grind only
    · rw [cNorm_ofReal_nonneg (Preorder.le_of_lt mp)]; dsimp [m]; grind only
    · rw [diff,agree (x+m) (by dsimp [x,m]; grind only) (by dsimp [x,m]; grind only),AddCommGroup.sub_self]
  obtain ⟨v,hv,near⟩ := equal
  obtain ⟨u,hu,uv,ut⟩ := common_radius hv B.1
  have BG : HasPowerSeriesOnBall G b z u := by
    refine ⟨hu,fun w hw => ?_⟩
    have e := near w (by grind only)
    change F w-G w=0 at e
    rw [show G w=F w by grind only]
    exact B.2 w (by grind only)
  have dist : cNorm ((z+ofReal y)-z)<3*d := by
    rw [show z+ofReal y-z=ofReal y by grind only,cNorm_ofReal_nonneg (Preorder.le_of_lt yp)]
    dsimp [y]; grind only
  have sb := (BG.extend_to_analytic_disc (show 0<3*d by grind only) analyticG).absolute dist
  rw [show z+ofReal y-z=ofReal y by grind only] at sb
  let term := binomialTaylorTerm (fun n => ofReal (a n)) (ofReal y) (ofReal x)
  have realTerm (p) : ofReal (cNorm (term p))=term p := binomialTaylorTerm_of_nonneg nonneg yp xp p
  have rs (i : Nat) : HasSum (fun j => ofReal (cNorm (term (i,j)))) (b i*(ofReal y)^i) := by
    have h := rows (ofReal y) i
    rw [show z-0=z by grind only] at h
    simpa only [realTerm] using h
  have grid := summable_prod_of_row_bounds (f:=fun p => cNorm (term p))
    (fun _ => cNorm_nonneg _) (fun i => cNorm_nonneg (b i*(ofReal y)^i))
    (fun i L hL => IsPreorder.le_trans _ _ _ ((rs i).subsum_le (fun _ => cNorm_nonneg _) hL) (re_le_cNorm _)) sb
  have grid' : Summable term := by
    obtain ⟨val,sum⟩ := grid
    exact ⟨val,by simpa only [realTerm] using sum⟩
  obtain ⟨val,hs⟩ := grid'
  have hsum := hs.diagonals
  refine ⟨y+x,by dsimp [y,x]; grind only,val,?_⟩
  change HasSum (fun n => sumOver (fun i => binomialTaylorTerm _ _ _ (i,n-i)) (List.range (n+1))) _ at hsum
  simpa only [binomialTaylorTerm_diagonal,ofReal_pow,ofReal_add,ofReal_mul] using hsum

/-- Real radial convergence of a nonnegative power series gives its complex
    Taylor representation throughout the open disc. -/
theorem hasPowerSeriesOnBall_of_nonneg_convergence {a : Nat → Real} {R : Real} (hR : 0<R)
    (nonneg : ∀ n, 0≤a n)
    (conv : ∀ x : Real, 0≤x → x<R → Summable (fun n => ofReal (a n*x^n))) :
    HasPowerSeriesOnBall (fun w => tsum (fun n => ofReal (a n)*w^n)) (fun n => ofReal (a n)) 0 R := by
  refine ⟨hR,fun w hw => ?_⟩
  rw [show w-0=w by grind only] at hw ⊢
  apply hasSum_tsum_of_summable
  apply summable_of_norm_le (b:=fun n => a n*(cNorm w)^n) _ (conv _ (cNorm_nonneg w) hw)
  intro n
  rw [cNorm_mul,cNorm_pow,cNorm_ofReal_nonneg (nonneg n)]
  exact IsPreorder.le_refl _

/-- Pringsheim's theorem on the positive real axis. A nonnegative power series
    cannot have a finite positive radius of convergence and an analytic germ at
    its right endpoint agreeing with the series on a left-hand interval. -/
theorem pringsheim {a : Nat → Real} {G : Complex → Complex} {R η : Real} (hR : 0<R)
    (nonneg : ∀ n, 0≤a n)
    (conv : ∀ x : Real, 0≤x → x<R → Summable (fun n => ofReal (a n*x^n)))
    (hG : AnalyticAt G (ofReal R)) (hη : 0<η)
    (agree : ∀ x : Real, 0≤x → R-η<x → x<R →
      HasSum (fun n => ofReal (a n*x^n)) (G (ofReal x))) :
    ∃ S : Real, R<S ∧ Summable (fun n => ofReal (a n*S^n)) := by
  have H := hasPowerSeriesOnBall_of_nonneg_convergence hR nonneg conv
  obtain ⟨e,he,eR,eη⟩ := common_radius hR hη
  apply pringsheim_of_analytic_continuation nonneg H hG he
  intro x hx hxr
  have eq := (agree x (by grind only) (by grind only) hxr).tsum_eq
  simpa only [ofReal_pow,ofReal_mul] using eq

/-- The sum of a nonnegative real family is itself real and nonnegative. -/
theorem HasSum.nonneg_real {g : Nat → Real} {s : Complex} (hg : ∀ n, 0≤g n)
    (hs : HasSum (fun n => ofReal (g n)) s) : 0≤s.re ∧ ofReal s.re=s := by
  refine ⟨hs.subsum_le hg (L:=[]) List.nodup_nil,?_⟩
  have stable (n) : Complex.conj (ofReal (g n))=ofReal (g n) := by ext <;> simp [Complex.conj,ofReal,AddCommGroup.neg_zero]
  have eq : Complex.conj s=s := (show HasSum (fun n => ofReal (g n)) (Complex.conj s) by simpa only [stable] using hs.conj).unique hs
  have imag := congrArg Complex.im eq
  change -s.im=s.im at imag
  apply Complex.ext
  · rfl
  change 0=s.im
  grind only

private theorem real_pow_mono_nonneg {x y : Real} (hx : 0≤x) (hxy : x≤y) (n : Nat) :
    0≤x^n ∧ x^n≤y^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind only
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact ⟨OrderedRing.mul_nonneg ih.1 hx,IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right ih.2 hx)
      (OrderedRing.mul_le_mul_of_nonneg_left hxy (IsPreorder.le_trans _ _ _ ih.1 ih.2))⟩

/-- A summable positive coefficient majorant at y controls every smaller nonnegative radius. -/
theorem summable_nonneg_power_of_le {a : Nat → Real} {x y : Real} (nonneg : ∀ n, 0≤a n)
    (hx : 0≤x) (le : x≤y) (conv : Summable (fun n => ofReal (a n*y^n))) :
    Summable (fun n => ofReal (a n*x^n)) := by
  apply summable_of_norm_le (b:=fun n => a n*y^n) _ conv
  intro n
  have H := real_pow_mono_nonneg hx le n
  rw [cNorm_ofReal_nonneg (OrderedRing.mul_nonneg (nonneg n) H.1)]
  exact OrderedRing.mul_le_mul_of_nonneg_left H.2 (nonneg n)

/-- Repeated analytic continuation past every proposed positive boundary up to D
    forces convergence of the positive power series at every radius below D. -/
theorem summable_nonneg_power_of_continuation {F : Complex → Complex} {a : Nat → Real} {r D : Real}
    (nonneg : ∀ n, 0≤a n) (base : HasPowerSeriesOnBall F (fun n => ofReal (a n)) 0 r)
    (extend : ∀ R : Real, 0<R → R<D →
      (∀ x : Real, 0≤x → x<R → Summable (fun n => ofReal (a n*x^n))) →
      ∃ (G : Complex → Complex) (η : Real), AnalyticAt G (ofReal R) ∧ 0<η ∧
        ∀ x : Real, 0≤x → R-η<x → x<R → HasSum (fun n => ofReal (a n*x^n)) (G (ofReal x))) :
    ∀ S : Real, 0≤S → S<D → Summable (fun n => ofReal (a n*S^n)) := by
  intro S hS hSD
  apply Classical.byContradiction
  intro bad
  let C := fun x : Real => Summable (fun n => ofReal (a n*x^n))
  have rp := base.1
  let t := r/2
  have tp : 0<t := by dsimp [t]; grind only
  have baseSum := base.2 (ofReal t) (by rw [show ofReal t-0=ofReal t by grind only,
    cNorm_ofReal_nonneg (Preorder.le_of_lt tp)]; dsimp [t]; grind only)
  have tc : C t := by
    refine ⟨F (ofReal t),?_⟩
    simpa only [show ofReal t-0=ofReal t by grind only,ofReal_mul,ofReal_pow] using baseSum
  have bound : Real.IsUpperBound C S := by
    intro y hy
    by_cases h : S≤y
    · exact False.elim (bad (summable_nonneg_power_of_le nonneg hS h hy))
    · grind only
  obtain ⟨R,upper,least⟩ := Real.exists_isLUB C ⟨t,tc⟩ ⟨S,bound⟩
  have tR := upper t tc
  have RS := least S bound
  have below (x : Real) (hx : 0≤x) (h : x<R) : C x := by
    apply Classical.byContradiction
    intro no
    have ub : Real.IsUpperBound C x := by
      intro y hy
      by_cases hxy : x≤y
      · exact False.elim (no (summable_nonneg_power_of_le nonneg hx hxy hy))
      · grind only
    have := least x ub
    grind only
  obtain ⟨G,η,hG,hη,agree⟩ := extend R (by grind only) (by grind only) below
  obtain ⟨T,hT,cT⟩ := pringsheim (by grind only) nonneg below hG hη agree
  have := upper T cT
  grind only

end RH.GRH


namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

private theorem reciprocal_shift_series {D : Real} (hD : 0<D) (K : Real) :
    HasPowerSeriesOnBall (fun t => ofReal K/(ofReal D-t))
      (fun n => ofReal (K/D^(n+1))) 0 D := by
  let d := ofReal D
  have dn : d≠0 := by intro h; have h' := congrArg Complex.re h; change D=0 at h'; grind only
  have dnorm : cNorm d=D := cNorm_ofReal_nonneg (Preorder.le_of_lt hD)
  refine ⟨hD,fun t near => ?_⟩
  rw [show t-0=t by grind only] at near ⊢
  have q : cNorm (t*d⁻¹)<1 := by
    rw [cNorm_mul,cNorm_inv,dnorm]
    have b := OrderedRing.mul_lt_mul_of_pos_right near (Field.IsOrdered.inv_pos_iff.mpr hD)
    rwa [Field.mul_inv_cancel (show D≠0 by grind only)] at b
  have h := (hasSum_geometric q).mul_left (ofReal K*d⁻¹)
  have value : ofReal K*d⁻¹*(1-t*d⁻¹)⁻¹=ofReal K/(d-t) := by
    have eq : (1-t*d⁻¹)*d=d-t := by have := Field.inv_mul_cancel dn; grind only
    rw [←eq,Field.div_eq_mul_inv,Field.inv_mul]
    grind only
  change HasSum (fun n => ofReal K*d⁻¹*(t*d⁻¹)^n) (ofReal K*d⁻¹*(1-t*d⁻¹)⁻¹) at h
  rw [value] at h
  suffices coeff : (fun n => ofReal K*d⁻¹*(t*d⁻¹)^n) = (fun n : Nat => ofReal (K/D^(n+1))*t^n) by rwa [←coeff]
  funext n
  have inv (k : Nat) : (d^k)⁻¹=d⁻¹^k := by
    induction k with
    | zero => rw [Semiring.pow_zero,Semiring.pow_zero,Field.inv_one]
    | succ k ih => rw [Semiring.pow_succ,Field.inv_mul,ih,Semiring.pow_succ]
  rw [ofReal_div,ofReal_pow,Field.div_eq_mul_inv,Semiring.pow_succ,Field.inv_mul,CommSemiring.mul_pow]
  change ofReal K*d⁻¹*(t^n*d⁻¹^n)=ofReal K*((d^n)⁻¹*d⁻¹)*t^n
  rw [inv]
  grind only

/-- Subtract the polar Laplace transform from the elementary comparison transform.
On reflection about any real center in the initial half-plane its Taylor coefficients are nonnegative. -/
theorem landau_positive_taylor {E : Real → Real} {F : Complex → Complex} {C β K x : Real}
    (regular : LocallyIntegrableIoi (fun v => ofReal (E v)))
    (growth : ∀ v, 0≤v → Real.abs (E v)≤C*Real.exp v)
    (bound : ∀ v, 0≤v → E v≤K*Real.exp ((β-1)*v))
    (hx : 2<x) (hβx : β<x) (hol : AnalyticAt F (ofReal x))
    (agree : ∀ z : Complex, 2<z.re → F z=intIoi (fun v => ofReal (E v)*exp ((1-z)*ofReal v))) :
    ∃ r : Real, ∃ a : Nat → Real, (∀ k, 0≤a k) ∧
      HasPowerSeriesOnBall (fun t => ofReal K/(ofReal (x-β)-t)-F (ofReal x-t))
        (fun k => ofReal (a k)) 0 r := by
  obtain ⟨r,hr,b,rep⟩ := hol
  have H : HasPowerSeriesOnBall F b (ofReal x) r := ⟨hr,rep⟩
  have openRight : OpenDomain (fun w : Complex => 2<w.re) := by
    intro w hw
    exact ⟨w.re-2,by grind only,fun v near => by have d := (coordinates_le_cNorm (v-w)).1.1; rw [sub_re] at d; grind only⟩
  have coeff (k : Nat) :
      intIoi (laplaceMomentKernel E k (ofReal x))=(fact k : Complex)*b k :=
    ((iteratedDeriv_congr_on_open openRight agree k hx).trans (iteratedDeriv_laplace regular growth hx k)).symm.trans
      (H.iteratedDeriv_eq k)
  have vals := landau_nonnegative_moments regular growth bound hx hβx
  let a := fun k => (vals k).choose/(fact k : Real)
  have fp (k : Nat) : 0<(fact k : Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (fact_pos k))
  have apos (k : Nat) : 0≤a k := by
    dsimp only [a]; rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (vals k).choose_spec.1 (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (fp k)))
  have cast (n : Nat) : ofReal (n : Real)=(n : Complex) := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Semiring.natCast_succ,Semiring.natCast_succ,ofReal_add,ih]; rfl
  have eq (k : Nat) : ofReal (K/(x-β)^(k+1))+(-1)*(b k*(-1)^k)=ofReal (a k) := by
    have m := (vals k).choose_spec.2
    conv at m => lhs; rw [coeff k,ofReal_mul,ofReal_div,cast,Field.div_eq_mul_inv]
    dsimp only [a]
    conv => lhs; rw [ofReal_div,Field.div_eq_mul_inv]
    conv => rhs; rw [ofReal_div,cast,Field.div_eq_mul_inv,←m]
    have := Field.mul_inv_cancel (factCast_ne_zero k)
    grind only
  have rot := H
  rw [show ofReal x=(-1:Complex)*0+ofReal x by grind only] at rot
  have J := (rot.affine (-1) (ofReal x) (by intro h; have b := congrArg Complex.re h; change (-1:Real)=0 at b; grind only)).mul_left (-1)
  have P := reciprocal_shift_series (D:=x-β) (by grind only) K
  obtain ⟨d,hd,dr,dD⟩ := common_radius J.1 P.1
  refine ⟨d,a,apos,hd,fun w hw => ?_⟩
  have s := (P.2 w (by grind only)).add (J.2 w (by grind only))
  have series : (fun i : Nat => ofReal (K/(x-β)^(i+1))*(w-0)^i + (-1)*(b i*(-1)^i)*(w-0)^i) =
      (fun i : Nat => ofReal (a i)*(w-0)^i) := by
    funext i; rw [←Semiring.right_distrib,eq]
  change HasSum (fun i : Nat => ofReal (K/(x-β)^(i+1))*(w-0)^i + (-1)*(b i*(-1)^i)*(w-0)^i)
    (ofReal K/(ofReal (x-β)-w)+(-1)*F ((-1)*w+ofReal x)) at s
  rw [series,show (-1)*w+ofReal x=ofReal x-w by grind only] at s
  change HasSum _ (ofReal K/(ofReal (x-β)-w)-F (ofReal x-w))
  rw [show ofReal K/(ofReal (x-β)-w)-F (ofReal x-w)=ofReal K/(ofReal (x-β)-w)+(-1)*F (ofReal x-w) by grind only]
  exact s

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

theorem PuncturedLimit.neg {f : Complex → Complex} {z l : Complex} (h : PuncturedLimit f z l) :
    PuncturedLimit (fun w => -f w) z (-l) := by
  intro ε he
  obtain ⟨d,hd,near⟩ := h ε he
  exact ⟨d,hd,fun w ne small => by
    change cNorm (-f w- -l)<ε
    rw [show (-f w)- -l= -(f w-l) by grind only,cNorm_neg]
    exact near w ne small⟩

private theorem present_on_disc {a : Nat → Real} {F : Complex → Complex} {r R : Real}
    (nonneg : ∀ n, 0≤a n) (base : HasPowerSeriesOnBall F (fun n => ofReal (a n)) 0 r)
    (Rp : 0<R) (conv : ∀ x : Real, 0≤x → x<R → Summable (fun n => ofReal (a n*x^n)))
    (mer : MeromorphicOn F (fun w => cNorm w<R)) :
    let S := fun w : Complex => tsum (fun n => ofReal (a n)*w^n)
    AnalyticOn S (fun w => cNorm w<R) ∧ ∀ w : Complex, cNorm w<R → PuncturedEqAt F S w := by
  let S := fun w : Complex => tsum (fun n => ofReal (a n)*w^n)
  have H := hasPowerSeriesOnBall_of_nonneg_convergence Rp nonneg conv
  have hol : AnalyticOn S (fun w => cNorm w<R) := fun w hw => H.analyticAt_inside (by rwa [show w-0=w by grind only])
  refine ⟨hol,fun w hw => ?_⟩
  have start : PuncturedEqAt F S 0 := by
    refine ⟨r,base.1,fun t _ ht => ?_⟩
    have s := base.2 t ht
    rw [show t-0=t by grind only] at s
    exact s.tsum_eq.symm
  apply meromorphic_identity_on_disc (c:=0) (R:=R) (fun t ht => mer t (by change cNorm (t-0)<R at ht; rwa [show t-0=t by grind only] at ht))
    (fun t ht => hol t (by change cNorm (t-0)<R at ht; rwa [show t-0=t by grind only] at ht)) start
  rwa [show w-0=w by grind only]

/-- A meromorphic continuation of a nonnegative real Taylor series is holomorphic
up to any positive real boundary before which its simple-pole residues have nonnegative real part.
The residue at a pole approached by nonnegative values from the left has the opposite sign. -/
theorem landau_nonnegative_series {F : Complex → Complex} {a : Nat → Real} {r D : Real}
    (Dp : 0<D) (nonneg : ∀ n, 0≤a n) (base : HasPowerSeriesOnBall F (fun n => ofReal (a n)) 0 r)
    (mer : MeromorphicOn F (fun w => cNorm w<D))
    (res : ∀ R : Real, 0<R → R<D → ∃ v : Complex, 0≤v.re ∧
      PuncturedLimit (fun w => (w-ofReal R)*F w) (ofReal R) v) :
    ∃ S : Complex → Complex, AnalyticOn S (fun w => cNorm w<D) ∧
      ∀ w : Complex, cNorm w<D → PuncturedEqAt F S w := by
  let S := fun w : Complex => tsum (fun n => ofReal (a n)*w^n)
  apply Exists.intro S
  apply present_on_disc nonneg base Dp _ mer
  apply summable_nonneg_power_of_continuation nonneg base
  intro R Rp RD conv
  obtain ⟨hol,localEq⟩ := present_on_disc nonneg base Rp conv (fun w hw => mer w (by grind only))
  have realSeries (x : Real) (hx : 0≤x) (xr : x<R) : HasSum (fun n => ofReal (a n*x^n)) (S (ofReal x)) := by
    have h := hasSum_tsum_of_summable (conv x hx xr)
    simpa only [S,ofReal_mul,ofReal_pow] using h
  have pos (x : Real) (hx : 0<x) (xr : x<R) :
      0≤(S (ofReal x)).re ∧ ofReal (S (ofReal x)).re=S (ofReal x) :=
    (realSeries x (Preorder.le_of_lt hx) xr).nonneg_real (fun n =>
      OrderedRing.mul_nonneg (nonneg n) (Preorder.le_of_lt (Real.pow_pos_of_pos hx n)))
  obtain ⟨v,vpos,lim⟩ := res R Rp RD
  let b := ofReal R+ofReal R
  have refof : b-ofReal R=ofReal R := by dsimp [b]; grind only
  have lim' := lim
  conv at lim' => arg 2; rw [←refof]
  have reflected := (lim'.reflect (b:=b) (z:=ofReal R)).neg
  have hneg : PuncturedLimit (fun w => (w-ofReal R)*F (b-w)) (ofReal R) (-v) := by
    apply reflected.congr
    refine ⟨1,by grind only,fun w _ _ => ?_⟩
    change -((b-w-ofReal R)*F (b-w))=(w-ofReal R)*F (b-w)
    dsimp only [b]; grind only
  have sign := hneg.real_residue_of_right_nonneg (f:=fun w => F (b-w)) (by
    intro d hd
    obtain ⟨e,he,ed,eR⟩ := common_radius hd Rp
    let u := R-e/2
    have up : 0<u := by dsimp [u]; grind only
    have ur : u<R := by dsimp [u]; grind only
    obtain ⟨t,ht,same⟩ := localEq (ofReal u) (by rw [cNorm_ofReal_nonneg (Preorder.le_of_lt up)]; exact ur)
    obtain ⟨j,hj,jt,je⟩ := common_radius ht he
    let x := u+j/4
    have xp : 0<x := by dsimp [x]; grind only
    have xr : x<R := by dsimp [x,u]; grind only
    have xu : ofReal x≠ofReal u := fun h => by have := congrArg Complex.re h; change x=u at this; dsimp only [x] at this; grind only
    have eq := same (ofReal x) xu (by
      rw [←ofReal_sub,cNorm_ofReal_nonneg (by dsimp only [x]; grind only)]
      dsimp only [x]; grind only)
    obtain ⟨nn,s⟩ := pos x xp xr
    refine ⟨R+R-x,(S (ofReal x)).re,by grind only,by dsimp [x,u]; grind only,nn,?_⟩
    change F (b-ofReal (R+R-x))=_
    rw [show b-ofReal (R+R-x)=ofReal x by dsimp [b]; ton_prove]
    exact eq.trans s.symm)
  have vz : v=0 := Complex.ext (by change v.re=0; have := sign.2; change 0≤ -v.re at this; grind only)
    (by change v.im=0; have := sign.1; change -v.im=0 at this; grind only)
  rw [vz] at lim
  obtain ⟨g,hg,d,hd,agree⟩ := (mer (ofReal R) (by change cNorm (ofReal R)<D; rw [cNorm_ofReal_nonneg (Preorder.le_of_lt Rp)]; exact RD)).extend_of_zero_residue lim
  obtain ⟨c,hc,gan⟩ := hg.neighborhood
  obtain ⟨η,hη,ηd,ηc⟩ := common_radius hd hc
  refine ⟨g,η/2,hg,by grind only,fun x hx low xr => ?_⟩
  have dist : cNorm (ofReal x-ofReal R)=R-x := by
    rw [←ofReal_sub,cNorm_ofReal,Real.abs_of_neg (by grind only : x-R<0)]; grind only
  have xnorm := cNorm_ofReal_nonneg hx
  have hxR : ofReal x≠ofReal R := fun e => by have := congrArg Complex.re e; change x=R at this; grind only
  have gs := (gan (ofReal x) (by change cNorm (ofReal x-ofReal R)<c; rw [dist]; grind only)).puncturedLimit
  have ss := (hol (ofReal x) (by change cNorm (ofReal x)<R; rwa [xnorm])).puncturedLimit
  obtain ⟨k,hk,sf⟩ := localEq (ofReal x) (by rwa [xnorm])
  obtain ⟨t,ht,away⟩ := radius_avoiding hxR
  obtain ⟨i,hi,ik,it⟩ := common_radius hk ht
  obtain ⟨j,hj,ji,jη⟩ := common_radius hi (show 0<η/2 by grind only)
  have same : S (ofReal x)=g (ofReal x) := by
    apply (ss.congr (f:=S) (g:=g) _).unique gs
    refine ⟨j,hj,fun w ne near => ?_⟩
    have tr := cNorm_add_le (w-ofReal x) (ofReal x-ofReal R)
    rw [show w-ofReal x+(ofReal x-ofReal R)=w-ofReal R by grind only,dist] at tr
    exact (sf w ne (by grind only)).symm.trans (agree w (away w (by grind only)) (by grind only))
  rw [←same]
  exact realSeries x hx xr

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

/-- Every point strictly right of β lies inside a disc centered on the real
axis to the right of 2 and tangent to the line Re(s) = β. -/
private theorem landau_tangent_disc {β : Real} {ρ : Complex} (right : β<ρ.re) :
    ∃ x : Real, 2<x ∧ β<x ∧ cNorm (ofReal x-ρ)<x-β := by
  let d := ρ.re-β
  let A := ρ.re^2+ρ.im^2+1
  have dp : 0<d := by dsimp only [d]; grind only
  have u := OrderedRing.sq_nonneg (a:=ρ.re)
  have v := OrderedRing.sq_nonneg (a:=ρ.im)
  have ap : 0<A := by dsimp only [A]; grind only
  have pos : 0<A/d := by rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos ap (Field.IsOrdered.inv_pos_iff.mpr dp)
  let x := 3+Real.abs β + A/d
  have ab := Real.abs_nonneg β
  have b := (Real.abs_le_iff β (Real.abs β)).mp (IsPreorder.le_refl _)
  have hx : 2<x := by dsimp only [x]; grind only
  have bx : β<x := by dsimp only [x]; grind only
  have xd : A<x*d := by
    have pos' := OrderedRing.mul_pos (show 0<3+Real.abs β by grind only) dp
    rw [show x*d=(3+Real.abs β)*d+(A/d)*d by dsimp [x]; grind only,Field.div_mul_cancel (show d≠0 by grind only)]
    grind only
  refine ⟨x,hx,bx,?_⟩
  have norm := cNorm_sq (ofReal x-ρ)
  change cNorm (ofReal x-ρ)*cNorm (ofReal x-ρ)=(x-ρ.re)^2+(0-ρ.im)^2 at norm
  have non := cNorm_nonneg (ofReal x-ρ)
  apply Classical.byContradiction
  intro h
  have le : x-β≤cNorm (ofReal x-ρ) := by grind only
  have a₁ := OrderedRing.mul_le_mul_of_nonneg_left le (show 0≤x-β by grind only)
  have a₂ := OrderedRing.mul_le_mul_of_nonneg_right le non
  dsimp only [A,d] at xd
  have b₂ := OrderedRing.sq_nonneg (a:=β)
  grind only

private theorem landau_comparison_analytic {K D : Real} {z : Complex} (Dp : 0<D) (small : cNorm z<D) :
    AnalyticAt (fun w => ofReal K/(ofReal D-w)) z := by
  have ne : z≠ofReal D := fun eq => by
    rw [eq,cNorm_ofReal_nonneg (Preorder.le_of_lt Dp)] at small; grind only
  have h := (analyticAt_const (-ofReal K) z).div_linear ne
  have eq (w : Complex) : -ofReal K/(w-ofReal D)=ofReal K/(ofReal D-w) := by
    rw [show ofReal D-w= -(w-ofReal D) by grind only,Field.div_eq_mul_inv,Field.div_eq_mul_inv,Field.inv_neg]
    grind only
  rwa [funext eq] at h

/-- Landau's one-sided theorem for the meromorphic Laplace transform. Nonnegative
real residues to the right of β and the eventual bound exp((β−1)v) exclude every pole there. -/
theorem IsPolarOn.landau {Ω : Complex → Prop} {E : Real → Real} {r : Complex → Complex} (polar : IsPolarOn Ω E r)
    (domain : ∀ w : Complex, 0<w.re → Ω w) {β : Real} (hβ : 0<β) (hr : ∀ x : Real, β<x → 0≤(r (ofReal x)).re)
    (bound : ∃ Y : Real, ∀ v, Y≤v → E v≤Real.exp ((β-1)*v)) {ρ : Complex}
    (right : β<ρ.re) : r ρ=0 := by
  obtain ⟨reg,C,F,mer,growth,agree,⟨_,_,inside,an⟩,res⟩ := polar
  obtain ⟨K,_,major⟩ := exists_laplace_majorant hβ growth bound
  obtain ⟨x,hx,bx,target⟩ := landau_tangent_disc right
  let c := ofReal x
  let D := x-β
  have Dp : 0<D := by dsimp only [D]; grind only
  let H := fun t : Complex => ofReal K/(ofReal D-t)
  let Q := fun t : Complex => H t-F (c-t)
  have analyticH (t : Complex) (tD : cNorm t<D) : AnalyticAt H t := landau_comparison_analytic Dp tD
  have analyticF : AnalyticAt F c := by
    have Ac := an c (inside c (by change 1≤x; grind only))
    have ne : c≠1 := by intro e; have := congrArg Complex.re e; change x=1 at this; grind only
    obtain ⟨d,hd,exc⟩ := radius_avoiding ne
    apply (Ac.div_linear ne).congrNear hd
    intro w near
    have wn : w-1≠0 := by intro e; exact exc w near (by grind only)
    change (w-1)*F w/(w-1)=F w
    rw [CommSemiring.mul_comm,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.mul_inv_cancel wn,Semiring.mul_one]
  obtain ⟨s,a,ap,base⟩ := landau_positive_taylor reg growth major hx bx analyticF agree
  have mero : MeromorphicOn Q (fun w => cNorm w<D) := fun w small =>
    (analyticH w small).sub_meromorphic ((mer (c-w) (domain _ (by
      have coord := (coordinates_le_cNorm w).1.2
      change 0<x-w.re; dsimp only [D] at small; grind only))).reflect)
  have limit (w : Complex) (small : cNorm w<D) (wp : 0<(c-w).re) :
      PuncturedLimit (fun t => (t-w)*Q t) w (r (c-w)) := by
    have lp := (res (c-w) wp).reflect (b:=c) (z:=w)
    have sum := (analyticH w small).zero_residue.add lp
    rw [AddCommMonoid.zero_add] at sum
    apply sum.congr
    refine ⟨1,by grind only,fun t _ _ => ?_⟩
    change (t-w)*H t+(c-t-(c-w))*F (c-t)=(t-w)*(H t-F (c-t))
    grind only
  have atReal (R : Real) (Rp : 0<R) (RD : R<D) : ∃ v : Complex, 0≤v.re ∧
      PuncturedLimit (fun t => (t-ofReal R)*Q t) (ofReal R) v := by
    have eq : c-ofReal R=ofReal (x-R) := (ofReal_sub ..).symm
    have gt : β<x-R := by dsimp only [D] at RD; grind only
    refine ⟨r (c-ofReal R),by rw [eq]; exact hr _ gt,?_⟩
    exact limit _ (by rw [cNorm_ofReal_nonneg (Preorder.le_of_lt Rp)]; exact RD) (by rw [eq]; change 0<x-R; grind only)
  obtain ⟨S,hol,matchS⟩ := landau_nonnegative_series (F:=Q) Dp ap base mero atReal
  have wD : cNorm (c-ρ)<D := target
  have eq : c-(c-ρ)=ρ := by grind only
  have lp := limit (c-ρ) wD (by rw [eq]; grind only)
  rw [eq] at lp
  obtain ⟨d,hd,localEq⟩ := matchS _ wD
  apply lp.unique
  apply (hol _ wD).zero_residue.congr
  exact ⟨d,hd,fun t ne near => congrArg ((t-(c-ρ))*·) (localEq t ne near).symm⟩

theorem IsPolar.landau {E : Real → Real} {r : Complex → Complex} (polar : IsPolar E r)
    {β : Real} (hβ : 0<β) (hr : ∀ x : Real, β<x → 0≤(r (ofReal x)).re)
    (bound : ∃ Y : Real, ∀ v, Y≤v → E v≤Real.exp ((β-1)*v)) {ρ : Complex}
    (right : β<ρ.re) : r ρ=0 :=
  IsPolarOn.landau polar (fun _ _ => trivial) hβ hr bound right


end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

theorem Real.LocallyLipschitz.positivePart {f : Real → Real} (hf : Real.LocallyLipschitz f) :
    Real.LocallyLipschitz (fun x => if f x≤0 then 0 else f x) := by
  intro a b hab
  obtain ⟨L,hL,le⟩ := hf a b hab
  refine ⟨L,hL,fun x y hx hxy hy => ?_⟩
  obtain ⟨lo,hi⟩ := le x y hx hxy hy
  have := OrderedRing.mul_nonneg hL (show 0≤y-x by grind only)
  dsimp only; split <;> split <;> grind only

private law lipschitz_listSum {I : Type} {f : I → Real → Real}
    (hf : ∀ i, Real.LocallyLipschitz (f i)) (L : List I) :
    Real.LocallyLipschitz (fun x => listSum (fun i => f i x) L)

/-- The two floor-cutoff terms in the prime error cancel their jumps at the integer thresholds. -/
theorem primeError_comp_exp_locallyLipschitz (d M : Nat) :
    Real.LocallyLipschitz (fun v => primeError d M (Real.exp v)) := by
  intro a b hab
  let A := Real.ceil (Real.exp b)
  let term := fun (i : Nat) (v : Real) =>
    let gain := (A : Real)/((i+1:Nat):Real) - (A:Real)/Real.exp v
    lambdaClass d M (i+1) * (if gain≤0 then 0 else gain) / (A:Real)
  let k := (logDerivMean d M 1).re
  let F := fun v : Real => listSum (fun n => term n v) (List.range A)-v/(totient M : Real)-k
  have eq (v : Real) (vb : v≤b) : primeError d M (Real.exp v)=F v := by
    have cutoff := IsPreorder.le_trans _ _ _ (Real.exp_mono vb) (Real.ceil_spec (Real.exp b)).1
    rw [primeError_eq_sum d M A (Real.exp_pos v) cutoff,Real.log_exp]
  have termLip (i : Nat) : Real.LocallyLipschitz (term i) := by
    let c := (A:Real)/((i+1 : Nat):Real)
    let B := ((Real.LocallyLipschitz.id.scale (-1)).exp).scale (-(A:Real))
    have gain := (Real.LocallyLipschitz.const c).add B
    have t := gain.positivePart.scale (lambdaClass d M (i+1)/(A:Real))
    have id1 (v : Real) : (-1 : Real)*id v= -v := by change (-1:Real)*v= -v; grind only
    have id2 (v : Real) : c+ -(A:Real)*Real.exp ((-1)*id v)=c-(A:Real)/Real.exp v := by
      rw [id1,Real.exp_neg,Field.div_eq_mul_inv]; grind only
    have eqf (v : Real) : lambdaClass d M (i+1)/(A:Real)*
        (if c+ -(A:Real)*Real.exp ((-1)*id v)≤0 then 0 else c+ -(A:Real)*Real.exp ((-1)*id v))=term i v := by
      rw [id2]; dsimp only [term,c]; simp only [Field.div_eq_mul_inv]; grind only
    change Real.LocallyLipschitz (fun v =>
      lambdaClass d M (i+1)/(A:Real)*
        (if c+ -(A:Real)*Real.exp ((-1)*id v)≤0 then 0 else c+ -(A:Real)*Real.exp ((-1)*id v))) at t
    rwa [funext eqf] at t
  have r := ((lipschitz_listSum termLip (List.range A)).add
    (Real.LocallyLipschitz.id.scale (-(totient M:Real)⁻¹))).add (Real.LocallyLipschitz.const (-k))
  have form (v : Real) : (listSum (fun i => term i v) (List.range A)+ -(totient M:Real)⁻¹*id v)+ -k=F v := by
    dsimp only [F,id]; rw [Field.div_eq_mul_inv]; grind only
  change Real.LocallyLipschitz (fun v => (listSum (fun i => term i v) (List.range A)+ -(totient M:Real)⁻¹*id v)+ -k) at r
  rw [funext form] at r
  obtain ⟨L,hL,slope⟩ := r a b hab
  exact ⟨L,hL,fun x y hx hxy hy => by
    dsimp only
    rw [eq y hy,eq x (IsPreorder.le_trans _ _ _ hxy hy)]; exact slope x y hx hxy hy⟩

/-- The exponentially parametrized prime error satisfies the polar growth condition. -/
theorem primeError_comp_exp_growth (d M : Nat) : ∃ C : Real, ∀ v : Real, 0≤v →
    Real.abs (primeError d M (Real.exp v))≤C*Real.exp v := by
  let p := (totient M : Real)⁻¹
  let k := (logDerivMean d M 1).re
  refine ⟨4+Real.abs p+Real.abs k,fun v hv => ?_⟩
  have le := (Real.abs_le_iff _ _).mp (abs_lambdaSum_exp_le d M 0 v)
  have le' := (Real.abs_le_iff _ _).mp (abs_lambdaSum_exp_le d M 1 v)
  have kB := (Real.abs_le_iff k (Real.abs k)).mp (IsPreorder.le_refl _)
  have pB := (Real.abs_le_iff p (Real.abs p)).mp (IsPreorder.le_refl _)
  have ev := Real.add_one_le_exp v
  have es := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤Real.exp v by grind only) (Real.abs_nonneg k)
  have p₁ := OrderedRing.mul_le_mul_of_nonneg_right pB.1 hv
  have p₂ := OrderedRing.mul_le_mul_of_nonneg_right pB.2 hv
  have p₃ := OrderedRing.mul_le_mul_of_nonneg_right (show v≤Real.exp v by grind only) (Real.abs_nonneg p)
  rw [Real.abs_le_iff,primeError,Real.log_exp,Field.div_eq_mul_inv]
  change _≤lambdaSum d M 0 (Real.exp v)-lambdaSum d M 1 (Real.exp v)-v*p-k ∧ _
  grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

private theorem integralOn_congr_interval {f g : Real → Complex} {a b : Real} {I : Complex}
    (h : HasIntegralOn f a b I) (eq : ∀ v, a≤v → v≤b → f v=g v) : HasIntegralOn g a b I := by
  refine ⟨h.1,fun ε he => ?_⟩
  obtain ⟨d,hd,near⟩ := h.2 ε he
  refine ⟨d,hd,fun P fine => ?_⟩
  have same : P.riemannSum g=P.riemannSum f := by
    apply prefixSum_congr
    intro i hi
    have ⟨lo,l,r,up⟩ := P.cell_subset hi
    rw [eq (P.tag i) (by grind only) (by grind only)]
  rw [same]; exact near P fine

private theorem integralIoi_congr_positive {f g : Real → Complex} {v : Complex}
    (h : HasIntegralIoi f v) (eq : ∀ x, 0≤x → f x=g x) : HasIntegralIoi g v := by
  refine ⟨fun a b ha hab => ?_,fun ε he => ?_⟩
  · obtain ⟨I,i⟩ := h.1 a b ha hab
    exact ⟨I,integralOn_congr_interval i (fun x ax _ => eq x (by grind only))⟩
  · obtain ⟨r,R,hr,hrR,near⟩ := h.2 ε he
    exact ⟨r,R,hr,hrR,fun a b ha ar rb I i => near a b ha ar rb I
      (integralOn_congr_interval i (fun x ax _ => (eq x (by grind only)).symm))⟩

private theorem integralOn_translate {f : Real → Complex} {c a b : Real} {v : Complex}
    (h : HasIntegralOn f (c+a) (c+b) v) : HasIntegralOn (fun x => f (c+x)) a b v := by
  have base := h.1
  refine ⟨by grind only,fun ε he => ?_⟩
  obtain ⟨δ,hδ,near⟩ := h.2 ε he
  refine ⟨δ,hδ,fun P fine => ?_⟩
  let Q := P.mapMonotone (c+·) (fun i j _ le _ => by grind only)
  have small : Q.Fine δ := by
    intro i hi
    have f := fine i hi
    change c+P.point (i+1)-(c+P.point i)<δ
    grind only
  have m := near Q small
  have same : P.riemannSum (fun x => f (c+x))=Q.riemannSum f := by
    apply prefixSum_congr
    intro i _
    change ofReal (P.point (i+1)-P.point i)*_=ofReal (c+P.point (i+1)-(c+P.point i))*_
    rw [show c+P.point (i+1)-(c+P.point i)=P.point (i+1)-P.point i by grind only]
    rfl
  rwa [←same] at m

/-- Shift a half-line integral to the right across a zero initial segment. -/
private theorem hasIntegralIoi_of_zero_initial {f : Real → Complex} {c : Real} {v : Complex}
    (proper : ∀ a b, 0≤a → a≤b → ∃ I, HasIntegralOn f a b I) (hc : 0≤c)
    (initial : ∀ x, 0≤x → x≤c → f x=0) (shifted : HasIntegralIoi (fun x => f (c+x)) v) :
    HasIntegralIoi f v := by
  by_cases zero : c=0
  · simpa only [zero,AddCommMonoid.zero_add] using shifted
  have cp : 0<c := by grind only
  have proper₀ (b : Real) (hb : 0≤b) : ∃ I, HasIntegralOn (fun x => f (c+x)) 0 b I := by
    obtain ⟨I,h⟩ := proper (c+0) (c+b) (by grind only) (by grind only)
    exact ⟨I,integralOn_translate h⟩
  refine ⟨fun a b ha hab => proper a b (Preorder.le_of_lt ha) hab,fun ε he => ?_⟩
  obtain ⟨B,hB,tail⟩ := shifted.fromZero proper₀ he
  refine ⟨c,c+B,cp,by grind only,fun a b ha ac cb I i => ?_⟩
  obtain ⟨J,j⟩ := proper c b hc (by grind only)
  have left := integralOn_congr_interval (hasIntegralOn_zero ac) (f:=fun _ => 0) (g:=f)
    (fun x ax xc => (initial x (by grind only) xc).symm)
  have equal := left.endpoint_add j i
  rw [AddCommMonoid.zero_add] at equal
  rw [←equal]
  have translated := integralOn_translate (c:=c) (a:=0) (b:=b-c)
    (show HasIntegralOn f (c+0) (c+(b-c)) J by simpa only [Semiring.add_zero,show c+(b-c)=b by grind only] using j)
  exact tail (b-c) (by grind only) J translated

/-- Laplace transform of the cutoff (1/n − e⁻ᵛ)₊ for one positive integer n. -/
theorem hasIntegralIoi_prime_cutoff {s : Complex} (hs : 1<s.re) {n : Nat} (hn : 0<n) :
    HasIntegralIoi (fun v => ofReal (if (n : Real)≤Real.exp v then 1/(n : Real)-Real.exp (-v) else 0) *
      exp ((1-s)*ofReal v)) (cpow (n : Real) (-s)/(s*(s-1))) := by
  let N := (n : Real)
  let c := Real.log N
  let F := fun v : Real => if N≤Real.exp v then 1/N-Real.exp (-v) else 0
  let w := fun v : Real => exp ((1-s)*ofReal v)
  let f := fun v : Real => ofReal (F v)*w v
  have np : 0<N := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hn)
  have num : (1:Real)≤N := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr hn)
  have ec : Real.exp c=N := Real.exp_log np
  have cp : 0≤c := by
    simpa only [Real.log_one] using Real.log_mono_positive (show (0:Real)<1 by grind only) num
  have cutoff (v : Real) : F v=if 1/N-Real.exp (-v)≤0 then 0 else 1/N-Real.exp (-v) := by
    dsimp [F]; rw [Real.exp_neg,Field.div_eq_mul_inv,Semiring.one_mul]
    split <;> rename_i h
    · have compare := Real.inv_antitone_pos np h
      split <;> grind only
    · have compare := Real.inv_antitone_pos (Real.exp_pos v) (show Real.exp v≤N by grind only)
      split <;> grind only
  have lip : Real.LocallyLipschitz F := by
    have neg := (((Real.LocallyLipschitz.id.scale (-1)).exp).scale (-1))
    have pp := ((Real.LocallyLipschitz.const (1/N)).add neg).positivePart
    have eq (v : Real) : 1/N + -1*Real.exp (-1*id v)=1/N-Real.exp (-v) := by
      rw [show (-1:Real)*id v= -v by change -1*v= -v; grind only]; grind only
    rw [funext cutoff]
    simpa only [eq] using pp
  have proper (a b : Real) (ha : 0≤a) (hab : a≤b) : ∃ I, HasIntegralOn f a b I := by
    obtain ⟨I,i⟩ := integrableOn_exp_real_weight (G:=id) (A:=b) lip hab (L:=1) (by grind only)
      (fun t at' tb => by change Real.abs t≤b; rw [Real.abs_of_nonneg (by grind only)]; exact tb)
      (fun u v _ uv _ => by change Real.abs (v-u)≤1*(v-u); rw [Real.abs_of_nonneg (by grind only)]; grind only)
      (1-s)
    exact ⟨I,integralOn_congr_interval i (fun t _ _ => CommSemiring.mul_comm ..)⟩
  have initial (v : Real) (_ : 0≤v) (vc : v≤c) : f v=0 := by
    have ub := Real.exp_mono vc
    rw [ec] at ub
    have cmp := Real.inv_antitone_pos (Real.exp_pos v) ub
    have zero : F v=0 := by rw [cutoff,Real.exp_neg,Field.div_eq_mul_inv,Semiring.one_mul,ite_eq_left (by grind only)]
    dsimp only [f]; rw [zero]; exact Semiring.zero_mul _
  have base {p : Complex} (hp : 0<p.re) :
      HasIntegralIoi (fun v => exp (-(p*ofReal v))) (1/p) := by
    simpa only [Semiring.pow_zero,Semiring.one_mul,show 0+1=1 from rfl,Semiring.pow_one,show fact 0=1 from rfl,Semiring.natCast_one] using hasIntegralIoi_laplace_pow hp 0
  have right : 0<(s-1).re := by rw [sub_re,one_re]; grind only
  have sp : 0<s.re := by grind only
  let C := cpow N (-s)
  have sum := ((base right).sub (base sp)).mul_left C
  have diff (v : Real) (hv : 0≤v) :
      C*(exp (-((s-1)*ofReal v))-exp (-(s*ofReal v)))=f (c+v) := by
    have inc := Real.exp_mono (show c≤c+v by grind only)
    rw [ec] at inc
    have oneN : ofReal (1/N)=exp (-(ofReal c)) := by
      rw [Field.div_eq_mul_inv,Semiring.one_mul,←ec,←Real.exp_neg,←exp_ofReal]
      congr 1
    have etail : ofReal (Real.exp (-(c+v)))=exp (-(ofReal (c+v))) := by rw [←exp_ofReal]; congr 1
    dsimp only [f,F,w]
    rw [ite_eq_left inc,ofReal_sub,oneN,etail]
    rw [show (exp (-(ofReal c))-exp (-(ofReal (c+v))))*exp ((1-s)*ofReal (c+v))=
      exp (-(ofReal c))*exp ((1-s)*ofReal (c+v))-exp (-(ofReal (c+v)))*exp ((1-s)*ofReal (c+v)) by grind only,
      ←exp_add,←exp_add,ofReal_add]
    dsimp only [C,cpow]
    rw [show exp (-s*ofReal (Real.log N))*(exp (-((s-1)*ofReal v))-exp (-(s*ofReal v)))=
      exp (-s*ofReal (Real.log N))*exp (-((s-1)*ofReal v))-exp (-s*ofReal (Real.log N))*exp (-(s*ofReal v)) by grind only,
      ←exp_add,←exp_add]
    dsimp only [c]
    congr 2 <;> grind only
  have shifted := integralIoi_congr_positive sum diff
  have sn : s≠0 := by intro h; rw [h,zero_re] at sp; grind only
  have sn1 : s-1≠0 := by intro h; rw [h,zero_re] at right; grind only
  have cancel := Field.mul_inv_cancel sn
  have cancel₁ := Field.mul_inv_cancel sn1
  have normalized : C*(1/(s-1)-1/s)=cpow (n:Real) (-s)/(s*(s-1)) := by
    change C*(1/(s-1)-1/s)=C/(s*(s-1))
    simp only [Field.div_eq_mul_inv,Field.inv_mul,Semiring.one_mul]
    grind only
  rw [normalized] at shifted
  exact hasIntegralIoi_of_zero_initial proper cp initial shifted

end RH.GRH


namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

private theorem hasSum_supported_range (f : Nat → Complex) (N : Nat) (hs : ∀ i, N≤i → f i=0) :
    HasSum f (sumOver f (List.range N)) := by
  have finite (k : Nat) : HasSum (fun i : Nat => if i<k then f i else 0) (sumOver f (List.range k)) := by
    induction k with
    | zero => simpa only [Nat.not_lt_zero,ite_false,List.range_zero,sumOver,listSum] using
        (hasSum_zero (ι:=Nat))
    | succ k ih =>
      have H := ih.add (HasSum.single k (f k))
      have eq (i : Nat) : (if i<k then f i else 0)+(if i=k then f k else 0) = (if i<k+1 then f i else 0) := by
        by_cases h : i=k
        · subst i; simp [AddCommMonoid.zero_add]
        · simp only [ite_eq_right h,Semiring.add_zero,show (i<k+1)=(i<k) from propext (by omega)]
      rw [funext eq] at H
      simpa only [List.range_succ,sumOver,listSum_append,listSum,Semiring.add_zero] using H
  have same (i : Nat) : (if i<N then f i else 0)=f i := by split <;> first | rfl | exact (hs _ (by omega)).symm
  simpa only [same] using finite N

/-- Contribution of one positive index after the cutoff v = log n. -/
private noncomputable def primeLaplaceWeight (n : Nat) (v : Real) : Real :=
  if (n:Real)≤Real.exp v then 1/(n:Real)-Real.exp (-v) else 0

private theorem primeLaplaceWeight_bounds {n : Nat} (hn : 0<n) (v : Real) :
    0≤primeLaplaceWeight n v ∧ primeLaplaceWeight n v≤(n:Real)⁻¹ := by
  have np : 0<(n:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hn)
  have inv := Field.IsOrdered.inv_pos_iff.mpr np
  unfold primeLaplaceWeight
  split
  · rename_i h
    have le := Real.inv_antitone_pos np h
    rw [Real.exp_neg,Field.div_eq_mul_inv,Semiring.one_mul]
    have pos := Field.IsOrdered.inv_pos_iff.mpr (Real.exp_pos v)
    grind only
  · grind only

private theorem hasSum_primeLaplaceTerms (d M : Nat) (s : Complex) (v : Real) :
    HasSum (fun i : Nat => ofReal (lambdaClass d M (i+1)*primeLaplaceWeight (i+1) v)*exp ((1-s)*ofReal v))
      (ofReal (lambdaSum d M 0 (Real.exp v)-lambdaSum d M 1 (Real.exp v))*exp ((1-s)*ofReal v)) := by
  let y := Real.exp v
  let N := Real.floor y
  let f := fun i : Nat => lambdaClass d M (i+1)*primeLaplaceWeight (i+1) v
  have floor := Real.floor_spec y (Preorder.le_of_lt (Real.exp_pos v))
  have val (i : Nat) (hi : i<N) : primeLaplaceWeight (i+1) v=((i+1:Nat):Real)⁻¹-y⁻¹ := by
    have le : ((i+1:Nat):Real)≤(N:Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (by omega))
    rw [primeLaplaceWeight,ite_eq_left (IsPreorder.le_trans _ _ _ le floor.1),Real.exp_neg,Field.div_eq_mul_inv,Semiring.one_mul]
  have zero (i : Nat) (hi : N≤i) : ofReal (f i)=0 := by
    have le : ((N+1:Nat):Real)≤((i+1:Nat):Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (by omega))
    have bad : ¬ ((i+1:Nat):Real)≤Real.exp v := fun h => Preorder.lt_irrefl y (Preorder.lt_of_lt_of_le floor.2 (IsPreorder.le_trans _ _ _ le h))
    dsimp only [f,primeLaplaceWeight]
    rw [ite_eq_right bad,Semiring.mul_zero]; rfl
  have sumEq : lambdaSum d M 0 y-lambdaSum d M 1 y=listSum f (List.range N) := by
    unfold lambdaSum
    simp only [Semiring.pow_zero,Semiring.pow_one,Semiring.mul_one,show ∀ x : Real, x/1=x by intro x; grind only]
    rw [←listSum_hom (fun x : Real => x/y) (by grind only) (by intros; grind only [Field.div_eq_mul_inv])]
    rw [Ring.sub_eq_add_neg,←listSum_hom (fun x : Real => -x) (by grind only) (by intros; grind only),←listSum_add]
    apply listSum_congr_on
    intro i hi
    have nz : ((i+1:Nat):Real)≠0 := Preorder.ne_of_gt ((Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (Nat.succ_pos i)))
    dsimp only [f]
    rw [val i (List.mem_range.mp hi)]
    have := Field.inv_mul_cancel nz
    grind only [Field.div_eq_mul_inv]
  have h := (hasSum_supported_range (fun i => ofReal (f i)) N zero).mul_left (exp ((1-s)*ofReal v))
  change HasSum (fun i => ofReal (f i)*exp ((1-s)*ofReal v)) (ofReal (lambdaSum d M 0 y-lambdaSum d M 1 y)*exp ((1-s)*ofReal v))
  rw [sumEq]
  change HasSum _ (exp ((1-s)*ofReal v)*listSum (fun i => ofReal (f i)) (List.range N)) at h
  rw [listSum_hom ofReal (show ofReal 0=0 by rfl) ofReal_add] at h
  simpa only [CommSemiring.mul_comm (exp ((1-s)*ofReal v))] using h

private theorem lambdaClass_le_two_log (d M n : Nat) (hn : 0<n) :
    lambdaClass d M n≤2*Real.log (n:Real) := by
  have np : 0<(n:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hn)
  have one : (1:Real)≤(n:Real) := (Real.ofRat_le_ofRat 1 _).mpr (Rat.natCast_le_natCast.mpr hn)
  have logp := Real.log_mono_positive (by grind only : (0:Real)<1) one
  rw [Real.log_one] at logp
  have range := (Real.ofRat_le_ofRat (-1) ((legendreSym d n : Int):Rat)).mpr
    (Rat.intCast_le_intCast.mpr (legendreSym_range d n).1)
  change -1≤(legendreSym d n : Real) at range
  unfold lambdaClass; split
  · have b := OrderedRing.mul_le_mul_of_nonneg_left (show 1-(legendreSym d n:Real)≤2 by grind only) (vonMangoldt_nonneg n)
    have := vonMangoldt_le_log hn
    grind only
  · grind only

private theorem primeLaplaceTerm_dom (d M : Nat) {s : Complex} (hs : 1<s.re) :
    ∃ p c B : Real, 1<p ∧ 0<c ∧ 0≤B ∧ ∀ i : Nat, ∀ v : Real, 0<v →
      cNorm (ofReal (lambdaClass d M (i+1)*primeLaplaceWeight (i+1) v)*exp ((1-s)*ofReal v)) ≤
        (B*(((i+1:Nat):Real)^(-p)))*Real.exp (-(c*v)) := by
  let c := (s.re-1)/3
  let p := 1+c
  have cp : 0<c := by dsimp only [c]; grind only
  have pp : 1<p := by dsimp only [p]; grind only
  have bpos : 0≤2*c⁻¹ := by have := Field.IsOrdered.inv_pos_iff.mpr cp; grind only
  refine ⟨p,c,2*c⁻¹,pp,cp,bpos,fun i v hv => ?_⟩
  let n := ((i+1:Nat):Real)
  have np : 0<n := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (Nat.succ_pos i))
  have nr := Field.IsOrdered.inv_pos_iff.mpr np
  have pn := Real.rpow_pos np (-p)
  have ev := Real.exp_pos (-(c*v))
  have rightPos := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bpos (Preorder.le_of_lt pn)) (Preorder.le_of_lt ev)
  by_cases h : n≤Real.exp v
  · have logs := Real.log_mono_positive np h
    rw [Real.log_exp] at logs
    have w := primeLaplaceWeight_bounds (Nat.succ_pos i) v
    have g := (lambdaClass_nonneg_and_abs_le d M (i+1)).1
    have lg := lambdaClass_le_two_log d M (i+1) (Nat.succ_pos i)
    change lambdaClass d M (i+1) ≤ 2*Real.log n at lg
    have b₁ := OrderedRing.mul_le_mul_of_nonneg_left w.2 g
    have b₂ := OrderedRing.mul_le_mul_of_nonneg_right (show lambdaClass d M (i+1)≤2*v by grind only) (Preorder.le_of_lt nr)
    have vp := Real.add_one_le_exp (c*v)
    have scal := OrderedRing.mul_le_mul_of_nonneg_left (show c*v≤Real.exp (c*v) by grind only)
      (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr cp))
    have cancel := Field.inv_mul_cancel (Preorder.ne_of_gt cp)
    rw [←Semiring.mul_assoc,cancel,Semiring.one_mul] at scal
    have dbl := OrderedRing.mul_le_mul_of_nonneg_left scal (show (0:Real)≤2 by grind only)
    have vbound : 2*v*n⁻¹≤2*c⁻¹*Real.exp (c*v)*n⁻¹ :=
      OrderedRing.mul_le_mul_of_nonneg_right (by simpa only [Semiring.mul_assoc] using dbl) (Preorder.le_of_lt nr)
    have eb := OrderedRing.mul_le_mul_of_nonneg_left logs (Preorder.le_of_lt cp)
    have expo := Real.exp_mono (show (1-s.re)*v+c*v-Real.log n≤(-p)*Real.log n + -(c*v) by dsimp only [p,c] at eb ⊢; grind only)
    rw [Real.exp_add,←Real.rpow_of_pos np] at expo
    rw [Ring.sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_neg,Real.exp_log np] at expo
    have non := Preorder.le_of_lt (Real.exp_pos ((1-s.re)*v))
    have b₃ := OrderedRing.mul_le_mul_of_nonneg_right (IsPreorder.le_trans _ _ _ b₁ (IsPreorder.le_trans _ _ _ b₂ vbound)) non
    have total := OrderedRing.mul_le_mul_of_nonneg_left expo bpos
    rw [cNorm_mul,cNorm_ofReal_nonneg (OrderedRing.mul_nonneg g w.1),cNorm_exp,
      show ((1-s)*ofReal v).re=(1-s.re)*v by ton_prove]
    change _≤(2*c⁻¹*n^(-p))*Real.exp (-(c*v))
    grind only
  · change cNorm (ofReal (lambdaClass d M (i+1)*primeLaplaceWeight (i+1) v)*_)≤(2*c⁻¹*n^(-p))*Real.exp (-(c*v))
    rw [primeLaplaceWeight,ite_eq_right h,Semiring.mul_zero,show ofReal 0=0 by rfl,Semiring.zero_mul,cNorm_zero]
    exact rightPos

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

/-- Laplace transform of the normalized prime error in terms of the Dirichlet series of its actual arithmetic coefficients. -/
theorem hasIntegralIoi_primeError (d M : Nat) {s : Complex} (hs : 1<s.re) :
    HasIntegralIoi (fun v => ofReal (primeError d M (Real.exp v))*exp ((1-s)*ofReal v))
      (dirichletSeries (fun n => ofReal (lambdaClass d M n)) s/(s*(s-1)) -
        ofReal ((totient M:Real)⁻¹)/(s-1)^2 - ofReal (logDerivMean d M 1).re/(s-1)) := by
  let q := s-1
  have qp : 0<q.re := by change 0<s.re-1; grind only
  have qn : q≠0 := fun e => by have := congrArg Complex.re e; change q.re=0 at this; grind only
  have sn : s≠0 := fun e => by rw [e] at hs; change 1<(0:Real) at hs; grind only
  let p := (totient M:Real)⁻¹
  let k := (logDerivMean d M 1).re
  let E := fun v => primeError d M (Real.exp v)
  let L := fun v : Real => exp ((1-s)*ofReal v)
  have z := (hasIntegralIoi_laplace_pow qp 0).mul_left (ofReal k)
  have lin := (hasIntegralIoi_laplace_pow qp 1).mul_left (ofReal p)
  have fz : (fun t : Real => ofReal k*(ofReal t^0*exp (-(q*ofReal t))))=fun t => ofReal k*L t := by
    funext t; dsimp only [L,q]; rw [Semiring.pow_zero,Semiring.one_mul,show -((s-1)*ofReal t)=(1-s)*ofReal t by grind only]
  have fl : (fun t : Real => ofReal p*(ofReal t^1*exp (-(q*ofReal t))))=fun t => ofReal (t*p)*L t := by
    funext t; dsimp only [L,q]
    rw [Semiring.pow_one,ofReal_mul,show -((s-1)*ofReal t)=(1-s)*ofReal t by grind only]
    grind only
  change HasIntegralIoi _ (ofReal k*((1:Complex)/q^1)) at z
  change HasIntegralIoi _ (ofReal p*((1:Complex)/q^2)) at lin
  rw [fz,Semiring.pow_one,Field.div_eq_mul_inv,Semiring.one_mul,←Field.div_eq_mul_inv] at z
  rw [fl,Field.div_eq_mul_inv,Semiring.one_mul,←Field.div_eq_mul_inv] at lin

  let T := fun (i : Nat) (v : Real) => ofReal (lambdaClass d M (i+1)*primeLaplaceWeight (i+1) v)*L v
  have eqRaw (v : Real) : ofReal (E v)*L v+ofReal (v*p)*L v+ofReal k*L v=tsum (fun i => T i v) := by
    rw [(hasSum_primeLaplaceTerms d M s v).tsum_eq]
    dsimp only [E,primeError,p,k,L]
    rw [Real.log_exp,Field.div_eq_mul_inv,ofReal_sub,ofReal_sub,ofReal_sub,ofReal_mul]
    grind only
  let a := fun n => ofReal (lambdaClass d M n)
  have intT (i : Nat) : HasIntegralIoi (T i) (dirichletTerm a s i/(s*q)) := by
    have h := (hasIntegralIoi_prime_cutoff (s:=s) (by grind only) (Nat.succ_pos i)).mul_left (a (i+1))
    have eq (v : Real) : a (i+1)*(ofReal (primeLaplaceWeight (i+1) v)*exp ((1-s)*ofReal v))=T i v := by
      dsimp only [T,L,a]; rw [ofReal_mul]; grind only
    change HasIntegralIoi (fun v => a (i+1)*(ofReal (primeLaplaceWeight (i+1) v)*exp ((1-s)*ofReal v))) _ at h
    rw [funext eq] at h
    have v : a (i+1)*(cpow ((i+1:Nat):Real) (-s)/(s*(s-1)))=dirichletTerm a s i/(s*q) := by
      dsimp only [dirichletTerm,q]; simp only [Field.div_eq_mul_inv]; grind only
    rwa [v] at h
  obtain ⟨p',c,B,pp,cp,Bp,dominates⟩ := primeLaplaceTerm_dom d M hs
  have major := hasIntegralIoi_real_exp_neg_mul cp
  have series : Summable (fun i : Nat => ofReal (B*((i+1:Nat):Real)^(-p'))) := by
    obtain ⟨u,h⟩ := summable_pSeries pp
    exact ⟨_,by simpa only [Semiring.natCast_succ,ofReal_mul] using h.mul_left (ofReal B)⟩
  obtain ⟨U,u⟩ := series
  have ub := u.nonneg_real (fun i => OrderedRing.mul_nonneg Bp (Preorder.le_of_lt (Real.rpow_pos
    ((Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (Nat.succ_pos i))) _)))
  let un := U.re
  have gi := major.mul_left (ofReal un)
  have boundRaw (v : Real) (hv : 0<v) : cNorm (tsum (fun i => T i v))≤un*Real.exp (-(c*v)) := by
    have sT := hasSum_primeLaplaceTerms d M s v
    rw [sT.tsum_eq]
    have scaled := u.mul_left (ofReal (Real.exp (-(c*v))))
    rw [←ub.2] at scaled
    change HasSum (fun i : Nat => ofReal (Real.exp (-(c*v)))*ofReal (B*((i+1:Nat):Real)^(-p'))) _ at scaled
    simp only [←ofReal_mul] at scaled
    apply sT.norm_le_of_majorant (B:=U.re*Real.exp (-(c*v))) (b:=fun i : Nat => B*((i+1:Nat):Real)^(-p')*Real.exp (-(c*v))) _
      (fun i => dominates i v hv)
    simpa only [CommSemiring.mul_comm (Real.exp (-(c*v)))] using scaled
  have proper (lo hi : Real) (pos : 0<lo) (ord : lo≤hi) : ∃ J, HasIntegralOn (fun v => tsum (fun i => T i v)) lo hi J := by
    have ex := integrableOn_exp_real_weight (G:=id) (A:=hi) (primeError_comp_exp_locallyLipschitz d M) ord (L:=1) (by grind only)
      (fun t ht hhi => by change Real.abs t≤hi; rw [Real.abs_of_nonneg (by grind only)]; exact hhi)
      (fun x y _ xy _ => by change Real.abs (y-x)≤1*(y-x); rw [Real.abs_of_nonneg (by grind only)]; grind only) (1-s)
    obtain ⟨J,hJ⟩ := ex
    obtain ⟨P,hP⟩ := lin.1 lo hi pos ord
    obtain ⟨Q,hQ⟩ := z.1 lo hi pos ord
    have e : HasIntegralOn (fun v => ofReal (E v)*L v) lo hi J := integralOn_congr_interval hJ (fun t _ _ => CommSemiring.mul_comm ..)
    have raw := (e.add hP).add hQ
    change HasIntegralOn (fun v => ofReal (E v)*L v+ofReal (v*p)*L v+ofReal k*L v) _ _ _ at raw
    exact ⟨_,funext eqRaw ▸ raw⟩
  have ig := integrableIoi_of_dominated proper (show IntegrableIoi (fun v => ofReal (un*Real.exp (-(c*v)))) from
    ⟨_,by simpa only [ofReal_mul] using gi⟩) boundRaw
  obtain ⟨J,raw⟩ := ig
  have termwise := hasSum_intIoi_of_summable_majorant (f:=T) (fun i => ⟨_,intT i⟩)
    ⟨_,raw⟩ ⟨_,major⟩ (fun v _ => Preorder.le_of_lt (Real.exp_pos _)) ⟨_,u⟩ dominates
  rw [raw.intIoi_eq] at termwise
  have total := termwise.mul_left (s*q)
  have cancel (i : Nat) : (s*q)*intIoi (T i)=dirichletTerm a s i := by
    rw [(intT i).intIoi_eq,CommSemiring.mul_comm,Field.div_mul_cancel (fun e => (Field.of_mul_eq_zero e).elim sn qn)]
  change HasSum (fun i => (s*q)*intIoi (T i)) _ at total
  rw [funext cancel] at total
  have tsumEq := total.tsum_eq
  change dirichletSeries a s=(s*q)*J at tsumEq
  have val : dirichletSeries a s/(s*q)=J := by
    rw [tsumEq,Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (show s*q≠0 from fun e => (Field.of_mul_eq_zero e).elim sn qn)
    grind only
  have core := (raw.sub lin).sub z
  have restore (v : Real) : tsum (fun i => T i v)-ofReal (v*p)*L v-ofReal k*L v=ofReal (E v)*L v := by
    rw [←eqRaw]; grind only
  change HasIntegralIoi (fun v => tsum (fun i => T i v)-ofReal (v*p)*L v-ofReal k*L v) _ at core
  rw [funext restore,←val] at core
  exact core

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem lseries_sum_on_list {I : Type} (L : List I) {f : I → Nat → Complex} {s : Complex} {X : I → Complex}
    (h : ∀ i, LSeriesHasSum (f i) s (X i)) :
    LSeriesHasSum (fun n => listSum (fun i => f i n) L) s (listSum X L) := by
  induction L with
  | nil =>
    have eq (n : Nat) : dirichletTerm (fun _ => 0) s n=0 := Semiring.zero_mul _
    change HasSum (dirichletTerm (fun _ => 0) s) 0
    rw [funext eq]; exact hasSum_zero
  | cons i L ih =>
    have sum := (h i).add ih
    have eq (n : Nat) : dirichletTerm (f i) s n+dirichletTerm (fun j => listSum (fun a => f a j) L) s n =
        dirichletTerm (fun j => listSum (fun a => f a j) (i::L)) s n := by
      dsimp only [dirichletTerm,listSum]; grind only
    change HasSum (fun n => dirichletTerm (f i) s n+dirichletTerm (fun j => listSum (fun a => f a j) L) s n) _ at sum
    rwa [funext eq] at sum

private theorem totient_cast_nonzero {M : Nat} (hm : 0<M) : (totient M : Complex)≠0 := by
  have pos : 0<totient M := by
    by_cases h : M=1
    · subst M; change 0<((List.range 1).filter (fun i => decide (i.Coprime 1))).length; decide
    have mem : 1∈(List.range M).filter (fun i => decide (i.Coprime M)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),_root_.decide_eq_true (Nat.coprime_one_left M)⟩
    exact List.length_pos_of_mem mem
  intro bad
  have := congrArg cNorm bad
  rw [cNorm_natCast,cNorm_zero] at this
  have := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr pos)
  change 0<(totient M:Real) at this
  grind only

/-- The meromorphic expression given by the character logarithmic derivatives
already equals the actual Laplace integral throughout its open half-plane of convergence. -/
theorem hasIntegralIoi_primeError_logDerivMean {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    (odd : 2<d) (cop : M.Coprime d) {s : Complex} (hs : 1<s.re) :
    HasIntegralIoi (fun v => ofReal (primeError d M (Real.exp v))*exp ((1-s)*ofReal v))
      ((logDerivMean d M s/s-ofReal (logDerivMean d M 1).re)/(s-1)) := by
  classical
  obtain ⟨L,hL,full⟩ := DirichletChar.exists_enumeration hm
  let φ := (totient M:Complex)
  let u := s-1
  let a := fun n => ofReal (lambdaClass d M n)
  let f := fun (χ : DirichletChar M) (n : Nat) => χ (n:Int)*ofReal (vonMangoldt n) -
    (quadTwist χ d hd) (n:Int)*ofReal (vonMangoldt n)
  let δ := fun χ : DirichletChar M => if χ=1 then (1:Complex) else 0
  let D := fun χ : DirichletChar M => logDeriv (twistedEntireL χ d) s-logDeriv (entireL χ) s
  let B := fun χ : DirichletChar M => δ χ/u+D χ
  have series (χ : DirichletChar M) : LSeriesHasSum (f χ) s (B χ) := by
    have left := LSeriesHasSum_mul_vonMangoldt hm χ hs
    have right := LSeriesHasSum_mul_vonMangoldt (Nat.mul_pos hm (by have := hd.1; omega)) (quadTwist χ d hd) hs
    rw [ite_eq_right (quadTwist_ne_one χ hd odd cop),Field.div_eq_mul_inv,Semiring.zero_mul] at right
    have added := left.add (right.mul_left (-1))
    have eq (n : Nat) : dirichletTerm (fun j => χ (j:Int)*ofReal (vonMangoldt j)) s n +
        (-1)*dirichletTerm (fun j => (quadTwist χ d hd) (j:Int)*ofReal (vonMangoldt j)) s n=dirichletTerm (f χ) s n := by
      dsimp only [dirichletTerm,f]; grind only
    change HasSum (fun n => dirichletTerm (fun j => χ (j:Int)*ofReal (vonMangoldt j)) s n +
        (-1)*dirichletTerm (fun j => (quadTwist χ d hd) (j:Int)*ofReal (vonMangoldt j)) s n) _ at added
    rw [funext eq] at added
    dsimp only [B,D,δ,u]; rw [twistedEntireL_eq χ d hd]
    have rearrange (A X Y : Complex) : A-X+(-1)*(0-Y)=A+(Y-X) := by grind only
    rw [rearrange] at added
    exact added
  have charEq (n : Nat) : listSum (fun χ => χ (n:Int)) L=if n%M=1%M then φ else 0 :=
    (DirichletChar.hasSum_enum hL full _).tsum_eq.symm.trans (DirichletChar.dual_orthogonality hm n)
  have eqCoeff (n : Nat) : listSum (fun χ => f χ n) L=φ*a n := by
    let c := ofReal (vonMangoldt n)*(1-(legendreSym d n:Complex))
    have eq (χ : DirichletChar M) : f χ n=c*χ (n:Int) := by
      dsimp only [f,c]; rw [quadTwist_apply]; grind only
    rw [funext eq,listSum_scale,charEq]
    dsimp only [a,lambdaClass,c]
    split <;> rename_i h
    · rw [ofReal_mul,ofReal_sub]; change _=φ*(ofReal (vonMangoldt n)*(1-(legendreSym d n:Complex)))
      grind only
    · change _=φ*0; grind only
  have delta : listSum (fun χ => δ χ/u) L=1/u := by
    have imp := (HasSum.single (1:DirichletChar M) (1:Complex)).mul_left (1/u)
    have eq (χ : DirichletChar M) : (1/u)*δ χ=δ χ/u := by dsimp only [δ]; split <;> grind only [Field.div_eq_mul_inv]
    change HasSum (fun χ => (1/u)*δ χ) (1/u*1) at imp
    rw [funext eq,Semiring.mul_one] at imp
    exact (DirichletChar.hasSum_enum hL full _).unique imp
  let V := listSum D L
  have logmean : logDerivMean d M s=(V-1)/φ := by
    unfold logDerivMean
    rw [(DirichletChar.hasSum_enum hL full D).tsum_eq]
  have eqSum : listSum B L=1/u+V := by unfold B; rw [listSum_add,delta]
  have φn : φ≠0 := totient_cast_nonzero hm
  have sn : s≠0 := by intro e; rw [e] at hs; change 1<(0:Real) at hs; grind only
  have un : u≠0 := by intro e; have := congrArg Complex.re e; change s.re-1=0 at this; grind only
  have total := lseries_sum_on_list L series
  unfold LSeriesHasSum at total
  rw [funext eqCoeff,eqSum] at total
  have t := total.mul_left φ⁻¹
  have reduce (n : Nat) : φ⁻¹*dirichletTerm (fun j => φ*a j) s n=dirichletTerm a s n := by
    dsimp only [dirichletTerm]; have := Field.inv_mul_cancel φn; grind only
  change HasSum (fun n => φ⁻¹*dirichletTerm (fun j => φ*a j) s n) _ at t
  rw [funext reduce] at t
  have Dval : dirichletSeries a s=φ⁻¹*(1/u+V) := t.tsum_eq
  have integral := hasIntegralIoi_primeError d M hs
  have cast (n : Nat) : ofReal (n:Real)=(n:Complex) := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Semiring.natCast_succ,Semiring.natCast_succ,ofReal_add,ih]; rfl
  rw [ofReal_inv,cast] at integral
  let K := ofReal (logDerivMean d M 1).re
  change HasIntegralIoi _ (dirichletSeries a s/(s*u)-φ⁻¹/u^2-K/u) at integral
  rw [Dval] at integral
  change HasIntegralIoi _ ((logDerivMean d M s/s-K)/u)
  rw [logmean]
  have alg : φ⁻¹*(1/u+V)/(s*u)-φ⁻¹/u^2-K/u = ((V-1)/φ/s-K)/u := by
    simp only [Field.div_eq_mul_inv,Field.inv_mul,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
    have := Field.mul_inv_cancel sn
    have lin : s*u⁻¹=1+u⁻¹ := by dsimp only [u]; have := Field.mul_inv_cancel un; dsimp only [u] at this; grind only
    have relation := congrArg (s⁻¹*·) lin
    grind only
  rwa [alg] at integral

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem positive_mul_rpow {x y : Real} (hx : 0<x) (hy : 0<y) (e : Real) :
    (x*y)^e=x^e*y^e := by
  rw [Real.rpow_of_pos (OrderedRing.mul_pos hx hy),Real.log_mul hx hy,Semiring.left_distrib,
    Real.exp_add,Real.rpow_of_pos hx,Real.rpow_of_pos hy]

private theorem positive_half_power {u : Real} (hu : 0<u) : Real.sqrt u=u^((1:Real)/2) := by
  let a := u^((1:Real)/2)
  have ap : 0<a := Real.rpow_pos hu _
  have sq : a*a=u := by
    dsimp only [a]; rw [←Real.rpow_add hu,show (1:Real)/2+1/2=1 by grind only,
      Real.rpow_of_pos hu,Semiring.one_mul,Real.exp_log hu]
  have rs := Real.sqrt_sq (Preorder.le_of_lt hu)
  have rp := Real.sqrt_nonneg u
  have prod : (Real.sqrt u-a)*(Real.sqrt u+a)=0 := by grind only
  exact (Field.of_mul_eq_zero prod).elim (fun _ => by grind only) (fun _ => by grind only)

/-- Every fixed power is dominated by the Gaussian test functions' exponential decay. -/
theorem gaussianMonomial_rpow_bound (j : Fin 2) {p : Real} (hp : 0<p) :
    ∃ C : Real, 0<C ∧ ∀ x : Real, 0<x → cNorm (ofReal (gaussianMonomial j x))≤C*x^(-p) := by
  have pp := Real.rpow_pos hp p
  refine ⟨3*p^p,by grind only,fun x hx => ?_⟩
  have log := Real.log_le_self (x:=x/p) (by rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos hx (Field.IsOrdered.inv_pos_iff.mpr hp))
  rw [Real.log_div hx hp] at log
  have linear := OrderedRing.mul_le_mul_of_nonneg_right log (Preorder.le_of_lt hp)
  rw [Field.div_mul_cancel (Preorder.ne_of_gt hp)] at linear
  have exp := Real.exp_mono (show -x+ -x≤p*Real.log p+(-p)*Real.log x by grind only)
  rw [Real.exp_add,Real.exp_add,← Real.rpow_of_pos hp,← Real.rpow_of_pos hx] at exp
  have b := norm_gaussianMonomial_le j (Preorder.le_of_lt hx)
  have bound := OrderedRing.mul_le_mul_of_nonneg_left exp (show (0:Real)≤3 by grind only)
  grind only

private theorem jacobi_offsquare_growth {u e : Real} (hu : 1≤u) (he : 0<e) :
    2*Real.sqrt u*(1+Real.log u)≤(2*(1+e⁻¹))*u^((1:Real)/2+e) := by
  have up : 0<u := by grind only
  have ln := Real.log_mono_positive (by grind only : (0:Real)<1) hu
  rw [Real.log_one] at ln
  have E := Real.rpow_pos up e
  have z := OrderedRing.mul_nonneg (Preorder.le_of_lt he) ln
  have el := Real.add_one_le_exp (e*Real.log u)
  rw [←Real.rpow_of_pos up] at el
  have scale := OrderedRing.mul_le_mul_of_nonneg_left (show e*Real.log u≤u^e by grind only)
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr he))
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt he),Semiring.one_mul] at scale
  have logbound : 1+Real.log u ≤ (1+e⁻¹)*u^e := by grind only
  have b := OrderedRing.mul_le_mul_of_nonneg_left logbound (Preorder.le_of_lt (Real.rpow_pos up ((1:Real)/2)))
  rw [positive_half_power up,Real.rpow_add up]
  grind only

private theorem gaussian_pair_envelope {t : Real} (ht : 0<t) {p C : Real} (hC : 0<C) {f : Nat → Complex}
    (bound : ∀ n : Nat, 0<n → cNorm (f n)≤C*((n:Real)*t)^(-p)) {m n : Nat} (hm : 0<m) (hn : 0<n) :
    cNorm (f n)*cNorm (f m)≤C^2*((n*m:Nat):Real)^(-p)*t^(-(2*p)) := by
  have np : 0<(n:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hn)
  have mp : 0<(m:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hm)
  have b := bound n hn
  have b' := bound m hm
  have p₁ := OrderedRing.mul_le_mul_of_nonneg_right b (cNorm_nonneg (f m))
  have p₂ := OrderedRing.mul_le_mul_of_nonneg_left b' (Preorder.le_of_lt (OrderedRing.mul_pos hC (Real.rpow_pos (OrderedRing.mul_pos np ht) (-p))))
  have le := IsPreorder.le_trans _ _ _ p₁ p₂
  rw [positive_mul_rpow np ht,positive_mul_rpow mp ht] at le
  rw [Semiring.natCast_mul,positive_mul_rpow np mp,show -(2*p)= -p + -p by grind only,Real.rpow_add ht]
  grind only

private theorem theta_pair_scale {t T : Real} (ht : 0<t) (hT : 0<T) (h : T⁻¹≤t) (e : Real) :
    t^(-3-2*e) ≤ T^2*t^(-1-2*e) := by
  have b := Real.inv_antitone_pos (Field.IsOrdered.inv_pos_iff.mpr hT) h
  rw [Field.inv_inv] at b
  have sq := OrderedRing.mul_le_mul_of_nonneg_left b (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ht))
  have sq' := OrderedRing.mul_le_mul_of_nonneg_right b (Preorder.le_of_lt hT)
  have neg : t^(-(1:Real))=t⁻¹ := by
    rw [Real.rpow_of_pos ht,show (-(1:Real))*Real.log t= -Real.log t by grind only,Real.exp_neg,Real.exp_log ht]
  rw [show -3-2*e= (-1)+(-1)+(-1-2*e) by grind only,Real.rpow_add ht,Real.rpow_add ht,neg]
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (Preorder.le_of_lt (Real.rpow_pos ht _))
  grind only

open Classical in
private theorem gaussian_pair_correlation_bound {X : Nat} {T t η A B : Real}
    (Tpos : 0<T) (tpos : 0<t) (ep : 0<η) (inv : T⁻¹≤t) (xbound : (X:Real)≤T^2)
    (ap : 0<A) (bp : 0<B) {f : Nat → Complex}
    (low : ∀ n : Nat, 0<n → cNorm (f n)≤A*((n:Real)*t)^(-((1:Real)/2+η)))
    (high : ∀ n : Nat, 0<n → cNorm (f n)≤B*((n:Real)*t)^(-((3:Real)/2+η)))
    {m n : Nat} (hm : 0<m) (hn : 0<n) :
    cNorm (f n)*cNorm (f m)*jacobiCorrelationBound X (n*m)≤
      (T^2*t^(-1-2*η)) *
        (A^2*(if (∃ b : Nat, n*m=b*b) ∨ (∃ b : Nat, 2*(n*m)=b*b)
          then ((n*m:Nat):Real)^(-((1:Real)/2+η)) else 0) +
         B^2*(2*(1+(η/2)⁻¹))*((n*m:Nat):Real)^(-(1+η/2))) := by
  classical
  let u := ((n*m:Nat):Real)
  have up : 0<u := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (Nat.mul_pos hn hm))
  have u1 : 1≤u := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (Nat.mul_pos hn hm))
  have ηp : 0<η/2 := by grind only
  let C := 2*(1+(η/2)⁻¹)
  have cp : 0<C := by have := Field.IsOrdered.inv_pos_iff.mpr ηp; dsimp [C]; grind only
  let P := T^2*t^(-1-2*η)
  have tp := Real.pow_pos_of_pos Tpos 2
  have pp : 0<P := OrderedRing.mul_pos tp (Real.rpow_pos tpos _)
  let E := (∃ b : Nat, n*m=b*b) ∨ (∃ b : Nat, 2*(n*m)=b*b)
  by_cases sq : E
  · have lowB := gaussian_pair_envelope tpos ap low hm hn
    rw [show -(2*((1:Real)/2+η))= -1-2*η by grind only] at lowB
    have xlow := OrderedRing.mul_le_mul_of_nonneg_left xbound
      (OrderedRing.mul_nonneg (cNorm_nonneg (f n)) (cNorm_nonneg (f m)))
    have b := OrderedRing.mul_le_mul_of_nonneg_right lowB (Preorder.le_of_lt tp)
    have extra := OrderedRing.mul_nonneg (Preorder.le_of_lt pp)
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=B)) (Preorder.le_of_lt cp))
        (Preorder.le_of_lt (Real.rpow_pos up (-(1+η/2)))))
    unfold jacobiCorrelationBound; rw [ite_eq_left sq,ite_eq_left sq]
    change _≤P*(A^2*u^(-((1:Real)/2+η))+B^2*C*u^(-(1+η/2)))
    dsimp only [P,u] at *; grind only
  · have highB := gaussian_pair_envelope tpos bp high hm hn
    rw [show -(2*((3:Real)/2+η))= -3-2*η by grind only] at highB
    have sc := theta_pair_scale tpos Tpos inv η
    have sc' := OrderedRing.mul_le_mul_of_nonneg_left sc
      (OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=B)) (Preorder.le_of_lt (Real.rpow_pos up (-((3:Real)/2+η)))))
    have ub : cNorm (f n)*cNorm (f m)≤B^2*u^(-((3:Real)/2+η))*P := IsPreorder.le_trans _ _ _ highB sc'
    have corr := jacobi_offsquare_growth u1 ηp
    have bound₁ := OrderedRing.mul_le_mul_of_nonneg_left corr
      (OrderedRing.mul_nonneg (cNorm_nonneg (f n)) (cNorm_nonneg (f m)))
    have bound₂ := OrderedRing.mul_le_mul_of_nonneg_right ub (OrderedRing.mul_nonneg (Preorder.le_of_lt cp)
      (Preorder.le_of_lt (Real.rpow_pos up ((1:Real)/2+η/2))))
    have expo : u^(-((3:Real)/2+η))*u^((1:Real)/2+η/2)=u^(-(1+η/2)) := by
      rw [←Real.rpow_add up]; congr 1; grind only
    unfold jacobiCorrelationBound; rw [ite_eq_right sq,ite_eq_right sq]
    change cNorm (f n)*cNorm (f m)*(2*Real.sqrt u*(1+Real.log u))≤P*(A^2*0+B^2*C*u^(-(1+η/2)))
    change cNorm (f n)*cNorm (f m)*(2*Real.sqrt u*(1+Real.log u))≤_ at bound₁
    change cNorm (f n)*cNorm (f m)*(C*u^((1:Real)/2+η/2))≤_ at bound₂
    have eq : B^2*u^(-((3:Real)/2+η))*P*(C*u^((1:Real)/2+η/2))=P*(B^2*C)*u^(-(1+η/2)) := by rw [←expo]; grind only
    rw [eq] at bound₂
    exact IsPreorder.le_trans _ _ _ bound₁ (IsPreorder.le_trans _ _ _ bound₂ (by grind only))

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- Finite positive subsums of a product p-series are bounded independently of the indices. -/
private theorem positive_double_pSeries {q : Real} (hq : 1<q) :
    ∃ D : Real, 0≤D ∧ ∀ L : List Nat, L.Nodup → (∀ n∈L, 0<n) →
      listSum (fun n => listSum (fun m => ((n*m:Nat):Real)^(-q)) L) L≤D := by
  let w (n : Nat) := (n:Real)^(-q)
  let v (n : Nat) := ((n:Real)+1)^(-q)
  have vn (n : Nat) : 0≤v n := by
    have h := OrderedRing.natCast_nonneg (R:=Real) (a:=n)
    exact Preorder.le_of_lt (Real.rpow_pos (show 0<(n:Real)+1 by grind only) _)
  obtain ⟨C,bd⟩ := subsums_bdd_of_summable vn (summable_pSeries hq)
  have cp : 0≤C := bd [] List.Pairwise.nil
  refine ⟨C*C,OrderedRing.mul_nonneg cp cp,fun L nd pos => ?_⟩
  have nd' : (L.map (fun n => n-1)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro n m hn hm ne eq
    have := pos n hn; have := pos m hm
    change n-1=m-1 at eq
    omega
  have bw := bd _ nd'
  change listSum v (L.map (fun n => n-1))≤C at bw
  rw [listSum_map] at bw
  have cancel : listSum (fun n => v (n-1)) L=listSum w L := by
    apply listSum_congr_on; intro n hn
    have h := pos n hn
    have h' : (n-1)+1=n := by omega
    dsimp only [v,w]
    rw [←Semiring.natCast_succ,h']
  rw [cancel] at bw
  have prod : listSum (fun n => listSum (fun m => ((n*m:Nat):Real)^(-q)) L) L=
      listSum w L*listSum w L := by
    calc
      _ = listSum (fun n => listSum w L*w n) L := by
        apply listSum_congr_on; intro n hn
        rw [CommSemiring.mul_comm (listSum w L),←listSum_scale]
        apply listSum_congr_on; intro m hm
        have np : 0<(n:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (pos n hn))
        have mp : 0<(m:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (pos m hm))
        rw [Semiring.natCast_mul,positive_mul_rpow np mp]
      _ = _ := listSum_scale _ _ _
  rw [prod]
  have nonneg := listSum_mono (f:=fun _ : Nat => (0:Real)) (g:=w) L (fun i hi =>
    Preorder.le_of_lt (Real.rpow_pos (show 0<(i:Real) from
      (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (pos i hi))) _))
  rw [listSum_zero] at nonneg
  have := OrderedRing.mul_le_mul_of_nonneg_left bw nonneg
  have := OrderedRing.mul_le_mul_of_nonneg_right bw cp
  grind only

end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

private theorem product_budget {I J : Type _} {f : I → Real} {g : J → Real} {A B : Real}
    (nf : ∀ i, 0≤f i) (ng : ∀ j, 0≤g j)
    (fa : ∀ S : List I, S.Nodup → listSum f S ≤ A) (gb : ∀ S : List J, S.Nodup → listSum g S ≤ B)
    (S : List (I×J)) (hs : S.Nodup) : listSum (fun p => f p.1*g p.2) S ≤ A*B := by
  obtain ⟨U,hu,coverU⟩ := exists_nodup_cover (S.map Prod.fst)
  obtain ⟨V,hv,coverV⟩ := exists_nodup_cover (S.map Prod.snd)
  let pairs := U.flatMap (fun i => V.map (fun j => (i,j)))
  have subset : S ⊆ pairs := by
    rintro ⟨i,j⟩ mem
    have mi : i∈U := coverU (List.mem_map.mpr ⟨(i,j),mem,rfl⟩)
    have mj : j∈V := coverV (List.mem_map.mpr ⟨(i,j),mem,rfl⟩)
    exact List.mem_flatMap.mpr ⟨i,mi,List.mem_map.mpr ⟨j,mj,rfl⟩⟩
  have order := sumRealOver_le_of_subset (f := fun p => f p.1*g p.2) (fun p => OrderedRing.mul_nonneg (nf p.1) (ng p.2)) hs subset
  apply Std.le_trans order
  simp only [sumRealOver, pairs, listSum_flatMap, listSum_map, listSum_scale]
  rw [show (fun i => f i*listSum g V) = fun i => listSum g V*f i from funext (fun _ => CommSemiring.mul_comm ..),
    listSum_scale, CommSemiring.mul_comm (listSum g V)]
  have nv : 0≤listSum g V := sumRealOver_le_of_subset (J:=[]) ng List.nodup_nil (by simp)
  have nA : 0≤A := fa [] List.nodup_nil
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right (fa U hu) nv)
    (OrderedRing.mul_le_mul_of_nonneg_left (gb V hv) nA)

private theorem triple_pSeries_budget {α : Real} (hα : 1/2<α) :
    ∃ B : Real, 0≤B ∧ ∀ L : List (Nat × Nat × Nat), L.Nodup →
      listSum (fun (t : Nat × Nat × Nat) => ((t.1:Real)+1)^(-(2*α)) *
        (((t.2.1:Real)+1)^(-(2*α))*((t.2.2:Real)+1)^(-(2*α)))) L ≤ B := by
  let w (n : Nat) : Real := ((n:Real)+1)^(-(2*α))
  have nn (n : Nat) : 0≤w n := Std.le_of_lt (Real.rpow_pos (by
    have := OrderedRing.natCast_nonneg (R:=Real) (a:=n); grind only : 0<(n:Real)+1) _)
  have one : Summable (fun n => ofReal (w n)) := summable_pSeries (by grind only : 1<2*α)
  obtain ⟨A,hA⟩ := subsums_bdd_of_summable nn one
  have a0 : 0≤A := hA [] List.nodup_nil
  let P (t : Nat × Nat) := w t.1*w t.2
  have pair (L : List (Nat×Nat)) (hd : L.Nodup) : listSum P L ≤ A*A :=
    product_budget nn nn hA hA L hd
  exact ⟨A*(A*A),OrderedRing.mul_nonneg a0 (OrderedRing.mul_nonneg a0 a0),
    product_budget nn (fun t : Nat×Nat => OrderedRing.mul_nonneg (nn t.1) (nn t.2)) hA pair⟩

private theorem square_weight_identity {α k n m a b u : Real} (hk : 0<k) (hn : 0<n) (hm : 0<m)
    (ha : 0<a) (hb : 0<b) (hu : 0<u) (e : k*n=a*(b*b)) (d : m=a*(u*u)) :
    (n*m)^(-α) = k^α*(a^(-(2*α))*(b^(-(2*α))*u^(-(2*α)))) := by
  have l := congrArg Real.log e
  rw [Real.log_mul hk hn,Real.log_mul ha (OrderedRing.mul_pos hb hb),Real.log_mul hb hb] at l
  have r := congrArg Real.log d
  rw [Real.log_mul ha (OrderedRing.mul_pos hu hu),Real.log_mul hu hu] at r
  rw [Real.rpow_of_pos (OrderedRing.mul_pos hn hm),Real.log_mul hn hm, Real.rpow_of_pos hk,
    Real.rpow_of_pos ha,Real.rpow_of_pos hb,Real.rpow_of_pos hu,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1; grind only

/-- For an exceptional modulus knm that is a square, the weights (nm)^(-α)
have a uniform finite-subsum bound obtained from the convergent triple p-series. -/
private theorem exceptional_budget_fixed {α : Real} (hα : 1/2<α) (k : Nat) (hk : 0<k) :
    ∃ C : Real, 0≤C ∧ ∀ S : List (Nat × Nat), S.Nodup → (∀ e∈S, 0<e.1 ∧ 0<e.2) →
      (∀ e∈S, ∃ t : Nat, k*e.1*e.2=t*t) →
      listSum (fun (e : Nat × Nat) => ((e.1:Real)*(e.2:Real))^(-α)) S ≤ C := by
  classical
  obtain ⟨B,B0,all⟩ := triple_pSeries_budget hα
  have castPos {i : Nat} (h : 0<i) : 0<(i:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr h)
  have kp := Real.rpow_pos (castPos hk) α
  refine ⟨(k:Real)^α*B, OrderedRing.mul_nonneg (Std.le_of_lt kp) B0, ?_⟩
  intro S nd pos sq
  let W (t : Nat × Nat × Nat) := ((t.1:Real)+1)^(-(2*α)) *
        (((t.2.1:Real)+1)^(-(2*α))*((t.2.2:Real)+1)^(-(2*α)))
  let relation (e : Nat × Nat) (t : Nat × Nat × Nat) :=
    k*e.1=(t.1+1)*((t.2.1+1)*(t.2.1+1)) ∧ e.2=(t.1+1)*((t.2.2+1)*(t.2.2+1))
  have en (e : Nat × Nat) (h : e∈S) : ∃ t, relation e t := by
    obtain ⟨a,b,u,pa,pb,pu,A,M⟩ := square_pair_decomposition (Nat.mul_pos hk (pos e h).1) (pos e h).2 (sq e h)
    refine ⟨(a-1,b-1,u-1),?_⟩
    dsimp [relation]; rw [show a-1+1=a by omega,show b-1+1=b by omega,show u-1+1=u by omega]
    exact ⟨A,M⟩
  let code (e : Nat × Nat) := if h : e∈S then (en e h).choose else (0,0,0)
  have spec (e : Nat × Nat) (h : e∈S) : relation e (code e) := by
    dsimp only [code]; rw [dite_eq_left h]; exact (en e h).choose_spec
  have distinct : (S.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (R:=fun a b : Nat×Nat => a≠b) _ nd
    intro x y hx hy ne same
    have left := spec x hx; rw [same] at left
    have right := spec y hy
    exact ne (Prod.ext (Nat.eq_of_mul_eq_mul_left hk (left.1.trans right.1.symm)) (left.2.trans right.2.symm))
  have term (e : Nat × Nat) (h : e∈S) :
      ((e.1:Real)*(e.2:Real))^(-α)=(k:Real)^α*W (code e) := by
    have R := spec e h
    have a := congrArg (fun i : Nat => (i:Real)) R.1
    have d := congrArg (fun i : Nat => (i:Real)) R.2
    simp only [Semiring.natCast_mul,Semiring.natCast_succ] at a d
    have plus (i : Nat) : 0<(i:Real)+1 := by have := OrderedRing.natCast_nonneg (R:=Real) (a:=i); grind only
    exact square_weight_identity (castPos hk) (castPos (pos e h).1) (castPos (pos e h).2) (plus _) (plus _) (plus _) a d
  have budget := all (S.map code) distinct
  rw [listSum_congr_on term,listSum_scale,← listSum_map]
  exact OrderedRing.mul_le_mul_of_nonneg_left budget (Std.le_of_lt kp)

open Classical in
theorem exceptional_square_pair_pSeries {α : Real} (hα : 1/2<α) :
    ∃ C : Real, 0≤C ∧ ∀ L : List Nat, L.Nodup → (∀ n∈L, 0<n) →
      listSum (fun n => listSum (fun m => if (∃ t : Nat, n*m=t*t) ∨ (∃ t : Nat, 2*(n*m)=t*t)
        then ((n:Real)*(m:Real))^(-α) else 0) L) L ≤ C := by
  classical
  obtain ⟨A,A0,one⟩ := exceptional_budget_fixed hα 1 (by decide)
  obtain ⟨B,B0,two⟩ := exceptional_budget_fixed hα 2 (by decide)
  refine ⟨A+B,by grind only,?_⟩
  intro L nd pos
  let S := L.flatMap fun n => L.map fun m => (n,m)
  let W (e : Nat × Nat) := ((e.1:Real)*(e.2:Real))^(-α)
  let a (e : Nat × Nat) := ∃ t : Nat, e.1*e.2=t*t
  let b (e : Nat × Nat) := ∃ t : Nat, 2*(e.1*e.2)=t*t
  have order : S.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _; apply List.pairwise_map.mpr; exact nd.imp (fun ne e => ne (Prod.mk.inj e).2)
    · apply nd.imp; intro i j ne x hx y hy eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact ne (Prod.mk.inj eq).1
  have positive (e : Nat × Nat) (h : e∈S) : 0<e.1 ∧ 0<e.2 := by
    obtain ⟨n,hn,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
    exact ⟨pos n hn,pos m hm⟩
  have as := one (S.filter fun e=>decide (a e)) (order.filter _)
    (fun e h => positive e (List.mem_filter.mp h).1) (fun e h => by
      simpa only [Nat.one_mul] using (of_decide_eq_true (List.mem_filter.mp h).2 : a e))
  have bs := two (S.filter fun e=>decide (b e)) (order.filter _)
    (fun e h => positive e (List.mem_filter.mp h).1) (fun e h => by
      simpa only [Nat.mul_assoc] using (of_decide_eq_true (List.mem_filter.mp h).2 : b e))
  change listSum W _ ≤ A at as; change listSum W _ ≤ B at bs
  rw [listSum_filter] at as bs
  simp only [decide_eq_true_eq] at as bs
  have cmp (T : List (Nat×Nat)) (sub : T⊆S) :
      listSum (fun e => if a e ∨ b e then W e else 0) T ≤
        listSum (fun e => if a e then W e else 0) T + listSum (fun e => if b e then W e else 0) T := by
    induction T with
    | nil => change 0≤(0:Real)+0; grind only
    | cons e T ih =>
      have rest := ih (fun i hi=>sub (List.mem_cons_of_mem _ hi))
      have pp := positive e (sub (by simp : e∈e::T))
      have p0 {n : Nat} (h : 0<n) : 0<(n:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr h)
      have wpos : 0<W e := Real.rpow_pos (OrderedRing.mul_pos (p0 pp.1) (p0 pp.2)) _
      simp only [listSum]
      by_cases h : a e <;> by_cases g : b e <;> simp only [h,g,true_or,false_or,ite_true,ite_false] <;> grind only
  have result := cmp S (fun _ h => h)
  have upper := Std.le_trans result (show _ ≤ A+B by grind only)
  simpa only [S,a,b,W,listSum_flatMap,listSum_map] using upper

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem norm_sq_under_approximation {z w : Complex} {ε : Real} (he : 0<ε)
    (near : cNorm (w-z)<ε/(2*cNorm z+1)) : cNorm z^2≤cNorm w^2+ε := by
  have zn := cNorm_nonneg z
  have wn := cNorm_nonneg w
  by_cases bigger : cNorm z≤cNorm w
  · have l := OrderedRing.mul_le_mul_of_nonneg_left bigger zn
    have r := OrderedRing.mul_le_mul_of_nonneg_right bigger wn
    grind only
  have small := cNorm_add_le (-(w-z)) w
  rw [show -(w-z)+w=z by grind only,cNorm_neg] at small
  have dn : 0≤2*cNorm z := by grind only
  have bound := (scale_tolerance_choice dn he).2
  have gap : cNorm z-cNorm w≤ε/(2*cNorm z+1) := by grind only
  have l := OrderedRing.mul_le_mul_of_nonneg_right gap (show 0≤2*cNorm z by grind only)
  have r := OrderedRing.mul_le_mul_of_nonneg_left (show cNorm z+cNorm w≤2*cNorm z by grind only)
    (show 0≤cNorm z-cNorm w by grind only)
  grind only

/-- A uniform bound on the mean square of simultaneous truncNorm sums passes to
the limiting finite family, even when the rows have different convergence rates. -/
private theorem finite_mean_square_limit {I : Type} (V : List I)
    {f : I → Nat → Complex} {z : I → Complex} {B : Real}
    (sums : ∀ i, HasSum (f i) (z i))
    (bound : ∀ n : Nat, listSum (fun i => cNorm (listSum (f i) (List.range n))^2) V≤B) :
    listSum (fun i => cNorm (z i)^2) V≤B := by
  let truncNorm (i : I) (n : Nat) := cNorm (listSum (f i) (List.range n))^2
  have approach (i : I) (ε : Real) (hp : 0<ε) : ∃ N : Nat, ∀ n, N≤n → cNorm (z i)^2≤truncNorm i n+ε := by
    have nn : 0≤2*cNorm (z i) := by have := cNorm_nonneg (z i); grind only
    obtain ⟨K,close⟩ := sums i (ε/(2*cNorm (z i)+1)) (scale_tolerance_choice nn hp).1
    obtain ⟨N,cover⟩ := exists_range_cover K
    refine ⟨N,fun n hn => norm_sq_under_approximation hp (close (List.range n) List.nodup_range (fun _ x => ?_))⟩
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp (cover x)) hn)
  have all (U : List I) (ε : Real) (hp : 0<ε) : ∃ N : Nat, ∀ n, N≤n →
      listSum (fun i => cNorm (z i)^2) U≤listSum (fun i => truncNorm i n) U+ε := by
    induction U generalizing ε with
    | nil => exact ⟨0,fun _ _ => by change 0≤0+ε; grind only⟩
    | cons i U ih =>
      have ep : 0<ε/2 := by grind only
      obtain ⟨a,ha⟩ := approach i _ ep
      obtain ⟨b,hb⟩ := ih _ ep
      refine ⟨a+b,fun n h => ?_⟩
      have := ha n (by omega)
      have := hb n (by omega)
      simp only [listSum]; grind only
  by_cases h : listSum (fun i => cNorm (z i)^2) V≤B
  · exact h
  let e := (listSum (fun i => cNorm (z i)^2) V-B)/2
  have ep : 0<e := by dsimp [e]; grind only
  obtain ⟨N,small⟩ := all V e ep
  have xp := small N (Nat.le_refl _)
  have b := bound N
  dsimp only [e,truncNorm] at xp
  grind only

/-- Uniform finite Gaussian/Jacobi estimates control the full theta mean square. -/
private theorem theta_mean_square_limit (j : Fin 2) (X : Nat) {t B : Real} (ht : 0<t)
    (c : Nat → Complex) (hc : ∀ n, cNorm (c n)≤1)
    (finite : ∀ L : List Nat, L.Nodup → (∀ n∈L, 0<n) →
      listSum (fun i : Nat => cNorm (listSum (fun n => (c n*ofReal (gaussianMonomial j ((n:Real)*t)))*
        (jacobiSym (-((i+1:Nat):Int)) n:Complex)) L)^2) (List.range X)≤B) :
    listSum (fun i : Nat => cNorm (gaussianTheta j (fun n => c n*(jacobiSym (-((i+1:Nat):Int)) n:Complex)) t)^2)
      (List.range X)≤B := by
  let J (i n : Nat) := (jacobiSym (-((i+1:Nat):Int)) n:Complex)
  let w (n : Nat) := ofReal (gaussianMonomial j ((n:Real)*t))
  let F (i n : Nat) := (c (n+1)*w (n+1))*J i (n+1)
  let z (i : Nat) := gaussianTheta j (fun n => c n*J i n) t
  have cj (i n : Nat) : cNorm (c n*J i n)≤1 := by
    have h : cNorm (J i n)≤1 := by
      change cNorm (ofReal (jacobiSym (-((i+1 : Nat):Int)) n : Real))≤1
      rw [cNorm_ofReal]; exact abs_jacobiSym_le_one _ _
    rw [cNorm_mul]
    have := OrderedRing.mul_le_mul_of_nonneg_right (hc n) (cNorm_nonneg (J i n))
    grind only
  have sums (i : Nat) : HasSum (F i) (z i) := by
    have g := (summable_and_norm_gaussianTheta_le j (cj i) ht).1
    have h := hasSum_tsum_of_summable g
    have eq (n : Nat) : (c (n+1)*J i (n+1))*w (n+1)=F i n := by dsimp only [F]; grind only
    change HasSum (fun n => (c (n+1)*J i (n+1))*w (n+1)) (z i) at h
    rwa [funext eq] at h
  apply finite_mean_square_limit (List.range X) sums
  intro n
  let L := (List.range n).map Nat.succ
  have nd : L.Nodup := List.Pairwise.map _ (fun _ _ h eq => h (Nat.succ.inj eq)) List.nodup_range
  have pos : ∀ k∈L, 0<k := by intro k hk; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk; omega
  have b := finite L nd pos
  change listSum (fun i : Nat => cNorm (listSum (fun k => (c k*w k)*J i k) ((List.range n).map Nat.succ))^2) (List.range X)≤B at b
  simpa only [listSum_map] using b

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- Jutila's quadratic Gaussian theta second moment over negative Jacobi numerators. -/
theorem sum_sq_gaussianTheta_jacobiSym_le (j : Fin 2) {η : Real} (hη : 0<η) :
    ∃ C : Real, ∀ T : Real, 0<T → ∀ t : Real, T⁻¹≤t → ∀ X : Nat, (X:Real)≤T^2 →
      ∀ c : Nat → Complex, (∀ n, cNorm (c n)≤1) →
      listSum (fun i : Nat => cNorm (gaussianTheta j
        (fun n => c n*(jacobiSym (-((i+1:Nat):Int)) n:Complex)) t)^2) (List.range X)≤
        C*(T^2*t^(-1-2*η)) := by
  classical
  let p := (1:Real)/2+η
  let q := (3:Real)/2+η
  let r := 1+η/2
  obtain ⟨A,ap,low⟩ := gaussianMonomial_rpow_bound j (p:=p) (by dsimp [p]; grind only)
  obtain ⟨B,bp,high⟩ := gaussianMonomial_rpow_bound j (p:=q) (by dsimp [q]; grind only)
  obtain ⟨S,_,sb⟩ := exceptional_square_pair_pSeries (α:=p) (by dsimp [p]; grind only)
  obtain ⟨D,_,db⟩ := positive_double_pSeries (q:=r) (by dsimp [r]; grind only)
  let H := B^2*(2*(1+(η/2)⁻¹))
  refine ⟨A^2*S+H*D,fun T tp t inv X xb c cb => ?_⟩
  have tpos := Preorder.lt_of_lt_of_le (Field.IsOrdered.inv_pos_iff.mpr tp) inv
  have Hn : 0≤H := by
    have h := Field.IsOrdered.inv_pos_iff.mpr (show (0:Real)<η/2 by grind only)
    exact OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=B)) (by grind only)
  let P := T^2*t^(-1-2*η)
  have Pn : 0≤P := Preorder.le_of_lt (OrderedRing.mul_pos (Real.pow_pos_of_pos tp 2) (Real.rpow_pos tpos _))
  let f (n : Nat) := c n*ofReal (gaussianMonomial j ((n:Real)*t))
  have weight (n : Nat) : cNorm (f n)≤cNorm (ofReal (gaussianMonomial j ((n:Real)*t))) := by
    dsimp only [f]; rw [cNorm_mul]
    have := OrderedRing.mul_le_mul_of_nonneg_right (cb n) (cNorm_nonneg (ofReal (gaussianMonomial j ((n:Real)*t))))
    grind only
  have nt (n : Nat) (hn : 0<n) : 0<(n:Real)*t := OrderedRing.mul_pos
    ((Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hn)) tpos
  let a (n m : Nat) := if (∃ b : Nat, n*m=b*b) ∨ (∃ b : Nat, 2*(n*m)=b*b) then
    ((n:Real)*(m:Real))^(-p) else 0
  let b (n m : Nat) := ((n*m:Nat):Real)^(-r)
  apply theta_mean_square_limit j X tpos c cb
  intro L nd pos
  have pair (n m : Nat) (hn : 0<n) (hm : 0<m) : cNorm (f n)*cNorm (f m)*jacobiCorrelationBound X (n*m)≤
      P*(A^2*a n m+H*b n m) := by
    have h := gaussian_pair_correlation_bound tp tpos hη inv xb ap bp
      (fun k hk => IsPreorder.le_trans _ _ _ (weight k) (low _ (nt k hk)))
      (fun k hk => IsPreorder.le_trans _ _ _ (weight k) (high _ (nt k hk))) hm hn
    simpa only [a,b,H,P,p,r,Semiring.natCast_mul] using h
  have M := finite_jacobi_second_moment_le X L pos f
  have step := listSum_mono L (fun n hn => listSum_mono L (fun m hm => pair n m (pos n hn) (pos m hm)))
  have sa := OrderedRing.mul_le_mul_of_nonneg_left (sb L nd pos) (OrderedRing.sq_nonneg (a:=A))
  have sd := OrderedRing.mul_le_mul_of_nonneg_left (db L nd pos) Hn
  change A^2*listSum (fun n => listSum (a n) L) L≤A^2*S at sa
  change H*listSum (fun n => listSum (b n) L) L≤H*D at sd
  have total : listSum (fun n => listSum (fun m => P*(A^2*a n m+H*b n m)) L) L =
      P*(A^2*listSum (fun n => listSum (a n) L) L+H*listSum (fun n => listSum (b n) L) L) := by
    simp only [listSum_scale,listSum_add]
  rw [total] at step
  have mult := OrderedRing.mul_le_mul_of_nonneg_left
    (show A^2*listSum (fun n => listSum (a n) L) L+H*listSum (fun n => listSum (b n) L) L≤A^2*S+H*D by grind only) Pn
  exact IsPreorder.le_trans _ _ _ M (IsPreorder.le_trans _ _ _ step (IsPreorder.le_trans _ _ _ mult (by dsimp only [P]; grind only)))

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem sq_listSum_le_length (f : Nat → Real) (L : List Nat) :
    (listSum f L)^2≤(L.length:Real)*listSum (fun i => (f i)^2) L := by
  let S := listSum f L
  let Q := listSum (fun i => (f i)^2) L
  let X := (L.length:Real)
  have inner (i : Nat) : 2*f i*S≤X*(f i)^2+Q := by
    have p := listSum_mono L (fun j _ =>
      show (2*f i)*f j≤(f i)^2+(f j)^2 by have := OrderedRing.sq_nonneg (a:=f i-f j); grind only)
    simpa only [listSum_scale,listSum_add,listSum_const] using p
  have outer := listSum_mono L (fun i _ =>
    show (2*S)*f i≤X*(f i)^2+Q by have h := inner i; grind only)
  simp only [listSum_scale,listSum_add,listSum_const] at outer
  change 2*S*S≤X*Q+X*Q at outer
  change S^2≤X*Q
  grind only

private theorem theta_sum_l1_of_l2 {x : Nat → Real} {C T t η : Real} {X : Nat}
    (nn : ∀ i, 0≤x i) (Cn : 0≤C) (tp : 0<t) (xb : (X:Real)≤T^2)
    (mom : listSum (fun i => (x i)^2) (List.range X)≤C*(T^2*t^(-1-2*η))) :
    listSum x (List.range X)≤Real.sqrt C*T^2*t^(-((1:Real)/2)-η) := by
  let S := listSum x (List.range X)
  let Q := listSum (fun i => (x i)^2) (List.range X)
  let H := Real.sqrt C*T^2*t^(-((1:Real)/2)-η)
  have sq := sq_listSum_le_length x (List.range X)
  rw [List.length_range] at sq
  have Qn : 0≤Q := by
    have h := listSum_mono (f:=fun _ : Nat => (0:Real)) (g:=fun i => (x i)^2) (List.range X) (fun i _ => OrderedRing.sq_nonneg (a:=x i))
    rwa [listSum_zero] at h
  have Sn : 0≤S := by
    have h := listSum_mono (f:=fun _ : Nat => (0:Real)) (g:=x) (List.range X) (fun i _ => nn i)
    rwa [listSum_zero] at h
  have s₁ := OrderedRing.mul_le_mul_of_nonneg_right xb Qn
  have s₂ := OrderedRing.mul_le_mul_of_nonneg_left mom (OrderedRing.sq_nonneg (a:=T))
  have rpos := Real.sqrt_nonneg C
  have Hn : 0≤H := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg rpos (OrderedRing.sq_nonneg (a:=T)))
    (Preorder.le_of_lt (Real.rpow_pos tp _))
  have Hsq : H*H=T^2*(C*(T^2*t^(-1-2*η))) := by
    have p : t^(-((1:Real)/2)-η)*t^(-((1:Real)/2)-η)=t^(-1-2*η) := by
      rw [←Real.rpow_add tp]; congr 1; grind only
    calc
      H*H = T^2*((Real.sqrt C*Real.sqrt C)*(T^2*(t^(-((1:Real)/2)-η)*t^(-((1:Real)/2)-η)))) := by dsimp [H]; grind only
      _ = _ := by rw [Real.sqrt_sq Cn,p]
  change S^2≤(X:Real)*Q at sq
  change T^2*Q≤_ at s₂
  by_cases h : S≤H
  · exact h
  have a := OrderedRing.mul_pos (show 0<S-H by grind only) (show 0<S+H by grind only)
  grind only

private theorem real_exp_change_weight {T η : Real} (hp : 0<T) (v : Real) :
    Real.exp (Real.log T⁻¹+v)^(-η)=T^η*Real.exp (-(η*v)) := by
  have inv : Real.log T⁻¹= -Real.log T := by
    rw [←Real.exp_log hp,←Real.exp_neg,Real.log_exp,Real.log_exp]
  rw [Real.rpow_of_pos (Real.exp_pos _),Real.log_exp,inv,
    show -η*(-Real.log T+v)=η*Real.log T+ -(η*v) by grind only,Real.exp_add,←Real.rpow_of_pos hp]

private theorem tail_weight {t η : Real} (tp : 0<t) :
    (t/Real.sqrt t)*t^(-((1:Real)/2)-η)=t^(-η) := by
  have sq := Real.sqrt_sq (Preorder.le_of_lt tp)
  have sp : 0<Real.sqrt t := by
    have := Real.sqrt_nonneg t
    by_cases h : 0<Real.sqrt t
    · exact h
    have e : Real.sqrt t=0 := by grind only
    rw [e] at sq; grind only
  have cancel : t/Real.sqrt t=Real.sqrt t := by
    rw [Field.div_eq_mul_inv]
    calc
      _ = (Real.sqrt t*Real.sqrt t)*(Real.sqrt t)⁻¹ := congrArg (fun a => a*(Real.sqrt t)⁻¹) sq.symm
      _ = _ := by rw [Semiring.mul_assoc,Field.mul_inv_cancel (Preorder.ne_of_gt sp),Semiring.mul_one]
  rw [cancel]
  have half : Real.sqrt t=t^((1:Real)/2) := by
    exact positive_half_power tp
  rw [half,←Real.rpow_add tp]; congr 1; grind only

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private law ioi_listSum {f : Nat → Real → Complex} {z : Nat → Complex} (L : List Nat)
    (h : ∀ i, HasIntegralIoi (f i) (z i)) :
    HasIntegralIoi (fun t => listSum (fun i => f i t) L) (listSum z L)

private theorem norm_listSum_le_sum {I : Type} (f : I → Complex) (L : List I) :
    cNorm (listSum f L)≤listSum (fun i => cNorm (f i)) L := by
  induction L with
  | nil => rw [listSum,cNorm_zero]; exact IsPreorder.le_refl _
  | cons i L ih =>
    have := cNorm_add_le (f i) (listSum f L)
    simp only [listSum]; grind only

/-- The integral form of the quadratic-twist theta mean value, uniform in the lower cutoff. -/
theorem sum_thetaTailIntegral_le (j : Fin 2) {η : Real} (ep : 0<η) :
    ∃ C : Real, ∀ T : Real, 0<T → ∀ X : Nat, (X:Real)≤T^2 → ∀ c : Nat → Complex,
      (∀ n, cNorm (c n)≤1) → listSum (fun i : Nat => thetaTailIntegral j
        (fun n => c n*(jacobiSym (-((i+1:Nat):Int)) n:Complex)) T⁻¹) (List.range X)≤C*T^(2+η) := by
  classical
  obtain ⟨C,mean⟩ := sum_sq_gaussianTheta_jacobiSym_le j ep
  let A := Real.abs C
  have ap : 0≤A := Real.abs_nonneg C
  have ca : C≤A := by
    by_cases h : 0≤C
    · dsimp [A]; rw [Real.abs_of_nonneg h]; exact IsPreorder.le_refl _
    · grind only
  refine ⟨Real.sqrt A*η⁻¹,fun T tp X xb c cb => ?_⟩
  let r := T⁻¹
  have rp : 0<r := Field.IsOrdered.inv_pos_iff.mpr tp
  let θ (i : Nat) (t : Real) := gaussianTheta j (fun n => c n*(jacobiSym (-((i+1:Nat):Int)) n:Complex)) t
  let K (i : Nat) (t : Real) := ofReal (cNorm (θ i t)/Real.sqrt t)
  let J (i : Nat) := intIoi (fun x => K i (r+x))
  let t (v : Real) := Real.exp (Real.log r+v)
  let F (i : Nat) (v : Real) := if IntegrableIoi (fun x => K i (r+x)) then ofReal (t v)*K i (t v) else 0
  have fi (i : Nat) : HasIntegralIoi (F i) (J i) := by
    by_cases h : IntegrableIoi (fun x => K i (r+x))
    · obtain ⟨z,hz⟩ := h
      have h' : HasIntegralIoi (fun x => K i (Real.exp (Real.log r)+x)) z := by rwa [Real.exp_log rp]
      have e := h'.comp_exp_from (f:=K i) (Real.log r)
      simpa only [F,J,ite_eq_left (show IntegrableIoi (fun x => K i (r+x)) from ⟨z,hz⟩),hz.intIoi_eq,t] using e
    · simpa only [F,ite_eq_right h,J,intIoi,dite_eq_right h] using hasIntegralIoi_zero
  let V := List.range X
  let D := Real.sqrt A*T^2*T^η
  have major : HasIntegralIoi (fun v => ofReal (D*Real.exp (-(η*v)))) (ofReal (D*η⁻¹)) := by
    simpa only [ofReal_mul] using (hasIntegralIoi_real_exp_neg_mul ep).mul_left (ofReal D)
  have point (v : Real) (vp : 0<v) : cNorm (listSum (fun i => F i v) V)≤D*Real.exp (-(η*v)) := by
    have tv : 0<t v := Real.exp_pos _
    have iv : r≤t v := by
      have h := Real.exp_mono (show Real.log r≤Real.log r+v by grind only)
      rwa [Real.exp_log rp] at h
    have sn := Real.sqrt_nonneg (t v)
    have sqrtp : 0<Real.sqrt (t v) := by
      have h := Real.sqrt_sq (Preorder.le_of_lt tv)
      by_cases s : 0<Real.sqrt (t v)
      · exact s
      have zero : Real.sqrt (t v)=0 := by grind only
      rw [zero] at h; grind only
    have coeff : 0≤t v/Real.sqrt (t v) := by
      rw [Field.div_eq_mul_inv]; exact Preorder.le_of_lt (OrderedRing.mul_pos tv (Field.IsOrdered.inv_pos_iff.mpr sqrtp))
    have term (i : Nat) : cNorm (F i v)≤(t v/Real.sqrt (t v))*cNorm (θ i (t v)) := by
      have kpos := OrderedRing.mul_nonneg (cNorm_nonneg (θ i (t v))) (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr sqrtp))
      dsimp only [F]
      by_cases h : IntegrableIoi (fun x => K i (r+x))
      · rw [ite_eq_left h,cNorm_mul,cNorm_ofReal_nonneg (Preorder.le_of_lt tv)]
        dsimp only [K]; rw [Field.div_eq_mul_inv,cNorm_ofReal_nonneg kpos,Field.div_eq_mul_inv]; grind only
      · rw [ite_eq_right h,cNorm_zero]; exact OrderedRing.mul_nonneg coeff (cNorm_nonneg _)
    have l := listSum_mono V (fun i _ => term i)
    rw [listSum_scale] at l
    have m := mean T tp (t v) iv X xb c cb
    have amplify := OrderedRing.mul_le_mul_of_nonneg_right ca (OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=T))
      (Preorder.le_of_lt (Real.rpow_pos tv (-1-2*η))))
    have linear := theta_sum_l1_of_l2 (x:=fun i => cNorm (θ i (t v))) (fun i => cNorm_nonneg _) ap tv xb
      (IsPreorder.le_trans _ _ _ m amplify)
    have scaled := OrderedRing.mul_le_mul_of_nonneg_left linear coeff
    have bound : (t v/Real.sqrt (t v))*(Real.sqrt A*T^2*(t v)^(-((1:Real)/2)-η))=D*Real.exp (-(η*v)) := by
      calc
        _ = Real.sqrt A*T^2*((t v/Real.sqrt (t v))*(t v)^(-((1:Real)/2)-η)) := by grind only
        _ = _ := by rw [tail_weight tv]; dsimp only [D,t,r]; rw [real_exp_change_weight tp]; grind only
    rw [bound] at scaled
    exact IsPreorder.le_trans _ _ _ (norm_listSum_le_sum _ V) (IsPreorder.le_trans _ _ _ l scaled)
  have integral := (ioi_listSum V fi).norm_le_of_bound major point
  have floor := (coordinates_le_cNorm (listSum J V)).1.2
  have eq : (listSum J V).re=listSum (fun i => (J i).re) V :=
    (listSum_hom Complex.re rfl (fun _ _ => rfl) J V).symm
  change _ ≤ D*η⁻¹ at integral
  rw [eq] at floor
  have power : T^(2+η)=T^2*T^η := by rw [Real.rpow_add tp,←Real.rpow_natCast tp 2]; rfl
  change listSum (fun i => (J i).re) V≤Real.sqrt A*η⁻¹*T^(2+η)
  rw [power]; dsimp only [D] at integral; grind only

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

theorem MeromorphicAt.add {f g : Complex → Complex} {z : Complex}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) : MeromorphicAt (fun w => f w+g w) z := by
  obtain ⟨n,u,ua,r,rp,R⟩ := hf
  obtain ⟨m,v,va,s,sp,S⟩ := hg
  obtain ⟨t,tp,tr,ts⟩ := common_radius rp sp
  refine ⟨n+m,_,((analyticAt_centeredPow z m).mul ua).add ((analyticAt_centeredPow z n).mul va),
    t,tp,fun w ne hw => ?_⟩
  change (w-z)^(n+m)*(f w+g w)=(w-z)^m*u w+(w-z)^n*v w
  rw [←R w ne (by grind only),←S w ne (by grind only),Semiring.pow_add]
  grind only

theorem MeromorphicAt.mul {f g : Complex → Complex} {z : Complex}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) : MeromorphicAt (fun w => f w*g w) z := by
  obtain ⟨n,u,ua,r,rp,R⟩ := hf
  obtain ⟨m,v,va,s,sp,S⟩ := hg
  obtain ⟨t,tp,tr,ts⟩ := common_radius rp sp
  refine ⟨n+m,_,ua.mul va,t,tp,fun w ne hw => ?_⟩
  change (w-z)^(n+m)*(f w*g w)=u w*v w
  rw [←R w ne (by grind only),←S w ne (by grind only),Semiring.pow_add]
  grind only

private theorem meromorphic_inv_linear (z p : Complex) : MeromorphicAt (fun w => (w-p)⁻¹) z := by
  by_cases eq : z=p
  · subst z
    refine ⟨1,fun _ => 1,analyticAt_const 1 p,1,by grind only,fun w ne _ => ?_⟩
    rw [Semiring.pow_one,Field.mul_inv_cancel (show w-p≠0 by grind only)]
  · exact (show AnalyticAt (fun w => w-p) z from (analyticAt_id z).add (analyticAt_const (-p) z)).inv
      (show z-p≠0 by grind only) |>.meromorphicAt

private law meromorphic_listSum {I : Type} {f : I → Complex → Complex} {z : Complex}
    (U : List I) (hf : ∀ i, MeromorphicAt (f i) z) : MeromorphicAt (fun w => listSum (fun i => f i w) U) z

/-- Meromorphicity of the explicitly normalized prime transform follows
pointwise from that of each of the logarithmic derivatives. -/
private theorem primeError_meromorphic_of_analytic {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d) {ρ : Complex}
    (hχ : ∀ χ : DirichletChar M, AnalyticAt (entireL χ) ρ)
    (ht : ∀ χ : DirichletChar M, AnalyticAt (entireL (quadTwist χ d hd)) ρ) :
    MeromorphicAt (fun w => (logDerivMean d M w/w-ofReal (logDerivMean d M 1).re)/(w-1)) ρ := by
  obtain ⟨U,nd,full⟩ := DirichletChar.exists_enumeration hm
  let D (χ : DirichletChar M) (w : Complex) := logDeriv (twistedEntireL χ d) w-logDeriv (entireL χ) w
  have md (χ : DirichletChar M) : MeromorphicAt (D χ) ρ := by
    dsimp only [D]; rw [twistedEntireL_eq χ d hd]
    exact (ht χ).meromorphic_logDeriv.add (hχ χ).meromorphic_logDeriv.neg
  have sum := (meromorphic_listSum U md).add (analyticAt_const (-1) ρ).meromorphicAt
  have avg := sum.mul (analyticAt_const ((totient M:Complex)⁻¹) ρ).meromorphicAt
  have idinv : MeromorphicAt (fun w : Complex => w⁻¹) ρ := by
    simpa only [show ∀ w : Complex, w-0=w from fun _ => by grind only] using meromorphic_inv_linear ρ 0
  have num := (avg.mul idinv).add (analyticAt_const (-(ofReal (logDerivMean d M 1).re)) ρ).meromorphicAt
  have mer := num.mul (meromorphic_inv_linear ρ 1)
  have eq (w : Complex) : tsum (fun χ => D χ w)=listSum (fun χ => D χ w) U :=
    (DirichletChar.hasSum_enum nd full _).tsum_eq
  simp only [logDerivMean,Field.div_eq_mul_inv]
  change MeromorphicAt (fun w => ((tsum (fun χ => D χ w)-1)*(totient M:Complex)⁻¹*w⁻¹-ofReal (logDerivMean d M 1).re)*(w-1)⁻¹) ρ
  simp only [eq]
  exact mer

/-- The prime-error transform is meromorphic throughout the open positive half-plane. -/
theorem primeError_transform_meromorphic_of_pos_re {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d) :
    MeromorphicOn (fun w => (logDerivMean d M w/w-ofReal (logDerivMean d M 1).re)/(w-1)) (fun w => 0<w.re) :=
  fun _ rp => primeError_meromorphic_of_analytic hm hd (fun χ => analyticAt_entireL_of_pos_re hm χ rp)
    (fun χ => analyticAt_entireL_of_pos_re (Nat.mul_pos hm (by have := hd.1; omega)) (quadTwist χ d hd) rp)

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

theorem PuncturedLimit.mul_left {f : Complex → Complex} {z x : Complex}
    (h : PuncturedLimit f z x) (c : Complex) : PuncturedLimit (fun w => c*f w) z (c*x) := by
  intro ε ep
  have ⟨p,b⟩ := scale_tolerance_choice (cNorm_nonneg c) ep
  obtain ⟨r,rp,near⟩ := h _ p
  refine ⟨r,rp,fun w ne small => ?_⟩
  have n := near w ne small
  have mul := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt n) (cNorm_nonneg c)
  change cNorm (c*f w-c*x)<ε
  rw [show c*f w-c*x=c*(f w-x) by grind only,cNorm_mul]
  grind only

theorem PuncturedLimit.analytic_mul {f g : Complex → Complex} {z l : Complex}
    (hf : PuncturedLimit f z l) (hg : AnalyticAt g z) :
    PuncturedLimit (fun w => g w*f w) z (g z*l) := by
  have sub := hg.add (analyticAt_const (-(g z)) z)
  change AnalyticAt (fun w => g w-g z) z at sub
  have h := (hf.analytic_zero_mul sub (by grind only)).add (hf.mul_left (g z))
  rw [AddCommMonoid.zero_add] at h
  exact h.congr ⟨1,by grind only,fun _ _ _ => by dsimp only; grind only⟩

private law punctured_listSum {I : Type} {f : I → Complex → Complex} {v : I → Complex}
    {z : Complex} (h : ∀ i, PuncturedLimit (f i) z (v i)) (L : List I) :
    PuncturedLimit (fun w => listSum (fun i => f i w) L) z (listSum v L)

/-- The residue of the prime-error Laplace continuation at any positive
point different from one is the explicit difference of the untwisted and
quadratically twisted zero orders, averaged over every character. -/
theorem primeError_transform_residue {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    {ρ : Complex} (rp : 0<ρ.re) (ne : ρ≠1) :
    PuncturedLimit (fun w => (w-ρ)*((logDerivMean d M w/w-ofReal (logDerivMean d M 1).re)/(w-1))) ρ
      (tsum (fun χ : DirichletChar M => (analyticOrderNatAt (entireL χ) ρ : Complex)-
        (analyticOrderNatAt (entireL (quadTwist χ d hd)) ρ : Complex))/(totient M:Complex)/(ρ*(1-ρ))) := by
  obtain ⟨U,nd,full⟩ := DirichletChar.exists_enumeration hm
  let tw (χ : DirichletChar M) := quadTwist χ d hd
  let a (χ : DirichletChar M) := (analyticOrderNatAt (entireL χ) ρ:Complex)
  let b (χ : DirichletChar M) := (analyticOrderNatAt (entireL (tw χ)) ρ:Complex)
  let D (χ : DirichletChar M) (w : Complex) := logDeriv (twistedEntireL χ d) w-logDeriv (entireL χ) w
  let φ := (totient M:Complex)
  let κ := ofReal (logDerivMean d M 1).re
  let G (w : Complex) := φ⁻¹*w⁻¹*(w-1)⁻¹
  have r0 : ρ≠0 := by intro bad; subst ρ; change 0<(0:Real) at rp; grind only
  have ida := (analyticAt_id ρ).inv r0
  have linear := (analyticAt_id ρ).add (analyticAt_const (-1) ρ)
  change AnalyticAt (fun w => w-1) ρ at linear
  have inv := linear.inv (show ρ-1≠0 by grind only)
  have an : AnalyticAt G ρ := (ida.mul_left φ⁻¹).mul inv
  have residue (χ : DirichletChar M) :
      PuncturedLimit (fun w => (w-ρ)*D χ w) ρ (b χ-a χ) := by
    have l : PuncturedLimit (fun w => (w-ρ)*logDeriv (entireL (tw χ)) w) ρ (b χ) :=
      (analyticAt_entireL_of_pos_re (Nat.mul_pos hm (by have := hd.1; omega)) _ rp).tendsto_sub_mul_logDeriv
    have r : PuncturedLimit (fun w => (w-ρ)*logDeriv (entireL χ) w) ρ (a χ) :=
      (analyticAt_entireL_of_pos_re hm _ rp).tendsto_sub_mul_logDeriv
    apply (l.add r.neg).congr
    exact ⟨1,by grind only,fun w _ _ => by dsimp only [D,tw]; rw [twistedEntireL_eq χ d hd]; grind only⟩
  have main := (punctured_listSum residue U).analytic_mul an
  have center := (analyticAt_id ρ).add (analyticAt_const (-ρ) ρ)
  change AnalyticAt (fun w => w-ρ) ρ at center
  have correction := (an.mul_left (-1)).add (inv.mul_left (-κ))
  have rem := (center.mul correction).puncturedLimit
  change PuncturedLimit (fun w => (w-ρ)*((-1)*G w+(-κ)*(w-1)⁻¹)) ρ ((ρ-ρ)*_) at rem
  rw [show ρ-ρ=0 by grind only,Semiring.zero_mul] at rem
  have combine := main.add rem
  rw [Semiring.add_zero] at combine
  have char (w : Complex) : logDerivMean d M w=(listSum (fun χ => D χ w) U-1)/φ :=
    congrArg (fun v : Complex => (v-1)/φ) (DirichletChar.hasSum_enum nd full _).tsum_eq
  have coeff : tsum (fun χ => a χ-b χ)= -listSum (fun χ => b χ-a χ) U := by
    rw [(DirichletChar.hasSum_enum nd full _).tsum_eq]
    calc
      _ = listSum (fun χ => (-1)*(b χ-a χ)) U := listSum_congr_on (fun _ _ => by grind only)
      _ = _ := by rw [listSum_scale]; grind only
  change PuncturedLimit _ ρ (tsum (fun χ => a χ-b χ)/φ/(ρ*(1-ρ)))
  rw [coeff,show 1-ρ= -(ρ-1) by grind only]
  have val (v : Complex) : (-v)/φ/(ρ* -(ρ-1))=G ρ*v := by
    dsimp only [G]; simp only [Field.div_eq_mul_inv,Field.inv_mul,Field.inv_neg]; grind only
  rw [val]
  apply combine.congr
  refine ⟨1,by grind only,fun w _ _ => ?_⟩
  dsimp only
  rw [listSum_scale,char]
  dsimp only [G,κ]
  simp only [Field.div_eq_mul_inv]; grind only

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem dirichletSeries_real (a : Nat → Real) (σ : Real) :
    ∃ D : Real, dirichletSeries (fun n => ofReal (a n)) (ofReal σ)=ofReal D := by
  classical
  let F := dirichletTerm (fun n => ofReal (a n)) (ofReal σ)
  let v (n : Nat) := a (n+1)*Real.exp (-σ*Real.log ((n+1:Nat):Real))
  have real (n : Nat) : F n=ofReal (v n) := by
    dsimp only [F,v,dirichletTerm,cpow]
    rw [show -ofReal σ*ofReal (Real.log ((n+1:Nat):Real))=ofReal (-σ*Real.log ((n+1:Nat):Real)) by ton_prove,
      exp_ofReal,ofReal_mul]
  change ∃ D : Real, tsum F=ofReal D
  by_cases h : Summable F
  · have s := hasSum_tsum_of_summable h
    have c := s.conj
    have eq (i : Nat) : conj (F i)=F i := by rw [real]; apply Complex.ext rfl; change -(0:Real)=0; grind only
    change HasSum (fun i => conj (F i)) (conj (tsum F)) at c
    rw [funext eq] at c
    have e := congrArg Complex.im (s.unique c)
    change (tsum F).im= -(tsum F).im at e
    exact ⟨(tsum F).re,Complex.ext rfl (by change (tsum F).im=0; grind only)⟩
  · refine ⟨0,?_⟩; unfold tsum; rw [dite_eq_right h]; rfl

/-- The actual prime-error transform and its Dirichlet-series evaluation
force the logarithmic-derivative average to be real on the positive real ray. -/
theorem logDerivMean_real_of_one_lt {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d) (odd : 2<d)
    (cop : M.Coprime d) {x : Real} (xp : 1<x) :
    ofReal (logDerivMean d M (ofReal x)).re=logDerivMean d M (ofReal x) := by
  let s := ofReal x
  let κ := (logDerivMean d M 1).re
  let L := logDerivMean d M s
  let φ := (totient M:Real)
  let u := x-1
  obtain ⟨D,dval⟩ := dirichletSeries_real (lambdaClass d M) x
  have I := hasIntegralIoi_primeError (s:=s) d M xp
  have J := hasIntegralIoi_primeError_logDerivMean (s:=s) hm hd odd cop xp
  have eq := I.unique J
  let R := D/(x*u)-φ⁻¹/u^2-κ/u
  have su : s-1=ofReal u := by dsimp [s,u]; ton_prove
  change dirichletSeries (fun n => ofReal (lambdaClass d M n)) s/(s*(s-1))-ofReal φ⁻¹/(s-1)^2-ofReal κ/(s-1)=
    (L/s-ofReal κ)/(s-1) at eq
  rw [dval,su] at eq
  change ofReal D/(ofReal x*ofReal u)-ofReal φ⁻¹/(ofReal u)^2-ofReal κ/ofReal u= (L/s-ofReal κ)/ofReal u at eq
  rw [←ofReal_mul,←ofReal_pow,←ofReal_div,←ofReal_div,←ofReal_div,←ofReal_sub,←ofReal_sub] at eq
  change ofReal R=(L/s-ofReal κ)/ofReal u at eq
  have sn : s≠0 := by intro e; have := congrArg Complex.re e; change x=0 at this; grind only
  have un : ofReal u≠0 := by intro e; have := congrArg Complex.re e; change u=0 at this; dsimp [u] at this; grind only
  have A := congrArg (fun y => y*ofReal u) eq
  change ofReal R*ofReal u=(L/s-ofReal κ)/ofReal u*ofReal u at A
  rw [Field.div_mul_cancel un] at A
  have B := congrArg (fun z => (z+ofReal κ)*s) A
  change (ofReal R*ofReal u+ofReal κ)*s=(L/s-ofReal κ+ofReal κ)*s at B
  rw [show L/s-ofReal κ+ofReal κ=L/s by grind only,Field.div_mul_cancel sn] at B
  change (ofReal R*ofReal u+ofReal κ)*ofReal x=L at B
  rw [←ofReal_mul,←ofReal_add,←ofReal_mul] at B
  change ofReal L.re=L
  rw [←B]; rfl

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private law analytic_listSum {I : Type} (L : List I) {F : I → Complex → Complex} {z : Complex}
    (h : ∀ i, AnalyticAt (F i) z) : AnalyticAt (fun w => listSum (fun i => F i w) L) z

/-- The logarithmic-derivative average is analytic through the boundary line Re(s)=1. -/
theorem analyticAt_logDerivMean {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    {z : Complex} (hz : 1≤z.re) : AnalyticAt (logDerivMean d M) z := by
  obtain ⟨L,nd,full⟩ := DirichletChar.exists_enumeration hm
  have l {N : Nat} (hn : 0<N) (χ : DirichletChar N) : AnalyticAt (logDeriv (entireL χ)) z := by
    have A := analyticAt_entireL_of_pos_re hn χ (show 0<z.re by grind only)
    change AnalyticAt (fun w => deriv (entireL χ) w/entireL χ w) z
    simpa only [Field.div_eq_mul_inv] using A.analytic_deriv.mul (A.inv (entireL_ne_zero hn χ hz))
  let D (χ : DirichletChar M) (w : Complex) := logDeriv (twistedEntireL χ d) w-logDeriv (entireL χ) w
  have h (χ : DirichletChar M) : AnalyticAt (D χ) z := by
    dsimp only [D]; rw [twistedEntireL_eq χ d hd]
    simpa only [Ring.neg_mul,Semiring.one_mul,Ring.sub_eq_add_neg] using
      (l (Nat.mul_pos hm (by have := hd.1; omega)) (quadTwist χ d hd)).add ((l hm χ).mul_left (-1))
  have avg := ((analytic_listSum L h).add (analyticAt_const (-1) z)).mul (analyticAt_const ((totient M:Complex)⁻¹) z)
  have eq (w : Complex) : (listSum (fun χ => D χ w) L-1)*(totient M:Complex)⁻¹=logDerivMean d M w := by
    rw [logDerivMean,(DirichletChar.hasSum_enum nd full (fun χ => D χ w)).tsum_eq,Field.div_eq_mul_inv]
  exact avg.congrNear (R:=1) (by grind only) (fun w _ => eq w)

/-- Reality extends to one by continuity from Re(s)>1, fixing the
normalization of the finite part in the prime error. -/
theorem logDerivMean_real_one {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    (odd : 2<d) (cop : M.Coprime d) : ofReal (logDerivMean d M 1).re=logDerivMean d M 1 := by
  let L := logDerivMean d M
  let y := (L 1).im
  have hol := analyticAt_logDerivMean hm hd (z:=1) (IsPreorder.le_refl _)
  have van : y=0 := by
    by_cases e : y=0
    · exact e
    have gap : 0<Real.abs y := by
      by_cases p : 0≤y
      · rw [Real.abs_of_nonneg p]; grind only
      · rw [Real.abs_of_neg (by grind only)]; grind only
    obtain ⟨r,rp,near⟩ := hol.continuousAt _ gap
    let x := 1+r/2
    have xp : 1<x := by dsimp [x]; grind only
    have dist : cNorm (ofReal x-1)<r := by
      change cNorm (ofReal x-ofReal 1)<r
      rw [←ofReal_sub,cNorm_ofReal_nonneg (by grind only)]; dsimp [x]; grind only
    have small := near (ofReal x) dist
    have coord := (coordinates_le_cNorm (L (ofReal x)-L 1)).2
    have real := congrArg Complex.im (logDerivMean_real_of_one_lt hm hd odd cop xp)
    change 0=(L (ofReal x)).im at real
    rw [sub_im,←real] at coord
    change cNorm (L (ofReal x)-L 1)<Real.abs y at small
    change -cNorm (L (ofReal x)-L 1)≤0-y ∧ 0-y≤cNorm (L (ofReal x)-L 1) at coord
    by_cases h : 0≤y
    · rw [Real.abs_of_nonneg h] at small; grind only
    · rw [Real.abs_of_neg (by grind only)] at small; grind only
  exact Complex.ext rfl van.symm

/-- The analytic numerator of the prime-error transform agrees everywhere
with its product by s−1, including its removable value at one. -/
theorem primeError_transform_regular {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    (odd : 2<d) (cop : M.Coprime d) :
    ∃ U : Complex → Prop, OpenDomain U ∧ (∀ w : Complex, 1≤w.re → U w) ∧
      AnalyticOn (fun w => (w-1)*((logDerivMean d M w/w-ofReal (logDerivMean d M 1).re)/(w-1))) U := by
  let N (w : Complex) := logDerivMean d M w/w-ofReal (logDerivMean d M 1).re
  let U (w : Complex) := AnalyticAt N w
  have eq (w : Complex) : (w-1)*(N w/(w-1))=N w := by
    by_cases h : w=1
    · subst w; have v := logDerivMean_real_one hm hd odd cop
      have nz : N 1=0 := by dsimp only [N]; rw [Field.div_eq_mul_inv,Field.inv_one,Semiring.mul_one,v,AddCommGroup.sub_self]
      rw [nz]; grind only [Field.div_eq_mul_inv]
    · have hn : w-1≠0 := by grind only
      rw [Field.div_eq_mul_inv]; have := Field.mul_inv_cancel hn; grind only
  refine ⟨U,fun z hz => (show AnalyticAt N z from hz).neighborhood,fun z hz => ?_,fun z hz => ?_⟩
  · have A := analyticAt_logDerivMean hm hd hz
    have zn : z≠0 := by intro bad; subst z; change 1≤(0:Real) at hz; grind only
    have B := (A.mul ((analyticAt_id z).inv zn)).add (analyticAt_const (-(ofReal (logDerivMean d M 1).re)) z)
    simpa only [U,N,id,Field.div_eq_mul_inv,Ring.sub_eq_add_neg] using B
  · exact (show AnalyticAt N z from hz).congrNear (R:=1) (by grind only) (fun w _ => (eq w).symm)

/-- The order formula also gives the residue at the removable point one. -/
theorem primeError_transform_residue_of_pos_re {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    (odd : 2<d) (cop : M.Coprime d) {ρ : Complex} (rp : 0<ρ.re) :
    PuncturedLimit (fun w => (w-ρ)*((logDerivMean d M w/w-ofReal (logDerivMean d M 1).re)/(w-1))) ρ
      (tsum (fun χ : DirichletChar M => (analyticOrderNatAt (entireL χ) ρ : Complex)-
        (analyticOrderNatAt (entireL (quadTwist χ d hd)) ρ : Complex))/(totient M:Complex)/(ρ*(1-ρ))) := by
  by_cases ne : ρ≠1
  · exact primeError_transform_residue hm hd rp ne
  have e : ρ=1 := Classical.byContradiction ne
  subst ρ
  obtain ⟨U,_,all,an⟩ := primeError_transform_regular hm hd odd cop
  have h := (an 1 (all 1 (IsPreorder.le_refl _))).puncturedLimit
  simpa only [AddCommGroup.sub_self,Semiring.zero_mul,Semiring.mul_zero,Field.div_eq_mul_inv,Field.inv_zero] using h

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

/-- The order difference governing every pole of the prime-error Laplace transform. -/
noncomputable def primeErrorResidue (M d : Nat) (hd : Near.IsPrime d) (ρ : Complex) : Complex :=
  tsum (fun χ : DirichletChar M => (analyticOrderNatAt (entireL χ) ρ : Complex)-
    (analyticOrderNatAt (entireL (quadTwist χ d hd)) ρ : Complex))/(totient M:Complex)/(ρ*(1-ρ))

private theorem primeError_polarOn {D : Complex → Prop} {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    (odd : 2<d) (cop : M.Coprime d)
    (mer : MeromorphicOn (fun w => (logDerivMean d M w/w-ofReal (logDerivMean d M 1).re)/(w-1)) D) :
    IsPolarOn D (fun v => primeError d M (Real.exp v)) (primeErrorResidue M d hd) := by
  obtain ⟨C,growth⟩ := primeError_comp_exp_growth d M
  refine ⟨fun a b _ ab => (primeError_comp_exp_locallyLipschitz d M).integrableOn ab,
    C,_,mer,growth,fun s hs => ?_,primeError_transform_regular hm hd odd cop,
    fun ρ rp => primeError_transform_residue_of_pos_re hm hd odd cop rp⟩
  exact (hasIntegralIoi_primeError_logDerivMean hm hd odd cop (show 1<s.re by grind only)).intIoi_eq.symm

/-- The explicit normalized transform and residue formula are polar throughout Re(s)>0. -/
theorem isPolarOn_primeError_of_pos_re {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    (odd : 2<d) (cop : M.Coprime d) :
    IsPolarOn (fun w => 0<w.re) (fun v => primeError d M (Real.exp v)) (primeErrorResidue M d hd) :=
  primeError_polarOn hm hd odd cop (primeError_transform_meromorphic_of_pos_re hm hd)

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- Counting measure of positive integers in a predicate through X. -/
noncomputable def countThrough (B : Nat → Prop) (X : Nat) : Real := by
  classical exact listSum (fun i : Nat => if B (i+1) then (1:Real) else 0) (List.range X)

private theorem real_inv_power {x : Real} (xp : 0<x) : x^(-(1:Real))=x⁻¹ := by
  rw [Real.rpow_of_pos xp,show (-(1:Real))*Real.log x= -Real.log x by grind only,Real.exp_neg,Real.exp_log xp]

private theorem rpow_step_upper {a p : Real} (ap : 0<a) (pp : 0<p) :
    a^(-p)-(a+1)^(-p)≤p*a^(-p-1) := by
  let b := a+1
  have bp : 0<b := by dsimp [b]; grind only
  let g := Real.log b-Real.log a
  have ratio : Real.exp g=b*a⁻¹ := by
    dsimp only [g]; rw [Ring.sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log bp,Real.exp_log ap]
  have h := Real.add_one_le_exp g
  rw [ratio] at h
  have g_le : g≤a⁻¹ := by
    have := Field.mul_inv_cancel (Preorder.ne_of_gt ap)
    dsimp only [b] at h; grind only
  have m := OrderedRing.mul_le_mul_of_nonneg_left g_le (Preorder.le_of_lt pp)
  have ex := Real.add_one_le_exp (-(p*g))
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right (show 1-p*a⁻¹≤Real.exp (-(p*g)) by grind only)
    (Preorder.le_of_lt (Real.rpow_pos ap (-p)))
  have e : Real.exp (-(p*g))*a^(-p)=b^(-p) := by
    rw [Real.rpow_of_pos ap,←Real.exp_add,Real.rpow_of_pos bp]; congr 1; dsimp only [g]; grind only
  rw [e] at scaled
  change a^(-p)-b^(-p)≤p*a^(-p-1)
  rw [show -p-1= -p + -(1:Real) by grind only,Real.rpow_add ap,real_inv_power ap]
  grind only

private theorem log_div_le_power {x e : Real} (xp : 0<x) (ep : 0<e) :
    Real.log x/x≤e⁻¹*x^(e-1) := by
  have ex := Real.add_one_le_exp (e*Real.log x)
  rw [←Real.rpow_of_pos xp] at ex
  have s := OrderedRing.mul_le_mul_of_nonneg_left (show e*Real.log x≤x^e by grind only)
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ep))
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt ep),Semiring.one_mul] at s
  rw [show e-1=e+ -(1:Real) by grind only,Real.rpow_add xp,real_inv_power xp,Field.div_eq_mul_inv]
  have h := OrderedRing.mul_le_mul_of_nonneg_right s (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr xp))
  grind only

private theorem listSum_range_succ' {I : Type} [Semiring I] (f : Nat → I) (k : Nat) :
    listSum f (List.range (k+1))=listSum f (List.range k)+f k := by
  rw [List.range_succ,listSum_append]; simp only [listSum,Semiring.add_zero]

open Classical in
/-- Partial summation converts any power saving in a counting function into
absolute convergence of its logarithmically weighted harmonic series. -/
theorem summable_log_div_of_count_power {B : Nat → Prop} {C δ : Real}
    (cn : 0≤C) (dp : 0<δ) (d1 : δ<1)
    (bound : ∀ X : Nat, 0<X → countThrough B X≤C*(X:Real)^(1-δ)) :
    Summable (fun k : Nat => ofReal (if B (k+1) then Real.log ((k+1:Nat):Real)/((k+1:Nat):Real) else 0)) := by
  classical
  let b (i : Nat) : Real := if B (i+1) then 1 else 0
  let A (n : Nat) := countThrough B n
  let e := δ/2
  let p := 1-e
  let a (n : Nat) := ((n:Real)+1)
  let w (n : Nat) := (a n)^(-p)
  let v (n : Nat) := (a n)^(-(1+e))
  let f (n : Nat) := if B (n+1) then Real.log ((n+1:Nat):Real)/((n+1:Nat):Real) else 0
  have ep : 0<e := by dsimp [e]; grind only
  have pp : 0<p := by dsimp [p,e]; grind only
  have bn (i : Nat) : 0≤b i := by dsimp only [b]; split <;> grind only
  have a1 (i : Nat) : 1≤a i := by have := OrderedRing.natCast_nonneg (R:=Real) (a:=i); dsimp [a]; grind only
  have ap (i : Nat) : 0<a i := by have := a1 i; grind only
  have wn (i : Nat) : 0≤w i := Preorder.le_of_lt (Real.rpow_pos (ap _) _)
  have vn (i : Nat) : 0≤v i := Preorder.le_of_lt (Real.rpow_pos (ap _) _)
  have fn (i : Nat) : 0≤f i := by
    dsimp only [f]; split
    · rw [Semiring.natCast_succ,Field.div_eq_mul_inv]
      have ln := Real.log_mono_positive (by grind only : (0:Real)<1) (a1 i)
      rw [Real.log_one] at ln
      exact OrderedRing.mul_nonneg ln (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (ap i)))
    · grind only
  have cast (i : Nat) : ((i+1:Nat):Real)=a i := Semiring.natCast_succ _
  have an (n : Nat) : 0≤A n := by
    have h := listSum_mono (f:=fun _ : Nat => (0:Real)) (g:=b) (List.range n) (fun i _ => bn i)
    rwa [listSum_zero] at h
  have step (n : Nat) : A (n+1)=A n+b n := listSum_range_succ' b n
  have part (n : Nat) : listSum (fun i => b i*w i) (List.range n) =
      A n*w n+listSum (fun i => A (i+1)*(w i-w (i+1))) (List.range n) := by
    induction n with
    | zero => change 0=(0:Real)*w 0+0; grind only
    | succ n ih => rw [listSum_range_succ',listSum_range_succ',ih,step]; grind only
  have ab (n : Nat) : A (n+1)≤C*(a n)^(1-δ) := by simpa only [cast] using bound (n+1) (Nat.succ_pos _)
  have upper (n : Nat) : A n*w n≤C := by
    have h := OrderedRing.mul_le_mul_of_nonneg_right (ab n) (wn n)
    have h' := OrderedRing.mul_le_mul_of_nonneg_right (show A n≤A (n+1) by rw [step]; have := bn n; grind only) (wn n)
    have ln := Real.log_mono_positive (by grind only : (0:Real)<1) (a1 n)
    rw [Real.log_one] at ln
    have expo : (a n)^((1-δ)+ -p)≤1 := by
      have m := OrderedRing.mul_nonneg (Preorder.le_of_lt ep) ln
      have t := Real.exp_mono (show ((1-δ)+ -p)*Real.log (a n)≤0 by dsimp [p,e] at *; grind only)
      rwa [Real.exp_zero,←Real.rpow_of_pos (ap n)] at t
    rw [Real.rpow_add (ap n)] at expo
    have m := OrderedRing.mul_le_mul_of_nonneg_left expo cn
    change A (n+1)*w n≤C*(a n)^(1-δ)*w n at h
    change C*((a n)^(1-δ)*w n)≤C*1 at m
    grind only
  have weight (n : Nat) : A (n+1)*(w n-w (n+1))≤C*p*v n := by
    have der := rpow_step_upper (ap n) pp
    have u : a (n+1)=a n+1 := by dsimp [a]; rw [Semiring.natCast_succ]
    have diff : w n-w (n+1)≤p*(a n)^(-p-1) := by simpa only [w,u] using der
    have l := OrderedRing.mul_le_mul_of_nonneg_left diff (an (n+1))
    have h := OrderedRing.mul_le_mul_of_nonneg_right (ab n) (OrderedRing.mul_nonneg
      (Preorder.le_of_lt pp) (Preorder.le_of_lt (Real.rpow_pos (ap n) (-p-1))))
    have ex : (a n)^(1-δ)*(a n)^(-p-1)=v n := by
      dsimp only [v]; rw [←Real.rpow_add (ap n)]; congr 1; dsimp [p,e]; grind only
    have m : C*(a n)^(1-δ)*(p*(a n)^(-p-1))=C*p*v n := by rw [←ex]; grind only
    rw [m] at h
    exact IsPreorder.le_trans _ _ _ l h
  obtain ⟨K,subs⟩ := subsums_bdd_of_summable vn (summable_pSeries (σ:=1+e) (by grind only))
  have major (i : Nat) : f i≤e⁻¹*(b i*w i) := by
    dsimp only [f,b,w]; split
    · rw [Semiring.one_mul,cast,show -p=e-1 by dsimp [p]; grind only]
      exact log_div_le_power (ap i) ep
    · grind only
  apply summable_of_nonneg_subsums_bounded fn
  refine ⟨e⁻¹*(C+C*p*K),fun L nd => ?_⟩
  obtain ⟨n,cover⟩ := exists_range_cover L
  have extend := sumRealOver_le_of_subset fn nd cover
  have scale := listSum_mono (List.range n) (fun i _ => major i)
  rw [listSum_scale,part] at scale
  have wt := listSum_mono (List.range n) (fun i _ => weight i)
  rw [listSum_scale] at wt
  have km := OrderedRing.mul_le_mul_of_nonneg_left (subs (List.range n) List.nodup_range) (OrderedRing.mul_nonneg cn (Preorder.le_of_lt pp))
  have total := upper n
  have room : A n*w n+listSum (fun i => A (i+1)*(w i-w (i+1))) (List.range n)≤C+C*p*K := by grind only
  have final := OrderedRing.mul_le_mul_of_nonneg_left room (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ep))
  exact IsPreorder.le_trans _ _ _ extend (IsPreorder.le_trans _ _ _ scale final)

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem countThrough_mono {A B : Nat → Prop} (h : ∀ k, A k → B k) (X : Nat) : countThrough A X≤countThrough B X := by
  classical
  apply listSum_mono; intro i _
  change (if A (i+1) then (1:Real) else 0)≤if B (i+1) then 1 else 0
  split <;> rename_i a
  · rw [ite_eq_left (h _ a)]; grind only
  · split <;> grind only

private theorem countThrough_union_le (A B : Nat → Prop) (X : Nat) :
    countThrough (fun k => A k ∨ B k) X≤countThrough A X+countThrough B X := by
  classical
  unfold countThrough; rw [←listSum_add]
  apply listSum_mono; intro i _
  by_cases a : A (i+1) <;> by_cases b : B (i+1) <;> simp only [a,b,or_true,or_false,ite_false,ite_true] <;> grind only

set_option maxHeartbeats 1000000 in
/-- A finite family of sets each admitting the same power saving cannot
cover the primes in a reduced residue class. -/
theorem exists_prime_outside_sparse_sets {M a : Nat} (hm : 0<M) (cop : a.Coprime M)
    {I : Type} (L : List I) (B : I → Nat → Prop) {δ : Real} (dp : 0<δ) (d1 : δ<1)
    (bound : ∀ i∈L, ∃ C : Real, 0≤C ∧ ∀ X : Nat, 0<X → countThrough (B i) X≤C*(X:Real)^(1-δ)) :
    ∃ d : Nat, Near.IsPrime d ∧ d%M=a%M ∧ ∀ i∈L, ¬B i d := by
  classical
  let A (U : List I) (k : Nat) := ∃ i∈U, B i k
  have union (U : List I) (hyp : ∀ i∈U, ∃ C : Real, 0≤C ∧ ∀ X : Nat, 0<X → countThrough (B i) X≤C*(X:Real)^(1-δ)) :
      ∃ C : Real, 0≤C ∧ ∀ X : Nat, 0<X → countThrough (A U) X≤C*(X:Real)^(1-δ) := by
    induction U with
    | nil =>
      refine ⟨0,by grind only,fun X _ => ?_⟩
      have e (k : Nat) : ¬A [] k := by simp [A]
      simp only [countThrough,ite_eq_right (e _),listSum_zero,Semiring.zero_mul]
      exact IsPreorder.le_refl _
    | cons i U ih =>
      obtain ⟨C,cn,cb⟩ := hyp i (List.mem_cons_self ..)
      obtain ⟨D,dn,db⟩ := ih (fun k hk => hyp k (List.mem_cons_of_mem _ hk))
      refine ⟨C+D,by grind only,fun X xp => ?_⟩
      have mon := countThrough_mono (A:=A (i::U)) (B:=fun k => B i k ∨ A U k) (fun k h => by
        obtain ⟨t,ht,b⟩ := h
        rcases List.mem_cons.mp ht with rfl|ht
        · exact .inl b
        · exact .inr ⟨t,ht,b⟩) X
      have u := countThrough_union_le (B i) (A U) X
      have l := cb X xp; have r := db X xp
      grind only
  obtain ⟨C,cn,cb⟩ := union L bound
  apply Classical.byContradiction
  intro none
  have cover (k : Nat) (pair : k%M=a%M ∧ Near.IsPrime k) : A L k := by
    apply Classical.byContradiction; intro fail
    exact none ⟨k,pair.2,pair.1,fun i hi b => fail ⟨i,hi,b⟩⟩
  have ab (X : Nat) (xp : 0<X) := IsPreorder.le_trans _ _ _ (countThrough_mono cover X) (cb X xp)
  have s := summable_log_div_of_count_power (B:=fun k => k%M=a%M ∧ Near.IsPrime k) cn dp d1 ab
  apply not_summable_residueClass_prime_div hm cop
  let f (k : Nat) := if (k+1)%M=a%M ∧ Near.IsPrime (k+1) then Real.log ((k+1:Nat):Real)/((k+1:Nat):Real) else 0
  have eq' (k : Nat) : @ite Real ((k+1)%M=a%M ∧ Near.IsPrime (k+1)) (Classical.propDecidable _)
      (Real.log ((k+1:Nat):Real)/((k+1:Nat):Real)) 0=f k := by
    by_cases h : (k+1)%M=a%M ∧ Near.IsPrime (k+1) <;> simp only [f,h,ite_false]
  change Summable (fun k => ofReal (f k))
  simpa only [eq'] using s

/-- A prime contributing to the quadratic-twist zero-density count. -/
def QuadraticTwistHasZero {M : Nat} (χ : DirichletChar M) (η y : Real) (d : Nat) : Prop :=
  ∃ hd : Near.IsPrime d, d%8=7 ∧ M.Coprime d ∧ ∃ s : Complex, (1:Real)/2+9*η≤s.re ∧
    Real.abs s.im≤y ∧ entireL (quadTwist χ d hd) s=0

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- Combined theta tails for a character and its Möbius-weighted companion,
with the quadratic symbol represented by its varying negative numerator. -/
noncomputable def quadraticThetaTails {M : Nat} (j : Fin 2) (χ : DirichletChar M) (d : Nat) (T : Real) : Real :=
  thetaTailIntegral j (fun n => χ (n:Int)*(jacobiSym (-(d:Int)) n:Complex)) T⁻¹+
    thetaTailIntegral j (fun n => moebiusTwist χ n*(jacobiSym (-(d:Int)) n:Complex)) T⁻¹

private theorem thetaTailIntegral_nonneg (j : Fin 2) (c : Nat → Complex) {r : Real} (rp : 0<r) :
    0≤thetaTailIntegral j c r := by
  let g (v : Real) := cNorm (gaussianTheta j c (r+v))/Real.sqrt (r+v)
  change 0≤(intIoi (fun v => ofReal (g v))).re
  by_cases h : IntegrableIoi (fun v => ofReal (g v))
  · apply intIoi_nonneg h
    intro v vp
    have sp : 0<Real.sqrt (r+v) := by
      have pos : 0<r+v := by grind only
      have q := Real.sqrt_sq (Preorder.le_of_lt pos)
      have n := Real.sqrt_nonneg (r+v)
      by_cases st : 0<Real.sqrt (r+v)
      · exact st
      have zero : Real.sqrt (r+v)=0 := by grind only
      rw [zero] at q; grind only
    dsimp only [g]; rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (cNorm_nonneg _) (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr sp))
  · rw [intIoi,dite_eq_right h]; exact IsPreorder.le_refl _

/-- Markov's inequality applied to the full Jacobi theta-tail mean gives
a power saving in the number of large tails, uniformly in the cutoff X. -/
theorem count_large_quadraticThetaTails {M : Nat} (hm : 0<M) (χ : DirichletChar M) (j : Fin 2)
    {η : Real} (ep : 0<η) :
    ∃ C : Real, 0≤C ∧ ∀ X : Nat, 0<X →
      let T := Real.sqrt ((M:Real)*(X:Real))
      countThrough (fun d => T^(2*η)<quadraticThetaTails j χ d T) X≤C*(X:Real)^(1-η/2) := by
  classical
  obtain ⟨K,H⟩ := sum_thetaTailIntegral_le j ep
  have mp : 0<(M:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hm)
  have ka : K≤Real.abs K := (Real.abs_le_iff K (Real.abs K)).mp (IsPreorder.le_refl _)|>.2
  have kn := Real.abs_nonneg K
  refine ⟨(2*Real.abs K)*(M:Real)^(1-η/2),OrderedRing.mul_nonneg (by grind only)
    (Preorder.le_of_lt (Real.rpow_pos mp _)),fun X hp => ?_⟩
  have xp : 0<(X:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hp)
  let T := Real.sqrt ((M:Real)*(X:Real))
  have mx := OrderedRing.mul_pos mp xp
  have t2 : T*T=(M:Real)*(X:Real) := Real.sqrt_sq (Preorder.le_of_lt mx)
  have tp : 0<T := by
    have := Real.sqrt_nonneg ((M:Real)*(X:Real))
    by_cases pos : 0<T
    · exact pos
    have ne : T≠0 := by intro zero; rw [zero,Semiring.zero_mul] at t2; grind only
    change 0≤T at this; grind only
  have xb : (X:Real)≤T^2 := by
    have m1 : 1≤(M:Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr hm)
    have h := OrderedRing.mul_le_mul_of_nonneg_right m1 (Preorder.le_of_lt xp)
    grind only
  let A (d : Nat) := quadraticThetaTails j χ d T
  let B (d : Nat) := T^(2*η)<A d
  have tn (d : Nat) : 0≤A d := by
    dsimp only [A,quadraticThetaTails]
    have l := thetaTailIntegral_nonneg j (fun n => χ (n:Int)*(jacobiSym (-(d:Int)) n:Complex)) (Field.IsOrdered.inv_pos_iff.mpr tp)
    have r := thetaTailIntegral_nonneg j (fun n => moebiusTwist χ n*(jacobiSym (-(d:Int)) n:Complex)) (Field.IsOrdered.inv_pos_iff.mpr tp)
    grind only
  have l := H T tp X xb (fun n => χ (n:Int)) (fun n => DirichletChar.norm_le_one hm χ _)
  have r := H T tp X xb (moebiusTwist χ) (moebiusTwist_norm_le_one hm χ)
  have tail : listSum (fun d => A (d+1)) (List.range X)≤(2*K)*T^(2+η) := by
    dsimp only [A,quadraticThetaTails]; rw [listSum_add]; grind only
  have counted (i : Nat) : T^(2*η)*(if B (i+1) then (1:Real) else 0)≤A (i+1) := by
    split <;> rename_i h
    · dsimp only [B] at h; grind only
    · rw [Semiring.mul_zero]; exact tn _
  have total := listSum_mono (List.range X) (fun i _ => counted i)
  rw [listSum_scale] at total
  change T^(2*η)*countThrough B X≤listSum (fun d => A (d+1)) (List.range X) at total
  have pos := Real.rpow_pos tp (2*η)
  have scale := OrderedRing.mul_le_mul_of_nonneg_right ka (Preorder.le_of_lt (Real.rpow_pos tp (2+η)))
  have split : T^(2+η)=T^(2*η)*T^(2-η) := by rw [←Real.rpow_add tp]; congr 1; grind only
  have power : T^(2-η)=(M:Real)^(1-η/2)*(X:Real)^(1-η/2) := by
    calc
      _ = (T^2)^(1-η/2) := by
        rw [← Real.rpow_natCast tp 2,← Real.rpow_mul tp]; congr 1; change 2-η=(2:Real)*(1-η/2); grind only
      _ = _ := by rw [show T^2=(M:Real)*(X:Real) by grind only,positive_mul_rpow mp xp]
  change countThrough B X≤(2*Real.abs K)*(M:Real)^(1-η/2)*(X:Real)^(1-η/2)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
  rw [split,power] at scale tail
  grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private law ofReal_nat_in_complex (n : Nat) : ofReal (n:Real)=(n:Complex)

/-- If all twists avoid a zero at ρ, the numerator in the prime-error residue
is precisely the sum of the nonnegative orders of the original characters. -/
private theorem residue_of_twists_nonvanishing {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    {ρ : Complex} (rp : 0<ρ.re) (good : ∀ χ : DirichletChar M, entireL (quadTwist χ d hd) ρ≠0)
    {U : List (DirichletChar M)} (nd : U.Nodup) (full : ∀ χ, χ∈U) :
    primeErrorResidue M d hd ρ =
      ofReal (listSum (fun χ => (analyticOrderNatAt (entireL χ) ρ:Real)) U)/(totient M:Complex)/(ρ*(1-ρ)) := by
  change tsum _/(_ : Complex)/_=_
  rw [(DirichletChar.hasSum_enum nd full _).tsum_eq]
  have val (χ : DirichletChar M) : (analyticOrderNatAt (entireL χ) ρ:Complex)-
      (analyticOrderNatAt (entireL (quadTwist χ d hd)) ρ:Complex)=ofReal (analyticOrderNatAt (entireL χ) ρ:Real) := by
    have z := (entireL_hasOrder_of_pos_re (Nat.mul_pos hm (by have := hd.1; omega)) (quadTwist χ d hd) rp).zero_iff.mpr (good χ)
    rw [z,Semiring.natCast_zero,ofReal_nat_in_complex]; grind only
  rw [funext val,listSum_hom ofReal rfl (fun _ _ => ofReal_add ..)]

/-- Landau's theorem for one quadratic twist known to be zero-free on the
bounded-height strip forces every original character to avoid ρ. -/
private theorem entireL_ne_zero_of_good_twist {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    (odd : 2<d) (cop : M.Coprime d) {β : Real} (bp : 0<β) (ρ : Complex) (right : β<ρ.re)
    (free : ∀ χ : DirichletChar M, ∀ s : Complex, β≤s.re → Real.abs s.im≤Real.abs ρ.im → entireL (quadTwist χ d hd) s≠0)
    (bound : ∃ X : Real, ∀ x : Real, X≤x → primeError d M x≤x^(β-1))
    (χ : DirichletChar M) : entireL χ ρ≠0 := by
  by_cases above : 1≤ρ.re
  · exact entireL_ne_zero hm χ above
  obtain ⟨U,nd,all⟩ := DirichletChar.exists_enumeration hm
  let O (z : Complex) (ψ : DirichletChar M) := (analyticOrderNatAt (entireL ψ) z:Real)
  have on (z : Complex) (ψ : DirichletChar M) : 0≤O z ψ := OrderedRing.natCast_nonneg
  have nn (z : Complex) : 0≤listSum (O z) U := by
    have m := listSum_mono (f:=fun _ : DirichletChar M => (0:Real)) (g:=O z) U (fun i _ => on z i)
    rwa [listSum_zero] at m
  have sign (x : Real) (xp : β<x) : 0≤(primeErrorResidue M d hd (ofReal x)).re := by
    have pos : 0<x := by grind only
    have im : Real.abs (ofReal x).im≤Real.abs ρ.im := by
      change Real.abs 0≤_; rw [Real.abs_of_nonneg (IsPreorder.le_refl _)]; exact Real.abs_nonneg _
    rw [residue_of_twists_nonvanishing hm hd (ρ:=ofReal x) pos (fun ψ => free ψ _ (Preorder.le_of_lt xp) im) nd all]
    change 0≤(ofReal (listSum (O (ofReal x)) U)/(totient M:Complex)/(ofReal x*(1-ofReal x))).re
    rw [←ofReal_nat_in_complex,show 1-ofReal x=ofReal (1-x) by ton_prove,←ofReal_mul,←ofReal_div,←ofReal_div,ofReal_re]
    by_cases hi : 1≤x
    · have zero (ψ : DirichletChar M) : O (ofReal x) ψ=0 := by
        have k := (entireL_hasOrder_of_pos_re hm ψ (z:=ofReal x) pos).zero_iff.mpr (entireL_ne_zero hm ψ hi)
        dsimp only [O]; rw [k,Semiring.natCast_zero]
      rw [funext zero,listSum_zero]; grind only [Field.div_eq_mul_inv]
    · have ph : 0≤(totient M:Real)⁻¹ := by
        by_cases h : (totient M:Real)=0
        · rw [h,Field.inv_zero]; exact IsPreorder.le_refl _
        have h' := OrderedRing.natCast_nonneg (R:=Real) (a:=totient M)
        exact Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (by grind only))
      simp only [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (nn _) ph)
        (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos pos (by grind only))))
  obtain ⟨X,bd⟩ := bound
  have dv : Real.abs X+1>0 := by have := Real.abs_nonneg X; grind only
  have expBound : ∃ Y : Real, ∀ v : Real, Y≤v → primeError d M (Real.exp v)≤Real.exp ((β-1)*v) := by
    refine ⟨Real.log (Real.abs X+1),fun v hv => ?_⟩
    have ex := Real.exp_mono hv
    rw [Real.exp_log dv] at ex
    have ax := ((Real.abs_le_iff X (Real.abs X)).mp (IsPreorder.le_refl _)).2
    have b := bd (Real.exp v) (by grind only)
    rwa [Real.rpow_of_pos (Real.exp_pos _),Real.log_exp] at b
  have zero := (isPolarOn_primeError_of_pos_re hm hd odd cop).landau (fun _ v => v) bp sign expBound right
  have rp : 0<ρ.re := by grind only
  rw [residue_of_twists_nonvanishing hm hd rp (fun ψ => free ψ ρ (Preorder.le_of_lt right) (IsPreorder.le_refl _)) nd all] at zero
  let φ := (totient M:Complex)
  have φn : φ≠0 := totient_cast_nonzero hm
  have rn : ρ*(1-ρ)≠0 := by
    intro e
    rcases Field.of_mul_eq_zero e with r|r
    · subst ρ; change 0<(0:Real) at rp; grind only
    · have z : ρ=1 := by grind only
      subst ρ; exact above (IsPreorder.le_refl _)
  change ofReal (listSum (O ρ) U)/φ/(ρ*(1-ρ))=0 at zero
  have cx := congrArg (fun t : Complex => t*(ρ*(1-ρ))*φ) zero
  change ofReal (listSum (O ρ) U)/φ/(ρ*(1-ρ))*(ρ*(1-ρ))*φ=0*(ρ*(1-ρ))*φ at cx
  rw [Field.div_mul_cancel rn,Field.div_mul_cancel φn,Semiring.zero_mul,Semiring.zero_mul] at cx
  have sz := congrArg Complex.re cx
  change listSum (O ρ) U=0 at sz
  have le := sumRealOver_le_of_subset (on ρ) (J:=[χ]) (K:=U) (by simp) (fun v _ => all v)
  change O ρ χ+0≤listSum (O ρ) U at le
  have h : O ρ χ=0 := by have := on ρ χ; grind only
  have cast : analyticOrderNatAt (entireL χ) ρ=0 := by
    apply Nat.eq_zero_of_not_pos; intro nz
    have pos : 0<O ρ χ := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr nz)
    grind only
  exact (entireL_hasOrder_of_pos_re hm χ rp).zero_iff.mp cast

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std

/-- Polar continuation of the prime-counting error, with its explicit
Dirichlet-character order formula on the full meromorphic continuation. -/
theorem isPolar_primeError {M d : Nat} (hm : 0<M) (hd : Near.IsPrime d)
    (seven : d%8=7) (cop : M.Coprime d) :
    IsPolar (fun v => primeError d M (Real.exp v)) (primeErrorResidue M d hd) :=
  primeError_polarOn hm hd (by omega) cop (fun z _ => primeError_meromorphic_of_analytic hm hd
    (fun χ => analyticAt_entireL hm χ z)
    (fun χ => analyticAt_entireL (Nat.mul_pos hm (by omega)) (quadTwist χ d hd) z))

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

private law half_positive : (0:Real)<1/2

private theorem nonnegative_tail_antitone {f : Real → Real} {I J : Complex} {d : Real} (dn : 0≤d)
    (nn : ∀ t, 0<t → 0≤f t) (all : HasIntegralIoi (fun t => ofReal (f t)) I)
    (tail : HasIntegralIoi (fun t => ofReal (f (d+t))) J) : J.re≤I.re := by
  by_cases h : J.re≤I.re
  · exact h
  let e := (J.re-I.re)/4
  have ep : 0<e := by dsimp [e]; grind only
  obtain ⟨u,U,up,uU,convA⟩ := all.2 e ep
  obtain ⟨v,V,vp,vV,convB⟩ := tail.2 e ep
  obtain ⟨a,ap,au,av⟩ := common_radius up vp
  let b := U+V+d
  have lo : U≤d+b := by dsimp [b]; grind only
  have hi : V≤b := by dsimp [b]; grind only
  have ab : a≤b := by dsimp [b]; grind only
  obtain ⟨P,hP⟩ := all.1 a (d+a) ap (by grind only)
  obtain ⟨Q,hQ⟩ := all.1 (d+a) (d+b) (by grind only) (by grind only)
  obtain ⟨W,hW⟩ := all.1 a (d+b) ap (by grind only)
  have moved : HasIntegralOn (fun t => ofReal (f (d+t))) a b Q := by
    have S : HasIntegralOn (fun t => ofReal (f t)) (a+d) (b+d) Q := by
      simpa only [AddCommMonoid.add_comm a d,AddCommMonoid.add_comm b d] using hQ
    simpa only [AddCommMonoid.add_comm d] using HasIntegralOn.translate d ab S
  have A := convA a (d+b) ap au lo W hW
  have B := convB a b ap av hi Q moved
  have p := hP.nonneg (fun t ht => nn t (Preorder.lt_of_lt_of_le ap ht))
  have split := congrArg Complex.re (hP.endpoint_add hQ hW)
  change P.re+Q.re=W.re at split
  have x := (coordinates_le_cNorm (W-I)).1.2
  have y := (coordinates_le_cNorm (Q-J)).1.1
  rw [sub_re] at x y
  dsimp only [e] at A B; grind only

private theorem conj_theta_norm {q : Nat} (hq : 0<q) (χ : DirichletChar q) (j : Fin 2) {t : Real}
    (tp : 0<t) : cNorm (gaussianTheta j (fun n => χ.conjugate (n:Int)) t)=
      cNorm (gaussianTheta j (fun n => χ (n:Int)) t) := by
  let f (n : Nat) := χ (n+1:Nat)*ofReal (gaussianMonomial j (((n+1:Nat):Real)*t))
  have H := ((summable_and_norm_gaussianTheta_le j (c:=fun n => χ (n:Int)) (fun n => DirichletChar.norm_le_one hq χ _) tp).1)
  have h := (hasSum_tsum_of_summable H).conj
  change HasSum (fun n => conj (f n)) (conj (tsum f)) at h
  have eq (n : Nat) : conj (f n)=χ.conjugate (n+1:Nat)*ofReal (gaussianMonomial j (((n+1:Nat):Real)*t)) := by
    dsimp only [f]; rw [conj_mul]
    have real (a : Real) : conj (ofReal a)=ofReal a := by apply Complex.ext rfl; change -(0:Real)=0; grind only
    rw [real]; rfl
  rw [funext eq] at h
  exact (congrArg cNorm h.tsum_eq).trans (cNorm_conj _)

private theorem norm_cpow_gauss_prefactor {q : Nat} (hp : 0<q) (χ : DirichletChar q) (prim : χ.IsPrimitive)
    (j : Fin 2) {w : Complex} (hw : w.re=1/2) : cNorm (cpow (q:Real) (-w)*(-I)^j.val*gaussSum χ)=1 := by
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hp)
  have sq := Real.sqrt_sq (Preorder.le_of_lt qp)
  have sn := Real.sqrt_nonneg (q:Real)
  let z := (q:Real)^((1:Real)/2)
  have zp : 0<z := Real.rpow_pos qp _
  have zsq : z*z=(q:Real) := by
    dsimp only [z]; rw [←Real.rpow_add qp,show (1:Real)/2+1/2=1 by grind only,Real.rpow_of_pos qp,Semiring.one_mul,Real.exp_log qp]
  have root : Real.sqrt (q:Real)=z := by
    have zs := Field.of_mul_eq_zero (show (Real.sqrt (q:Real)-z)*(Real.sqrt (q:Real)+z)=0 by grind only)
    rcases zs with h|h <;> grind only
  have unit : cNorm I=1 := by
    have ss := cNorm_sq I
    change cNorm I*cNorm I=(0:Real)^2+1^2 at ss
    have pos := cNorm_nonneg I
    have f := Field.of_mul_eq_zero (show (cNorm I-1)*(cNorm I+1)=0 by grind only)
    rcases f with a|a <;> grind only
  rw [cNorm_mul,cNorm_mul,cNorm_cpow qp,neg_re,hw,cNorm_pow,cNorm_neg,unit,Semiring.one_pow,Semiring.mul_one,
    norm_gaussSum_of_isPrimitive hp χ prim,root]
  change (q:Real)^(-((1:Real)/2))*(q:Real)^((1:Real)/2)=1
  rw [←Real.rpow_add qp,show -((1:Real)/2)+1/2=0 by grind only,Real.rpow_of_pos qp,Semiring.zero_mul,Real.exp_zero]

/-- At the critical line the dual theta tail is bounded by the original
tail because its cutoff q⁻¹T is at least T⁻¹ and the functional-equation prefactor has norm one. -/
theorem primitive_completed_half_edge {q : Nat} (hq : 1<q) (χ : DirichletChar q) (prim : χ.IsPrimitive)
    (j : Fin 2) (parity : χ (-1)=(-1)^j.val) (nc : χ≠1) {w : Complex} (half : w.re=1/2)
    {T : Real} (tp : 0<T) (qt : (q:Real)≤T^2) :
    cNorm (gaussianMellin j w*entireL χ w)≤2*thetaTailIntegral j (fun n => χ (n:Int)) T⁻¹ := by
  have hp : 0<q := by omega
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hp)
  let r := T⁻¹
  have rp : 0<r := Field.IsOrdered.inv_pos_iff.mpr tp
  let R := (q:Real)⁻¹*r⁻¹
  have Rp : 0<R := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr qp) (Field.IsOrdered.inv_pos_iff.mpr rp)
  have rr : r≤R := by
    dsimp only [r,R]; rw [Field.inv_inv]
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right qp).mp
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right tp).mp
    have a := Field.inv_mul_cancel (Preorder.ne_of_gt tp)
    have b := Field.inv_mul_cancel (Preorder.ne_of_gt qp)
    rw [show T⁻¹*(q:Real)*T=(q:Real)*(T⁻¹*T) by grind only,
      show (q:Real)⁻¹*T*(q:Real)*T=((q:Real)⁻¹*(q:Real))*(T*T) by grind only,a,b,Semiring.mul_one,Semiring.one_mul]
    grind only
  let coeff (n : Nat) := χ (n:Int)
  let dual (n : Nat) := χ.conjugate (n:Int)
  have bounded (n : Nat) : cNorm (coeff n)≤1 := DirichletChar.norm_le_one hp χ _
  have dualb (n : Nat) : cNorm (dual n)≤1 := DirichletChar.norm_le_one hp χ.conjugate _
  obtain ⟨J,hi,val⟩ := hasIntegralIoi_thetaTailIntegral j bounded rp
  obtain ⟨K,hk,dualval⟩ := hasIntegralIoi_thetaTailIntegral j dualb Rp
  let f (t : Real) := cNorm (gaussianTheta j coeff (r+t))/Real.sqrt (r+t)
  have nn (t : Real) (ht : 0<t) : 0≤f t := by
    have u : 0<r+t := by grind only
    have sp : 0<Real.sqrt (r+t) := by
      have sq := Real.sqrt_sq (Preorder.le_of_lt u)
      have pos := Real.sqrt_nonneg (r+t)
      by_cases p : 0<Real.sqrt (r+t)
      · exact p
      have z : Real.sqrt (r+t)=0 := by grind only
      rw [z] at sq; grind only
    dsimp only [f]; rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (cNorm_nonneg _) (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr sp))
  have moved : HasIntegralIoi (fun t => ofReal (f ((R-r)+t))) K := by
    apply hk.congr_pos
    intro t ht
    dsimp only [f,dual,coeff]
    rw [show r+(R-r+t)=R+t by grind only,conj_theta_norm hp χ j (show 0<R+t by grind only)]
  have compare := nonnegative_tail_antitone (show 0≤R-r by grind only) nn hi moved
  have L := norm_thetaMellinTail_half j bounded rp half
  have D := norm_thetaMellinTail_half j dualb Rp (s:=1-w) (by rw [sub_re,one_re,half]; grind only)
  have h := mellin_gaussianTheta_primitive hq χ prim j parity (s:=w) (show 0<w.re by rw [half]; exact half_positive)
  have split := hasIntegralIoi_primitiveTheta_split hq χ prim j parity rp w
  have eq := h.unique split
  rw [←entireL_eq_of_nonprincipal nc] at eq
  rw [eq]
  let p := cpow (q:Real) (-w)*(-I)^j.val*gaussSum χ
  have tri := cNorm_add_le (thetaMellinTail j coeff r w) (p*thetaMellinTail j dual R (1-w))
  rw [cNorm_mul,norm_cpow_gauss_prefactor hp χ prim j half,Semiring.one_mul] at tri
  rw [val] at L
  rw [dualval] at D
  change cNorm (thetaMellinTail j coeff r w+p*thetaMellinTail j dual R (1-w))≤2*thetaTailIntegral j coeff r
  rw [val]; grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

private theorem interpolate_twist_bound {C T η x : Real} (cp : 0<C) (one : 1≤T)
    (position : 1/2+9*η≤x) :
    let V := T^(2*η)
    let A := C*(V*V)
    let u := (x-1/2)/(2-1/2)
    A^(1-u)*(A/T)^u ≤ C/T^(2*η) := by
  let V := T^(2*η)
  let A := C*(V*V)
  let u := (x-1/2)/(2-1/2)
  have tp : 0<T := by grind only
  have vp : 0<V := Real.rpow_pos tp _
  have ap : 0<A := OrderedRing.mul_pos cp (OrderedRing.mul_pos vp vp)
  have rt : 0<A/T := by rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos ap (Field.IsOrdered.inv_pos_iff.mpr tp)
  have umin : 6*η≤u := by
    have eq : u*(2-1/2)=x-1/2 := Field.div_mul_cancel (by grind only)
    grind only
  have ln := Real.log_mono_positive (by grind only : (0:Real)<1) one
  rw [Real.log_one] at ln
  have ex := OrderedRing.mul_le_mul_of_nonneg_right umin ln
  have value : Real.log A=Real.log C+((2*η)*Real.log T+(2*η)*Real.log T) := by
    rw [show A=C*(V*V) from rfl,Real.log_mul cp (OrderedRing.mul_pos vp vp),Real.log_mul vp vp,Real.log_rpow tp]
  change A^(1-u)*(A/T)^u≤C/V
  rw [Real.rpow_of_pos ap,Real.rpow_of_pos rt,←Real.exp_add,Real.log_div ap tp,value,
    show C/V=Real.exp (Real.log C-2*η*Real.log T) by
      dsimp only [V]; rw [Ring.sub_eq_add_neg,Real.exp_add,Real.exp_log cp,Real.exp_neg,Real.rpow_of_pos tp,Field.div_eq_mul_inv]]
  apply Real.exp_mono
  grind only

private law interp_mul_bound {a b A B : Real} (aa : 0≤a) (bb : 0≤b) (aA : a≤A) (bB : b≤B) :
    a*b≤A*B

private theorem twist_three_lines_estimate (j : Fin 2) {G : Real} (g0 : 0≤G)
    (g : ∀ w : Complex, 1/2≤w.re → w.re≤2 → cNorm (gaussianMellin j w)≤G)
    (gamma : ∀ w : Complex, 0<w.re → AnalyticAt (gaussianMellin j) w)
    {η T : Real} {q : Nat} (hq : 0<q) (χ : DirichletChar q) {s : Complex}
    (ep : 0<η) (nc : χ≠1) (tp : 0<T) (qT : (q:Real)≤T^2)
    (tail : thetaTailIntegral j (fun n=>χ (n:Int)) T⁻¹+thetaTailIntegral j (moebiusTwist χ) T⁻¹≤T^(2*η))
    (zero : entireL χ s=0) (low : 1/2+9*η≤s.re) (high : s.re≤1)
    (fullBound : ∃ K : Real, ∀ w : Complex, 1/2≤w.re → w.re≤2 → cNorm (gaussianMellin j w*entireL χ w)≤K)
    (fullLeft : ∀ w : Complex, w.re=1/2 → cNorm (gaussianMellin j w*entireL χ w)≤2*thetaTailIntegral j (fun n=>χ (n:Int)) T⁻¹) :
    cNorm (gaussianMellin j s)^2 ≤ (10+G*G)/T^(2*η) := by
  let C := 10+G*G
  let V := T^(2*η)
  let A := C*(V*V)
  let S := gaussianMellin j
  let P (w : Complex) := S w*entireL χ w
  let B := thetaMellinTail j (moebiusTwist χ) T⁻¹
  let H (w : Complex) := S w*S w + (-1)*(P w*B w)
  let h := thetaTailIntegral j (fun n=>χ (n:Int)) T⁻¹
  let k := thetaTailIntegral j (moebiusTwist χ) T⁻¹
  have rp := Field.IsOrdered.inv_pos_iff.mpr tp
  have cc (n : Nat) := χ.norm_le_one hq (n:Int)
  have cm := moebiusTwist_norm_le_one hq χ
  have t1 : 1≤T := by
    have one : (1:Real)≤(q:Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (by omega : 1≤q))
    rw [Semiring.pow_succ,Semiring.pow_one] at qT
    apply Classical.byContradiction; intro n
    have l := OrderedRing.mul_lt_mul_of_pos_left (by grind only : T<1) tp
    grind only
  have vp : 0<V := Real.rpow_pos tp _
  have ln := Real.log_mono_positive (by grind only : (0:Real)<1) t1
  rw [Real.log_one] at ln
  have v1 : 1≤V := by
    have p := Real.exp_mono (OrderedRing.mul_nonneg (by grind only : 0≤2*η) ln)
    rw [Real.exp_zero] at p; rw [show V=Real.exp (2*η*Real.log T) from Real.rpow_of_pos tp _]; exact p
  have gg := OrderedRing.mul_nonneg g0 g0
  have cp : 0<C := by dsimp only [C]; grind only
  have ap : 0<A := OrderedRing.mul_pos cp (OrderedRing.mul_pos vp vp)
  have vv : 1≤V*V := by
    have n := OrderedRing.mul_le_mul_of_nonneg_right v1 (Std.le_of_lt vp); rw [Semiring.one_mul] at n
    exact Std.le_trans v1 n
  have ca : C≤A := by
    have n := OrderedRing.mul_le_mul_of_nonneg_left vv (Std.le_of_lt cp); rw [Semiring.mul_one] at n; exact n
  have an (w : Complex) (wp : 0<w.re) : AnalyticAt H w := by
    have as := gamma w wp
    have m := (as.mul (analyticAt_entireL_of_pos_re hq χ wp)).mul (analyticAt_thetaMellinTail j cm rp w)
    exact (as.mul as).add (m.mul_left (-1))
  have normH (w : Complex) : cNorm (H w)≤cNorm (S w)*cNorm (S w)+cNorm (P w)*cNorm (B w) := by
    have e := cNorm_add_le (S w*S w) ((-1)*(P w*B w))
    simpa only [H,cNorm_mul,cNorm_neg,cNorm_one,Semiring.one_mul] using e
  obtain ⟨D,bd⟩ := fullBound
  obtain ⟨E,be⟩ := bounded_thetaMellinTail j cm rp
  have bounded (w : Complex) (hw : closedStrip (1/2) 2 w) : cNorm (H w)≤G*G+D*E := by
    have gs := g w hw.1 hw.2
    exact Std.le_trans (normH w) (by
      have x := interp_mul_bound (cNorm_nonneg _) (cNorm_nonneg _) gs gs
      have y := interp_mul_bound (cNorm_nonneg _) (cNorm_nonneg _) (bd w hw.1 hw.2) (be w hw.1 hw.2)
      change cNorm (S w)*cNorm (S w)≤_ at x; change cNorm (P w)*cNorm (B w)≤_ at y
      grind only)
  have left (w : Complex) (eq : w.re=1/2) : cNorm (H w)≤A := by
    have conv := fullLeft w eq
    have cut := norm_thetaMellinTail_half j cm rp eq
    have gs := g w (by rw [eq]; exact Std.le_refl _) (by rw [eq]; grind only)
    have x := interp_mul_bound (cNorm_nonneg _) (cNorm_nonneg _) gs gs
    have y := interp_mul_bound (cNorm_nonneg _) (cNorm_nonneg _) conv cut
    change cNorm (P w)*cNorm (B w)≤2*h*k at y
    change cNorm (S w)*cNorm (S w)≤_ at x
    change h+k≤V at tail
    have hn : 0≤h := by change cNorm (P w)≤2*h at conv; have := cNorm_nonneg (P w); grind only
    have kn : 0≤k := Std.le_trans (cNorm_nonneg _) cut
    have sum := interp_mul_bound (by grind only : 0≤h+k) (by grind only : 0≤h+k) tail tail
    have hh := OrderedRing.mul_nonneg hn hn; have kk := OrderedRing.mul_nonneg kn kn
    have gvv := OrderedRing.mul_le_mul_of_nonneg_left vv gg
    apply Std.le_trans (normH w); dsimp only [A,C]; grind only
  have right (w : Complex) (eq : w.re=2) : cNorm (H w)≤A/T := by
    have r : 1<w.re := by rw [eq]; grind only
    have p : P w=S w*dirichletSeries (fun n=>χ (n:Int)) w := by
      dsimp only [P]; rw [entireL_eq_of_nonprincipal nc,dirichletL_eq_dirichletSeries χ r]
    have inv := dirichletSeries_inverse hq χ r
    let N := S w*dirichletSeries (moebiusTwist χ) w
    have id : S w*S w=P w*N := by
      rw [p]; dsimp only [N]
      calc S w*S w = (S w*S w)*1 := (Semiring.mul_one ..).symm
           _ = _ := by rw [← inv]; grind only
    have e : H w=P w*(N-B w) := by dsimp only [H]; rw [id]; grind only
    have u := (thetaMellinTail_two_bounds j cc rp eq).1
    have b := (thetaMellinTail_two_bounds j cm rp eq).2
    rw [←p] at u; change cNorm (N-B w)≤3*T⁻¹ at b
    rw [e,cNorm_mul,Field.div_eq_mul_inv]
    have ub := interp_mul_bound (cNorm_nonneg _) (cNorm_nonneg _) u b
    have cb := OrderedRing.mul_le_mul_of_nonneg_right (by dsimp only [C] at ca; grind only : 9≤A) (Std.le_of_lt rp)
    grind only
  have hz : closedStrip (1/2) 2 s := ⟨by grind only,by grind only⟩
  have hnorm := hadamard_three_lines (f:=H) (M:=G*G+D*E) (by grind only : (1/2:Real)<2)
    (AnalyticOn.continuousOn (fun w (hw : closedStrip (1/2) 2 w)=>an w (by have := hw.1; grind only)))
    (fun w hw=>an w (by have := hw.1; grind only)) bounded (Std.le_of_lt ap)
    (by rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg (Std.le_of_lt ap) (Std.le_of_lt rp)) left right hz
  have eq : H s=S s*S s := by dsimp only [H,P]; rw [zero]; grind only
  rw [eq,cNorm_mul] at hnorm
  rw [Semiring.pow_succ,Semiring.pow_one]
  exact Std.le_trans hnorm (interpolate_twist_bound cp t1 low)

private theorem primitive_completed_bounded {q : Nat} (hq : 1<q) (χ : DirichletChar q) (prim : χ.IsPrimitive)
    (nc : χ≠1) (j : Fin 2) (parity : χ (-1)=(-1)^j.val) :
    ∃ K : Real, ∀ w : Complex, 1/2≤w.re → w.re≤2 → cNorm (gaussianMellin j w*entireL χ w)≤K := by
  have qp : 0<q := by omega
  have qr : 0<(q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr qp)
  have q1 : 1≤(q:Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (by omega : 1≤q))
  have positive : 0<(1:Real) := by grind only
  let c := fun n : Nat=>χ (n:Int)
  let d := fun n : Nat=>χ.conjugate (n:Int)
  obtain ⟨A,hA⟩ := bounded_thetaMellinTail j (c:=c) (fun n=>χ.norm_le_one qp n) positive
  obtain ⟨B,hB⟩ := bounded_thetaMellinTail_of_abs j (c:=d) (fun n=>χ.conjugate.norm_le_one qp n)
    (Field.IsOrdered.inv_pos_iff.mpr qr) (by grind only : (0:Real)≤2)
  let u := (-I)^j.val*gaussSum χ
  refine ⟨A+cNorm u*B,fun w l h=>?_⟩
  have split := hasIntegralIoi_primitiveTheta_split hq χ prim j parity positive w
  have total := mellin_gaussianTheta_primitive hq χ prim j parity (by grind only : 0<w.re)
  have id := total.unique split
  rw [entireL_eq_of_nonprincipal nc,id,Field.inv_one,Semiring.mul_one]
  let f := thetaMellinTail j c 1 w
  let g := thetaMellinTail j d (q:Real)⁻¹ (1-w)
  have fa : cNorm f≤A := hA w l h
  have gb : cNorm g≤B := hB (1-w) (by rw [Real.abs_le_iff,sub_re,sub_re,one_re]; grind only)
  have cq : cNorm (cpow (q:Real) (-w))≤1 := by
    rw [cNorm_cpow qr,neg_re,Real.rpow_of_pos qr]
    have log := Real.log_mono_positive positive q1; rw [Real.log_one] at log
    have e := Real.exp_mono (show (-w.re)*Real.log (q:Real)≤0 by
      have := OrderedRing.mul_nonneg (by grind only : 0≤w.re) log; grind only)
    rwa [Real.exp_zero] at e
  change cNorm (f+(cpow (q:Real) (-w)*(-I)^j.val*gaussSum χ)*g)≤_
  rw [Semiring.mul_assoc (cpow (q:Real) (-w))]
  have tri := cNorm_add_le f ((cpow (q:Real) (-w)*u)*g)
  rw [cNorm_mul,cNorm_mul] at tri
  have su := OrderedRing.mul_le_mul_of_nonneg_right cq (cNorm_nonneg u)
  rw [Semiring.one_mul] at su
  have mult := interp_mul_bound (OrderedRing.mul_nonneg (cNorm_nonneg _) (cNorm_nonneg u)) (cNorm_nonneg g) su gb
  exact Std.le_trans (cNorm_add_le _ _) (by change cNorm f+cNorm (cpow (q:Real) (-w)*u*g)≤_; rw [cNorm_mul,cNorm_mul]; grind only)

private theorem nonprincipal_level_gt_one {q : Nat} (hq : 0<q) (χ : DirichletChar q) (nc : χ≠1) : 1<q := by
  by_cases e : q=1
  · subst q
    apply False.elim (nc ?_); apply DirichletChar.ext; intro n
    have a := χ.apply_emod n
    have b := χ.apply_emod 1
    change χ (n%1)=χ n at a; change χ (1%1)=χ 1 at b
    rw [Int.emod_one] at a b
    rw [←a,b,χ.map_one,DirichletChar.one_apply,ite_eq_left (Nat.coprime_one_right _)]
  · omega

/-- Hadamard's three-lines bound for a primitive-character zero with small theta tails. -/
theorem three_lines_bound_of_LFunction_eq_zero (j : Fin 2) :
    ∃ C : Real, 0<C ∧ ∀ {η T : Real} {q : Nat} (_hq : 0<q) (χ : DirichletChar q) {s : Complex},
      0<η → χ.IsPrimitive → χ≠1 → χ (-1)=(-1)^j.val → 0<T → (q:Real)≤T^2 →
      thetaTailIntegral j (fun n=>χ (n:Int)) T⁻¹+thetaTailIntegral j (moebiusTwist χ) T⁻¹≤T^(2*η) →
      entireL χ s=0 → 1/2+9*η≤s.re → s.re≤1 → cNorm (gaussianMellin j s)^2≤C/T^(2*η) := by
  obtain ⟨G,g⟩ := (gaussianMellin_differentiableOn_and_bdd j).2
  have g0 := Std.le_trans (cNorm_nonneg _) (g 1 (by change (1/2:Real)≤1; grind only) (by change (1:Real)≤2; grind only))
  refine ⟨10+G*G,by have := OrderedRing.mul_nonneg g0 g0; grind only,?_⟩
  intro η T q hq χ s ep prim nc parity tp qT tail zero low high
  have big := nonprincipal_level_gt_one hq χ nc
  exact twist_three_lines_estimate j g0 g (fun _ pos=>analyticAt_gaussianMellin j pos) hq χ ep nc tp qT tail zero low high
    (primitive_completed_bounded big χ prim nc j parity) (fun w half=>primitive_completed_half_edge big χ prim j parity nc half tp qT)

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

private theorem quadTwist_changeLevel {N M d : Nat} (inc : N∣M) (χ : DirichletChar N) (hd : Near.IsPrime d) :
    quadTwist (χ.changeLevel inc) d hd=(quadTwist χ d hd).changeLevel (Nat.mul_dvd_mul_right inc d) := by
  apply DirichletChar.ext; intro n
  by_cases un : n.natAbs.Coprime (M*d)
  · rw [DirichletChar.changeLevel_apply,ite_eq_left un,quadTwist_apply,quadTwist_apply,DirichletChar.changeLevel_apply,
      ite_eq_left (Nat.coprime_mul_iff_right.mp un).1]
  · rw [(quadTwist (χ.changeLevel inc) d hd).zero_of_nonunit n un,
      ((quadTwist χ d hd).changeLevel _).zero_of_nonunit n un]

private theorem QuadraticTwistHasZero.descend {M N : Nat} (hm : 0<M) (hn : 0<N) (inc : N∣M)
    {χ : DirichletChar N} {η y : Real} (ep : 0<η) {d : Nat}
    (bad : QuadraticTwistHasZero (χ.changeLevel inc) η y d) : QuadraticTwistHasZero χ η y d := by
  obtain ⟨hd,cls,cop,w,low,high,zero⟩ := bad
  have dp := hd.1
  have dpos : 0<d := by omega
  have co := cop.coprime_dvd_left inc
  have n₀ := quadTwist_ne_one χ hd (by omega) co
  have n₁ := quadTwist_ne_one (χ.changeLevel inc) hd (by omega) cop
  have wp : 0<w.re := by grind only
  rw [entireL_eq_of_nonprincipal n₁,quadTwist_changeLevel] at zero
  have changeL := LFunction_changeLevel_of_pos_re (Nat.mul_pos hn dpos) (Nat.mul_pos hm dpos)
    (Nat.mul_dvd_mul_right inc d) (quadTwist χ d hd) wp (.inl n₀)
  rw [changeL] at zero
  refine ⟨hd,cls,co,w,low,high,?_⟩
  rw [entireL_eq_of_nonprincipal n₀]
  exact (Field.of_mul_eq_zero zero).resolve_left (prod_euler_factor_ne_zero (Nat.mul_pos hn dpos) _ (by grind only))

private theorem quadratic_twist_parity {M : Nat} (χ : DirichletChar M) :
    ∃ j : Fin 2, ∀ d : Nat, ∀ hd : Near.IsPrime d, d%8=7 → (quadTwist χ d hd) (-1)=(-1)^j.val := by
  have sq := χ.map_mul (-1) (-1)
  rw [show (-1:Int)*(-1)=1 by decide,χ.map_one] at sq
  have signs := Field.of_mul_eq_zero (show (χ (-1)-1)*(χ (-1)+1)=0 by grind only)
  have leg (d : Nat) (hd : Near.IsPrime d) (cls : d%8=7) : (legendreSym d (-1):Complex)= -1 := by
    have parity : d/2=(d/4)*2+1 := by omega
    rw [legendreSym_neg_one hd (by omega),parity,Int.pow_succ,Nat.mul_comm,Int.pow_mul]
    have eq : (-1:Int)^2=1 := by decide
    rw [eq,Int.one_pow,Int.one_mul,Ring.intCast_neg,Ring.intCast_one]
  rcases signs with plus|minus
  · exact ⟨1,fun d hd cls => by rw [quadTwist_apply,leg d hd cls]; change χ (-1)*(-1)=(-1:Complex)^1; rw [Semiring.pow_one]; grind only⟩
  · exact ⟨0,fun d hd cls => by rw [quadTwist_apply,leg d hd cls]; change χ (-1)*(-1)=(-1:Complex)^0; rw [Semiring.pow_zero]; grind only⟩

private theorem thetaTailIntegral_congr_pos (j : Fin 2) (r : Real) {a b : Nat → Complex}
    (eq : ∀ n : Nat, 0<n → a n=b n) : thetaTailIntegral j a r=thetaTailIntegral j b r := by
  have theta (t : Real) : gaussianTheta j a t=gaussianTheta j b t := by
    unfold gaussianTheta; congr 1; funext k; rw [eq (k+1) (Nat.succ_pos k)]
  unfold thetaTailIntegral; simp only [theta]

private theorem quadraticThetaTails_eq_twist {M d : Nat} (χ : DirichletChar M) (hd : Near.IsPrime d)
    (cls : d%8=7) (j : Fin 2) (T : Real) :
    quadraticThetaTails j χ d T=thetaTailIntegral j (fun n : Nat => quadTwist χ d hd (n:Int)) T⁻¹+
      thetaTailIntegral j (moebiusTwist (quadTwist χ d hd)) T⁻¹ := by
  have eq (n : Nat) (np : 0<n) : quadTwist χ d hd (n:Int)=χ (n:Int)*(jacobiSym (-(d:Int)) n : Complex) := by
    rw [quadTwist_apply,legendreSym_jacobiSym_neg hd cls np]
  unfold quadraticThetaTails
  congr 1
  · exact thetaTailIntegral_congr_pos j _ (fun n hp => (eq n hp).symm)
  · apply thetaTailIntegral_congr_pos; intro n hp
    dsimp only [moebiusTwist]; rw [eq n hp]; grind only

private theorem countThrough_mono_upto {A B : Nat → Prop} (X : Nat)
    (h : ∀ d : Nat, 0<d → d≤X → A d → B d) : countThrough A X≤countThrough B X := by
  classical
  apply listSum_mono; intro i hi
  have il := List.mem_range.mp hi
  change (if A (i+1) then (1:Real) else 0)≤if B (i+1) then 1 else 0
  by_cases a : A (i+1)
  · rw [ite_eq_left a,ite_eq_left (h _ (by omega) (by omega) a)]; exact IsPreorder.le_refl _
  · rw [ite_eq_right a]; split <;> grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- For fixed χ and height y, the zero-bearing quadratic twists have count
O(X^(1−η/2)) beyond real part 1/2+9η. -/
theorem zero_density_quadTwist
    {M : Nat} (hm : 0<M) (χ : DirichletChar M) {η : Real} (ep : 0<η) (y : Real) :
    ∃ C : Real, 0≤C ∧ ∀ X : Nat, 0<X → countThrough (QuadraticTwistHasZero χ η y) X≤C*(X:Real)^(1-η/2) := by
  have countThrough_le (B : Nat → Prop) (X : Nat) : countThrough B X≤(X:Real) := by
    classical
    have m := listSum_mono (f:=fun i : Nat => if B (i+1) then (1:Real) else 0) (g:=fun _ => 1) (List.range X)
      (fun i _ => by split <;> grind only)
    rwa [listSum_const,List.length_range,Semiring.mul_one] at m
  classical
  obtain ⟨inc,ψ,prim,ind⟩ := χ.exists_isPrimitive_changeLevel_eq
  let N := χ.conductor
  have np : 0<N := Nat.pos_of_dvd_of_pos inc hm
  obtain ⟨j,parity⟩ := quadratic_twist_parity ψ
  obtain ⟨K,kp,th⟩ := three_lines_bound_of_LFunction_eq_zero j
  obtain ⟨c,cp,lo⟩ := gaussianMellin_lower_in_box j y
  obtain ⟨C,cn,tail⟩ := count_large_quadraticThetaTails np ψ j ep
  let E := K/(c*c)
  have ccp := OrderedRing.mul_pos cp cp
  have en : 0≤E := by dsimp only [E]; rw [Field.div_eq_mul_inv]; exact Preorder.le_of_lt (OrderedRing.mul_pos kp (Field.IsOrdered.inv_pos_iff.mpr ccp))
  refine ⟨C+E,by grind only,fun X hp => ?_⟩
  have xp : 0<(X:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hp)
  have nr : 0<(N:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr np)
  let T := Real.sqrt ((N:Real)*(X:Real))
  have sq := Real.sqrt_sq (Preorder.le_of_lt (OrderedRing.mul_pos nr xp))
  change T*T=(N:Real)*(X:Real) at sq
  have tp : 0<T := by
    have p := OrderedRing.mul_pos nr xp
    have n : 0≤T := Real.sqrt_nonneg _
    have ne : T≠0 := by intro b; rw [b,Semiring.zero_mul] at sq; grind only
    grind only
  let D := (X:Real)^(1-η/2)
  let Q := T^(2*η)
  have Dp : 0<D := Real.rpow_pos xp _
  have Qp : 0<Q := Real.rpow_pos tp _
  by_cases threshold : E<Q
  · have monot := countThrough_mono_upto (A:=QuadraticTwistHasZero χ η y)
      (B:=fun d => Q<quadraticThetaTails j ψ d T) X (fun d dp dx hd => by
        rw [←ind] at hd
        obtain ⟨prime,cls,cop,w,low,hi,zero⟩ := hd.descend hm np inc ep
        have nc := quadTwist_ne_one ψ prime (by omega) cop
        have primitive := quadTwist_isPrimitive np ψ prim prime (by omega) cop
        have w₁ : w.re≤1 := by
          by_cases one : 1≤w.re
          · exact False.elim (entireL_ne_zero (Nat.mul_pos np dp) (quadTwist ψ d prime) one zero)
          · grind only
        have qle : ((N*d:Nat):Real)≤T^2 := by
          rw [Semiring.natCast_mul]
          have bd : (d:Real)≤(X:Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr dx)
          have := OrderedRing.mul_le_mul_of_nonneg_left bd (Preorder.le_of_lt nr)
          grind only
        by_cases large : Q<quadraticThetaTails j ψ d T
        · exact large
        have small : quadraticThetaTails j ψ d T≤T^(2*η) := by change _≤Q; grind only
        rw [quadraticThetaTails_eq_twist ψ prime cls] at small
        have upper := th (Nat.mul_pos np dp) (quadTwist ψ d prime) ep primitive nc (parity _ prime cls) tp qle small zero low w₁
        have lb := lo w (by grind only) w₁ hi
        have l := OrderedRing.mul_le_mul_of_nonneg_left lb (Preorder.le_of_lt cp)
        have r := OrderedRing.mul_le_mul_of_nonneg_right lb (cNorm_nonneg (gaussianMellin j w))
        have bad := OrderedRing.mul_le_mul_of_nonneg_right (show c*c≤K/Q by grind only) (Preorder.le_of_lt Qp)
        rw [Field.div_mul_cancel (Preorder.ne_of_gt Qp)] at bad
        have lim := OrderedRing.mul_lt_mul_of_pos_right threshold ccp
        change K/(c*c)*(c*c)<Q*(c*c) at lim
        rw [Field.div_mul_cancel (Preorder.ne_of_gt ccp)] at lim
        grind only)
    have ct := tail X hp
    change countThrough (fun d => Q<quadraticThetaTails j ψ d T) X≤C*D at ct
    have ext := OrderedRing.mul_nonneg en (Preorder.le_of_lt Dp)
    change _≤(C+E)*D; grind only
  · have xone : 1≤(X:Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr hp)
    have none : 1≤(N:Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr np)
    have xb : (X:Real)≤T^2 := by have h := OrderedRing.mul_le_mul_of_nonneg_right none (Preorder.le_of_lt xp); grind only
    have power : (T^2)^η=Q := by
      rw [←Real.rpow_natCast tp 2,←Real.rpow_mul tp]; rfl
    have cmp := Real.rpow_mono_base xp xb (Preorder.le_of_lt ep)
    rw [power] at cmp
    have e₂ := Real.rpow_mono_exponent xone (show η/2≤η by grind only)
    have bound : (X:Real)^(η/2)≤E := by grind only
    have m := OrderedRing.mul_le_mul_of_nonneg_right bound (Preorder.le_of_lt Dp)
    have cancel : (X:Real)^(η/2)*D=(X:Real) := by
      dsimp only [D]; rw [←Real.rpow_add xp,show η/2+(1-η/2)=1 by grind only,
        Real.rpow_of_pos xp,Semiring.one_mul,Real.exp_log xp]
    rw [cancel] at m
    have max := countThrough_le (QuadraticTwistHasZero χ η y) X
    have ext := OrderedRing.mul_nonneg cn (Preorder.le_of_lt Dp)
    change _≤(C+E)*D; grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- Every reduced prime class lying in the prescribed congruence and coprimality
conditions contains a twist avoiding all zeros of bounded height right of β. -/
theorem exists_entireL_quadTwist_ne_zero {M a : Nat} (hm : 0<M)
    {β : Real} (y : Real) (hp : (1:Real)/2<β) (cop : a.Coprime M)
    (H : ∀ d : Nat, Near.IsPrime d → d%M=a%M → d%8=7 ∧ M.Coprime d) :
    ∃ d : Nat, ∃ hd : Near.IsPrime d, d%M=a%M ∧ ∀ χ : DirichletChar M, ∀ s : Complex,
      β≤s.re → Real.abs s.im≤y → entireL (quadTwist χ d hd) s≠0 := by
  obtain ⟨L,_,full⟩ := DirichletChar.exists_enumeration hm
  obtain ⟨r,rp,rβ,r1⟩ := common_radius (show 0<β-1/2 by grind only) (show (0:Real)<1 by grind only)
  let η := r/10
  have ep : 0<η := by dsimp [η]; grind only
  have reach : (1:Real)/2+9*η≤β := by dsimp [η]; grind only
  have small : η/2<1 := by dsimp [η]; grind only
  obtain ⟨d,hd,cls,free⟩ := exists_prime_outside_sparse_sets hm cop L (fun χ => QuadraticTwistHasZero χ η y)
    (show 0<η/2 by grind only) small (fun χ _ => zero_density_quadTwist hm χ ep y)
  refine ⟨d,hd,cls,fun χ s right hi zero => free χ (full χ) ?_⟩
  have conditions := H _ hd cls
  exact ⟨hd,conditions.1,conditions.2,s,by grind only,hi,zero⟩

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- The eventual one-sided bound for all primes in one admissible residue
class excludes zeros of every Dirichlet L-function to the right of β. -/
theorem entireL_ne_zero_of_primeError_le {M a : Nat} (hm : 0<M) {β : Real}
    (hβ : (1:Real)/2<β) (ha : a.Coprime M)
    (H : ∀ d : Nat, Near.IsPrime d → d%M=a%M → (d%8=7 ∧ M.Coprime d) ∧
      ∃ X : Real, ∀ x : Real, X≤x → primeError d M x≤x^(β-1))
    (ρ : Complex) (hρ : β<ρ.re) (χ : DirichletChar M) : entireL χ ρ≠0 := by
  obtain ⟨d,hd,cls,free⟩ := exists_entireL_quadTwist_ne_zero hm (Real.abs ρ.im) hβ ha (fun d hd cls => (H d hd cls).1)
  obtain ⟨⟨seven,cop⟩,bound⟩ := H d hd cls
  exact entireL_ne_zero_of_good_twist hm hd (by omega) cop (by grind only) ρ hρ free bound χ

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

private theorem positive_theta_tail_antitone (j : Fin 2) {c : Nat → Complex} (hc : ∀ n, cNorm (c n)≤1)
    {r R : Real} (rp : 0<r) (rr : r≤R) :
    thetaTailIntegral j c R≤thetaTailIntegral j c r := by
  obtain ⟨J,ji,jv⟩ := hasIntegralIoi_thetaTailIntegral j hc rp
  obtain ⟨K,ki,kv⟩ := hasIntegralIoi_thetaTailIntegral j hc (Preorder.lt_of_lt_of_le rp rr)
  let f (t : Real) := cNorm (gaussianTheta j c (r+t))/Real.sqrt (r+t)
  have nn (t : Real) (tp : 0<t) : 0≤f t := by
    have u : 0<r+t := by grind only
    dsimp only [f]; rw [positive_half_power u,Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (cNorm_nonneg _) (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (Real.rpow_pos u _)))
  have moved : HasIntegralIoi (fun t => ofReal (f ((R-r)+t))) K := by
    apply ki.congr_pos; intro t _
    dsimp only [f]; rw [show r+(R-r+t)=R+t by grind only]
  rw [kv,jv]
  exact nonnegative_tail_antitone (show 0≤R-r by grind only) nn ji moved

/-- For a nonprincipal primitive character, the absolute critical-line theta
integral is at most twice its tail from T⁻¹ whenever the modulus is at most T². -/
theorem thetaTailIntegral_zero_le_two_mul {q : Nat} (hq : 0<q) (χ : DirichletChar q) (prim : χ.IsPrimitive)
    (nc : χ≠1) (j : Fin 2) (parity : χ (-1)=(-1)^j.val) {T : Real} (tp : 0<T) (qt : (q:Real)≤T^2) :
    thetaTailIntegral j (fun n => χ (n:Int)) 0≤2*thetaTailIntegral j (fun n => χ (n:Int)) T⁻¹ := by
  let c (n : Nat) := χ (n:Int)
  let f (x : Real) := cNorm (gaussianTheta j c x)/Real.sqrt x
  let r := T⁻¹
  let R := (q:Real)⁻¹*r⁻¹
  have qp : 0<(q:Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hq)
  have rp : 0<r := Field.IsOrdered.inv_pos_iff.mpr tp
  have Rp : 0<R := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr qp) (Field.IsOrdered.inv_pos_iff.mpr rp)
  have rr : r≤R := by
    dsimp only [r,R]; rw [Field.inv_inv]
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right qp).mp
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right tp).mp
    have a := Field.inv_mul_cancel (Preorder.ne_of_gt tp)
    have b := Field.inv_mul_cancel (Preorder.ne_of_gt qp)
    rw [show T⁻¹*(q:Real)*T=(q:Real)*(T⁻¹*T) by grind only,
      show (q:Real)⁻¹*T*(q:Real)*T=((q:Real)⁻¹*(q:Real))*(T*T) by grind only,a,b,Semiring.mul_one,Semiring.one_mul]
    grind only
  have cb (n : Nat) : cNorm (c n)≤1 := χ.norm_le_one hq _
  let s := ofReal ((1:Real)/2)
  have half : s.re=1/2 := rfl
  have kernel (a : Nat → Complex) (w : Complex) (h : w.re=1/2) {x : Real} (xp : 0<x) :
      cNorm (cpow x (w-1)*gaussianTheta j a x)=cNorm (gaussianTheta j a x)/Real.sqrt x := by
    rw [cNorm_mul,cNorm_cpow xp,sub_re,one_re,h,positive_half_power xp,Real.rpow_of_pos xp,Real.rpow_of_pos xp,
      Field.div_eq_mul_inv (cNorm _) _,←Real.exp_neg,show (1/2-1)*Real.log x= -(1/2*Real.log x) by grind only,CommSemiring.mul_comm]
  have subst_norm (y : Real) (yp : 0<y) : (q:Real)⁻¹*y⁻¹*y⁻¹*f ((q:Real)⁻¹*y⁻¹)=f y := by
    have big := nonprincipal_level_gt_one hq χ nc
    have yp' := Field.IsOrdered.inv_pos_iff.mpr yp
    have xp := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr qp) yp'
    have identity := congrArg cNorm (primitive_theta_mellin_substitution big χ prim j parity s yp)
    rw [cNorm_mul,cNorm_mul (cpow _ (-s)*(-I)^j.val*gaussSum χ),norm_cpow_gauss_prefactor hq χ prim j half,
      Semiring.one_mul,cNorm_ofReal_nonneg (Preorder.le_of_lt (OrderedRing.mul_pos xp yp')),
      kernel _ s half xp,kernel _ (1-s) (by rw [sub_re,one_re,half]; grind only) yp,conj_theta_norm hq χ j yp] at identity
    exact identity
  have proper : LocallyIntegrableIoi (fun t => ofReal (f t)) := by
    intro a b ap ab
    let cut := a/2
    have pos : 0<cut := by dsimp [cut]; grind only
    obtain ⟨J,h,_⟩ := hasIntegralIoi_thetaTailIntegral j cb pos
    obtain ⟨I,hi⟩ := h.1 (a-cut) (b-cut) (by dsimp [cut]; grind only) (by grind only)
    let g (t : Real) := ofReal (f (cut+t))
    have translated := (show HasIntegralOn g (a+ -cut) (b+ -cut) I from hi).translate (-cut) ab
    have eq (t : Real) : g (t+ -cut)=ofReal (f t) := by dsimp only [g]; rw [show cut+(t+ -cut)=t by grind only]
    exact ⟨I,funext eq ▸ translated⟩
  obtain ⟨U,upper,uv⟩ := hasIntegralIoi_thetaTailIntegral j cb rp
  obtain ⟨V,dual,vv⟩ := hasIntegralIoi_thetaTailIntegral j cb Rp
  have split : HasIntegralIoi (fun t => ofReal (f t)) (U+V) := by
    apply hasIntegralIoi_split_inversion qp rp proper upper
    apply dual.congr_pos
    intro t ht
    change ofReal (f (R+t))=ofReal ((q:Real)⁻¹*(R+t)⁻¹*(R+t)⁻¹)*ofReal (f ((q:Real)⁻¹*(R+t)⁻¹))
    rw [←ofReal_mul,subst_norm _ (show 0<R+t by grind only)]
  have full : thetaTailIntegral j c 0=(U+V).re := by
    unfold thetaTailIntegral
    simp only [AddCommMonoid.zero_add]
    exact congrArg Complex.re split.intIoi_eq
  have cmp := positive_theta_tail_antitone j cb rp rr
  change thetaTailIntegral j c 0≤2*thetaTailIntegral j c r
  rw [full,add_re,←uv,←vv]; grind only

end RH.GRH

#print axioms RH.GRH.entireL_ne_zero_of_primeError_le
