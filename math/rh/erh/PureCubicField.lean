import erh.ERHCore
import erh.NonCMFrontier
import grh.Arithmetic

/-! The rational power basis as the actual subfield ℚ(∛2) of the Phase 1
real field, with a second embedding into the Phase 1 complex field. -/

set_option autoImplicit false
namespace RH.ERH.NonCM.PureCubic
open RH.GRH Lean.Grind Std

noncomputable def cubeRoot : Real := Real.exp (Real.log 2/3)

theorem cubeRoot_cubed : cubeRoot*cubeRoot*cubeRoot = 2 := by
  unfold cubeRoot
  rw [←Real.exp_add,←Real.exp_add, show Real.log 2/3+Real.log 2/3+Real.log 2/3 = Real.log 2 by grind only]
  exact Real.exp_log (by grind only)

private theorem ofRat_sub (a b : Rat) : Real.ofRat (a-b) = Real.ofRat a - Real.ofRat b := by
  rw [Rat.sub_eq_add_neg,Real.ofRat_add,Real.ofRat_neg,AddCommGroup.sub_eq_add_neg]

theorem cubeRoot_irrational (q : Rat) : cubeRoot ≠ Real.ofRat q := by
  intro eq
  have cube := cubeRoot_cubed
  rw [eq, ←Real.ofRat_mul, ←Real.ofRat_mul] at cube
  have rat : q*q*q = 2 := Real.ofRat_inj.mp cube
  apply no_rational_cube_two q
  grind only

private theorem linear_relation (a b : Rat) (eq : Real.ofRat a * cubeRoot = Real.ofRat b) :
    a=0 ∧ b=0 := by
  by_cases ha : a=0
  · subst a
    rw [Real.ofRat_zero,Semiring.zero_mul] at eq
    exact ⟨rfl,Real.ofRat_inj.mp eq.symm⟩
  have hn : Real.ofRat a ≠ 0 := fun h => ha (Real.ofRat_inj.mp h)
  have cancel := Field.mul_inv_cancel hn
  have e := congrArg (fun t => t*(Real.ofRat a)⁻¹) eq
  apply False.elim (cubeRoot_irrational (b/a) ?_)
  rw [Real.ofRat_div,Field.div_eq_mul_inv]
  grind only

private theorem coefficient_degenerate (a b c : Rat) (e : b*b = a*c) (f : 2*c*c = a*b) :
    b = 0 ∧ c = 0 := by
  by_cases hc : c=0
  · subst c
    have z : b*b=0 := by grind only
    exact ⟨(Field.of_mul_eq_zero z).elim id id,rfl⟩
  have triple : b*b*b = 2*c*c*c := by
    calc b*b*b = a*c*b := by rw [e]
         _ = a*b*c := by grind only
         _ = _ := by rw [←f]
  have inv := Field.mul_inv_cancel hc
  apply False.elim (no_rational_cube_two (b/c) ?_)
  rw [Field.div_eq_mul_inv]
  have t := congrArg (fun y : Rat => y*(c⁻¹*c⁻¹*c⁻¹)) triple
  grind only

noncomputable def evalReal (x : PureCubic) : Real :=
  Real.ofRat x.a + Real.ofRat x.b*cubeRoot + Real.ofRat x.c*(cubeRoot*cubeRoot)

theorem evalReal_zero_iff (x : PureCubic) : evalReal x = 0 ↔ x = zero := by
  constructor
  · intro h
    have relation : Real.ofRat (x.b*x.b-x.a*x.c)*cubeRoot =
        Real.ofRat (2*x.c*x.c-x.a*x.b) := by
      have m := congrArg (fun t : Real => (Real.ofRat x.b-Real.ofRat x.c*cubeRoot)*t) h
      have n := congrArg (fun t : Real => Real.ofRat x.c*Real.ofRat x.c*t) cubeRoot_cubed
      simp only [ofRat_sub,Real.ofRat_mul]
      change _ = 2 * Real.ofRat x.c * Real.ofRat x.c - Real.ofRat x.a * Real.ofRat x.b
      unfold evalReal at m
      grind only
    obtain ⟨s,t⟩ := linear_relation _ _ relation
    obtain ⟨b,c⟩ := coefficient_degenerate x.a x.b x.c (by grind only) (by grind only)
    rw [evalReal,b,c,Real.ofRat_zero,Semiring.zero_mul,Semiring.zero_mul,Semiring.add_zero,Semiring.add_zero] at h
    have a : x.a=0 := Real.ofRat_inj.mp h
    cases x
    simp_all [zero]
  · rintro rfl
    simp [evalReal,zero,Semiring.zero_mul,Semiring.add_zero]

theorem evalReal_add (x y : PureCubic) : evalReal (add x y) = evalReal x + evalReal y := by
  simp [evalReal,add]; grind only

theorem evalReal_sub (x y : PureCubic) : evalReal (sub x y) = evalReal x - evalReal y := by
  simp only [evalReal,sub,ofRat_sub]; grind only

theorem evalReal_mul (x y : PureCubic) : evalReal (mul x y) = evalReal x * evalReal y := by
  simp only [evalReal,mul,Real.ofRat_add,Real.ofRat_mul]
  have cube := cubeRoot_cubed
  change _ + (_ + _ + 2 * _ * _) * _ + _ = _
  have two : Real.ofRat 2 = (2:Real) := rfl
  rw [two]
  grind only

theorem evalReal_injective {x y : PureCubic} (h : evalReal x = evalReal y) : x=y := by
  have e : sub x y = zero := (evalReal_zero_iff _).mp (by rw [evalReal_sub,h,AddCommGroup.sub_self])
  cases x; cases y
  simp only [sub,zero,PureCubic.mk.injEq] at e ⊢
  grind only

def scalar (q : Rat) : PureCubic := ⟨q,0,0⟩

@[ton_fold] theorem evalReal_scalar (q : Rat) : evalReal (scalar q) = Real.ofRat q := by
  simp [evalReal,scalar,Semiring.zero_mul,Semiring.add_zero]

@[ton_fold] theorem evalReal_alpha : evalReal alpha = cubeRoot := by
  simp [alpha,evalReal,Semiring.zero_mul,Semiring.one_mul,Semiring.add_zero,AddCommMonoid.zero_add]

/-- The adjugate column for multiplication by x in the power basis. -/
def adj (x : PureCubic) : PureCubic :=
  ⟨x.a*x.a-2*x.b*x.c,2*x.c*x.c-x.a*x.b,x.b*x.b-x.a*x.c⟩

def norm (x : PureCubic) : Rat := x.a^3+2*x.b^3+4*x.c^3-6*x.a*x.b*x.c

theorem mul_adj (x : PureCubic) : mul x (adj x) = scalar (norm x) := by
  simp only [mul,adj,scalar,norm,PureCubic.mk.injEq]
  grind only

theorem norm_nonzero {x : PureCubic} (hx : x ≠ zero) : norm x ≠ 0 := by
  intro z
  have e := congrArg evalReal (mul_adj x)
  rw [evalReal_mul,evalReal_scalar,z,Real.ofRat_zero] at e
  have az : adj x = zero := (evalReal_zero_iff _).mp ((Field.of_mul_eq_zero e).resolve_left
    (fun h => hx ((evalReal_zero_iff _).mp h)))
  have es := congrArg PureCubic.c az
  have et := congrArg PureCubic.b az
  have ea := congrArg PureCubic.a az
  simp only [adj,zero] at es et ea
  obtain ⟨b,c⟩ := coefficient_degenerate x.a x.b x.c (by grind only) (by grind only)
  have sq : x.a*x.a=0 := by grind only
  have a := (Field.of_mul_eq_zero sq).elim id id
  apply hx; cases x; simp_all [zero]

def inverse (x : PureCubic) : PureCubic := mul (scalar ((norm x)⁻¹)) (adj x)

theorem evalReal_inverse {x : PureCubic} (hx : x ≠ zero) : evalReal (inverse x) = (evalReal x)⁻¹ := by
  have n := norm_nonzero hx
  have acl := congrArg evalReal (mul_adj x)
  rw [evalReal_mul,evalReal_scalar] at acl
  have nz : evalReal x ≠ 0 := fun h => hx ((evalReal_zero_iff _).mp h)
  rw [inverse,evalReal_mul,evalReal_scalar]
  have id1 := Field.mul_inv_cancel n
  have ri := congrArg Real.ofRat id1
  rw [Real.ofRat_mul,Real.ofRat_one] at ri
  have xi := Field.mul_inv_cancel nz
  grind only

/-- An actual real number is in the cubic field precisely when it has rational
coordinates in (1,∛2,(∛2)²). -/
def InField (z : Real) : Prop := ∃ x : PureCubic, evalReal x=z

theorem field_closed :
    (∀ q, InField (Real.ofRat q)) ∧ InField cubeRoot ∧
    (∀ z w, InField z → InField w → InField (z-w) ∧ InField (z*w)) ∧
    (∀ z, InField z → z ≠ 0 → InField z⁻¹) := by
  refine ⟨fun q => ⟨scalar q,evalReal_scalar q⟩,⟨alpha,evalReal_alpha⟩,?_,?_⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨⟨sub x y,evalReal_sub x y⟩,⟨mul x y,evalReal_mul x y⟩⟩
  · rintro _ ⟨x,rfl⟩ hn
    exact ⟨inverse x,evalReal_inverse (fun e => hn ((evalReal_zero_iff x).mpr e))⟩

/-- Every real subfield containing the rationals and ∛2 contains this image. -/
theorem field_minimal (S : Real → Prop) (rat : ∀ q, S (Real.ofRat q)) (gen : S cubeRoot)
    (additive : ∀ x y, S x → S y → S (x+y)) (multiplicative : ∀ x y, S x → S y → S (x*y))
    {z : Real} (hz : InField z) : S z := by
  obtain ⟨x,rfl⟩ := hz
  exact additive _ _ (additive _ _ (rat _) (multiplicative _ _ (rat _) gen))
    (multiplicative _ _ (rat _) (multiplicative _ _ gen gen))

instance : NatCast PureCubic := ⟨fun n => scalar n⟩
instance : IntCast PureCubic := ⟨fun n => scalar n⟩
instance (n : Nat) : OfNat PureCubic n := ⟨scalar n⟩
instance : Add PureCubic := ⟨add⟩
instance : Sub PureCubic := ⟨sub⟩
instance : Neg PureCubic := ⟨fun x => sub zero x⟩
instance : Mul PureCubic := ⟨mul⟩
instance : SMul Nat PureCubic := ⟨fun n x => mul (scalar n) x⟩
instance : SMul Int PureCubic := ⟨fun n x => mul (scalar n) x⟩
private def natPower (x : PureCubic) : Nat → PureCubic
  | 0 => 1
  | n+1 => mul (natPower x n) x
instance : HPow PureCubic Nat PureCubic := ⟨natPower⟩

private theorem eval_zero : evalReal (0 : PureCubic) = 0 := (evalReal_zero_iff _).mpr rfl
private theorem eval_one : evalReal (1 : PureCubic) = 1 := evalReal_scalar 1
private theorem eval_neg (x : PureCubic) : evalReal (-x) = -evalReal x := by
  rw [show -x = sub 0 x from rfl,evalReal_sub,eval_zero]; grind only

instance : CommRing PureCubic where
  add_zero x := evalReal_injective (by change evalReal (add x 0) = _; rw [evalReal_add,eval_zero,Semiring.add_zero])
  add_comm x y := evalReal_injective (by change evalReal (add x y) = evalReal (add y x); rw [evalReal_add,evalReal_add,AddCommMonoid.add_comm])
  add_assoc x y z := evalReal_injective (by change evalReal (add (add x y) z) = evalReal (add x (add y z)); simp only [evalReal_add]; grind only)
  mul_assoc x y z := evalReal_injective (by change evalReal (mul (mul x y) z) = evalReal (mul x (mul y z)); simp only [evalReal_mul]; grind only)
  mul_one x := evalReal_injective (by change evalReal (mul x 1) = _; rw [evalReal_mul,eval_one,Semiring.mul_one])
  zero_mul x := evalReal_injective (by change evalReal (mul 0 x) = _; rw [evalReal_mul,eval_zero,Semiring.zero_mul])
  mul_comm x y := evalReal_injective (by change evalReal (mul x y) = evalReal (mul y x); simp only [evalReal_mul]; grind only)
  one_mul x := evalReal_injective (by change evalReal (mul 1 x) = _; rw [evalReal_mul,eval_one,Semiring.one_mul])
  mul_zero x := evalReal_injective (by change evalReal (mul x 0) = _; rw [evalReal_mul,eval_zero,Semiring.mul_zero])
  right_distrib x y z := evalReal_injective (by
    change evalReal (mul (add x y) z) = evalReal (add (mul x z) (mul y z)); simp only [evalReal_mul,evalReal_add]; grind only)
  left_distrib x y z := evalReal_injective (by
    change evalReal (mul x (add y z)) = evalReal (add (mul x y) (mul x z)); simp only [evalReal_mul,evalReal_add]; grind only)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by apply evalReal_injective; change evalReal (scalar (n+1 : Nat)) = evalReal (add (scalar n) 1)
                     rw [evalReal_add,eval_one,evalReal_scalar,evalReal_scalar,Rat.natCast_add,Real.ofRat_add]; rfl
  neg_add_cancel x := evalReal_injective (by change evalReal (add (-x) x) = _; rw [evalReal_add,eval_neg,eval_zero]; grind only)
  sub_eq_add_neg x y := evalReal_injective (by change evalReal (sub x y) = evalReal (add x (-y)); rw [evalReal_sub,evalReal_add,eval_neg]; grind only)
  neg_zsmul n x := evalReal_injective (by
    change evalReal (mul (scalar (-n:Int)) x) = evalReal (-(mul (scalar n) x))
    rw [eval_neg,evalReal_mul,evalReal_mul,evalReal_scalar,evalReal_scalar,Rat.intCast_neg,Real.ofRat_neg]
    grind only)
  intCast_neg n := evalReal_injective (by
    change evalReal (scalar (-n:Int)) = evalReal (-(scalar n))
    rw [eval_neg,evalReal_scalar,evalReal_scalar,Rat.intCast_neg,Real.ofRat_neg])

instance : Inv PureCubic := ⟨inverse⟩
noncomputable instance : Field PureCubic := fieldOfInverse PureCubic
  (fun h => Field.zero_ne_one (α:=Real) ((eval_zero.symm.trans (congrArg evalReal h)).trans eval_one))
  (by decide +kernel)
  (fun {x} hx => evalReal_injective (by
    change evalReal (mul x (inverse x)) = _
    rw [evalReal_mul,evalReal_inverse hx,eval_one,Field.mul_inv_cancel (fun h => hx ((evalReal_zero_iff x).mp h))]))

noncomputable def omegaRoot : Complex := ⟨-1/2,Real.sqrt 3/2⟩

theorem omegaRoot_cubed : omegaRoot*omegaRoot*omegaRoot = 1 := by
  have h := Real.sqrt_sq (show (0:Real) ≤ 3 by grind only)
  apply Complex.ext <;> simp only [omegaRoot,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im] <;> grind only

noncomputable def rotatedRoot : Complex := omegaRoot*Complex.ofReal cubeRoot

theorem rotatedRoot_cubed : rotatedRoot*rotatedRoot*rotatedRoot = 2 := by
  have c := congrArg Complex.ofReal cubeRoot_cubed
  rw [Complex.ofReal_mul,Complex.ofReal_mul] at c
  have o := omegaRoot_cubed
  unfold rotatedRoot
  change _ = Complex.ofReal 2
  grind only

private noncomputable def cr (q : Rat) : Complex := Complex.ofReal (Real.ofRat q)
private theorem cr_add (x y : Rat) : cr (x+y) = cr x + cr y := by simp only [cr,Real.ofRat_add,Complex.ofReal_add]
noncomputable def evalAt (z : Complex) (x : PureCubic) := cr x.a + cr x.b*z + cr x.c*(z*z)

theorem evalAt_add (z : Complex) (x y : PureCubic) : evalAt z (x+y) = evalAt z x + evalAt z y := by
  change evalAt z (add x y) = _
  simp only [evalAt,add,cr_add]; grind only

theorem evalAt_mul (z : Complex) (root : z*z*z=2) (x y : PureCubic) :
    evalAt z (x*y) = evalAt z x * evalAt z y := by
  have cr_mul (x y : Rat) : cr (x*y) = cr x * cr y := by simp only [cr,Real.ofRat_mul,Complex.ofReal_mul]
  change evalAt z (mul x y) = _
  simp only [evalAt,mul,cr_mul,cr_add,show cr 2 = (2:Complex) from rfl]
  grind only

private theorem evalAt_zero (z : Complex) : evalAt z 0 = 0 := by
  change (0:Complex)+0*z+0*(z*z)=0
  grind only
private theorem evalAt_one (z : Complex) : evalAt z 1 = 1 := by
  change (1:Complex)+0*z+0*(z*z)=1
  grind only

/-- For each complex root, power-basis evaluation is an injective field map. -/
noncomputable def embeddingAt (z : Complex) (root : z*z*z=2) : RH.ERH.Embedding PureCubic where
  eval := evalAt z
  zero := evalAt_zero z
  one := evalAt_one z
  add := evalAt_add z
  mul := evalAt_mul z root
  injective {x y} eq := by
    by_cases e : x=y
    · exact e
    have ne : x-y ≠ 0 := by grind only
    have d := evalAt_add z (x-y) y
    rw [show x-y+y = x by grind only, eq] at d
    have zd : evalAt z (x-y) = 0 := by grind only
    have inv := congrArg (evalAt z) (Field.mul_inv_cancel ne)
    rw [evalAt_mul z root,zd,Semiring.zero_mul,evalAt_one] at inv
    exact False.elim (Field.zero_ne_one inv)

/-- The distinguished real embedding of the same field. -/
noncomputable def realComplexEmbedding : RH.ERH.Embedding PureCubic where
  eval x := Complex.ofReal (evalReal x)
  zero := congrArg Complex.ofReal eval_zero
  one := congrArg Complex.ofReal eval_one
  add x y := by change Complex.ofReal (evalReal (add x y)) = _; rw [evalReal_add,Complex.ofReal_add]
  mul x y := by change Complex.ofReal (evalReal (mul x y)) = _; rw [evalReal_mul,Complex.ofReal_mul]
  injective h := evalReal_injective (congrArg Complex.re h)

/-- Actual real and nonreal complex embeddings on the field ℚ(∛2) rule out
the central-conjugation hypothesis of the totally real/CM endpoint. -/
theorem not_central_conjugation : ¬ RH.ERH.CentralConjugation PureCubic := by
  intro central
  obtain ⟨y,H⟩ := central alpha
  have same : y=alpha := evalReal_injective (congrArg Complex.re (H realComplexEmbedding))
  subst y
  have rot := congrArg Complex.im (H (embeddingAt rotatedRoot rotatedRoot_cubed))
  have evalGen (z : Complex) : evalAt z alpha = z := by change (0:Complex)+1*z+0*(z*z) = z; grind only
  change (evalAt rotatedRoot alpha).im = -(evalAt rotatedRoot alpha).im at rot
  rw [evalGen,rotatedRoot,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re] at rot
  have positive : 0 < Real.sqrt 3 := by
    have p := Real.sqrt_nonneg 3
    have p2 := Real.sqrt_sq (show (0:Real) ≤ 3 by grind only)
    by_cases e : Real.sqrt 3 = 0
    · rw [e,Semiring.zero_mul] at p2; grind only
    · grind only
  have nonzero := OrderedRing.mul_pos (show 0 < Real.sqrt 3/2 by grind only) (Real.exp_pos (Real.log 2/3))
  change 0 < _ * cubeRoot at nonzero
  change _ * 0 + Real.sqrt 3/2*cubeRoot = -(_ * 0 + Real.sqrt 3/2*cubeRoot) at rot
  grind only

/-- The real embedding rules out an imaginary quadratic basis. The rotated
embedding rules out total reality, so neither side of the scope dichotomy applies. -/
theorem neither_totallyReal_nor_cm :
    ¬ RH.ERH.TotallyReal PureCubic ∧ ¬ ∃ u : PureCubic, RH.ERH.CMBasis u := by
  refine ⟨fun real => not_central_conjugation (fun x => ⟨x,fun φ => (real x φ).symm⟩), ?_⟩
  rintro ⟨u,H⟩
  have re := congrArg Complex.re (H.imaginary realComplexEmbedding)
  change evalReal u = -evalReal u at re
  exact H.nonzero ((evalReal_zero_iff _).mp (by grind only))

#print axioms evalReal_injective
#print axioms field_closed
#print axioms field_minimal
#print axioms embeddingAt
#print axioms not_central_conjugation
#print axioms neither_totallyReal_nor_cm
end RH.ERH.NonCM.PureCubic
