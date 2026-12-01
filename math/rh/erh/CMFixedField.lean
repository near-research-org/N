import erh.ERHCore

/-! Extending an arbitrary complex embedding of the real fixed elements across
the quadratic CM basis proves total reality of the fixed field in its own right. -/

set_option autoImplicit false
namespace RH.ERH
open Lean.Grind RH.GRH
universe u

/-- The quadratic formula over the Cauchy complex field needs only real square roots. -/
theorem complex_square_root (z : Complex) : ∃ q : Complex, q*q = z := by
  let r := Complex.cNorm z
  have h := Complex.coordinates_le_cNorm z
  change (-r ≤ z.re ∧ z.re ≤ r) ∧ _ at h
  let a := Real.sqrt ((r+z.re)/2)
  let b := Real.sqrt ((r-z.re)/2)
  have h2 : (2:Real) ≠ 0 := by grind only
  have aa : (a*a)*2 = r+z.re := by
    rw [show a*a = (r+z.re)/2 from Real.sqrt_sq (by grind only)]
    exact Field.div_mul_cancel h2
  have bb : (b*b)*2 = r-z.re := by
    rw [show b*b = (r-z.re)/2 from Real.sqrt_sq (by grind only)]
    exact Field.div_mul_cancel h2
  have rr := Complex.cNorm_sq z
  change r*r = z.re^2 + z.im^2 at rr
  have squares : ((a*a)*2)*((b*b)*2) = (r+z.re)*(r-z.re) := by rw [aa,bb]
  have zero : (2*a*b-z.im)*(2*a*b+z.im) = 0 := by grind only
  rcases Field.of_mul_eq_zero zero with e|e
  · exact ⟨⟨a,b⟩, Complex.ext (by change a*a-b*b=_; grind only)
      (by change a*b+b*a=_; grind only)⟩
  · exact ⟨⟨a,-b⟩, Complex.ext (by change a*a-(-b)*(-b)=_; grind only)
      (by change a*(-b)+(-b)*a=_; grind only)⟩

variable {K : Type u} [Field K]

namespace RealAtAll

theorem zero : RealAtAll (0 : K) := fun φ => by
  rw [φ.zero]; apply Complex.ext <;> simp [Complex.conj, AddCommGroup.neg_zero]

theorem one : RealAtAll (1 : K) := fun φ => by
  rw [φ.one]; apply Complex.ext <;> simp [Complex.conj, AddCommGroup.neg_zero]

theorem add {a b : K} (ha : RealAtAll a) (hb : RealAtAll b) : RealAtAll (a+b) := fun φ => by
  rw [φ.add, Complex.conj_add, ha φ, hb φ]

theorem mul {a b : K} (ha : RealAtAll a) (hb : RealAtAll b) : RealAtAll (a*b) := fun φ => by
  rw [φ.mul, Complex.conj_mul, ha φ, hb φ]

theorem sub {a b : K} (ha : RealAtAll a) (hb : RealAtAll b) : RealAtAll (a-b) := fun φ => by
  have e := φ.add (a-b) b
  rw [show a-b+b=a by grind only] at e
  have ce := congrArg Complex.conj e
  rw [Complex.conj_add, ha φ, hb φ] at ce
  grind only

/-- Closure under inverse completes the subfield test for the fixed elements. -/
theorem inv {a : K} (ha : RealAtAll a) : RealAtAll a⁻¹ := by
  by_cases zeroA : a = 0
  · rw [zeroA, Field.inv_zero]; exact zero
  intro φ
  have prod := φ.mul a a⁻¹
  rw [Field.mul_inv_cancel zeroA, φ.one] at prod
  have cprod := congrArg Complex.conj prod
  rw [Complex.conj_mul, ha φ] at cprod
  have cOne : Complex.conj 1 = 1 := by
    apply Complex.ext <;> simp [Complex.conj, AddCommGroup.neg_zero]
  rw [cOne] at cprod
  have h : φ.eval a ≠ 0 := fun e => zeroA (φ.injective (e.trans φ.zero.symm))
  grind only [Field.mul_inv_cancel h]

end RealAtAll


/-- A unital ring map from the fixed elements to the complex numbers.
The subtype domain makes this definition independent of any choice of
a separate number-field presentation for the coefficient field. -/
structure FixedEmbedding (K : Type u) [Field K] where
  eval : {a : K // RealAtAll a} → Complex
  zero : eval ⟨0, RealAtAll.zero⟩ = 0
  one : eval ⟨1, RealAtAll.one⟩ = 1
  add : ∀ a b, eval ⟨a.val+b.val, RealAtAll.add a.property b.property⟩ = eval a + eval b
  mul : ∀ a b, eval ⟨a.val*b.val, RealAtAll.mul a.property b.property⟩ = eval a * eval b

/-- Every embedding of the fixed elements extends along the quadratic basis.
Consequently all of its values are real, even when the embedding was given
independently of the ambient field. -/
theorem CMBasis.extend_embedding {u : K} (basis : CMBasis u) (ψ : FixedEmbedding K) :
    ∃ φ : Embedding K, ∀ a : {x : K // RealAtAll x}, φ.eval a.val = ψ.eval a := by
  classical
  have ru2 : RealAtAll (u*u) := fun φ => by
    rw [φ.mul, Complex.conj_mul, basis.imaginary]; grind only
  let d := ψ.eval ⟨u*u,ru2⟩
  obtain ⟨q,hq⟩ := complex_square_root d
  let fixed := {a : K // RealAtAll a}
  have reps (x : K) : ∃ ab : fixed × fixed, x = ab.1.val + ab.2.val*u := by
    obtain ⟨a,b,ha,hb,hx⟩ := basis.spans x
    exact ⟨(⟨a,ha⟩, ⟨b,hb⟩), hx⟩
  let coeff (x : K) := (reps x).choose
  let f (x : K) := ψ.eval (coeff x).1 + ψ.eval (coeff x).2 * q
  have read (a b : fixed) : f (a.val+b.val*u) = ψ.eval a + ψ.eval b*q := by
    let pair := coeff (a.val+b.val*u)
    have rep : a.val+b.val*u = pair.1.val+pair.2.val*u := (reps _).choose_spec
    have eq := basis.independent (RealAtAll.sub a.property pair.1.property)
      (RealAtAll.sub b.property pair.2.property) (by grind only)
    have ha : pair.1 = a := Subtype.ext (by have := eq.1; grind only)
    have hb : pair.2 = b := Subtype.ext (by have := eq.2; grind only)
    change ψ.eval pair.1 + ψ.eval pair.2*q = _
    rw [ha,hb]
  have restrict (a : fixed) : f a.val = ψ.eval a := by
    have h := read a ⟨0,RealAtAll.zero⟩
    simpa only [ψ.zero, Semiring.zero_mul, Semiring.add_zero] using h
  have f0 := (restrict ⟨0,RealAtAll.zero⟩).trans ψ.zero
  have f1 := (restrict ⟨1,RealAtAll.one⟩).trans ψ.one
  let add (a b : fixed) : fixed := ⟨a.val+b.val,RealAtAll.add a.property b.property⟩
  let mul (a b : fixed) : fixed := ⟨a.val*b.val,RealAtAll.mul a.property b.property⟩
  have fa (x y : K) : f (x+y) = f x+f y := by
    obtain ⟨⟨a,b⟩,rfl⟩ := reps x
    obtain ⟨⟨c,e⟩,rfl⟩ := reps y
    rw [show a.val+b.val*u+(c.val+e.val*u)=(add a c).val+(add b e).val*u by dsimp [add]; grind only,
      read,read,read,ψ.add,ψ.add]
    grind only
  have fm (x y : K) : f (x*y) = f x*f y := by
    obtain ⟨⟨a,b⟩,rfl⟩ := reps x
    obtain ⟨⟨c,e⟩,rfl⟩ := reps y
    let dK : fixed := ⟨u*u,ru2⟩
    have rep : (a.val+b.val*u)*(c.val+e.val*u) =
        (add (mul a c) (mul (mul b e) dK)).val + (add (mul a e) (mul b c)).val*u := by
      dsimp [add,mul,dK]; grind only
    rw [rep,read,read,read,ψ.add,ψ.add,ψ.mul,ψ.mul,ψ.mul,ψ.mul,ψ.mul]
    change _ + _ * d + _ = _
    grind only
  have inj {x y : K} (e : f x = f y) : x = y := by
    by_cases h : x-y = 0
    · grind only
    · have hz := fa (x-y) y
      rw [show x-y+y=x by grind only, e] at hz
      have he : f (x-y) = 0 := by grind only
      have hm := fm (x-y) (x-y)⁻¹
      rw [Field.mul_inv_cancel h, f1, he, Semiring.zero_mul] at hm
      exact (Field.zero_ne_one hm.symm).elim
  exact ⟨⟨f,inj,f0,f1,fa,fm⟩,restrict⟩

theorem CMBasis.fixed_totally_real {u : K} (basis : CMBasis u) (ψ : FixedEmbedding K)
    (a : {x : K // RealAtAll x}) : Complex.conj (ψ.eval a) = ψ.eval a := by
  obtain ⟨φ,r⟩ := basis.extend_embedding ψ
  rw [← r]
  exact a.property φ

/-- A presentation of the fixed subfield by any field F with the given image. -/
structure FixedFieldModel (F : Type u) (K : Type u) [Field F] [Field K] where
  inc : F → K
  injective : ∀ {a b}, inc a = inc b → a = b
  zero : inc 0 = 0
  one : inc 1 = 1
  add : ∀ a b, inc (a+b) = inc a + inc b
  mul : ∀ a b, inc (a*b) = inc a * inc b
  range : ∀ x, RealAtAll x ↔ ∃ a, inc a = x

/-- In any field presentation the coefficient field is totally real for
every one of its complex embeddings. The extension of embeddings is proved
here and supplies the quantifier over that field's own embeddings. -/
theorem CMBasis.totallyReal_fixed_model {u : K} (basis : CMBasis u)
    {F : Type _} [Field F] (M : FixedFieldModel F K) : TotallyReal F := by
  classical
  let pull (a : {x : K // RealAtAll x}) : F := ((M.range a.val).mp a.property).choose
  have hpull (a : {x : K // RealAtAll x}) : M.inc (pull a) = a.val :=
    ((M.range a.val).mp a.property).choose_spec
  intro a φ
  let ψ : FixedEmbedding K := {
    eval := fun t => φ.eval (pull t)
    zero := by rw [show pull ⟨0,_⟩ = 0 from M.injective ((hpull _).trans M.zero.symm), φ.zero]
    one := by rw [show pull ⟨1,_⟩ = 1 from M.injective ((hpull _).trans M.one.symm), φ.one]
    add := fun t s => by
      rw [← φ.add]; apply congrArg φ.eval; apply M.injective; rw [M.add, hpull, hpull, hpull]
    mul := fun t s => by
      rw [← φ.mul]; apply congrArg φ.eval; apply M.injective; rw [M.mul, hpull, hpull, hpull] }
  let t := (⟨M.inc a, (M.range _).mpr ⟨a,rfl⟩⟩ : {x : K // RealAtAll x})
  have e : pull t = a := M.injective (hpull t)
  simpa only [ψ,e] using basis.fixed_totally_real ψ t

end RH.ERH

