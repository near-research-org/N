import grh.Arithmetic
import grh.Scales

/-! Adelic heights over the rational base. The auxiliary scalar and each local family value
are rational. The finite-place budget is uniform in the cutoff, as in New.Heights.Heights. -/
namespace RH.GRH
open Lean.Grind Std Kernel.Operators Kernel.Ledger

noncomputable def finiteHeightAccount (p : Nat) (hp : Near.IsPrime p) : Account Rat Real where
  post q := Real.log (padicNorm p q)
  post_one := by simp [padicNorm, Real.ofRat_one, Real.log_one]
  post_mul {x y} hx hy := by
    simp only [padicNorm, primeNorm_mul hp, Real.ofRat_mul]
    exact Real.log_mul ((Real.ofRat_lt_ofRat _ _).mpr (primeNorm_pos hp hx))
      ((Real.ofRat_lt_ofRat _ _).mpr (primeNorm_pos hp hy))

/-- Zero local entries satisfy every positive norm bound. For a nonzero entry y the
finite posting is log |H y|_p. H may be chosen positive over the rational base. -/
def HeightLe (c : Real) (y : Nat → Rat) : Prop :=
  ∃ H : Rat, 0 < H ∧ ∃ (arch : Real) (localCost : Nat → Real) (start : Nat),
    Real.log (Real.ofRat H) ≤ arch ∧
    (∀ p (hp : Near.IsPrime p), y p ≠ 0 → LedgerBound (finiteHeightAccount p hp) (H * y p) (localCost p)) ∧
    ∀ M, start ≤ M → arch + listSum localCost (primesBelow M) ≤ c

namespace HeightLe
variable {c d : Real} {y z : Nat → Rat}

theorem one : HeightLe 0 (fun _ => 1) := by
  refine ⟨1, by decide, 0, fun _ => 0, 0, ?_, ?_, ?_⟩
  · rw [Real.ofRat_one, Real.log_one]; exact le_refl _
  · intro p hp _; simpa using LedgerBound.one (finiteHeightAccount p hp)
  · intro M _; rw [listSum_zero]; grind only

theorem of_le {e : Nat → Real} (loc : ∀ p (hp : Near.IsPrime p), y p ≠ 0 →
    LedgerBound (finiteHeightAccount p hp) (y p) (e p))
    (budget : ∀ M, listSum e (primesBelow M) ≤ c) : HeightLe c y := by
  refine ⟨1, by decide, 0, e, 0, ?_, ?_, ?_⟩
  · rw [Real.ofRat_one, Real.log_one]; exact le_refl _
  · simpa using loc
  · intro M _; simpa only [AddCommMonoid.zero_add] using budget M

theorem mono (hy : HeightLe c y) (budget : c ≤ d)
    (dom : ∀ p (hp : Near.IsPrime p), z p ≠ 0 → y p ≠ 0 ∧
      (finiteHeightAccount p hp).post (z p) ≤ (finiteHeightAccount p hp).post (y p)) :
    HeightLe d z := by
  obtain ⟨H, hH, a, e, s, ha, he, hs⟩ := hy
  refine ⟨H,hH,a,e,s,ha,?_,fun M hM => le_trans (hs M hM) budget⟩
  intro p hp hz
  obtain ⟨hn, hd⟩ := dom p hp hz
  have hb := (he p hp hn).covers
  have hne := Rat.ne_of_gt hH
  rw [Account.post_mul _ hne hn] at hb
  refine ⟨fun eq => (Field.of_mul_eq_zero eq).elim hne hz, ?_⟩
  rw [Account.post_mul _ hne hz]; grind only

theorem mul (hy : HeightLe c y) (hz : HeightLe d z) :
    HeightLe (c+d) (fun p => y p*z p) := by
  obtain ⟨H, hH, a, e, s, ha, he, hs⟩ := hy
  obtain ⟨K, hK, b, f, t, hb, hf, ht⟩ := hz
  refine ⟨H*K, Rat.mul_pos hH hK,a+b,fun p => e p + f p,max s t,?_,?_,?_⟩
  · rw [Real.ofRat_mul, Real.log_mul ((Real.ofRat_lt_ofRat _ _).mpr hH)
      ((Real.ofRat_lt_ofRat _ _).mpr hK)]; grind only
  · intro p hp hn
    have hy0 : y p ≠ 0 := by intro h; simp [h] at hn
    have hz0 : z p ≠ 0 := by intro h; simp [h] at hn
    rw [show H*K*(y p*z p)=(H*y p)*(K*z p) by grind only]
    exact (he p hp hy0).mul (hf p hp hz0)
  · intro M hM
    rw [listSum_add]; have := hs M (by omega); have := ht M (by omega); grind only

theorem prod {I : Type} (is : List I) (y : I → Nat → Rat) (c : I → Real)
    (hy : ∀ i ∈ is, HeightLe (c i) (y i)) :
    HeightLe (listSum c is) (fun p => (is.map fun i => y i p).prod) := by
  induction is with
  | nil => exact one
  | cons i is ih =>
    exact (hy i (by simp)).mul (ih fun j h => hy j (by simp [h]))

theorem pow (hy : HeightLe c y) (n : Nat) :
    HeightLe ((n : Real)*c) (fun p => (y p)^n) := by
  induction n with
  | zero => simpa only [Rat.pow_zero, Semiring.natCast_zero, Semiring.zero_mul] using one
  | succ n ih =>
    simpa only [Rat.pow_succ, Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul]
      using ih.mul hy

theorem nonneg (h : HeightLe c (fun _ => 1)) : 0 ≤ c := by
  obtain ⟨H,hH,a,e,s,ha,he,hs⟩ := h
  let M := max s (max H.num.natAbs H.den + 1)
  have pf := log_product_formula (M := M) (Rat.ne_of_gt hH) (by dsimp [M]; omega)
  rw [Real.abs_of_nonneg (show 0 ≤ Real.ofRat H from (Real.ofRat_le_ofRat _ _).mpr (Rat.le_of_lt hH))] at pf
  have localBound := listSum_mono (primesBelow M) (f := fun p => Real.log (padicNorm p H)) (g := e)
    (fun p hp => by simpa [finiteHeightAccount] using (he p (mem_primesBelow.mp hp).2 (show (1 : Rat) ≠ 0 by decide)).covers)
  have := hs M (by dsimp [M]; omega); grind only
end HeightLe

/-- A column change costs twice its log-index in a Gram determinant. The untwisted
determinant clears every local ratio with the same rational scalar. -/
theorem one_determinant {k h : Nat} (w : VecOver Rat h) (v : Nat → Fin k → VecOver Rat h)
    (base : Fin k → VecOver Rat h) (C : Nat → OpOver Rat k) {a δ : Real} (e : Nat → Real)
    (hbase : 0 < opDet (gram w base)) (arch : Real.log (Real.ofRat (opDet (gram w base))) ≤ a)
    (cost : ∀ M, listSum e (primesBelow M) ≤ δ)
    (localIndex : ∀ p (hp : Near.IsPrime p), opDet (C p) ≠ 0 ∧
      -e p ≤ (finiteHeightAccount p hp).post (opDet (C p)))
    (integral : ∀ p (hp : Near.IsPrime p), (finiteHeightAccount p hp).post
      (opDet (gram w (frameChange (C p) (v p)))) ≤ 0) :
    HeightLe (a+2*δ) (fun p => opDet (gram w (v p))/opDet (gram w base)) := by
  refine ⟨_,hbase,a,fun p => 2*e p,0,arch,?_,?_⟩
  · intro p hp nz
    have den := Rat.ne_of_gt hbase
    have num : opDet (gram w (v p)) ≠ 0 := by intro h; exact nz (by simp [h, Field.div_eq_mul_inv, Semiring.zero_mul])
    have clear : opDet (gram w base) * (opDet (gram w (v p)) / opDet (gram w base)) =
        opDet (gram w (v p)) := by rw [Rat.mul_comm, Field.div_mul_cancel den]
    rw [clear]
    have hi := integral p hp
    obtain ⟨hn,lb⟩ := localIndex p hp
    rw [gram_volume_factor, Account.post_mul _ (fun eq => hn (Field.of_pow_eq_zero _ _ eq)) num, Account.post_pow _ hn] at hi
    exact ⟨num, by grind only⟩
  · intro M _
    rw [listSum_scale]; have := cost M; grind only

/-- Compose the short-form, large-span and index estimates with two actual ledger postings
for the long-form product-formula argument. -/
law star_inequality {K F : Type} [Field K] [Scalar F] (A : Account K F) {x y : K}
    {d n m rem h L b b₀ gain δ logTerm budget : F}
    (hd : 0 < d) (hb : 0 < b) (hx : 0 ≤ gain) (n_le : n ≤ d)
    (big : (1-4/b^2)*d ≤ n) (crude : -(h-m*rem+L) ≤ b^2*gain)
    (idx : δ ≤ 5*d*logTerm*budget) (base : d*b₀ ≤ d*L)
    (forward : LedgerBound A (x/y) (n*(h-m*rem+L)+2*δ+d*b₀))
    (repay : LedgerBound A (y^2/x^2) (2*d*(2*L-h))) :
    m*rem ≤ 4*L+4*gain+10*logTerm*budget

#print axioms HeightLe.nonneg
#print axioms one_determinant
#print axioms star_inequality
end RH.GRH

namespace RH.GRH
open Lean.Grind Std
/-- The logarithmic potential at remaining dimension q. The offset keeps it
finite when the selected translates already span. -/
private noncomputable def coverPotential (W η q : Real) : Real :=
  5*W*(Real.log (η*W+q)-Real.log (η*W))

private theorem log_drop {x y : Real} (hx : 0<x) (hy : 0<y) :
    x-y ≤ x*(Real.log x-Real.log y) := by
  have tangent := Real.add_one_le_exp (Real.log y-Real.log x)
  rw [Ring.sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log hx,Real.exp_log hy] at tangent
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right tangent (le_of_lt hx)
  have cancel := Field.inv_mul_cancel (show x ≠ 0 by grind only)
  rw [Semiring.mul_assoc, cancel, Semiring.mul_one] at scaled
  grind only

/-- Rank-nullity for a single spread translate supplies
2 W·gain ≥ d·(q−2ηW). While q>4ηW its potential drop pays for one whole translate. -/
private theorem spread_drop {W d η q g : Real} (hW : 0<W) (hd : 0<d) (hη : 0<η)
    (far : 4*η*W < q) (bound : g ≤ q) (spread : d*(q-2*η*W) ≤ 2*W*g) :
    0<g ∧ d+coverPotential W η (q-g) ≤ coverPotential W η q := by
  have h0 := OrderedRing.mul_pos hη hW
  let x := η*W+q
  have hx : 0<x := by dsimp [x]; grind only
  have hy : 0<x-g := by dsimp [x]; grind only
  have gap : 0<q-2*η*W := by grind only
  have positive := OrderedRing.mul_pos hd gap
  have gpos : 0<g := by
    by_cases z : g ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_left z (le_of_lt hW)
      grind only
    · grind only
  have slack := OrderedRing.mul_nonneg (le_of_lt hd) (show 0≤q-4*η*W by grind only)
  have enough : d*x ≤ 5*W*g := by dsimp [x]; grind only
  have logBound := OrderedRing.mul_le_mul_of_nonneg_left (log_drop hx hy) (show 0≤5*W by grind only)
  have potential : d ≤ 5*W*(Real.log x-Real.log (x-g)) := by
    by_cases too : 5*W*(Real.log x-Real.log (x-g)) < d
    · have strict := OrderedRing.mul_lt_mul_of_pos_right too hx
      grind only
    · grind only
  refine ⟨gpos,?_⟩
  unfold coverPotential
  rw [show η*W+(q-g)=x-g by dsimp [x]; grind only]
  change d + 5*W*(Real.log (x-g)-Real.log (η*W)) ≤ 5*W*(Real.log x-Real.log (η*W))
  grind only

/-- Wolsey selection in dimension coordinates. rank t is the dimension of the span of
the chosen translates. The spread assumption is its rank-nullity formulation. It holds
for the source's subspaces by dim(F + im B) − dim F = dim V − dim B⁻¹(F).
The output has distinct indices when redundant insertions preserve the rank. -/
theorem exists_few_translates {I : Type} (rank : List I → Nat) (W : Nat) (d η : Real)
    (hW : 0<W) (hd : 0<d) (hη : 0<η)
    (empty : rank [] = 0) (cap : ∀ t, rank t ≤ W)
    (redundant : ∀ t i, i ∈ t → rank (i::t) = rank t)
    (spread : ∀ t, ∃ i, d*((W:Real)-(rank t:Real)-2*η*W) ≤
      2*(W:Real)*((rank (i::t):Real)-(rank t:Real))) :
    ∃ t : List I, t.Nodup ∧ (t.length:Real)*d ≤ 5*(W:Real)*Real.log (1+η⁻¹) ∧
      (1-4*η)*(W:Real) ≤ (rank t:Real) := by
  let w : Real := W
  let q (t : List I) : Real := w-(rank t:Real)
  let budget := 5*w*Real.log (1+η⁻¹)
  have wp : 0<w := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hW)
  have nonneg (t : List I) : 0≤q t := by
    have cr : (rank t:Real) ≤ w := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (cap t))
    dsimp [q]; grind only
  have ew := OrderedRing.mul_pos hη wp
  have run (bound : Nat) (t : List I) (hm : W-rank t ≤ bound) (ht : t.Nodup)
      (inv : (t.length:Real)*d + coverPotential w η (q t) ≤ budget) :
      ∃ s : List I, s.Nodup ∧ (s.length:Real)*d ≤ budget ∧ (1-4*η)*w ≤ (rank s:Real) := by
    induction bound generalizing t with
    | zero =>
      have eq : rank t=W := by have := cap t; omega
      have cost := inv
      simp only [q,eq,show (W:Real)=w from rfl,AddCommGroup.sub_self,coverPotential,
        AddCommMonoid.add_zero,Semiring.mul_zero] at cost
      exact ⟨t,ht,by grind only,by rw [eq]; change _ ≤ w; grind only⟩
    | succ n ih =>
      by_cases done_ : (1-4*η)*w ≤ (rank t:Real)
      · have nn := nonneg t
        have logBound := Real.log_mono_positive ew (show η*w ≤ η*w+q t by grind only)
        have amount := OrderedRing.mul_nonneg (show 0≤5*w by grind only)
          (show 0≤Real.log (η*w+q t)-Real.log (η*w) by grind only)
        unfold coverPotential at inv
        exact ⟨t,ht,by grind only,done_⟩
      · obtain ⟨i,hi⟩ := spread t
        let g : Real := (rank (i::t):Real)-(rank t:Real)
        have qstep : q (i::t) = q t-g := by dsimp [g,q]; grind only
        have tail := nonneg (i::t)
        rw [qstep] at tail
        have far : 4*η*w<q t := by dsimp [q]; grind only
        have drop := spread_drop wp hd hη far (by grind only : g≤q t) hi
        have lt : rank t < rank (i::t) := Rat.natCast_lt_natCast.mp ((Real.ofRat_lt_ofRat _ _).mp
          (show (rank t:Real) < (rank (i::t):Real) by have := drop.1; dsimp [g] at this; grind only))
        have distinct : i ∉ t := fun h => (Nat.ne_of_lt lt) (redundant t i h).symm
        apply ih (i::t) (by omega) (List.nodup_cons.mpr ⟨distinct,ht⟩)
        rw [qstep,List.length_cons,Semiring.natCast_succ]
        have := drop.2
        grind only
  apply run W [] (by omega) (by simp)
  have pos := OrderedRing.mul_pos hη wp
  have ep := Field.inv_mul_cancel (show η≠0 by grind only)
  have nz : η*w≠0 := by grind only
  have normalize : (η*w+w)/(η*w) = 1+η⁻¹ := by
    have h := Field.div_mul_cancel (x:=η*w+w) nz
    have diff : ((η*w+w)/(η*w)-(1+η⁻¹))*(η*w) = 0 := by grind only
    exact (Field.of_mul_eq_zero diff).elim (fun e => by grind only) (fun e => (nz e).elim)
  simp only [List.length_nil,Semiring.natCast_zero,Semiring.zero_mul,AddCommMonoid.zero_add,
    q,empty,show w-0 = w by grind only,coverPotential,budget]
  rw [← Real.log_div (by grind only) pos,normalize]
  exact le_refl _

#print axioms exists_few_translates
end RH.GRH

namespace RH.GRH
open Lean.Grind Std Kernel.Operators Kernel.Ledger

/-- With k completion vectors, a family z of inverse squared local sizes contributes k·g
to the height. Here the determinant-index estimate is in doubled logarithmic units. -/
theorem one_determinant_with_completion {n h : Nat} (w : VecOver Rat h)
    (v : Nat → Fin n → VecOver Rat h) (base : Fin n → VecOver Rat h) (C : Nat → OpOver Rat n)
    (z : Nat → Rat) (k : Nat) {a δ g : Real} (e : Nat → Real)
    (hz : ∀ p, z p ≠ 0) (hg : HeightLe g z)
    (hbase : 0 < opDet (gram w base)) (arch : Real.log (Real.ofRat (opDet (gram w base))) ≤ a)
    (cost : ∀ M, listSum e (primesBelow M) ≤ δ)
    (indexBound : ∀ p (hp : Near.IsPrime p), opDet (C p) ≠ 0 ∧
      -2*e p-(k:Real)*(finiteHeightAccount p hp).post (z p) ≤ 2*(finiteHeightAccount p hp).post (opDet (C p)))
    (integral : ∀ p (hp : Near.IsPrime p), (finiteHeightAccount p hp).post
      (opDet (gram w (frameChange (C p) (v p)))) ≤ 0) :
    HeightLe (a+2*δ+(k:Real)*g) (fun p => opDet (gram w (v p))/opDet (gram w base)) := by
  let b := opDet (gram w base)
  let f := fun p => opDet (gram w (v p))
  have bn : b≠0 := Rat.ne_of_gt hbase
  have zn (p) : (z p)^k ≠ 0 := fun eq => hz p (Field.of_pow_eq_zero _ _ eq)
  have priced : HeightLe (a+2*δ) (fun p => (f p/b)/(z p)^k) := by
    refine ⟨b,hbase,a,fun p => 2*e p,0,arch,?_,?_⟩
    · intro p hp nz
      have fnz : f p ≠ 0 := by intro eq; exact nz (by simp [eq, Field.div_eq_mul_inv, Semiring.zero_mul])
      have cancel := Field.div_mul_cancel (x:=f p) bn
      have e' : b*((f p/b)/(z p)^k) = f p/(z p)^k := by
        simp only [Field.div_eq_mul_inv] at cancel ⊢; grind only
      rw [e']
      have nn : f p/(z p)^k ≠ 0 := by
        have := Field.div_mul_cancel (x:=f p) (zn p)
        intro he; rw [he,Semiring.zero_mul] at this; exact fnz this.symm
      obtain ⟨nc,lower⟩ := indexBound p hp
      have hi := integral p hp
      rw [gram_volume_factor,Account.post_mul _ (fun e => nc (Field.of_pow_eq_zero _ _ e)) fnz,
        Account.post_pow _ nc] at hi
      refine ⟨nn,?_⟩
      rw [Account.post_div _ fnz (zn p),Account.post_pow _ (hz p)]
      change _ + (finiteHeightAccount p hp).post (f p) ≤ _ at hi
      grind only
    · intro M _
      rw [listSum_scale]; have := cost M; grind only
  have H := priced.mul (hg.pow k)
  simpa only [Field.div_mul_cancel (zn _), f, b] using H

#print axioms one_determinant_with_completion
end RH.GRH
