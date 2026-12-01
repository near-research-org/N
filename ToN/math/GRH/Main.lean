import Kernel
import GRH.Scales
import GRH.Background
import GRH.Pillars

/-! The public implications of grh-compact/src/New/Main.lean and src/Main.lean.
The field and its analytic interpretation are explicit throughout. -/
set_option autoImplicit false

namespace GRH
open Lean.Grind Background Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Type} [Scalar F] {A : AnalyticModel F} {P : Parameters}

local instance : Std.Associative (· * · : F → F → F) := ⟨Semiring.mul_assoc⟩
local instance : Std.Commutative (· * · : F → F → F) := ⟨CommSemiring.mul_comm⟩

private theorem nonnegPow {x : F} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind only
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hx

private theorem mulInvLeIff (a c : F) {b : F} (hb : 0 < b) : a*b⁻¹ ≤ c ↔ a ≤ c*b := by
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hb, Semiring.mul_assoc,
    Field.inv_mul_cancel (Preorder.ne_of_gt hb), Semiring.mul_one]

/-- New/Main.lean, star_inequality. A and B select y. C bounds the same y at the
same V, so both occurrences of the main height cancel with identical coefficients. -/
theorem star_inequality (Z : ProofData A P) :
    (Z.D.m:F)*Z.D.remainder ≤ Z.D.logB^2*Z.D.budget := by
  classical
  obtain ⟨_, y, δ, i, leDim, big, smallIndex, index, short⟩ := exists_family_covolumeSq_le Z.pillars
  have long := integral_forms_long Z.pillars i big index short
  have hm := OrderedRing.natCast_nonneg (R := F) (a := Z.D.m)
  have rem : Z.D.remainder ≤ (if Z.D.remainder < 0 then -Z.D.remainder else Z.D.remainder) := by
    split <;> grind only
  have mr := OrderedRing.mul_le_mul_of_nonneg_left rem hm
  have crude := Z.scales.crude
  have L := Z.scales.pos.2.2.2.2.2
  have negH : -Z.D.mainHeight ≤ (if Z.D.mainHeight < 0 then -Z.D.mainHeight else Z.D.mainHeight) := by
    split <;> grind only
  have lower : -(Z.D.mainHeight-(Z.D.m:F)*Z.D.remainder+Z.D.unitErrL) ≤ Z.D.b^2*Z.D.x^99 := by grind only
  have h99 := nonnegPow (le_of_lt Z.scales.pos.2.1) 99
  exact Std.le_trans (Scales.star_inequality_algebra Z.pillars.dim_pos Z.scales.pos.1 h99
    leDim big lower smallIndex long) Z.scales.dominance

private theorem eventually_both {p q : F → Prop} (hp : Eventually p) (hq : Eventually q) :
    Eventually (fun x => p x ∧ q x) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact ⟨if a ≤ b then b else a, fun x hx => ⟨ha x (by split at hx <;> grind only),
    hb x (by split at hx <;> grind only)⟩⟩

/-- Remove a and f/#thick explicitly. The m lower bound contributes exp(−log x/2).
Source is the final comparison in New/Main.lean, eventually_primeError_le_rpow. -/
private theorem normalized_budget (laws : DataExistence A) (Z : ProofData A P)
    (thick : 0 < (Z.D.thick:F)) (density : (Z.D.tops:F)/Z.D.logB ≤ Z.D.thick) :
    Z.D.logB^2*Z.D.budget / ((Z.D.m:F)*(Z.D.a:F)*(Z.D.thick:F)) ≤
      (totient P.N₀:F)*Z.D.logB^6/A.ops.exp (Z.D.logX/2) := by
  let D := Z.D
  have ⟨_, _, hm, ha, hb, _⟩ := Z.scales.pos
  let root := A.ops.exp (D.logX/2)
  have hp : 0 < root := laws.exp_pos _
  have hmlo := Z.admissible.m_mem.1
  rw [Z.ops_eq] at hmlo
  have dt : (D.tops:F) ≤ (D.thick:F)*D.logB := (mulInvLeIff _ _ hb).mp
    (by simpa only [Field.div_eq_mul_inv] using density)
  have both : (D.tops:F)*root ≤ (D.thick:F)*D.logB*(D.m:F) := Std.le_trans
    (OrderedRing.mul_le_mul_of_nonneg_right dt (le_of_lt hp))
    (OrderedRing.mul_le_mul_of_nonneg_left hmlo (OrderedRing.mul_nonneg (le_of_lt thick) (le_of_lt hb)))
  let weight : F := (totient P.N₀:F)*(D.a:F)*D.logB^5
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right both (show 0 ≤ weight from
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (le_of_lt ha)) (nonnegPow (le_of_lt hb) 5))
  have den := OrderedRing.mul_pos (OrderedRing.mul_pos hm ha) thick
  rw [Field.div_eq_mul_inv, mulInvLeIff _ _ den, Field.div_eq_mul_inv]
  rw [show (totient P.N₀:F)*D.logB^6*root⁻¹*((D.m:F)*(D.a:F)*(D.thick:F)) =
      ((totient P.N₀:F)*D.logB^6*((D.m:F)*(D.a:F)*(D.thick:F)))*root⁻¹ by ac_rfl]
  apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hp).mpr
  rw [ScaleData.budget, Z.admissible.f_eq, Semiring.natCast_mul]
  calc
    _ = (D.tops:F)*root*weight := by
      dsimp only [weight]; rw [show D.logB^5 = D.logB^2*D.logB^3 from Semiring.pow_add D.logB 2 3]; ac_rfl
    _ ≤ (D.thick:F)*D.logB*(D.m:F)*weight := scaled
    _ = _ := by dsimp only [weight]; rw [show D.logB^6 = D.logB^5*D.logB from Semiring.pow_succ ..]; ac_rfl

/-- New/Main.lean, eventually_primeError_le_rpow. The family and its determinant
estimates are reconstructed at the selected u before invoking (⋆). -/
theorem eventually_primeError_le_rpow (H : Analytic A) (laws : DataExistence A)
    (P : Parameters) {ε : F} (e0 : 0 < ε/6) (e1 : ε < 1/100) :
    Eventually (fun x => A.primeError P.d P.N₀ x ≤ A.rpow x (8*ε-1/2)) := by
  have ⟨seven, coprime⟩ := P.seven_coprime
  have modN := H.isPolar_primeError P.d P.N₀ P.d_prime (by have := P.N₀_pos; omega) seven coprime
  have modOne := H.isPolar_primeError P.d 1 P.d_prime (by decide) seven (Nat.coprime_one_left _)
  obtain ⟨T, window⟩ := H.exists_window_sub_mul_le modN modOne
  obtain ⟨X, both⟩ := eventually_both (laws.exists_data P ε e0 e1) (laws.log_cofinal T)
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨⟨w, data⟩, large⟩ := both x hx
  obtain ⟨Z, view⟩ := laws.estimates w
  dsimp only at data
  rw [← view] at data
  obtain ⟨zx, _, room, logB, density⟩ := data
  simp only [ScaleData.x₁, ScaleData.b, Z.ops_eq, laws.log_exp] at room logB density
  rw [← Z.admissible.tops_eq] at density
  have lx : A.ops.log x = Z.D.logX := by rw [← zx]; simp only [ScaleData.x, Z.ops_eq, laws.log_exp]
  rw [lx] at room logB large
  obtain ⟨ht, coeff⟩ := laws.window_weight Z density
  have nonneg := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := F) (a := Z.D.tops))
    (Field.IsOrdered.inv_nonneg_iff.mpr (le_of_lt ht))
  obtain ⟨u, low, high, win⟩ := window _ large ((Z.D.tops:F)/Z.D.thick)
    (by simpa only [Field.div_eq_mul_inv] using nonneg) coeff
  obtain ⟨Y, shift⟩ := laws.shift Z u low (Std.le_trans high room)
  have yx : Y.D.x = x := by simpa only [ScaleData.x, Y.ops_eq, shift.logX, Z.ops_eq] using zx
  have y₁ : Y.D.x₁ = A.ops.exp u := by simp only [ScaleData.x₁, Y.ops_eq, shift.logX₁]
  have yt : 0 < (Y.D.thick:F) := shift.thick ▸ ht
  have yd : (Y.D.tops:F)/Y.D.logB ≤ Y.D.thick := by rw [shift.tops, shift.logB, shift.thick]; exact density
  have good : A.primeError P.d P.N₀ Y.D.x₁ - ((Y.D.tops:F)/Y.D.thick)*A.primeError P.d 1 Y.D.x₁ ≤
      A.ops.exp (-(10^6*Y.D.logX)) := by simpa only [y₁, shift.tops, shift.thick, shift.logX] using win
  have bound := Scales.window_shift_division Y.scales.pos.2.2.1 Y.scales.pos.2.2.2.1 yt
    (Scales.remainder_eq Y.D Y.primeLedger) (star_inequality Y) good
  have mono := normalized_budget laws Y yt yd
  have last := laws.exponent_bound Y ε e0 e1 (by simpa only [shift.logB, shift.logX] using logB)
  rw [← yx]
  exact Std.le_trans bound (Std.le_trans (by grind only) last)

/-- grh-compact/src/Statements.lean. The modulus, character, possible principal
pole, open critical strip and trivial zeta zeros have their original quantifiers. -/
def DirichletLNonvanishingRightOfHalf (A : AnalyticModel F) := ∀ q, q ≠ 0 →
  ∀ (χ : A.Character q) s, 1/2 < s.1 → (χ ≠ A.principal q ∨ s ≠ (1,0)) → A.LFunction χ s ≠ (0,0)
def DirichletLZerosOnLine (A : AnalyticModel F) := ∀ q, q ≠ 0 → ∀ (χ : A.Character q) s,
  0 < s.1 → s.1 < 1 → A.LFunction χ s = (0,0) → s.1 = 1/2
def PrimitiveDirichletLZerosOnLine (A : AnalyticModel F) := ∀ q, q ≠ 0 →
  ∀ (χ : A.Character q), A.primitive χ → ∀ s, 0 < s.1 → s.1 < 1 → A.LFunction χ s = (0,0) → s.1 = 1/2
def RiemannZetaZerosOnLine (A : AnalyticModel F) := ∀ s, A.zeta s = (0,0) →
  (¬∃ n : Nat, s = (-2*((n:F)+1),0)) → s ≠ (1,0) → s.1 = 1/2

/-- New/Main.lean, New.grh. Transfer a putative zero to modulus 18480q, then
use Landau for every prime in its self-inverse class. -/
theorem grh_nonvanishing_right_of_half (H : Analytic A) (laws : DataExistence A)
    (expLaws : ExponentialLaws A) (C : Continuations A) : DirichletLNonvanishingRightOfHalf A := by
  intro q hq χ ρ right pole zero
  let M := 18480*q
  let a := 9240*q-1
  have hM : M ≠ 0 := by dsimp [M]; omega
  have level : q ∣ M := ⟨18480, Nat.mul_comm ..⟩
  have induced := C.LFunction_changeLevel level χ ρ hq hM pole
  rw [zero] at induced
  have van : A.LFunction (C.changeLevel level χ) ρ = (0,0) := by simpa [cmul, Semiring.zero_mul,
    AddCommMonoid.zero_add, AddCommGroup.sub_self] using induced
  have regular : A.entireL (C.changeLevel level χ) ρ = (0,0) := by
    by_cases h : C.changeLevel level χ = A.principal M
    · have away : ρ ≠ (1,0) := pole.resolve_left (fun ne => ne ((C.changeLevel_eq_one_iff level χ).mp h))
      rw [h] at van ⊢
      rw [H.entireL_principal M ρ hM away, van]
      simp [cmul, Semiring.mul_zero, AddCommMonoid.zero_add, AddCommGroup.sub_self]
    · rwa [H.entireL_nonprincipal _ h]
  let ε := Scales.epsilon ρ.1
  have ⟨e0, e1, half, before⟩ := Scales.grh_epsilon_choice right
  have unit : UnitClass a M := ⟨a, by simpa [a, M, Nat.pow_two] using Scales.unit_class_sq_mod q (by omega)⟩
  apply entireL_ne_zero_of_primeError_le H expLaws hM half unit _ ρ before _ regular
  intro d prime cls
  let P : Parameters := ⟨M, d, ⟨q, rfl⟩, prime, by omega, by rw [show M/2-1 = a by dsimp [M,a]; omega]; exact cls⟩
  refine ⟨P.seven_coprime, ?_⟩
  have he : 8*ε+1/2-1 = 8*ε-1/2 := by grind only
  rw [he]
  exact eventually_primeError_le_rpow H laws P e0 e1

private theorem centered (s : Point F) (right : ¬1/2 < s.1) (left : ¬1/2 < (reflect s).1) :
    s.1 = 1/2 := by
  apply Std.le_antisymm (Std.not_lt.mp right)
  have lo : 1-s.1 ≤ 1/2 := Std.not_lt.mp left
  have half : (1/2:F) + 1/2 = 1 := by grind only
  grind only

/-- New.zeros_on_line, including imprimitive characters and their Euler factors. -/
theorem grh_zeros_on_line (H : Analytic A) (h : DirichletLNonvanishingRightOfHalf A) :
    DirichletLZerosOnLine A := by
  intro q hq χ s hs h₁ zero
  have away : s ≠ (1,0) := fun e => by rw [e] at h₁; exact (Preorder.lt_irrefl 1 h₁)
  refine centered s (fun hr => h q hq χ s hr (.inr away) zero) fun hl => ?_
  have reflected := (H.LFunction_one_sub_eq_zero χ s hq (Preorder.ne_of_gt hs) away zero).resolve_left
    (H.gamma_ne_zero χ s hs)
  have reg : reflect s ≠ (1,0) := fun e => by have := congrArg Prod.fst e; dsimp [reflect] at this; grind only
  exact h q hq (A.inverse χ) _ hl (.inr reg) reflected

theorem grh_primitive_zeros_on_line (h : DirichletLZerosOnLine A) : PrimitiveDirichletLZerosOnLine A :=
  fun q hq χ _ => h q hq χ

private theorem numerator_zero (z w : Point F) (hw : w ≠ (0,0)) (h : cdiv z w = (0,0)) :
    z = (0,0) := by
  obtain ⟨a,b⟩ := z
  obtain ⟨c,d⟩ := w
  have n : c^2+d^2 ≠ 0 := by
    have h1 := OrderedRing.sq_nonneg (a := c)
    have h2 := OrderedRing.sq_nonneg (a := d)
    intro h
    have hc : c^2 = 0 := by grind only
    have hd : d^2 = 0 := by grind only
    rw [Semiring.pow_two] at hc hd
    exact hw (Prod.ext ((Field.of_mul_eq_zero hc).elim id id) ((Field.of_mul_eq_zero hd).elim id id))
  have inv := Field.mul_inv_cancel n
  have re := congrArg Prod.fst h
  have im := congrArg Prod.snd h
  dsimp [cdiv, cmul] at re im
  rw [Field.div_eq_mul_inv] at re im
  apply Prod.ext <;> dsimp <;> grind only

/-- New.zeta_zeros_on_line. At q=1 the principal L-function equals zeta. Removing the
Gamma poles handles the entire left half-plane, including the imaginary axis. -/
theorem riemann_hypothesis (C : Continuations A) (h : DirichletLNonvanishingRightOfHalf A) :
    RiemannZetaZerosOnLine A := by
  intro s zero nontrivial away
  have reg : s ≠ (0,0) := fun e => by
    rw [e, C.zeta_zero] at zero
    have h₀ := congrArg Prod.fst zero
    grind only
  have gamma : C.gammaR s ≠ (0,0) := fun hγ => by
    obtain ⟨n, e⟩ := (C.gamma_zero_iff s).mp hγ
    cases n with
    | zero => exact reg (by simpa [Semiring.natCast_zero, Semiring.mul_zero] using e)
    | succ n => exact nontrivial ⟨n, by simpa [Semiring.natCast_succ] using e⟩
  refine centered s (fun hr => h 1 (by decide) (A.principal 1) s hr (.inr away) (C.levelOne s ▸ zero)) fun hl => ?_
  rw [C.zeta_quotient s reg] at zero
  have reflected := (C.completed_one_sub s).trans (numerator_zero _ _ gamma zero)
  have rreg : reflect s ≠ (0,0) := fun e => by have := congrArg Prod.fst e; grind only
  have raway : reflect s ≠ (1,0) := by
    intro e
    have re := congrArg Prod.fst e
    have im := congrArg Prod.snd e
    apply reg; apply Prod.ext <;> dsimp [reflect] at * <;> grind only
  have van : A.zeta (reflect s) = (0,0) := by
    rw [C.zeta_quotient _ rreg, reflected]
    simp [cdiv, cmul, Semiring.zero_mul, AddCommMonoid.zero_add, AddCommGroup.sub_self, Field.div_eq_mul_inv]
  exact h 1 (by decide) (A.principal 1) _ hl (.inr raway) (C.levelOne _ ▸ van)

/-- Public theorem inputs for the five names in grh-compact/src/Main.lean. -/
structure Interpretation (F : Type) [Scalar F] extends BackgroundBundle F where
  dataExistence : DataExistence model
  exponentials : ExponentialLaws model
  continuation : Continuations model

namespace Interpretation
variable (I : Interpretation F)
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf I.model :=
  grh_nonvanishing_right_of_half I.analytic I.dataExistence I.exponentials I.continuation
theorem LFunction_eq_zero_re : DirichletLZerosOnLine I.model :=
  grh_zeros_on_line I.analytic I.LFunction_ne_zero_of_half_lt_re
theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine I.model :=
  grh_primitive_zeros_on_line I.LFunction_eq_zero_re
theorem riemannHypothesis : RiemannZetaZerosOnLine I.model :=
  riemann_hypothesis I.continuation I.LFunction_ne_zero_of_half_lt_re
theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine I.model := I.riemannHypothesis
end Interpretation

/-! ## Grand RH in unitary normalization
Here E(v) is the error at x = exp(v). A new automorphic construction must identify a
transform whose residues see the zeros of each representation π and its dual. The
GL(1) construction supplies these transforms by quadratic twists, uses m powers of a
tame U(1) character, and compares one covolume by a unitary seesaw and a product formula.
The conditions below state a sufficient GL(2) extension. -/
structure ChainScale₂ (F : Type) where
  (m a tops thick f : Nat)
  logB : F

/-- The arithmetic and analytic obligations of a candidate quaternionic construction.
A test indexes an error E, an auxiliary error E₁, and a residue that detects a zero.
The scalar comparison accounts for the 1/m saving and the selectable polar window. -/
structure GrandRHLiftObstruction (A : AnalyticModel F) where
  Rep : Type
  dual : Rep → Rep
  L : Rep → Point F → Point F
  Test : Rep → Type
  (E E₁ : ∀ π, Test π → F → F)
  (residue auxResidue : ∀ π, Test π → Point F → Point F)
  polar : ∀ π i, Polar A (E π i) (residue π i) ∧ Polar A (E₁ π i) (auxResidue π i)
  detect : ∀ π ρ β, 1/2 < β → β < ρ.1 → L π ρ = (0,0) → ∃ i : Test π,
    residue π i ρ ≠ (0,0) ∧ ∀ x, β < x → 0 ≤ (residue π i (x,0)).1
  reflection : ∀ π s, 0 < s.1 → s.1 < 1 → L π s = (0,0) → L (dual π) (reflect s) = (0,0)
  chain : ∀ π, Test π → F → ChainScale₂ F → Prop
  scales : ∀ π i ε, 0 < ε/6 → ε < 1/100 → Eventually fun v =>
    ∃ c : ChainScale₂ F, chain π i v c ∧ A.ops.exp (v/2) ≤ c.m ∧
    0 < (c.m:F) ∧ 0 < (c.a:F) ∧ 0 < (c.thick:F) ∧ (c.tops:F)/c.thick ≤ A.ops.exp (10^6*v) ∧
    c.logB = A.ops.exp (ε*v) ∧
    ((c.f:F)*(c.a:F)*c.logB^5)/((c.m:F)*(c.a:F)*(c.thick:F)) +
      A.ops.exp (-(10^6*v)) ≤ A.ops.exp ((8*ε-1/2)*v)

/-- (⋆₂), on the same chain for every eligible second scale. The arithmetic content
is an upper bound on a *signed* two-scale remainder, before division by m a #thick. -/
def Star₂ (G : GrandRHLiftObstruction A) : Prop :=
  ∀ π i v c, G.chain π i v c → ∀ u, 10^6*v ≤ u → u ≤ (10^6*v)^2 →
    (c.m:F)*((c.a:F)*((c.thick:F)*(G.E π i v-G.E π i u)+(c.tops:F)*G.E₁ π i u)) ≤
      (c.f:F)*(c.a:F)*c.logB^5

theorem grand_rh_of_gl2_theta_chain (H : Analytic A) (G : GrandRHLiftObstruction A) (star : Star₂ G) :
    ∀ π s, 0 < s.1 → s.1 < 1 → G.L π s = (0,0) → s.1 = 1/2 := by
  have exclude (π : G.Rep) (ρ : Point F) (right : 1/2 < ρ.1) : G.L π ρ ≠ (0,0) := by
    intro zero
    let ε := Scales.epsilon ρ.1
    let β := 8*ε+1/2
    obtain ⟨e0,e1,hβ,hρ⟩ := Scales.grh_epsilon_choice right
    obtain ⟨i, visible, sign⟩ := G.detect π ρ β hβ hρ zero
    obtain ⟨T, window⟩ := H.exists_window_sub_mul_le (G.polar π i).1 (G.polar π i).2
    have large : Eventually (fun v : F => T ≤ 10^6*v) := ⟨T/(10^6), fun v hv => by grind only⟩
    obtain ⟨V, both⟩ := eventually_both (G.scales π i ε e0 e1) large
    apply visible
    apply H.landau (G.polar π i).1 (by dsimp [β]; grind only) sign _ ρ hρ
    refine ⟨V, fun v hv => ?_⟩
    obtain ⟨⟨c, data, _, hm, ha, ht, coeff, _, last⟩, level⟩ := both v hv
    have nn := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := F) (a := c.tops))
      (le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ht))
    obtain ⟨u,lo,hi,win⟩ := window _ level ((c.tops:F)/c.thick)
      (by simpa only [Field.div_eq_mul_inv] using nn) coeff
    have w := Scales.window_shift_division hm ha ht rfl (star π i v c data u lo hi) win
    have ex : (β-1)*v = (8*ε-1/2)*v := by dsimp [β]; grind only
    rw [ex]
    exact Std.le_trans w last
  intro π s h0 h1 zero
  exact centered s (fun hr => exclude π s hr zero) (fun hl => exclude _ _ hl (G.reflection π s h0 h1 zero))

#print axioms star_inequality
#print axioms eventually_primeError_le_rpow
#print axioms grh_nonvanishing_right_of_half
#print axioms grh_zeros_on_line
#print axioms grh_primitive_zeros_on_line
#print axioms riemann_hypothesis
#print axioms Interpretation.riemannHypothesis
#print axioms Interpretation.riemannZeta_eq_zero_re
#print axioms Interpretation.LFunction_ne_zero_of_half_lt_re
#print axioms Interpretation.LFunction_eq_zero_re
#print axioms Interpretation.LFunction_eq_zero_re_of_isPrimitive
#print axioms grand_rh_of_gl2_theta_chain

end GRH
