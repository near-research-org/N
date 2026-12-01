import Kernel.Tactic

set_option autoImplicit false

namespace Kernel.Operators

abbrev Vec (h : Nat) := Fin h → Rat
abbrev Op (h : Nat) := Fin h → Fin h → Rat

/-- Sum in increasing index order, including the empty sum in dimension zero. -/
def finSum : {h : Nat} → Vec h → Rat
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

variable {h : Nat}

def vecAdd (u v : Vec h) : Vec h := fun i => u i + v i
def vecSub (u v : Vec h) : Vec h := fun i => u i - v i
def vecScale (c : Rat) (v : Vec h) : Vec h := fun i => c * v i
def constVec (c : Rat) : Vec h := fun _ => c
def vecZero : Vec h := constVec 0

def opMulVec (A : Op h) (v : Vec h) : Vec h := fun i => finSum (fun j => A i j * v j)
def opComp (A B : Op h) : Op h := fun i j => finSum (fun k => A i k * B k j)
def opId : Op h := fun i j => if i = j then 1 else 0

def wDot (w u v : Vec h) : Rat := finSum (fun i => w i * u i * v i)
def AllNonneg (w : Vec h) : Prop := ∀ i, 0 ≤ w i
def AllPos (w : Vec h) : Prop := ∀ i, 0 < w i

def IsSelfAdjoint (w : Vec h) (T : Op h) : Prop :=
  ∀ u v, wDot w (opMulVec T u) v = wDot w u (opMulVec T v)

def IsInvolution (W : Op h) : Prop := ∀ v, opMulVec W (opMulVec W v) = v
def OpCommute (A B : Op h) : Prop :=
  ∀ v, opMulVec A (opMulVec B v) = opMulVec B (opMulVec A v)

/-- Eigenspace membership includes zero, so it is preserved even by singular operators. -/
def IsEigenvec (T : Op h) (lam : Rat) (v : Vec h) : Prop := opMulVec T v = vecScale lam v

theorem finSum_congr {f g : Vec h} (eq : ∀ i, f i = g i) : finSum f = finSum g :=
  congrArg finSum (funext eq)

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, Rat.zero_add]

theorem finSum_add (f g : Vec h) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction h with
  | zero => simp only [finSum, Rat.zero_add]
  | succ h ih =>
    simp only [finSum, ih (fun i => f i.succ) (fun i => g i.succ)]
    grind only

theorem finSum_scale (c : Rat) (f : Vec h) : finSum (fun i => c * f i) = c * finSum f := by
  induction h with
  | zero => simp only [finSum, Rat.mul_zero]
  | succ h ih =>
    simp only [finSum, ih (fun i => f i.succ), Rat.mul_add]

theorem finSum_nonneg {f : Vec h} (hf : AllNonneg f) : 0 ≤ finSum f := by
  induction h with
  | zero => change (0 : Rat) ≤ 0; decide
  | succ h ih => exact Rat.add_nonneg (hf 0) (ih fun i => hf i.succ)

theorem finSum_eq_zero_iff_of_nonneg {f : Vec h} (hf : AllNonneg f) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · induction h with
    | zero => exact fun _ i => Fin.elim0 i
    | succ h ih =>
      intro hz
      let tail : Vec h := fun i => f i.succ
      have ht : AllNonneg tail := fun i => hf i.succ
      change f 0 + finSum tail = 0 at hz
      have ht0 := finSum_nonneg ht
      have h0 := hf 0
      exact Fin.cases (by grind only) (ih ht (by grind only))
  · intro hz
    exact (finSum_congr hz).trans (finSum_zero h)

theorem finSum_swap {k : Nat} (f : Fin h → Fin k → Rat) :
    finSum (fun i => finSum (f i)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction h with
  | zero => simp only [finSum, finSum_zero]
  | succ h ih =>
    simp only [finSum, finSum_add, ih (fun i j => f i.succ j)]

private theorem finSum_single (f : Vec h) (i : Fin h) :
    finSum (fun j => if i = j then f j else 0) = f i := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · have hzero (j : Fin h) : (0 : Fin (h + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp [finSum, hzero, finSum_zero, Rat.add_zero]
    · simp [finSum, Fin.succ_ne_zero, ih (fun j => f j.succ) k, Rat.zero_add]

theorem opId_mulVec (v : Vec h) : opMulVec opId v = v := by
  funext i
  apply Eq.trans _ (finSum_single v i)
  apply finSum_congr
  intro j
  by_cases eq : i = j <;> simp [opId, eq]

theorem opComp_mulVec (A B : Op h) (v : Vec h) :
    opMulVec (opComp A B) v = opMulVec A (opMulVec B v) := by
  funext i
  unfold opMulVec opComp
  calc
    _ = finSum (fun j => finSum (fun k => v j * (A i k * B k j))) := by
      apply finSum_congr
      intro j
      rw [finSum_scale, Rat.mul_comm]
    _ = finSum (fun k => finSum (fun j => v j * (A i k * B k j))) := finSum_swap _
    _ = _ := by
      apply finSum_congr
      intro k
      rw [← finSum_scale]
      exact finSum_congr fun j => by grind only

theorem opMulVec_add (T : Op h) (u v : Vec h) :
    opMulVec T (vecAdd u v) = vecAdd (opMulVec T u) (opMulVec T v) := by
  funext i
  simp only [opMulVec, vecAdd, Rat.mul_add, finSum_add]

theorem opMulVec_scale (T : Op h) (c : Rat) (v : Vec h) :
    opMulVec T (vecScale c v) = vecScale c (opMulVec T v) := by
  funext i
  simp only [opMulVec, vecScale, ← finSum_scale]
  exact finSum_congr fun j => by grind only

theorem wDot_symm (w u v : Vec h) : wDot w u v = wDot w v u :=
  finSum_congr fun i => by grind only

theorem wDot_add_left (w u v z : Vec h) :
    wDot w (vecAdd u v) z = wDot w u z + wDot w v z := by
  simp only [wDot, vecAdd, Rat.mul_add, Rat.add_mul, finSum_add]

theorem wDot_scale_left (w : Vec h) (c : Rat) (u v : Vec h) :
    wDot w (vecScale c u) v = c * wDot w u v := by
  unfold wDot vecScale
  rw [← finSum_scale]
  exact finSum_congr fun i => by grind only

theorem wDot_add_right (w u v z : Vec h) :
    wDot w u (vecAdd v z) = wDot w u v + wDot w u z := by
  rw [wDot_symm w u, wDot_add_left, wDot_symm w v, wDot_symm w z]

theorem wDot_scale_right (w : Vec h) (c : Rat) (u v : Vec h) :
    wDot w u (vecScale c v) = c * wDot w u v := by
  rw [wDot_symm w u, wDot_scale_left, wDot_symm w v]

theorem wDot_zero_right (w u : Vec h) : wDot w u vecZero = 0 := by
  simp only [wDot, vecZero, constVec, Rat.mul_zero, finSum_zero]

private theorem weighted_square_nonneg {a : Rat} (ha : 0 ≤ a) (x : Rat) : 0 ≤ a*x*x := by
  ton_nonneg

theorem wDot_self_nonneg {w : Vec h} (hw : AllNonneg w) (v : Vec h) : 0 ≤ wDot w v v :=
  finSum_nonneg fun i => weighted_square_nonneg (hw i) (v i)

theorem wDot_self_eq_zero_iff {w : Vec h} (hw : AllPos w) (v : Vec h) :
    wDot w v v = 0 ↔ ∀ i, v i = 0 := by
  unfold wDot
  rw [finSum_eq_zero_iff_of_nonneg (fun i => weighted_square_nonneg (Rat.le_of_lt (hw i)) (v i))]
  constructor
  · intro hz i
    have pos := hw i
    have zero := hz i
    simp only [Rat.mul_eq_zero] at zero
    grind only
  · intro hz i
    simp [hz i]

/-- The seminorm may have a radical when some weights vanish. In that case its
    null vectors are orthogonal to every vector, without dividing by their norm. -/
private theorem wDot_of_null {w u v : Vec h} (hw : AllNonneg w) (hn : wDot w v v = 0) :
    wDot w u v = 0 := by
  have he := (finSum_eq_zero_iff_of_nonneg (fun i => weighted_square_nonneg (hw i) (v i))).mp hn
  apply Eq.trans _ (finSum_zero h)
  apply finSum_congr
  intro i
  have hz := he i
  simp only [Rat.mul_eq_zero] at hz
  rcases hz with (hz | hz) | hz <;> simp [hz]

theorem wDot_cauchy_schwarz {w : Vec h} (hw : AllNonneg w) (u v : Vec h) :
    wDot w u v * wDot w u v ≤ wDot w u u * wDot w v v := by
  let a := wDot w u u
  let b := wDot w u v
  let d := wDot w v v
  change b * b ≤ a * d
  have hd : 0 ≤ d := wDot_self_nonneg hw v
  by_cases hzero : d = 0
  · have hb : b = 0 := wDot_of_null hw hzero
    rw [hzero, hb, Rat.mul_zero, Rat.mul_zero]
    decide
  · have hdpos : 0 < d := by grind only
    have hnorm := wDot_self_nonneg hw (vecAdd (vecScale d u) (vecScale (-b) v))
    simp only [wDot_add_left, wDot_add_right, wDot_scale_left, wDot_scale_right,
      wDot_symm w v u] at hnorm
    change 0 ≤ d * (d * a + -b * b) + -b * (d * b + -b * d) at hnorm
    apply Classical.byContradiction
    intro hlt
    have hg : 0 < b*b - a*d := by grind only
    have hp := Rat.mul_pos hdpos hg
    grind only

theorem selfAdjoint_eigenvecs_orthog {w u v : Vec h} {T : Op h} {lam mu : Rat}
    (hAdj : IsSelfAdjoint w T) (hu : IsEigenvec T lam u) (hv : IsEigenvec T mu v)
    (hne : lam ≠ mu) : wDot w u v = 0 := by
  have eq := hAdj u v
  rw [hu, hv, wDot_scale_left, wDot_scale_right] at eq
  have hz : (lam - mu) * wDot w u v = 0 := by grind only
  rcases Rat.mul_eq_zero.mp hz with hd | hd
  · exact False.elim (hne (by grind only))
  · exact hd

theorem commute_preserves_eigenspace {A B : Op h} {lam : Rat} {v : Vec h}
    (hc : OpCommute A B) (hv : IsEigenvec A lam v) : IsEigenvec A lam (opMulVec B v) := by
  unfold IsEigenvec
  rw [hc v, hv, opMulVec_scale]

/-- The two projectors are (I + W)/2 and (I - W)/2. -/
theorem involution_decomp {w : Vec h} {W : Op h} (hAdj : IsSelfAdjoint w W)
    (hInv : IsInvolution W) (v : Vec h) :
    ∃ plus minus : Vec h, v = vecAdd plus minus ∧ IsEigenvec W 1 plus ∧
      IsEigenvec W (-1) minus ∧ wDot w plus minus = 0 := by
  let image := opMulVec W v
  let plus := vecScale (1 / 2) (vecAdd v image)
  let minus := vecScale (1 / 2) (vecAdd v (vecScale (-1) image))
  have hp : IsEigenvec W 1 plus := by
    unfold IsEigenvec plus image
    rw [opMulVec_scale, opMulVec_add, hInv]
    funext i
    simp only [vecAdd, vecScale]
    ton_prove
  have hm : IsEigenvec W (-1) minus := by
    unfold IsEigenvec minus image
    rw [opMulVec_scale, opMulVec_add, opMulVec_scale, hInv]
    funext i
    simp only [vecAdd, vecScale]
    ton_prove
  refine ⟨plus, minus, ?_, hp, hm, selfAdjoint_eigenvecs_orthog hAdj hp hm (by decide)⟩
  funext i
  simp only [plus, minus, vecAdd, vecScale]
  ton_prove

/-- The sum and its image recover the two eigencomponents uniquely. -/
theorem involution_decomp_unique {W : Op h} {v p m p' m' : Vec h}
    (hs : v = vecAdd p m) (hp : IsEigenvec W 1 p) (hm : IsEigenvec W (-1) m)
    (hs' : v = vecAdd p' m') (hp' : IsEigenvec W 1 p') (hm' : IsEigenvec W (-1) m') :
    p = p' ∧ m = m' := by
  have eq := hs.symm.trans hs'
  have image := congrArg (opMulVec W) eq
  rw [opMulVec_add, opMulVec_add, hp, hm, hp', hm'] at image
  constructor <;> funext i <;> (
    have sumEq := congrFun eq i
    have diffEq := congrFun image i
    simp only [vecAdd, vecScale] at sumEq diffEq
    grind only)

#print axioms finSum_add
#print axioms finSum_scale
#print axioms finSum_nonneg
#print axioms finSum_eq_zero_iff_of_nonneg
#print axioms finSum_swap
#print axioms opId_mulVec
#print axioms opComp_mulVec
#print axioms opMulVec_add
#print axioms opMulVec_scale
#print axioms wDot_symm
#print axioms wDot_add_left
#print axioms wDot_add_right
#print axioms wDot_scale_left
#print axioms wDot_scale_right
#print axioms wDot_zero_right
#print axioms wDot_self_nonneg
#print axioms wDot_self_eq_zero_iff
#print axioms wDot_cauchy_schwarz
#print axioms selfAdjoint_eigenvecs_orthog
#print axioms commute_preserves_eigenspace
#print axioms involution_decomp
#print axioms involution_decomp_unique

end Kernel.Operators
