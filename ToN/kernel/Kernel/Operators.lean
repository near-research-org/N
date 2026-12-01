import Kernel.Tactic
import Kernel.Rules
import Lean.Meta.Tactic.LibrarySearch

set_option autoImplicit false

namespace Kernel.Operators

open Lean.Grind Std
universe u v w t

/-- A list-indexed finite sum, shared by real, complex, and rational families. -/
def listSum {I : Type v} {A : Type u} [Semiring A] (f : I → A) : List I → A
  | [] => 0
  | i :: indices => f i + listSum f indices

/-- A relation closed under zero and pointwise addition relates a finite sum of
functions to the sum of their related values. -/
@[ton_law] theorem listSum_family {I : Type u} {X : Type v} {A : Type w} {B : Type t}
    [Semiring A] [Semiring B] (P : (X → A) → B → Prop)
    (h0 : P (fun _ => 0) 0)
    (hadd : ∀ {f g a b}, P f a → P g b → P (fun x => f x + g x) (a+b))
    {f : I → X → A} {v : I → B} (h : ∀ i, P (f i) (v i)) (L : List I) :
    P (fun x => listSum (fun i => f i x) L) (listSum v L) := by
  induction L with
  | nil => exact h0
  | cons i L ih => exact hadd (h i) ih

open Lean Meta Elab Tactic in
private def asListSum? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``listSum 5 then return some e
  let some arg := e.getAppArgs.back? | return none
  if !arg.isFVar then return none
  let some name := e.getAppFn.constName? | return none
  let .defnInfo decl ← getConstInfo name | return none
  if decl.hints != .abbrev then return none
  let some unfolded ← withReducible (unfoldDefinition? e) | return none
  return if unfolded.isAppOfArity ``listSum 5 then some unfolded else none

open Lean Meta in
/-- Apply a zero or constant-function theorem, discharging its side conditions from the context. -/
private def familyZero (g : MVarId) : MetaM Bool := g.withContext do
  let head := (← instantiateMVars (← g.getType)).headBeta.getAppFn.constName?
  let some n@(.str ns tag) := head | return false
  let env ← getEnv
  for name in #[n.str "zero", n.str "const", ns.str (tag.decapitalize ++ "_zero"), ns.str (tag.decapitalize ++ "_const")] do
    unless env.contains name do continue
    let state ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels name)
      gs.forM fun sg => sg.assumption
      return true
    catch _ => restoreState state
  return false

open Lean Meta Elab Tactic in
/-- Infer the relation from the goal, including fixed parameters such as integration endpoints.
Unary properties ignore the value coordinate. Additive closure and every premise are checked. -/
private def closePointwiseFamily : TacticM Unit := withMainContext do
  let target ← (← getMainGoal).getType
  let args := target.getAppArgs
  for i in [:args.size] do
    let .lam _ _ body _ := args[i]! | continue
    let some point ← asListSum? body | continue
    let indices := point.appArg!
    let mut summed := none
    for j in [:args.size] do
      if let some v ← asListSum? args[j]! then
        if v.appArg! == indices then summed := some (j,v.getArg! 3); break
    let valueType ← match summed with
      | some (j,_) => inferType args[j]!
      | none => pure (mkConst ``Nat)
    let relation ← withLocalDeclD `f (← inferType args[i]!) fun f =>
      withLocalDeclD `v valueType fun v => do
        let rewritten := args.set! i f
        let rewritten := summed.elim rewritten (fun (j,_) => rewritten.set! j v)
        mkLambdaFVars #[f,v] (mkAppN target.getAppFn rewritten)
    let p ← Term.exprToSyntax relation
    let xs ← Term.exprToSyntax indices
    let family ← withLocalDeclD `i (point.getArg! 0) fun iVar =>
      withLocalDeclD `x args[i]!.bindingDomain! fun xVar =>
        mkLambdaFVars #[iVar,xVar] (mkApp (point.getArg! 3 |>.instantiate1 xVar) iVar).headBeta
    let fs ← Term.exprToSyntax family
    if let some (_,values) := summed then
      let vs ← Term.exprToSyntax values
      evalTactic (← `(tactic| apply listSum_family (f := $fs) (v := $vs) $p (L := $xs)))
    else
      evalTactic (← `(tactic| apply listSum_family (f := $fs) (v := fun _ => (0 : Nat)) $p (L := $xs)))
    let [zero, add, each] ← getGoals | throwError "unresolved family parameters"
    setGoals [each]
    evalTactic (← `(tactic| assumption))
    setGoals [add]
    evalTactic (← `(tactic| intro f g a b ha hb; exact ha.add hb))
    unless ← familyZero zero do
      let ty := (← instantiateMVars (← zero.getType)).headBeta
      let some (.str _ tag) := ty.getAppFn.constName? | throwError "no base property"
      let candidates ← LibrarySearch.libSearchFindDecls ty
      let mut closed := false
      for (name, _) in candidates do
        unless name == name.getPrefix.str tag.decapitalize do continue
        let state ← saveState
        try
          let gs ← zero.apply (← mkConstWithFreshMVarLevels name)
          for g in gs do
            unless ← familyZero g do g.assumption
          closed := true
          break
        catch _ => restoreState state
      unless closed do throwError "no constant rule for this property"
    setGoals []
    return
  throwError "no pointwise list sum"

open Lean Meta Elab Tactic in
@[tactic ToNDSL.tonProveTac] private def evalPointwiseFamily : Tactic := fun stx => do
  unless stx[1].isNone do throwUnsupportedSyntax
  let goal ← getMainGoal
  let target ← goal.getType
  unless target.getAppArgs.any (·.isLambda) do throwUnsupportedSyntax
  let saved ← saveState
  try withoutRecover closePointwiseFamily
  catch _ =>
    restoreState saved
    throwUnsupportedSyntax

@[ton_fold] theorem listSum_zero {I : Type v} {A : Type u} [Semiring A] (xs : List I) :
    listSum (fun _ : I => (0 : A)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [listSum, ih, Semiring.add_zero]

@[ton_law] theorem listSum_perm {I : Type v} {A : Type u} [Semiring A] (f : I → A)
    {xs ys : List I} (h : xs.Perm ys) : listSum f xs = listSum f ys := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [listSum, ih]
  | swap => simp only [listSum]; grind only
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem listSum_hom {I : Type v} {A : Type u} {B : Type w} [Semiring A] [Semiring B]
    (g : A → B) (g₀ : g 0 = 0) (gadd : ∀ x y, g (x + y) = g x + g y)
    (f : I → A) (xs : List I) : listSum (fun i => g (f i)) xs = g (listSum f xs) := by
  induction xs with
  | nil => exact g₀.symm
  | cons i xs ih => simp only [listSum, ih, gadd]

@[ton_fold] theorem listSum_append {I : Type v} {A : Type u} [Semiring A]
    (f : I → A) (xs ys : List I) :
    listSum f (xs ++ ys) = listSum f xs + listSum f ys := by
  induction xs with
  | nil => simp only [List.nil_append, listSum, AddCommMonoid.zero_add]
  | cons x xs ih => simp only [List.cons_append, listSum, ih, Semiring.add_assoc]

@[ton_fold] theorem listSum_map {I : Type v} {J : Type w} {A : Type u} [Semiring A]
    (f : J → A) (g : I → J) (xs : List I) :
    listSum f (xs.map g) = listSum (fun i => f (g i)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSum, ih]

@[ton_fold] theorem listSum_add {I : Type v} {A : Type u} [Semiring A]
    (f g : I → A) (xs : List I) :
    listSum (fun i => f i + g i) xs = listSum f xs + listSum g xs := by
  induction xs with
  | nil => simp only [listSum, Semiring.add_zero]
  | cons x xs ih => simp only [listSum, ih]; grind only

@[ton_fold] theorem listSum_scale {I : Type v} {A : Type u} [Semiring A]
    (c : A) (f : I → A) (xs : List I) :
    listSum (fun i => c * f i) xs = c * listSum f xs := by
  induction xs with
  | nil => simp only [listSum, Semiring.mul_zero]
  | cons x xs ih => simp only [listSum, ih, Semiring.left_distrib]

section
attribute [local instance] Semiring.natCast

variable {A : Type u} [Semiring A] {I : Type v} {J : Type w}

/-- Fold over the selected indices by masking unselected terms with zero. -/
@[ton_fold] theorem listSum_filter (f : I → A) (b : I → Bool) (xs : List I) :
    listSum f (xs.filter b) = listSum (fun i => if b i then f i else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : b x
    · rw [List.filter_cons_of_pos h]; simp only [listSum, ih, ite_eq_left h]
    · rw [List.filter_cons_of_neg h]; simp only [listSum, ih, ite_eq_right h, AddCommMonoid.zero_add]

theorem listSum_congr_on {f g : I → A} {xs : List I} (h : ∀ x ∈ xs, f x = g x) : listSum f xs = listSum g xs := by
  have hm := List.map_congr_left h
  simpa only [listSum_map] using congrArg (listSum (fun x : A => x)) hm

/-- The order of summation in a finite rectangular array does not affect its sum. -/
theorem listSum_swap (f : I → J → A) (xs : List I) (ys : List J) :
    listSum (fun x => listSum (f x) ys) xs = listSum (fun y => listSum (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp only [listSum, listSum_zero]
  | cons x xs ih => simp only [listSum, ih, listSum_add]

/-- Flattening a finite family of lists sums its individual rows. -/
@[ton_fold] theorem listSum_flatMap (f : I → A) (g : J → List I) (xs : List J) :
    listSum f (xs.flatMap g) = listSum (fun j => listSum f (g j)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, listSum_append, listSum, ih]

@[ton_fold] theorem listSum_const (x : A) (xs : List I) : listSum (fun _ => x) xs = (xs.length : A) * x := by
  induction xs with
  | nil => simp only [listSum, List.length_nil, Semiring.natCast_zero, Semiring.zero_mul]
  | cons i xs ih => simp only [listSum, List.length_cons, ih, Semiring.natCast_succ]; grind only

end

/-- A pointwise inequality on the indices of a finite list passes to its sum. -/
@[ton_law] theorem listSum_mono {F : Type u} [Scalar F] {I : Type v} {f g : I → F} (xs : List I)
    (h : ∀ i ∈ xs, f i ≤ g i) : listSum f xs ≤ listSum g xs := by
  induction xs with
  | nil => change (0:F) ≤ 0; grind only
  | cons i xs ih =>
    have head := h i (List.mem_cons_self ..)
    have tail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [listSum]; grind only

abbrev VecOver (F : Type u) (h : Nat) := Fin h → F
abbrev OpOver (F : Type u) (h : Nat) := Fin h → Fin h → F

abbrev Vec (h : Nat) := VecOver Rat h
abbrev Op (h : Nat) := OpOver Rat h

variable {F : Type u} {h : Nat}

section BasicOperations
variable [CommRing F]

/-- Sum in increasing index order, including the empty sum in dimension zero. -/
def finSum : {h : Nat} → VecOver F h → F
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

def vecAdd (u v : VecOver F h) : VecOver F h := fun i => u i + v i
def vecSub (u v : VecOver F h) : VecOver F h := fun i => u i - v i
def vecScale (c : F) (v : VecOver F h) : VecOver F h := fun i => c * v i
def constVec (c : F) : VecOver F h := fun _ => c
def vecZero : VecOver F h := constVec 0

def opMulVec (A : OpOver F h) (v : VecOver F h) : VecOver F h := fun i => finSum (fun j => A i j * v j)
def opComp (A B : OpOver F h) : OpOver F h := fun i j => finSum (fun k => A i k * B k j)
def opId : OpOver F h := fun i j => if i = j then 1 else 0

def wDot (w u v : VecOver F h) : F := finSum (fun i => w i * u i * v i)
end BasicOperations

section OrderedOperators
variable [Scalar F]

def AllNonneg (w : VecOver F h) : Prop := ∀ i, 0 ≤ w i
def AllPos (w : VecOver F h) : Prop := ∀ i, 0 < w i

def IsSelfAdjoint (w : VecOver F h) (T : OpOver F h) : Prop :=
  ∀ u v, wDot w (opMulVec T u) v = wDot w u (opMulVec T v)

def IsInvolution (W : OpOver F h) : Prop := ∀ v, opMulVec W (opMulVec W v) = v
def OpCommute (A B : OpOver F h) : Prop :=
  ∀ v, opMulVec A (opMulVec B v) = opMulVec B (opMulVec A v)

/-- Eigenspace membership includes zero, so it is preserved even by singular operators. -/
def IsEigenvec (T : OpOver F h) (lam : F) (v : VecOver F h) : Prop := opMulVec T v = vecScale lam v

end OrderedOperators

section RingSums
variable [CommRing F]

@[ton_law] theorem finSum_succ (f : VecOver F (h + 1)) :
    finSum f = f 0 + finSum (fun i => f i.succ) := rfl

theorem finSum_last (f : VecOver F (h + 1)) :
    finSum f = finSum (fun i => f i.castSucc) + f (Fin.last h) := by
  induction h with
  | zero => simp only [finSum, Semiring.add_zero, AddCommMonoid.zero_add, Fin.last_zero]
  | succ h ih =>
    calc
      finSum f = f 0 + finSum (fun i => f i.succ) := rfl
      _ = f 0 + (finSum (fun i => f i.castSucc.succ) + f (Fin.last h).succ) :=
        congrArg (f 0 + ·) (ih (fun i => f i.succ))
      _ = _ := (Semiring.add_assoc ..).symm

/-- Split a finite sum into its first h terms and its following k terms. -/
@[ton_law] theorem finSum_split {k : Nat} (f : VecOver F (h + k)) :
    finSum f = finSum (fun i => f (i.castAdd k)) + finSum (fun j => f (Fin.natAdd h j)) := by
  induction k with
  | zero => simp only [finSum, Semiring.add_zero]; rfl
  | succ k ih =>
    calc
      finSum f = finSum (fun i => f i.castSucc) + f (Fin.last (h+k)) := finSum_last f
      _ = (finSum (fun i => f ((i.castAdd k).castSucc)) +
          finSum (fun j => f ((Fin.natAdd h j).castSucc))) + f (Fin.last (h+k)) :=
        congrArg (· + f (Fin.last (h+k))) (ih (fun i => f i.castSucc))
      _ = finSum (fun i => f (i.castAdd (k+1))) +
          (finSum (fun j => f (Fin.natAdd h j.castSucc)) + f (Fin.natAdd h (Fin.last k))) :=
        Semiring.add_assoc ..
      _ = _ := congrArg (finSum (fun i => f (i.castAdd (k+1))) + ·)
        (finSum_last (fun j => f (Fin.natAdd h j))).symm

theorem finSum_congr {f g : VecOver F h} (eq : ∀ i, f i = g i) : finSum f = finSum g :=
  congrArg finSum (funext eq)

@[ton_law] theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, AddCommMonoid.zero_add]

@[ton_law] theorem finSum_add (f g : VecOver F h) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction h with
  | zero => simp only [finSum, AddCommMonoid.zero_add]
  | succ h ih =>
    simp only [finSum, ih (fun i => f i.succ) (fun i => g i.succ)]
    grind only

@[ton_law] theorem finSum_scale (c : F) (f : VecOver F h) : finSum (fun i => c * f i) = c * finSum f := by
  induction h with
  | zero => simp only [finSum, Semiring.mul_zero]
  | succ h ih =>
    simp only [finSum, ih (fun i => f i.succ), Semiring.left_distrib]

end RingSums

section OrderedSums
variable [Scalar F]

@[ton_law] theorem finSum_nonneg {f : VecOver F h} (hf : AllNonneg f) : 0 ≤ finSum f := by
  induction h with
  | zero => exact le_refl (0 : F)
  | succ h ih =>
    rw [finSum_succ]
    simpa only [AddCommMonoid.zero_add] using OrderedAdd.add_le_add (hf 0) (ih fun i => hf i.succ)

theorem finSum_eq_zero_iff_of_nonneg {f : VecOver F h} (hf : AllNonneg f) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · induction h with
    | zero => exact fun _ i => Fin.elim0 i
    | succ h ih =>
      intro hz
      let tail : VecOver F h := fun i => f i.succ
      have ht : AllNonneg tail := fun i => hf i.succ
      change f 0 + finSum tail = 0 at hz
      have ht0 := finSum_nonneg ht
      have h0 := hf 0
      exact Fin.cases (by grind only) (ih ht (by grind only))
  · intro hz
    exact (finSum_congr hz).trans (finSum_zero h)

end OrderedSums

section RingComposition
variable [CommRing F]

theorem finSum_swap {k : Nat} (f : Fin h → Fin k → F) :
    finSum (fun i => finSum (f i)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction h with
  | zero => simp only [finSum, finSum_zero]
  | succ h ih =>
    simp only [finSum, finSum_add, ih (fun i j => f i.succ j)]

private theorem finSum_single (f : VecOver F h) (i : Fin h) :
    finSum (fun j => if i = j then f j else 0) = f i := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · have hzero (j : Fin h) : (0 : Fin (h + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp [finSum, hzero, finSum_zero, Semiring.add_zero]
    · simp [finSum, Fin.succ_ne_zero, ih (fun j => f j.succ) k, AddCommMonoid.zero_add]

theorem opId_mulVec (v : VecOver F h) : opMulVec opId v = v := by
  funext i
  apply Eq.trans _ (finSum_single v i)
  apply finSum_congr
  intro j
  by_cases eq : i = j <;> simp [opId, eq, Semiring.one_mul, Semiring.zero_mul]

theorem opComp_mulVec (A B : OpOver F h) (v : VecOver F h) :
    opMulVec (opComp A B) v = opMulVec A (opMulVec B v) := by
  funext i
  unfold opMulVec opComp
  calc
    _ = finSum (fun j => finSum (fun k => v j * (A i k * B k j))) := by
      apply finSum_congr
      intro j
      rw [finSum_scale, CommSemiring.mul_comm]
    _ = finSum (fun k => finSum (fun j => v j * (A i k * B k j))) := finSum_swap _
    _ = _ := by
      apply finSum_congr
      intro k
      rw [← finSum_scale]
      exact finSum_congr fun j => by grind only

end RingComposition

section BilinearForms
variable [CommRing F]

@[ton_law] theorem opMulVec_add (T : OpOver F h) (u v : VecOver F h) :
    opMulVec T (vecAdd u v) = vecAdd (opMulVec T u) (opMulVec T v) := by
  funext i
  simp only [opMulVec, vecAdd, Semiring.left_distrib, finSum_add]

@[ton_law] theorem opMulVec_scale (T : OpOver F h) (c : F) (v : VecOver F h) :
    opMulVec T (vecScale c v) = vecScale c (opMulVec T v) := by
  funext i
  simp only [opMulVec, vecScale, ← finSum_scale]
  exact finSum_congr fun j => by grind only

theorem wDot_symm (w u v : VecOver F h) : wDot w u v = wDot w v u :=
  finSum_congr fun i => by grind only

@[ton_law] theorem wDot_add_left (w u v z : VecOver F h) :
    wDot w (vecAdd u v) z = wDot w u z + wDot w v z := by
  simp only [wDot, vecAdd, Semiring.left_distrib, Semiring.right_distrib, finSum_add]

@[ton_law] theorem wDot_scale_left (w : VecOver F h) (c : F) (u v : VecOver F h) :
    wDot w (vecScale c u) v = c * wDot w u v := by
  unfold wDot vecScale
  rw [← finSum_scale]
  exact finSum_congr fun i => by grind only

@[ton_law] theorem wDot_add_right (w u v z : VecOver F h) :
    wDot w u (vecAdd v z) = wDot w u v + wDot w u z := by
  rw [wDot_symm w u, wDot_add_left, wDot_symm w v, wDot_symm w z]

@[ton_law] theorem wDot_scale_right (w : VecOver F h) (c : F) (u v : VecOver F h) :
    wDot w u (vecScale c v) = c * wDot w u v := by
  rw [wDot_symm w u, wDot_scale_left, wDot_symm w v]

@[ton_law] theorem wDot_zero_right (w u : VecOver F h) : wDot w u vecZero = 0 := by
  simp only [wDot, vecZero, constVec, Semiring.mul_zero, finSum_zero]

@[ton_fold] theorem wDot_zero_left (w v : VecOver F h) : wDot w vecZero v = 0 :=
  (wDot_symm ..).trans (wDot_zero_right ..)

@[ton_fold] theorem wDot_listSum_left {I : Type v} (w : VecOver F h)
    (u : I → VecOver F h) (v : VecOver F h) (xs : List I) :
    wDot w (fun j => listSum (fun i => u i j) xs) v = listSum (fun i => wDot w (u i) v) xs := by
  induction xs with
  | nil => exact wDot_zero_left w v
  | cons i xs ih =>
    change wDot w (vecAdd (u i) _) v = wDot w (u i) v + _
    rw [wDot_add_left, ih]

@[ton_fold] theorem wDot_listSum_right {I : Type v} (w u : VecOver F h)
    (v : I → VecOver F h) (xs : List I) :
    wDot w u (fun j => listSum (fun i => v i j) xs) = listSum (fun i => wDot w u (v i)) xs := by
  induction xs with
  | nil => exact wDot_zero_right w u
  | cons i xs ih =>
    change wDot w u (vecAdd (v i) _) = wDot w u (v i) + _
    rw [wDot_add_right, ih]

/-- Entrywise balance is sufficient to move an operator across the pairing,
including pairings with zero weights. -/
@[ton_law] theorem wDot_move {w : VecOver F h} {T S : OpOver F h}
    (balance : ∀ i j, w i * T i j = w j * S j i) (x y : VecOver F h) :
    wDot w (opMulVec T x) y = wDot w x (opMulVec S y) := by
  unfold wDot opMulVec
  calc
    _ = finSum (fun i => finSum (fun j => (w i * T i j) * x j * y i)) := by
      apply finSum_congr
      intro i
      calc
        _ = (w i * y i) * finSum (fun j => T i j * x j) := by grind only
        _ = _ := by
          rw [← finSum_scale]
          exact finSum_congr fun j => by grind only
    _ = finSum (fun j => finSum (fun i => (w i * T i j) * x j * y i)) := finSum_swap _
    _ = _ := by
      apply finSum_congr
      intro j
      rw [← finSum_scale]
      exact finSum_congr fun i => by rw [balance]; grind only

/-- An involutive scalar conjugation. For a Hermitian pairing the weights
are fixed by this map. The pairing is conjugate-linear in its first slot. -/
structure Conjugation (F : Type u) [CommRing F] where
  conj : F → F
  map_zero : conj 0 = 0
  map_add : ∀ x y, conj (x + y) = conj x + conj y
  map_mul : ∀ x y, conj (x * y) = conj x * conj y
  involutive : ∀ x, conj (conj x) = x

attribute [ton_fold] Conjugation.map_zero Conjugation.map_add Conjugation.map_mul Conjugation.involutive

@[ton_fold] theorem Conjugation.map_listSum (c : Conjugation F) {I : Type v} (f : I → F) (xs : List I) :
    c.conj (listSum f xs) = listSum (fun i => c.conj (f i)) xs :=
  (listSum_hom c.conj c.map_zero c.map_add f xs).symm

@[ton_fold] theorem Conjugation.map_finSum (c : Conjugation F) (f : VecOver F h) :
    c.conj (finSum f) = finSum (fun i => c.conj (f i)) := by
  induction h with
  | zero => exact c.map_zero
  | succ h ih => simp only [finSum, c.map_add, ih]

def wHermitian (c : Conjugation F) (w x y : VecOver F h) : F :=
  wDot w (fun i => c.conj (x i)) y

@[ton_fold] theorem wHermitian_scale_left (c : Conjugation F) (w x y : VecOver F h) (a : F) :
    wHermitian c w (vecScale a x) y = c.conj a * wHermitian c w x y := by
  simp only [wHermitian, vecScale, c.map_mul]
  exact wDot_scale_left w (c.conj a) (fun i => c.conj (x i)) y

@[ton_fold] theorem wHermitian_scale_right (c : Conjugation F) (w x y : VecOver F h) (a : F) :
    wHermitian c w x (vecScale a y) = a * wHermitian c w x y := wDot_scale_right ..

@[ton_fold] theorem wHermitian_add_left (c : Conjugation F) (w x y z : VecOver F h) :
    wHermitian c w (vecAdd x y) z = wHermitian c w x z + wHermitian c w y z := by
  simp only [wHermitian, vecAdd, c.map_add]
  exact wDot_add_left w (fun i => c.conj (x i)) (fun i => c.conj (y i)) z

@[ton_fold] theorem wHermitian_add_right (c : Conjugation F) (w x y z : VecOver F h) :
    wHermitian c w x (vecAdd y z) = wHermitian c w x y + wHermitian c w x z := wDot_add_right ..

@[ton_fold] theorem wHermitian_listSum_left {I : Type v} (c : Conjugation F) (w : VecOver F h)
    (u : I → VecOver F h) (v : VecOver F h) (xs : List I) :
    wHermitian c w (fun j => listSum (fun i => u i j) xs) v =
      listSum (fun i => wHermitian c w (u i) v) xs := by
  simp only [wHermitian, c.map_listSum, wDot_listSum_left]

@[ton_fold] theorem wHermitian_listSum_right {I : Type v} (c : Conjugation F) (w u : VecOver F h)
    (v : I → VecOver F h) (xs : List I) :
    wHermitian c w u (fun j => listSum (fun i => v i j) xs) =
      listSum (fun i => wHermitian c w u (v i)) xs := wDot_listSum_right ..

@[ton_fold] theorem wHermitian_conj (c : Conjugation F) {w : VecOver F h}
    (fixed : ∀ i, c.conj (w i) = w i) (x y : VecOver F h) :
    c.conj (wHermitian c w x y) = wHermitian c w y x := by
  simp only [wHermitian, wDot, c.map_finSum, c.map_mul, c.involutive, fixed]
  exact finSum_congr fun i => by grind only

end BilinearForms

section Adjoints
variable [Field F]

/-- For nonzero weights this matrix is the weighted transpose W⁻¹ Tᵗ W. -/
def opAdjoint (w : VecOver F h) (T : OpOver F h) : OpOver F h :=
  fun j i => (w j)⁻¹ * (w i * T i j)

@[ton_fold] theorem wDot_opAdjoint_of_nonzero {w : VecOver F h} (hw : ∀ i, w i ≠ 0)
    (T : OpOver F h) (x y : VecOver F h) :
    wDot w (opMulVec T x) y = wDot w x (opMulVec (opAdjoint w T) y) := by
  apply wDot_move
  intro i j
  rw [opAdjoint, ← Semiring.mul_assoc, Field.mul_inv_cancel (hw j), Semiring.one_mul]

@[ton_fold] theorem opAdjoint_comp_of_nonzero {w : VecOver F h} (hw : ∀ i, w i ≠ 0)
    (A B : OpOver F h) :
    opAdjoint w (opComp A B) = opComp (opAdjoint w B) (opAdjoint w A) := by
  funext i j
  simp only [opAdjoint, opComp]
  rw [← Semiring.mul_assoc, ← finSum_scale]
  apply finSum_congr
  intro k
  have cancel := Field.mul_inv_cancel (hw k)
  calc
    _ = ((w i)⁻¹ * w j * (A j k * B k i)) * (w k * (w k)⁻¹) := by rw [cancel, Semiring.mul_one]
    _ = _ := by grind only

/-- Conjugating the matrix entries before weighted transposition gives the
adjoint for the form conjugate-linear in its first slot. -/
@[ton_fold] theorem wHermitian_opAdjoint (c : Conjugation F) {w : VecOver F h}
    (hw : ∀ i, w i ≠ 0) (T : OpOver F h) (x y : VecOver F h) :
    wHermitian c w (opMulVec T x) y =
      wHermitian c w x (opMulVec (opAdjoint w (fun i j => c.conj (T i j))) y) := by
  simp only [wHermitian, opMulVec, c.map_finSum, c.map_mul]
  exact wDot_opAdjoint_of_nonzero hw (fun i j => c.conj (T i j)) (fun i => c.conj (x i)) y

end Adjoints

section InnerProducts
variable [Scalar F]

@[ton_fold] theorem wDot_opAdjoint {w : VecOver F h} (hw : AllPos w)
    (T : OpOver F h) (x y : VecOver F h) :
    wDot w (opMulVec T x) y = wDot w x (opMulVec (opAdjoint w T) y) :=
  wDot_opAdjoint_of_nonzero (fun i => Preorder.ne_of_gt (hw i)) T x y

@[ton_fold] theorem opAdjoint_comp {w : VecOver F h} (hw : AllPos w) (A B : OpOver F h) :
    opAdjoint w (opComp A B) = opComp (opAdjoint w B) (opAdjoint w A) :=
  opAdjoint_comp_of_nonzero (fun i => Preorder.ne_of_gt (hw i)) A B

private theorem wDot_basis_right (w x : VecOver F h) (i : Fin h) :
    wDot w x (opId i) = w i * x i := by
  apply Eq.trans _ (finSum_single (fun j => w j * x j) i)
  exact finSum_congr fun j => by by_cases eq : i = j <;> simp [opId, eq, Semiring.mul_one, Semiring.mul_zero]

private theorem opMulVec_basis (T : OpOver F h) (i j : Fin h) : opMulVec T (opId j) i = T i j := by
  apply Eq.trans _ (finSum_single (T i) j)
  exact finSum_congr fun k => by by_cases eq : j = k <;> simp [opId, eq, Semiring.mul_one, Semiring.mul_zero]

/-- Where both adjoint folds apply, their right-hand sides agree entrywise. -/
@[ton_fold] theorem opAdjoint_self_of_nonzero {w : VecOver F h} {T : OpOver F h}
    (hw : ∀ i, w i ≠ 0) (adj : IsSelfAdjoint w T) : opAdjoint w T = T := by
  funext i j
  have balance := adj (opId i) (opId j)
  rw [wDot_basis_right, wDot_symm w (opId i), wDot_basis_right, opMulVec_basis, opMulVec_basis] at balance
  rw [opAdjoint, balance, ← Semiring.mul_assoc, Field.inv_mul_cancel (hw i), Semiring.one_mul]

@[ton_fold] theorem opAdjoint_of_selfAdjoint {w : VecOver F h} {T : OpOver F h}
    (hw : AllPos w) (adj : IsSelfAdjoint w T) : opAdjoint w T = T :=
  opAdjoint_self_of_nonzero (fun i => Preorder.ne_of_gt (hw i)) adj

/-- The squared weighted seminorm; no square-root operation is required. -/
def wNorm2 (w x : VecOver F h) : F := wDot w x x

@[ton_fold] theorem wNorm2_orthogonal {w x y : VecOver F h} (hxy : wDot w x y = 0) :
    wNorm2 w (vecAdd x y) = wNorm2 w x + wNorm2 w y := by
  simp only [wNorm2, wDot_add_left, wDot_add_right, wDot_symm w y x, hxy,
    Semiring.add_zero, AddCommMonoid.zero_add]

@[ton_fold] theorem wNorm2_scale (w x : VecOver F h) (a : F) :
    wNorm2 w (vecScale a x) = a ^ 2 * wNorm2 w x := by
  simp only [wNorm2, wDot_scale_left, wDot_scale_right, Semiring.pow_two, Semiring.mul_assoc]

private theorem weighted_square_nonneg {a : F} (ha : 0 ≤ a) (x : F) : 0 ≤ a*x*x := by
  rw [Semiring.mul_assoc, ← Semiring.pow_two]
  exact OrderedRing.mul_nonneg ha OrderedRing.sq_nonneg

@[ton_law] theorem wDot_self_nonneg {w : VecOver F h} (hw : AllNonneg w) (v : VecOver F h) : 0 ≤ wDot w v v :=
  finSum_nonneg fun i => weighted_square_nonneg (hw i) (v i)

theorem wDot_self_eq_zero_iff {w : VecOver F h} (hw : AllPos w) (v : VecOver F h) :
    wDot w v v = 0 ↔ ∀ i, v i = 0 := by
  unfold wDot
  rw [finSum_eq_zero_iff_of_nonneg (fun i => weighted_square_nonneg (Preorder.le_of_lt (hw i)) (v i))]
  constructor
  · intro hz i
    have pos := hw i
    have zero := hz i
    rcases Field.of_mul_eq_zero zero with hwv | hv
    · rcases Field.of_mul_eq_zero hwv with hw0 | hv
      · exact False.elim ((Preorder.ne_of_gt pos) hw0)
      · exact hv
    · exact hv
  · intro hz i
    simp only [hz i, Semiring.mul_zero]

/-- The coordinate vector of a linear combination of a finite family. -/
def linearCombination {k : Nat} (c : VecOver F k) (v : Fin k → VecOver F h) : VecOver F h :=
  fun j => finSum fun i => c i * v i j

/-- The table of pairwise weighted inner products of the family. -/
def gram {k : Nat} (w : VecOver F h) (v : Fin k → VecOver F h) : OpOver F k :=
  fun i j => wDot w (v i) (v j)

@[ton_law] theorem wDot_linearCombination_left {k : Nat} (w : VecOver F h) (c : VecOver F k)
    (v : Fin k → VecOver F h) (z : VecOver F h) :
    wDot w (linearCombination c v) z = finSum (fun i => c i * wDot w (v i) z) := by
  induction k with
  | zero => exact (wDot_symm w _ z).trans (wDot_zero_right w z)
  | succ k ih =>
    change wDot w (vecAdd (vecScale (c 0) (v 0))
      (linearCombination (fun i => c i.succ) (fun i => v i.succ))) z = _
    rw [wDot_add_left, wDot_scale_left, ih]
    rfl

@[ton_law] theorem wDot_linearCombination_right {k : Nat} (w : VecOver F h) (z : VecOver F h)
    (d : VecOver F k) (v : Fin k → VecOver F h) :
    wDot w z (linearCombination d v) = finSum (fun j => d j * wDot w z (v j)) := by
  rw [wDot_symm w z, wDot_linearCombination_left]
  exact finSum_congr fun j => congrArg (d j * ·) (wDot_symm w (v j) z)

/-- The bilinear form of the Gram table equals the inner product of the two combinations. -/
theorem gram_inner {k : Nat} (w : VecOver F h) (v : Fin k → VecOver F h) (c d : VecOver F k) :
    wDot w (linearCombination c v) (linearCombination d v) =
      finSum (fun i => c i * opMulVec (gram w v) d i) := by
  rw [wDot_linearCombination_left]
  apply finSum_congr
  intro i
  rw [wDot_linearCombination_right]
  exact congrArg (c i * ·) (finSum_congr fun j => CommSemiring.mul_comm _ _)

@[ton_law] theorem gram_nonneg {k : Nat} {w : VecOver F h} (hw : AllNonneg w)
    (v : Fin k → VecOver F h) (c : VecOver F k) :
    0 ≤ finSum (fun i => c i * opMulVec (gram w v) c i) := by
  rw [← gram_inner]
  exact wDot_self_nonneg hw _

/-- The seminorm may have a radical when some weights vanish. In that case its
    null vectors are orthogonal to every vector, without dividing by their norm. -/
private theorem wDot_of_null {w u v : VecOver F h} (hw : AllNonneg w) (hn : wDot w v v = 0) :
    wDot w u v = 0 := by
  have he := (finSum_eq_zero_iff_of_nonneg (fun i => weighted_square_nonneg (hw i) (v i))).mp hn
  apply Eq.trans _ (finSum_zero h)
  apply finSum_congr
  intro i
  have hz := he i
  rcases Field.of_mul_eq_zero hz with hprod | hv
  · rcases Field.of_mul_eq_zero hprod with hw | hv <;> simp [*, Semiring.zero_mul, Semiring.mul_zero]
  · simp [hv, Semiring.mul_zero]

@[ton_law] theorem wDot_cauchy_schwarz {w : VecOver F h} (hw : AllNonneg w) (u v : VecOver F h) :
    wDot w u v * wDot w u v ≤ wDot w u u * wDot w v v := by
  let a := wDot w u u
  let b := wDot w u v
  let d := wDot w v v
  change b * b ≤ a * d
  have hd : 0 ≤ d := wDot_self_nonneg hw v
  by_cases hzero : d = 0
  · have hb : b = 0 := wDot_of_null hw hzero
    rw [hzero, hb, Semiring.mul_zero, Semiring.mul_zero]
    exact le_refl _
  · have hdpos : 0 < d := by grind only
    have hnorm := wDot_self_nonneg hw (vecAdd (vecScale d u) (vecScale (-b) v))
    simp only [wDot_add_left, wDot_add_right, wDot_scale_left, wDot_scale_right,
      wDot_symm w v u] at hnorm
    change 0 ≤ d * (d * a + -b * b) + -b * (d * b + -b * d) at hnorm
    apply Classical.byContradiction
    intro hlt
    have hg : 0 < b*b - a*d := by grind only
    have hp := OrderedRing.mul_pos hdpos hg
    grind only

theorem selfAdjoint_eigenvecs_orthog {w u v : VecOver F h} {T : OpOver F h} {lam mu : F}
    (hAdj : IsSelfAdjoint w T) (hu : IsEigenvec T lam u) (hv : IsEigenvec T mu v)
    (hne : lam ≠ mu) : wDot w u v = 0 := by
  have eq := hAdj u v
  rw [hu, hv, wDot_scale_left, wDot_scale_right] at eq
  have hz : (lam - mu) * wDot w u v = 0 := by grind only
  rcases Field.of_mul_eq_zero hz with hd | hd
  · exact False.elim (hne (by grind only))
  · exact hd

@[ton_law] theorem wNorm2_cauchy_schwarz {w : VecOver F h} (hw : AllNonneg w) (x y : VecOver F h) :
    (wDot w x y) ^ 2 ≤ wNorm2 w x * wNorm2 w y := by
  simpa only [wNorm2, Semiring.pow_two] using wDot_cauchy_schwarz hw x y

theorem commute_preserves_eigenspace {A B : OpOver F h} {lam : F} {v : VecOver F h}
    (hc : OpCommute A B) (hv : IsEigenvec A lam v) : IsEigenvec A lam (opMulVec B v) := by
  unfold IsEigenvec
  rw [hc v, hv, opMulVec_scale]

/-- The two projectors are (I + W)/2 and (I - W)/2. -/
theorem involution_decomp {w : VecOver F h} {W : OpOver F h} (hAdj : IsSelfAdjoint w W)
    (hInv : IsInvolution W) (v : VecOver F h) :
    ∃ plus minus : VecOver F h, v = vecAdd plus minus ∧ IsEigenvec W 1 plus ∧
      IsEigenvec W (-1) minus ∧ wDot w plus minus = 0 := by
  let image := opMulVec W v
  let plus := vecScale (1 / 2) (vecAdd v image)
  let minus := vecScale (1 / 2) (vecAdd v (vecScale (-1) image))
  have hp : IsEigenvec W 1 plus := by
    unfold IsEigenvec plus image
    rw [opMulVec_scale, opMulVec_add, hInv]
    funext i
    simp only [vecAdd, vecScale]
    grind only
  have hm : IsEigenvec W (-1) minus := by
    unfold IsEigenvec minus image
    rw [opMulVec_scale, opMulVec_add, opMulVec_scale, hInv]
    funext i
    simp only [vecAdd, vecScale]
    grind only
  refine ⟨plus, minus, ?_, hp, hm, selfAdjoint_eigenvecs_orthog hAdj hp hm (by grind only)⟩
  funext i
  simp only [plus, minus, vecAdd, vecScale]
  grind only

/-- The sum and its image recover the two eigencomponents uniquely. -/
theorem involution_decomp_unique {W : OpOver F h} {v p m p' m' : VecOver F h}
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

/-- Move a self-adjoint operator across its weighted inner product. -/
@[ton_fold] theorem wDot_selfAdjoint {w : VecOver F h} {T : OpOver F h}
    (adj : IsSelfAdjoint w T) (u v : VecOver F h) :
    wDot w (opMulVec T u) v = wDot w u (opMulVec T v) := adj u v

@[ton_fold] theorem involution_apply {W : OpOver F h} (inv : IsInvolution W) (v : VecOver F h) :
    opMulVec W (opMulVec W v) = v := inv v

end InnerProducts

section Determinants

section RingDeterminants
variable [CommRing F]

variable {I : Type v} {J : Type w}

/-- Signed cofactor expansion along a list of indices. -/
def cofactor (v : I → F) (f : List I → F) : List I → F
  | [] => 0
  | i :: is => v i * f is - cofactor v (fun s => f (i :: s)) is

/-- Leibniz minor, with column indices first and row indices second.
Unequal lengths have value zero and the empty minor has value one. -/
def minor (A : I → J → F) : List J → List I → F
  | [], xs => if xs.isEmpty then 1 else 0
  | j :: js, xs => cofactor (fun i => A i j) (minor A js) xs

/-- Determinant in the increasing coordinate basis, including dimension zero. -/
def opDet {h : Nat} (A : OpOver F h) : F :=
  minor A (List.finRange h) (List.finRange h)

def opTranspose {h : Nat} (A : OpOver F h) : OpOver F h := fun i j => A j i

private theorem cofactor_zero_body (v : I → F) (xs : List I) :
    cofactor v (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [cofactor, ih]; grind only

private theorem cofactor_linear_sub (v : I → F) (a : F) (f g : List I → F) (xs : List I) :
    cofactor v (fun s => a * f s - g s) xs = a * cofactor v f xs - cofactor v g xs := by
  induction xs generalizing f g with
  | nil => simp only [cofactor]; grind only
  | cons x xs ih =>
    simp only [cofactor]
    rw [ih (fun s => f (x :: s)) (fun s => g (x :: s))]
    grind only

/-- Signed cofactor sums indexed by independent row and column lists commute. -/
theorem cofactor_commute (v : I → F) (w : J → F) (f : List I → List J → F)
    (xs : List I) (ys : List J) :
    cofactor v (fun s => cofactor w (f s) ys) xs =
    cofactor w (fun t => cofactor v (fun s => f s t) xs) ys := by
  induction xs generalizing f with
  | nil => simp only [cofactor, cofactor_zero_body]
  | cons x xs ih =>
    simp only [cofactor]
    rw [ih (fun s => f (x :: s))]
    exact (cofactor_linear_sub w (v x) (f xs)
      (fun t => cofactor v (fun s => f (x :: s) t) xs) ys).symm

/-- Laplace expansion of a list minor along its first row. -/
theorem minor_row_expand (A : I → J → F) (i : I) (xs : List I) (ys : List J) :
    minor A ys (i :: xs) = cofactor (A i) (fun t => minor A t xs) ys := by
  induction ys generalizing xs with
  | nil => rfl
  | cons j ys ih =>
    simp only [minor, cofactor]
    have h : (fun s => minor A ys (i :: s)) =
        (fun s => cofactor (A i) (fun t => minor A t s) ys) := funext ih
    rw [h, cofactor_commute]

/-- Row and column order exchange under transposition, including empty minors. -/
theorem minor_transpose (A : I → J → F) (xs : List I) (ys : List J) :
    minor (fun j i => A i j) xs ys = minor A ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons i xs ih =>
    rw [minor_row_expand A i xs ys]
    change cofactor (A i) (minor (fun j i => A i j) xs) ys = _
    rw [show minor (fun j i => A i j) xs = (fun t => minor A t xs) from funext ih]

@[ton_fold] theorem opDet_transpose {h : Nat} (A : OpOver F h) :
    opDet (opTranspose A) = opDet A :=
  minor_transpose A (List.finRange h) (List.finRange h)

/-- Adjacent row exchanges reverse the sign of an alternating form. -/
def Alternates (f : List I → F) : Prop :=
  ∀ pre a b xs, f (pre ++ a :: b :: xs) = -f (pre ++ b :: a :: xs)

private theorem cofactor_neg (v : I → F) (f : List I → F) (xs : List I) :
    cofactor v (fun s => -f s) xs = -cofactor v f xs := by
  induction xs generalizing f with
  | nil => simp [cofactor, AddCommGroup.neg_zero]
  | cons x xs ih =>
    simp only [cofactor, ih (fun s => f (x::s))]
    grind only

private theorem cofactor_alternates (v : I → F) {f : List I → F} (hf : Alternates f) :
    Alternates (cofactor v f) := by
  intro pre
  induction pre generalizing f with
  | nil =>
    intro a b xs
    simp only [List.nil_append, cofactor]
    have eq : (fun s => f (a::b::s)) = fun s => -f (b::a::s) := funext (hf [] a b)
    rw [eq, cofactor_neg]
    grind only
  | cons x pre ih =>
    intro a b xs
    simp only [List.cons_append, cofactor]
    rw [hf pre a b xs, ih (f := fun s => f (x::s)) (fun p => hf (x::p)) a b xs]
    grind only

theorem minor_alternates (A : I → J → F) (js : List J) : Alternates (minor A js) := by
  induction js with
  | nil =>
    intro p a b xs
    cases p <;> simp [minor, AddCommGroup.neg_zero]
  | cons j js ih => exact cofactor_alternates _ ih

private theorem perm_invariant {P : List I → Prop}
    (swap : ∀ pre a b xs, P (pre ++ a::b::xs) ↔ P (pre ++ b::a::xs))
    {xs ys : List I} (hp : xs.Perm ys) : ∀ pre, P (pre ++ xs) ↔ P (pre ++ ys) := by
  induction hp with
  | nil => exact fun _ => Iff.rfl
  | cons a _ ih => intro pre; simpa using ih (pre ++ [a])
  | swap a b _ => exact fun pre => swap pre _ _ _
  | trans _ _ ih₁ ih₂ => exact fun pre => (ih₁ pre).trans (ih₂ pre)

private theorem zero_duplicate_of_adjacent {f : List I → F} (hf : Alternates f)
    (adj : ∀ pre a xs, f (pre ++ a::a::xs)=0)
    {xs : List I} (dup : ¬xs.Nodup) : f xs = 0 := by
  have zero_perm {s t : List I} (hp : s.Perm t) : f s = 0 ↔ f t = 0 :=
    perm_invariant (P := fun a => f a = 0) (fun pre a b l => by
      rw [hf pre a b l]; grind only) hp []
  induction xs generalizing f with
  | nil => exact False.elim (dup .nil)
  | cons a xs ih =>
    by_cases e : a ∈ xs
    · obtain ⟨s,t,rfl⟩ := List.append_of_mem e
      have hz := adj [] a (s++t)
      exact (zero_perm (.cons a List.perm_middle)).mpr hz
    · exact ih (f := fun t => f (a::t)) (fun p => hf (a::p))
        (fun p => adj (a::p)) (fun hn => dup (List.nodup_cons.mpr ⟨e, hn⟩)) (fun hp => zero_perm (.cons a hp))

/-- Vanishing on two equal consecutive rows is preserved by signed cofactor expansion. -/
private theorem cofactor_duplicate (v : I → F) (f : List I → F)
    (hf : ∀ pre a xs, f (pre ++ a::a::xs)=0) (pre : List I) (a : I) (xs : List I) :
    cofactor v f (pre ++ a::a::xs)=0 := by
  induction pre generalizing f with
  | nil =>
    have eq : (fun s => f (a::a::s)) = fun _ => 0 := funext (hf [] a)
    simp only [List.nil_append, cofactor,eq,cofactor_zero_body]; grind only
  | cons x pre ih =>
    simp only [List.cons_append,cofactor,hf pre a xs]
    rw [ih (fun t => f (x::t)) (fun p => hf (x::p))]; grind only

private theorem minor_adjacent_duplicate (A : I → J → F) (js : List J) :
    ∀ pre a xs, minor A js (pre ++ a::a::xs)=0 := by
  induction js with
  | nil => intro pre a xs; cases pre <;> rfl
  | cons j js ih => exact cofactor_duplicate _ _ ih

/-- Alternating functions on full-length coordinate tuples agree everywhere if
they agree on the increasing basis. -/
private theorem alt_basis_ext_of_duplicates {f g : List (Fin h) → F} (hf : Alternates f) (hg : Alternates g)
    (zeros : ∀ s, ¬s.Nodup → f s=g s)
    (basis : f (List.finRange h) = g (List.finRange h)) (xs : List (Fin h)) (len : xs.length = h) :
    f xs = g xs := by
  by_cases hd : xs.Nodup
  · have perm : xs.Perm (List.finRange h) := by
      apply (List.perm_ext_iff_of_nodup hd (List.nodup_finRange h)).mpr
      intro i
      refine ⟨fun _ => List.mem_finRange _, fun _ => ?_⟩
      apply Classical.byContradiction
      intro hi
      have hle := (List.nodup_cons.mpr ⟨hi, hd⟩).length_le_of_subset
        (l₂ := List.finRange h) (fun x _ => List.mem_finRange x)
      simp [len] at hle
      omega
    exact (perm_invariant (P := fun s => f s = g s) (fun p a b s => by
      rw [hf p a b s, hg p a b s]; grind only) perm []).mpr basis
  · exact zeros xs hd

private theorem cofactor_zero_on {v : I → F} (f : List I → F) (xs : List I) (h : ∀ x ∈ xs, v x = 0) :
    cofactor v f xs = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [cofactor, h x (List.mem_cons_self ..), ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    grind only

theorem minor_id (xs : List (Fin h)) (hn : xs.Nodup) : minor (opId (F := F)) xs xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have np := List.nodup_cons.mp hn
    simp only [minor, cofactor]
    rw [cofactor_zero_on (v := fun j => opId (F := F) j x) _ xs (fun j hj => ite_eq_right (show j ≠ x from fun eq => np.1 (eq ▸ hj))),
      ih np.2]
    simp only [opId, Semiring.one_mul, ↓reduceIte]; grind only

@[ton_fold] theorem opDet_id : opDet (opId (F := F) (h := h)) = 1 :=
  minor_id _ (List.nodup_finRange h)

theorem minor_map_cols {K : Type _} (A : I → J → F) (f : K → J) (js : List K) :
    minor A (js.map f) = minor (fun i j => A i (f j)) js := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [List.map_cons, minor, ih]

/-- Finite sums commute with subtraction. -/
@[ton_fold] theorem finSum_sub (a b : VecOver F h) :
    finSum (fun i => a i - b i) = finSum a - finSum b := by
  induction h with
  | zero => simp only [finSum]; grind only
  | succ h ih => simp only [finSum, ih (fun i => a i.succ) (fun i => b i.succ)]; grind only

private theorem cofactor_sum_col (v : Fin h → I → F) (c : Fin h → F) (f : List I → F) (xs : List I) :
    cofactor (fun x => finSum (fun k => c k * v k x)) f xs =
    finSum (fun k => c k * cofactor (v k) f xs) := by
  induction xs generalizing f with
  | nil => simp only [cofactor, Semiring.mul_zero, finSum_zero]
  | cons x xs ih =>
    simp only [cofactor]
    rw [ih (fun l => f (x::l))]
    have e : (fun k => c k * (v k x * f xs - cofactor (v k) (fun s => f (x::s)) xs)) =
        (fun k => f xs * (c k * v k x) - c k * cofactor (v k) (fun s => f (x::s)) xs) := by
      funext k; grind only
    rw [e, finSum_sub, finSum_scale]; grind only

private theorem cofactor_sum_body (v : I → F) (c : Fin h → F) (f : Fin h → List I → F) (xs : List I) :
    cofactor v (fun x => finSum (fun k => c k * f k x)) xs =
    finSum (fun k => c k * cofactor v (f k) xs) := by
  induction xs generalizing f with
  | nil => simp only [cofactor, Semiring.mul_zero, finSum_zero]
  | cons x xs ih =>
    simp only [cofactor]
    rw [ih (fun k s => f k (x::s))]
    have e : (fun k => c k * (v x * f k xs - cofactor v (fun s => f k (x::s)) xs)) =
        (fun k => v x * (c k * f k xs) - c k * cofactor v (fun s => f k (x::s)) xs) := by
      funext k; grind only
    rw [e, finSum_sub, finSum_scale]

/-- Multilinearity at any column of a rectangular minor. -/
theorem minor_column_sum (A : I → J → F) (pre : List J) (j : J) (js : List J)
    (basis : Fin h → J) (c : Fin h → F) (comb : ∀ i, A i j = finSum (fun k => c k * A i (basis k))) :
    ∀ xs, minor A (pre ++ j::js) xs =
      finSum (fun k => c k * minor A (pre ++ basis k :: js) xs) := by
  induction pre with
  | nil =>
    intro xs
    simp only [List.nil_append, minor]
    rw [show (fun i => A i j) = _ from funext comb]
    exact cofactor_sum_col _ _ _ _
  | cons t pre ih =>
    intro xs
    simp only [List.cons_append, minor]
    rw [show minor A (pre ++ j::js) = _ from funext ih]
    exact cofactor_sum_body _ _ _ _

private theorem minor_basis {h : Nat} (A : OpOver F h) (xs : List (Fin h)) (len : xs.length = h) :
    minor A xs (List.finRange h) = opDet A * minor (opId (F := F)) xs (List.finRange h) := by
  let rs := List.finRange h
  let t : OpOver F h := opTranspose A
  have swapA := minor_alternates t rs
  have swapI := minor_alternates (opTranspose (opId (F := F) (h := h))) rs
  have eq := alt_basis_ext_of_duplicates swapA (g := fun s => opDet A * minor (opTranspose opId) rs s)
    (fun p a b s => by dsimp only; rw [swapI p a b s]; grind only)
    (fun s hd => by
      rw [zero_duplicate_of_adjacent swapA (minor_adjacent_duplicate t rs) hd,
        zero_duplicate_of_adjacent swapI (minor_adjacent_duplicate _ rs) hd, Semiring.mul_zero])
    (by change opDet (opTranspose A) = opDet A * opDet (opTranspose opId)
        rw [opDet_transpose, opDet_transpose, opDet_id, Semiring.mul_one]) xs len
  change minor (fun j i => A i j) rs xs = opDet A * minor (fun j i => opId i j) rs xs at eq
  rw [minor_transpose A rs xs, minor_transpose opId rs xs] at eq
  exact eq

/-- The determinant of a composition of arbitrary finite square operators.
Multilinearity replaces each input column by its coordinate expansion; alternating
basis tuples then recover the determinant's unique top-degree coefficient. -/
@[ton_fold] theorem opDet_comp (A B : OpOver F h) : opDet (opComp A B) = opDet A * opDet B := by
  let rs := List.finRange h
  let eval : Fin h → VecOver F h → F := fun i v => v i
  let a : Fin h → VecOver F h := fun k i => A i k
  let e : Fin h → VecOver F h := fun k i => opId i k
  have expand (cs : List (VecOver F h)) : ∀ pre : List (Fin h), pre.length + cs.length = h →
      minor eval (pre.map a ++ cs.map (opMulVec A)) rs =
        opDet A * minor eval (pre.map e ++ cs) rs := by
    induction cs with
    | nil =>
      intro pre len
      simp only [List.map_nil, List.append_nil, minor_map_cols]
      exact minor_basis A pre (by simpa using len)
    | cons c cs ih =>
      intro pre len
      simp only [List.map_cons]
      have hA (i : Fin h) : eval i (opMulVec A c) = finSum (fun k => c k * eval i (a k)) :=
        finSum_congr fun k => CommSemiring.mul_comm ..
      have hI (i : Fin h) : eval i c = finSum (fun k => c k * eval i (e k)) := by
        have idEq := congrFun (opId_mulVec c) i
        exact idEq.symm.trans (finSum_congr fun k => CommSemiring.mul_comm ..)
      rw [minor_column_sum eval (pre.map a) _ _ a c hA,
          minor_column_sum eval (pre.map e) _ _ e c hI, ← finSum_scale]
      apply finSum_congr
      intro k
      have eq := ih (pre ++ [k]) (by simp at len ⊢; omega)
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append] at eq
      rw [eq]; grind only
  have out := expand (rs.map (fun j i => B i j)) [] (by simp [rs])
  simp only [List.map_nil, List.nil_append, List.map_map, minor_map_cols] at out
  exact out

end RingDeterminants

variable [Scalar F] {I : Type v} {J : Type w} {k r : Nat}

/-- For ordered scalars, sign reversal alone forces an alternating
function to vanish on repeated arguments. -/
theorem alternating_zero_duplicate {f : List I → F} (hf : Alternates f)
    {xs : List I} (dup : ¬xs.Nodup) : f xs=0 :=
  zero_duplicate_of_adjacent hf (fun pre a rest => by have := hf pre a a rest; grind only) dup

theorem alt_basis_ext {f g : List (Fin h) → F} (hf : Alternates f) (hg : Alternates g)
    (basis : f (List.finRange h) = g (List.finRange h)) (xs : List (Fin h)) (len : xs.length = h) :
    f xs = g xs :=
  alt_basis_ext_of_duplicates hf hg (fun _ hd =>
    (alternating_zero_duplicate hf hd).trans (alternating_zero_duplicate hg hd).symm) basis xs len



/-- Mixed Gram table. Columns of both frames are represented as ambient vectors. -/
def crossGram (w : VecOver F h) (g : Fin r → VecOver F h) (u : Fin k → VecOver F h) :
    Fin r → Fin k → F := fun i j => wDot w (g i) (u j)

/-- The weighted frame operator sends v to the sum of gᵢ ⟨gᵢ,v⟩. -/
def frameOp (w : VecOver F h) (g : Fin r → VecOver F h) (v : VecOver F h) : VecOver F h :=
  linearCombination (fun i => wDot w (g i) v) g

/-- Coordinates of the weighted orthogonal projection onto a frame with Gram inverse inv. -/
def frameCoordinates (w : VecOver F h) (u : Fin k → VecOver F h) (inv : OpOver F k)
    (v : VecOver F h) : VecOver F k :=
  opMulVec inv (fun i => wDot w (u i) v)

def frameProjection (w : VecOver F h) (u : Fin k → VecOver F h) (inv : OpOver F k)
    (v : VecOver F h) : VecOver F h :=
  linearCombination (frameCoordinates w u inv v) u

/-- The normal equation: the projected vector has the same inner product with
every frame vector as the original. This characterizes the orthogonal projection. -/
@[ton_fold] theorem frameProjection_inner (w : VecOver F h) (u : Fin k → VecOver F h)
    (inv : OpOver F k) (hinv : opComp (gram w u) inv = opId) (v : VecOver F h) (i : Fin k) :
    wDot w (u i) (frameProjection w u inv v) = wDot w (u i) v := by
  unfold frameProjection
  rw [wDot_linearCombination_right]
  calc
    _ = opMulVec (gram w u) (frameCoordinates w u inv v) i :=
      finSum_congr fun j => CommSemiring.mul_comm _ _
    _ = _ := by
      unfold frameCoordinates
      rw [← opComp_mulVec, hinv, opId_mulVec]

/-- Matrix of the frame operator followed by projection, in the basis u. -/
def compressedGramOp (w : VecOver F h) (u : Fin k → VecOver F h) (g : Fin r → VecOver F h)
    (inv : OpOver F k) : OpOver F k :=
  fun i j => frameCoordinates w u inv (frameOp w g (u j)) i

/-- The compressed operator satisfies the rectangular normal equations even if
the number of columns of g differs from the rank of the projection. -/
@[ton_fold] theorem compressedGramOp_normal (w : VecOver F h) (u : Fin k → VecOver F h)
    (g : Fin r → VecOver F h) (inv : OpOver F k) (hinv : opComp (gram w u) inv = opId) :
    opComp (gram w u) (compressedGramOp w u g inv) =
      fun i j => finSum fun a => crossGram w g u a i * crossGram w g u a j := by
  funext i j
  change opMulVec (gram w u) (opMulVec inv (fun l => wDot w (u l) (frameOp w g (u j)))) i = _
  rw [← opComp_mulVec, hinv, opId_mulVec]
  unfold frameOp
  rw [wDot_linearCombination_right]
  exact finSum_congr fun a => by rw [wDot_symm w (u i) (g a)]; exact CommSemiring.mul_comm _ _

/-- The determinant of the Gram matrix times that of the compressed frame
operator equals the square of the mixed Gram determinant in every finite rank. -/
@[ton_law] theorem compressedGramOp_det (w : VecOver F h) (u g : Fin k → VecOver F h)
    (inv : OpOver F k) (hinv : opComp (gram w u) inv = opId) :
    opDet (gram w u) * opDet (compressedGramOp w u g inv) = opDet (crossGram w g u)^2 := by
  have normal : opComp (gram w u) (compressedGramOp w u g inv) =
    opComp (opTranspose (crossGram w g u)) (crossGram w g u) :=
    compressedGramOp_normal w u g inv hinv
  have eq := congrArg opDet normal
  simpa only [opDet_comp, opDet_transpose, Semiring.pow_two] using eq

/-- Rows of C give the coefficients of the new frame in the old one. -/
def frameChange (C : OpOver F k) (v : Fin k → VecOver F h) : Fin k → VecOver F h :=
  fun i => linearCombination (C i) v

/-- Gram congruence for an arbitrary change of generators, including singular ones. -/
@[ton_fold] theorem gram_frameChange (w : VecOver F h) (v : Fin k → VecOver F h) (C : OpOver F k) :
    gram w (frameChange C v) = opComp (opComp C (gram w v)) (opTranspose C) := by
  funext i j
  change wDot w (linearCombination (C i) v) (linearCombination (C j) v) =
    opMulVec (opComp C (gram w v)) (C j) i
  rw [opComp_mulVec, gram_inner]
  rfl

/-- Squared volume factors as the squared determinant of the generators'
coefficient table times the Gram determinant of the underlying frame. -/
@[ton_law] theorem gram_volume_factor (w : VecOver F h) (v : Fin k → VecOver F h) (C : OpOver F k) :
    opDet (gram w (frameChange C v)) = opDet C ^ 2 * opDet (gram w v) := by
  rw [gram_frameChange, opDet_comp, opDet_comp, opDet_transpose]; grind only

@[ton_fold] theorem opDet_zero_dim (A : OpOver F 0) : opDet A = 1 := rfl

@[ton_fold] theorem opDet_one_dim (A : OpOver F 1) : opDet A = A 0 0 := by
  change A 0 0 * 1 - 0 = _
  grind only

@[ton_fold] theorem opDet_two_dim (A : OpOver F 2) : opDet A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  change A 0 0 * (A 1 1 * 1 - 0) - (A 1 0 * (A 0 1 * 1 - 0) - 0) = _
  grind only


@[ton_fold] theorem wDot_sub_right (w u v z : VecOver F h) :
    wDot w u (vecSub v z) = wDot w u v - wDot w u z := by
  unfold wDot vecSub
  rw [← finSum_sub]
  exact finSum_congr fun i => by grind only

/-- The residual is orthogonal to the entire frame (hence to its span). -/
@[ton_fold] theorem frameProjection_residual (w : VecOver F h) (u : Fin k → VecOver F h)
    (inv : OpOver F k) (hinv : opComp (gram w u) inv = opId) (v : VecOver F h) (a : VecOver F k) :
    wDot w (linearCombination a u) (vecSub v (frameProjection w u inv v)) = 0 := by
  rw [wDot_linearCombination_left]
  apply Eq.trans _ (finSum_zero k)
  apply finSum_congr
  intro i
  rw [wDot_sub_right, frameProjection_inner w u inv hinv]
  grind only

@[ton_fold] theorem frameProjection_idempotent (w : VecOver F h) (u : Fin k → VecOver F h)
    (inv : OpOver F k) (hinv : opComp (gram w u) inv = opId) (v : VecOver F h) :
    frameProjection w u inv (frameProjection w u inv v) = frameProjection w u inv v := by
  have hpair : (fun i => wDot w (u i) (frameProjection w u inv v)) = (fun i => wDot w (u i) v) :=
    funext (frameProjection_inner w u inv hinv v)
  exact congrArg (fun x => linearCombination (opMulVec inv x) u) hpair

/-- Replace one row of an operator. -/
def replaceRow (A : OpOver F h) (j : Fin h) (v : VecOver F h) : OpOver F h :=
  fun l => if l = j then v else A l

private theorem opDet_as_rows (A : OpOver F h) :
    opDet A = minor (fun i (v : VecOver F h) => v i) ((List.finRange h).map A) (List.finRange h) := by
  rw [minor_map_cols]
  exact (opDet_transpose A).symm

/-- Expanding a replacement row into elementary basis rows computes its determinant linearly. -/
theorem opDet_replaceRow_linear (A : OpOver F h) (j : Fin h) (v : VecOver F h) :
    opDet (replaceRow A j v) = finSum (fun k => v k * opDet (replaceRow A j (opId k))) := by
  let rs := List.finRange h
  obtain ⟨pre, post, split⟩ := List.append_of_mem (List.mem_finRange j)
  have nd := List.nodup_finRange h
  rw [split] at nd
  have first (i : Fin h) (hi : i ∈ pre) : i ≠ j :=
    (List.nodup_append.mp nd).2.2 i hi j (List.mem_cons_self ..)
  have last (i : Fin h) (hi : i ∈ post) : i ≠ j :=
    fun he => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (he ▸ hi)
  have replace (x : VecOver F h) :
      rs.map (replaceRow A j x) = pre.map A ++ x :: post.map A := by
    unfold rs
    rw [split, List.map_append, List.map_cons]
    have eq₁ := List.map_congr_left (f := replaceRow A j x) (g := A) (l := pre)
      (fun i hi => by simp [replaceRow, first i hi])
    have eq₂ := List.map_congr_left (f := replaceRow A j x) (g := A) (l := post)
      (fun i hi => by simp [replaceRow, last i hi])
    simp only [eq₁, eq₂, replaceRow, ↓reduceIte]
  let eval : Fin h → VecOver F h → F := fun i x => x i
  have ex :=
    minor_column_sum eval (pre.map A) v (post.map A) (fun k => opId k) v
      (fun i => (congrFun (opId_mulVec v) i).symm.trans (finSum_congr fun k => by
        by_cases hki : i = k <;> simp [eval, opId, hki, Ne.symm, Semiring.mul_one,
          Semiring.one_mul, Semiring.mul_zero, Semiring.zero_mul])) rs
  rw [opDet_as_rows, replace]
  refine ex.trans (finSum_congr fun k => congrArg (v k * ·) ?_)
  rw [opDet_as_rows, replace]

/-- Repeating a row annihilates the determinant. -/
theorem opDet_repeated_row (A : OpOver F h) (i j : Fin h) (ne : i ≠ j) :
    opDet (replaceRow A j (A i)) = 0 := by
  rw [opDet_as_rows, ← minor_transpose]
  apply alternating_zero_duplicate (minor_alternates _ _)
  let rows := (List.finRange h).map (replaceRow A j (A i))
  intro hd
  have hi : i.val < rows.length := by simp [rows]
  have hj : j.val < rows.length := by simp [rows]
  apply ne
  apply Fin.ext
  apply List.Nodup.getElem_inj (xs := rows) (i := i.val) (j := j.val) (hi := hi) (hj := hj) hd |>.mp
  simp [rows, replaceRow, ne]

/-- Adjugate entries are cofactors, obtained by substituting elementary coordinates. -/
def opAdjugate (A : OpOver F h) : OpOver F h := fun k j => opDet (replaceRow A j (opId k))

@[ton_fold] theorem opComp_adjugate (A : OpOver F h) :
    opComp A (opAdjugate A) = fun i j => opDet A * opId i j := by
  funext i j
  change finSum (fun k => A i k * opDet (replaceRow A j (opId k))) = _
  rw [← opDet_replaceRow_linear]
  by_cases e : i = j
  · subst j
    have eq : replaceRow A i (A i) = A := by funext k; by_cases he : k = i <;> simp [replaceRow, he]
    simp [eq, opId, Semiring.mul_one]
  · simp [opDet_repeated_row A i j e, opId, e, Semiring.mul_zero]

/-- Inverse computed from cofactors and the determinant. -/
def opInverse (A : OpOver F h) : OpOver F h := fun i j => (opDet A)⁻¹ * opAdjugate A i j

@[ton_fold] theorem opComp_inverse (A : OpOver F h) (hne : opDet A ≠ 0) :
    opComp A (opInverse A) = opId := by
  funext i j
  calc
    _ = finSum (fun k => (opDet A)⁻¹ * (A i k * opAdjugate A k j)) := finSum_congr fun k => by
      change A i k * ((opDet A)⁻¹ * opAdjugate A k j) = _
      grind only
    _ = _ := by
      rw [finSum_scale]
      change (opDet A)⁻¹ * opComp A (opAdjugate A) i j = opId i j
      rw [opComp_adjugate]
      change (opDet A)⁻¹ * (opDet A * opId i j) = opId i j
      rw [← Semiring.mul_assoc, Field.inv_mul_cancel hne, Semiring.one_mul]

@[ton_law] theorem compressedGramOp_det_of_nonzero (w : VecOver F h) {k : Nat}
    (u g : Fin k → VecOver F h) (hne : opDet (gram w u) ≠ 0) :
    opDet (gram w u) * opDet (compressedGramOp w u g (opInverse (gram w u))) = opDet (crossGram w g u)^2 :=
  compressedGramOp_det w u g _ (opComp_inverse _ hne)

/-- Matrix of pairings with the orthogonal projections of the right-hand
test vectors. The frame coordinates live in the projected space. -/
def projectedPairing (w : VecOver F h) (u y z : Fin k → VecOver F h)
    (inv : OpOver F k) : OpOver F k := fun i j => wDot w (y i) (frameProjection w u inv (z j))

@[ton_fold] theorem projectedPairing_factor (w : VecOver F h) (u y z : Fin k → VecOver F h)
    (inv : OpOver F k) : projectedPairing w u y z inv =
      opComp (crossGram w y u) (opComp inv (opTranspose (crossGram w z u))) := by
  funext i j
  unfold projectedPairing frameProjection
  rw [wDot_linearCombination_right]
  apply finSum_congr
  intro l
  rw [CommSemiring.mul_comm]
  change _ * opMulVec inv (fun a => wDot w (u a) (z j)) l =
    _ * opMulVec inv (fun a => wDot w (z j) (u a)) l
  exact congrArg (fun v => wDot w (y i) (u l) * opMulVec inv v l)
    (funext fun a => wDot_symm w (u a) (z j))

/-- The full-rank tested pairing minor has only one Gram determinant in
its denominator, independently of rank. The two test families may differ. -/
@[ton_law] theorem projectedPairing_det_balance (w : VecOver F h) (u y z : Fin k → VecOver F h)
    (inv : OpOver F k) (rightInv : opComp (gram w u) inv = opId) :
    opDet (gram w u) * opDet (projectedPairing w u y z inv) =
      opDet (crossGram w y u) * opDet (crossGram w z u) := by
  have h := congrArg opDet rightInv
  rw [opDet_comp, opDet_id] at h
  rw [projectedPairing_factor, opDet_comp, opDet_comp, opDet_transpose]
  grind only

end Determinants

attribute [ton_fold] finSum_zero finSum_add finSum_scale finSum_split
  opId_mulVec opComp_mulVec opMulVec_add opMulVec_scale
  wDot_add_left wDot_add_right wDot_scale_left wDot_scale_right wDot_zero_right
  wDot_linearCombination_left wDot_linearCombination_right

#print axioms listSum_zero
#print axioms listSum_perm
#print axioms listSum_hom
#print axioms listSum_append
#print axioms listSum_map
#print axioms listSum_add
#print axioms listSum_scale
#print axioms finSum_succ
#print axioms finSum_last
#print axioms finSum_split
#print axioms finSum_congr
#print axioms finSum_zero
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
#print axioms wDot_linearCombination_left
#print axioms wDot_linearCombination_right
#print axioms gram_inner
#print axioms gram_nonneg
#print axioms wDot_cauchy_schwarz
#print axioms selfAdjoint_eigenvecs_orthog
#print axioms commute_preserves_eigenspace
#print axioms involution_decomp
#print axioms involution_decomp_unique

end Kernel.Operators
