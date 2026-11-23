import FTNConfirmedSyntax

/-!
The confirmed FTN spellings, elaborated into FTNNative's checked semantics.
Enable with `open FTNNative` and `open scoped FTNSurfaceSyntax`.
Prime literals are checked; no composite spin, expression multiplication,
projection convention, or integration wrapper is introduced.
-/

namespace FTNSurfaceSyntax
open FTNNative

scoped notation "τ" => FTNNative.τ

/-- Internal elaboration of confirmed base normalization and numeral scaling.
Function application stays application. Juxtaposing arbitrary coefficient
variables must not silently introduce ordinary multiplication as composition. -/
syntax (name := coefficientApplication) "ftnCoefficientApply%" "(" term ")" "(" term ")" : term

private partial def normalizationFactors (stx : Lean.TSyntax `term) : Array (Lean.TSyntax `term) :=
  match stx with
  | `(ftnCoefficientApply% ($head) ($arg)) => (normalizationFactors head).push arg
  | `(($head)) => normalizationFactors head
  | _ => #[stx]

@[term_elab coefficientApplication]
private def elabCoefficientApplication : Lean.Elab.Term.TermElab := fun stx expectedType => do
  let `(ftnCoefficientApply% ($f) ($x)) := stx | Lean.Elab.throwUnsupportedSyntax
  let saved ← Lean.Elab.Term.saveState
  try
    return ← Lean.Elab.Term.withoutErrToSorry <|
      Lean.Elab.Term.elabTermAndSynthesize (← `($f $x)) expectedType
  catch _ =>
    saved.restore
  let head ← Lean.Elab.Term.elabTermAndSynthesize f none
  let headType ← Lean.Meta.whnf (← Lean.Meta.inferType head)
  if headType.isForall then
    Lean.Elab.Term.elabTerm (← `($f $x)) expectedType
  else
    for factor in normalizationFactors f do
      let factorExpr ← Lean.Elab.Term.elabTermAndSynthesize factor none
      let factorType ← Lean.Meta.inferType factorExpr
      let isPrime ← Lean.Meta.isDefEq factorType (Lean.mkConst ``FTNNative.PrimeBase)
      unless isPrime || factor.raw.isOfKind ``Lean.Parser.Term.num do
        Lean.throwErrorAt stx
          "Juxtaposing variable coefficients is not FTN composition. Use the accepted origin/projection meaning; ordinary scalar multiplication is not inferred."
    Lean.Elab.Term.elabTerm (← `((($f : ℝ) * ($x : ℝ)))) expectedType

private partial def coefficientSyntax (stx : Lean.Syntax) : Lean.MacroM Lean.Syntax := do
  if stx.isOfKind ``Lean.Parser.Term.app then
    let mut head : Lean.TSyntax `term := ⟨← coefficientSyntax stx[0]⟩
    for arg in stx[1].getArgs do
      let arg : Lean.TSyntax `term := ⟨← coefficientSyntax arg⟩
      head ← `(ftnCoefficientApply% ($head) ($arg))
    return head.raw
  else
    match stx with
    | .node info kind args => return .node info kind (← args.mapM coefficientSyntax)
    | other => return other

/-- A numeral attached to a coefficient variable denotes scalar multiplication. -/
scoped macro:max n:num noWs t:ident : term => `((($n : ℝ) * $t))

/-- This dot only attaches the spin unit to a real coefficient. -/
scoped syntax:70 (name := spinAmount) term:71 notFollowedBy(linebreak) "·" "τ" : term

scoped macro_rules (kind := spinAmount)
  | `($t:term · τ) => do
      let t : Lean.TSyntax `term := ⟨← coefficientSyntax t.raw⟩
      `((($t : ℝ) * FTNNative.τ))

scoped macro_rules
  | `(-τ) => `(((-1 : ℝ) * FTNNative.τ))

scoped syntax:80 (name := literalPower) (priority := high)
  num "^" term:80 : term

private partial def withoutParens (stx : Lean.Syntax) : Lean.Syntax :=
  if stx.isOfKind ``Lean.Parser.Term.paren then withoutParens stx[1] else stx

scoped macro_rules
  | `($p:num ^ $rhs:term) => do
      let value := withoutParens rhs.raw
      if value.isOfKind ``FTNSurfaceSyntax.spinAmount then
        let t : Lean.TSyntax `term := ⟨← coefficientSyntax value[0]⟩
        return ← `((⟨$p, by decide⟩ : FTNNative.PrimeBase) ^ (($t : ℝ) * FTNNative.τ))
      match (⟨value⟩ : Lean.TSyntax `term) with
      | `(τ) =>
          `((⟨$p, by decide⟩ : FTNNative.PrimeBase) ^ FTNNative.τ)
      | `(-τ) =>
          `((⟨$p, by decide⟩ : FTNNative.PrimeBase) ^ ((-1 : ℝ) * FTNNative.τ))
      | _ => `(HPow.hPow $p $rhs)

end FTNSurfaceSyntax

namespace FTNSurfaceChecks
open FTNNative
open scoped FTNSurfaceSyntax

theorem literal_full_turn : (2^τ).atOrigin :=
  prime_full_turn_at_origin _

theorem literal_half_turn : ¬ (2^((1/2)·τ)).atOrigin := by
  apply prime_partial_turn_not_origin <;> norm_num

theorem literal_normalization : (2^τ).normalize = ε^(2·τ) := by
  norm_num [Expression.normalize, Expression.epsilonAmount, Base.period, HPow.hPow]

theorem literal_shared_time :
    DistanceEq (2^((1/2)·τ)) (3^((1/3)·τ)) := by
  norm_num [DistanceEq, prime_amount]

theorem literal_shared_return : Meet (2^(3·τ)) (3^(2·τ)) :=
  two_three_meet

theorem variable_normalization (p : PrimeBase) (t : ℝ) :
    (p^(t·τ)).normalize = ε^((p t)·τ) :=
  normalize_prime p t

theorem variable_shared_time (p : PrimeBase) (t : ℝ) :
    DistanceEq (p^((t/p)·τ)) (ε^(t·τ)) := by
  change (p.val : ℝ) * (t / (p.val : ℝ)) = _
  rw [epsilon_amount]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  field_simp

theorem coefficient_function_application (f : ℝ → ℝ) (t : ℝ) :
    (ε^((f t)·τ)).epsilonAmount = f t := epsilon_amount _

theorem coefficient_curried_application (f : ℝ → ℝ → ℝ) (t : ℝ) :
    (ε^((f t t)·τ)).epsilonAmount = f t t := epsilon_amount _

theorem coefficient_products (p q : PrimeBase) (t : ℝ) :
    (ε^((p q t)·τ)).epsilonAmount = (p.val : ℝ) * (q.val : ℝ) * t :=
  epsilon_amount _

theorem literal_reverse : (ε^((-1)·τ)).epsilonAmount = -1 :=
  epsilon_reverse_amount

theorem literal_reverse_shorthand : (ε^(-τ)).epsilonAmount = -1 :=
  epsilon_reverse_amount

theorem prime_reverse_shorthand : (2^(-τ)).epsilonAmount = -2 := by
  norm_num [prime_amount]

example : (2^3 : ℕ) = 8 := by norm_num

theorem implicit_double (t : ℝ) : (2^((2t)·τ)).epsilonAmount = 4*t := by
  rw [prime_amount]
  norm_num
  ring

theorem implicit_zero (t : ℝ) : ε^((0t)·τ) = ε^(0·τ) := by
  simp only [zero_mul]

theorem implicit_sum (t : ℝ) : ε^((2t + 3t)·τ) = ε^((5t)·τ) := by
  congr 2
  ring

theorem implicit_rate (t : ℝ) :
    HasDerivAt (fun t : ℝ => (2^((2t)·τ)).epsilonAmount) 4 t := by
  convert prime_coefficient_rate (⟨2, Nat.prime_two⟩ : PrimeBase) 2 t using 1 <;> norm_num

end FTNSurfaceChecks

#print axioms FTNSurfaceChecks.literal_full_turn
#print axioms FTNSurfaceChecks.literal_half_turn
#print axioms FTNSurfaceChecks.literal_normalization
#print axioms FTNSurfaceChecks.literal_shared_time
#print axioms FTNSurfaceChecks.literal_shared_return
#print axioms FTNSurfaceChecks.variable_normalization
#print axioms FTNSurfaceChecks.variable_shared_time
#print axioms FTNSurfaceChecks.coefficient_function_application
#print axioms FTNSurfaceChecks.coefficient_curried_application
#print axioms FTNSurfaceChecks.coefficient_products
#print axioms FTNSurfaceChecks.implicit_double
#print axioms FTNSurfaceChecks.implicit_zero
#print axioms FTNSurfaceChecks.implicit_sum
#print axioms FTNSurfaceChecks.implicit_rate
