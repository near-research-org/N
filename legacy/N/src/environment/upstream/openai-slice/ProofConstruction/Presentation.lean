import ProofConstruction.AllSyntax
import RHSerialization.NativeDisplay

/-!+Computed native text with semantically bound inputs and retained scopes.

No certified interface takes an arbitrary input spelling. A Binding contains
an actual closed construction, its derived value, and renderability evidence.
Binding a body substitutes that construction at every input occurrence and
transports the construction proof. The retained term distinguishes domains
and scopes even when strings coincide.

Flat text is returned only for finite admitted spellings. Completion and
nonliteral root degrees retain their typed construction recipe and return
none, rather than inventing a flat spelling. This is not a raw-string parser,
nor a claim that every complex number has a finite closed native spelling.
-/
namespace ProofConstruction.Presentation
open RHSerialization.Native AllSyntax
noncomputable section

def Closed : Term → Prop
  | .input => False
  | .ring _ => True
  | .click _ a => Closed a
  | .wind a b => Closed a ∧ Closed b
  | .spin a b => Closed a ∧ Closed b
  | .root d a => Closed d ∧ Closed a
  | .power a e => Closed a ∧ Closed e
  | .phase _ => True
  | .completion stages => ∀ n, Closed (stages n)

def substitute (source : Term) : Term → Term
  | .input => source
  | .ring r => .ring r
  | .click k a => .click k (substitute source a)
  | .wind a b => .wind (substitute source a) (substitute source b)
  | .spin a b => .spin (substitute source a) (substitute source b)
  | .root d a => .root (substitute source d) (substitute source a)
  | .power a e => .power (substitute source a) (substitute source e)
  | .phase c => .phase c
  | .completion stages => .completion (fun n => substitute source (stages n))

theorem substitute_closed {source : Term} (closed : Closed source) (body : Term) :
    Closed (substitute source body) := by
  induction body with
  | input => exact closed
  | ring _ => trivial
  | click _ _ ih => exact ih
  | wind _ _ iha ihb => exact ⟨iha, ihb⟩
  | spin _ _ iha ihb => exact ⟨iha, ihb⟩
  | root _ _ ihd iha => exact ⟨ihd, iha⟩
  | power _ _ iha ihe => exact ⟨iha, ihe⟩
  | phase _ => trivial
  | completion _ ih => exact ih

/-- Every input occurrence receives the SAME constructed value and source. -/
theorem substitute_derivation {ambient value result : ℂ} {source body : Term}
    (sourceProof : Derives ambient source value) (bodyProof : Derives value body result) :
    Derives ambient (substitute source body) result := by
  induction bodyProof with
  | input => exact sourceProof
  | ring r => exact .ring r
  | click k _ hn ih => exact .click k ih hn
  | wind _ _ iha ihb => exact .wind iha ihb
  | spin _ _ iha ihb => exact .spin iha ihb
  | root _ _ hd ihd iha => exact .root ihd iha hd
  | power _ _ hd iha ihe => exact .power iha ihe hd
  | phase c hd => exact .phase c hd
  | completion _ hlim ih => exact .completion ih hlim

/-- Empty phase-ring data receives its explicit unit-ring spelling. A zero
phase count is presented by the equal whole-turn endpoint, retaining the
original count in the scoped term. It never uses the additive null literal. -/
def phaseText (c : RingClick) : String :=
  if c.count = 0 then "→τ1"
  else signedPrefix c.count (c.denominator == 1) ++
    String.join ((if c.rings.isEmpty then [unitLabel] else c.rings).map ringText)

/-- The phase-only endpoint canonicalization used by the display has a proof. -/
theorem zero_phase_matches_whole_turn (c : RingClick) (hc : c.count = 0) :
    c.phase = (⟨1, [unitLabel]⟩ : RingClick).phase := by
  have hc1 : c.phase = 1 := by simp [RingClick.phase, hc]
  have hunit : (⟨1, [unitLabel]⟩ : RingClick).phase = 1 := by
    apply (PhaseLaws.phase_eq_one_iff _).mpr
    exact dvd_refl 1
  exact hc1.trans hunit.symm

theorem empty_phase_matches_unit_ring (count : Int) :
    (⟨count, []⟩ : RingClick).phase = (⟨count, [unitLabel]⟩ : RingClick).phase := by
  rfl

def render (context : DisplayContext) : Term → Option String
  | .input => none
  | .ring r => some (match context with
      | .operand => ringText r
      | .action => signedPrefix (r.val : Int) true ++ "τ1")
  | .click k operand => do
      let text ← render .operand operand
      let isUnit := match operand with
        | .ring r => r.val == 1
        | _ => false
      if k == 0 && isUnit then some "≅"
      else some (signedPrefix k isUnit ++ text)
  | .wind a b => do
      let left ← render .action a
      let right ← render .action b
      some (left ++ right)
  | .spin a b => do
      let left ← render context a
      let right ← render context b
      some (left ++ right)
  | .root degree operand => match degree with
      | .ring r => do
          let text ← render .operand operand
          some ("→" ++ ringText r ++ text)
      | _ => none
  | .power base exponent => do
      let exponentText ← render .action exponent
      let baseText ← render .operand base
      some (exponentText ++ baseText)
  | .phase c => some (phaseText c)
  | .completion _ => none

def Renderable (term : Term) : Prop := ∀ context, ∃ text, render context term = some text

structure Binding where
  source : Term
  value : ℂ
  closed : Closed source
  renderable : Renderable source
  proof : Derives 0 source value

namespace Binding

def spelling (binding : Binding) (context : DisplayContext) : String :=
  (render context binding.source).getD ""

theorem spelling_is_computed (binding : Binding) (context : DisplayContext) :
    render context binding.source = some (binding.spelling context) := by
  obtain ⟨text, h⟩ := binding.renderable context
  simp only [spelling, h, Option.getD_some]

def ofRing (r : RingLabel) : Binding where
  source := .ring r
  value := r.val
  closed := trivial
  renderable := by intro context; cases context <;> exact ⟨_, rfl⟩
  proof := .ring r

def ofPhase (c : RingClick) : Binding where
  source := .phase c
  value := c.phase
  closed := trivial
  renderable := fun _ => ⟨_, rfl⟩
  proof := .phase c c.denominator_pos

/-- An arbitrary string cannot change the derived meaning of its supposed source. -/
theorem unit_value_forced (binding : Binding) (h : binding.source = AllSyntax.unit) :
    binding.value = 1 := by
  have hp := binding.proof
  rw [h] at hp
  exact hp.unique (AllSyntax.unit_derives 0)

theorem unit_spelling_forced (binding : Binding) (h : binding.source = AllSyntax.unit) :
    binding.spelling .action = "→τ1" := by
  simp only [spelling, h]
  rfl

theorem cannot_bind_unit_as_null (binding : Binding)
    (h : binding.source = AllSyntax.unit) : binding.value ≠ 0 := by
  rw [unit_value_forced binding h]
  exact one_ne_zero

end Binding

/-- The complete scoped recipe is always retained, including every completion
stage. Flat output is optional and is computed from this very same term. -/
structure Presented where
  term : Term
  value : ℂ
  closed : Closed term
  proof : Derives 0 term value

namespace Presented

/-- A completed or otherwise nonflat source can also be bound. Its retained
recipe is substituted directly; no finite spelling is demanded or invented. -/
def bindScoped (source : Presented) (body : Term) (value : ℂ)
    (proof : Derives source.value body value) : Presented :=
  ⟨substitute source.term body, value, substitute_closed source.closed body,
    substitute_derivation source.proof proof⟩

def bind (binding : Binding) (body : Term) (value : ℂ)
    (proof : Derives binding.value body value) : Presented :=
  ⟨substitute binding.source body, value, substitute_closed binding.closed body,
    substitute_derivation binding.proof proof⟩

def spelling (p : Presented) (context : DisplayContext := .action) : Option String :=
  render context p.term

theorem sound (p : Presented) : Meaning 0 p.term p.value := p.proof.sound

/-- A printed equation requires evidence that the two constructed values agree. -/
theorem equation (left right : Presented) (h : left.value = right.value) :
    Equation 0 left.term right.term := by
  have hl := left.proof
  rw [h] at hl
  exact .common hl right.proof

end Presented

/-- The exported display object retains its action/operand role alongside the
proved construction. The spelling is computed, not an independently set field. -/
structure ScopedDisplay where
  construction : Presented
  context : DisplayContext

def ScopedDisplay.spelling (display : ScopedDisplay) : Option String :=
  display.construction.spelling display.context

theorem ScopedDisplay.sound (display : ScopedDisplay) :
    Meaning 0 display.construction.term display.construction.value :=
  display.construction.sound

theorem unbound_input_has_no_text (context : DisplayContext) :
    render context .input = none := rfl

theorem completed_recipe_has_no_flat_text (context : DisplayContext) (stages : Nat → Term) :
    render context (.completion stages) = none := rfl

theorem empty_ring_phase_spelling : phaseText ⟨1, []⟩ = "→τ1" := rfl
theorem zero_phase_spelling : phaseText ⟨0, []⟩ = "→τ1" := rfl
theorem zero_phase_is_unit : (⟨0, []⟩ : RingClick).phase = 1 := PhaseLaws.phase_zero []
theorem additive_null_spelling : render .action AllSyntax.zero = some "≅" := rfl

def exampleBody : Term := .power (.ring twoLabel) (.wind AllSyntax.unit .input)
def quarterBinding : Binding := Binding.ofPhase quarterClick

theorem exampleBody_derives :
    Derives quarterBinding.value exampleBody ((2 : ℂ) ^ (1 + Complex.I)) := by
  have hq : quarterBinding.value = Complex.I := quarter_phase
  rw [hq]
  exact .power (.ring twoLabel) (.wind (AllSyntax.unit_derives _) .input)
    (Or.inl (by norm_num [twoLabel]))

def examplePresented : Presented :=
  Presented.bind quarterBinding exampleBody _ exampleBody_derives

theorem example_spelling : examplePresented.spelling = some "→τ1→1τ2τ2τ2" := rfl

theorem example_meaning :
    Meaning 0 examplePresented.term ((2 : ℂ) ^ (1 + Complex.I)) := examplePresented.sound

def quarterScalarTerm : Term := .click 1 (.spin (.ring twoLabel) (.ring twoLabel))

theorem quarterScalar_derives : Derives 0 quarterScalarTerm (1/4) := by
  convert Derives.click (z := 0) 1
    (Derives.spin (Derives.ring twoLabel) (Derives.ring twoLabel))
    (by norm_num [twoLabel]) using 1 <;> norm_num [quarterScalarTerm, twoLabel]

theorem same_quarter_text :
    render .action quarterScalarTerm = render .action (.phase quarterClick) := rfl

/-- Equal computed strings are still insufficient to prove an equation when
their retained domains disagree. The phase source cannot be rebound as 1/4. -/
theorem same_text_not_equation :
    ¬ Equation 0 quarterScalarTerm (.phase quarterClick) := by
  intro h
  have hp : Derives 0 (.phase quarterClick) Complex.I := by
    simpa only [quarter_phase] using
      (Derives.phase quarterClick quarterClick.denominator_pos :
        Derives 0 (.phase quarterClick) quarterClick.phase)
  have he := h.values_equal quarterScalar_derives.sound hp.sound
  have hre := congrArg Complex.re he
  norm_num at hre

#eval render .action (substitute (.phase quarterClick) exampleBody)
#eval phaseText ⟨1, []⟩
#eval phaseText ⟨0, []⟩

#print axioms substitute_derivation
#print axioms Binding.spelling_is_computed
#print axioms Binding.cannot_bind_unit_as_null
#print axioms zero_phase_matches_whole_turn
#print axioms empty_phase_matches_unit_ring
#print axioms Presented.sound
#print axioms Presented.equation
#print axioms example_meaning
#print axioms same_text_not_equation

end
end ProofConstruction.Presentation
