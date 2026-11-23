import Mathlib

/-! Proofs about function views of canonical N scopes. A view is a relation
between given values and candidate results. The calculus predicates require
proofs about that relation in the neighborhood or domain they use. -/

open Filter MeasureTheory Topology

namespace NCanonical.ScopeViews

section Relations

variable {Input Output : Type*}

def Determines (graph : Input → Output → Prop) (input : Input) : Prop :=
  ∃! result, graph input result

def Realizes (graph : Input → Output → Prop) (input : Input) (result : Output) : Prop :=
  Determines graph input ∧ graph input result

noncomputable def output (graph : Input → Output → Prop) (input : Input)
    (proof : Determines graph input) : Output :=
  Classical.choose proof.exists

theorem output_spec (graph : Input → Output → Prop) (input : Input)
    (proof : Determines graph input) : Realizes graph input (output graph input proof) :=
  ⟨proof, Classical.choose_spec proof.exists⟩

theorem realizes_of_graph_iff {graph : Input → Output → Prop} {input : Input} {value : Output}
    (exactGraph : ∀ result, graph input result ↔ result = value) : Realizes graph input value := by
  have valid := (exactGraph value).2 rfl
  exact ⟨⟨value, valid, fun result witness => (exactGraph result).1 witness⟩, valid⟩

private theorem eventually_agree {graph : Input → Output → Prop}
    {first second : Input → Output} {approach : Filter Input}
    (left : ∀ᶠ input in approach, Realizes graph input (first input))
    (right : ∀ᶠ input in approach, Realizes graph input (second input)) :
    first =ᶠ[approach] second := by
  filter_upwards [left, right] with input firstFacts secondFacts
  exact firstFacts.1.unique firstFacts.2 secondFacts.2

def Compose {Middle : Type*} (after : Middle → Output → Prop)
    (before : Input → Middle → Prop) (input : Input) (result : Output) : Prop :=
  ∃ middle, before input middle ∧ after middle result

theorem realizes_comp {Middle : Type*} {after : Middle → Output → Prop}
    {before : Input → Middle → Prop} {input : Input} {middle : Middle} {result : Output}
    (first : Realizes before input middle) (second : Realizes after middle result) :
    Realizes (Compose after before) input result := by
  have valid : Compose after before input result := ⟨middle, first.2, second.2⟩
  refine ⟨⟨result, valid, ?_⟩, valid⟩
  rintro alternative ⟨other, firstGraph, secondGraph⟩
  have same := first.1.unique firstGraph first.2
  exact second.1.unique (same ▸ secondGraph) second.2

end Relations

section Limits

variable {Input Output : Type*} [TopologicalSpace Output]

def Limit (graph : Input → Output → Prop) (approach : Filter Input) (target : Output) : Prop :=
  approach.NeBot ∧ ∃ family : Input → Output,
    (∀ᶠ input in approach, Realizes graph input (family input)) ∧
    Tendsto family approach (𝓝 target)

theorem limit_unique [T2Space Output] {graph : Input → Output → Prop} {approach : Filter Input}
    {left right : Output} (first : Limit graph approach left) (second : Limit graph approach right) :
    left = right := by
  obtain ⟨nontrivial, _, firstGraph, firstLimit⟩ := first
  obtain ⟨_, _, secondGraph, secondLimit⟩ := second
  let _ : Filter.NeBot approach := nontrivial
  exact tendsto_nhds_unique_of_eventuallyEq firstLimit secondLimit
    (eventually_agree firstGraph secondGraph)

end Limits

section Derivatives

variable {Input Output : Type*} [NormedAddCommGroup Input] [NormedSpace ℝ Input]
  [NormedAddCommGroup Output] [NormedSpace ℝ Output]

def HasDerivative (graph : Input → Output → Prop) (point : Input)
    (linear : Input →L[ℝ] Output) : Prop :=
  ∃ family : Input → Output,
    (∀ᶠ input in 𝓝 point, Realizes graph input (family input)) ∧
    HasFDerivAt family linear point

theorem derivative_unique {graph : Input → Output → Prop} {point : Input}
    {left right : Input →L[ℝ] Output}
    (first : HasDerivative graph point left) (second : HasDerivative graph point right) :
    left = right := by
  obtain ⟨_, firstGraph, firstDeriv⟩ := first
  obtain ⟨_, secondGraph, secondDeriv⟩ := second
  exact firstDeriv.unique (secondDeriv.congr_of_eventuallyEq (eventually_agree firstGraph secondGraph))

abbrev HasSlope (graph : ℝ → Output → Prop) (point : ℝ) (slope : Output) : Prop :=
  HasDerivative graph point (ContinuousLinearMap.toSpanSingleton ℝ slope)

def HasSecondDerivative (graph : Input → Output → Prop) (point : Input)
    (bilinear : Input →L[ℝ] (Input →L[ℝ] Output)) : Prop :=
  ∃ jacobian : Input → (Input →L[ℝ] Output),
    (∀ᶠ input in 𝓝 point, HasDerivative graph input (jacobian input)) ∧
    HasFDerivAt jacobian bilinear point

theorem second_derivative_unique {graph : Input → Output → Prop} {point : Input}
    {left right : Input →L[ℝ] (Input →L[ℝ] Output)}
    (first : HasSecondDerivative graph point left) (second : HasSecondDerivative graph point right) :
    left = right := by
  obtain ⟨firstFamily, firstGraph, firstDeriv⟩ := first
  obtain ⟨secondFamily, secondGraph, secondDeriv⟩ := second
  have same : firstFamily =ᶠ[𝓝 point] secondFamily := by
    filter_upwards [firstGraph, secondGraph] with input leftFacts rightFacts
    exact derivative_unique leftFacts rightFacts
  exact firstDeriv.unique (secondDeriv.congr_of_eventuallyEq same)

theorem hasDerivative_comp {Middle : Type*} [NormedAddCommGroup Middle] [NormedSpace ℝ Middle]
    {before : Input → Middle → Prop} {after : Middle → Output → Prop}
    {input : Input} {middle : Middle}
    {firstLinear : Input →L[ℝ] Middle} {secondLinear : Middle →L[ℝ] Output}
    (first : HasDerivative before input firstLinear)
    (second : HasDerivative after middle secondLinear) (atPoint : before input middle) :
    HasDerivative (Compose after before) input (secondLinear.comp firstLinear) := by
  obtain ⟨firstFamily, firstGraph, firstDeriv⟩ := first
  obtain ⟨secondFamily, secondGraph, secondDeriv⟩ := second
  have center := firstGraph.self_of_nhds
  have value : firstFamily input = middle := center.1.unique center.2 atPoint
  have approaches : Tendsto firstFamily (𝓝 input) (𝓝 middle) := by
    rw [← value]
    exact firstDeriv.continuousAt.tendsto
  rw [← value] at secondDeriv
  refine ⟨secondFamily ∘ firstFamily, ?_, secondDeriv.comp input firstDeriv⟩
  filter_upwards [firstGraph, approaches.eventually secondGraph] with _ leftFacts rightFacts
  exact realizes_comp leftFacts rightFacts

end Derivatives

section Integrals

variable {Output : Type*} [NormedAddCommGroup Output] [NormedSpace ℝ Output]

def Integral [CompleteSpace Output] (graph : ℝ → Output → Prop) (start finish : ℝ) (total : Output) : Prop :=
  ∃ family : ℝ → Output,
    (∀ᵐ input ∂volume.restrict (Set.uIoc start finish), Realizes graph input (family input)) ∧
    IntervalIntegrable family volume start finish ∧
    (∫ input in start..finish, family input) = total

variable [CompleteSpace Output]

theorem integral_unique {graph : ℝ → Output → Prop} {start finish : ℝ} {left right : Output}
    (first : Integral graph start finish left) (second : Integral graph start finish right) :
    left = right := by
  obtain ⟨_, firstGraph, _, rfl⟩ := first
  obtain ⟨_, secondGraph, _, rfl⟩ := second
  exact intervalIntegral.integral_congr_ae_restrict (eventually_agree firstGraph secondGraph)

theorem integral_of_hasSlope {valueGraph rateGraph : ℝ → Output → Prop}
    {family rate : ℝ → Output} {start finish : ℝ}
    (values : ∀ point ∈ Set.uIcc start finish,
      ∀ᶠ input in 𝓝 point, Realizes valueGraph input (family input))
    (slopes : ∀ point ∈ Set.uIcc start finish, HasSlope valueGraph point (rate point))
    (rates : ∀ᵐ point ∂volume.restrict (Set.uIoc start finish), Realizes rateGraph point (rate point))
    (integrable : IntervalIntegrable rate volume start finish) :
    Integral rateGraph start finish (family finish - family start) := by
  refine ⟨rate, rates, integrable, intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ integrable⟩
  intro point inside
  obtain ⟨_, agreement, deriv⟩ := slopes point inside
  simpa using (deriv.congr_of_eventuallyEq (eventually_agree (values point inside) agreement)).hasDerivAt

end Integrals

section ODEs

variable {State : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]

def SolvesODE (graph : (ℝ × State) → State → Prop) (times : Set ℝ)
    (trajectory : ℝ → State) : Prop :=
  ∀ time ∈ times, ∃ slope,
    Realizes graph (time, trajectory time) slope ∧ HasDerivAt trajectory slope time

def SolvesImplicitODE (graph : (ℝ × State) → State → Prop) (times : Set ℝ)
    (trajectory : ℝ → State) : Prop :=
  ∀ time ∈ times, ∃ slope,
    graph (time, trajectory time) slope ∧ HasDerivAt trajectory slope time

def InitialValue (times : Set ℝ) (time : ℝ) (state : State) (trajectory : ℝ → State) : Prop :=
  time ∈ times ∧ trajectory time = state

def SolvesIVP (graph : (ℝ × State) → State → Prop) (times : Set ℝ) (time : ℝ) (state : State)
    (trajectory : ℝ → State) : Prop :=
  InitialValue times time state trajectory ∧ SolvesODE graph times trajectory

def SolvesImplicitIVP (graph : (ℝ × State) → State → Prop) (times : Set ℝ) (time : ℝ)
    (state : State) (trajectory : ℝ → State) : Prop :=
  InitialValue times time state trajectory ∧ SolvesImplicitODE graph times trajectory

theorem solvesImplicitODE_of_solvesODE {graph : (ℝ × State) → State → Prop} {times : Set ℝ}
    {trajectory : ℝ → State} (solves : SolvesODE graph times trajectory) :
    SolvesImplicitODE graph times trajectory := by
  intro time inside
  obtain ⟨slope, facts, derivative⟩ := solves time inside
  exact ⟨slope, facts.2, derivative⟩

end ODEs

end NCanonical.ScopeViews
