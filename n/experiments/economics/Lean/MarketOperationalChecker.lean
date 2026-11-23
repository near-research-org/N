import FTN

/-!
Executable first-order, ordinary-premise fragment of n/experiments/legacy-checker/N/src/lang/kernel.py
`check_theorem`. A term is a variable, symbol, or binary application; repeated
application represents labelled first-order applications with ordered roles.
The parser/canonical-placement translation is outside this module. Contexts,
spread variables, binders, fresh/disjoint-variable conditions, rule premises,
builtins, and proof search are not implemented and are not silently accepted.

This checker performs substitution and earlier-line equality itself. Its accepted
certificates are proved sound for the inductive rule calculus below. Costs count
selected primitives: source-level rule-table gets, earlier-line references,
premise equalities, and node visits in this Lean first-order representation.
The latter are not the Python canonical-placement node count. They are not seconds,
CPU instructions, or a complete account of canonicalization and dictionary work.
-/
namespace Economics.Operational

inductive Term where
  | var : Nat → Term
  | symbol : String → Term
  | app : Term → Term → Term
  deriving Repr, DecidableEq, Inhabited

def Term.variables : Term → Finset Nat
  | .var n => {n}
  | .symbol _ => ∅
  | .app a b => a.variables ∪ b.variables

def Term.visits : Term → Nat
  | .var _ => 1
  | .symbol _ => 1
  | .app a b => a.visits + b.visits + 1

def lookup {K V : Type} [DecidableEq K] (key : K) : List (K × V) → Option V
  | [] => none
  | (k,v) :: rest => if key = k then some v else lookup key rest

theorem lookup_mem {K V : Type} [DecidableEq K] {key : K} {xs : List (K × V)} {v : V}
    (h : lookup key xs = some v) : (key,v) ∈ xs := by
  induction xs with
  | nil => simp [lookup] at h
  | cons kv xs ih =>
      rcases kv with ⟨k,x⟩
      by_cases hk : key = k
      · subst k
        simp [lookup] at h
        subst x
        simp
      · simp [lookup,hk] at h
        exact List.mem_cons_of_mem _ (ih h)

abbrev Substitution := List (Nat × Term)

def instantiate (s : Substitution) : Term → Term
  | .var n => (lookup n s).getD (.var n)
  | .symbol a => .symbol a
  | .app a b => .app (instantiate s a) (instantiate s b)

structure Rule where
  hypotheses : List Term
  conclusion : Term
  deriving Repr, DecidableEq, Inhabited

def Rule.variables (r : Rule) : Finset Nat :=
  (r.hypotheses.map Term.variables).foldr (· ∪ ·) r.conclusion.variables

def validSubstitution (r : Rule) (s : Substitution) : Bool :=
  decide ((s.map Prod.fst).Nodup ∧ (s.map Prod.fst).toFinset = r.variables ∧
    ∀ p ∈ s, p.2.variables = ∅)

structure Step where
  label : Nat
  ruleName : String
  substitution : Substitution
  references : List Nat
  deriving Repr, DecidableEq, Inhabited

structure Cost where
  ruleGets : Nat := 0
  lineReferences : Nat := 0
  premiseEqualities : Nat := 0
  substitutionVisits : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Cost.add (a b : Cost) : Cost :=
  ⟨a.ruleGets+b.ruleGets,a.lineReferences+b.lineReferences,
    a.premiseEqualities+b.premiseEqualities,a.substitutionVisits+b.substitutionVisits⟩

/-- Events with a direct counterpart in the original ordinary-premise loop. -/
def Cost.sourceOperations (c : Cost) : Nat :=
  c.ruleGets + c.lineReferences + c.premiseEqualities

def Cost.total (c : Cost) : Nat :=
  c.ruleGets+c.lineReferences+c.premiseEqualities+c.substitutionVisits

def stepCost (r : Rule) (st : Step) : Cost :=
  ⟨1,st.references.length,r.hypotheses.length,
    (r.hypotheses.map Term.visits).sum+r.conclusion.visits⟩

structure State where
  lines : List (Nat × Term)
  last : Option Term
  cost : Cost
  deriving Repr, DecidableEq, Inhabited

def premisesMatch (lines : List (Nat × Term)) (s : Substitution) :
    List Term → List Nat → Bool
  | [],[] => true
  | p::ps,ref::refs => decide (lookup ref lines = some (instantiate s p)) &&
      premisesMatch lines s ps refs
  | _,_ => false

def checkStep (rules : List (String × Rule)) (before : State) (st : Step) : Option State :=
  if (lookup st.label before.lines).isSome then none
  else match lookup st.ruleName rules with
    | none => none
    | some r =>
      if validSubstitution r st.substitution &&
          premisesMatch before.lines st.substitution r.hypotheses st.references then
        let out := instantiate st.substitution r.conclusion
        some ⟨(st.label,out)::before.lines,some out,before.cost.add (stepCost r st)⟩
      else none

def run (rules : List (String × Rule)) : State → List Step → Option State
  | state,[] => some state
  | state,st::steps => (checkStep rules state st).bind (fun next => run rules next steps)

def hypothesisLines : List Term → Nat → List (Nat × Term)
  | [],_ => []
  | t::ts,n => (n,t)::hypothesisLines ts (n+1)

def initial (hyps : List Term) : State := ⟨hypothesisLines hyps 1,none,{}⟩

def check (rules : List (String × Rule)) (hyps : List Term) (conclusion : Term)
    (steps : List Step) : Option State :=
  (run rules (initial hyps) steps).bind fun final =>
    if final.last = some conclusion then some final else none

/-- The ordinary substitution calculus checked by the implementation. -/
inductive Derivable (rules : List (String × Rule)) (hyps : List Term) : Term → Prop
  | hypothesis : t ∈ hyps → Derivable rules hyps t
  | application (mem : (name,r) ∈ rules) (s : Substitution)
      (premises : ∀ p ∈ r.hypotheses, Derivable rules hyps (instantiate s p)) :
      Derivable rules hyps (instantiate s r.conclusion)

def LinesSound (rules : List (String × Rule)) (hyps : List Term)
    (lines : List (Nat × Term)) : Prop :=
  ∀ label term, (label,term) ∈ lines → Derivable rules hyps term

structure SoundState (rules : List (String × Rule)) (hyps : List Term) (s : State) : Prop where
  lines : LinesSound rules hyps s.lines
  last : ∀ t, s.last = some t → Derivable rules hyps t

theorem premisesMatch_sound {rules : List (String × Rule)} {hyps : List Term}
    {lines : List (Nat × Term)} (hL : LinesSound rules hyps lines) (s : Substitution)
    (ps : List Term) (refs : List Nat) (h : premisesMatch lines s ps refs = true) :
    ∀ p ∈ ps, Derivable rules hyps (instantiate s p) := by
  induction ps generalizing refs with
  | nil => simp
  | cons p ps ih =>
      cases refs with
      | nil => simp [premisesMatch] at h
      | cons ref refs =>
          simp only [premisesMatch, Bool.and_eq_true, decide_eq_true_eq] at h
          intro t ht
          rcases List.mem_cons.mp ht with ht | ht
          · subst t
            exact hL ref _ (lookup_mem h.1)
          · exact ih refs h.2 t ht

theorem checkStep_sound {rules : List (String × Rule)} {hyps : List Term}
    {before after : State} {st : Step} (hb : SoundState rules hyps before)
    (h : checkStep rules before st = some after) : SoundState rules hyps after := by
  unfold checkStep at h
  split at h
  · simp at h
  · rename_i hfresh
    cases hr : lookup st.ruleName rules with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        have hp : premisesMatch before.lines st.substitution r.hypotheses st.references = true := hok.2
        have hout : Derivable rules hyps (instantiate st.substitution r.conclusion) :=
          Derivable.application (lookup_mem hr) st.substitution
            (premisesMatch_sound hb.lines _ _ _ hp)
        simp only [Option.some.injEq] at h
        subst after
        constructor
        · intro label term hm
          rcases List.mem_cons.mp hm with hm | hm
          · cases hm
            exact hout
          · exact hb.lines label term hm
        · intro t ht
          cases ht
          exact hout
      · simp at h

theorem run_sound {rules : List (String × Rule)} {hyps : List Term}
    {before after : State} (steps : List Step) (hb : SoundState rules hyps before)
    (h : run rules before steps = some after) : SoundState rules hyps after := by
  induction steps generalizing before with
  | nil => simp [run] at h; subst after; exact hb
  | cons st steps ih =>
      simp only [run] at h
      cases hs : checkStep rules before st with
      | none => simp [hs] at h
      | some next =>
          simp only [hs,Option.bind_some] at h
          exact ih (checkStep_sound hb hs) h

theorem hypothesisLines_mem {hyps : List Term} {start label : Nat} {t : Term}
    (h : (label,t) ∈ hypothesisLines hyps start) : t ∈ hyps := by
  induction hyps generalizing start with
  | nil => simp [hypothesisLines] at h
  | cons p ps ih =>
      simp only [hypothesisLines,List.mem_cons] at h
      rcases h with h | h
      · cases h
        simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem initial_sound (rules : List (String × Rule)) (hyps : List Term) :
    SoundState rules hyps (initial hyps) := by
  constructor
  · intro label term hm
    exact Derivable.hypothesis (hypothesisLines_mem hm)
  · intro t h
    simp [initial] at h

/-- No proof-search oracle or supplied soundness interface is assumed:
acceptance of this executable checker yields an actual rule derivation. -/
theorem check_sound {rules : List (String × Rule)} {hyps : List Term}
    {conclusion : Term} {steps : List Step} {final : State}
    (h : check rules hyps conclusion steps = some final) :
    Derivable rules hyps conclusion := by
  unfold check at h
  cases hr : run rules (initial hyps) steps with
  | none => simp [hr] at h
  | some state =>
      simp only [hr,Option.bind_some] at h
      split at h
      · rename_i hend
        exact (run_sound steps (initial_sound rules hyps) hr).last conclusion hend
      · simp at h

/-- Exactly one ordinary rule-table get is charged per accepted proof line. -/
theorem checkStep_ruleGets {rules : List (String × Rule)} {before after : State} {st : Step}
    (h : checkStep rules before st = some after) :
    after.cost.ruleGets = before.cost.ruleGets + 1 := by
  unfold checkStep at h
  split at h
  · simp at h
  · cases hr : lookup st.ruleName rules with
    | none => simp [hr] at h
    | some r =>
        simp only [hr] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst after
          rfl
        · simp at h

theorem run_ruleGets {rules : List (String × Rule)} {before after : State}
    (steps : List Step) (h : run rules before steps = some after) :
    after.cost.ruleGets = before.cost.ruleGets + steps.length := by
  induction steps generalizing before with
  | nil => simp [run] at h; subst after; simp
  | cons st steps ih =>
      simp only [run] at h
      cases hs : checkStep rules before st with
      | none => simp [hs] at h
      | some next =>
          simp only [hs,Option.bind_some] at h
          have hi := ih h
          have hc := checkStep_ruleGets hs
          simp only [List.length_cons]
          omega

theorem premisesMatch_lengths {lines : List (Nat × Term)} {s : Substitution}
    (ps : List Term) (refs : List Nat) (h : premisesMatch lines s ps refs = true) :
    ps.length = refs.length := by
  induction ps generalizing refs with
  | nil => cases refs <;> simp_all [premisesMatch]
  | cons p ps ih =>
      cases refs with
      | nil => simp [premisesMatch] at h
      | cons ref refs =>
          simp only [premisesMatch,Bool.and_eq_true] at h
          simp only [List.length_cons]
          exact congrArg Nat.succ (ih refs h.2)

/-- The accepted source-level ordinary step performs one rule get and one
reference validation plus premise equality for each reference. -/
theorem checkStep_sourceOperations {rules : List (String × Rule)}
    {before after : State} {st : Step}
    (h : checkStep rules before st = some after) :
    after.cost.sourceOperations = before.cost.sourceOperations + 1 + 2*st.references.length := by
  unfold checkStep at h
  split at h
  · simp at h
  · cases hr : lookup st.ruleName rules with
    | none => simp [hr] at h
    | some r =>
        simp only [hr] at h
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true] at hok
          have hn := premisesMatch_lengths r.hypotheses st.references hok.2
          simp only [Option.some.injEq] at h
          subst after
          simp only [Cost.sourceOperations,Cost.add,stepCost]
          omega
        · simp at h

def certificateSourceOperations : List Step → Nat
  | [] => 0
  | st::steps => 1 + 2*st.references.length + certificateSourceOperations steps

theorem run_sourceOperations {rules : List (String × Rule)} {before after : State}
    (steps : List Step) (h : run rules before steps = some after) :
    after.cost.sourceOperations = before.cost.sourceOperations + certificateSourceOperations steps := by
  induction steps generalizing before with
  | nil => simp [run] at h; subst after; simp [certificateSourceOperations]
  | cons st steps ih =>
      simp only [run] at h
      cases hs : checkStep rules before st with
      | none => simp [hs] at h
      | some next =>
          simp only [hs,Option.bind_some] at h
          have hi := ih h
          have hc := checkStep_sourceOperations hs
          simp only [certificateSourceOperations]
          omega

theorem check_sourceOperations {rules : List (String × Rule)} {hyps : List Term}
    {conclusion : Term} {steps : List Step} {final : State}
    (h : check rules hyps conclusion steps = some final) :
    final.cost.sourceOperations = certificateSourceOperations steps := by
  unfold check at h
  cases hr : run rules (initial hyps) steps with
  | none => simp [hr] at h
  | some state =>
      simp only [hr,Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst final
        simpa [initial,Cost.sourceOperations] using run_sourceOperations steps hr
      · simp at h

theorem check_ruleGets {rules : List (String × Rule)} {hyps : List Term}
    {conclusion : Term} {steps : List Step} {final : State}
    (h : check rules hyps conclusion steps = some final) :
    final.cost.ruleGets = steps.length := by
  unfold check at h
  cases hr : run rules (initial hyps) steps with
  | none => simp [hr] at h
  | some state =>
      simp only [hr,Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst final
        simpa [initial] using run_ruleGets steps hr
      · simp at h

theorem check_total_at_least_steps {rules : List (String × Rule)} {hyps : List Term}
    {conclusion : Term} {steps : List Step} {final : State}
    (h : check rules hyps conclusion steps = some final) :
    steps.length ≤ final.cost.total := by
  have hc := check_ruleGets h
  dsimp [Cost.total]
  omega

/-- Closed stored receipts are unchanged by any attempted substitution. -/
theorem instantiate_closed (t : Term) (h : t.variables = ∅) (s : Substitution) :
    instantiate s t = t := by
  induction t with
  | var n => simp [Term.variables] at h
  | symbol a => rfl
  | app a b ia ib =>
      have hh : a.variables = ∅ ∧ b.variables = ∅ := by
        simpa [Term.variables] using h
      simp only [instantiate,ia hh.1,ib hh.2]

theorem derivable_weaken {rules : List (String × Rule)} {hyps more : List Term} {t : Term}
    (h : Derivable rules hyps t) (hm : ∀ p ∈ hyps, p ∈ more) :
    Derivable rules more t := by
  induction h with
  | hypothesis hp => exact Derivable.hypothesis (hm _ hp)
  | application mem s premises ih =>
      exact Derivable.application mem s ih

/-- Adding a proved closed theorem to the rule bank is conservative. A later
certificate may use it in one line without adding a new logical axiom. -/
theorem bank_conservative {rules : List (String × Rule)} {hyps : List Term}
    {receipt target : Term} (name : String)
    (hreceipt : Derivable rules [] receipt) (hclosed : receipt.variables = ∅)
    (h : Derivable (rules ++ [(name,⟨[],receipt⟩)]) hyps target) :
    Derivable rules hyps target := by
  induction h with
  | hypothesis hp => exact Derivable.hypothesis hp
  | @application ruleName r mem s premises ih =>
      rcases List.mem_append.mp mem with hm | hm
      · exact Derivable.application hm s ih
      · simp only [List.mem_singleton,Prod.mk.injEq] at hm
        rcases hm with ⟨hn,hr⟩
        subst r
        rw [instantiate_closed receipt hclosed s]
        exact derivable_weaken hreceipt (by simp)

/-- Full checked-bank use: first check the stored closed receipt; then check
a second certificate using it. Both accepted results derive from original rules. -/
theorem checked_bank_use_sound {rules : List (String × Rule)} {hyps : List Term}
    {receipt target : Term} {receiptSteps laterSteps : List Step}
    {receiptState laterState : State} (name : String)
    (hclosed : receipt.variables = ∅)
    (hreceipt : check rules [] receipt receiptSteps = some receiptState)
    (hlater : check (rules ++ [(name,⟨[],receipt⟩)]) hyps target laterSteps = some laterState) :
    Derivable rules hyps target :=
  bank_conservative name (check_sound hreceipt) hclosed (check_sound hlater)

-- Source fragment: tick.one and tick.next, then a banked checked ground tick.
def zero : Term := .symbol "()"
def successor (t : Term) : Term := .app (.symbol "successor") t
def tick (t : Term) : Term := .app (.symbol "tick") t

def tickRules : List (String × Rule) :=
  [("tick.one",⟨[],tick zero⟩),
   ("tick.next",⟨[tick (.var 0)],tick (successor (.var 0))⟩)]

def bareCertificate : List Step :=
  [⟨1,"tick.one",[],[]⟩,
   ⟨2,"tick.next",[(0,zero)],[1]⟩,
   ⟨3,"tick.next",[(0,successor zero)],[2]⟩]

def target : Term := tick (successor (successor zero))
def bankedRules : List (String × Rule) := tickRules ++ [("bank.tick2",⟨[],target⟩)]
def bankedCertificate : List Step := [⟨1,"bank.tick2",[],[]⟩]

theorem bare_accepted : (check tickRules [] target bareCertificate).isSome = true := by decide +kernel

theorem banked_accepted : (check bankedRules [] target bankedCertificate).isSome = true := by decide +kernel

theorem bare_costs : (check tickRules [] target bareCertificate).map (fun s => s.cost) =
    some ⟨3,2,2,19⟩ := by decide +kernel

theorem banked_costs : (check bankedRules [] target bankedCertificate).map (fun s => s.cost) =
    some ⟨1,0,0,7⟩ := by decide +kernel

theorem rejects_bad_reference :
    check tickRules [] target [⟨1,"tick.next",[(0,zero)],[17]⟩] = none := by decide +kernel

theorem rejects_missing_substitution :
    check tickRules [] target [⟨1,"tick.next",[],[17]⟩] = none := by decide +kernel

theorem rejects_duplicate_label :
    check tickRules [] target [⟨1,"tick.one",[],[]⟩,⟨1,"tick.one",[],[]⟩] = none := by decide +kernel

theorem rejects_extra_substitution :
    check tickRules [] (tick zero) [⟨1,"tick.one",[(0,zero)],[]⟩] = none := by decide +kernel

theorem rejects_non_ground_substitution :
    check tickRules [tick (.var 4)] target [⟨2,"tick.next",[(0,.var 4)],[1]⟩] = none := by decide +kernel

theorem rejects_wrong_premise :
    check tickRules [tick zero] target [⟨2,"tick.next",[(0,successor zero)],[1]⟩] = none := by decide +kernel

theorem rejects_wrong_conclusion :
    check tickRules [] (tick zero) bareCertificate = none := by decide +kernel

#print axioms check_sourceOperations
#print axioms check_sound
#print axioms check_ruleGets
#print axioms check_total_at_least_steps
#print axioms checked_bank_use_sound
#print axioms run_ruleGets
#print axioms bare_accepted
#print axioms banked_accepted
#print axioms bare_costs
#print axioms banked_costs
#print axioms rejects_bad_reference
#print axioms rejects_missing_substitution
#print axioms rejects_duplicate_label
#print axioms rejects_extra_substitution
#print axioms rejects_non_ground_substitution
#print axioms rejects_wrong_premise
#print axioms rejects_wrong_conclusion

end Economics.Operational
