import MarketHigherOrder

/-! Replays concrete source-kernel higher-premise applications and reports selected
source events. These are operational checks, not empirical economics predictions.
The source bank is certified before any application is accepted. -/
namespace Economics.HigherOrderReplay
open Economics.Operational Economics.HigherOrder

def addCost (a b : MatchCost) : MatchCost :=
  ⟨a.theoremGets + b.theoremGets,
   a.extraValidationReads + b.extraValidationReads,
   a.statementPairComparisons + b.statementPairComparisons⟩

def costedDed (bank : Bank) (lines : List (Nat × Term)) (a b : Term)
    (ref : Reference) : Option (Term × MatchCost) :=
  (matchPremise bank lines ⟨[a],b⟩ ref).map fun result =>
    (implication a b,result.cost)

def costedOrElim (bank : Bank) (lines : List (Nat × Term)) (a b c : Term)
    (orLine : Nat) (leftRef rightRef : Reference) : Option (Term × MatchCost) :=
  if lookup orLine lines = some (disjunction a b) then
    (matchPremise bank lines ⟨[a],c⟩ leftRef).bind fun left =>
      (matchPremise bank lines ⟨[b],c⟩ rightRef).map fun right =>
        (c,addCost left.cost right.cost)
  else none

/-- Reporting a cost does not alter the actual checker result. -/
theorem costedDed_erases (bank : Bank) (lines : List (Nat × Term))
    (a b : Term) (ref : Reference) :
    (costedDed bank lines a b ref).map Prod.fst = checkDed bank lines a b ref := by
  unfold costedDed checkDed
  cases matchPremise bank lines ⟨[a],b⟩ ref <;> rfl

theorem costedOrElim_erases (bank : Bank) (lines : List (Nat × Term))
    (a b c : Term) (orLine : Nat) (leftRef rightRef : Reference) :
    (costedOrElim bank lines a b c orLine leftRef rightRef).map Prod.fst =
      checkOrElim bank lines a b c orLine leftRef rightRef := by
  unfold costedOrElim checkOrElim
  split
  · cases matchPremise bank lines ⟨[a],c⟩ leftRef <;>
      cases matchPremise bank lines ⟨[b],c⟩ rightRef <;> rfl
  · rfl

inductive Application where
  | ded (a b : Term) (ref : Reference)
  | orElim (a b c : Term) (orLine : Nat) (leftRef rightRef : Reference)

structure Case where
  name : String
  bank : Bank
  lines : List (Nat × Term)
  application : Application

def applyCosted (bank : Bank) (lines : List (Nat × Term)) :
    Application → Option (Term × MatchCost)
  | .ded a b ref => costedDed bank lines a b ref
  | .orElim a b c orLine leftRef rightRef =>
      costedOrElim bank lines a b c orLine leftRef rightRef

def evaluate (c : Case) : Option (Term × MatchCost) :=
  if checkBank caseRules c.bank then applyCosted c.bank c.lines c.application else none

/-- Each successful replay has a derivation in the actual implemented source-rule
calculus, provided its earlier lines have ordinary checked derivations. -/
theorem evaluate_sound {c : Case} {hyps : List Term} {out : Term} {cost : MatchCost}
    (hL : LinesSound caseRules hyps c.lines)
    (h : evaluate c = some (out,cost)) : SourceDerivable caseRules hyps out := by
  unfold evaluate at h
  split at h
  next hBank =>
    cases he : c.application with
    | ded a b ref =>
        have hm := costedDed_erases c.bank c.lines a b ref
        simp only [applyCosted,he] at h
        rw [h] at hm
        exact checkDed_sound hBank hL hm.symm
    | orElim a b d orLine leftRef rightRef =>
        have hm := costedOrElim_erases c.bank c.lines a b d orLine leftRef rightRef
        simp only [applyCosted,he] at h
        rw [h] at hm
        exact checkOrElim_sound hBank hL hm.symm
  next => simp at h

def cases : List Case :=
  [⟨"ded",exampleBank,[],.ded p pq ⟨"case.left",[]⟩⟩,
   ⟨"ded_extra",exampleBank,[(1,r)],.ded p pq ⟨"case.extra",[1]⟩⟩,
   ⟨"or_elim",exampleBank,[(1,pq)],
     .orElim p q pq 1 ⟨"case.left",[]⟩ ⟨"case.right",[]⟩⟩,
   ⟨"missing_extra",exampleBank,[(1,r)],.ded p pq ⟨"case.extra",[]⟩⟩,
   ⟨"unknown_extra",exampleBank,[(1,r)],.ded p pq ⟨"case.extra",[17]⟩⟩,
   ⟨"wrong_hypothesis",exampleBank,[],.ded p pq ⟨"case.right",[]⟩⟩,
   ⟨"wrong_conclusion",exampleBank,[],.ded p p ⟨"case.left",[]⟩⟩,
   ⟨"unknown_receipt",exampleBank,[],.ded p pq ⟨"missing",[]⟩⟩,
   ⟨"wrong_extra_order",exampleBank,[(1,r),(2,s)],
     .ded p pq ⟨"case.two_extra",[2,1]⟩⟩,
   -- The actual all.intro context syntax is outside this fragment. Only its
   -- nonempty freshness metadata is represented for this rejecting branch.
   ⟨"fresh_rule_receipt",[("all.intro",{leftReceipt with fresh := [0]})],[],
     .ded p pq ⟨"all.intro",[]⟩⟩]

def output (c : Case) : Lean.Json :=
  let result := evaluate c
  Lean.Json.mkObj [
    ("id",Lean.toJson c.name),("status",Lean.toJson "source_machine_calculation"),
    ("accepted",Lean.toJson result.isSome),
    ("theorem_gets",Lean.toJson (result.map fun x => x.2.theoremGets)),
    ("extra_validation_reads",Lean.toJson (result.map fun x => x.2.extraValidationReads)),
    ("statement_pair_comparisons",Lean.toJson (result.map fun x => x.2.statementPairComparisons))]

theorem acceptance_results : cases.map (fun c => (evaluate c).isSome) =
    [true,true,true,false,false,false,false,false,false,false] := by decide +kernel

theorem accepted_costs :
    (cases.take 3).map (fun c => (evaluate c).map Prod.snd) =
      [some ⟨1,0,1⟩,some ⟨1,1,1⟩,some ⟨2,0,2⟩] := by decide +kernel

#print axioms evaluate_sound
#print axioms costedDed_erases
#print axioms costedOrElim_erases
#print axioms acceptance_results
#print axioms accepted_costs
end Economics.HigherOrderReplay

def main : IO Unit := do
  for c in Economics.HigherOrderReplay.cases do
    IO.println ((Economics.HigherOrderReplay.output c).compress)
