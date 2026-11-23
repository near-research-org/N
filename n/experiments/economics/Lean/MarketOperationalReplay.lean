import MarketOperationalChecker

/-! Executable source-machine checks, not economic observations or predictions. -/
namespace Economics.OperationalReplay
open Economics.Operational

structure Case where
  name : String
  rules : List (String × Rule)
  goal : Term
  steps : List Step

def cases : List Case :=
  [⟨"bare",tickRules,target,bareCertificate⟩,
   ⟨"banked",bankedRules,target,bankedCertificate⟩,
   ⟨"bad_reference",tickRules,target,[⟨1,"tick.next",[(0,zero)],[17]⟩]⟩,
   ⟨"missing_substitution",tickRules,target,[⟨1,"tick.next",[],[17]⟩]⟩,
   ⟨"duplicate_label",tickRules,target,[⟨1,"tick.one",[],[]⟩,⟨1,"tick.one",[],[]⟩]⟩,
   ⟨"unknown_rule",tickRules,target,[⟨1,"missing",[],[]⟩]⟩,
   ⟨"wrong_premise",tickRules,target,
     [⟨1,"tick.one",[],[]⟩,⟨2,"tick.next",[(0,successor zero)],[1]⟩]⟩,
   ⟨"wrong_conclusion",tickRules,tick zero,bareCertificate⟩]

def output (c : Case) : Lean.Json :=
  let result := check c.rules [] c.goal c.steps
  Lean.Json.mkObj [
    ("id",Lean.toJson c.name),("status",Lean.toJson "source_machine_calculation"),
    ("accepted",Lean.toJson result.isSome),
    ("rule_gets",Lean.toJson (result.map fun s => s.cost.ruleGets)),
    ("line_references",Lean.toJson (result.map fun s => s.cost.lineReferences)),
    ("premise_equalities",Lean.toJson (result.map fun s => s.cost.premiseEqualities)),
    ("lean_term_substitution_visits",Lean.toJson (result.map fun s => s.cost.substitutionVisits))]

theorem case_count : cases.length = 8 := by decide +kernel
#print axioms case_count

end Economics.OperationalReplay

def main : IO Unit := do
  for c in Economics.OperationalReplay.cases do
    IO.println ((Economics.OperationalReplay.output c).compress)
