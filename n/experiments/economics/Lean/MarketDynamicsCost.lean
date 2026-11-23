import FTN
import MarketDynamicsPolicy

/-!
A cost obstruction for the actual market/search interface. The search engine
constructs its rule table by traversing *all* world rules on every attempt
(`n/experiments/legacy-checker/N/src/lang/tactics/search.py`, `Search.__init__`). Round024 quotes use
only task family and the capped ancestor-depth computed from current receipts.
The cost below counts those initialization rule inspections, not elapsed seconds
and not the cost of the later proof search. It is an exact operational component
which any full cost-preserving interpretation must account for.
-/
namespace Economics.MarketDynamics

structure RuleHeader where
  fresh : Bool
  higherOrderHypothesis : Bool
  deriving Repr, DecidableEq

/-- Port of the first rule-table comprehension in Search.__init__, including
one inspection for every supplied world rule even if it is filtered out. -/
def initializeRules : List RuleHeader → List RuleHeader × Nat
  | [] => ([],0)
  | r :: rs =>
      let (kept,count) := initializeRules rs
      (if !r.fresh && !r.higherOrderHypothesis then r :: kept else kept, count+1)

theorem initialization_inspects_every_rule (rules : List RuleHeader) :
    (initializeRules rules).2 = rules.length := by
  induction rules with
  | nil => rfl
  | cons r rs ih => simp [initializeRules, ih]

/-- Closed theorem headers are retained by the actual eligibility filter. -/
def closedTheorem : RuleHeader := ⟨false,false⟩

/-- A new closed, checked receipt adds initialization work even when its
statement will never be cited. This is not a wall-clock performance estimate. -/
theorem uncited_receipt_adds_work (rules : List RuleHeader) :
    (initializeRules (rules ++ [closedTheorem])).2 =
      (initializeRules rules).2 + 1 := by
  simp [initialization_inspects_every_rule]

/-- An initial bank can contain arbitrarily many fresh-named proofs of the same
true closed fact; these are the junk-bank experiments of round023. -/
structure CheckedReceipt where
  name : Nat
  statement : Nat
  checked : statement = statement

/-- Every entry is an actual Lean-checked equality, with a distinct name. -/
def junkBank (n : Nat) : List CheckedReceipt :=
  (List.range n).map fun i => ⟨i,0,rfl⟩

def bankHeaders (bank : List CheckedReceipt) : List RuleHeader :=
  bank.map fun _ => closedTheorem

/-- The price key reads the market's proved targets, not all the search rules. -/
def priceKey (s : State) (t : Task) : String × Nat := ("plus",depth s t.level)

/-- Fixed family/depth is not enough to recover even the initialization cost.
Both banks below consist entirely of checked closed facts; no false theorem
or untrusted proof is introduced to obtain the obstruction. -/
theorem no_key_only_initialization_cost (base : List RuleHeader) (s : State) (t : Task) :
    ¬ ∃ cost : String × Nat → Nat, ∀ n : Nat,
      cost (priceKey s t) = (initializeRules (base ++ bankHeaders (junkBank n))).2 := by
  rintro ⟨cost,h⟩
  have h0 := h 0
  have h1 := h 1
  simp [initialization_inspects_every_rule,bankHeaders,junkBank] at h0 h1
  omega

/-- The rule-inspection count is executable and can be paid in abstract ticks.
This inequality does not identify an inspection with a physical second. -/
theorem initialization_cost_lower_bound (base bank : List RuleHeader) :
    bank.length ≤ (initializeRules (base ++ bank)).2 := by
  simp [initialization_inspects_every_rule]

#print axioms initialization_inspects_every_rule
#print axioms uncited_receipt_adds_work
#print axioms no_key_only_initialization_cost
#print axioms initialization_cost_lower_bound

end Economics.MarketDynamics
