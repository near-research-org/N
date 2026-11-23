import MarketOperationalChecker

/-!
The checked-theorem premise branch of `n/experiments/legacy-checker/N/src/lang/kernel.py` (490--517),
for the same first-order syntax as MarketOperationalChecker. The bank is checked
once by `checkBank`; premise matching does not substitute into a cited theorem.
Its ordered hypotheses must be precisely the required hypotheses followed by
terms from the supplied earlier-line references. Freshness and disjointness
conditions remain unsupported and are rejected rather than ignored.

`checkDed` and `checkOrElim` implement the instantiated `logic.n` higher-order
rule applications. Their source calculus is explicit below; it is not a claim
that these logical rules or the economic model have been derived from FTN.
Counters describe selected successful source events, not elapsed hardware time.
-/
namespace Economics.HigherOrder
open Economics.Operational

structure Receipt where
  hypotheses : List Term
  conclusion : Term
  certificate : List Step
  fresh : List Nat := []
  dv : List (Nat × Nat) := []
  deriving Repr, DecidableEq, Inhabited

abbrev Bank := List (String × Receipt)

structure Reference where
  name : String
  extras : List Nat := []
  deriving Repr, DecidableEq, Inhabited

structure Premise where
  hypotheses : List Term
  conclusion : Term
  deriving Repr, DecidableEq, Inhabited

structure MatchCost where
  theoremGets : Nat
  /-- The validation-loop read; excludes the second read constructing want_h. -/
  extraValidationReads : Nat
  statementPairComparisons : Nat
  deriving Repr, DecidableEq, Inhabited

structure MatchResult where
  extraTerms : List Term
  cost : MatchCost
  deriving Repr, DecidableEq, Inhabited

/-- Bank certification is a real execution of the existing certificate checker. -/
def checkBank (rules : List (String × Rule)) (bank : Bank) : Bool :=
  bank.all fun entry =>
    (check rules entry.2.hypotheses entry.2.conclusion entry.2.certificate).isSome

def readExtras (lines : List (Nat × Term)) : List Nat → Option (List Term)
  | [] => some []
  | ref :: refs => (lookup ref lines).bind fun term =>
      (readExtras lines refs).map (term :: ·)

/-- Source matcher after substitution of the outer rule's premise. -/
def matchPremise (bank : Bank) (lines : List (Nat × Term))
    (required : Premise) (ref : Reference) : Option MatchResult :=
  match lookup ref.name bank with
  | none => none
  | some receipt =>
      if receipt.fresh = [] ∧ receipt.dv = [] then
        match readExtras lines ref.extras with
        | none => none
        | some extraTerms =>
            if receipt.hypotheses = required.hypotheses ++ extraTerms ∧
                receipt.conclusion = required.conclusion then
              some ⟨extraTerms,⟨1,ref.extras.length,1⟩⟩
            else none
      else none

/-- Ordinary proof substitution/cut: discharge all old assumptions with proofs. -/
theorem derivable_cut {rules : List (String × Rule)} {oldHyps newHyps : List Term}
    {target : Term} (h : Derivable rules oldHyps target)
    (discharge : ∀ t ∈ oldHyps, Derivable rules newHyps t) :
    Derivable rules newHyps target := by
  induction h with
  | hypothesis ht => exact discharge _ ht
  | application mem s premises ih => exact Derivable.application mem s ih

theorem readExtras_sound {rules : List (String × Rule)} {hyps : List Term}
    {lines : List (Nat × Term)} (hL : LinesSound rules hyps lines)
    (refs : List Nat) {terms : List Term} (h : readExtras lines refs = some terms) :
    ∀ t ∈ terms, Derivable rules hyps t := by
  induction refs generalizing terms with
  | nil =>
      simp [readExtras] at h
      subst terms
      simp
  | cons ref refs ih =>
      unfold readExtras at h
      cases hl : lookup ref lines with
      | none => simp [hl] at h
      | some term =>
          simp only [hl,Option.bind_some] at h
          cases hr : readExtras lines refs with
          | none => simp [hr] at h
          | some rest =>
              simp only [hr,Option.map_some,Option.some.injEq] at h
              subst terms
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact hL ref t (lookup_mem hl)
              · exact ih hr t ht

theorem checked_receipt_sound {rules : List (String × Rule)} {bank : Bank}
    (hBank : checkBank rules bank = true) {name : String} {receipt : Receipt}
    (hm : (name,receipt) ∈ bank) :
    Derivable rules receipt.hypotheses receipt.conclusion := by
  have hc : (check rules receipt.hypotheses receipt.conclusion receipt.certificate).isSome = true :=
    (List.all_eq_true.mp hBank) (name,receipt) hm
  cases he : check rules receipt.hypotheses receipt.conclusion receipt.certificate with
  | none => simp [he] at hc
  | some final => exact check_sound he

/-- Every accepted premise really has its requested hypothetical derivation.
Additional receipt hypotheses are discharged using current earlier-line proofs. -/
theorem matchPremise_sound {rules : List (String × Rule)} {bank : Bank}
    {hyps : List Term} {lines : List (Nat × Term)} {required : Premise}
    {ref : Reference} {result : MatchResult}
    (hBank : checkBank rules bank = true) (hL : LinesSound rules hyps lines)
    (h : matchPremise bank lines required ref = some result) :
    Derivable rules (required.hypotheses ++ hyps) required.conclusion := by
  unfold matchPremise at h
  cases hr : lookup ref.name bank with
  | none => simp [hr] at h
  | some receipt =>
      simp only [hr] at h
      split at h
      next hflags =>
        cases he : readExtras lines ref.extras with
        | none => simp [he] at h
        | some extraTerms =>
            simp only [he] at h
            split at h
            next hsig =>
              have hc := checked_receipt_sound hBank (lookup_mem hr)
              rw [hsig.1,hsig.2] at hc
              apply derivable_cut hc
              intro t ht
              rcases List.mem_append.mp ht with ht | ht
              · exact Derivable.hypothesis (List.mem_append_left _ ht)
              · exact derivable_weaken (readExtras_sound hL ref.extras he t ht)
                  (fun p hp => List.mem_append_right _ hp)
            next => simp at h
      next => simp at h

/-- These three counters correspond to source control-flow events on acceptance.
The list/conclusion comparison is counted as one pair-comparison event because
Python's actual condition short-circuits, rather than assuming two comparisons.
`extraValidationReads` counts `extra_lines.append(lines[e])`; the repeated
`lines[e]` read while constructing `want_h` is deliberately outside this counter. -/
theorem matchPremise_cost {bank : Bank} {lines : List (Nat × Term)}
    {required : Premise} {ref : Reference} {result : MatchResult}
    (h : matchPremise bank lines required ref = some result) :
    result.cost = ⟨1,ref.extras.length,1⟩ := by
  unfold matchPremise at h
  split at h
  next => simp at h
  next receipt hr =>
    split at h
    next =>
      split at h
      next => simp at h
      next extraTerms he =>
        split at h
        next =>
          simp only [Option.some.injEq] at h
          subst result
          rfl
        next => simp at h
    next => simp at h

def implication (a b : Term) : Term := .app (.app (.symbol "imp") a) b
def disjunction (a b : Term) : Term := .app (.app (.symbol "or") a) b

/-- Explicit source-rule semantics. No constructor asserts these are FTN laws. -/
inductive SourceDerivable (rules : List (String × Rule)) : List Term → Term → Prop
  | ordinary : Derivable rules hyps t → SourceDerivable rules hyps t
  | deduction : SourceDerivable rules (a :: hyps) b →
      SourceDerivable rules hyps (implication a b)
  | cases : SourceDerivable rules hyps (disjunction a b) →
      SourceDerivable rules (a :: hyps) c →
      SourceDerivable rules (b :: hyps) c → SourceDerivable rules hyps c

def checkDed (bank : Bank) (lines : List (Nat × Term)) (a b : Term)
    (ref : Reference) : Option Term :=
  (matchPremise bank lines ⟨[a],b⟩ ref).map fun _ => implication a b

def checkOrElim (bank : Bank) (lines : List (Nat × Term)) (a b c : Term)
    (orLine : Nat) (leftRef rightRef : Reference) : Option Term :=
  if lookup orLine lines = some (disjunction a b) then
    (matchPremise bank lines ⟨[a],c⟩ leftRef).bind fun _ =>
      (matchPremise bank lines ⟨[b],c⟩ rightRef).map fun _ => c
  else none

theorem checkDed_sound {rules : List (String × Rule)} {bank : Bank}
    {hyps : List Term} {lines : List (Nat × Term)} {a b out : Term} {ref : Reference}
    (hBank : checkBank rules bank = true) (hL : LinesSound rules hyps lines)
    (h : checkDed bank lines a b ref = some out) : SourceDerivable rules hyps out := by
  unfold checkDed at h
  cases hm : matchPremise bank lines ⟨[a],b⟩ ref with
  | none => simp [hm] at h
  | some result =>
      simp only [hm,Option.map_some,Option.some.injEq] at h
      subst out
      apply SourceDerivable.deduction
      apply SourceDerivable.ordinary
      simpa using matchPremise_sound hBank hL hm

theorem checkOrElim_sound {rules : List (String × Rule)} {bank : Bank}
    {hyps : List Term} {lines : List (Nat × Term)} {a b c out : Term} {orLine : Nat}
    {leftRef rightRef : Reference}
    (hBank : checkBank rules bank = true) (hL : LinesSound rules hyps lines)
    (h : checkOrElim bank lines a b c orLine leftRef rightRef = some out) :
    SourceDerivable rules hyps out := by
  unfold checkOrElim at h
  split at h
  next hor =>
    cases hl : matchPremise bank lines ⟨[a],c⟩ leftRef with
    | none => simp [hl] at h
    | some leftResult =>
      simp only [hl,Option.bind_some] at h
      cases hr : matchPremise bank lines ⟨[b],c⟩ rightRef with
      | none => simp [hr] at h
      | some rightResult =>
        simp only [hr,Option.map_some,Option.some.injEq] at h
        subst out
        exact SourceDerivable.cases
          (.ordinary (hL orLine _ (lookup_mem hor)))
          (.ordinary (by simpa using matchPremise_sound hBank hL hl))
          (.ordinary (by simpa using matchPremise_sound hBank hL hr))
  next => simp at h

-- The actual logic.n or.l / or.r signatures; these are source axioms, not FTN laws.
def caseRules : List (String × Rule) :=
  [("or.l",⟨[.var 0],disjunction (.var 0) (.var 1)⟩),
   ("or.r",⟨[.var 1],disjunction (.var 0) (.var 1)⟩)]

def p : Term := .symbol "P"
def q : Term := .symbol "Q"
def r : Term := .symbol "R"
def s : Term := .symbol "S"
def pq : Term := disjunction p q

def leftReceipt : Receipt :=
  ⟨[p],pq,[⟨2,"or.l",[(0,p),(1,q)],[1]⟩],[],[]⟩
def rightReceipt : Receipt :=
  ⟨[q],pq,[⟨2,"or.r",[(0,p),(1,q)],[1]⟩],[],[]⟩
def extraReceipt : Receipt :=
  ⟨[p,r],pq,[⟨3,"or.l",[(0,p),(1,q)],[1]⟩],[],[]⟩
def twoExtraReceipt : Receipt :=
  ⟨[p,r,s],pq,[⟨4,"or.l",[(0,p),(1,q)],[1]⟩],[],[]⟩
def exampleBank : Bank :=
  [("case.left",leftReceipt),("case.right",rightReceipt),
   ("case.extra",extraReceipt),("case.two_extra",twoExtraReceipt)]

theorem exampleBank_checked : checkBank caseRules exampleBank = true := by decide +kernel

theorem ded_accepted : checkDed exampleBank [] p pq ⟨"case.left",[]⟩ =
    some (implication p pq) := by decide +kernel

theorem ded_extra_accepted : checkDed exampleBank [(1,r)] p pq ⟨"case.extra",[1]⟩ =
    some (implication p pq) := by decide +kernel

theorem orElim_accepted :
    checkOrElim exampleBank [(1,pq)] p q pq 1 ⟨"case.left",[]⟩ ⟨"case.right",[]⟩ =
      some pq := by decide +kernel

theorem ded_from_checked_bank : SourceDerivable caseRules [] (implication p pq) :=
  checkDed_sound exampleBank_checked (by simp [LinesSound]) ded_accepted

theorem ded_with_discharged_extra : SourceDerivable caseRules [r] (implication p pq) :=
  checkDed_sound exampleBank_checked
    (by intro label term hm; simp only [List.mem_singleton,Prod.mk.injEq] at hm
        rcases hm with ⟨rfl,rfl⟩; exact .hypothesis (by simp)) ded_extra_accepted

theorem orElim_from_checked_bank : SourceDerivable caseRules [pq] pq :=
  checkOrElim_sound exampleBank_checked
    (by intro label term hm; simp only [List.mem_singleton,Prod.mk.injEq] at hm
        rcases hm with ⟨rfl,rfl⟩; exact .hypothesis (by simp)) orElim_accepted

theorem source_rejection_controls :
    checkDed exampleBank [(1,r)] p pq ⟨"case.extra",[]⟩ = none ∧
    checkDed exampleBank [(1,r)] p pq ⟨"case.extra",[17]⟩ = none ∧
    checkDed exampleBank [] q pq ⟨"case.left",[]⟩ = none ∧
    checkDed exampleBank [] p p ⟨"case.left",[]⟩ = none ∧
    checkDed exampleBank [] p pq ⟨"missing",[]⟩ = none ∧
    checkDed exampleBank [(1,r),(2,s)] p pq ⟨"case.two_extra",[2,1]⟩ = none ∧
    checkDed [("fresh",{leftReceipt with fresh := [0]})] [] p pq ⟨"fresh",[]⟩ = none ∧
    checkDed [("dv",{leftReceipt with dv := [(0,1)]})] [] p pq ⟨"dv",[]⟩ = none :=
  by decide +kernel

#print axioms matchPremise_sound
#print axioms checkDed_sound
#print axioms checkOrElim_sound
#print axioms source_rejection_controls
end Economics.HigherOrder
