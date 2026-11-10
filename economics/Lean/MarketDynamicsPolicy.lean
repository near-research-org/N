import FTN
import MarketModel

/-!
The round024 scheduler on a complete two-trader/two-task market. All tasks in
this market are plus-family targets; no participant or budget is omitted.
The numerical constants and branches are the actual market024.py rules.
Durations/outcomes are external inputs, as they are in the Python harness.
This is a policy counterexample under admissible durations, not a claim that
an OS timing experiment is a theorem or that this market follows from FTN.
-/
namespace Economics.MarketDynamics
open Economics.Market
instance : Inhabited Account := ⟨⟨0,0⟩⟩

structure Trader where
  account : Account
  handicap : ℚ
  deriving Repr, DecidableEq, Inhabited

structure State where
  traders : List Trader
  proved : List Nat
  observations : List Observation
  failed : List (Nat × Nat)
  deriving Repr, DecidableEq, Inhabited

structure Task where
  level : Nat
  jitter : ℚ
  deriving Repr, DecidableEq, Inhabited

structure Bid where
  trader : Nat
  target : Task
  affordability : Nat
  quote : ℚ
  deriving Repr, DecidableEq, Inhabited

def depth (s : State) (target : Nat) : Nat :=
  min (target - ((s.proved.filter (· < target)).foldl max 0)) 8

def predicted (s : State) (t : Task) : ℚ :=
  predict s.observations "plus" (depth s t.level) t.jitter

def eligible (s : State) (p : Trader) (t : Task) : Bool :=
  decide ((1/20 : ℚ) < remaining p.account) && !(s.proved.contains t.level) &&
    !(s.failed.contains (t.level, depth s t.level))

def makeBids (s : State) (tasks : List Task) : List Bid :=
  s.traders.zipIdx.flatMap fun (p,i) =>
    tasks.filterMap fun t =>
      if eligible s p t then
        let c := predicted s t
        some ⟨i,t,if c ≤ remaining p.account then 0 else 1,c*p.handicap⟩
      else none

/-- Python sorts by affordability, adjusted quote, jitter, shuffled trader
index, target name. There are no ties requiring the last component here. -/
def bidLess (a b : Bid) : Bool :=
  if a.affordability != b.affordability then a.affordability < b.affordability
  else if a.quote != b.quote then a.quote < b.quote
  else if a.target.jitter != b.target.jitter then a.target.jitter < b.target.jitter
  else if a.trader != b.trader then a.trader < b.trader
  else a.target.level < b.target.level

def lowest (bids : List Bid) : Option Bid :=
  bids.foldl (fun best bid => match best with
    | none => some bid
    | some old => some (if bidLess bid old then bid else old)) none

def winner (s : State) (tasks : List Task) : Option Bid := lowest (makeBids s tasks)

def charge (traders : List Trader) (who : Nat) (elapsed : ℚ) : List Trader :=
  traders.mapIdx fun i p =>
    if i = who then {p with account := settle p.account elapsed} else p

/-- This is the censoring/blacklist asymmetry in `settle`, lines43–48: a
failure always enters `failed`, even when it is NOT used for price learning. -/
def settleOutcome (s : State) (bid : Bid) (success : Bool) (elapsed : ℚ) : State :=
  let key := depth s bid.target.level
  let p := s.traders[bid.trader]!
  let available := min cap (remaining p.account)
  let observed := learnedCost success elapsed available
  { traders := charge s.traders bid.trader elapsed
    proved := if success then bid.target.level :: s.proved else s.proved
    observations := s.observations ++ (observed.toList.map fun c => ⟨"plus",key,c⟩)
    failed := if success then s.failed else (bid.target.level,key) :: s.failed }

def tasks : List Task := [⟨1,1⟩, ⟨2,11/10⟩]
def initial : State :=
  ⟨[⟨⟨1/10,0⟩,1⟩, ⟨⟨1,0⟩,2⟩],[],[],[]⟩
def firstBid : Bid := ⟨1,⟨1,1⟩,0,2⟩
def afterFirst : State := settleOutcome initial firstBid true (1/20)
def secondBid : Bid := ⟨0,⟨2,11/10⟩,0,1/20⟩
def stopped : State := settleOutcome afterFirst secondBid false (1/10)

/-- Both supplied jitter values are in the original prior's [0.8,1.25] range. -/
theorem jitter_range : ∀ t ∈ tasks, (4/5 : ℚ) ≤ t.jitter ∧ t.jitter ≤ 5/4 := by
  decide +kernel

theorem initial_winner : winner initial tasks = some firstBid := by decide +kernel

theorem first_attempt_within_cap :
    (1/20 : ℚ) < min cap (remaining initial.traders[1]!.account) := by decide +kernel

theorem second_winner : winner afterFirst tasks = some secondBid := by decide +kernel

/-- The poor trader's second attempt is censored by its remaining budget;
it is not an uncensored eight-second failure. -/
theorem second_attempt_censored :
    min cap (remaining afterFirst.traders[0]!.account) = (1/10 : ℚ) ∧
    learnedCost false (1/10) (1/10) = none := by decide +kernel

/-- Price learning correctly leaves the sole public quote unchanged. -/
theorem censored_failure_not_learned : stopped.observations = afterFirst.observations := by decide +kernel

/-- Nevertheless, the target is now globally blacklisted for its unchanged key. -/
theorem censored_failure_blocks_everyone :
    stopped.failed = [(2,1)] ∧ winner stopped tasks = none := by decide +kernel

/-- A quarter-second successful attempt would fit the solvent trader's cap,
with exactly the same public bank and target, but the scheduler will not try it. -/
theorem affordable_work_stranded :
    (1/4 : ℚ) < min cap (remaining stopped.traders[1]!.account) ∧
    !(stopped.proved.contains 2) ∧
    winner stopped tasks = none := by decide +kernel

/-- Retrying ONLY the budget-censored failure restores the solvent candidate.
This does not remove genuine uncensored failures from the cache. -/
theorem retry_censored_restores_candidate :
    (winner {stopped with failed := []} tasks).map (fun b => b.trader) = some 1 := by decide +kernel

/-- A hypothetical successful quarter-second retry then completes both tasks.
The success event is stated explicitly, not proved from the scheduler. -/
theorem successful_retry_completes :
    let retry := (winner {stopped with failed := []} tasks).get!
    (settleOutcome {stopped with failed := []} retry true (1/4)).proved = [2,1] := by decide +kernel

/-- Candidate correction to the scheduler, kept separate from the original:
only a failure with an uncensored cost observation poisons the shared cache. -/
def settleCensorAware (s : State) (bid : Bid) (success : Bool) (elapsed : ℚ) : State :=
  let next := settleOutcome s bid success elapsed
  let available := min cap (remaining s.traders[bid.trader]!.account)
  if !success && (learnedCost success elapsed available).isNone
    then { next with failed := s.failed } else next

/-- For the actual counterexample, this one changed branch enables B's retry. -/
theorem censor_aware_policy_restores_retry :
    let corrected := settleCensorAware afterFirst secondBid false (1/10)
    (winner corrected tasks).map (fun b => b.trader) = some 1 := by decide +kernel

/-- Under the same explicit successful-work outcome, the corrected policy
completes both targets using the same original total budget. -/
theorem censor_aware_policy_completes :
    let corrected := settleCensorAware afterFirst secondBid false (1/10)
    let bid := (winner corrected tasks).get!
    let final := settleCensorAware corrected bid true (1/4)
    final.proved = [2,1] ∧
      final.traders[0]!.account.budget + final.traders[1]!.account.budget = 11/10 ∧
      final.traders[0]!.account.spent + final.traders[1]!.account.spent = 2/5 := by decide +kernel

#print axioms initial_winner
#print axioms second_winner
#print axioms censored_failure_not_learned
#print axioms censored_failure_blocks_everyone
#print axioms affordable_work_stranded
#print axioms retry_censored_restores_candidate
#print axioms successful_retry_completes
#print axioms censor_aware_policy_restores_retry
#print axioms censor_aware_policy_completes

end Economics.MarketDynamics
