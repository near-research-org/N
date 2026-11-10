import Duper

/-!
# N1Hammer

Wires Lean-auto's native prover to Duper. A goal handed to `auto` with a TPTP prover (E,
Vampire, Zipperposition) is translated by Lean-auto, the external prover returns the premises
its refutation used (premise selection), and Duper rebuilds a proof from those premises in
Lean. The proof term is then checked by Lean's kernel like any other; nothing from the external
prover is trusted. `n hammer` sets the options per call, so this file only binds the solver.

This is the same binding as Duper's own tests (`Duper/Tests/temp.lean`).
-/

open Lean Auto

@[rebind Auto.Native.solverFunc]
def N1Hammer.duperNative (lemmas _inhLemmas : Array Lemma) : MetaM Expr := do
  let (formulas, extraFormulas) ← Duper.autoLemmasToFormulas lemmas
  let formulas := formulas.map (fun f => (f.1, f.2.1, f.2.2.1, f.2.2.2, none))
  let extraFormulas := extraFormulas.map (fun f => (f.1, f.2.1, f.2.2.1, f.2.2.2, none))
  Duper.runDuperPortfolioMode formulas extraFormulas .none
    { portfolioMode := true,
      portfolioInstance := none,
      inhabitationReasoning := none,
      preprocessing := Duper.PreprocessingOption.NoPreprocessing,
      includeExpensiveRules := none,
      selFunction := none }
    .none
