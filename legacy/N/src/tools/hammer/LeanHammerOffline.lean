import Hammer
import KernelArchive

set_library_suggestions Lean.LibrarySuggestions.empty

theorem n1_hammer_offline (p q : Prop) (hp : p) (h : p → q) : q := by
  hammer {parallelism := false, disableDuper := true, disableSmt := true,
    aesopPremises := 0, grindPremises := 0}

theorem n1_cvc5_offline (a b : Int) (h : a ≤ b) : a + 1 ≤ b + 1 := by
  hammer {parallelism := false, disableAesop := true, disableDuper := true,
    disableGrind := true, preprocessing := no_preprocessing, smtPremises := 0}

#print axioms n1_hammer_offline
#print axioms n1_cvc5_offline

run_cmd do
  let env ← Lean.getEnv
  for name in #[`n1_hammer_offline, `n1_cvc5_offline] do
    match N1LeanArchive.axiomsForDeclaration env name with
    | .error error => throwError "{error}"
    | .ok axioms =>
      unless axioms.all (fun a => a == `propext || a == `Classical.choice || a == `Quot.sound) do
        throwError "Nonstandard axioms for {name}: {axioms}"
      Lean.logInfo m!"N1_UNCACHED_AXIOMS {name}: {axioms}"
