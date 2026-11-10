import N1Hammer
import KernelArchive

set_option trace.auto.smt.printCommands true
set_option trace.auto.smt.result true
set_option trace.auto.native.printFormulas true
set_option trace.auto.native.printProof true

theorem n1_z3_duper_offline (α : Type) (a b : α) (P Q R : α → Prop)
    (hRP : ∀ x, R x → P x) (hPQ : ∀ x, P x → Q x) (hPa : P a) (hRb : R b) : Q a := by
  set_option auto.tptp false in
  set_option auto.smt true in
  set_option auto.smt.solver.name "z3" in
  set_option auto.smt.trust false in
  set_option auto.native true in
  auto [*]

#print axioms n1_z3_duper_offline

run_cmd do
  match N1LeanArchive.axiomsForDeclaration (← Lean.getEnv) `n1_z3_duper_offline with
  | .error error => throwError "{error}"
  | .ok axioms =>
    unless axioms.all (fun a => a == `propext || a == `Classical.choice || a == `Quot.sound) do
      throwError "Nonstandard axioms: {axioms}"
    Lean.logInfo m!"N1_UNCACHED_AXIOMS n1_z3_duper_offline: {axioms}"
