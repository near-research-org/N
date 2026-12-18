prelude
import Foundations.ToN.N
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace N

open Lean

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Foundations.ToN.N
    | throwError "Could not find Foundations.ToN.N"
  let names := env.header.moduleData[idx.toNat]!.constNames
  for name in names do
    let axioms ← collectAxioms name
    unless axioms.isEmpty do
      throwError "{name} depends on {axioms}"
  logInfo m!"Checked {names.size} declarations in Foundations.ToN.N for axiom dependencies"

end N
