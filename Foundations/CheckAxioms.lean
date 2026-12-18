prelude
import Foundations.ToN.N
import «Standard Library».Async
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace N

open Lean

run_cmd do
  let env ← getEnv
  for moduleName in [`«Standard Library».Result, `«Standard Library».Async, `Foundations.ToN.N] do
    let some idx := env.getModuleIdx? moduleName
      | throwError "Could not find {moduleName}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for name in names do
      let axioms ← collectAxioms name
      unless axioms.isEmpty do
        throwError "{name} depends on {axioms}"
    logInfo m!"Checked {names.size} declarations in {moduleName} for axiom dependencies"

end N
