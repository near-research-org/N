/-
  ToN/kernel/Kernel.lean — Umbrella Entry Point for the Unified Core Foundation of N

  Re-exports the 5 minimal, interlocking core modules:
    1. `Kernel.Rules`        — Universal inference-rule foundation (`RuleSystem`)
    2. `Kernel.Algebra`      — `Rat`, `Action`, `QuatQ`, `DualQ` (`SE(3)`), `SplitBiQuatQ`, `BiQuatQ`
    3. `Kernel.Analysis`     — Sums, `expSeries`/`qExp`, Cauchy continuum, limits, FTC, 3D `Nabla` (`∇² = -Δ`)
    4. `Kernel.Conservation` — Symmetric N-spin Noether conservation & continuous trajectory conservation
    5. `Kernel.Dynamics`     — Unified weighted speed-c motion (`sForce`), local `Cancel`, & exact Birth laws

  Strict bottom-to-top DAG: `ToN/kernel/` NEVER imports `ToN.Math.*`, `ToN.Physics.*`, or `Mathlib`.
  Zero `sorry`, zero custom axioms, zero external dependencies (Lean 4.34.1 core).
-/

import Kernel.Rules
import Kernel.Algebra
import Kernel.Analysis
import Kernel.Conservation
import Kernel.Dynamics
