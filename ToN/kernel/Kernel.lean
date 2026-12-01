/-
  ToN/kernel/Kernel.lean — Umbrella Entry Point for the Unified Core Foundation of N

  Re-exports the core modules:
    1. `Kernel.Rules`        — Universal inference-rule foundation (`RuleSystem`)
    2. `Kernel.Algebra`      — `Rat`, `Action`, `QuatQ`, `DualQ` (`SE(3)`), `SplitBiQuatQ`, `BiQuatQ`
    3. `Kernel.Prover`       — Verified reflective `Split + Cancel` annihilation proof engine (`ToNProver`)
    4. `Kernel.Tactic`       — Native `ToN` math compiler (`ton_prove`, `law`/`claim` + `given`, `#ton_residue`)
    5. `Kernel.Operators`    — Finite rational vectors, weighted inner products and spectral decomposition
    6. `Kernel.Analysis`     — Sums, `expSeries`/`qExp`, Cauchy continuum, limits, FTC, 3D `Nabla` (`∇² = -Δ`)
    7. `Kernel.Conservation` — Symmetric N-spin Noether conservation & continuous trajectory conservation
    8. `Kernel.Dynamics`     — Unified weighted speed-c motion (`sForce`), local `Cancel`, & exact Birth laws
    9. `Kernel.Ledger`       — Double-entry bounds, rational places, Hurwitz descent and Gram projections
    (Standalone sibling: `Kernel.ICNet` — kernel-certified 3-port optimal-sharing Interaction Combinator net,
     kept opt-in so `import Kernel` stays fast.)

  Strict bottom-to-top DAG: `ToN/kernel/` NEVER imports `ToN.Math.*`, `ToN.Physics.*`, or external libraries.
  Checked using Lean 4.34.1 core.
-/

import Kernel.Rules
import Kernel.Algebra
import Kernel.Prover
import Kernel.Tactic
import Kernel.Operators
import Kernel.Analysis
import Kernel.Conservation
import Kernel.Dynamics
import Kernel.Ledger

set_option autoImplicit false
