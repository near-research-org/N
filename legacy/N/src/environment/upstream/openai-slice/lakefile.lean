import Lake
open Lake DSL

/- Isolated dependency-slice build. All proof source files are unchanged from
openai/math 4eaee87548250b2682affda7d05d947c05554bae. Only the package graph is
reduced to dependencies actually imported by the selected proof closures. -/
package OAI where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require «rellich-kondrachov» from git
  "https://github.com/abenenson/rellich-kondrachov.git" @ "70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23"
require StrongPNT from git
  "https://github.com/math-inc/strongpnt.git" @ "2f5835c322314f55f1026ec2f139d704b7c45c69"
require PrimeNumberTheoremAnd from git
  "https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git" @ "c39a751132c88b6e8080b74c74023fd95b3d8be0"
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI

-- Local native-serialization adapters; upstream OAI sources remain unchanged.
lean_lib RHSerialization where
  leanOptions := #[⟨`autoImplicit, true⟩]
lean_lib ProofConstruction where
  leanOptions := #[⟨`autoImplicit, true⟩]
lean_lib Frontier where
  leanOptions := #[⟨`autoImplicit, true⟩]
lean_lib RHStrip where
  leanOptions := #[⟨`autoImplicit, true⟩]
lean_lib EtaSeries where
  leanOptions := #[⟨`autoImplicit, true⟩]
lean_lib NativeApplications where
  leanOptions := #[⟨`autoImplicit, true⟩]
lean_lib UpstreamAxioms
lean_lib PNTProof

-- Ported Anthropic proof closure and native counting adapter.
lean_lib Zeta23 where
  leanOptions := #[⟨`autoImplicit, true⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩]
lean_lib ChallengeDeps where
  leanOptions := #[⟨`autoImplicit, true⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩]
lean_lib Solution where
  leanOptions := #[⟨`autoImplicit, true⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩]
lean_lib NativeProportion where
  leanOptions := #[⟨`autoImplicit, true⟩]
@[default_target] lean_lib NativeFrontier where
  leanOptions := #[⟨`autoImplicit, true⟩]
lean_lib ComparatorChallenges
