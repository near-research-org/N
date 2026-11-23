# GRH

This repository contains independent, unconditional Lean targets for RH and
Dirichlet GRH. Both use the shared definition in `../../FTN.lean`.

- `RH.lean` is the plain RH target; `GRH.lean` is the generalized target.
- `Statements.lean` defines the benchmark and connects the FTN force to the
  checked analytic argument in `RHBridge.lean`.
- Run `bash check.sh`, or `nix run .#check` from the repository root for all math benchmarks.
- Do not assume an open conjecture, add an axiom, use `sorry`/`admit`, or weaken
  the statement to obtain a passing final theorem. Leave the proof unfinished.
- FTN is the only home of the theory. Add derived lemmas here, not a copied or
  changed N rule. Historical `093-ftm/N.lean` imports FTN for compatibility.
- Preserve the iteration history and other chats' work. A missing proof is not
  evidence by itself that the theory must change.
- `.n`/Nix entry points are legacy compatibility checks, not these Lean targets.

Status: foundation and analytic bridge checked separately; RH and GRH open.
