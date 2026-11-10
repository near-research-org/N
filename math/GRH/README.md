# RH and GRH from FTN

The active theory is `../../FTN.lean`. This repository supplies benchmark
statements and derived mathematics. It does not own another N definition.

```sh
bash check.sh
```

`RHBridge.lean` is the checked analytic implication extracted from 093.
`Statements.lean` connects the accumulated force actually computed by FTN
to that implication. `RH.lean` then asks for RH unconditionally and fails
at the uniform bound on that force. `GRH.lean` separately asks for the
Dirichlet version; its finite character reading is checked, but the
estimate and its analytic proof remain open.

There is no assumed cancellation law, positivity axiom, or theorem imported
from an unsuccessful target. The gate distinguishes an open mathematical
goal (exit 1) from a broken build (exit 2).

`src/iterations/` retains the earlier arguments and diagnostic conjectures.
The 093 `N.lean` entry point now imports FTN, preserving its existing theorem
names and the derived PNT result without retaining a second core definition.
The `.n`/Nix adapters remain for legacy clients.

Status: shared foundation and RH implication checked; RH and GRH unproved.
