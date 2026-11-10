# Fluids source package

Ten source statements are encoded as closed N1 targets: Clay A–D, the two named OpenAI Navier–Stokes breakdown results, the two named unforced Euler results, effective forced fluid computation, and Perelman finite extinction under Ricci flow with surgery.

`source-metadata.json` gives the pinned sources, declaration locators, quantifier scope and precise meaning of every mathematical constructor. Predicates referring to source definitions retain those definitions as provenance; their analytic semantics have not been reconstructed inside N1. Classical conjunction is encoded as `not(imp(A,not(B)))`; existence as `not(all(not(P)))`. These are statement encodings, not new inference rules.

Clay A/B are unforced regularity alternatives. C/D permit rapidly decaying external forcing, so they are not written as the negations of A/B. The computation result uses a different forcing class, periodic after time 1, and a globally smooth solution: its undecidable observation is particle reachability, not blowup. Its uniqueness claim is restricted to the explicitly recorded Sobolev comparison class. Ricci surgery is recorded separately and supplies no Navier–Stokes inference.

The OpenAI source repositories contain explicit proof bodies for the named declarations. Their transitive dependencies and axioms have not been rebuilt in this package. The corresponding Comparator challenge placeholders are not imported as proofs. `source-theorem` in the metadata identifies a source's claim; it does not promote a target to a checked fact.

Status: source-only statement encodings; no N1 proof, imported Lean proof, new axiom or new rule is supplied. Native loading checks their syntax and closure only.
