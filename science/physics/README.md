# Physics

ToE is the shared physics model. SM, GR and Cosmology are domains inside this
repository. The observation catalogue and scoring tools are in `scorer/`.
The model's default scorer/prediction paths stay within this checkout.

A universe state is an instance of the physical model, not an extra physical
law. The intended foundation is `../FTN.lean`; no new laws should be smuggled
in as axioms. Existing imported assumptions remain marked until derived.

The Python suite preserves earlier model formulas, fits and open questions.
It has not been reclassified as an executable consequence of FTN. This move
changes locations and paths, not its scientific predictions.

Status: consolidated sources; the derivation from FTN remains unfinished.
