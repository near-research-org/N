# 01 — Firm size distribution (Zipf)

**Regularity.** US firm sizes follow a power law with tail exponent close to 1 (Zipf).
Axtell (2001, *Science* 293:1818) fitted alpha = 1.059 ± 0.054 to 1997 Census employment;
earlier: Simon and Bonini (1958 AER), Ijiri and Simon (1977).

**Model's prediction.** 097 law 3 / FTE measured law 3, "value is citation": a receipt's value is
citation count × bid, and cited lemmas get cited again as the frontier builds on them (the tick
lemmas in 020–021). That is preferential attachment, which predicts a heavy, power-law-like right
tail. **Qualitative only**: rounds 020–024 never measured a citation-count distribution, so no
exponent is pinned.

**Data.** Census BDS 2023, firms by employment size class, 1978–2023 ([data/PROVENANCE.md](data/PROVENANCE.md)).
Signature: least-squares slope of log P(S ≥ s) on log s at the bin lower edges ≥ 20 employees.

**Result.** alpha = 1.00 (R² = 0.999) in 2023, between 0.92 and 1.00 every year since 1978.

**Verdict: PARTIAL.** Shape agrees, Zipf exponent reproduced, but the model pinned no exponent.

**Caveats.** Binned data (10 classes) cannot separate a power law from a lognormal body with a
cutoff; the top bin is open (10,000+). Employment is a proxy for "wealth from citations"; the
firm = learner mapping is the assumption under test.

**Status.** Numerics on public data; the law is a statement about the model, not an N1 theorem.
