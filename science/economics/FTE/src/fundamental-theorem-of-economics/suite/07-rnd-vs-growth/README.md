# 07 — R&D intensity vs growth ("research is capital")

**Regularity.** Firm- and industry-level returns to R&D are high (Griliches 1979 *Bell J.*; 1998).
International spillovers are large (Coe and Helpman 1995 *EER*). But Jones (1995, *QJE*): US
research effort rose many-fold while growth did not, so the scale effect fails. Cross-country
links between R&D intensity and growth are weak once income is controlled for.

**Model's prediction.** 024: the planned ancestor org (83) beat the learned monolith (78) because
its order was bought in advance by 020–023's experiments: "research is capital". For economies:
R&D intensity raises later growth at a given income level. **Qualitative**: the sign only.

**Data.** World Bank WDI R&D % of GDP and GDP per capita (constant 2015 $), 2000–2019, 92 countries
with at least 10 years of R&D data ([data/PROVENANCE.md](data/PROVENANCE.md)).

**Result.**
- Unconditional slope: −0.58 pp/yr of growth per point of R&D/GDP (t = −2.9). R&D-intensive
  countries are rich, and rich countries grow slower.
- Conditional on log 2000 income: +0.14 (t = 0.6).
- Rich countries only (n = 28): −0.03 (t = −0.2).

**Verdict: MISMATCH.** No detectable return to national R&D intensity in national growth.
Recorded but not credited: 097 law 3 (receipts are non-rival, sold to every clock) implies
research is cited across borders, so national R&D need not show up as national growth. That is a
post-hoc rescue.

**Caveats.** R&D is endogenous to income and institutions. Twenty years is short for "long-run".
The stronger test is Jones's time-series scale test, which the toy (no diminishing returns to the
research stock) would also have to face.

**Status.** Numerics on public data; the law is a statement about the model, not an N1 theorem.
