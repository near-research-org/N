"""The blockers: every remaining open / failing / partial row, grouped by the rule it is waiting for.
Writes BLOCKERS.md and blockers.json (read by visualize.py). Ordered: rules with no candidate first."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
rows = {r["test"]: r for r in json.load(open(os.path.join(HERE, "results.json")))}
B = [
 ("Charge (partly unblocked)", "Charge as outward/inward arrows and colour as the frame's axes give the signs, the thirds, the Z6 and confinement. 8 gluons come from axes that are themselves spins. Left: the quark pull weakening at short range, and the electric force's falloff and exact values together.",
  ["exact charge values", "the quark pull weakening"]),
 ("Strengths (partly unblocked)", "Spins compose (Pedro). Spins composing with themselves (the hierarchy, start 2 forced) give 137 and 2¹²⁷ + 136, a fixed count so G does not drift. Left: why the counts are the strengths' inverses, the small corrections (+0.026%, −0.49%), G_F.",
  ["strengths of the forces", "weak strength (Fermi constant)", "gravity steady in time", "strengths from spins composing"]),
 ("Masses (partly unblocked)", "Mass is spin (Pedro). Three generations as one spin along the frame's three axes with the lock's equal split give Koide's ⅔ and the τ mass. Left: the base energy A² = 313.85 MeV (the proton's third) and the phase 2/9; the light quarks; the W, Z and Higgs.",
  ["the lepton spin's base", "W and Z: spin 1"]),
 ("The weak rule (partly unblocked)", "The weak force is the frame flipping within the left lock: charge ±1, colour kept, left only, one strength. Left: why the flip's carrier is heavy (80 / 91 GeV, hence the short range), its strength G_F, and the beam/bottle neutron puzzle.",
  ["range (force at 10×", "neutron lifetime (beam vs bottle)", "pion mass"]),
 ("Emission (unblocked)", "Orbits come together because energy flows into the field's many modes (second law). The amount: the kink carried at c (Larmor's 2/3), and for gravity 2² × the electric quadrupole because the carrier is locked spin (Einstein's 1/45). The reciprocity step is reduced to F1 + action = reaction (N 092). Left: the static 2× pull carrying over to the oscillating coupling (the ρ + 3p premise).",
  ["orbit shrinking rate", "radiation (antennas", "GW170817 arrival"]),
 ("Clocks in a pull (unblocked)", "Time is energy and everything weighs its energy at every height: clocks run at e^(Φ/c²), GPS and Pound–Rebka pass, and there is no horizon. Left: whether a horizonless object stays dark enough (Sgr A*), ringdowns.",
  ["clocks in a pull (gravitational redshift, GPS, Pound-Rebka)", "black-hole horizon"]),
 ("The vacuum's effect (partly unblocked)", "The far universe's field jiggling each loop at half a quantum per mode gives the Lamb shift. Left: the size of g − 2 from the same jiggle; why locking gives exact chunks.",
  ["g − 2 anomaly", "chunking from locking"]),
 ("The leftover nuclear force (partly unblocked)", "Nothing passes between nucleons; close spins slow down, and the lost spin is the binding (Pedro). It acts on overlap of the quark loops (range 1.29 fm, nuclear size 1.29 A^(1/3)). Left: how much the spins slow on overlap (78 MeV at contact for the deuteron).",
  ["deuteron binding", "nuclear binding per nucleon", "spin dependence of the nuclear force", "range of the nuclear force"]),
 ("The whole universe", "The far universe turns spins like a field on a compass (Pedro), and the late push is the spin force pushing from structure. Dark matter is spin energy light cannot see (Pedro): neutral, reversed-hand spins. Left: what keeps the push constant per volume; how much dark spin energy (5.4×) and why it is cold; the eras' switch times.",
  ["late push as the spin force", "c from the pull of the whole universe", "galaxy rotation (Milky Way", "dark energy and galaxy rotation", "late push from receding matter", "Λ tied to the age", "how much dark spin energy", "Hubble tension", "galaxy cluster (Coma)", "lithium-7", "FIT: three birth-rule reaches", "supernova distances", "CMB release"]),
 ("Inside hadrons", "What sets the quark pull's strength σ (0.18 GeV² is put in), and why a quark's inside mass depends on how many quarks share the pull (strange looks heavier in baryons than in mesons)?",
  ["confinement (force at 1 fm", "baryon masses", "charmonium spacing", "electric part of the neutron", "hadron masses (catalogue)"]),
 ("Two linked spins", "How do two spins that came from one source stay correlated (CHSH 2√2) through the instantaneous force, without signalling?",
  ["two linked spins (CHSH): one shared frame in one universal now"]),
 ("The hand (partly unblocked)", "Why left: the first spin's hand, amplified by composition into full domination (Pedro). Left: why more matter than antimatter (a tiny 6e-10 leftover, not domination), why the strong force shows no CP violation.",
  ["matter over antimatter", "strong CP"]),
 ("Blocked on F3 / R-rules (the mathematics is open; N 092-093, 2026-11-06)", "Bound and composite states focus energy into a small window. How much may focus is F3, no focusing. N has F3 only for finite clocks, as a paper theorem: λ ≤ B·|S|/L, an uncertainty-type bound. The growing-time weighted form (Near's Ring Conjecture) and R1–R3 are OPEN, so the numbers these rows lack stay undetermined: the slowing on overlap, the quark pull σ and the inside quark mass, screening, the 1S Lamb shift. Nothing here is claimed derived. Checker rows that fail and wait on this: nuclear.binding_per_nucleon.* (17 rows), particle.{proton,neutron}.mass, particle.proton.charge_radius, particle.alpha.charge_radius, particle.{proton,neutron,deuteron,triton,helion}.magnetic_moment, atomic.ionization.he.neutral, atomic.hydrogen_1s2s_2013 (1S Lamb shift), and the pdg.* hadron masses. Not on F3 (an approximation: electroweak loops): weak.z.leptonic_width_lep2006, particle.tau.lifetime, particle.neutron.lifetime.",
  ["deuteron binding", "nuclear binding per nucleon", "helium ground state", "proton size", "proton mass", "proton and neutron magnetism", "baryon masses", "hadron masses (catalogue)", "range of the nuclear force"]),
]
REJECTED = ["arrow rule, arrow = motion", "meson spin splittings, magnet rule κ/(m₁m₂) alone"]
out = []
for name, q, keys in B:
    hit = [r for t, r in rows.items() if any(t.startswith(k) for k in keys) and not any(t.startswith(x) for x in REJECTED)]
    out.append(dict(rule=name, question=q, rows=[dict(test=r["test"], verdict=r["verdict"]) for r in hit]))
json.dump(out, open(os.path.join(HERE, "blockers.json"), "w"), ensure_ascii=False, indent=1)
md = ["# Blockers", "", "Every remaining row, grouped by the rule it waits for. Generated by `blockers.py`.", ""]
for b in out:
    md += [f"## {b['rule']}", "", b["question"], ""] + [f"- {r['verdict']}: {r['test']}" for r in b["rows"]] + [""]
open(os.path.join(HERE, "BLOCKERS.md"), "w").write("\n".join(md))
md += ["## Tries already ruled out", ""] + [f"- {t}" for t in rows if any(t.startswith(x) for x in REJECTED)] + [""]
open(os.path.join(HERE, "BLOCKERS.md"), "w").write("\n".join(md))
covered = {r["test"] for b in out for r in b["rows"]} | {t for t in rows if any(t.startswith(x) for x in REJECTED)}
left = [t for t, r in rows.items() if r["verdict"] in ("OPEN", "FAIL", "PARTIAL") and t not in covered]
print("blockers:", len(out), "rules;", len(covered), "rows covered; not yet grouped:"); [print("  -", t) for t in left]
