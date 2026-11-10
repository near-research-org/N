"""Build the Standard Model scoreboard page (standard_model.html) from results.json and the particle table.

Run run.py first (it writes results.json), then: python -B visualize.py
"""
import json, os, html
HERE = os.path.dirname(os.path.abspath(__file__))
rows = json.load(open(os.path.join(HERE, "results.json")))

# What the theory says about each particle, property by property: (property, verdict, what we get)
Q = lambda m: [("spin ½", "PASS*", "lock loop held by a constant pull"),
               ("magnetism g = 2", "PASS*", "proton and neutron moments 3.00 / −2.00 (2.79 / −1.91)"),
               ("mass", *m),
               ("charge", "OPEN", "no rule for ⅔ and −⅓ yet"),
               ("colour", "OPEN", "no rule yet"),
               ("antiparticle", "PASS*", "reversed hand, put in")]
P = {
 "u": dict(name="up", group="quark", gen=1, charge="+⅔", mass="2.2 MeV", props=Q(("PASS*", "0.277 GeV inside hadrons (constituent ≈ 0.33)"))),
 "c": dict(name="charm", group="quark", gen=2, charge="+⅔", mass="1.27 GeV", props=Q(("PASS*", "1.52 GeV inside hadrons (pole 1.67)"))),
 "t": dict(name="top", group="quark", gen=3, charge="+⅔", mass="172.6 GeV", props=Q(("OPEN", "decays before it makes hadrons; no test yet"))),
 "d": dict(name="down", group="quark", gen=1, charge="−⅓", mass="4.7 MeV", props=Q(("PASS*", "0.277 GeV inside hadrons (constituent ≈ 0.33)"))),
 "s": dict(name="strange", group="quark", gen=2, charge="−⅓", mass="93 MeV", props=Q(("PASS*", "0.395 GeV inside hadrons (constituent ≈ 0.49)"))),
 "b": dict(name="bottom", group="quark", gen=3, charge="−⅓", mass="4.18 GeV", props=Q(("PASS*", "4.75 GeV inside hadrons (pole 4.78)"))),
 "e": dict(name="electron", group="lepton", gen=1, charge="−1", mass="0.511 MeV", props=[
     ("spin ½", "PASS*", "lock loop, constant pull"), ("magnetism g = 2", "PASS*", "g = (n+1)/n = 2 for a constant pull"),
     ("helicity −v/c", "PASS*", "average of the locked spin; left hand put in"), ("g − 2 anomaly", "OPEN", "right sign from a wobble, size not derived"),
     ("mass", "OPEN", "mass = holding strength; value not derived")]),
 "μ": dict(name="muon", group="lepton", gen=2, charge="−1", mass="105.7 MeV", props=[
     ("spin ½, g = 2", "PASS*", "same loop as the electron"), ("mass ratio 206.8", "OPEN", "not derived")]),
 "τ": dict(name="tau", group="lepton", gen=3, charge="−1", mass="1777 MeV", props=[
     ("lifetime from the muon (1/m⁵)", "PASS*", "1633 fs against 1629"), ("mass ratio 3477", "OPEN", "not derived")]),
 "νe": dict(name="e neutrino", group="lepton", gen=1, charge="0", mass="< 0.45 eV", props=[
     ("helicity −1", "PASS*", "almost locked, left hand"), ("oscillation", "PASS*", "beating internal clocks; splittings put in"), ("mass", "OPEN", "")]),
 "νμ": dict(name="μ neutrino", group="lepton", gen=2, charge="0", mass="< 0.45 eV", props=[
     ("oscillation (T2K maximum)", "PASS*", "496 km/GeV against 492"), ("mass", "OPEN", "")]),
 "ντ": dict(name="τ neutrino", group="lepton", gen=3, charge="0", mass="< 0.45 eV", props=[
     ("oscillation", "PASS*", "as the others"), ("mass", "OPEN", "")]),
 "g": dict(name="gluon", group="boson", charge="0", mass="0", props=[
     ("spin 1", "PASS*", "all motion, no pull"), ("confinement", "PASS*", "the constant pull: proton 0.921 GeV, Regge slope 0.88"),
     ("colour, 8 gluons", "OPEN", ""), ("weaker at short range", "OPEN", "asymptotic freedom not produced")]),
 "γ": dict(name="photon", group="boson", charge="0", mass="0", props=[
     ("spin 1, massless", "PASS*", "locked: all motion"), ("helicity ±1 only", "PASS", "a locked spin has no wobble"),
     ("bends near mass", "PASS", "light bending 1.0000×; black-hole shadow 1.06×"), ("magnetism (Ampère)", "PASS*", "the spin term, same ½ as gravity")]),
 "Z": dict(name="Z boson", group="boson", charge="0", mass="91.19 GeV", props=[
     ("spin 1 with mass", "OPEN", "not a single loop: locked spin + spin-0 part?"), ("mass", "OPEN", "")]),
 "W": dict(name="W boson", group="boson", charge="±1", mass="80.37 GeV", props=[
     ("spin 1 with mass", "OPEN", "not a single loop"), ("weak decays: short range, one strength", "PASS*", "τ from μ by 1/m⁵"),
     ("strength G_F, mixing angle", "OPEN", "")]),
 "H": dict(name="Higgs", group="scalar", charge="0", mass="125.2 GeV", props=[
     ("spin 0", "PASS*", "all pull, no circulation"), ("mass", "OPEN", "")]),
}
LAYOUT = [["u", "c", "t", "g", "H"], ["d", "s", "b", "γ", None], ["e", "μ", "τ", "Z", None], ["νe", "νμ", "ντ", "W", None]]
# The big N checker, work in progress: read its catalogue from main (N/research/physics/scorer/catalogue) or, until it is
# pushed, from the checker's own worktree.
def ours():
    f = os.path.join(HERE, "checker_report", "report.json")
    if not os.path.exists(f): return None
    t = json.load(open(f)).get("theory") or {}
    s = t.get("summary", t)
    return dict(verdicts=s.get("verdicts", {}), entries=s.get("entries"), derived=s.get("derived"), inputs=s.get("input_count"))
def checker_summary():
    import glob, collections
    for d in (os.path.join(os.path.join(os.environ.get("N_REPO") or os.path.join(HERE, "..", "..", "..", "N"), "research", "physics", "scorer"), "catalogue"),
              os.path.expanduser("~/Developer/Near/N-checker/research/physics/scorer/catalogue")):
        files = sorted(glob.glob(os.path.join(d, "*.json")))
        if not files: continue
        ents = []
        for f in files:
            try:
                j = json.load(open(f)); ents += j.get("entries", []) if isinstance(j, dict) else []
            except Exception: pass
        if not ents: continue
        by_area = collections.Counter(e.get("area", "?") for e in ents)
        by_part = collections.Counter(e.get("part", "?") for e in ents)
        ref = collections.Counter((e.get("reference") or {}).get("status", "open") for e in ents)
        kinds = collections.Counter(e.get("kind", "measurement") for e in ents)
        pushed = "N-checker" not in d
        return dict(total=len(ents), areas=by_area.most_common(), parts=dict(by_part), reference=dict(ref),
                    kinds=dict(kinds), files=[os.path.basename(f) for f in files], pushed=pushed,
                    target=[300, 500], predictions=os.path.exists(os.path.join(HERE, "..", "predictions.json")),
                    theory=ours())
    return None
bl = os.path.join(HERE, "blockers.json")
data = dict(rows=rows, particles=P, layout=LAYOUT, checker=checker_summary(), blockers=json.load(open(bl)) if os.path.exists(bl) else [])
page = open(os.path.join(HERE, "standard_model.template.html")).read().replace("/*DATA*/null", json.dumps(data, ensure_ascii=False))
open(os.path.join(HERE, "standard_model.html"), "w").write(page)
print("wrote standard_model.html with", len(rows), "observations and", len(P), "particles")
