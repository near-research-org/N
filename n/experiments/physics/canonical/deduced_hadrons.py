"""Audit existing strong and particle equations without binding measured values."""

import ast
from pathlib import Path


ROOT = Path(__file__).resolve().parents[4]
SUITE = "n/experiments/physics/ToE/src/suite"
SPECTRUM = f"{SUITE}/spectrum.py"
STRUCTURE = "n/experiments/physics/ToE/src/STANDARD-MODEL.md"
SPIN_FORCE = "n/experiments/physics/spin-force/hadrons.json"
MAGNETIC = "n/experiments/physics/canonical/nuclear/magnetic_moments.n"
REGGE = "n/experiments/physics/canonical/strong/regge_curvature.n"


def _catalogue_tables():
    """Read the model's state assignments without executing its optimizer."""
    fields = {"MES": 2, "BAR": 2, "light": 0}
    source = ast.parse((ROOT / SPECTRUM).read_text())
    tables = {}
    for statement in source.body:
        if not isinstance(statement, ast.Assign) or not isinstance(statement.targets[0], ast.Name):
            continue
        name = statement.targets[0].id
        if name in fields:
            tables[name] = {
                ast.literal_eval(key): tuple(ast.literal_eval(cell) for cell in state.elts[:fields[name]])
                for key, state in zip(statement.value.keys, statement.value.values)
            }
    return tables


def _baryon_mass(sp, composition, total_spin):
    paired_singlet = composition.endswith("0")
    masses = [sp.Symbol(f"m_{flavour}", positive=True) for flavour in composition.removesuffix("0")]
    spin = sp.Rational(str(total_spin))
    pair_spin = 0 if paired_singlet else 1
    pair_length = pair_spin * (pair_spin + 1)
    pair_weight = (pair_length - sp.Rational(3, 2)) / 2
    third_weight = (spin * (spin + 1) - pair_length - sp.Rational(3, 4)) / 4
    alignments = (pair_weight, third_weight, third_weight)
    kap, offset = sp.symbols("kap C", real=True)
    m1, m2, m3 = masses
    pairs = (m1 * m2, m2 * m3, m1 * m3)
    # spectrum.py expresses the constituent energies in MeV and multiplies
    # its fitted variable kap by 4 * 10**6 before applying the pair sum.
    return sp.factor_terms(sum(masses) + offset + 4 * 10**6 * kap * sum(
        spin / mass_product for spin, mass_product in zip(alignments, pairs)))


def audit(backend, entries):
    sp = backend.sympy
    rows = {ident: [] for ident, entry in entries.items() if entry["area"] in {"strong", "particles"}}

    def add(ident, model, source, formula=None, *, value=None, reason=None, assumptions=(),
            parameters=(), engine="source audit"):
        if ident in rows:
            rows[ident].append({
                "source": source, "model": model, "formula": formula,
                "value": value, "reason": reason, "engine": engine,
                "assumptions": list(assumptions), "parameters": list(parameters),
            })

    def solve(source, inputs, outputs):
        scope, = backend.compile(ROOT / source)["scopes"]
        result = backend.mathematics.solve_scope(scope, inputs=inputs)
        if (result.status != "solved" or len(result.solutions) != 1 or result.conditions != ((),)
                or any(residual != 0 for residual in result.residuals[0])):
            raise ValueError(f"{source}: the canonical equations did not solve exactly")
        values = [result.solutions[0][symbol] for symbol in outputs]
        if any(value.free_symbols or value.is_finite is not True for value in values):
            raise ValueError(f"{source}: an output still depends on a physical parameter")
        return values

    proton, neutron = solve(MAGNETIC, (), ("p", "n"))
    magnetic_assumptions = (
        "Three constituent quarks each carry one third of the proton mass.",
        "The constant holding force gives quark-loop g=2.",
        "Use the candidate's up/down charges and spin weights for the nucleon.",
    )
    for ident, value, formula in (
        ("particle.proton.magnetic_moment", proton, "mu_p / mu_N = (4 q_u - q_d) m_p / (3 m_q)"),
        ("particle.neutron.magnetic_moment", neutron, "mu_n / mu_N = (4 q_d - q_u) m_p / (3 m_q)"),
    ):
        add(ident, "Quark-loop magnetic moments", MAGNETIC, formula, value=value,
            assumptions=magnetic_assumptions, engine="canonical N")

    curvature, = solve(REGGE, ("p", "s"), ("c",))
    add("qcd.regge.rho_a2_rho3_curvature", "Massless ends on a rotating constant pull", REGGE,
        "M(J)^2 = 2 pi sigma (J - J_0). The second difference at J=1,2,3 cancels sigma and J_0.",
        value=curvature, assumptions=("One straight leading Regge trajectory for these three states.",),
        engine="canonical N")
    add("qcd.regge.rho_a2_rho3_curvature", "Rotating pull with massive ends", f"{SUITE}/quarks.py",
        "M(3)^2 - 2 M(2)^2 + M(1)^2",
        reason="The massive ends make M(J)^2 nonlinear. Its second difference needs the light constituent masses, tension, and trajectory intercept.",
        parameters=("m_light", "sigma", "J_0"))

    velocity, c, energy = sp.symbols("v c E", positive=True)
    rest_energy = energy * sp.sqrt(1 - (velocity / c) ** 2)
    add("particle.photon.mass", "Locked-spin kinematics", STRUCTURE,
        "E_rest = E sqrt(1-(v/c)^2) with v=c for a locked spin.",
        value=rest_energy.subs(velocity, c), assumptions=("Identify the photon with a fully locked spin.",),
        engine="symbolic algebra")

    for ident in ("particle.electron.mass", "particle.muon.mass", "particle.tau.mass"):
        add(ident, "Lepton holding-force model", STRUCTURE, "E_rest = m c^2 = sqrt(2 hbar c F)",
            reason="The loop equation gives a rest energy for a specified holding force. The source supplies no value for this lepton's force in physical units.",
            parameters=("hbar", "c", "F"))
        add(ident, "Koide relation", f"{SUITE}/masses.py",
            "(E_e+E_mu+E_tau)/(sqrt(E_e)+sqrt(E_mu)+sqrt(E_tau))^2 = 2/3",
            reason="The relation constrains the three lepton rest energies together. Their common scale and relative phase still enter each individual energy.",
            parameters=("A", "delta"))
    add("particle.electron.lifetime_limit", "Lepton lock and weak transitions", STRUCTURE,
        reason="The model needs a decay selection rule and a total decay rate to give this lifetime.")
    add("particle.muon.lifetime", "Universal weak flip", f"{SUITE}/subatomic.py",
        "Gamma(mu) proportional to G_F^2 m_mu^5",
        reason="The source uses the measured muon lifetime to calibrate the weak rate.",
        parameters=("G_F", "m_mu"))
    add("particle.tau.lifetime", "Universal weak flip", f"{SUITE}/to_checker.py",
        "tau_tau = tau_mu (m_mu/m_tau)^5 / (2 + 3 (1 + alpha_s(m_tau)/pi))",
        reason="The source uses the measured muon lifetime, lepton energy ratio and strong coupling at the tau scale.",
        parameters=("tau_mu", "m_mu", "m_tau", "alpha_s(m_tau)"))
    add("particle.neutron.lifetime", "Neutron beta decay", f"{SUITE}/to_checker.py",
        reason="The down-to-up flip needs the weak strength, released energy, and neutron transition matrix element.",
        parameters=("G_F", "beta decay energy", "hadronic weak matrix element"))
    add("bnv.proton_eplus_pi0_rate_limit", "Proposed proton stability", "n/experiments/physics/ToE/src/MODEL.md",
        reason="The old zero assumes the absence of quark-to-lepton transitions. A selection rule proving this channel forbidden remains open.")
    add("particle.proton.lifetime_limit", "Proposed proton stability", "n/experiments/physics/ToE/src/MODEL.md",
        reason="Total lifetime requires all the allowed proton decay channels and rates, or a conservation rule that forbids them all.")

    add("particle.proton.mass", "Historical rotating-Y model", f"{SUITE}/proton2.py",
        "E_Y = sqrt(3 pi sigma / 2) in natural units. E_q = E_Y / 3, so E_Y / E_q = 3.",
        reason="The source defines the constituent energy as one third of the Y energy. It supplies the string tension to obtain an energy in MeV.",
        assumptions=("Identify the proton with the rotating Y and the constituent energy with one third of its energy.",),
        parameters=("sigma",))
    add("particle.proton.mass", "Hierarchy rest-energy relation", f"{SUITE}/hierarchy2.py",
        "E_proton / E_Planck = 1/sqrt(2^127 + 136)",
        reason="The hierarchy fixes a ratio. The Planck energy sqrt(hbar*c**5/G) still needs a physical scale in MeV.",
        assumptions=("Identify the final hierarchy count with hbar*c/(G*m_proton^2).",),
        parameters=("E_Planck",))
    add("particle.proton.charge_radius", "Quark and diquark charge loops", f"{SUITE}/proton3.py",
        "r_p = sqrt(d^2/3 + R_q^2); R_q = hbar/(m_q c); d = R_q + Y-side",
        reason="String tension sets the Y length and the quark mass in the loop radius.",
        assumptions=("The separation equals the sum of a quark loop radius and a Y side.",),
        parameters=("sigma",))
    add("strong.isospin.neutron_proton.borsanyi2015", "Charged quark shells", f"{SUITE}/proton2.py",
        "m_n - m_p = (m_d-m_u)_eff - (alpha hbar c / 3) (1/(2 R_q) + <1/r>)",
        reason="The effective down–up splitting, electromagnetic coupling, and quark-loop geometry are independent inputs.",
        parameters=("(m_d-m_u)_eff", "alpha", "sigma"))
    add("particle.top.width", "Top decay by the weak flip", "n/experiments/physics/canonical/strong/top_width.n",
        "Gamma_t = G_F m_t^3 (1-x)^2 (1+2x) [1 - 2 alpha_s (2 pi^2/3 - 5/2)/(3 pi)]/(8 pi sqrt(2)); x = (M_W/m_t)^2",
        reason="The width calculation uses the weak strength, W and top rest energies, and the strong coupling.",
        parameters=("G_F", "M_W", "m_t", "alpha_s"))

    for flavour in ("up", "down", "strange", "charm", "bottom", "top"):
        ident = f"particle.{flavour}.mass" + ("_direct" if flavour == "top" else "")
        add(ident, "Constituent-quark force model", f"{SUITE}/quarks.py",
            reason="The bound-state model fits constituent masses. A derivation of the catalogue quark mass in its measurement scheme remains open.")
    add("strong.alpha_s_mz", "Running strong coupling", f"{SUITE}/running.py",
        reason="The evolution equation needs a boundary coupling. The existing run supplies alpha_s at the Z scale.",
        parameters=("alpha_s(M_Z)",))
    for ident in rows:
        if ident.startswith("qcd.alpha_s."):
            add(ident, "Running strong coupling", f"{SUITE}/running.py",
                "1/alpha_s(Q) = 1/alpha_s(M_Z) + 7 log(Q/M_Z)/(2 pi) in the prior one-loop model",
                reason="The running calculation takes the Z-scale coupling and energy as inputs. Applying it to the event-shape measurements also needs flavour thresholds.",
                parameters=("alpha_s(M_Z)", "M_Z", "active flavour thresholds"))
    add("strong.theta_qcd_abs", "Strong charge-conjugation and parity", "n/experiments/physics/Lean/particle-algebra-manifest.json",
        reason="The colour and spin algebra has no dynamical derivation of the physical strong-CP angle.")
    add("cp.neutron_edm_abs_psi_2020", "Neutron dipole response", SPIN_FORCE,
        reason="Pair energies give neither a CP-odd interaction nor its neutron electric dipole matrix element.")

    tables = _catalogue_tables()
    for ident, (composition, spin) in tables["BAR"].items():
        mass = _baryon_mass(sp, composition, spin)
        add(ident, "Fitted baryon spectrum", SPECTRUM, f"E_rest (MeV) = {mass}",
            reason="The spectrum source fits its constituent energies, kap and the energy offset C to measured baryons.",
            parameters=sorted(map(str, mass.free_symbols)), engine="symbolic algebra")
    for ident in tables["light"]:
        add(ident, "Rotating pull with massive ends", "n/experiments/physics/canonical/strong/rotating_pull_assembly.n",
            "M = sum_i [m_i gamma_i + (sigma/omega) asin(beta_i)], at angular momentum J-J_0",
            reason="The spectrum source fits endpoint masses, string tension and the trajectory intercept to measured mesons.",
            parameters=("m_1", "m_2", "sigma", "J_0"))
    for ident, (first, second) in tables["MES"].items():
        if first not in "cb" and second not in "cb":
            continue
        add(ident, "Radial meson spectrum", "n/experiments/physics/canonical/strong/meson_assembly.n",
            "M = m_1 + m_2 + E_radial + E_spin-spin + E_spin-orbit + E_tensor + C",
            reason="The spectrum source fits constituent energies, string tension, interaction strength, contact width and energy offset to measured mesons.",
            parameters=("m_1", "m_2", "sigma", "alpha_s", "contact width", "C"))

    # The main audit loads the actual canonical spin-force scopes and checks
    # catalogue coverage after collecting all candidate models.
    return {ident: records for ident, records in rows.items() if records}
