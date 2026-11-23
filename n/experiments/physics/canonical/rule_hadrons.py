"""Strong and particle observations of the all-spin force and its hadron energy approximation."""

import json

from deduced import FORCE, spin_force
from rule_electroweak import charged_lepton_lifetime_relation
from run import REPO, SetupError


MODEL = "n/experiments/physics/ToE/src/MODEL.md"
BOUND = "n/experiments/physics/ToE/src/force/README.md"
ASSIGNMENTS = "n/experiments/physics/spin-force/hadrons.json"
PHOTON = "n/experiments/physics/canonical/gravity/locked_carrier.n"
MOMENTS = "n/experiments/physics/canonical/nuclear/magnetic_moments.n"
REGGE = "n/experiments/physics/canonical/strong/regge_curvature.n"


def rotating_shell_relations(sp):
    """Solve the common rotating Y plus centred uniform-shell electrostatic model."""
    sigma, hc, alpha = sp.symbols("sigma hbar_c alpha", positive=True)
    arm = sp.sqrt(2*hc/(3*sp.pi*sigma))
    y_energy = 3*sp.pi*sigma*arm/2
    radius = hc/(y_energy/3)
    if sp.simplify(radius/arm) != 3:
        raise SetupError("The Y and equal-share shell radii did not give R_q = 3 R_Y.")
    side = sp.sqrt(3)*arm
    # At a uniformly sampled point on shell 2, distance w from centre 1 has
    # density w/(2 R d). The potential of shell 1 is 1/R inside and 1/w
    # outside. The Y gives 0<d<R, so the lower endpoint is R-d.
    R, d, w = sp.symbols("R d w", positive=True)
    density = w/(2*R*d)
    average = sp.integrate(density/R, (w, R-d, R)) + sp.integrate(density/w, (w, R, R+d))
    if sp.simplify(average - (1 - d/(4*R))/R) != 0:
        raise SetupError("Inconsistent uniform-shell Coulomb average.")
    mean_inverse = sp.simplify(average.subs({R: radius, d: side}))
    u, down = sp.Rational(2, 3), -sp.Rational(1, 3)
    def em(charges):
        own = sum(q*q for q in charges)/(2*radius)
        pairs = sum(q*p for j, q in enumerate(charges) for p in charges[:j])
        return alpha*hc*(own + pairs*mean_inverse)
    proton = y_energy + em((u, u, down))
    splitting = em((u, down, down)) - em((u, u, down))
    coefficient = sp.simplify(-splitting/(alpha*y_energy))
    relative = sp.factor(splitting/proton)
    if (sp.simplify(proton/y_energy - (1 + alpha/6)) != 0
            or sp.simplify(coefficient - (sp.Rational(1, 6) - 1/(36*sp.sqrt(3)))) != 0
            or coefficient.is_positive is not True):
        raise SetupError("Unexpected rotating-Y charged-shell splitting.")
    common_assumptions = ["Use the same rotating Y non-electromagnetic energy for the proton and neutron.",
                          "Add each shell's self-energy and inter-shell Coulomb energies to the common Y energy; use the uud and udd charges.",
                          "Omit an additional effective down-up energy shift; equality of bare masses alone does not force that shift to vanish."]
    splitting_relation = {
        "basis": "conditional", "source": "n/experiments/physics/ToE/src/suite/proton2.py",
        "rows": ["strong.isospin.neutron_proton.borsanyi2015", "particle.proton.mass", "em.alpha_zero"],
        "formula": "(E_n-E_p)/E_p = -alpha*(1/6 - 1/(36*sqrt(3)))/(1+alpha/6)",
        "verified_ratio": str(relative), "shell_average": "<1/d_ij> = (1-d/(4*R_q))/R_q; d/R_q = 1/sqrt(3)",
        "proton_energy_over_common_Y_energy": str(sp.simplify(proton/y_energy)),
        "splitting_over_common_Y_energy": str(sp.simplify(splitting/y_energy)),
        "sign_prediction": "E_n - E_p < 0", "remaining": "A numerical MeV value requires the physical Y energy and electromagnetic strength.",
        "assumptions": common_assumptions,
    }
    # The uniform shell's dipole about its own centre vanishes. Its rms
    # radius about the origin thus adds in quadrature with the arm length.
    r_p = sp.sqrt((2*u+down)*(arm**2+radius**2))
    radius_ratio = sp.simplify(r_p*proton/hc)
    radius_identity = sp.simplify(r_p*(proton + splitting/(6*coefficient))/hc)
    if (sp.simplify(radius_ratio-sp.sqrt(10)*(1+alpha/6)) != 0
            or radius_identity != sp.sqrt(10)):
        raise SetupError("The rotating Y radius and rest energies violate the shell identity.")
    radius_assumption = "Use the static charge-distribution rms as the measured proton electric radius, without a recoil correction."
    radius_relation = {
        "basis": "conditional", "source": "n/experiments/physics/ToE/src/suite/proton.py",
        "rows": ["particle.proton.charge_radius", "particle.proton.mass", "em.alpha_zero"],
        "formula": "r_p * E_p / (hbar*c) = sqrt(10)*(1+alpha/6)",
        "verified_ratio": str(radius_ratio),
        "remaining": "One absolute radius needs the Y size or an energy scale.",
        "assumptions": [common_assumptions[1], radius_assumption,
                        "Use the same equal-arm Y and equal quark energy shares as proton2.py."],
    }
    joint_relation = {
        "basis": "conditional", "source": "n/experiments/physics/ToE/src/suite/proton2.py",
        "rows": ["particle.proton.charge_radius", "particle.proton.mass", "strong.isospin.neutron_proton.borsanyi2015"],
        "formula": "r_p * [E_p + (E_n-E_p)/(1-1/(6*sqrt(3)))] / (hbar*c) = sqrt(10)",
        "verified_ratio": str(radius_identity), "remaining": "Absolute row values still require a physical Y energy scale.",
        "assumptions": [*common_assumptions, radius_assumption],
    }
    return splitting_relation, radius_relation, joint_relation


def pair_energy_relations(sp, evidence):
    """Eliminate the shared unit and both sector strengths from the energy rows.

    Each N scope is checked separately. The column shared between the two
    sectors is the bare constituent energy; their interaction coefficients
    are independent. No observation values enter these equations.
    """
    unit, a = sp.symbols("E_0 a", positive=True)
    # Put the two optional flavour mixtures last so the ordinary rank can
    # be checked without their extra interpretation.
    ids = sorted((i for i in evidence if "mass_formulas" in evidence[i]),
                 key=lambda i: (bool(evidence[i]["mixture_assumption"]), i))
    indices = {ident: j for j, ident in enumerate(ids)}
    coefficients = [[], []]
    for ident in ids:
        detail = evidence[ident]
        baryon = detail["source"].endswith("baryon.n")
        forms = detail["mass_formulas"]
        if len(forms) != (1 if baryon else 2):
            raise SetupError(f"{ident}: unexpected number of checked spin-energy scopes")
        for branch, rows in enumerate(coefficients):
            form = sp.sympify(forms[0 if baryon else branch], locals={"E_0": unit, "a": a})
            polynomial = sp.Poly(sp.expand(form/unit), a)
            if polynomial.degree() > 1 or polynomial.as_expr().free_symbols - {a}:
                raise SetupError(f"{ident}: unexpected variables in pair-energy formula")
            base, spin_term = polynomial.nth(0), polynomial.nth(1)
            rows.append([base, spin_term if baryon else 0, 0 if baryon else spin_term])
    matrices = [sp.Matrix(rows) for rows in coefficients]
    systems = matrices[0].row_join(matrices[1])

    # Four observed representatives of the four spins. These choices make
    # the remaining basis relation a centroid contrast with identifiable
    # spin partners of the same valence content in each sector.
    pi, rho = "pdg.s008m", "pdg.m009m5"
    sigma, sigma_star = "pdg.s019m", "pdg.b043m_plus"
    reps = {tuple(systems.row(indices[key])): key for key in (pi, rho, sigma, sigma_star)}
    relations = []
    for ident in ids:
        representative = reps[tuple(systems.row(indices[ident]))]
        if ident != representative:
            relations.append({ident: 1, representative: -1})
    relations.append({sigma: 4, sigma_star: 4, pi: -3, rho: -9})
    weights = sp.Matrix([[rel.get(i, 0) for i in ids] for rel in relations])
    ordinary = sum(not evidence[i]["mixture_assumption"] for i in ids)
    rank = systems.rank()
    if weights*systems != sp.zeros(weights.rows, systems.cols) or weights.rank() != len(ids)-rank:
        raise SetupError("The zero energy contrasts did not span both source scopes.")
    counts = {"energy_rows": len(ids), "independent_combinations": rank,
              "independent_equalities": len(ids)-rank,
              "ordinary_rows": ordinary, "ordinary_equalities": ordinary-systems[:ordinary, :].rank()}
    per_row = {ident: [] for ident in ids}
    for rel in relations:
        statement = {"weights_on_catalogue_energies": rel, "predicted_weighted_sum_MeV": 0,
                     "includes_optional_mixture": any(evidence[i]["mixture_assumption"] for i in rel),
                     "strength_assumption": "One shared strength within each sector, independent between sectors (suite/hadrons.py).",
                     "scope_check": "Exact zero in both meson scopes and the baryon scope."}
        for ident in rel:
            per_row[ident].append(statement)
    return per_row, counts


def canonical_output(backend, source, number, output, inputs=(), positive=()):
    scope = backend.compile(REPO / source)["scopes"][number - 1]
    solved = backend.mathematics.solve_scope(
        scope, inputs=inputs, assumptions={letter: {"positive": True} for letter in positive})
    if (solved.status != "solved" or len(solved.solutions) != 1 or solved.conditions != ((),)
            or any(residual != 0 for residual in solved.residuals[0])):
        raise SetupError(f"{source} scope {number} did not give a checked value for {output}")
    return solved.solutions[0][output]


def audit(backend, entries):
    selected = {ident: row for ident, row in entries.items() if row["area"] in ("strong", "particles")}
    if not selected:
        return {}
    sp = backend.sympy
    results, evidence, frontiers = spin_force(backend)
    relations, rank = pair_energy_relations(sp, evidence)
    states = json.loads((FORCE / "hadrons.json").read_text())
    assignments = {h["id"]: (h["name"], len(h["flavours"]), sp.Rational(h["spin"]))
                   for h in states["hadrons"] if h["id"]}
    for h in states["problem_cases"]["hadrons"]:
        assignments[h["id"]] = (h["name"], 2, sp.Rational(h["spin"]))

    rows = {ident: [] for ident in selected}

    def add(ident, source, formula, reason=None, *, value=None, basis="candidate",
            model="Spin force integrated over all spins within reach", **detail):
        rows[ident].append(dict(source=source, model=model, formula=formula, value=value,
                                reason=reason, basis=basis, **detail))

    for ident, detail in evidence.items():
        if ident not in selected:
            continue
        if "mass_rows" in detail:
            left, right = detail["mass_rows"]
            name1, n1, _ = assignments[left]
            name2, n2, _ = assignments[right]
            bare = n1 - n2
            add(ident, BOUND, f"E({name1}) - E({name2}) = {bare}*E_0 + U({name1}) - U({name2})",
                "Subtracting the equal constituent rest energies cancels their bare contribution. "
                "The energies of the two full-system spin configurations still enter the difference.",
                bare_difference_internal=bare)
            pair_forms = detail["difference_formulas"]
        else:
            name, number, spin = assignments[ident]
            # For assigned spin-1/2 valence states, expanding total J^2 fixes the
            # sum of the spin dot products, independently of the pair fit.
            dot_sum = (spin * (spin + 1) - number * sp.Rational(3, 4)) / 2
            add(ident, BOUND, f"E({name}) = {number}*E_0 + U({name})",
                f"The assigned {number}-constituent state fixes its bare sum. The energy difference "
                "U between the bound state and its separated constituents requires the weighted spin "
                "projections in that state; the bare rest-energy unit also needs a value in MeV.",
                bare_sum_internal=number, unweighted_pair_dot_sum_in_hbar_squared=str(dot_sum),
                spin_assignment_source=ASSIGNMENTS)
            pair_forms = detail["mass_formulas"]
        assumptions = ["Use the listed spin assignments and the pair-energy approximation in the indicated N source.",
                       "All constituents have rest energy one in internal units."]
        if detail.get("mixture_assumption"):
            assumptions.append("Weight component energies using the listed flavour mixture.")
        value = results.get(ident)
        add(ident, detail["source"], " or ".join(pair_forms), value=value,
            reason=None if value is not None else
            "The pair-energy equation supplies internal energy as a function of its source input a. "
            "Conversion to MeV requires the value of E_0.",
            basis="conditional", model="Canonical hadron pair-energy approximation",
            engine="canonical N", assumptions=assumptions,
            internal_energy_formulas=detail["internal_energy_formulas"], parameters=detail["free_parameters"])
        if "mass_rows" in detail:
            rows[ident][-1]["splitting_calculation"] = {
                "left": {"row": left, "state": name1, "constituents": n1, "spin": str(assignments[left][2]),
                         "energies_MeV_by_scope": detail["left_mass_formulas"]},
                "right": {"row": right, "state": name2, "constituents": n2, "spin": str(assignments[right][2]),
                          "energies_MeV_by_scope": detail["right_mass_formulas"]},
                "operation": "Subtract right from left in each source scope before comparing with the measured energy difference.",
                "state_assignment_source": ASSIGNMENTS,
            }
            assumptions.append("The pair-energy strength and constituent unit are common to both listed charge states; no separate electromagnetic or flavour-dependent energy term is included.")
        if ident in relations:
            rows[ident][-1]["cross_row_relations"] = relations[ident]
            rows[ident][-1]["joint_energy_rank"] = rank
        if ident == "strong.isospin.neutron_proton.borsanyi2015":
            # The source keeps equal radii, identical pair geometry, and
            # constituent charges +2/3 or -1/3. Leave the effective non-EM
            # splitting independent of the shared bare mass.
            radius, ahc, mean_inverse_separation = sp.symbols("R_q alpha_hbar_c mean_inverse_r", positive=True)
            u, d = sp.Rational(2, 3), -sp.Rational(1, 3)
            def shells(charges):
                self_energy = sum(q*q for q in charges)/(2*radius)
                pairs = sum(q*p for j, q in enumerate(charges) for p in charges[:j])
                return ahc*(self_energy + pairs*mean_inverse_separation)
            shift = sp.factor(shells((u, d, d))-shells((u, u, d)))
            if shift.is_negative is not True:
                raise SetupError("The common-radius charged-shell electromagnetic splitting must be negative.")
            add(ident, "n/experiments/physics/ToE/src/suite/proton2.py", f"Delta_E(n-p) = Delta_E_nonEM + ({shift})",
                "The shell-model electromagnetic contribution makes the neutron lighter than the proton. "
                "The total splitting also contains the effective non-electromagnetic difference; the equal bare masses cancel.",
                basis="conditional", model="Electrostatic energy of three charged quark shells",
                electromagnetic_splitting_sign="negative", parameters=["R_q", "alpha*hbar*c", "mean_inverse_r", "Delta_E_nonEM"],
                assumptions=["Use equal shell radii and the same pair-separation distribution for the two charge assignments."])
        if ident == "particle.proton.mass":
            sigma, hc = sp.symbols("sigma hbar_c", positive=True)
            arm_radius = sp.sqrt(2*hc/(3*sp.pi*sigma))
            y_energy = sp.simplify(3*sp.pi*sigma*arm_radius/2)
            share = sp.simplify(y_energy/(y_energy/3))
            add(ident, "n/experiments/physics/ToE/src/suite/proton2.py", f"E_Y = {y_energy}; E_Y/E_q = {share}",
                "The Y model defines each quark's energy as one third of the rotating system's energy. "
                "Its absolute rest energy requires the string tension in physical units.",
                basis="conditional", model="Rotating Y with three equal energy shares",
                assumptions=["Identify the proton with the rotating Y and E_q with one third of the Y energy."],
                energy_share_ratio=str(share), parameters=["sigma", "hbar*c"])

    for ident, row in selected.items():
        if rows[ident]:
            continue
        name = row["quantity"]
        topic = frontiers.get(ident, (None,))[0]
        if topic == "excited-state masses":
            add(ident, BOUND, "E_excited = E_ground + Delta_E_excitation",
                f"{name} requires the radial or orbital excitation energy above the ground state. "
                "The bond spin labels alone leave both the stationary spatial configuration and its energy open.")
        elif ident == "bnv.proton_eplus_pi0_rate_limit":
            add(ident, MODEL, "Gamma(p -> e+ pi0) = B(p -> e+ pi0) / tau_p",
                "The spin integral needs a channel selection rule or transition amplitude and final-state phase space for this partial rate.")
            amplitude = sp.Symbol("A")
            # A transition preserving baryon number satisfies (B_f - B_i) A = 0.
            # The proton has B_i=1; e+ and pi0 together have B_f=0.
            allowed, = sp.solve((0 - 1)*amplitude, amplitude)
            add(ident, "n/experiments/physics/ToE/src/suite/to_checker.py", "Gamma proportional to |A|^2; (B_f-B_i)A = 0",
                value=sp.Abs(allowed)**2, basis="conditional", model="Historical proton decay selection rule",
                assumptions=["The dynamics forbid the quark-to-lepton transition to e+ pi0."],
                engine="symbolic algebra")
        elif topic == "widths" or ident == "particle.top.width":
            add(ident, BOUND, "Gamma_energy = hbar * sum(transition rates out of the initial state)",
                f"{name} requires the amplitudes to accessible final spin states and their phase space. "
                "A stationary projection energy supplies neither rate nor energy width.")
        elif topic == "lifetimes" or "lifetime" in ident:
            channel = "e -> nu gamma" if ident == "particle.electron.lifetime_limit" else "all allowed decay channels"
            add(ident, BOUND, "tau = 1 / sum(channel rates)",
                f"{name} requires the transition rates for {channel}. The force's instantaneous turning rule "
                "supplies no lifetime without the survival probability of this state.")
            if ident in ("particle.tau.lifetime", "particle.muon.lifetime"):
                rows[ident][-1]["joint_relations"] = [charged_lepton_lifetime_relation(sp)]
            if ident == "particle.electron.lifetime_limit":
                # Degree of the boundary spin direction is invariant under a
                # smooth homotopy. For this particular channel the input has
                # winding -1 and the two neutral outputs total zero.
                amplitude = sp.Symbol("A")
                allowed, = sp.solve((0 - (-1))*amplitude, amplitude)
                partial_rate = sp.Abs(allowed)**2
                rate = sp.Symbol("Gamma_channel", positive=True)
                partial_lifetime = sp.limit(1/rate, rate, partial_rate, dir="+")
                add(ident, "n/experiments/physics/ToE/src/suite/charge.py",
                    "(Q_final-Q_initial)*A=0; Q_initial=-1, Q_final=0; tau_channel=1/Gamma_channel",
                    "The partial lifetime for e− to neutrino plus photon is infinite under this selection rule. "
                    "The quoted finite lower bound is satisfied; other possible channels are separate.",
                    basis="conditional", model="Conserved total spin winding as electric charge",
                    assumptions=["The electric charge of the isolated state equals the total winding of the unit-spin direction on its enclosing sphere.",
                                 "The boundary field evolves continuously without defects crossing the sphere; the final neutrino and photon have total winding zero."],
                    extended_result=str(partial_lifetime), partial_rate=str(partial_rate),
                    quantity_definition_source="https://pdg.lbl.gov/2025/reviews/rpp2025-rev-conservation-laws.pdf")
            if ident == "particle.proton.lifetime_limit":
                rate = sp.Symbol("Gamma_total", positive=True)
                lifetime = sp.limit(1/rate, rate, 0, dir="+")
                add(ident, "n/experiments/physics/ToE/src/STANDARD-MODEL.md", "tau_p = limit(Gamma_total -> 0+, 1/Gamma_total)",
                    "Exact stability implies infinite mean life. The scorer accepts finite scalar predictions; this consequence satisfies every finite lower bound.",
                    basis="conditional", model="Historical exact proton stability",
                    assumptions=["All proton decay channels are forbidden."], extended_result=str(lifetime))
        elif ident in ("particle.proton.magnetic_moment", "particle.neutron.magnetic_moment"):
            add(ident, MODEL, "mu_parallel = -dE/dB at B=0; mu_N = e*hbar/(2*m_p)",
                "The moment needs the energy shift of the oriented nucleon in a weak applied field and its conversion to nuclear magnetons.")
            output = "p" if "proton" in ident else "n"
            add(ident, MOMENTS, "Quark charge-weighted spin sum in nuclear magnetons",
                value=canonical_output(backend, MOMENTS, 1, output), basis="conditional",
                engine="canonical N", model="Quark-loop magnetic moment",
                assumptions=["Each constituent shares one third of the full proton rest energy.",
                             "Use the historical constant holding force (g=2), charge assignments and spin weights."])
        elif ident == "particle.photon.mass":
            add(ident, PHOTON, "For a fully locked photon pc=E; (m*c^2)^2=E^2-(pc)^2.",
                value=canonical_output(backend, PHOTON, 2, "m", ("h", "f"), ("v",)),
                model="Locked light carrier measured by invariant rest energy", engine="canonical N",
                assumptions=["Identify light with the fully locked carrier moving at c (MODEL.md §3).",
                             "Use the carrier energy-momentum and invariant-mass readout of locked_carrier.n."])
        elif ident in ("particle.muon.mass", "particle.tau.mass", "particle.electron.mass"):
            add(ident, BOUND, "E_rest = hbar * omega_rest",
                f"The reported {name} requires the rest-frame spin frequency and its energy in MeV. "
                "A unit constituent does not select that lepton's stationary spin frequency.")
            # masses.py orders the three axes electron, muon, tau. Its phase
            # and scale are fitted there; keep both as symbols here.
            axis = ("particle.electron.mass", "particle.muon.mass", "particle.tau.mass").index(ident)
            amplitude = sp.Symbol("A", positive=True)
            phase = sp.Symbol("delta", real=True)
            roots = [amplitude*(1 + sp.sqrt(2)*sp.cos(phase + 2*sp.pi*k/3)) for k in range(3)]
            energies = [root**2 for root in roots]
            ratio = sp.trigsimp(sum(energies)/sum(roots)**2)
            if ratio != sp.Rational(2, 3):
                raise SetupError("The three-axis projection did not reproduce the equal-split invariant.")
            add(ident, "n/experiments/physics/ToE/src/suite/masses.py", f"E_rest = {energies[axis]}",
                "Equal steady and rotating energy shares give the dimensionless triplet ratio 2/3. "
                "The base energy A^2 and phase delta remain in the individual row.",
                basis="conditional", model="Three-axis equal-split lepton spin projection",
                assumptions=["The three charged leptons are projections of a shared amplitude 120 degrees apart.",
                             "The rotating and steady parts carry equal average energy; take nonnegative square-root branches."],
                koide_triplet_ratio=str(ratio), parameters=["A^2", "delta"])
        elif ident.startswith("particle.") and (ident.endswith(".mass") or ident.endswith(".mass_direct")):
            add(ident, BOUND, "E_bare = E_0 for every constituent",
                f"{name} uses a physical quark mass determination. A shared bare mass requires a "
                "matching relation to the quantity extracted in the stated scheme and a scale in its units.")
        elif ident == "qcd.regge.rho_a2_rho3_curvature":
            add(ident, BOUND, "M(3)^2 - 2*M(2)^2 + M(1)^2",
                "The spin integral needs the energies of the three distinct orbital configurations on this trajectory.")
            add(ident, REGGE, "M(J)^2 = 2*pi*sigma*(J-J_0); take its second finite difference",
                value=canonical_output(backend, REGGE, 1, "c", ("p", "s")), basis="conditional",
                model="Straight rotating-string trajectory", engine="canonical N",
                assumptions=["Use massless ends, constant tension and a common linear trajectory for all three states."])
        elif ident == "particle.proton.charge_radius":
            add(ident, BOUND, "r_p^2 = -6*dG_E(Q^2)/dQ^2 at Q^2=0 (natural units, G_E(0)=1)",
                "Total charge sets G_E(0). The measured radius requires its slope, which depends on the spatial charge and spin distribution and its length scale.")
        elif ident == "cp.neutron_edm_abs_psi_2020":
            add(ident, MODEL, "d_parallel = -dE/dE_field at zero applied electric field for a polarized neutron",
                "The row needs the spin-correlated, CP-odd electric energy response. The spin projection supplies no such matrix element without the neutron configuration and its response under reversal.")
            phase = sp.Symbol("phi", real=True)
            radius, charge_unit = sp.symbols("R e", positive=True)
            charges = (sp.Rational(2, 3), -sp.Rational(1, 3), -sp.Rational(1, 3))
            # In the symmetric rotating Y of proton.py, its three arm
            # angular momenta give the spin about their common normal.
            # An isotropic shell (proton2.py) has dipole q times its centre.
            orbit_dipole = sp.zeros(3, 1)
            for arm, charge in enumerate(charges):
                angle = phase + 2*sp.pi*arm/3
                centre = radius*sp.Matrix([sp.cos(angle), sp.sin(angle), 0])
                orbit_dipole += charge_unit*charge*centre
            orbit_dipole = orbit_dipole.applyfunc(sp.trigsimp)
            permanent = orbit_dipole.applyfunc(lambda d: sp.integrate(d, (phase, 0, 2*sp.pi))/(2*sp.pi))
            add(ident, "n/experiments/physics/ToE/src/suite/proton2.py",
                "d(phi) = sum_i q_i R_i(phi); d_permanent = integral d(phi) dphi / (2*pi)",
                value=sp.sqrt(permanent.dot(permanent)), basis="conditional",
                model="Symmetric rotating neutron Y with isotropic charged shells",
                instantaneous_dipole_vector=list(map(str, orbit_dipole)),
                assumptions=["Use the three rotating Y arms at equal radii from proton.py and neutron udd charges on isotropic shells from proton2.py.",
                             "The permanent dipole is the full-turn average. The ansatz has no CP-odd displacement perpendicular to the rotation plane."],
                engine="symbolic algebra")
        elif ident == "strong.theta_qcd_abs":
            add(ident, MODEL, "abs(theta_bar)",
                "The row requires the CP-odd phase of the strong interaction in the physical vacuum. Parity properties of a spin projection alone do not select that vacuum phase.")
        elif ident == "strong.alpha_s_mz" or ident.startswith("qcd.alpha_s."):
            add(ident, MODEL, "alpha_s(Q) = g_s(Q)^2/(4*pi) in the specified renormalization scheme",
                f"{name} requires the colour response at this momentum scale and its matching to the MSbar coupling. "
                "The geometric projection factors alone do not fix this normalized response.")
        else:
            raise SetupError(f"Strong/particle force readout not audited: {ident} ({name})")
    shell_rows = ("strong.isospin.neutron_proton.borsanyi2015", "particle.proton.mass", "particle.proton.charge_radius")
    if any(i in rows for i in shell_rows):
        relations = rotating_shell_relations(sp)
        for i in shell_rows:
            if i in rows:
                relevant = [rel for rel in relations if i in rel["rows"]]
                add(i, relevant[0]["source"], relevant[0]["formula"], relevant[0]["remaining"],
                    model="Rotating Y plus Coulomb energy of uniform charge shells", basis="conditional",
                    assumptions=relevant[0]["assumptions"], joint_relations=relevant,
                    **({"predicted_sign": "negative"} if i == shell_rows[0] else {}))
    return rows
