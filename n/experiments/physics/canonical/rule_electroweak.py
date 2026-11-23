"""Deductions for electromagnetic, weak and flavour measurements from the spin-force candidate."""

from alpha_action import electron_loop_alpha
from alpha_flux import flux_alpha
from alpha_moving import moving_loop_alpha
from alpha_zero import spin_projection_alpha
from deduced_electroweak import _ckm_norm, _width_records
from locking_tail import noisy_switch
from run import REPO, SetupError


MODEL = "n/experiments/physics/ToE/src/MODEL.md"
FORCE = "n/experiments/physics/ToE/src/force/Force.lean"
PARTICLES = "n/experiments/physics/ToE/src/STANDARD-MODEL.md"
WEAK = "n/experiments/physics/ToE/src/suite/weak.py"
MIXING = "n/experiments/physics/ToE/src/suite/to_checker.py"
HIERARCHY_N = "n/experiments/physics/canonical/gravity/fixed_count.n"
AREAS = {"EM", "QED", "weak", "flavour", "neutrinos"}


def _hierarchy_alpha(backend):
    """Solve the level-3 spin-composition count 3 + 7 + 127 = 137 through canonical N."""
    sp = backend.sympy
    scope = backend.compile(REPO / HIERARCHY_N)["scopes"][0]
    solved = backend.mathematics.solve_scope(scope, inputs={"a": sp.Integer(2)})
    if (solved.status != "solved" or len(solved.solutions) != 1
            or solved.conditions != ((),)
            or any(residual != 0 for residual in solved.residuals[0])):
        raise SetupError(f"{HIERARCHY_N} scope 1 did not solve the spin-composition hierarchy.")
    sol = solved.solutions[0]
    total = sol["b"] + sol["c"] + sol["d"]
    if total != 137:
        raise SetupError(f"{HIERARCHY_N} level-3 hierarchy sum changed: {total}")
    return {
        "basis": "conditional",
        "model": "Combinatorial spin-composition hierarchy (level-3 cumulative count)",
        "source": HIERARCHY_N,
        "engine": "canonical N",
        "formula": "alpha(0) = 1 / (b + c + d), with b = 2^2 - 1, c = 2^b - 1, d = 2^c - 1",
        "value": sp.Rational(1, total),
        "reason": None,
        "parameters": [],
        "gap_kinds": [],
        "assumptions": [
            "Start the Z2 spin-composition hierarchy from a = 2 independent spins, the unique base count that grows past two levels before matrix room runs out (MODEL.md §2, suite/hierarchy.py).",
            "Identify the bare inverse electromagnetic coupling 1/alpha(0) with the level-3 cumulative count 3 + 7 + 127 = 137, omitting vacuum-polarization screening.",
        ],
        "calculation": {
            "levels": [int(sol["b"]), int(sol["c"]), int(sol["d"])],
            "cumulative_level_3": int(total),
            "hierarchy_source": "n/experiments/physics/ToE/src/suite/hierarchy.py",
        },
    }


def charged_lepton_lifetime_relation(sp):
    """Eliminate the shared weak strength using the partial tau electron channel."""
    strength, tau_mass, muon_mass, qcd = sp.symbols("strength m_tau m_mu alpha_s_at_tau", positive=True)
    muon_rate = strength * muon_mass**5
    tau_e_rate = strength * tau_mass**5
    tau_rate = tau_e_rate * (2 + 3*(1 + qcd/sp.pi))
    lifetime_ratio = sp.factor(muon_rate/tau_rate)
    strength_free = sp.simplify(lifetime_ratio * (tau_mass/muon_mass)**5)
    if strength_free != sp.pi/(3*qcd + 5*sp.pi):
        raise ValueError("The lifetime ratio did not eliminate the common weak strength.")
    return {
        "basis": "conditional", "source": "n/experiments/physics/ToE/src/suite/to_checker.py:104",
        "rows": ["particle.tau.lifetime", "particle.muon.lifetime", "particle.tau.mass", "particle.muon.mass"],
        "formula": "(tau_tau/tau_mu) * (m_tau/m_mu)^5 = 1/(5 + 3 alpha_s(m_tau)/pi)",
        "remaining": "The pole-mass ratio and the strong correction at the tau scale remain unspecified.",
        "assumptions": ["One common short-range flip strength with rates proportional to pole mass to the fifth.",
                        "Two leptonic tau channels and a three-colour ud channel with the source's leading QCD correction."],
    }


def _width_relations(sp, widths):
    """Eliminate the normalization and shape parameters in the compiled width equations."""
    total, invisible, leptonic, hadronic, charged = (
        "weak.z.width", "weak.z.invisible_width_lep2006", "weak.z.leptonic_width_lep2006",
        "weak.z.hadronic_width_lep2006", "weak.w.width")
    ids = [total, invisible, leptonic, hadronic, charged]
    if not all(ident in widths for ident in ids):
        return {}
    fermi, mz, mw, angle, strong = sp.symbols("G_F M_Z M_W sin2_theta_W alpha_s", positive=True)
    names = {str(symbol): symbol for symbol in (fermi, mz, mw, angle, strong)}
    z, inv, ell, had, w = (sp.sympify(widths[ident]["formula"], locals=names) for ident in ids)
    # The canonical scopes return the total W/Z widths in GeV and partial Z widths in MeV.
    ell_ratio, had_ratio = sp.cancel(ell/inv), sp.cancel(had/inv)
    w_ratio = sp.cancel(1000*w/inv * (mz/mw)**3)
    qcd = sp.factor((w_ratio - 2)/4)
    # Up/down weak charges in the source are (1/2,2/3), (-1/2,-1/3).
    # Subtracting their hadronic quadratic from the charged-lepton quadratic
    # eliminates sin^4(theta). The remaining linear equation fixes the angle.
    recovered_angle = sp.cancel((34 + 33*ell_ratio - 9*had_ratio/qcd)/40)
    residuals = (
        1000*z - inv - 3*ell - had,
        4*sp.sqrt(2)*sp.pi*(inv/1000)/(fermi*mz**3) - 1,
        qcd - (1 + strong/sp.pi),
        recovered_angle - angle,
        8*recovered_angle**2 - 4*recovered_angle + 1 - 3*ell_ratio,
        ell_ratio - sp.Rational(1, 6) - sp.Rational(8, 3)*(angle - sp.Rational(1, 4))**2,
    )
    if any(sp.simplify(residual) != 0 for residual in residuals):
        raise ValueError("The joint width relations disagree with the canonical width scopes.")
    normalization = {
        "rows": [invisible, "weak.fermi_constant", "weak.z.mass"],
        "formula": "4 sqrt(2) pi (Gamma_inv/1000)/(G_F M_Z^3) = 1",
        "units": "Gamma_inv in MeV, M_Z in GeV, G_F in GeV^-2",
        "deduction": "Three left-handed neutrino channels carry identical weak weights.",
    }
    count = {
        "rows": [total, invisible, leptonic, hadronic],
        "formula": "1000 Gamma_Z = Gamma_inv + 3 Gamma_ell + Gamma_had",
        "units": "Gamma_Z in GeV; partial widths in MeV",
        "deduction": "The three charged-lepton widths are identical in the massless-lepton approximation.",
        "measurement_dependence": "The catalogue's invisible width is extracted by subtracting "
                                  "visible widths from the total. This identity supplies no independent "
                                  "absolute-width prediction.",
    }
    lower_bound = {
        "rows": [leptonic, invisible, "weak.sin2theta_msbar_mz"],
        "formula": "Gamma_ell/Gamma_inv = 1/6 + (8/3)(sin²(theta_W)-1/4)^2 >= 1/6",
        "units": "Both widths in the same energy units",
        "deduction": "The common neutral-current strength and Z energy cancel. Completing the square "
                     "bounds the ratio for any real mixing angle in this tree-level readout.",
    }
    shape = {
        "rows": [charged, invisible, leptonic, hadronic, "weak.w.mass", "weak.z.mass"],
        "definitions": ["L = Gamma_ell/Gamma_inv", "H = Gamma_had/Gamma_inv",
                        "Q = (1000 Gamma_W/Gamma_inv * (M_Z/M_W)^3 - 2)/4",
                        "X = (34 + 33 L - 9 H/Q)/40"],
        "formula": "8 X^2 - 4 X + 1 = 3 L",
        "units": "Gamma_W, M_W, M_Z in GeV; partial Z widths in MeV",
        "deduction": "Eliminates G_F, sin²(theta_W) and the common leading QCD factor from the "
                     "tree-level weak-charge equations. In this approximation Q=1+alpha_s/pi and X=sin²(theta_W).",
    }
    relations = {}
    for relation in (normalization, count, shape, lower_bound):
        relation.update(basis="conditional", source="n/experiments/physics/ToE/src/suite/to_checker.py:89")
        for ident in relation["rows"]:
            relations.setdefault(ident, []).append(relation)
    return relations


def _neutrino_split_ratio(sp):
    """Cancel the common amplitude in the archived three-projection neutrino hypothesis."""
    delta = sp.Symbol("delta", real=True)
    shapes = [1 + sp.sqrt(2)*sp.cos(delta + shift) for shift in (2*sp.pi/3, 4*sp.pi/3, 0)]
    # m_i = A² shape_i², so its square is A^4 shape_i^4. The interval
    # 0 < delta < pi/3 includes normal-ordered states with this labelling.
    ratio = (shapes[1]**4 - shapes[0]**4)/(shapes[2]**4 - shapes[0]**4)
    ends = [sp.simplify(ratio.subs(delta, phase)) for phase in (0, sp.pi/3)]
    if ends != [0, 1]:
        raise ValueError("Degenerate endpoints of the three-projection family changed.")
    return {
        "basis": "conditional", "source": "n/experiments/physics/ToE/src/suite/masses.py",
        "rows": ["pmns.no.delta_m21_squared", "pmns.no.delta_m31_squared"],
        "formula": "Delta_m21²/Delta_m31² = (b2^4-b1^4)/(b3^4-b1^4)",
        "definition": "b_j = 1 + sqrt(2) cos(delta + phi_j), with phi=(2pi/3,4pi/3,0).",
        "deduction": "The common amplitude and its physical unit cancel. The ratio approaches zero "
                     "where the first two masses coincide and one where the upper two masses coincide.",
        "assumptions": ["The three propagation masses come from the source's equal-split three-axis projection."],
        "remaining": "The orientation delta changes the splitting ratio, and absolute splittings also need the common amplitude.",
    }


def _mixing_checks(sp):
    # The 120-degree mass construction is a planar modulation plus a common
    # component. Its three prongs alone have rank two; adding the steady
    # component yields an orthonormal set. Neither construction specifies
    # which propagation states a weak-flavour detector prepares.
    phases = (0, 2*sp.pi/3, 4*sp.pi/3)
    prongs = sp.Matrix([[sp.cos(phi), sp.sin(phi)] for phi in phases])
    lifted = sp.Matrix([[1, sp.sqrt(2)*sp.cos(phi), sp.sqrt(2)*sp.sin(phi)] for phi in phases]) / sp.sqrt(3)
    if prongs.rank() != 2 or sp.simplify(lifted * lifted.T) != sp.eye(3):
        raise ValueError("The geometry of the three mass projections changed.")

    # Use the two clock phases at the same detection event. With one phase
    # removed, the complex survival amplitude is p + (1-p)*exp(-i*phase),
    # where p is the first mass component's squared flavour projection.
    p, phase = sp.symbols("p phase", real=True)
    amplitude = p + (1-p)*sp.exp(-sp.I*phase)
    survival = sp.expand_complex(amplitude*sp.conjugate(amplitude))
    if sp.trigsimp(survival - (1 - 4*p*(1-p)*sp.sin(phase/2)**2)) != 0:
        raise ValueError("Two-state clock survival identity failed.")
    same_clocks = [sp.simplify(survival.subs({phase: sp.pi, p: weight}))
                   for weight in (1, sp.Rational(1, 2))]
    if same_clocks != [1, 0]:
        raise ValueError("The change of flavour basis did not change the survival probability.")
    p1, p2 = sp.symbols("p1 p2", real=True)
    weights = (p1, p2, 1-p1-p2)
    z2, z3 = sp.symbols("z2 z3", nonzero=True)
    phases_at_detector = (sp.Integer(1), z2, z3)
    # |z_j| = 1, so 1/z_j is its complex conjugate. This verifies the
    # three-mode relation for any prepared flavour weights and mode phases.
    survival3 = (sum(w*z for w, z in zip(weights, phases_at_detector)) *
                 sum(w/z for w, z in zip(weights, phases_at_detector)))
    loss = sum(weights[i]*weights[j]*(2 - phases_at_detector[i]/phases_at_detector[j]
                                      - phases_at_detector[j]/phases_at_detector[i])
               for i, j in ((0, 1), (0, 2), (1, 2)))
    if sp.cancel(survival3 + loss - 1) != 0:
        raise ValueError("Three-mode coherent survival identity failed.")
    clocks = {
        "basis": "conditional", "source": "n/experiments/physics/ToE/src/suite/particles.py",
        "rows": ["pmns.no.theta12", "pmns.no.theta13", "pmns.no.theta23",
                 "pmns.no.delta_m21_squared", "pmns.no.delta_m31_squared"],
        "formula": "P_ee = 1 - 4 sum_{i<j} p_i p_j sin²(phi_ij/2), "
                   "phi_ij = (m_i²-m_j²) c⁴ L/(2 hbar c E)",
        "definition": "p_1=cos²(theta12)cos²(theta13), p_2=sin²(theta12)cos²(theta13), p_3=sin²(theta13).",
        "assumptions": ["Coherent unitary flavour propagation in vacuum with the source's phases "
                        "compared at one detection event."],
        "derived_ratio": "(L/E)_21 at first pairwise oscillation maximum / (L/E)_31 at its "
                         "first maximum = Delta_m31² / Delta_m21², for nonzero splittings and mode weights.",
        "mass_projection_geometry": "The three unit planar prongs have rank two. The steady-plus-rotating "
                                    "vectors (1, sqrt(2) cos(phi_j), sqrt(2) sin(phi_j))/sqrt(3) "
                                    "are orthonormal for the source's three phases.",
        "counterexample": "For the same two clocks with phase difference pi, a flavour aligned with "
                          "one mode survives with probability 1; an equal superposition survives with "
                          "probability 0. Rotations in any selected pair preserve the mass eigenvalues. "
                          "The mass projections alone do not select the detected flavour axes.",
    }

    # Unitary three-mode matrices and their complex conjugates have identical
    # modulus data. The source explicitly counts one irreducible Dirac phase.
    omega = (sp.I*sp.sqrt(3)-1)/2
    matrix = sp.Matrix(3, 3, lambda i, j: omega**((i*j) % 3)/sp.sqrt(3))
    if sp.simplify(matrix*matrix.H) != sp.eye(3):
        raise ValueError("The conjugate-phase witness must have unitary mixing.")
    apex = sp.simplify(-matrix[0, 0]*sp.conjugate(matrix[0, 2]) /
                       (matrix[1, 0]*sp.conjugate(matrix[1, 2])))
    jarlskog = sp.im(matrix[0, 0]*matrix[1, 1]*sp.conjugate(matrix[0, 1]*matrix[1, 0]))
    if sp.im(apex) == 0 or sp.simplify(jarlskog - sp.sqrt(3)/18) != 0:
        raise ValueError("The two equal-modulus frames must have distinguishable CP observables.")
    cp = {
        "basis": "conditional", "source": "n/experiments/physics/ToE/src/suite/cosmos.py",
        "rows": ["ckm.first_row_unitarity_pdg2025", "ckm.rho_bar", "ckm.eta_bar", "pmns.no.delta_cp"],
        "formula": "rho_bar + i eta_bar = -V_ud V_ub* / (V_cd V_cb*)",
        "deduction": "Three-mode unitary mixing permits one irreducible Dirac phase.",
        "counterexample": "The normalized three-mode Fourier frame and its conjugate have identical "
                          "squared projections. Their CKM apexes are 1/2 ± i sqrt(3)/2 and their "
                          "Jarlskog invariants are ±sqrt(3)/18. These are mathematical witnesses "
                          "for the missing phase, evaluated without a fit.",
    }
    return clocks, cp


def audit(backend, entries):
    sp = backend.sympy
    targets = {key for key, entry in entries.items() if entry["area"] in AREAS}
    rows = {}

    def open_row(ident, source, formula, reason, *, gaps=("physical relation",), **details):
        if ident in targets:
            rows[ident] = [{"model": "Spin-force projection", "basis": "candidate",
                            "source": source, "formula": formula, "reason": reason,
                            "value": None, "gap_kinds": list(gaps), **details}]

    if "em.alpha_zero" in targets:
        row = spin_projection_alpha(sp)
        rows["em.alpha_zero"] = [
            dict(row, basis="candidate", gap_kinds=["physical relation", "unevaluated state/integral"]),
            electron_loop_alpha(sp), flux_alpha(sp), moving_loop_alpha(sp),
            _hierarchy_alpha(backend),
        ]
    open_row("em.delta_alpha_had5_mz", MODEL, None,
             "The static electric projection constrains the zero-momentum response. Comparing it "
             "with the response at the Z scale requires the five-flavour hadronic current spectrum.",
             gaps=("unevaluated state/integral", "physical relation"))

    for ident, angle in (("ckm.lambda", "Cabibbo angle"), ("ckm.A", "second CKM angle"),
                         ("ckm.rho_bar", "real triangle coordinate"),
                         ("ckm.eta_bar", "imaginary triangle coordinate")):
        open_row(ident, MIXING, "Sum of squared projections onto a complete orthonormal frame = 1",
                 f"Rotating the generation frame preserves its row norm while changing its orientation. "
                 f"The candidate does not specify the {angle} or a complex weak-amplitude matrix.")
    ckm_id = "ckm.first_row_unitarity_pdg2025"
    if ckm_id in targets:
        open_row(ckm_id, MIXING, "|V_ud|² + |V_us|² + |V_ub|²",
                 "Applying the unit-vector projection identity requires identifying these three "
                 "weak amplitudes with the complete coordinates of one frame direction.")
        rotation = _ckm_norm(backend)
        rotation.update(basis="conditional",
                        assumptions=["The three observed down-type transition amplitudes exhaust "
                                     "the coordinates of an up-type direction in the rotated flavour frame."],
                        interpretation_source=MIXING, gap_kinds=[])
        rows[ckm_id].append(rotation)

    for name in ("theta12", "theta13", "theta23", "delta_cp"):
        open_row(f"pmns.no.{name}", PARTICLES, None,
                 f"The oscillation clock describes relative phase accumulation of propagation modes. "
                 f"Determining {name} requires projecting their states onto the detected flavours, "
                 "including a complex phase for the CP observable.")
    for i in (2, 3):
        ident = f"pmns.no.delta_m{i}1_squared"
        base, delta1, deltai = sp.symbols(f"m_common delta_1 delta_{i}", real=True)
        difference = sp.factor((base + deltai)**2 - (base + delta1)**2)
        open_row(ident, PARTICLES, str(difference),
                 "Writing each propagation mass as the common constituent mass plus its deviation "
                 "cancels the common squared term. The projected states' deviations remain unknown.",
                 gaps=("unevaluated state/integral", "unit conversion"),
                 equal_total_mass_limit=str(difference.subs(deltai, delta1)),
                 definition=f"delta_j = m_j - m_common in energy units")
    neutrino_rows = ["pmns.no.delta_m21_squared", "pmns.no.delta_m31_squared"]
    if any(ident in rows for ident in neutrino_rows):
        relation = _neutrino_split_ratio(sp)
        for ident in neutrino_rows:
            if ident in rows:
                rows[ident][0]["joint_relations"] = [relation]
    if any(ident.startswith(("ckm.", "pmns.")) for ident in targets):
        for relation in _mixing_checks(sp):
            for ident in relation["rows"]:
                if ident in rows:
                    rows[ident][0].setdefault("joint_relations", []).append(relation)

    open_row("weak.fermi_constant", WEAK, None,
             "The left-handed flip specifies which transitions can occur. The low-energy matrix "
             "element giving the dimensionful flip strength has yet to be calculated.",
             gaps=("unevaluated state/integral", "physical relation"))
    open_row("weak.sin2theta_msbar_mz", WEAK, None,
             "The force's weak and electric projections need a relative normalization at the Z "
             "scale in the catalogue's renormalization convention.")
    open_row("higgs.vev_fermi", "n/experiments/physics/scorer/scripts/import_constants.py",
             "v = 1/sqrt(sqrt(2) G_F)",
             "The catalogue defines this energy through the weak strength. The force leaves "
             "the corresponding low-energy transition matrix element unresolved.")
    for carrier in ("w", "z"):
        open_row(f"weak.{carrier}.mass", FORCE, "A stationary phase exists when |D| ≤ 2K.",
                 f"The locking threshold compares a rhythm difference with the projected force. "
                 f"No step identifies that threshold with the {carrier.upper()} rest energy in GeV.",
                 gaps=("physical relation", "unevaluated state/integral"))
    if "weak.w.mass" in rows:
        rows["weak.w.mass"].append(noisy_switch(sp))
    open_row("higgs.mass", PARTICLES, "Scalar resonance rest energy in GeV",
             "Spin zero constrains the state's angular momentum. To obtain the measured mass, "
             "the spin-state response must exhibit a scalar resonance and fix its rest energy.",
             gaps=("physical relation", "unevaluated state/integral", "unit conversion"))
    open_row("higgs.width", PARTICLES, "Sum of the scalar resonance's partial widths",
             "Obtaining the width in MeV requires the resonance's transition amplitudes and the "
             "available final-state energies.", gaps=("unevaluated state/integral", "unit conversion"))
    widths = _width_records(backend, {k: entries[k] for k in targets})
    for ident, width in widths.items():
        open_row(ident, WEAK, None, "Counting allowed flips gives relative channel multiplicities. "
                 "The absolute transition rate needs the projected weak matrix element and carrier energy.")
        width.update(basis="conditional", gap_kinds=["physical relation", "unevaluated state/integral"])
        rows[ident].append(width)
    for ident, relations in _width_relations(sp, widths).items():
        if ident in rows:
            rows[ident][-1]["joint_relations"] = relations

    proton_rate, other = sp.symbols("proton_channel_rate other_disappearance_rate", positive=True)
    difference = sp.factor(1/proton_rate - 1/(proton_rate + other))
    open_row("weak.neutron_lifetime_beam_minus_bottle", "n/experiments/physics/ToE/src/suite/layers.py",
             str(difference), "The beam infers a lifetime from detected protons. The bottle infers "
             "one from total neutron loss. A calculated value requires their branching and method "
             "responses. The intrinsic one-channel lifetime calculation supplies neither.",
             gaps=("unevaluated state/integral", "experimental inputs"),
             formula_scope="Ideal, efficiency-corrected methods before instrument-specific effects.")
    if "weak.neutron_lifetime_beam_minus_bottle" in rows:
        single_channel = sp.simplify(difference.subs(other, 0))
        if single_channel != 0:
            raise SetupError("Single-channel neutron lifetime difference did not vanish.")
        rows["weak.neutron_lifetime_beam_minus_bottle"].append({
            "basis": "conditional", "model": "Single-channel weak-flip neutron decay",
            "source": "n/experiments/physics/ToE/src/suite/layers.py", "engine": "exact symbolic calculation",
            "formula": "tau_beam - tau_bottle = 1/Gamma_p - 1/(Gamma_p + Gamma_other) at Gamma_other = 0",
            "value": single_channel, "reason": None, "gap_kinds": [],
            "assumptions": [
                "A free neutron decays solely via the d -> u weak flip into p + e^- + anti-nu_e (Gamma_other = 0).",
                "Compare ideal, efficiency-corrected beam and bottle lifetimes with no unmodeled systematic offset.",
            ],
        })
    open_row("cp.electron_edm_abs_hff_2023", PARTICLES, None,
             "A polar electric dipole along the axial spin requires the CP-odd field response. "
             "The candidate's handedness and magnetic moment alone do not determine it.")
    edm = "cp.electron_edm_abs_hff_2023"
    if edm in rows:
        position = sp.Matrix(sp.symbols("x y z", real=True))
        momentum = sp.Matrix(sp.symbols("p_x p_y p_z", real=True))
        charge, velocity_factor, central_force_factor = sp.symbols("q velocity_factor central_force_factor", real=True)
        spin = position.cross(momentum)
        spin_rate = (velocity_factor*momentum).cross(momentum) + position.cross(central_force_factor*position)
        projected_dipole = sp.expand(charge * position.dot(spin))
        if spin_rate != sp.zeros(3, 1) or projected_dipole != 0:
            raise ValueError("The central charged-loop spin projection changed.")
        rows[edm].append({
            "basis": "conditional", "model": "One-charge central lepton loop",
            "source": "n/experiments/physics/ToE/src/suite/g_factor.py", "engine": "exact symbolic calculation",
            "formula": "|d_e| = |q x · (x × p)| / |x × p|",
            "value": sp.Abs(projected_dipole), "reason": None, "gap_kinds": [],
            "assumptions": ["The central origin is the lepton rest centre. All of its charge resides "
                            "in the orbital loop, with spin S = x × p of nonzero length.",
                            "The electron has no independent CP-odd spin-electric coupling beyond "
                            "the charge displacement of this model."],
            "calculation": {"dS_dt": list(map(str, spin_rate)),
                            "dipole_dot_spin": str(projected_dipole),
                            "scope": "Both identities are instantaneous for any radial wobble; a circular orbit is unnecessary."},
            "comparison_condition": "The HfF+ extraction sets the scalar electron–nucleon CP-odd contribution to zero.",
            "measurement_source": "https://jila-pfc.colorado.edu/sites/default/files/2023-08/eEDM_Science_2023.pdf",
        })

    for ident, particle in (("qed.electron_anomaly_rb2020_history", "electron"),
                            ("qed.muon_anomaly_2021_history", "muon"),
                            ("qed.muon_anomaly_2025", "muon")):
        n = sp.Symbol("n", positive=True)
        anomaly = sp.factor(((n + 1)/n - 2) / 2)
        circular_anomaly = sp.simplify(anomaly.subs(n, 1))
        if circular_anomaly != 0:
            raise SetupError("Constant-pull circular lepton lock anomaly changed.")
        open_row(ident, PARTICLES, "a = (g - 2)/2",
                 f"The candidate needs the {particle}'s magnetic response including the wobble "
                 "and fluctuations around the circular state.",
                 gaps=("unevaluated state/integral",),
                 circular_loop={"assumption": "Steady circular loop in a central potential proportional to r^n.",
                                "anomaly": str(anomaly), "constant_central_pull": str(circular_anomaly),
                                "source": "n/experiments/physics/ToE/src/suite/g_factor.py"})
        if ident in rows:
            rows[ident].append({
                "basis": "conditional", "model": "Circular constant-pull lepton lock (n = 1)",
                "source": "n/experiments/physics/ToE/src/suite/g_factor.py", "engine": "exact symbolic calculation",
                "formula": "g = (n + 1)/n at n = 1; a = (g - 2)/2",
                "value": circular_anomaly, "reason": None, "gap_kinds": [],
                "assumptions": [
                    f"Model the {particle} as a steady circular c-speed spin-1/2 lock held by the n = 1 constant central pull (STANDARD-MODEL.md, g_factor.py).",
                    "Omit radial wobble and vacuum-field fluctuations around the circular orbit.",
                ],
            })
    open_row("atomic.hydrogen_lamb_shift_2019", "n/experiments/physics/ToE/src/suite/lamb.py",
             "(E_2S,F=0 - E_2P,F=1)/h",
             "The projection must give both fluctuation-induced level shifts and the hyperfine "
             "contributions. A leading isolated S-level shift leaves the measured interval unresolved.",
             gaps=("unevaluated state/integral", "unit conversion"))
    if "atomic.hydrogen_lamb_shift_2019" in rows:
        em, rest, bethe = sp.symbols("alpha electron_rest_energy bethe_ratio", positive=True)
        rydberg = em**2 * rest / 2
        shift_2s = 4*em**5*rest*sp.log(rest/(bethe*rydberg))/(3*sp.pi*2**3)
        ratio = sp.factor(shift_2s/rydberg)
        if rest in ratio.free_symbols:
            raise ValueError("The leading 2S shift in Rydberg units retained a rest scale.")
        rows["atomic.hydrogen_lamb_shift_2019"][0]["joint_relations"] = [{
            "basis": "conditional", "source": "n/experiments/physics/ToE/src/suite/lamb.py",
            "rows": ["atomic.hydrogen_lamb_shift_2019", "atomic.rydberg_constant", "em.alpha_zero"],
            "formula": "leading 2S shift/(h c R_inf) = alpha^3/(3 pi) log(2/(b alpha²))",
            "definition": "b = mean excitation energy/(h c R_inf)",
            "deduction": "Dividing the source's leading 2S energy by the infinite-nuclear-mass "
                         "Rydberg energy eliminates the electron rest scale. The measured interval also contains "
                         "the 2P and hyperfine contributions; b and alpha remain symbolic.",
        }]
    half = sp.Rational(1, 2)
    weights = [(F*(F + 1) - 2*half*(half + 1))/2 for F in (0, 1)]
    open_row("atomic.hydrogen_ground_hyperfine_1970", "n/experiments/physics/scorer/catalogue/precision_completion.json",
             "(E_triplet - E_singlet)/h",
             "The spin scalar product changes by one between the two levels. A frequency needs "
             "the interaction energy averaged over their hydrogen ground state and divided by h.",
             gaps=("unevaluated state/integral", "unit conversion"),
             spin_half_matrix_elements=list(map(str, weights)), angular_difference=str(weights[1]-weights[0]))
    open_row("qed.orthopositronium_decay_rate.kataoka2009", PARTICLES, None,
             "The two-spin triplet labels the initial state. A decay rate needs its annihilation "
             "matrix element and available photon modes. The lock's spin selection argument gives no rate.")
    missing = targets - rows.keys()
    if missing:
        raise ValueError("Unaudited electroweak observables: " + ", ".join(sorted(missing)))
    return rows
