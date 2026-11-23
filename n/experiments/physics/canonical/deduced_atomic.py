"""Atomic and nuclear consequences of the existing candidate equations."""

from run import HERE, SetupError


def _record(source, model, formula, reason=None, *, value=None, parameters=(),
            assumptions=(), engine="symbolic algebra"):
    return {
        "source": source,
        "model": model,
        "formula": formula,
        "value": value,
        "reason": reason,
        "parameters": list(parameters),
        "assumptions": list(assumptions),
        "engine": engine,
    }


def _solve(backend, source, number, inputs):
    ir = backend.compile(HERE / source)
    result = backend.mathematics.solve_scope(ir["scopes"][number - 1], inputs=inputs)
    if (result.status != "solved" or len(result.solutions) != 1
            or result.conditions != ((),)
            or any(residual != 0 for residual in result.residuals[0])):
        raise SetupError(f"Expected an exact symbolic solution of {source}, scope {number}")
    return result.solutions[0]


def _binding_rows(backend, entries):
    source = "nuclear/binding_per_nucleon.n"
    inputs = ("A", "Z", "v", "s", "x", "q", "r")
    unpaired = _solve(backend, source, 2, inputs)
    expressions = {
        (0, 0): _solve(backend, source, 1, (*inputs, "p")),
        (0, 1): unpaired,
        (1, 0): unpaired,
        (1, 1): _solve(backend, source, 3, (*inputs, "p")),
    }
    sp = backend.sympy
    names = {"v": "a_V", "s": "a_S", "x": "a_A", "p": "a_P"}
    alpha, hc, rest_energy_unit = sp.symbols("alpha hbar_c E_0", positive=True)
    output = {}
    for ident, entry in entries.items():
        if not ident.startswith("nuclear.binding_per_nucleon."):
            continue
        mass_number, protons = (entry["nuclide"][name] for name in ("A", "Z"))
        neutrons = mass_number - protons
        if mass_number < 12:
            if mass_number == 2:
                output[ident] = _record(
                    "n/experiments/physics/ToE/src/suite/nuclear.py", "deuteron square well",
                    "sqrt(V_0-B)*cot(2*sqrt(2*mu*(V_0-B))/E_0) = -sqrt(B). "
                    "For total binding B in MeV the row measures 1000*B/2 keV/nucleon.",
                    "The square-well relation links the binding energy to the depth V_0. "
                    "The source inserts the measured binding energy and solves for V_0.",
                    parameters=("V_0", "mu", "E_0"), engine="source audit",
                    assumptions=("The well radius is 2*hbar_c/E_0. mu is half the nucleon rest energy in MeV. "
                                 "E_0 is the shared constituent rest energy in MeV.",),
                )
            else:
                output[ident] = _record(
                    "n/experiments/physics/ToE/src/suite/nuclei.py", "few-nucleon binding", None,
                    f"The liquid-drop calculation applies only from A = 12. This nucleus has A = {mass_number}.",
                    engine="model scope",
                )
            continue
        solution = expressions[protons % 2, neutrons % 2]
        bindings = {solution["A"]: mass_number, solution["Z"]: protons,
                    solution["q"]: alpha * hc, solution["r"]: 2 * hc / rest_energy_unit}
        bindings.update({solution[letter]: sp.Symbol(name)
                         for letter, name in names.items() if letter in solution})
        expression = sp.factor(solution["y"].subs(bindings, simultaneous=True))
        parameters = sorted(map(str, expression.free_symbols))
        reason = ("The isotope's liquid-drop expression depends on " + ", ".join(parameters)
                  + ". The source fits its nuclear coefficients to measured binding energies.")
        output[ident] = _record(
            "n/experiments/physics/canonical/" + source, "nuclear liquid-drop binding",
            str(expression), reason, parameters=parameters, engine="canonical N",
            assumptions=[f"A = {mass_number}, Z = {protons}, neutron count = {neutrons}",
                         "The candidate's pairing branch follows proton and neutron parity.",
                         "With the contact distance from nuclear.py, r_0 = 2*hbar_c/E_0, "
                         "the Coulomb coefficient (3/5)*alpha*hbar_c/r_0 = (3/10)*alpha*E_0. "
                         "E_0 is the shared constituent rest energy in MeV."],
        )
    return output


def audit(backend, entries):
    """Keep energy and length scales symbolic and solve the normalized moment equations."""
    sp = backend.sympy
    nuclear_directory = "n/experiments/physics/canonical/nuclear/"
    atomic_directory = "n/experiments/physics/canonical/cosmology-atomic/"
    candidate_suite = "n/experiments/physics/ToE/src/suite/"
    moments = _solve(backend, "nuclear/magnetic_moments.n", 1, ())
    radius = _solve(backend, "nuclear/alpha_charge_radius.n", 1, ("A", "r"))
    helium = _solve(backend, "cosmology-atomic/helium_ionization.n", 1, ("R", "z", "Z"))

    alpha, electron, proton, h = sp.symbols("alpha m_e_c2 m_p_c2 h", positive=True)
    reduced_energy = electron * proton / (electron + proton)
    def level(n):
        # j = 1/2 for both states in the existing Sommerfeld readout.
        denominator = n - 1 + sp.sqrt(1 - alpha**2)
        return reduced_energy * (1 / sp.sqrt(1 + (alpha / denominator)**2) - 1)
    frequency = (level(2) - level(1)) / h

    hc, rest_energy_unit = sp.symbols("hbar_c E_0", positive=True)
    alpha_radius = radius["R"].subs({radius["A"]: 4, radius["r"]: 2 * hc / rest_energy_unit})
    ry, zeff = sp.symbols("Ry Z_eff", positive=True)
    ionization = helium["v"].subs({helium["R"]: ry, helium["z"]: zeff, helium["Z"]: 2})
    resolved = _binding_rows(backend, entries)
    resolved.update({
        "atomic.hydrogen_1s2s_2013": _record(
            atomic_directory + "hydrogen_1s2s.n", "Sommerfeld hydrogen with reduced mass",
            str(frequency),
            "The frequency still needs the fine-structure constant, electron and proton rest energies, and the energy-to-frequency conversion. The level equation omits the 1S radiative correction.",
            parameters=("alpha", "m_e_c2", "m_p_c2", "h"),
            assumptions=("The row compares n = 1 and n = 2 at total angular momentum j = 1/2.",
                         "The real Sommerfeld branches require 0 < alpha < 1."),
        ),
        "atomic.helium4_tuneout_henson2022": _record(
            "n/experiments/physics/scorer/catalogue/atomic_recovery_sources.md", "helium dynamic response",
            "dynamic_polarizability(f_TO) = 0",
            "The candidate supplies no frequency-dependent response of the metastable two-electron state. Computing its zero needs excitation energies, transition strengths, and an absolute frequency scale.",
        ),
        "atomic.helium4_triplet_ionization_clausen2025": _record(
            "n/experiments/physics/scorer/catalogue/atomic_recovery_sources.md", "helium triplet threshold",
            "frequency = (E(He+) - E(He 1s2s triplet))/h",
            "The candidate's screened ground-state helium equation gives neither the metastable triplet energy nor its ionization threshold. The transition needs a correlated two-electron spectrum and an absolute energy scale.",
        ),
        "atomic.rydberg_constant": _record(
            candidate_suite + "to_checker.py", "whole-turn atomic scale",
            "R_inf = alpha**2 * m_e * c / (2*h)",
            "The identity gives the atomic scale in terms of the fine-structure constant, electron mass, speed of light, and Planck constant. It supplies no independent value for the unfixed physical inputs.",
            parameters=("alpha", "m_e", "c", "h"),
        ),
        "atomic.ionization.he.neutral": _record(
            atomic_directory + "helium_ionization.n", "screened helium ground state",
            str(ionization),
            "The two energies leave the Rydberg energy scale and the effective screening charge undetermined. The old numerical result selected both.",
            parameters=("Ry", "Z_eff"), engine="canonical N",
            assumptions=("Helium has Z = 2. The prior model represents each screened electron by a hydrogenic ground state.",),
        ),
        "particle.deuteron.charge_radius": _record(
            candidate_suite + "nuclear.py", "few-nucleon charge radius", None,
            "The overlap rule gives a contact distance, not a deuteron charge distribution. The radius needs a proton-neutron wavefunction, finite nucleon charge sizes, and a length scale.",
        ),
        "particle.alpha.charge_radius": _record(
            nuclear_directory + "alpha_charge_radius.n", "uniform alpha charge sphere",
            str(alpha_radius),
            "A radius in fm requires the length hbar_c/E_0. The source used a rounded contact distance.",
            parameters=("E_0", "hbar_c"), engine="canonical N with symbolic contact radius",
            assumptions=("The candidate uses a uniform charge ball with A = 4 and contact distance 2*hbar_c/E_0. "
                         "E_0 is the shared constituent rest energy in MeV.",),
        ),
        "nuclear.deuteron_tensor_coupling_d2_code1971": _record(
            "n/experiments/physics/scorer/catalogue/nuclear_recovery_sources.md", "spin tensor and molecular quadrupole readout",
            "d = d1 + C*Q_d",
            "The spin tensor gives the preferred orientation in the candidate model. The measured D2 coupling also needs the magnitude Q_d, the molecular quadrupole response C, and the separate contribution d1.",
            parameters=("Q_d", "C", "d1"), engine="source audit",
            assumptions=("n/experiments/physics/ToE/src/suite/magnet.py supplies the prolate orientation. "
                         "The catalogue supplies the molecular readout equation.",),
        ),
    })
    common_assumptions = (
        "In this candidate the mass of a light constituent quark is one third of the proton mass. The common mass scale cancels in nuclear magnetons.",
        "Use the candidate's g = 2 quark loops, charge fractions, and spin-flavour weights.",
    )
    for particle, letter, rule, assumption in (
        ("deuteron", "D", "mu_D = mu_p + mu_n", "The nucleon spins are aligned and the orbital term is omitted."),
        ("triton", "t", "mu_t = mu_p", "The two neutron moments pair off."),
        ("helion", "h", "mu_h = mu_n", "The two proton moments pair off."),
    ):
        ident = f"particle.{particle}.magnetic_moment"
        resolved[ident] = _record(
            nuclear_directory + "magnetic_moments.n", "equal-share quark magnetic moments",
            rule + "; mu_p = (4*mu_u - mu_d)/3; mu_n = (4*mu_d - mu_u)/3",
            value=moments[letter], engine="canonical N",
            assumptions=(*common_assumptions, assumption),
        )

    for ident, entry in entries.items():
        if ident.startswith("atomic.ionization.") and ident not in resolved:
            z = entry["atomic_number"]
            resolved[ident] = _record(
                candidate_suite + "layers.py", "many-electron ionization",
                "E_ion = E(ion) - E(neutral)",
                f"The existing atomic equation only treats hydrogenic levels and a two-electron helium approximation. This row needs correlated ground-state energies for the neutral atom with {z} electrons and the ion with {z-1}, plus an energy scale.",
                assumptions=[f"The row identifies the neutral atom with nuclear charge Z = {z}."],
            )
    return {ident: [record] for ident, record in resolved.items() if ident in entries}
