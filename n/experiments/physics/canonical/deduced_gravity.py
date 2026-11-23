"""Parameter-free consequences of the retained gravity and moving-clock models."""

from pathlib import Path


CANONICAL = "n/experiments/physics/canonical/gravity"
SUITE = "n/experiments/physics/ToE/src/suite"
GRAVITY = "n/experiments/physics/ToE/src/numerics/gravity"
METRIC = "Exponential clock and optical-index model"
CLOCK = "Moving-clock model"
LOCK = "Locked-carrier model"
RADIATION = "Kink-radiation model"


def audit(backend, entries):
    sp = backend.sympy
    directory = Path(__file__).resolve().parent / "gravity"
    needed = {"gravity", "relativity", "mechanics"}
    rows = {}

    def record(ident, source, model, formula, value=None, reason=None, *, parameters=(),
               assumptions=(), engine="symbolic algebra"):
        if ident in entries:
            rows.setdefault(ident, []).append({
                "source": source, "model": model, "formula": formula, "value": value,
                "reason": reason, "parameters": list(parameters), "assumptions": list(assumptions),
                "engine": engine,
            })

    def scope(file, number=1):
        return backend.compile(directory / f"{file}.n")["scopes"][number - 1]

    def solve(file, number, target, inputs=(), positive=()):
        assumptions = {name: {"positive": True} for name in positive}
        result = backend.mathematics.solve_scope(scope(file, number), inputs=inputs,
                                                 assumptions=assumptions)
        if (result.status != "solved" or len(result.solutions) != 1
                or result.conditions != ((),) or any(e != 0 for e in result.residuals[0])):
            raise ValueError(f"{file}.n scope {number} did not give a verified formula for {target}")
        return result.solutions[0][target]

    def solve_real_product(model, names, *aliases):
        equations = []
        for equation in model.equations:
            for alias in aliases:
                equation = equation.xreplace(alias)
            if equation.has(sp.log):
                # The canonical reading uses positive bases and real logs.
                # exp is injective on these real equality expressions.
                equation = sp.simplify(sp.exp(equation) - 1)
            equations.append(equation)
        variables = [model.symbols[key] for key in names]
        assignment, = sp.solve(equations, variables, dict=True)
        if any(sp.simplify(eq.subs(assignment)) != 0 for eq in equations):
            raise ValueError("symbolic product solution leaves a residual")
        return assignment

    def solve_in_source_order(file, number, names):
        model = backend.mathematics.translate_scope(scope(file, number))
        assignment = {}
        for equation, name in zip(model.equations, names, strict=True):
            equation = equation.xreplace(assignment)
            if equation.has(sp.log):
                equation = sp.simplify(sp.exp(equation) - 1)
            symbol = model.symbols[name]
            value, = sp.solve(equation, symbol, check=False)
            assignment[symbol] = sp.simplify(value)
        if any(sp.simplify(sp.exp(eq.xreplace(assignment)) - 1) != 0 for eq in model.equations):
            raise ValueError(f"{file}.n scope {number} leaves a symbolic residual")
        return assignment[symbol]

    # In the Doppler scope, u and v are the normalized loop and drift speeds.
    # Taking a quotient of squared speeds avoids a branch choice for any
    # velocity. Positive frequency factors determine the last square root.
    doppler = backend.mathematics.translate_scope(scope("ives_stilwell"))
    V, U, v, u, p, a, q, s, d = (doppler.symbols[key] for key in "VUvupaqsd")
    _, _, norm, backward, forward, product, root, deviation = doppler.equations
    loop_sq, = sp.solve(norm.xreplace({sp.log(V): v, sp.log(U): u}), u**2)
    backward, = sp.solve(backward, p)
    forward, = sp.solve(forward, a)
    factors = {p: backward, a: forward}
    product, = sp.solve(sp.exp(product) - 1, q)
    ratio = sp.cancel(product.subs(u**2, loop_sq).subs(factors))
    square_root, = sp.solve((sp.exp(root) - 1).subs(q, ratio), s)
    epsilon, = sp.solve(deviation.subs(s, square_root), d)
    record("relativity.ives_stilwell.botermann2014", f"{CANONICAL}/ives_stilwell.n", CLOCK,
           "u² = 1 − v², p = 1 − v, a = 1 + v, ε = √(u²/(pa)) − 1", epsilon,
           assumptions=("Stored-ion transitions follow the moving-loop clock and longitudinal Doppler reading.",
                        "The ion speed is subluminal and frequency factors are positive."),
           engine="canonical N")
    storage = backend.mathematics.translate_scope(scope("muon_storage_lifetime"))
    mV, mU, mv, mu, lifetime = (storage.symbols[key] for key in ("V", "U", "v", "u", "m"))
    moving = solve_real_product(storage, ("g", "l", "m"),
                                {sp.log(mV): mv, sp.log(mU): mu}, {mv**2: 1 - mu**2})
    storage_lifetime = moving[lifetime].subs(mu, sp.sqrt(1 - mv**2))
    for sign in ("plus", "minus"):
        record(f"relativity.muon_{sign}_storage_lifetime.bailey1977",
               f"{CANONICAL}/muon_storage_lifetime.n", CLOCK,
               f"τ_lab = {storage_lifetime}, with rest lifetime r, normalized speed v, and unit conversion k.",
               reason="The absolute lifetime needs the rest-frame decay lifetime and the storage-ring boost.",
               parameters=("muon rest lifetime", "v/c"), engine="canonical N")

    same_speed = solve("locked_carrier", 1, "f", positive=("g", "l"))
    record("gravity.gw170817.absolute_speed_difference", f"{CANONICAL}/locked_carrier.n", LOCK,
           "Both carriers have zero internal motion and share the propagation bound c. Compute |v_GW/v_EM − 1|.",
           same_speed, assumptions=("The propagating part of gravity and light are both locked carriers.",),
           engine="canonical N")
    massless = solve("locked_carrier", 2, "m", ("h", "f"), positive=("v",))
    for ident, carrier in (("gravity.gwtc3.graviton_mass_bound_2025", "gravitational wave"),
                           ("particle.photon.mass", "light")):
        record(ident, f"{CANONICAL}/locked_carrier.n", LOCK,
               "With zero internal motion, pc = E. Then m²c⁴ = E² − p²c².", massless,
               assumptions=(f"The {carrier} is a locked carrier and obeys the stated energy–momentum relation.",),
               engine="canonical N")

    # The retained clock rate is exp(-u), where u = GM/(rc²), and
    # the optical index is exp(2u). In static isotropic coordinates,
    # optical_index = sqrt(spatial_coefficient / lapse_squared).
    u = sp.Symbol("u", real=True)
    lapse = sp.exp(-u)
    lapse_squared = lapse**2
    optical_index = sp.exp(2*u)
    spatial_coefficient = sp.simplify(lapse_squared * optical_index**2)
    gamma = sp.diff(spatial_coefficient, u).subs(u, 0) / 2
    beta = sp.diff(lapse_squared, u, 2).subs(u, 0) / 4
    metric = f"{SUITE}/strongfield.py"
    metric_assumption = ("Use the retained static, isotropic clock/optical metric in its weak-field expansion.",)
    for ident in ("gravity.cassini.gamma_minus_one", "gravity.vlba.gamma_minus_one_2009"):
        record(ident, metric, METRIC,
               "g_ij = n² exp(−2u) δ_ij = exp(2u) δ_ij. Match its linear coefficient to 2γ.", gamma - 1,
               assumptions=metric_assumption)
    record("gravity.mercury.beta_minus_one_2018", metric, METRIC,
           "−g_tt = exp(−2u). Match its quadratic coefficient to 2β.", beta - 1,
           assumptions=metric_assumption)
    record("gravity.s2.schwarzschild_precession", metric, METRIC,
           "At first post-Newtonian order the normalized periapsis advance is f_SP = (2 + 2γ − β)/3.",
           (2 + 2*gamma - beta)/3,
           assumptions=(*metric_assumption, "S2 is treated as a test body for the leading monopole advance."))
    radius = sp.Symbol("r", positive=True)
    optical_radius = radius * optical_index.subs(u, 1/radius)
    minimizing_radius, = sp.solve(sp.diff(optical_radius, radius), radius)
    shadow = solve("shadow", 1, "d", {"a": minimizing_radius}, positive=("s",))
    record("gravity.eht.sgra_shadow_deviation_vlti_2022", f"{CANONICAL}/shadow.n", METRIC,
           "For r in GM/c² units, min(r exp(2/r)) is at r = 2. "
           "The deviation is 2e/(3√3) − 1.", shadow,
           assumptions=("Use the retained exponential continuation in the strong field.",
                        "The optical capture curve defines the ideal shadow."),
           engine="canonical N + symbolic minimization")

    # The retained rho + trace(stress) sourcing law gives the same
    # total weight/energy for both bodies when integrated stress vanishes.
    held = backend.mathematics.translate_scope(scope("held_loop"))
    E_base, energy_symbol, weight_ratio_symbol = (held.symbols[key] for key in ("X", "x", "k"))
    held_solution = solve_real_product(held, ("t", "A", "x", "T", "h", "m", "n", "w", "k"),
                                       {sp.log(E_base): energy_symbol})
    weight_ratio = held_solution[weight_ratio_symbol]
    energy_ti, energy_pt, c, external_field = sp.symbols("E_Ti E_Pt c g", positive=True)
    stress = sp.Symbol("integrated_stress")
    accelerations = [sp.cancel(((energy + stress)/c**2) * external_field/(energy/c**2))
                     .subs(stress, (weight_ratio - 1)*energy) for energy in (energy_ti, energy_pt)]
    ti, pt = accelerations
    eta = sp.cancel(2*(ti-pt)/(ti+pt))
    record("gravity.microscope.eta_ti_pt", f"{CANONICAL}/held_loop.n", "Held-stress weight model",
           "Integrate ρ + trace(stress). For stationary held bodies the integrated stresses vanish, "
           "leaving m_grav = E/c² = m_inertial and η = 2(a_Ti − a_Pt)/(a_Ti + a_Pt).", eta,
           assumptions=("The retained pull couples to internal pressure and binding tension through the same stress trace.",
                        "The source's stationary stress cancellation applies to both bodies in the same external field."),
           engine="canonical N + symbolic algebra")

    delay_ratio = solve("held_loop", 4, "R", {"p": None, "c": None, "k": weight_ratio})
    record("gravity.double_pulsar.time_dilation_ratio", f"{CANONICAL}/held_loop.n",
           "Held-stress weight and moving-clock model",
           "The leading clock-rate perturbation is Φ/c² − v²/(2c²). "
           "Its orbit-dependent terms match the reference timing terms at that order.", delay_ratio,
           assumptions=("Use the retained held-stress weighting and clock rate.",
                        "Compare both timing laws on the same leading Keplerian orbit."),
           engine="canonical N")
    record("gravity.double_pulsar.shapiro_shape_ratio", f"{GRAVITY}/tests1to6.py", "Relative-motion pull",
           "The retained static-source light travel delay determines a propagation coefficient.",
           reason="The coefficient does not supply the binary timing function relating the Shapiro shape to masses and inclination.",
           parameters=("binary timing map", "leading binary orbit and inclination relation"))

    dipole = solve("no_dipole", 1, "x")
    record("gravity.gwtc3.inspiral_minus1pn_deviation_2025", f"{CANONICAL}/no_dipole.n", RADIATION,
           "Reciprocal forces give m₁a₁ + m₂a₂ = 0. Dipole power is proportional to its square.", dipole,
           assumptions=("The kink's dipole is the same universally weighted mass dipole as in the retained law.",),
           engine="canonical N")
    power = solve("quadrupole", 1, "m", ("p",))
    reference_power = solve("quadrupole", 2, "n")
    power_ratio = sp.cancel(power / reference_power)
    decay_scale = solve_in_source_order("orbit_decay", 4, ("t", "h", "i", "n", "X"))
    decay_ratio_template = solve_in_source_order("orbit_decay", 5, ("Y", "Z", "P", "Q", "A", "R"))
    radiation_gap = ("The retained quadrupole calculation needs the amplitude at orbital frequency. "
                     "A static gain of two leaves that frequency response undetermined.")
    radiation_parameter = ("finite-frequency radiative amplitude A(ω)",)
    for ident in ("gravity.hulse_taylor.orbital_decay_ratio", "gravity.double_pulsar.orbital_decay_ratio"):
        record(ident, f"{CANONICAL}/orbit_decay.n", RADIATION,
               f"Both period derivatives have common factor −({decay_scale}). Their coefficient ratio "
               f"{decay_ratio_template} becomes {power_ratio} when p is the finite-frequency amplitude.",
               reason=radiation_gap, parameters=radiation_parameter,
               assumptions=("Compare leading-order decays for the same binary orbit parameters.",),
               engine="canonical N")
    record("gravity.gwtc3.inspiral_0pn_deviation_2025", f"{CANONICAL}/quadrupole.n", RADIATION,
           f"P/P_GR = {power_ratio}, where p is the radiative amplitude at orbital frequency.",
           reason=(f"{radiation_gap} This equation gives radiated power. The catalogue measures "
                   "a waveform phase coefficient, which requires the binding energy and frequency evolution."),
           parameters=(*radiation_parameter, "binding energy versus orbital frequency"),
           engine="canonical N")

    scale = solve("fixed_count", 2, "g", ("C", "H", "m", "n"))
    fractional_change = solve("fixed_count", 2, "r", ("C", "H", "m", "n"))
    record("gravity.llr.dotG_over_G_2021", f"{CANONICAL}/fixed_count.n", "Fixed-count gravity model",
           f"G(t) = {scale} and [G(t₂) − G(t₁)]/G(t₁) = 0 for any two times.",
           fractional_change, assumptions=("The hierarchy count and the other quantities that normalize G "
                                           "are time independent as in the retained model.",),
           engine="canonical N")
    record("gravity.newton_constant", f"{CANONICAL}/fixed_count.n", "Fixed-count gravity model",
           "G = ℏc/(N m_p²)",
           reason="The count supplies a dimensionless relation. Its absolute value requires a derived physical scale and proton mass.",
           parameters=("ℏc in the chosen units", "proton mass"), engine="canonical N")

    geodetic = backend.mathematics.translate_scope(scope("geodetic_closed_form"))
    drift = solve_real_product(geodetic, ("t", "M", "w", "m", "n"))[geodetic.symbols["n"]]
    record("gravity.gpb.geodetic", f"{CANONICAL}/geodetic_closed_form.n", "Orbital precession model",
           f"{drift}, with V and R giving the orbit, k and y the unit conversion, "
           "P the angle normalization, and a the strength of the retained velocity term.",
           reason="The absolute drift needs the Earth's gravitational scale, the orbit and the gyroscope projection.",
           parameters=("GM of Earth", "orbital radius and speed", "guide-star projection"), engine="canonical N")
    record("gravity.gpb.frame_dragging", f"{GRAVITY}/test7_spin_coupling.py", "Moving-source spin coupling",
           "The script integrates the orbit-normal component of the acceleration to obtain the orbital node drift.",
           reason="Gravity Probe B measures gyroscope spin drift relative to a guide star. "
                  "The source calculates orbital plane drift. The gyroscope spin transport and its projection are missing.",
           parameters=("gyroscope spin transport", "Earth angular momentum", "orbital geometry", "guide-star projection"),
           engine="source audit")
    record("gravity.double_pulsar.spin_precession", f"{SUITE}/double_pulsar.py",
           "Binary spin-orbit precession model",
           "The simulation tracks the ring angle and divides its drift by (3/2) G m_A V/(c² R²).",
           reason="The simulation returns a ratio for a prescribed circular orbit. A drift in degrees "
                  "per year for the observed eccentric binary requires its masses and orbit.",
           parameters=("binary masses", "orbital period", "eccentricity"), engine="source audit")

    yukawa_alpha = solve("yukawa", 1, "a", ("l",), positive=("l",))
    record("mechanics.yukawa_alpha_1mm.hoyle2004", f"{CANONICAL}/yukawa.n",
           "Static inverse-square pull",
           "At r = λ, the Yukawa force correction is (2/e)α. The static inverse-square equation makes it zero.",
           yukawa_alpha, assumptions=("The retained static pull is purely inverse-square in this regime.",),
           engine="canonical N")
    record("mechanics.yukawa_range_alpha1.eotwash2020", f"{CANONICAL}/yukawa.n",
           "Static inverse-square pull",
           "The pull has α = 0, so its correction is zero for every λ.",
           reason="The suite row prescribes |α| = 1. A model with α = 0 supplies no range for that branch.")

    uncovered = {ident for ident, entry in entries.items() if entry["area"] in needed} - rows.keys()
    if uncovered:
        raise ValueError(f"gravity catalogue rows lack an audit: {sorted(uncovered)}")
    return rows
