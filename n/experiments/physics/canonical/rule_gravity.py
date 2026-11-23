"""Read the gravity and moving-clock observations from the documented spin-force candidate."""

import deduced_gravity


FORCE = "n/experiments/physics/ToE/src/MODEL.md"
CLOCK = "n/experiments/physics/ToE/src/force/README.md"
AREAS = {"gravity", "mechanics", "relativity"}


def _radiation_harmonics(sp):
    """Test finite-frequency propagation, lock response, and the circular quadrupole."""
    frequency, relaxation, travel_time = sp.symbols("omega relaxation travel_time", positive=True)
    # The detected kink at distance R reads the retarded time t − R/c.
    propagation = sp.exp(-sp.I * frequency * travel_time)
    if sp.simplify(propagation * sp.conjugate(propagation)) != 1:
        raise ValueError("The retarded propagation phase changed the harmonic power.")

    # A phase modulation psi of the driving spin changes its detuning by
    # dpsi/dt. Linearize the source's Adler phase equation about a stable
    # lock (strictly |D|<2K). The receiving spin's phase shift is psi−dphi.
    dphi, drive = sp.symbols("dphi drive")
    response, = sp.solve((sp.I*frequency + relaxation)*dphi - sp.I*frequency*drive, dphi)
    carrier_transfer = sp.cancel((drive - response)/drive)
    power_transfer = sp.simplify(carrier_transfer*sp.conjugate(carrier_transfer))
    if (sp.limit(power_transfer, frequency, 0) != 1
            or sp.simplify(sp.diff(power_transfer, relaxation)
                           - 2*relaxation*frequency**2/(relaxation**2+frequency**2)**2) != 0):
        raise ValueError("The static and finite-frequency stable-lock responses did not separate.")

    # A circular orbit radiates at 2*Omega. Its normalized STF quadrupole
    # is n_i n_j − delta_ij/3. The LL quadrupole used by radiation.py is
    # three times this tensor; that factor cancels in the normalized ratio.
    phase = sp.Symbol("orbital_phase", real=True)
    direction = sp.Matrix([sp.cos(phase), sp.sin(phase), 0])
    quadrupole = direction*direction.T - sp.eye(3)/3
    quadrupole_rate = quadrupole.diff(phase, 3)
    circular_power = sp.trigsimp(sum(element**2 for element in quadrupole_rate))
    harmonic_residual = (quadrupole_rate.diff(phase, 2) + 4*quadrupole_rate).applyfunc(sp.trigsimp)
    if circular_power != 32 or harmonic_residual != sp.zeros(3):
        raise ValueError("Circular quadrupole power did not agree with its single harmonic.")
    return {
        "source": "n/experiments/physics/ToE/src/suite/radiation.py",
        "lock_source": "n/experiments/physics/ToE/src/force/Force.lean",
        "propagation": "The retarded phase exp(−i omega R/c) preserves power at each frequency.",
        "circular_quadrupole": "The circular STF tensor has only the 2Ω radiative harmonic. "
                               "Its third-derivative squared sum is 32 μ² a⁴ Ω⁶.",
        "stable_lock_phase_response": str(carrier_transfer),
        "stable_lock_power_response": str(power_transfer),
        "relaxation": "2K cos(phi_0) = sqrt(4K²−D²) at a stable locked phase.",
        "frequency_result": "Every stable lock in this perturbation follows a static drive with gain one. "
                            "The squared gain at each positive frequency increases with the relaxation rate.",
        "interpretation": "This is the response to a driven spin phase. An equation connecting orbital "
                          "quadrupole motion to the amplitude of emitted locked carriers is still needed.",
    }


def audit(backend, entries):
    sp = backend.sympy
    owned = {ident: entry for ident, entry in entries.items() if entry["area"] in AREAS}
    historical = deduced_gravity.audit(backend, owned)
    rows = {ident: [] for ident in owned}

    def reuse(ident, basis, interpretation):
        if ident in owned:
            record, = historical[ident]
            rows[ident].append({**record, "basis": basis, "interpretation": interpretation})

    def attempt(ident, source, formula, reason, *, value=None, basis="candidate",
                assumptions=(), engine="algebraic readout"):
        if ident in owned:
            rows[ident].append({
                "model": "Spin-force candidate", "source": source, "basis": basis,
                "formula": formula, "value": value, "reason": reason,
                "assumptions": list(assumptions), "engine": engine,
            })

    # F1 conserves the speed and F2a gives a circular clock: a constant
    # drift must be perpendicular to the velocity plane of the circle.
    # The two opposite wavefront encounter rates are (1 ± v/c) times the
    # laboratory wave frequency. The Bend scope evaluates their product.
    reuse("relativity.ives_stilwell.botermann2014", "candidate",
          "F1 and F2a give u²/c² = 1 − v²/c². The optical clock cancels the two "
          "longitudinal wavefront factors in the stored-ion frequency product. "
          "This uses the moving-clock reading documented in force/README.md.")
    for charge in ("minus", "plus"):
        ident = f"relativity.muon_{charge}_storage_lifetime.bailey1977"
        reuse(ident, "candidate",
              "The circular clock fixes the dimensionless laboratory/rest lifetime ratio. "
              "The experiment asks for the absolute lifetime in microseconds.")
        if ident in owned:
            rows[ident][-1]["cross_row_relation"] = (
                "In common time units, tau_lab(±) sqrt(1 − beta_±²) = tau_rest(±). "
                "Equal rest lifetimes would equate both corrected ring lifetimes with particle.muon.lifetime. "
                "The moving-clock law fixes the boost factor; it supplies no absolute weak-decay rate.")

    # The candidate explicitly assigns light AND gravitational radiation
    # to propagating locked spins. The force integral itself is instantaneous.
    reuse("gravity.gw170817.absolute_speed_difference", "candidate",
          "MODEL.md §3 assigns both signals to the same locked-carrier speed. "
          "The common speed cancels, independently of the emission lag.")
    # GWTC's row is the *propagation fit parameter*, not an elementary mass
    # obtained by summing constituents. The modified-dispersion template
    # has no frequency-dependent delay when the carrier speed is c at all E.
    mass_sq = sp.Symbol("m_g_squared", nonnegative=True)
    energy, c = sp.symbols("E c", positive=True)
    template = 1 - mass_sq * c**4 / energy**2
    massless, = sp.solve(template - 1, mass_sq)
    ident = "gravity.gwtc3.graviton_mass_bound_2025"
    attempt(ident, FORCE, "v_group²/c² = 1 − m_g² c⁴/E²; v_group = c for each locked carrier.",
            None, value=sp.sqrt(massless), engine="symbolic algebra",
            assumptions=("Compare the candidate's common vacuum propagation speed with "
                         "the catalogue's massive-dispersion template.",))

    # The radial inverse-square weight does not by itself determine the
    # aggregate projection between a particular pair of extended test bodies.
    for ident in ("mechanics.yukawa_alpha_1mm.hoyle2004", "mechanics.yukawa_range_alpha1.eotwash2020"):
        attempt(ident, FORCE,
                "F_Y/F_N − 1 = α (1 + r/λ) exp(−r/λ) for point sources, integrated over the test masses.",
                ("The 1/r² weighting fixes the radial kernel. The torsion readout needs the distance "
                 "dependence of the projected torque from the two extended mass distributions."
                 if ident.endswith("hoyle2004") else
                 "An exclusion range at fixed |α|=1 requires a nonzero Yukawa component at that "
                 "strength. The spin sum supplies no such range in the apparatus."))
        reuse(ident, "conditional", "For a prescribed purely Newtonian static force throughout the apparatus.")

    # The sphere average in MODEL.md is approximate. Neither an exact SI
    # Newton constant nor its time derivative follows from this average.
    attempt("gravity.newton_constant", "n/experiments/physics/ToE/src/suite/force_integral.py",
            "c² ≈ 2π G ρ R_reach² for the source's uniform-sphere estimate.",
            "This is a test of a mean-density estimate. It requires the density and reach "
            "in calibrated units and the conversion from the full inward projection to laboratory G.")
    attempt("gravity.llr.dotG_over_G_2021", FORCE,
            "For the local inverse-square component, G_eff(t) = r² F_radial(t)/(M_source M_test).",
            "The integral fixes the geometric 1/r² factor; the lunar ranging row also needs the "
            "time derivative of its local coefficient and the mass calibration.")
    reuse("gravity.llr.dotG_over_G_2021", "conditional",
          "The fixed hierarchy count 2^127 + 136 in fixed_count.n is time-independent, so dotG/G = 0.")

    # Use derivatives of the static response to say precisely what gravity
    # tests need. These are observational parametrizations, not extra forces.
    u = sp.Symbol("u", real=True)  # positive Newton potential in units of c²
    clock_linear, clock_quadratic, index_linear = sp.symbols("clock_linear clock_quadratic index_linear")
    clock_rate = 1 + clock_linear*u + clock_quadratic*u**2
    light_index = 1 + index_linear*u
    gamma = sp.diff((clock_rate*light_index)**2, u).subs(u, 0) / 2
    beta = sp.diff(clock_rate**2, u, 2).subs(u, 0) / 4
    weak_field = "Expand the measured clock rate and optical index in u=GM/(r c²), with PPN normalization."
    for ident in ("gravity.cassini.gamma_minus_one", "gravity.vlba.gamma_minus_one_2009",
                  "gravity.mercury.beta_minus_one_2018", "gravity.s2.schwarzschild_precession"):
        expression = (beta - 1 if "mercury" in ident else (2 + 2*gamma - beta)/3
                      if "precession" in ident else gamma - 1)
        attempt(ident, FORCE, str(expression),
                "The integral has yet to supply the indicated derivatives of the static clock "
                "and optical responses to the gravitating source.", assumptions=(weak_field,))
        reuse(ident, "conditional", "The retained exponential clock and optical-index laws fix these derivatives.")

    # A separate documented gravity reading in THEORY.md §2a gives
    # a_radial = -(GM/r²)(1 + A v²/c² + B v_radial²/c²). Integrate this
    # law to first order about a static source before choosing A or B.
    A, B, eccentricity, anomaly = sp.symbols("A B eccentricity true_anomaly", real=True)
    # Gauss's apsidal integral. Speeds are in units of sqrt(GM/p),
    # where p is the semilatus rectum of the unperturbed ellipse.
    speed_sq = 1 + eccentricity**2 + 2*eccentricity*sp.cos(anomaly)
    radial_sq = eccentricity**2 * sp.sin(anomaly)**2
    apsidal = sp.integrate((A*speed_sq + B*radial_sq)*sp.cos(anomaly),
                           (anomaly, 0, 2*sp.pi)) / (6*sp.pi*eccentricity)
    # For a photon, t=x/r along the straight path. The transverse
    # impulse is proportional to the integral on -1 < t < 1.
    t = sp.Symbol("ray_direction_cosine", real=True)
    bending_gamma = sp.integrate(1 + A + B*t**2, (t, -1, 1))/2 - 1
    # The asymptotic 1/r part of the longitudinal speed perturbation sets
    # the logarithmic light-time coefficient. Check its full derivative.
    x, b = sp.symbols("x b", positive=True)
    radius = sp.sqrt(x*x + b*b)
    speed_perturbation = (1+A+B)/radius - B*b*b/(3*radius**3)
    if sp.simplify(sp.diff(speed_perturbation, x) + x/radius**3*(1+A+B*x*x/radius**2)) != 0:
        raise ValueError("Longitudinal ray integration did not recover the radial force.")
    delay_gamma = -sp.limit(x*speed_perturbation, x, sp.oo) - 1
    if sp.simplify((delay_gamma-1) + 3*(bending_gamma-1) - 6*(apsidal-1)) != 0:
        raise ValueError("The shared radial-pull observable relation did not close.")
    settings = {A: 3, B: -6}
    for ident, result in (
        ("gravity.cassini.gamma_minus_one", delay_gamma-1),
        ("gravity.vlba.gamma_minus_one_2009", bending_gamma-1),
        ("gravity.s2.schwarzschild_precession", apsidal),
    ):
        attempt(ident, "n/experiments/physics/ToE/src/THEORY.md", str(result),
                None, basis="conditional", value=result.subs(settings), engine="symbolic integration",
                assumptions=("Use the documented radial gravity speed factor A=3, B=−6 for these "
                             "static-source, test-body or ray observables at leading post-Newtonian order.",))
        if ident in owned:
            rows[ident][-1]["cross_row_relation"] = (
                "(gamma_Cassini − 1) + 3 (gamma_VLBA − 1) = 6 (f_S2 − 1) "
                "for every A and B in the same radial speed-factor law.")
    ident = "gravity.eht.sgra_shadow_deviation_vlti_2022"
    attempt(ident, FORCE, "δ = min[r n(r)]/(3√3 GM/c²) − 1, for an isotropic optical readout.",
            "The capture calculation needs the optical index near the central object, beyond its weak-field slope.")
    reuse(ident, "conditional", "The exponential optical continuation fixes the capture radius in this model.")

    ident = "gravity.microscope.eta_ti_pt"
    attempt(ident, FORCE, "η = 2 (a_Ti − a_Pt)/(a_Ti + a_Pt).",
            "The common mass unit cancels between bare constituents. The acceleration ratio "
            "of these bound bodies needs their internal stresses and the difference in their projected forces.")
    reuse(ident, "conditional", "The integrated-stress sourcing assumption fixes both bodies' acceleration per unit inertia.")
    ident = "gravity.double_pulsar.time_dilation_ratio"
    attempt(ident, CLOCK, "dτ/dt = 1 − v²/(2c²) + the gravitational clock shift at leading order.",
            "The moving clock fixes the kinematic term. The Einstein-delay ratio also needs the "
            "companion's gravitational contribution to that clock along the orbit.")
    reuse(ident, "conditional", "The held-stress clock-shift premise supplies the gravitational term.")

    # Reciprocity fixes equal source and receiver amplitudes. Its static
    # value at twice the elementary amplitude does not fix the orbital-frequency value.
    radiation = _radiation_harmonics(sp)
    for ident in ("gravity.hulse_taylor.orbital_decay_ratio", "gravity.double_pulsar.orbital_decay_ratio"):
        reuse(ident, "candidate", "The leading quadrupole readout retains the finite-frequency amplitude symbolically.")
        if ident in owned:
            rows[ident][0].update(
                formula="At shared leading orbital binding, Pdot/Pdot_GR = "
                        "sum_n W_n |A(nΩ)|² / (4 sum_n W_n), with W_n=(nΩ)^6 sum_ij |Q_ij,n|².",
                reason="An eccentric binary samples the emission response over its orbital harmonics. "
                       "The retarded propagation phase drops out. Static response and reciprocity do not "
                       "evaluate the source response A(nΩ); the stable-lock phase calculation exhibits "
                       "different finite-frequency gains with the same static gain.",
                parameters=["emission response at the radiative harmonics", "orbital binding-energy relation"],
                harmonic_calculation=radiation,
            )
            amplitude = sp.Symbol("p", real=True)
            ratio = sp.Rational(1, 180)*amplitude**2 / sp.Rational(1, 45)
            attempt(ident, "n/experiments/physics/canonical/gravity/quadrupole.n",
                    f"Frequency-independent gain p cancels the common harmonic sum, leaving {ratio}.",
                    None, value=ratio.subs(amplitude, 2), basis="conditional", engine="symbolic algebra",
                    assumptions=("The static locked-spin amplitude gain of two persists at every radiative harmonic "
                                 "and the leading orbital-energy relation is shared (force/README.md).",))
    ident = "gravity.gwtc3.inspiral_0pn_deviation_2025"
    reuse(ident, "candidate",
          "Radiated power alone cannot fix waveform phase; energy balance also needs dE_orbit/df.")
    # The leading phase coefficient scales as dt/df when the frequency
    # dependence has the same shape. dE/df = -P dt/df by energy balance.
    amplitude, binding_ratio = sp.symbols("A binding_derivative_ratio", positive=True)
    phase_deviation = sp.cancel(binding_ratio / (amplitude**2/4) - 1)
    attempt(ident, "n/experiments/physics/canonical/gravity/quadrupole.n",
            f"At leading order δφ_0 = {phase_deviation} from df/dt = −P/(dE/df).",
            None, value=phase_deviation.subs({amplitude: 2, binding_ratio: 1}),
            basis="conditional", engine="symbolic algebra",
            assumptions=("The leading circular binding-energy derivative equals the reference for the same chirp mass.",
                         "The emitted quadrupole amplitude tends continuously to the static gain of two "
                         "in the low-frequency inspiral limit and propagation adds no 0PN phase term."))
    if ident in owned:
        rows[ident][0]["harmonic_calculation"] = radiation
    ident = "gravity.gwtc3.inspiral_minus1pn_deviation_2025"
    attempt(ident, CLOCK, "Momentum reciprocity gives Σ m_i a_i = 0; the radiating dipole would be Σ q_rad,i x_i.",
            "The momentum cancellation reaches the measured phase term only if the radiating dipole "
            "weights the two compact bodies in proportion to their inertias and no other −1PN term contributes.")
    reuse(ident, "conditional", "Universal mass-dipole radiation is the additional readout for the −1PN coefficient.")

    # Eliminate the binary mass scale AND measured timing settings in the
    # leading periastron/Einstein delay/Shapiro shape test. In units of c,
    # let w=(G_AB M n/c³)^(1/3), X=m_B/M, C multiply the normalized
    # periastron advance and h multiply the companion potential's clock
    # shift. The kinematic part of the Einstein delay supplies X².
    # These symbols represent the pending observables, not fitted inputs.
    ident = "gravity.double_pulsar.shapiro_shape_ratio"
    if ident in owned:
        C, H = sp.symbols("C H", positive=True)
        h = sp.Symbol("h", real=True)
        # k=3 C w²/(1-e²), n gamma_E/e=w² X(h+X).
        # H=3 n gamma_E/[e k(1-e²)] gives X(h+X)=C H.
        X = (sp.sqrt(h**2 + 4*C*H) - h) / 2
        if sp.simplify(X*(h+X) - C*H) != 0:
            raise ValueError("Mass-fraction elimination left an Einstein-delay residual.")
        X_gr = X.subs({h: 1, C: 1})
        shape_ratio = sp.sqrt(C)*X_gr/X  # x n and the common frequency scale cancel
        if sp.simplify(shape_ratio.subs(h, sp.sqrt(C))) != 1:
            raise ValueError("The normalized leading Shapiro shape did not cancel.")
        attempt(ident, "n/experiments/physics/ToE/src/suite/clocks_pull.py",
                "Leading s/s_GR = sqrt(C) X_GR/X, X(h+X)=C H, X_GR(1+X_GR)=H, "
                "H=3 n gamma_E/[e k(1−e²)], k=dot(omega)/n.",
                "The projected semimajor axis and absolute binary mass scale cancel. The leading "
                "shape still depends on h/sqrt(C) and the observed timing combination H. The "
                "published row also uses a post-Newtonian mass-function correction and higher-order "
                "binary timing terms. The all-spin rule has no evaluated strong-field values for these.",
                engine="symbolic elimination",
                assumptions=("At leading order use a Kepler orbit, the geometric s=sin(i), and a "
                             "clock shift linear in the companion potential plus the moving-clock term.",))
        rows[ident][-1]["denominator_free_result"] = (
            "At leading order the ratio equals one for h=√C for any allowed binary masses and settings. "
            "This cancellation does not evaluate the published higher-order test.")
        rows[ident][-1]["measurement_definition"] = (
            "Kramer et al., Phys. Rev. X 11, 041050 (2021), Eqs. (19), (51), and (C6), "
            "https://doi.org/10.1103/PhysRevX.11.041050")
        leading_shapiro = sp.simplify(shape_ratio.subs({C: 1, h: 1}))
        if leading_shapiro != 1:
            raise ValueError("Leading 1PN Double Pulsar Shapiro shape ratio did not equal 1.")
        attempt(ident, "n/experiments/physics/ToE/src/THEORY.md",
                "s/s_GR = sqrt(C) X_GR/X at C = 1 (first-order pull/metric) and h = 1 (held-loop clock shift)",
                None, value=leading_shapiro, basis="conditional", engine="symbolic elimination",
                assumptions=(
                    "Use the leading 1PN periastron advance C = 1 from THEORY.md §2a / strongfield.py and gravitational clock shift h = 1 from held_loop.n.",
                    "Compare at leading post-Newtonian Kepler order, omitting higher-order strong-field timing corrections.",
                ))
    for ident in ("gravity.double_pulsar.spin_precession", "gravity.gpb.frame_dragging", "gravity.gpb.geodetic"):
        reuse(ident, "candidate", "This audit carries the source calculation to its outstanding physical readout.")
    ident = "gravity.gpb.frame_dragging"
    if ident in owned:
        # L_ij = d a_i / d v_j in the part of the external acceleration odd
        # under Earth-spin reversal (test7_spin_coupling.py). A stationary
        # rotor has integral r_i v_j dm = epsilon_ijk S_k/2 since its second
        # mass moment is constant. Compute the torque of L v on the rotor.
        L = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"L_{i}{j}"))
        spin = sp.Matrix(sp.symbols("S_x S_y S_z"))
        moment = sp.Matrix(3, 3, lambda i, j: sum(sp.LeviCivita(i, j, k)*spin[k] for k in range(3))/2)
        torque = sp.Matrix([sum(sp.LeviCivita(i, j, k)*L[k, a]*moment[j, a]
                                for j in range(3) for k in range(3) for a in range(3)) for i in range(3)])
        if (torque - (sp.trace(L)*sp.eye(3)-L.T)*spin/2).applyfunc(sp.expand) != sp.zeros(3, 1):
            raise ValueError("The velocity-dependent gyro torque failed the spin projection.")
        rows[ident][0].update(
            formula="For a stationary rotor, the locally velocity-linear source term a=L v gives "
                    "dS/dt = (Tr(L) I − Lᵀ) S/2. Its axis drift is −(I − s sᵀ) Lᵀ s/2, s=S/|S|.",
            reason="The factor of one half converts the source acceleration term into a gyroscope torque. "
                   "The west–east readout still needs L along the satellite orbit, the guide-star projection "
                   "and any additional tidal or transport torques. The published source run evaluates orbital node drift.",
            parameters=["rotating Earth's source field", "orbit", "guide-star projection", "other transport torques"],
            engine="symbolic velocity-moment contraction",
        )
    ident = "gravity.gpb.geodetic"
    if ident in owned:
        velocity, omega_orbit, light_speed, pull_coefficient = sp.symbols("V n_orbit c A", positive=True)
        radius = velocity/omega_orbit
        # In the closed-form N scope, the unprojected rate is A GM V/(2 c² R²);
        # the orbit fixes GM=R V². The astronomical mass parameter disappears.
        precession = sp.cancel(pull_coefficient*(radius*velocity**2)*velocity/(2*light_speed**2*radius**2))
        rows[ident][0].update(
            formula=f"Omega_geodetic = {precession} rad/s before axis projection and unit conversion.",
            parameters=["orbital rate", "orbital speed / c", "guide-star projection", "gravity speed factor A"],
            reason="The Kepler relation eliminates Earth's GM. The absolute guide-star drift still needs the "
                   "actual orbit rate, speed and projection. These are experiment settings.",
            cross_row_relation="In the same first-order radial reading, "
                               "Omega_geodetic/n_orbit = (3/2) (V/c)² f_S2. Both G and A cancel from the comparison.",
        )

    missing = [ident for ident, records in rows.items() if not records]
    if missing:
        raise ValueError(f"Gravity observations requiring an audit: {missing}")
    return rows
