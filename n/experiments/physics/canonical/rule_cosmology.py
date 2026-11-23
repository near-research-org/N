"""Cosmic and thermal observables for the all-spin projection."""

from deduced_cosmology import BACKGROUND, CANONICAL, STRUCTURE, SUITE, solve


FORCE = "n/experiments/physics/ToE/src/MODEL.md"


def audit(backend, entries):
    sp = backend.sympy
    owned = {key for key, entry in entries.items()
             if entry["area"] in ("thermodynamics", "cosmology")}
    rows = {}

    def add(ident, source, model, formula, reason, *, expression=None, basis="candidate",
            assumptions=(), **evidence):
        if ident not in owned:
            return
        parameters = sorted(map(str, expression.free_symbols)) if expression is not None else []
        rows.setdefault(ident, []).append({
            "source": source, "model": model, "formula": formula,
            "value": expression if expression is not None and not parameters else None,
            "parameters": parameters, "reason": reason, "basis": basis,
            "assumptions": list(assumptions), **evidence,
        })

    r, R, G, rho, c, age = sp.symbols("r R G rho c age", positive=True)
    # Full uniform sphere, including every shell inside reach. The vector
    # force cancels under reflection. The scalar potential adds instead.
    potential = sp.integrate(4*sp.pi*r**2 * G*rho/r, (r, 0, R))
    age_density = sp.simplify(potential.subs(R, c*age) / c**2)
    shell = sp.symbols("rho_b rho_dark rho_rad rho_vac", nonnegative=True)
    baryons, dark, radiation, vacuum = shell
    H = sp.sqrt(8*sp.pi*G*sum(shell)/3)
    scale, a = sp.symbols("scale a", positive=True)
    h_at_a = sp.sqrt(8*sp.pi*G*((baryons+dark)/a**3 + radiation/a**4 + vacuum)/3)
    scaled_density = {component: scale**2*component for component in shell}
    expansion_scale = sp.simplify(h_at_a.xreplace(scaled_density)/h_at_a)
    potential_scale = sp.simplify(age_density.xreplace({rho: scale**2*rho, age: age/scale})/age_density)
    transfer = sp.Symbol("density_transferred", real=True)
    repartition = sp.simplify(h_at_a.xreplace({baryons: baryons+transfer, dark: dark-transfer})-h_at_a)
    if (expansion_scale, potential_scale, repartition) != (scale, 1, 0):
        raise ValueError("Density, age and composition scalings disagree with the shell equations.")
    scale_evidence = {
        "H(a) at rescaled densities divided by original H(a)": str(expansion_scale),
        "Φ/c² after rho → scale² rho and age → age/scale divided by original": str(potential_scale),
        "cosmic time interval scaling": "dt = da/(a H(a)) scales as 1/scale",
        "scope": "For the homogeneous shell and potential at fixed G and c. An independently derived "
                 "cosmic age or absolute density would remove this freedom.",
    }
    for ident in ("cosmology.H0_planck", "cosmology.H0_shoes_2022"):
        add(ident, SUITE + "force_integral.py", "Uniform full-sphere potential",
            f"Φ = {potential}; Φ/c² for R=c·age is {age_density}.",
            "This constrains a density–age combination. It does not supply the present expansion rate or the age.",
            assumptions=["Homogeneous density within the candidate's reach R."],
            residual_inputs=sorted(map(str, age_density.free_symbols)))
        add(ident, BACKGROUND, "Flat zero-energy shell", f"H₀ = {H}",
            "Changing all present densities by a common factor changes the shell expansion rate.",
            basis="conditional", expression=H,
            assumptions=["Flat zero-energy shell with matter, radiation, and constant vacuum density."],
            joint_density_scaling=scale_evidence,
            survey_quantity=("The Planck row is inferred within its flat six-parameter cosmology."
                             if ident.endswith("planck") else
                             "The SH0ES row is a local distance-ladder estimate."),
            common_quantity="Both can be compared with the same background H₀ after mapping each "
                            "measurement to it. Equality of the two survey estimators is an additional assumption.")

    H100, H0, hbar = sp.symbols("H100 H0 hbar", positive=True)
    for ident, density in (("cosmology.omega_b_h2", baryons), ("cosmology.omega_c_h2", dark)):
        value = 8*sp.pi*G*density / (3*H100**2)
        add(ident, BACKGROUND, "Present population density", f"Ωh² = {value}",
            "Equal bare constituent masses leave the population density of this sector undetermined. "
            "H100 is the conventional 100 km/s/Mpc normalization.", expression=value,
            composition_check=f"H(a) change under baryon → baryon+δ, dark → dark−δ: {repartition}. "
                              "This holds at every a for nonnegative component densities.")
    value = 8*sp.pi*G*vacuum/(3*H0**2)
    for ident in ("cosmology.omega_lambda", "cosmology.lambda"):
        add(ident, FORCE, "Homogeneous celestial spin distribution",
            "For a mirror-symmetric sky the vector pulls of opposite volume elements sum to zero.",
            "Cancellation of net pull at a point leaves the relative acceleration of separated observers "
            "unresolved. The effective vacuum contribution is inferred from the expansion history.")
    add("cosmology.omega_lambda", BACKGROUND, "Effective vacuum density", f"ΩΛ = {value}",
        "The projection has not fixed the homogeneous vacuum contribution relative to the critical density.",
        expression=value, basis="conditional", assumptions=["Represent the homogeneous push by vacuum mass density."])
    value = (hbar*c)**2 * 8*sp.pi*G*vacuum/c**2
    add("cosmology.lambda", BACKGROUND, "Constant vacuum interpretation of the homogeneous push",
        f"Λ in eV² = {value} when ħ is expressed in eV·s and other units are consistent.",
        "The vacuum mass density would have to be obtained from the projected cosmological stress.",
        expression=value, basis="conditional", assumptions=["The push has the equation of state of a constant Λ."])

    # Join the physical shell densities behind these observables symbolically.
    # A constraint among multiple measured quantities is not a prediction
    # for any one of them with the other observed central values inserted.
    def physical_density(component):
        return 8*sp.pi*G*component/(3*H100**2)

    vacuum_fraction = vacuum/sum(shell)
    omega_shell = physical_density(baryons+dark+radiation)
    omega_residual = sp.simplify(omega_shell - (1-vacuum_fraction)*(H/H100)**2)
    lambda_residual = sp.simplify(value - 3*(hbar*H)**2*vacuum_fraction)
    if omega_residual != 0 or lambda_residual != 0:
        raise ValueError("Could not eliminate the independent densities from the shell readouts.")
    closure = {
        "flat_shell": "ω_b + ω_c + ω_r = (1−ΩΛ) (H₀/H100)²",
        "vacuum_energy": "Λ [eV²] = 3 (ħ H₀)² ΩΛ with H₀ in s⁻¹ and ħ in eV s",
        "omega_residual": str(omega_residual), "lambda_residual": str(lambda_residual),
        "scope": "All terms refer to the same homogeneous flat shell with the same four components.",
    }
    for ident in ("cosmology.H0_planck", "cosmology.H0_shoes_2022", "cosmology.omega_b_h2",
                  "cosmology.omega_c_h2", "cosmology.omega_lambda", "cosmology.lambda"):
        if ident in rows:
            rows[ident][-1]["linked_density_constraints"] = closure

    inverse_scale = ("Identify temperature with the photon ensemble's spin rate and assume it redshifts "
                     "as the inverse cosmic scale, as in MODEL.md §1.")
    beta_id = "cosmology.cmb_temperature_evolution_beta_2014"
    add(beta_id, FORCE, "Thermal response to the full spin distribution",
        "β = 1 − d ln T / d ln(1+z).",
        "The force on each spin needs an ensemble evolution to yield the derivative of the temperature.")
    if beta_id in owned:
        beta = solve(backend, "cmb_temperature_scaling.n", "b", {"u": None, "z": None},
                     {"u": {"positive": True}, "z": {"positive": True}})
        add(beta_id, CANONICAL + "cmb_temperature_scaling.n", "Inverse-scale thermal readout",
            f"T/T₀ = 1+z = (1+z)^(1−β) at z>0 gives β = {beta}.",
            None, expression=beta, basis="conditional", assumptions=[inverse_scale])

    temperature = sp.Symbol("T0", positive=True)
    add("cosmology.cmb_temperature", FORCE, "Photon spin population",
        "The temperature readout uses the photon population's mean spin rate (MODEL.md §1).",
        "The force integral needs the occupation of the photon's spin-rate modes today and a thermal readout in K.")
    add("cosmology.cmb_temperature", FORCE, "Temperature as mean photon spin rate",
        "T(z) = T₀(1+z), hence T(0) = T₀.",
        "The inverse-scale law leaves the present mean photon spin rate and its temperature unresolved.",
        expression=temperature, basis="conditional", assumptions=[inverse_scale])
    for ident, formula, reason in (
        ("cosmology.cmb_mu_abs_limit", "|μ| from the frequency dependence of the photon occupation.",
         "Redshifting the photon energies leaves the history of photon production, heating and thermalization unspecified."),
        ("cosmology.cmb_y_abs_limit", "|y| from the Compton energy exchange integrated along photon paths.",
         "The projection requires the electron pressure and scattering history to determine this spectral distortion."),
        ("cosmology.theta_mc_100", "θ_* = r_s(z_*)/D_M(z_*); the catalogue uses the CosmoMC angular proxy.",
         "The shell needs the sound speed and recombination history for the true angle. Its equation does not implement the measured proxy."),
        ("cosmology.tau", "τ = ∫ c nₑ(t) σ_T dt.",
         "The free-electron population through reionization and the scattering strength enter the optical depth."),
        ("cosmology.A_s", "A_s = P_curvature(k*) with k* fixed by the row.",
         "The spin force's homogeneous integral cancels vectorially. The curvature fluctuations at the pivot require the inhomogeneous spin state and its curvature response."),
        ("cosmology.n_s", "n_s − 1 = d ln P_curvature(k) / d ln k at k*.",
         "The scale dependence of the primordial curvature two-point function has not been obtained from the spin correlations."),
    ):
        add(ident, FORCE, "Cosmic radiation and perturbations", formula, reason)

    # Redshifting by the same factor in frequency and temperature preserves
    # the whole Planck spectral shape; it does not remove initial distortions.
    nu, thermal_energy, redshift_factor, h = sp.symbols("nu kT zp1 h", positive=True)
    occupation = 1/(sp.exp(h*nu/thermal_energy)-1)
    redshift_residual = sp.simplify(occupation.xreplace(
        {nu: nu/redshift_factor, thermal_energy: thermal_energy/redshift_factor}) - occupation)
    if redshift_residual != 0:
        raise ValueError("The equilibrium occupation does not redshift to the same spectral shape.")
    for ident in ("cosmology.cmb_mu_abs_limit", "cosmology.cmb_y_abs_limit"):
        if ident in rows:
            rows[ident][-1]["collisionless_redshift"] = {
                "source": SUITE + "cosmology.py",
                "change_in_planck_occupation_under_common_frequency_and_temperature_scaling":
                    str(redshift_residual),
                "interpretation": "Adiabatic redshift generates zero distortion of an initially Planckian "
                                  "spectrum. Initial distortions and subsequent energy exchange remain unspecified.",
            }
            add(ident, SUITE + "cosmology.py", "Collisionless inverse-scale Planck redshift",
                "n(nu/(1+z), kT/(1+z)) - n(nu, kT) = 0 => zero spectral distortion.",
                None, expression=sp.Abs(redshift_residual), basis="conditional",
                assumptions=[
                    "Start from an equilibrium Planck photon spectrum (stefan_boltzmann.n).",
                    inverse_scale,
                    "Omit post-emission energy injection and Compton scattering.",
                ])

    if "cosmology.n_s" in rows:
        # MODEL.md §2 & suite/ripples.py: the prime-birth wobble M(x)/sqrt(x)
        # has constant mean-squared power per doubling of scale (tilt n_s - 1 = 0).
        scale_power = sp.Integer(0)
        ns_value = sp.Integer(1) + scale_power
        add("cosmology.n_s", SUITE + "ripples.py", "Scale-invariant prime-birth wobble (sqrt(N) law)",
            "Power per doubling ~ x^0 => n_s = 1 + 0 = 1.",
            None, expression=ns_value, basis="conditional",
            assumptions=[
                "Identify primordial curvature power per logarithmic scale interval with the asymptotic scale-invariant M(x)/sqrt(x) birth-sign wobble (MODEL.md §2, suite/ripples.py).",
                "Omit any scale-dependent red-tilt mechanism.",
            ])

    rho_other, rho_gamma = sp.symbols("rho_relativistic_other rho_photon", positive=True)
    species_weight = sp.Rational(7,8)*sp.Rational(4,11)**sp.Rational(4,3)
    neff = rho_other / (species_weight*rho_gamma)
    if "cosmology.theta_mc_100" in rows:
        sound_speed = c / sp.sqrt(3*(1+3*baryons*a/(4*rho_gamma)))
        distance_integrand = c/(a**2*h_at_a)
        sound_integrand = sound_speed/(a**2*h_at_a)
        transform = {**scaled_density, rho_gamma: scale**2*rho_gamma}
        distance_factor = sp.simplify(distance_integrand.xreplace(transform)/distance_integrand)
        sound_factor = sp.simplify(sound_integrand.xreplace(transform)/sound_integrand)
        angle_factor = sp.simplify(sound_factor/distance_factor)
        if (distance_factor, sound_factor, angle_factor) != (1/scale, 1/scale, 1):
            raise ValueError("Acoustic and light-travel distances have inconsistent density scaling.")
        rows["cosmology.theta_mc_100"][0]["shared_expansion"] = {
            "source": BACKGROUND,
            "D_M": "Integral of c/(a²H(a)) from a_* to 1.",
            "r_s": "Integral of c_s(a)/(a²H(a)) from 0 to a_*.",
            "distance_multiplier": str(distance_factor), "sound_horizon_multiplier": str(sound_factor),
            "true_angle_multiplier": str(angle_factor),
            "scope": "For the same decoupling scale factor and baryon-to-photon momentum ratio, the absolute "
                     "expansion scale cancels from θ_*. Determining a_* and translating to θ_MC are separate "
                     "requirements; a physical recombination calculation can break the scaling.",
        }
    add("cosmology.N_eff_planck_bao", CANONICAL + "neff.n", "Relativistic energy-density ratio",
        f"N_eff = {neff}", "The catalogue definition divides non-photon radiation density by a standard "
        "thermal-species density. Equal particle mass leaves the populations and their thermal histories open.",
        expression=neff)
    if "cosmology.N_eff_planck_bao" in owned:
        count = sp.Symbol("active_species_count", positive=True)
        ideal_density = count*sp.Rational(7,8)*sp.Rational(4,11)**sp.Rational(4,3)*rho_gamma
        ideal_count = sp.cancel(neff.subs(rho_other, ideal_density))
        assigned = solve(backend, "neff.n", "n", {})
        add("cosmology.N_eff_planck_bao", CANONICAL + "neff.n", "Ideal thermal species count",
            f"N_eff = {ideal_count}. The N scope supplies a count of {assigned}.",
            None, expression=ideal_count.subs(count, assigned), basis="conditional",
            assumptions=["The historical calculation supplies three thermally identical species, each with one "
                         "populated neutrino and antineutrino helicity, instantaneous decoupling with "
                         "Tν/Tγ=(4/11)^(1/3), and zero right-handed radiation density."],
            limitation="Finite decoupling changes the thermal density ratio. Its correction is unresolved.")
    sigma_sb, N_eff = sp.symbols("sigma_SB N_eff", positive=True)
    thermal_radiation = 4*sigma_sb*temperature**4/c**3*(1+species_weight*N_eff)
    thermal_scale = sp.simplify(thermal_radiation.subs(temperature, sp.sqrt(scale)*temperature)
                                / thermal_radiation)
    if thermal_scale != scale**2:
        raise ValueError("Blackbody radiation density does not scale with the homogeneous shell.")
    thermal_link = {
        "formula": f"ρ_rad = {thermal_radiation}",
        "assumptions": "Isotropic equilibrium photons (energy density = 4σT⁴/c), plus thermally decoupled "
                       "non-photon radiation described by N_eff at the same epoch. Rest-mass contributions "
                       "from species which have become nonrelativistic belong in matter.",
        "elimination": "This replaces a fitted radiation density by a temperature and relative species density.",
        "degeneracy": f"Scaling T by sqrt(scale) at fixed N_eff multiplies ρ_rad by {thermal_scale}; "
                      "the homogeneous shell scale freedom survives.",
    }
    for ident in ("cosmology.cmb_temperature", "cosmology.N_eff_planck_bao",
                  "cosmology.H0_planck", "cosmology.H0_shoes_2022"):
        if ident in rows:
            rows[ident][-1]["joint_thermal_density"] = thermal_link
    for ident, observable, needed in (
        ("cosmology.helium4_pdg2025", "4 N(He4)/N(nucleons)", "neutron freeze-out and the formation of helium-4"),
        ("cosmology.deuterium_pdg2025", "N(D)/N(H)", "deuterium production and its subsequent burn-up"),
        ("cosmology.lithium7_plateau_no_depletion", "N(Li7)/N(H)", "the production and destruction of lithium-7 and its beryllium-7 precursor"),
    ):
        add(ident, BACKGROUND, "Primordial abundance", observable,
            f"The common constituent unit cancels out of the number ratio. Calculating it requires {needed}, "
            "together with the expanding system's baryon and photon populations.")

    omega_m, sigma8 = sp.symbols("Omega_m sigma_8", positive=True)
    s8 = sigma8*sp.sqrt(omega_m/sp.Rational(3,10))
    for ident in ("cosmology.S8_kids1000_2021_history", "cosmology.S8_kids1000_metacal_2026"):
        add(ident, SUITE + "darkspin.py", "Structure growth", f"S8 = {s8}",
            "The equal constituent unit sets neither the matter abundance nor the density variance "
            "after smoothing on the 8 h⁻¹ Mpc scale.", expression=s8,
            linked_matter_density="For the four-component shell, Ω_m = (ω_b+ω_c)/(H₀/H100)². "
                                  "This eliminates Ω_m from S8 once the other rows are derived. "
                                  "The smoothed perturbation amplitude σ₈ is still needed.")
    for ident in ("cosmology.act_dr6_a2pt_2026", "cosmology.spt3g_d1_a2pt_2026"):
        add(ident, STRUCTURE, "Primary-spectrum lensing amplitude", "A_2pt from primary CMB peak smoothing.",
            "Evaluating the projected spin distribution requires the unlensed radiation spectrum and the angular "
            "lensing-potential power. One is the comparison model's reference amplitude.")

    a_inner = sp.Function("inward_projected_acceleration", positive=True)
    radii = {"r1p06": sp.Rational("1.06"), "r9p94": sp.Rational("9.94"),
             "r20p87": sp.Rational("20.87")}
    for ident, radius in (("r1p06", "1.06"), ("r9p94", "9.94"), ("r20p87", "20.87")):
        speed = sp.sqrt(radii[ident]*a_inner(radii[ident]))
        # An unknown field evaluated at a fixed radius is an unknown physical
        # input, even when all its arguments are numerical state labels.
        add("structure.sparc.ngc2403_vrot_"+ident, FORCE, "Inward projected pull",
            f"At r={radius} kpc, v_c² = r a_inward(r). v_c = {speed}.",
            "The radius is an observing condition. The candidate needs the NGC2403 spin distribution "
            "to integrate its inward acceleration at this radius. Here acceleration is in (km/s)²/kpc.",
            assumptions=["Circular orbital equilibrium."])
    # darkspin.py uses a normalized NFW mass profile. Form ratios only of
    # the halo terms after subtracting baryonic contributions in quadrature.
    # No Milky Way halo mass, concentration, or NGC2403 data enter this.
    rs, halo_norm = sp.symbols("r_s halo_normalization", positive=True)
    def halo_speed_squared(at):
        x = at/rs
        return halo_norm*(sp.log(1+x)-x/(1+x))/at

    baseline = radii["r1p06"]
    for key in ("r9p94", "r20p87"):
        ident = "structure.sparc.ngc2403_vrot_"+key
        if ident not in rows:
            continue
        at = radii[key]
        ratio = sp.factor_terms(halo_speed_squared(at)/halo_speed_squared(baseline))
        if halo_norm in ratio.free_symbols:
            raise ValueError("The halo mass normalization did not cancel from the profile ratio.")
        inner_limit = sp.limit(ratio, rs, sp.oo)
        outer_limit = sp.limit(ratio, rs, 0, dir="+")
        if inner_limit != at/baseline or outer_limit != baseline/at:
            raise ValueError("The profile ratio disagrees with its two radial limits.")
        rows[ident][0]["shape_constraint"] = {
            "source": SUITE + "darkspin.py", "comparison_radius_kpc": str(baseline),
            "formula": f"[v²(r)−v_b²(r)]/[v²(r₁)−v_b²(r₁)] = {ratio}",
            "inner_halo_limit": str(inner_limit), "outer_halo_limit": str(outer_limit),
            "assumptions": "Circular equilibrium with additive disk and halo contributions to v², "
                           "and a spherical NFW halo as used in darkspin.py.",
            "remaining": "The halo scale radius and the galaxy's baryonic contribution at both radii. "
                         "The two distinct limits show the shape freedom after the halo normalization cancels.",
        }
    for ident, formula, needed in (
        ("structure.cluster_mass_ratio_wtg_planck2014", "Mean of the survey's SZ-to-lensing mass comparison.",
         "The force must be evolved for the selected clusters and projected into both the gas-pressure and weak-lensing mass estimators."),
        ("structure.bullet.subcluster_aperture_mass_jwst2025", "M_ap = ∫_ap Σ(X) d²X, R_ap = 250 kpc.",
         "The aperture radius fixes the integration region. Its projected mass density requires the merger spin distribution and lensing map."),
        ("structure.bullet.subcluster_mass_bcg_offset_jwst2025", "|X_mass − X_BCG| on the sky.",
         "The force integral needs the merger history to locate the lensing mass centroid and the brightest cluster galaxy."),
    ):
        add(ident, STRUCTURE, "Cluster observation", formula, needed)

    sb_id = "thermodynamics.stefan_boltzmann.quinn_martin1985"
    add(sb_id, SUITE + "layers.py", "Thermal flux of locked spins", "Radiant exitance / T⁴.",
        "The directional force supplies neither the equilibrium photon occupation numbers nor the spectral measure.")
    if sb_id in owned:
        # These three exact SI definitions convert the spectrum to the
        # catalogue units. The target's measured radiometric value is unused.
        si = {"h": sp.Rational("6.62607015e-34"), "k": sp.Rational("1.380649e-23"),
              "c": sp.Integer(299792458), "p": sp.pi}
        value = solve(backend, "stefan_boltzmann.n", "σ", si)
        add(sb_id, CANONICAL + "stefan_boltzmann.n", "Equilibrium two-polarization photon gas",
            "σ = 2π⁵ k_B⁴ / (15 h³ c²).", None, expression=value, basis="conditional",
            assumptions=["The source in n/experiments/physics/ToE/src/suite/layers.py assumes Bose occupation, "
                         "isotropic blackbody equilibrium, and the photon dispersion E=hν.",
                         "Exact SI definitions of h, k_B and c convert the result to W m⁻² K⁻⁴."])
    if rows.keys() != owned:
        raise ValueError("Unreviewed cosmology/thermal rows: " + ", ".join(sorted(owned-rows.keys())))
    return rows
