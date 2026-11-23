"""Atomic and nuclear readouts of the shared-constituent spin-force rule."""

import deduced_atomic
from helium_bound import helium_ionization_bound
from rule_nuclear_relations import add_relations


FORCE = "n/experiments/physics/ToE/src/MODEL.md"
HYDROGEN_LINE = "atomic.hydrogen_1s2s_line_2013"


def _calculation(source, model, formula, reason, *, expression=None, **details):
    exact = expression is not None and expression.is_number and expression.is_real and expression.is_finite
    parameters = sorted(map(str, expression.free_symbols)) if expression is not None else []
    return dict(source=source, model=model, formula=formula, reason=None if exact else reason,
                value=expression if exact else None, parameters=parameters,
                basis="candidate", assumptions=[], **details)


def _ame_binding(sp, entry):
    # AME uses hydrogen *atomic* masses and a neutral isotope, so all Z
    # electrons must appear on both sides. Bare counts per proton, neutron,
    # and electron can stay symbolic even when their shared unit is one.
    z, n, a = (entry["nuclide"][key] for key in ("Z", "N", "A"))
    if z + n != a:
        raise ValueError(f"{entry['id']}: inconsistent nuclide")
    bare_p, bare_n, bare_e = sp.symbols("bare_p bare_n bare_e")
    h_state, n_state, atom_state = sp.symbols("U_H U_n U_atom")
    reference = z*(bare_p + bare_e + h_state) + n*(bare_n + n_state)
    atom = z*(bare_p + bare_e) + n*bare_n + atom_state
    difference = sp.expand((reference - atom) / a)
    return _calculation(
        "n/experiments/physics/scorer/catalogue/nuclei.json", "AME binding per nucleon with a shared bare unit",
        str(difference),
        f"For A={a} and Z={z}, the bare proton, neutron and electron contributions cancel. "
        "The remaining U values are the state energies beyond those bare sums, in keV. "
        "The all-spin overlap rule still needs their difference, including electronic binding under the AME convention.",
        expression=difference,
        derivation=dict(observable="(Z E(¹H atom) + N E(neutron) − E(neutral isotope))/A",
                        bare_term_after_subtraction=str(difference.subs({h_state: 0, n_state: 0, atom_state: 0})),
                        force_source="n/experiments/physics/ToE/src/suite/nuclear.py"),
    )


def _ionization(sp, entry):
    z = entry["atomic_number"]
    core, electron = sp.symbols("bare_core bare_electron")
    neutral, ion, free = sp.symbols("U_neutral U_ion U_free")
    difference = sp.expand((core + (z-1)*electron + ion) + (electron + free)
                           - (core + z*electron + neutral))
    return _calculation(
        "n/experiments/physics/ToE/src/suite/layers.py", "Ionization with the emitted electron included",
        str(difference),
        f"The {z}-electron neutral atom and the {z-1}-electron ion plus a free electron "
        "have the same bare constituents. The threshold needs the remaining energy difference "
        "between those stationary states in eV. Computing it requires their charge and spin distributions.",
        expression=difference,
        derivation=dict(observable="E_ion_ground + E_free_electron − E_neutral_ground",
                        bare_term_after_subtraction=str(difference.subs({neutral: 0, ion: 0, free: 0}))),
    )


def _other_readout(sp, ident):
    if ident.endswith(".charge_radius"):
        second_moment, total_charge = sp.symbols("charge_second_moment total_charge", positive=True)
        radius = sp.sqrt(second_moment / total_charge)
        scale = sp.Symbol("scale", positive=True)
        scaled = radius.subs({second_moment: scale*second_moment, total_charge: scale*total_charge},
                             simultaneous=True)
        return _calculation(
            FORCE, "Charge distribution of the bound state",
            "r_rms² = integral |x-X|² rho_charge(x) d³x / integral rho_charge(x) d³x",
            "The total normalization of charge cancels. The projection has yet to supply "
            "the spatial charge profile of this bound state and its length scale in fm.",
            expression=radius, derivation={"change_under_common_charge_scaling": str(sp.simplify(scaled-radius))})
    if ident.endswith(".magnetic_moment"):
        bare, field, nuclear_magneton = sp.symbols("bare B mu_N")
        response = sp.Function("projected_state_energy")(field)
        moment = -sp.diff(bare + response, field).subs(field, 0) / nuclear_magneton
        return _calculation(
            FORCE, "Magnetic response of the polarized bound state",
            "mu_z / mu_N = -(1/mu_N) dE_polarized/dB at B=0",
            "The common bare rest energy contributes zero to the field derivative. "
            "The moment needs the spin state's energy response to a magnetic field in nuclear magnetons.",
            expression=moment, derivation={"zero_field_response": str(moment)})
    if ident == "atomic.hydrogen_1s2s_2013":
        bare, first, second, planck = sp.symbols("bare U_1s U_2s h")
        frequency = sp.simplify(((bare + second) - (bare + first)) / planck)
        return _calculation(
            FORCE, "Two stationary states of one hydrogen atom", str(frequency),
            "The two hydrogen states have identical bare constituent content. Their projected "
            "state-energy difference and the energy-to-frequency readout are needed for a result in Hz.",
            expression=frequency)
    if ident == "atomic.helium4_triplet_ionization_clausen2025":
        core, electron, triplet, ion, free, h = sp.symbols("core bare_electron U_triplet U_ion U_free h")
        frequency = sp.simplify(((core+electron+ion) + (electron+free) - (core+2*electron+triplet))/h)
        return _calculation(
            FORCE, "Ionization of the metastable helium triplet",
            "nu = (U_He_ion_ground + U_free_electron - U_He_triplet)/h",
            "Removing one electron and keeping it as a free product cancels the bare rest-energy sum. "
            "The metastable triplet energy, daughter-state energy and conversion to MHz remain.",
            expression=frequency)
    if ident == "atomic.helium4_tuneout_henson2022":
        return _calculation(
            "n/experiments/physics/scorer/catalogue/atomic_recovery_sources.md", "Helium tune-out",
            "dynamic_polarizability(f_TO; specified state and polarization) = 0",
            "The row asks for the frequency of a zero. A common multiplicative response strength "
            "cancels from its location. The candidate still needs the excitation frequencies "
            "and relative transition strengths for this polarized state.")
    if ident == "atomic.rydberg_constant":
        alpha, electron_energy, h, c = sp.symbols("alpha electron_rest_energy h c", positive=True)
        return _calculation(
            FORCE, "Atomic energy scale from the static electric projection",
            "R_infinity = alpha(0)^2 * m_e*c^2 / (2*h*c)",
            "The spectral scale needs the dimensionless electric strength from em.alpha_zero "
            "and the electron's inverse Compton length. The shared bare unit sets neither in inverse metres.",
            expression=alpha**2*electron_energy/(2*h*c))
    if ident == "nuclear.deuteron_tensor_coupling_d2_code1971":
        dipole, gradient, quadrupole = sp.symbols("d_1 C Q_d")
        return _calculation(
            "n/experiments/physics/scorer/catalogue/nuclear_recovery_sources.md", "D₂ tensor hyperfine measurement",
            "d = d1 + C*Q_d",
            "The rank-two spin interaction distinguishes axes. Its orientation does not set the size "
            "of the bound-state quadrupole Q_d or the molecular terms d1 and C in the measured frequency.",
            expression=dipole + gradient*quadrupole)
    raise ValueError(f"No atomic or nuclear readout for {ident}")


def audit(backend, entries):
    sp = backend.sympy
    owned = {ident: entry for ident, entry in entries.items()
             if entry["area"] in {"atomic", "atomic_structure", "nuclear"}}
    if not owned:
        return {}
    results = {}
    if HYDROGEN_LINE in owned:
        results[HYDROGEN_LINE] = [_calculation(
            FORCE, "Hydrogen line in the experiment’s apparatus",
            "Apply the experimental line-center extraction to the predicted detection signal across the scan.",
            "Predict the frequency dependence of the detected signal for the specified hyperfine "
            "component, atomic beam and laser field. The ideal isolated-atom energy difference "
            "does not supply this apparatus reading."
        )]
        del owned[HYDROGEN_LINE]
    if not owned:
        return results
    extensions = deduced_atomic.audit(backend, owned)
    for ident, entry in owned.items():
        if ident.startswith("nuclear.binding_per_nucleon."):
            candidate = _ame_binding(sp, entry)
        elif ident.startswith("atomic.ionization."):
            candidate = _ionization(sp, entry)
        else:
            candidate = _other_readout(sp, ident)
        records = [candidate]
        for old in extensions[ident]:
            # Carry actual approximations separately. Rows for which the older
            # script just describes the observable have already been treated.
            if old["engine"] in {"canonical N", "canonical N with symbolic contact radius"} or (
                    ident in {"nuclear.binding_per_nucleon.h2", "atomic.hydrogen_1s2s_2013"}):
                prior = dict(old, basis="conditional")
                if ident == "atomic.ionization.he.neutral":
                    # The 1s-product Coulomb variational energy in Rydbergs is
                    # 2 z² - 4 Z z + 5 z/4. Minimize for the helium ground state.
                    screening, ry = sp.symbols("z Ry", positive=True)
                    energy = 2*screening**2 - 8*screening + 5*screening/4
                    optimum, = sp.solve(sp.diff(energy, screening), screening)
                    threshold = sp.expand((-4 - energy.subs(screening, optimum)) * ry)
                    prior.update(formula=str(threshold), parameters=["Ry"],
                                 reason="The product-state energy gives a variational lower bound on the threshold "
                                        "of the clamped-nucleus Coulomb model. The correlated trial space improves "
                                        "that bound. Neither calculation fixes an exact energy in eV.",
                                 derivation={"optimized_screening": str(optimum),
                                             "conditional_source": "n/experiments/physics/ToE/src/suite/layers.py"})
                    if "atomic.rydberg_constant" in owned:
                        prior["cross_row_constraint"] = {
                            "basis": "conditional", "units": "1",
                            "rows": [ident, "atomic.rydberg_constant"],
                            "observable": "E_ion(He)/(h*c*R_infinity), with energies in the same units",
                            "expected_ratio": str(sp.cancel(threshold/ry)),
                            "relation": "restricted product-state estimate",
                            "variational_interpretation": "Lower bound on the exact ionization energy of the clamped-nucleus Hamiltonian.",
                            "assumptions": ["Infinite nuclear mass, nonrelativistic Coulomb Hamiltonian, "
                                            "two-electron single-orbital variational state for helium."],
                        }
                        certificate = helium_ionization_bound(sp)
                        if sp.Rational(certificate["original_product_bound"]) != sp.cancel(threshold/ry):
                            raise ValueError("The helium certificate disagrees with the product-state threshold.")
                        prior["variational_bound"] = certificate
                if ident == "atomic.hydrogen_1s2s_2013":
                    inputs = ["atomic.rydberg_constant", "em.alpha_zero",
                              "particle.electron.mass", "particle.proton.mass"]
                    if all(row in entries for row in inputs):
                        # Let s = sqrt(1-alpha^2). In units of reduced rest energy,
                        # the two Sommerfeld total energies have factors s and t.
                        # Rationalize 2*(t-s)/alpha^2 to avoid cancellation at small alpha.
                        s = sp.Symbol("s", positive=True)
                        t = sp.sqrt((1+s)/2)
                        squared_factors = [
                            sp.cancel(1/(1 + (1-s**2)/(k+s)**2)) for k in (0, 1)]
                        if squared_factors != [s**2, t**2]:
                            raise ValueError("The Sommerfeld level factors differ from the two source levels.")
                        shape = sp.factor(2*(t**2-s**2)/(1-s**2))/(t+s)
                        prior["cross_row_constraint"] = {
                            "basis": "conditional", "units": "1", "expected_residual": 0,
                            "rows": [ident, *inputs],
                            "observable": "nu_1s2s/(c*R_infinity) * (m_e+m_p)/m_p minus the level factor",
                            "level_factor": str(shape), "s": "sqrt(1 - alpha(0)^2)",
                            "nonrelativistic_level_factor": str(shape.subs(s, 1)),
                            "assumptions": ["Reduced-mass Sommerfeld levels with j=1/2 in both states. "
                                            "Radiative, finer recoil, nuclear-size and hyperfine corrections are omitted."],
                        }
                records.append(prior)
        results[ident] = records
    add_relations(sp, entries, results)
    return results
