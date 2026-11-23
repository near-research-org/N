"""Audit the existing expansion, structure and blackbody models without numerical inputs."""

from pathlib import Path


ROOT = Path(__file__).resolve().parents[4]
CANONICAL = "n/experiments/physics/canonical/cosmology-atomic/"
SUITE = "n/experiments/physics/ToE/src/suite/"
BACKGROUND = SUITE + "lock_cosmology.py"
COASTING = "n/experiments/physics/Lean/CosmologyModel.lean"
STRUCTURE = "n/experiments/physics/scorer/catalogue/STRUCTURE-SOURCES.md"


def solve(backend, filename, output, inputs, assumptions=None):
    source = CANONICAL + filename
    scopes = backend.compile(ROOT / source)["scopes"]
    if len(scopes) != 1:
        raise ValueError(f"{source}: expected one scope")
    result = backend.mathematics.solve_scope(scopes[0], inputs=inputs, assumptions=assumptions)
    if (result.status != "solved" or len(result.solutions) != 1
            or result.conditions != ((),)
            or any(residual != 0 for residual in result.residuals[0])
            or output not in result.solutions[0]):
        raise ValueError(f"{source}: could not verify the exact output {output}")
    return result.solutions[0][output]


def record(source, model, formula, reason, *, parameters=()):
    return {"source": source, "model": model, "formula": formula, "value": None,
            "reason": reason, "parameters": list(parameters)}


def audit(backend, entries):
    """Return row-level consequences and their remaining physical inputs."""
    sp = backend.sympy
    beta = solve(backend, "cmb_temperature_scaling.n", "b", {"u": None, "z": None},
                 {"u": {"positive": True}, "z": {"positive": True}})
    if beta.free_symbols:
        raise ValueError("CMB temperature exponent still depends on inputs")
    sigma = solve(backend, "stefan_boltzmann.n", "σ", {"h": None, "k": None, "c": None, "p": sp.pi})

    rows = {}
    rows["cosmology.cmb_temperature_evolution_beta_2014"] = [{
        "source": CANONICAL + "cmb_temperature_scaling.n",
        "model": "Inverse-scale temperature law",
        "formula": "T = T0(1+z) = T0(1+z)^(1−β), so β = " + str(beta),
        "value": beta, "reason": None, "engine": "canonical N",
        "assumptions": ["Cosmological redshift satisfies 1+z = 1/a with a normalized today.",
                        "The radiation has positive temperature and scales as a^−1. The exponent is evaluated at positive redshift."],
        "parameters": [],
    }]
    rows["thermodynamics.stefan_boltzmann.quinn_martin1985"] = [{
        **record(CANONICAL + "stefan_boltzmann.n", "Thermal radiation from locked spins",
                 f"σ = {sigma}",
                 "The closed form needs the SI values of h, k_B, and c. The original radiation calculation also supplies Bose counting.",
                 parameters=sorted(str(symbol) for symbol in sigma.free_symbols)),
        "engine": "canonical N",
        "assumptions": ["k denotes k_B. The scope takes the closed-form integral of the Planck spectrum from the original model."],
    }]

    background = "Flat matter–radiation–vacuum shell"
    rows["cosmology.omega_b_h2"] = [record(
        BACKGROUND, background, "Ω_b h² = ρ_b0 / ρ_unit",
        "The shell calculation takes today's baryon density as input and evolves it with expansion.",
        parameters=("ρ_b0", "ρ_unit"))]
    rows["cosmology.omega_c_h2"] = [record(
        BACKGROUND, background, "Ω_c h² = (ρ_m0 − ρ_b0) / ρ_unit",
        "The solver chooses the present total matter and baryon densities as inputs. The dark-spin proposal supplies no abundance from which to obtain their difference.",
        parameters=("ρ_m0", "ρ_b0", "ρ_unit"))]
    rows["cosmology.theta_mc_100"] = [record(
        BACKGROUND, background, None,
        "The shell calculates the physical acoustic angle θ_* = r_s(z_*) / D_M(z_*) from supplied densities and a recombination redshift. The catalogue asks for 100 θ_MC, which requires the CosmoMC approximation.",
        parameters=("ρ_b0", "ρ_m0", "ρ_r0", "ρ_Λ", "z_*"))]
    rows["cosmology.tau"] = [record(
        BACKGROUND, background, None,
        "The shell specifies the background expansion. Integrating the Thomson optical depth additionally requires the free-electron density through reionization and the Thomson cross section.",
        parameters=("n_e(z)", "σ_T", "H(z)"))]
    rows["cosmology.A_s"] = [record(
        "n/experiments/physics/ToE/src/MODEL.md", "Births' sign fluctuations", None,
        "Clock alignment at home sets an initial condition. A numerical curvature-power amplitude requires a transfer from the sign fluctuations to the physical perturbations at the catalogue pivot scale.")]
    rows["cosmology.n_s"] = [record(
        SUITE + "ripples_reach.py", "Births' sign fluctuations", None,
        "The existing slope is a finite-range fit to arithmetic sign fluctuations. A physical map from those fluctuations to the primordial curvature spectrum is missing. The ideal equal-power argument also assumes unproved mathematics.")]

    for ident in ("cosmology.H0_planck", "cosmology.H0_shoes_2022"):
        rows[ident] = [
            record(COASTING, "Birth-rule coasting", "H0 = 1 / t0",
                   "The coasting law gives the reciprocal of the present age. It supplies no age in physical units.",
                   parameters=("t0",)),
            record(BACKGROUND, background, "H0 = sqrt((8πG/3)(ρ_m0 + ρ_r0 + ρ_Λ))",
                   "The shell calculates the present expansion rate from supplied densities and the gravitational constant.",
                   parameters=("G", "ρ_m0", "ρ_r0", "ρ_Λ")),
        ]
    rows["cosmology.omega_lambda"] = [record(
        BACKGROUND, background, "Ω_Λ = ρ_Λ / (ρ_m0 + ρ_r0 + ρ_Λ)",
        "The density of vacuum energy is chosen for each run. Some existing cases set it to zero and another supplies a positive value. The shell law does not determine which case applies.",
        parameters=("ρ_m0", "ρ_r0", "ρ_Λ"))]
    rows["cosmology.lambda"] = [
        record(BACKGROUND, background, "Λ [eV²] = (ħ c)² Λ [m⁻²], where Λ [m⁻²] = 8π G ρ_Λ / c²",
               "The shell calculation supplies the vacuum mass density ρ_Λ. Here ħ is expressed in eV s and c in m/s.",
               parameters=("G", "ρ_Λ", "ħ", "c")),
        record(BACKGROUND, "Age-dependent vacuum term", "Λ(t₀) [eV²] = 3 k (ħ / t₀)²",
               "The age-dependent proposal specifies neither k nor the present age t₀. Comparing its time-dependent term with the Planck constant-Λ inference also requires an expansion history.",
               parameters=("k", "t₀", "ħ")),
        record(SUITE + "cosmos.py", "Cutoff length", "Λ [eV²] ≈ 3 (ħ c / L)²",
               "The cutoff example obtains L from a measured Λ. An independent cutoff length would be needed to predict Λ.",
               parameters=("L", "ħ", "c")),
    ]

    for ident in ("cosmology.S8_kids1000_2021_history", "cosmology.S8_kids1000_metacal_2026"):
        rows[ident] = [record(
            SUITE + "darkspin.py", "Dark-spin structure", "S8 = σ8 sqrt(Ω_m/0.3)",
            "The halo examples assume a present matter density and individual halo profiles. A cosmic S8 requires a normalized density perturbation spectrum, its growth, and a shear prediction for the sample.",
            parameters=("Ω_m", "σ8"))]

    for ident, abundance, additional in (
        ("cosmology.lithium7_plateau_no_depletion", "Li-7/H", "The existing suite records the lithium discrepancy as open."),
        ("cosmology.deuterium_pdg2025", "D/H", "The time at which deuterium survives does not fix its final abundance."),
        ("cosmology.helium4_pdg2025", "helium-4 nucleon fraction", "The neutron-to-proton freeze-out history and subsequent reaction yields are missing."),
    ):
        rows[ident] = [record(
            BACKGROUND, background, None,
            f"The existing temperature–time calculation does not evaluate the {abundance} yield. "
            f"It requires an independently obtained baryon density and a reaction network with rates. {additional}",
            parameters=("baryon-to-photon ratio", "nuclear and weak reaction rates"))]

    rows["cosmology.N_eff_planck_bao"] = [record(
        CANONICAL + "neff.n", "Thermal neutrino count", "N_eff = N_active in the idealized species count",
        "The N scope starts with three species already supplied. The model needs a derived active species count and the radiation-density contributions from their thermal histories.",
        parameters=("active species count", "decoupling and radiation energy transfer"))]
    rows["cosmology.cmb_temperature"] = [record(
        CANONICAL + "cmb_temperature_scaling.n", "Inverse-scale temperature law", "T(z) = T0(1+z)",
        "The temperature law fixes relative cooling but leaves T0 as an integration normalization. The earlier suite takes today's temperature from observation.",
        parameters=("T0",))]
    rows["cosmology.cmb_mu_abs_limit"] = [record(
        SUITE + "cosmology.py", "Redshifting radiation", None,
        "Redshifting an ideal blackbody specifies its temperature. The chemical-potential distortion depends on energy release and the thermalization history, which the model does not calculate.",
        parameters=("energy-injection history", "thermalization rates"))]
    rows["cosmology.cmb_y_abs_limit"] = [record(
        SUITE + "cosmology.py", "Redshifting radiation", None,
        "The temperature law does not evolve Compton scattering. The y distortion requires the integrated free-electron pressure and energy exchange along the photon paths.",
        parameters=("free-electron density and temperature histories", "scattering strength"))]

    rows["structure.cluster_mass_ratio_wtg_planck2014"] = [record(
        SUITE + "cluster.py", "Cluster gas and pull", None,
        "The earlier Coma calculation takes a gas profile and compares its required and predicted pull. It supplies no joint SZ-proxy and weak-lensing calibration for the 22-cluster sample.",
        parameters=("cluster gas and mass profiles", "SZ and lensing mass estimators"))]
    rows["structure.bullet.subcluster_aperture_mass_jwst2025"] = [record(
        STRUCTURE, "Cluster structure", "M_ap(R) = integral over aperture of projected mass density",
        "The 250 kpc aperture defines the integration region. The model has no projected mass reconstruction from evolved matter and gas for this merger.",
        parameters=("merger initial state", "projected mass distribution and lensing geometry"))]
    rows["structure.bullet.subcluster_mass_bcg_offset_jwst2025"] = [record(
        STRUCTURE, "Cluster structure", None,
        "The offset needs the evolved mass-centroid position relative to the brightest cluster galaxy. Neither position follows from the model's general collisionless dark-spin assignment alone.",
        parameters=("merger initial state", "galaxy trajectory", "lensing mass centroid"))]
    for ident, radius in (
        ("structure.sparc.ngc2403_vrot_r1p06", "1.06 kpc"),
        ("structure.sparc.ngc2403_vrot_r9p94", "9.94 kpc"),
        ("structure.sparc.ngc2403_vrot_r20p87", "20.87 kpc"),
    ):
        rows[ident] = [record(
            SUITE + "cosmos.py", "Age-scale galaxy pull",
            "v(r) = sqrt(r[g_N(r)/2 + sqrt(g_N(r)²/4 + a0 g_N(r))]), a0 = c²/(2π L)",
            f"The cutoff-length example calculates a0 using measured Λ. It also requires the baryonic acceleration of NGC2403 at {radius}.",
            parameters=("g_N(r)", "L", "c"))]
    for ident in ("cosmology.act_dr6_a2pt_2026", "cosmology.spt3g_d1_a2pt_2026"):
        rows[ident] = [record(
            STRUCTURE, "CMB lensing and structure", None,
            "The background-only model has neither the unlensed CMB spectrum nor the lensing-potential spectrum. The value one is the reference model's consistency normalization and needs those spectra to test it for this candidate.",
            parameters=("primary CMB spectra", "lensing-potential spectrum"))]

    owned = {ident for ident, entry in entries.items()
             if entry["area"] in ("cosmology", "thermodynamics")}
    missing = owned - rows.keys()
    if missing:
        raise ValueError("unreviewed cosmology or thermodynamics rows: " + ", ".join(sorted(missing)))
    return {ident: rows[ident] for ident in entries if ident in owned}
