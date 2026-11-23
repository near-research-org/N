"""Stationary projection in the noisy Adler switch of ToE/src/suite/force_integral.py."""


def noisy_switch(sp):
    """Derive the weak-coupling tail without the demonstration's numerical parameters."""
    diffusion, coupling, amplitude, radius = sp.symbols("T K A r", positive=True)
    detuning = sp.Symbol("D", real=True)

    # Applying the stationary diffusion generator to exp(i n phi) gives
    # (n T - i D)c_n = K(c_{n-1} - c_{n+1}), where c_0 = 1.
    # A path of j adjacent harmonic shifts cannot reach n > j. Calculate
    # every reachable coefficient through order three, with no closure.
    coefficients = {(0, 0): sp.Integer(1)}
    for order in range(1, 4):
        for harmonic in range(1, order + 1):
            lower = coefficients.get((order - 1, harmonic - 1), 0)
            upper = coefficients.get((order - 1, harmonic + 1), 0)
            coefficients[order, harmonic] = (lower - upper) / (harmonic*diffusion - sp.I*detuning)

    linear = sp.factor(sp.re(coefficients[1, 1]))
    cubic = sp.factor(sp.re(coefficients[3, 1]))
    series = coupling*linear + coupling**3*cubic
    if sp.simplify(series.subs(detuning, 0) - (coupling/diffusion - coupling**3/(2*diffusion**3))) != 0:
        raise ValueError("The zero-detuning expansion disagrees with the equilibrium circular density.")

    # For T > 0 the stationary moments are bounded. The operator taking
    # differences of adjacent moments and dividing by nT-iD has sup norm
    # <= 2/T. Its Neumann expansion converges for 2|K| < T. Odd shifts
    # alone reach harmonic one, hence the next term after K^3 is O(K^5).
    radial_series = series.subs(coupling, amplitude / radius**3)
    log_slope = sp.limit(radius*sp.diff(radial_series, radius)/radial_series, radius, sp.oo)
    if log_slope != -3:
        raise ValueError("The noisy locking projection has an unexpected far-field exponent.")
    return {
        "model": "Stationary projection of the noisy locking switch",
        "source": "n/experiments/physics/ToE/src/suite/force_integral.py:52",
        "basis": "conditional", "engine": "stationary Fourier moment expansion",
        "formula": f"<cos(phi)> = ({linear}) K + ({cubic}) K^3 + O(K^5)",
        "value": None, "parameters": ["D", "T", "A"],
        "assumptions": ["The relative phase follows the source's Adler drift with additive white noise.",
                        "D is a fixed detuning, T is a fixed positive diffusion rate, and K(r) = A/r^3."],
        "deduction": {"stationary_moment_recurrence": "(n T - i D)c_n = K(c_(n-1) - c_(n+1)), c_0 = 1",
                      "leading_radial_coefficient": str(sp.factor(amplitude*linear)),
                      "large_distance_power_of_projection": int(log_slope),
                      "zero_noise_detuned_locking_radius": "(2 A/|D|)^(1/3), D != 0",
                      "zero_noise_matched_rhythms": "For D = 0 and A > 0 the stable phase is zero "
                                                    "at every finite separation. There is no finite locking radius.",
                      "range_link": "n/experiments/physics/ToE/src/suite/switch_ranges.py:2"},
        "reason": ("With positive diffusion the mean phase projection has an algebraic tail. "
                   "The finite-distance exponential fit supplies no asymptotic screening length "
                   "from which to determine a W rest energy. The zero-noise locking radius also "
                   "depends on the detuning and the interaction amplitude."),
        "gap_kinds": ["physical relation", "unevaluated state/integral"],
    }
