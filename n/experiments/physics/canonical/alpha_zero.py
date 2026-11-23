"""Evaluate the all-space spin projection for observation em.alpha_zero.

Run with: uv run --with sympy==1.14.0 python n/experiments/physics/canonical/alpha_zero.py
The charge and action symbols below belong to the physical readout in
ToE/src/THEORY.md §3.2. No observed value enters the calculation.
"""

import json


def spin_projection_alpha(sp):
    r, t = sp.symbols("r t", positive=True)
    x, y, z = coordinates = sp.symbols("x y z", real=True)
    distance = sp.sqrt(x*x + y*y + z*z)

    # Apply the divergence-free projection to the all-space Green function
    # G = 1/r. Its tensor is I G - Hessian(f), where Laplacian(f) = G.
    # Integrating the radial Poisson equation from zero excludes an extra
    # point source. The irrelevant additive constant drops out of the Hessian.
    radial_derivative = sp.integrate(t**2 / t, (t, 0, r)) / r**2
    f = sp.integrate(radial_derivative, r).subs(r, distance)
    projected = sp.eye(3) / distance - sp.hessian(f, coordinates)
    # Rotational symmetry lets us evaluate along z with both source
    # motions arbitrary. These are the eigenvalues relative to G.
    weights = (r * projected.subs({x: 0, y: 0, z: r})).applyfunc(sp.simplify)

    e, k, c, hbar = sp.symbols("e k c hbar", positive=True)
    first = sp.Matrix(sp.symbols("u_x u_y u_z", real=True))
    second = sp.Matrix(sp.symbols("v_x v_y v_z", real=True))
    static_energy = k * e**2 / r                       # THEORY.md §3.2, like unit charges
    spin_energy = -static_energy * first.dot(weights * second) / c**2
    relative_correction = sp.cancel(spin_energy / static_energy)
    static_force = -sp.diff(static_energy, r)

    # In the full system, compare the averaged radial forces for the four
    # signs of the two test charges at the same separation and background.
    # This is an observable on four states, independent of how the spins
    # realize those states. Terms even in either sign cancel.
    signs = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    full_forces = [sp.Function(name)(r) for name in ("F_pp", "F_pm", "F_mp", "F_mm")]
    charge_odd_force = sum(i*j*force for (i, j), force in zip(signs, full_forces)) / 4
    background, first_only, second_only = sp.symbols("background first_only second_only")
    electric_equation = {
        force: background + i*first_only + j*second_only + i*j*static_force
        for (i, j), force in zip(signs, full_forces)
    }
    extracted = sp.expand(charge_odd_force.xreplace(electric_equation))
    if extracted != static_force:
        raise ValueError("The charge-sign comparison did not isolate the electric force.")
    alpha = sp.simplify(sp.limit(r**2 * extracted / (hbar * c), r, sp.oo))

    # Test whether the projection identity determines the static strength.
    # Doubling the existing source coefficient is a symbolic identifiability
    # check at fixed hbar*c, never a choice of its physical value.
    change_in_projection_ratio = sp.simplify(relative_correction.subs(k, 2*k) - relative_correction)
    change_in_alpha = sp.simplify(alpha.subs(k, 2*k) / alpha)
    if weights != sp.diag(sp.Rational(1, 2), sp.Rational(1, 2), 1):
        raise ValueError("The full-space projection disagrees with the force equation in §3.1.")
    if change_in_projection_ratio != 0 or change_in_alpha != 2:
        raise ValueError("The static electric normalization needs a new calculation.")

    parameters = sorted(map(str, alpha.free_symbols))
    return {
        "model": "All-space spin projection applied to static elementary charges",
        "source": "n/experiments/physics/ToE/src/THEORY.md",
        "engine": "exact symbolic calculation",
        "formula": str(alpha),
        "parameters": parameters,
        "value": None if parameters else alpha,
        "reason": ("The static electric force in §3.2 is k e²/r². The spin projection fixes its "
                   "directional weights while leaving k e²/(ħ c) unevaluated. "
                   "The calculation therefore gives no number to compare for α(0)."),
        "calculation": {
            "full_force_rule": "n/experiments/physics/ToE/src/MODEL.md §3, items 1 and 2",
            "electric_force_from_full_states": str(charge_odd_force),
            "unresolved_step": "Evaluate the time-averaged, charge-odd radial push of one elementary charge "
                               "on another from the spin configurations throughout their reach.",
            "all_space_projection_relative_to_1_over_r": list(map(str, weights.diagonal())),
            "relative_motion_correction": str(relative_correction),
            "static_electric_force": str(static_force),
            "zero_momentum_readout": "limit r -> infinity of r^2 F_electric(r)/(hbar*c)",
            "effect_of_doubling_static_strength": {
                "change_in_relative_motion_correction": str(change_in_projection_ratio),
                "factor_in_alpha": str(change_in_alpha),
            },
            "scope": "The rescaling checks the written projection and electric readout. "
                     "A deeper derivation could fix the static electric energy from the spin state.",
        },
    }


if __name__ == "__main__":
    import sympy

    print(json.dumps(spin_projection_alpha(sympy), indent=2, default=str))
