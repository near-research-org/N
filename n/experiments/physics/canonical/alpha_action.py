"""Compare the elementary-charge force with the holding force of the candidate electron loop."""

import json


def electron_loop_alpha(sp):
    # The circular electron in STANDARD-MODEL.md, lines 21–48: pc=V,
    # mc²=pc+V, and pR=ħ/2. All three dimensional inputs stay symbolic.
    mass, c, hbar = sp.symbols("m c hbar", positive=True)
    p = mass*c/2
    loop_radius = hbar/(2*p)
    inward_force = p*c/loop_radius
    holding_action_times_speed = sp.cancel(inward_force * loop_radius**2)

    # tail denotes the large-distance limit of r² times the radial force
    # odd in BOTH elementary charge signs. It is a target spin-sum readout.
    tail, R, held, scale = sp.symbols("radial_tail R F_hold scale", positive=True)
    ratio = tail/(2*held*R**2)
    readout = sp.cancel(ratio.subs({held: inward_force, R: loop_radius}))
    scaled = ratio.subs({tail: scale*tail, held: scale*held}, simultaneous=True)
    if holding_action_times_speed != hbar*c/2 or readout != tail/(hbar*c):
        raise ValueError("The electron loop does not reproduce the elementary-charge readout.")
    if sp.cancel(scaled - ratio) != 0:
        raise ValueError("A common force normalization should cancel.")

    # Check an actual density from proton2.py: a loop averaged over all
    # orientations becomes a uniformly charged shell. For two shell points
    # separated by angle theta, distance²=2R²(1-cos(theta)). Spherical
    # symmetry makes cos(theta) uniform on [-1,1]. Self energy counts
    # each unordered pair once.
    u = sp.Symbol("cos_theta", real=True)
    shell_inverse_distance = sp.integrate(1/(2*R*sp.sqrt(2*(1-u))), (u, -1, 1))
    shell_self_energy = sp.simplify(tail * shell_inverse_distance / 2)
    shell_dilation_force = sp.simplify(-sp.diff(shell_self_energy, R))
    shell_energy_ratio = sp.cancel(shell_self_energy/(held*R))
    if shell_energy_ratio != ratio or shell_dilation_force.is_positive is not True:
        raise ValueError("Unexpected charged-shell dilation response.")

    return {
        "model": "Circular electron holding force and the zero-momentum electric push",
        "source": "n/experiments/physics/ToE/src/STANDARD-MODEL.md",
        "engine": "exact symbolic calculation",
        "basis": "conditional",
        "assumptions": ["The candidate electron carries spin ħ/2 on a circular orbit at c, "
                        "held by the linear central potential of its n=1 lock."],
        "formula": str(ratio),
        "parameters": sorted(map(str, ratio.free_symbols)),
        "value": None if ratio.free_symbols else ratio,
        "reason": "Calculate the large-distance charge-odd radial push relative to the inward spin "
                  "projection that holds this one electron loop. The common mass unit, photon action "
                  "unit and a common multiplier of both forces cancel.",
        "calculation": {
            "meaning_of_radial_tail": "limit r→∞ of r²(F₊₊−F₊₋−F₋₊+F₋₋)/4 at fixed background",
            "loop_radius": str(sp.cancel(loop_radius)),
            "holding_force_magnitude": str(sp.cancel(inward_force)),
            "holding_force_times_radius_squared": str(holding_action_times_speed),
            "common_force_rescaling_factor_in_alpha": str(sp.cancel(scaled/ratio)),
            "shell_check": {
                "source": "n/experiments/physics/ToE/src/suite/proton2.py",
                "additional_assumption": "A uniformly oriented ensemble of closed charge loops "
                                         "is represented by the source's spherical shell.",
                "mean_inverse_distance_within_shell": str(shell_inverse_distance),
                "self_energy": str(shell_self_energy),
                "outward_dilation_force": str(shell_dilation_force),
                "self_energy_over_holding_energy": str(shell_energy_ratio),
                "scope": "The electric flux self-energy drives this shell outward under dilation. "
                         "The electron lock requires an inward holding projection of its environment.",
            },
        },
    }


if __name__ == "__main__":
    import sympy

    print(json.dumps(electron_loop_alpha(sympy), indent=2, default=str))
