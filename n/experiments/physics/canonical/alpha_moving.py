"""Circular translation of a unit charge through the source's squared-flux energy."""

import json


def moving_loop_alpha(sp):
    radius, distance, hold, core = sp.symbols("R D H core", positive=True)
    phase, height = sp.symbols("phase z", real=True)
    flux_weight = 2 * 4 * sp.pi  # field-energy cross term times unit Gauss flux

    # The softened spherical charge is translated at fixed core size. The
    # full-space self integral is independent of the centre by a change of
    # variables. The cross term in a fixed external potential Phi is
    # 2 integral grad(Phi_core)·grad(Phi) = 8 pi integral rho_core Phi.
    averaged_potential_slope = sp.Symbol("orbit_averaged_effective_radial_slope", positive=True)
    alpha = sp.cancel(flux_weight / (2 * radius**2 * flux_weight * averaged_potential_slope))
    enclosed_magnitude = sp.Symbol("abs_enclosed_signed_flux", positive=True)
    spherical_alpha = sp.cancel(alpha.subs(averaged_potential_slope, enclosed_magnitude / radius**2))

    # Gauss's law fixes the entire enclosed charge, including any central
    # point contribution. Differentiating it alone would discard that datum.
    enclosed_for_linear = -hold * radius**2 / flux_weight
    density_for_linear = sp.cancel(sp.diff(enclosed_for_linear, radius) / (4*sp.pi*radius**2))
    rebuilt = sp.integrate(4*sp.pi*radius**2 * density_for_linear, (radius, 0, radius))
    if rebuilt != enclosed_for_linear:
        raise ValueError("The spherical holding density does not give the required enclosed charge.")

    # Two elementary inward charges at opposite points on the orbit axis
    # are an exact nonspherical background in the point-core limit. Its
    # radial force is constant around the circle, and the axial forces cancel.
    x, y = radius * sp.cos(phase), radius * sp.sin(phase)
    background = -sum(1/sp.sqrt(x*x + y*y + (height-sign*distance)**2) for sign in (-1, 1))
    orbit_potential = sp.trigsimp(background.subs(height, 0))
    tidal_hold = sp.simplify(flux_weight * sp.diff(orbit_potential, radius))
    if (sp.simplify(sp.diff(orbit_potential, phase)) != 0
            or sp.simplify(sp.diff(background, height).subs(height, 0)) != 0
            or tidal_hold != 16 * sp.pi * radius / (distance**2 + radius**2)**sp.Rational(3, 2)):
        raise ValueError("The exterior pair should produce a purely inward orbital-plane force.")
    # Keep the source's finite core for all three charges. For a pair of
    # spherical profiles the effective source density is their convolution;
    # its enclosed fraction P(l) multiplies the point-core force. The
    # fraction is at least the probability that both unit-density samples
    # lie within l/2, and never exceeds one (alpha_flux.py).
    pair_separation = sp.sqrt(radius**2 + distance**2)
    lower_fraction = (pair_separation / (pair_separation + 2*core))**6
    finite_upper = tidal_hold * radius**2
    finite_lower = finite_upper * lower_fraction
    if sp.limit(finite_upper, distance, sp.oo) != 0 or finite_lower.is_positive is not True:
        raise ValueError("Finite cores must allow strictly positive, arbitrarily weak orbital holding.")
    # Independently, in the reach-centred inverse-square sum the volume
    # element cancels r^-2. Use polar angle around the moving outward
    # orbital radius vector, so u = n·e_R(phase) and dOmega = 2 pi du.
    u = sp.Symbol("cos_theta", real=True)
    mean, dipole = sp.symbols("shell_mean shell_inward_dipole", real=True)
    test_weight = mean - dipole*u
    scalar_weight = sp.integrate(test_weight, (u, -1, 1)) / 2
    inward_weight = -2*sp.pi * sp.integrate(u*test_weight, (u, -1, 1))
    if scalar_weight != mean or inward_weight != 4*sp.pi*dipole/3:
        raise ValueError("Unexpected scalar or dipole coefficient in the reach integral.")
    orbital_self_energy = 4*sp.pi/(5*core)
    return {
        "model": "Orbital holding from the electric squared-flux term",
        "source": "n/experiments/physics/ToE/src/suite/charge.py",
        "engine": "translation invariance, full-space Green identity and circular projection",
        "basis": "conditional",
        "assumptions": [
            "Translate the outward, unit-flux softened source instantaneously around a circle of radius R "
            "in a fixed signed electrostatic background. Keep its core size fixed.",
            "Use the whole-space integral of squared flux with vanishing boundary term at infinity. "
            "This gives the electrostatic contribution alone; accelerated-field response and other "
            "spin projections are outside this energy ansatz.",
            "To read alpha from that contribution, assume it supplies the entire holding force of "
            "the circular c-speed spin-half lock in n/experiments/physics/ToE/src/suite/g_factor.py. "
            "A steady circular lock additionally requires phase-by-phase force balance.",
        ],
        "parameters": sorted(map(str, alpha.free_symbols)),
        "formula": str(alpha),
        "value": None,
        "reason": "The electric force on the moving centre is the radial slope of the background "
                  "potential averaged over the source core and the orbit. The normalized charge "
                  "fixes the coefficient of this slope; the orbit geometry alone does not fix the slope.",
        "calculation": {
            "orbital_path": "X(phase) = R (cos(phase), sin(phase), 0)",
            "translated_single_charge_energy": str(orbital_self_energy),
            "centre_force_from_translated_self_field": str(-sp.diff(orbital_self_energy, radius)),
            "effective_background": "V_eff(X) = integral rho_core(x-X) Phi_background(x) d^3x",
            "cross_energy": "8 pi V_eff(X)",
            "mean_inward_electric_force": "8 pi d/dR [integral_0^(2pi) V_eff(R cos(t),R sin(t),0) dt/(2pi)]",
            "reach_integral_directional_check": {
                "source": "n/experiments/physics/ToE/src/suite/force_integral.py",
                "reading": "Apply the inverse-square vector sum to its signed directional source "
                           "weight w(r,n,t) on spheres around the moving test particle, throughout reach. "
                           "This is the geometric radial term; no electric calibration is imposed on it.",
                "inward_component": "-integral dr integral dOmega w(r,n,t) (n dot e_R(t))",
                "illustrative_input": "w(r,n,t) = shell_mean(r) - shell_inward_dipole(r) (n dot e_R(t)), "
                                      "so the anisotropy follows the test orbit. Taking the magnitude of the "
                                      "dipole no greater than the mean even preserves nonnegative input weights.",
                "angular_mean": str(scalar_weight),
                "inward_contribution_per_radial_interval": str(inward_weight),
                "scope": "The same shell means give different inward projections at every phase. "
                         "The underlying spin histories would have to select the orbit-correlated "
                         "directional weight. These test weights illustrate what the integral measures.",
            },
            "sphere_symmetric_background": {
                "enclosed": "Q(<R) = integral over the ball of the signed background density convolved with the unit core",
                "inward_force_times_R_squared": "-8 pi Q(<R) for the positive test charge; inward when Q(<R)<0",
                "alpha_if_this_supplies_all_holding": str(spherical_alpha),
                "required_enclosed_charge_for_constant_inward_H": str(enclosed_for_linear),
                "required_density_on_that_radial_interval": str(density_for_linear),
                "inner_boundary": "On a finite radial interval its inner enclosed charge must also "
                                  "have the displayed value. Extending this branch to zero requires "
                                  "zero central point charge and the displayed integrable density cusp.",
            },
            "exterior_charge_check": {
                "assumptions": "In the point-core limit of the cross term only, place two inward unit "
                               "charges at z=±D, D>R. Subtract the position-independent self energies "
                               "before this limit. This tests sensitivity to the environmental configuration.",
                "enclosed_background_charge": "0",
                "effective_potential_on_orbit": str(orbit_potential),
                "inward_electric_force": str(tidal_hold),
                "force_times_R_squared": str(sp.factor(tidal_hold*radius**2)),
                "finite_core_check": {
                    "assumptions": "Give the orbiting source and both axial sources the same positive "
                                   "finite core from charge.py. Their densities now extend into the orbit's ball.",
                    "actual_force_times_R_squared": "16 pi R^3 P(ell)/ell^3, ell=sqrt(R^2+D^2), where "
                                                    "P(ell) is the convolution of two normalized core "
                                                    "densities integrated over the ball of radius ell.",
                    "lower_bound": str(finite_lower),
                    "upper_bound": str(finite_upper),
                    "exterior_distance_to_infinity": "0 by the upper bound, while the lower bound is "
                                                    "positive at each finite D. Exterior distance changes "
                                                    "holding even for the source's documented finite cores.",
                },
                "scope": "With source count, signs and orbital radius fixed, varying the distance of "
                         "these exterior sources changes the force at every phase. This example tests "
                         "the circular projection; it is not a proposed stationary electron environment.",
            },
        },
    }


if __name__ == "__main__":
    import sympy

    print(json.dumps(moving_loop_alpha(sympy), indent=2, default=str))
