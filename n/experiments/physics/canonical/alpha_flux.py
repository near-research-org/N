"""Charge-odd, full-space flux energy of the radial spin patterns in charge.py.

The source fixes the energy convention to the integral of the squared flux
field and marks its units arbitrary. Here the computational box is taken to
all of space before taking the zero-momentum (large separation) limit.
"""

import json


def flux_alpha(sp):
    distance, radius, core = sp.symbols("d r core", positive=True)
    # In the actual simulation the radial field is r/(r+core)^3. Dividing
    # its flux by 4π gives the enclosed fraction of one unit source.
    radial_field = radius / (radius + core)**3
    enclosed = sp.factor(radius**2 * radial_field)
    source_density = sp.factor(sp.diff(enclosed, radius) / (4 * sp.pi * radius**2))
    total_source = sp.limit(enclosed, radius, sp.oo) - sp.limit(enclosed, radius, 0)
    if total_source != 1 or source_density.is_positive is not True:
        raise ValueError("The flux source must be a positive spherical measure of unit total.")

    # Isolate the mixed term BEFORE integrating. This cancels self energies
    # even in the point-core limit and cancels an unchanged background field.
    background, left, right = sp.symbols("background left right", real=True)
    mixed = sp.expand(sum(i*j*(background + i*left + j*right)**2
                          for i in (-1, 1) for j in (-1, 1)) / 4)
    cross_weight = sp.simplify(mixed / (left * right))

    # Integration by parts gives ∫F1·F2 = 4π V(d), where V is the
    # Newton potential of the convolution of the two unit source densities.
    # This follows from div(F)=4πρ, F=-grad(ρ*1/r), and zero boundary
    # term at infinity. The shell theorem then gives -d² V'(d) as the
    # convolution mass inside d. It is at least the mass of pairs whose
    # individual radii are both < d/2, and at most the entire source mass.
    lower_mass = enclosed.subs(radius, distance / 2)**2
    lower_limit = sp.limit(lower_mass, distance, sp.oo)
    upper_mass = total_source**2
    if lower_limit != upper_mass:
        raise ValueError("The soft-core full-space bounds did not converge.")
    coefficient = sp.simplify(cross_weight * 4 * sp.pi * lower_limit)

    # E_photon / wave_number has the same units as energy × separation.
    # The Planck readout calls this hbar*c. charge.py computes no photon
    # state in its own squared-field energy convention.
    photon_energy_length = sp.Symbol("one_photon_E_over_wave_number_in_flux_units", positive=True)
    alpha = coefficient / photon_energy_length

    # Can the same flux functional select the size of a single static
    # charged pattern? Dilating its profile preserves the sphere's winding
    # and total flux. In three dimensions F(x) -> F(x/lambda)/lambda²
    # gives E_flux -> E_flux/lambda. For the source's actual smoothed
    # profile the complete one-charge self energy can also be integrated.
    self_energy = 4 * sp.pi * sp.integrate(radius**2 * radial_field**2, (radius, 0, sp.oo))
    dilation_slope = sp.simplify(sp.diff(self_energy, core))
    if dilation_slope.is_negative is not True:
        raise ValueError("Expected a strict decrease under dilation at fixed flux.")
    # The source also tests energy in gradients of UNIT arrows. For one
    # radial charge those arrows are x/|x| for every choice of core size.
    # Their gradient acts as 1/r on the two tangent directions, zero on
    # the radial one, so its squared norm is 2/r² on the punctured ball.
    reach = sp.Symbol("reach", positive=True)
    single_alignment = sp.integrate(4*sp.pi*radius**2 * (2/radius**2), (radius, 0, reach))

    # A second way to read hbar*c in the same force units uses the existing
    # circular lepton lock. Its angular momentum pR=hbar/2 and centripetal
    # balance F_hold R=pc give hbar*c=2 F_hold R² for that orbit. This
    # compares an electric long-range force with a holding force, eliminating
    # both the mass and the separate conversion of energy into physical units.
    hold, loop_radius, c = sp.symbols("F_hold R_loop c", positive=True)
    orbit_momentum = hold * loop_radius / c
    action_from_orbit = 2 * orbit_momentum * loop_radius
    loop_energy_length = sp.simplify(action_from_orbit * c)
    return {
        "basis": "conditional",
        "model": "Squared-flux energy of outward and inward spin fields",
        "source": "n/experiments/physics/ToE/src/suite/charge.py",
        "engine": "whole-space integral with exact shell-theorem bounds",
        "assumptions": [
            "One elementary charge is the source's radial flux field with sign ±1.",
            "Flux fields superpose in a common background. Energy is integral |F|².",
            "Use the continuum and infinite-volume limit of the documented grid calculation.",
        ],
        "formula": str(alpha),
        "value": None if alpha.free_symbols else alpha,
        "parameters": [str(photon_energy_length)],
        "reason": "The signed flux integral fixes force times separation squared at 8π in the "
                  "source's energy-length units. Row one needs a single photon's E/k in those "
                  "units. The circular lepton lock expresses that same quantity as 2 F_hold R_loop².",
        "calculation": {
            "core_smoothed_flux": str(radial_field),
            "normalized_density": str(source_density),
            "enclosed_fraction": str(enclosed),
            "four_charge_sign_cross_weight": str(cross_weight),
            "point_source_charge_odd_energy": str(coefficient / distance),
            "soft_core_charge_odd_force_times_separation_squared_bounds": [
                str(cross_weight * 4 * sp.pi * lower_mass), str(coefficient)],
            "large_separation_charge_odd_force_times_separation_squared": str(coefficient),
            "energy_convention": "∫|F|² d³x, exactly as in charge.py; both numerator and photon "
                                 "denominator must use this convention.",
            "photon_readout_source": "n/experiments/physics/ToE/src/suite/particles.py",
            "stationary_profile_check": {
                "fixed_winding_self_energy": str(sp.simplify(self_energy)),
                "derivative_with_respect_to_core_size": str(dilation_slope),
                "single_radial_unit_arrow_gradient_energy_inside_reach": str(single_alignment),
                "unit_arrow_energy_derivative_with_respect_to_core_size": str(sp.diff(single_alignment, core)),
                "result": "At fixed flux the isolated squared-flux energy decreases under dilation. "
                          "It selects no stationary radius among these profiles. This tests the "
                          "static flux contribution; the full dynamical lock may have other energy terms.",
            },
            "circular_lepton_lock_check": {
                "source": "n/experiments/physics/ToE/src/STANDARD-MODEL.md",
                "premises": "The source's circular charge lock moves at c and carries p R_loop = hbar/2.",
                "momentum_balance": "F_hold R_loop = p c",
                "same_unit_energy_length": str(loop_energy_length),
                "alpha_in_same_force_units": str(sp.cancel(coefficient / loop_energy_length)),
                "unresolved": "Compute F_hold times R_loop² for the stationary lepton lock using "
                              "the same flux-energy convention. A softened grid core is not a loop radius.",
            },
        },
        "gap_kinds": ["physical relation"],
    }


if __name__ == "__main__":
    import sympy

    print(json.dumps(flux_alpha(sympy), indent=2, default=str))
