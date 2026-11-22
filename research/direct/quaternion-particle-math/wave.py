"""Wave density read from a finite particle cloud under inverse-square turning.

The candidate is x'_i = s_i and s'_i = sum_{j != i} (s_i × s_j)/|x_j-x_i|².
Give each particle a unit heading +e or -e along the same particle-defined
axis. Every cross product vanishes. Uniqueness away from collisions then gives
the exact solution x_i(t) = x_i(0) + t s_i. Distinct transverse lanes ensure
that particles never collide, even when their projected positions coincide.

Measure longitudinal position relative to the midpoint of one + and one -
particle. Their opposite velocities keep the midpoint fixed. In this reading,
each coordinate follows xi_i(t) = xi_i(0) + sign_i t. For a smooth profile
G, an individual contribution G(x - xi_i(t)) therefore satisfies u_tt = u_xx.
Summing gives the wave equation for the cloud's measured density. Replacing
G by a point mass gives the same identity in the distributional sense. The
wave speed of one comes from the unit particle speed in this example.

Initial positions specify the two streams. Their densities add, and their
signed flux fixes the initial time derivative. A finite positive cloud realizes
this family of profiles. The Gaussian below is a measurement window only.
"""

from dataclasses import dataclass
import json
import math

from turning import dot, launch, step


@dataclass(frozen=True)
class Particle:
    axial: float
    lane: float
    sign: int


# The launch baseline is z. Reading along an oblique material heading
# gives distinct transverse lanes even though all points start on that line.
AXIS = (0.6, 0., 0.8)
LANE_AXIS = (-0.8, 0., 0.6)
INITIAL = ((-3, 1), (-2, 1), (-1, 1), (1, -1), (2, -1))


def projected_centers(cloud, time):
    """Read centers in the intrinsic frame of an oppositely directed pair."""
    if any(p.sign not in (-1, 1) for p in cloud):
        raise ValueError("Expected signed unit headings")
    if len({p.lane for p in cloud}) != len(cloud):
        raise ValueError("Use distinct lateral lanes to exclude collisions for all time")
    signs = {p.sign for p in cloud}
    if signs != {-1, 1}:
        raise ValueError("The reference pair needs both headings")
    positions = [p.axial + p.sign * time for p in cloud]
    forward = next(x for p, x in zip(cloud, positions) if p.sign == 1)
    backward = next(x for p, x in zip(cloud, positions) if p.sign == -1)
    midpoint = (forward + backward) / 2
    return tuple(x - midpoint for x in positions)


def gaussian(offset, width):
    return math.exp(-0.5 * (offset / width) ** 2) / (width * math.sqrt(2 * math.pi))


def density(centers, x, width):
    return sum(gaussian(x - center, width) for center in centers)


def density_curvature(centers, x, width):
    # Spatial second derivative of the same smoothed particle readout.
    return sum(
        (((x - center) / width) ** 2 - 1) * gaussian(x - center, width) / width**2
        for center in centers
    )


def run_checks():
    initial_state = launch((z, *(sign*v for v in AXIS)) for z, sign in INITIAL)
    cloud = tuple(Particle(dot(x, AXIS), dot(x, LANE_AXIS), sign)
                  for (x, _), (_, sign) in zip(initial_state, INITIAL))
    width = 0.54
    h = 0.0004
    sample_points = [i / 5 for i in range(-26, 27)]
    curve_error = weak_error = mass_error = trajectory_error = 0.0
    for time in (0.0, 0.31, 1.13, 2.2):
        left, now, right = (projected_centers(cloud, t) for t in (time - h, time, time + h))
        for p, (position, heading) in zip(cloud, step(initial_state, time)):
            projected = (dot(position, AXIS), dot(position, LANE_AXIS), position[1])
            expected = (p.axial + p.sign * time, p.lane, 0.0)
            trajectory_error = max(trajectory_error, math.dist(projected, expected))
            assert heading == tuple(p.sign*v for v in AXIS)
        for x in sample_points:
            dtt = (density(left, x, width) - 2 * density(now, x, width)
                   + density(right, x, width)) / h**2
            curve_error = max(curve_error, abs(dtt - density_curvature(now, x, width)))

        # Test the unsmoothed empirical measure directly against cos(kx).
        for k in (0.71, 1.37):
            values = [sum(math.cos(k * x) for x in centers) for centers in (left, now, right)]
            dtt = (values[0] - 2 * values[1] + values[2]) / h**2
            weak_error = max(weak_error, abs(dtt + k**2 * values[1]))

        dx = 0.05
        mass = dx * sum(density(now, i * dx, width) for i in range(-240, 241))
        mass_error = max(mass_error, abs(mass - len(cloud)))

    initial = projected_centers(cloud, 0.0)
    later = projected_centers(cloud, 1.13)
    change = max(abs(density(later, x, width) - density(initial, x, width))
                 for x in sample_points)
    assert change > 0.1, "The sampled density must actually move"
    assert curve_error < 1e-5, curve_error
    assert weak_error < 1e-6, weak_error
    assert mass_error < 1e-10, mass_error
    assert trajectory_error < 1e-12, trajectory_error
    return {
        "particles": len(cloud),
        "max_full_force_trajectory_error": trajectory_error,
        "max_density_change": change,
        "max_smoothed_wave_residual": curve_error,
        "max_empirical_weak_residual": weak_error,
        "max_integrated_particle_count_error": mass_error,
    }


if __name__ == "__main__":
    print(json.dumps(run_checks(), indent=2))
