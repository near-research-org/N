"""Local N photon experiments. Time, length and energy use Planck units."""

import json
import math
from dataclasses import dataclass
from pathlib import Path
from subprocess import PIPE, Popen
from typing import NamedTuple


_BRIDGE = Path(__file__).resolve().parents[1] / "tools" / "photon-run.mjs"
_SEED = (-1, 0, -1)


class Quaternion(NamedTuple):
    w: float
    x: float
    y: float
    z: float


class Frame(NamedTuple):
    t: float
    x: float
    y: float
    z: float


class Sample(NamedTuple):
    """One packed frame. q1 and q2 follow the edge rotated onto the chosen ray."""

    t: float
    x2: tuple
    y2: tuple
    site: tuple
    h: int
    frame: Frame
    energy: float
    arrow: tuple

    @property
    def E(self):
        return self.energy

    @property
    def Q(self):
        """Optical readout in the viewer. The first component precedes handedness."""
        return Quaternion(self.energy * self.frame.t, *self.arrow)

    @property
    def angles(self):
        """The viewer's t, x, y, z angles in degrees, before screen projection."""
        x, y, z = self.arrow
        return Frame(math.degrees(math.acos(self.frame.t)),
                     math.degrees(math.atan2(math.hypot(y, z), x)),
                     math.degrees(math.atan2(math.hypot(x, z), y)),
                     math.degrees(math.atan2(math.hypot(x, y), z)))

    @property
    def q1(self):
        return Quaternion(*(v / 2 for v in self.x2))

    @property
    def q2(self):
        return Quaternion(*(v / 2 for v in self.y2))


@dataclass(frozen=True)
class Photon:
    """A free photon with a unit travel direction and a world-space optical arrow."""

    hand: int = -1
    energy: float = 1
    t: float = 1
    x: float = None
    y: float = None
    z: float = None

    @classmethod
    def from_degrees(cls, *, t=0, x=135, y=90, z=135, E=1, hand=-1):
        """Prepare the four viewer angles in degrees. E stays in Planck units."""
        def component(angle):
            if not 0 <= angle <= 180:
                raise ValueError("Angles must be between 0° and 180°")
            return 0 if angle == 90 else math.cos(math.radians(angle))

        vector = tuple(component(angle) for angle in (x, y, z))
        if not math.isclose(math.hypot(*vector), 1, abs_tol=1e-12):
            raise ValueError("Spatial angles must describe one unit direction")
        # Preserve exact square corners at 45° and 135°.
        corner = {45: 1, 135: -1}
        return cls(hand, E, component(t),
                   *(corner.get(a, v * math.sqrt(2)) for a, v in zip((x, y, z), vector)))

    @classmethod
    def pointer(cls, *, start_degrees, rotation_degrees):
        """Start in the x-z plane and turn by the given degrees per local unit."""
        start = math.radians(start_degrees)
        return cls(x=math.cos(start), y=0, z=math.sin(start),
                   energy=math.radians(abs(rotation_degrees)),
                   hand=-1 if rotation_degrees > 0 else 1)

    @property
    def direction(self):
        """Positive axis. The signed local rate sets the sense of travel."""
        return tuple(int(v == 0) for v in (self.x, self.y, self.z))

    @property
    def E(self):
        return self.energy

    def __post_init__(self):
        if self.hand not in (-1, 1) or isinstance(self.hand, bool):
            raise ValueError("hand must be -1 or 1")
        if not math.isfinite(self.energy) or self.energy <= 0:
            raise ValueError("energy must be positive and finite")
        if not -1 <= self.t <= 1:
            raise ValueError("t must be between -1 and 1")
        vector = tuple(s if v is None else v for s, v in zip(_SEED, (self.x, self.y, self.z)))
        if not 0 < math.hypot(*vector) < math.inf:
            raise ValueError("x, y and z must define a finite nonzero arrow")
        if vector.count(0) != 1:
            raise ValueError("A prepared photon needs exactly one zero spatial component")
        for name, v in zip("xyz", vector):
            object.__setattr__(self, name, v)

    def sample(self, *, until=8, every=0.25, start=0, html=None):
        """Sample a run of length until, beginning at local time start.

        Each step changes the photon's local time by t * every. Sample.t is
        that signed time. Sample.frame.t is the rate, including its sign.
        If supplied, html is a standalone interactive copy of this preparation.
        Sample.arrow is the optical tip relative to its center. Energy sets
        its length and angular speed. The frame turns once per four ticks.
        """
        if not math.isfinite(start):
            raise ValueError("start must be finite")
        if not math.isfinite(until) or until < 0:
            raise ValueError("until must be finite and nonnegative")
        if not math.isfinite(every) or every <= 0:
            raise ValueError("every must be positive and finite")
        output = Path(html).resolve() if html is not None else None
        if output and output.suffix.lower() != ".html":
            raise ValueError("use an .html output path")
        config = dict(hand=self.hand, energy=self.energy, rate=self.t, start=start, until=until, every=every,
                      vector=[self.x, self.y, self.z],
                      html=str(output) if output else None)
        samples = []
        with Popen(["node", str(_BRIDGE), json.dumps(config, allow_nan=False)],
                   stdout=PIPE, text=True) as process:
            for line in process.stdout:
                t, x, y, site, h, packed, arrow = json.loads(line)
                samples.append(Sample(t, tuple(x), tuple(y), tuple(site), h, Frame(*packed),
                                      self.energy, tuple(arrow)))
            if process.wait():
                raise RuntimeError("The N photon renderer failed. See the Node error above.")
        return samples


def photon(*, t=1, x=None, y=None, z=None, E=None, hand=-1, energy=None):
    """Prepare the free photon. Omit x, y, z for the default transverse arrow."""
    if E is not None and energy is not None:
        raise ValueError("Specify E or energy only once")
    value = E if E is not None else energy
    return Photon(hand, 1 if value is None else value, t, x, y, z)
