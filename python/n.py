"""Local N photon experiments. Time, length and energy use Planck units."""

import json
import math
from dataclasses import dataclass
from pathlib import Path
from subprocess import PIPE, Popen, run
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
    position: tuple = (0, 0, 0)

    @classmethod
    def from_degrees(cls, *, t=0, x=135, y=90, z=135, E=1, hand=-1, position=(0,0,0)):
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
                   *(corner.get(a, v * math.sqrt(2)) for a, v in zip((x, y, z), vector)), position=position)

    @classmethod
    def pointer(cls, *, start_degrees, rotation_degrees, position=(0,0,0)):
        """Start in the x-z plane and turn by the given degrees per local unit."""
        start = math.radians(start_degrees)
        return cls(x=math.cos(start), y=0, z=math.sin(start),
                   energy=math.radians(abs(rotation_degrees)),
                   hand=-1 if rotation_degrees > 0 else 1, position=position)

    @property
    def direction(self):
        """Positive axis. The signed local rate sets the sense of travel."""
        return tuple(int(v == 0) for v in (self.x, self.y, self.z))

    @property
    def E(self):
        return self.energy

    def __post_init__(self):
        position = tuple(self.position)
        if len(position) != 3 or not all(map(math.isfinite, position)):
            raise ValueError("position requires three finite coordinates")
        object.__setattr__(self, "position", position)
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
                      vector=[self.x, self.y, self.z], position=self.position,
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


def photon(*, t=1, x=None, y=None, z=None, E=None, hand=-1, energy=None, position=(0,0,0)):
    """Prepare the free photon. Omit x, y, z for the default transverse arrow."""
    if E is not None and energy is not None:
        raise ValueError("Specify E or energy only once")
    value = E if E is not None else energy
    return Photon(hand, 1 if value is None else value, t, x, y, z, position)


class Ray(NamedTuple):
    energy: float
    direction: tuple
    hand: int
    vector: tuple = None
    rate: float = None

    @property
    def momentum(self):
        return tuple(x*self.energy for x in self.direction)

    @property
    def angles(self):
        """Flight angles to +x, +y, +z in degrees, not optical phase."""
        return tuple(math.degrees(math.acos(max(-1,min(x,1)))) for x in self.direction)


class Event(NamedTuple):
    meeting: float
    position: tuple
    incoming: tuple
    outgoing: tuple
    angle: float
    model: str

    def at(self, elapsed):
        """Two (position, ray) readings. At contact return the outgoing pair."""
        if not math.isfinite(elapsed) or elapsed < 0:
            raise ValueError("Expected a finite nonnegative interval")
        rays = self.incoming if elapsed < self.meeting else self.outgoing
        return tuple((tuple(x+(elapsed-self.meeting)*d for x,d in zip(self.position,r.direction)), r)
                     for r in rays)

    def snapshot(self):
        return {**self._asdict(), 'incoming':[r._asdict() for r in self.incoming],
                'outgoing':[r._asdict() for r in self.outgoing]}


def encounter(a,b):
    def incoming(p):
        if abs(p.t) != 1:
            raise ValueError("Collision requires full-speed photons (t = 0° or 180°)")
        return Ray(p.E, tuple(p.t*x for x in p.direction), p.hand, (p.x,p.y,p.z), p.t)
    first, second = incoming(a), incoming(b)
    gap = tuple(y-x for x,y in zip(a.position,b.position))
    dv = tuple(x-y for x,y in zip(first.direction,second.direction))
    if not any(dv):
        raise ValueError("Parallel photons have no unique collision")
    i = max(range(3), key=lambda j: abs(dv[j]))
    dt = gap[i]/dv[i]
    if not 0 < dt < float('inf') or any(x != dt*d for x,d in zip(gap,dv)):
        raise ValueError("Photon centres must meet at the same future instant")
    site = tuple(x+dt*d for x,d in zip(a.position,first.direction))

    return dt, site, first, second


class Overlap(NamedTuple):
    site: tuple
    first: tuple
    second: tuple


def overlap(a, b):
    """N.HeadOn.combined on the two normalized frames at contact.

    Read both transverse fields before selecting any outgoing channel.
    The structural frame, not the energy-scaled optical tip, supplies each arm.
    """
    dt, site, first, second = encounter(a,b)
    if a.direction != b.direction:
        raise ValueError("Field overlap requires opposite headings")

    def cross(d, v):
        x,y,z = d
        i,j,k = v
        return y*k-z*j, z*i-x*k, x*j-y*i

    def field(photon, ray):
        # Structural period is four. Reduce before sampling even for long flights.
        v = photon.sample(until=0, start=photon.t*(dt%4))[0].frame[1:]
        p = tuple(x/math.hypot(*v)*math.sqrt(2) for x in v)
        q = cross(p,ray.direction)
        arm = tuple((x+y)/2 for x,y in zip(p,q))
        return arm, cross(ray.direction,arm)

    left, right = field(a,first), field(b,second)
    return Overlap(site, *(tuple(x+y for x,y in zip(u,v)) for u,v in zip(left,right)))


def right_angle(a, b, *, html=None):
    """Run N's existing head-on channel. The pair-frame turn is given."""
    dt, site, first, second = encounter(a,b)
    if a.direction != b.direction:
        raise ValueError("The N right-angle channel requires head-on travel")
    # Use the original renderer calculation in its +y/-y coordinates.
    # Cyclic permutation and a sign on both in-plane axes carry it to
    # the prepared axis without changing the orientation of the turn.
    config = json.dumps(dict(headOn=[a.E,b.E]), allow_nan=False)
    result = run(['node',str(_BRIDGE),config], check=True, stdout=PIPE, text=True)
    axis = a.direction.index(1)
    def orient(leg, hand):
        x,y,_ = leg['direction']
        direction = [0.,0.,0.]
        direction[axis] = a.t*y
        direction[axis-1] = a.t*x
        return Ray(leg['energy'], tuple(direction), hand)
    left,right = json.loads(result.stdout)
    outgoing = orient(left,a.hand), orient(right,b.hand)
    event = Event(dt,site,(first,second),outgoing,90,"N · 90° channel")
    return export_event(event,html)


def export_event(event,html):
    if html is not None:
        path = Path(html).resolve()
        if path.suffix.lower() != '.html':
            raise ValueError('use an .html output path')
        config = dict(html=str(path), collision=event.snapshot())
        run(['node', str(_BRIDGE), json.dumps(config, allow_nan=False)], check=True)
    return event
