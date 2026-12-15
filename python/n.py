"""Local N particle experiments. Time, length and energy use Planck units."""

import json
import math
from collections import namedtuple
from dataclasses import dataclass, field
from pathlib import Path
from subprocess import PIPE, Popen, run
from types import MappingProxyType
from typing import NamedTuple, Optional

from hardware import Binding, bind, run_io
from photon_fields import Contact, Edge, optical_mode


_BRIDGE = Path(__file__).resolve().parents[1] / "tools" / "photon-run.mjs"
_SEED = (-1, 0, -1)


def _viewer_options(readouts):
    if not isinstance(readouts, bool):
        raise TypeError("readouts must be True or False")
    return {} if readouts else {"readouts": False}


class Hurwitz(namedtuple('Hurwitz', 't x y z')):
    """A Hurwitz number in the SDK's coordinate order."""
    __slots__ = ()

    def __new__(cls, t, x, y, z):
        values = (t, x, y, z)
        if not all(type(v) in (int, float) and math.isfinite(v) for v in values):
            raise ValueError('Expected four finite Hurwitz coordinates')
        if t % 1 not in (0, .5) or any(v % 1 != t % 1 for v in values[1:]):
            raise ValueError('Hurwitz coordinates must be all integers or all half-integers')
        return super().__new__(cls, *values)


class Frame(NamedTuple):
    """A continuous reading, which can fall between lattice points."""
    t: float
    x: float
    y: float
    z: float


def _angles(rate, arrow):
    x, y, z = arrow
    return Frame(math.degrees(math.acos(rate)) if abs(rate) <= 1 else None,
                 math.degrees(math.atan2(math.hypot(y, z), x)),
                 math.degrees(math.atan2(math.hypot(x, z), y)),
                 math.degrees(math.atan2(math.hypot(x, y), z)))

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
        return Frame(self.energy * self.frame.t, *self.arrow)

    @property
    def angles(self):
        """The viewer's t, x, y, z angles in degrees, before screen projection."""
        return _angles(self.frame.t, self.arrow)

    @property
    def q1(self):
        return Frame(*(v / 2 for v in self.x2))

    @property
    def q2(self):
        return Frame(*(v / 2 for v in self.y2))

    @property
    def mode(self):
        """Read the optical fields, energy and momentum at a fixed site."""
        return optical_mode(self)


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

    def wave_at(self, elapsed, site):
        """Sample the travelling mode at an event, in Planck units.

        The preparation fixes phase zero at the initial position. The
        point marker and the plane wave need not share a phase clock.
        """
        if abs(self.t) != 1:
            raise ValueError("Wave propagation requires a full-speed ray")
        if not math.isfinite(elapsed) or len(site) != 3 or not all(map(math.isfinite, site)):
            raise ValueError("Expected finite time and three finite coordinates")
        distance = sum((x-x0)*d for x,x0,d in zip(site,self.position,self.direction))
        return self.sample(until=0, start=self.t*elapsed-distance)[0].mode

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

    def _preparation(self):
        return dict(hand=self.hand, energy=self.energy, rate=self.t,
                    vector=[self.x, self.y, self.z], position=self.position)

    def sample(self, *, until=8, every=0.25, start=0, html=None, readouts=True):
        """Sample a run of length until, beginning at local time start.

        Each step changes the photon's local time by t * every. Sample.t is
        that signed time. Sample.frame.t is the rate, including its sign.
        If supplied, html is a standalone interactive copy of this preparation.
        Set readouts=False to hide the viewer's equation and numbers even
        when selecting the photon. The returned samples are unchanged.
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
        config = dict(self._preparation(), start=start, until=until, every=every,
                      html=str(output) if output else None, **_viewer_options(readouts))
        if output:
            config['symbols'] = _symbol_preparations()
        return list(_samples(config))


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


def contact(a, b):
    """Measure both product edges before choosing any continuation."""
    dt, site, first, second = encounter(a,b)
    if a.direction != b.direction:
        raise ValueError("Field overlap requires opposite headings")
    # The structural edge is periodic. Keep energy separate from the
    # normalized field sum and never reduce the optical clock this way.
    edges = tuple(Edge.from_sample(p.sample(until=0, start=p.t*(dt%4))[0])
                  for p in (a,b))
    return Contact(dt, site, edges, (first.energy,second.energy))


def overlap(a, b):
    """N.HeadOn.combined on the two normalized frames at contact."""
    hit = contact(a,b)
    return Overlap(hit.site, *hit.fields)


def right_angle(a, b, *, html=None, readouts=True):
    """Run N's existing head-on channel. The pair-frame turn is given."""
    dt, site, first, second = encounter(a,b)
    outgoing = scatter_rays(first, second)
    event = Event(dt,site,(first,second),outgoing,90,"N · 90° channel")
    return export_event(event,html,readouts=readouts)


def scatter_rays(first, second):
    """Apply the same channel at contact to opposite axis-aligned Rays.

    The caller checks spatial coincidence. The outgoing rays carry momentum
    and hand only. This channel does not supply a new optical phase.
    """
    if (len(first.direction) != 3 or first.direction.count(0) != 2
            or 1 not in map(abs, first.direction)
            or second.direction != tuple(-v for v in first.direction)):
        raise ValueError("The N right-angle channel requires head-on travel along an axis")
    # Use the original renderer calculation in its +y/-y coordinates.
    # Cyclic permutation and a sign on both in-plane axes carry it to
    # the prepared axis without changing the orientation of the turn.
    config = json.dumps(dict(headOn=[first.energy,second.energy]), allow_nan=False)
    result = run(['node',str(_BRIDGE),config], check=True, stdout=PIPE, text=True)
    axis = next(i for i, v in enumerate(first.direction) if v)
    sign = first.direction[axis]
    def orient(leg, hand):
        x,y,_ = leg['direction']
        direction = [0.,0.,0.]
        direction[axis] = sign*y
        direction[axis-1] = sign*x
        return Ray(leg['energy'], tuple(direction), hand)
    left,right = json.loads(result.stdout)
    return orient(left,first.hand), orient(right,second.hand)


def export_event(event,html,*,readouts=True):
    """Export a replay with optional numeric readouts on selection."""
    options = _viewer_options(readouts)
    if html is not None:
        path = Path(html).resolve()
        if path.suffix.lower() != '.html':
            raise ValueError('use an .html output path')
        config = dict(html=str(path), collision=event.snapshot(), **options)
        run(['node', str(_BRIDGE), json.dumps(config, allow_nan=False)], check=True)
    return event


@dataclass(frozen=True)
class EncounterTrial:
    """Inputs only. unit is the number of Planck times per playback second."""
    label: str
    first: Photon
    second: Photon
    driver: str = 'relative'
    reach: str = 'centre'
    unit: float = 1
    field_fraction: Optional[float] = None
    others: tuple = ()
    labels: tuple = ()
    # (name, particle index, component, polarity) sampled at the end.
    outputs: tuple = ()
    reader: Optional[int] = None


def _check_head_on(first, second):
    if (first.direction != second.direction or first.t != -second.t or
            abs(first.t) != 1):
        raise ValueError('Use opposite full-speed headings')
    delta = tuple(b-a for a,b in zip(first.position,second.position))
    if any(d and not v for d,v in zip(delta,first.direction)) or not any(
            d*v*first.t > 0 for d,v in zip(delta,first.direction)):
        raise ValueError('Aim both photons towards one another on the same line')


def head_on(first, second, *, html, duration=6):
    """Play two full-speed photons launched towards each other on one line.

    Each radius equals the current energy in playground units. The vector
    part of Q1 times conjugate(Q2) drives the pair force from first rim
    contact until separation. Distance only gates the interaction.
    """
    _check_head_on(first,second)
    trial = EncounterTrial('Head-on',first,second,driver='overlap',reach='rims')
    return export_encounters([trial],html=html,duration=duration)


def _encounter_cases(trials, duration, live=False):
    if not math.isfinite(duration) or duration <= 0:
        raise ValueError('Expected a positive finite duration')

    def prepare(p):
        if isinstance(p, Binding):
            p = p.prepare()
        if abs(p.t) != 1:
            raise ValueError('Use full-speed photons')
        return dict(position=p.position, energy=p.E, rate=p.t, hand=p.hand,
                    vector=(p.x,p.y,p.z), direction=tuple(p.t*v for v in p.direction))

    cases = []
    entries = trials.items() if isinstance(trials,dict) else ((None,t) for t in trials)
    for filename,trial in entries:
        if trial.driver not in ('overlap','relative','arrows','free','euler-heisenberg') or trial.reach not in ('centre','rims'):
            raise ValueError('Unknown encounter trial')
        if trial.driver in ('overlap','euler-heisenberg') and trial.reach != 'rims':
            raise ValueError('The overlap rule begins at first rim contact')
        if trial.driver == 'euler-heisenberg':
            if trial.field_fraction is None or not 0 < trial.field_fraction < 1:
                raise ValueError('Specify an incident field below the critical field')
        elif trial.field_fraction is not None:
            raise ValueError('Only the field solver takes a field fraction')
        if not isinstance(trial.label,str) or not trial.label.strip():
            raise ValueError('Give each trial a name')
        if not math.isfinite(trial.unit) or trial.unit <= 0:
            raise ValueError('Expected a positive time scale')
        incoming = [prepare(p) for p in (trial.first,trial.second,*trial.others)]
        if trial.labels and len(trial.labels) != len(incoming):
            raise ValueError('Expected one label per particle')
        for name,index,axis,sign in trial.outputs:
            if (not name or index not in range(len(incoming)) or
                    axis not in ('x','y','z') or sign not in (-1,1)):
                raise ValueError('Invalid spin detector')
        cases.append(dict(label=trial.label, incoming=incoming,
                          driver=trial.driver, range=trial.reach, duration=duration, unit=trial.unit))
        if trial.labels:
            cases[-1]['labels'] = trial.labels
        if trial.reader is not None:
            if trial.reader not in range(len(incoming)):
                raise ValueError('Invalid reader index')
            cases[-1]['reader'] = trial.reader
        elif trial.outputs:
            cases[-1]['reader'] = trial.outputs[0][1]
        if trial.field_fraction is not None:
            cases[-1]['fieldFraction'] = trial.field_fraction
        if filename is not None:
            cases[-1]['file'] = filename
    if not cases and not live:
        raise ValueError('Expected at least one trial')
    return cases


def measure_encounters(trials, *, duration, refinement=1):
    """Return final rays and detector values from the same integrator as playback."""
    if not math.isfinite(refinement) or refinement <= 0:
        raise ValueError('Expected positive refinement')
    trials = list(trials.values() if isinstance(trials,dict) else trials)
    config = dict(experiments=_encounter_cases(trials, duration), refinement=refinement)
    result = run(['node', str(_BRIDGE), json.dumps(config, allow_nan=False)],
                 check=True, capture_output=True, text=True)
    measurements = []
    for trial,rays in zip(trials,json.loads(result.stdout)):
        outputs = {}
        for name,i,axis,sign in trial.outputs:
            value = rays[i]['arrow']['xyz'.index(axis)]
            if not math.isfinite(value) or abs(value) < 1e-10:
                raise ValueError('Unresolved spin sign at output '+name)
            outputs[name] = int(value*sign > 0)
        measurements.append(dict(rays=rays,outputs=outputs))
    return measurements


def export_encounters(trials, *, html, duration, live=False):
    """Export a visual experiment with no sampled outputs.

    Each EncounterTrial supplies two or more prepared Photons, a direction source
    ('overlap', 'relative', 'arrows', 'free') and a range test ('centre', 'rims').
    The 'euler-heisenberg' driver uses the local electric displacement
    in the spatial part of N's quaternion pair force at each integration
    stage. field_fraction sets the larger incident field in critical-field
    units. Both rays use the same conversion from energy to field amplitude.
    A mapping of filenames to trials gives the picker stable identifiers.
    With live=True subsequent exports refresh an open local viewer.
    """
    path = Path(html).resolve()
    if path.suffix.lower() != '.html':
        raise ValueError('Use an .html output path')
    cases = _encounter_cases(trials, duration, live)
    config = dict(html=str(path), experiments=cases, readouts=any('reader' in t for t in cases), live=live)
    run(['node', str(_BRIDGE), json.dumps(config,allow_nan=False)], check=True)
    return path


# ToN.HurwitzSpectrum.catalogue in declaration order, doubled for exact lookup.
# Row numbers start at one. Divide the stored coordinates by two for the actual seed.
CATALOGUE = tuple(Hurwitz(*v) for v in json.loads(
    Path(__file__).with_name('catalogue.json').read_text()))


class MotionSample(NamedTuple):
    """t is elapsed local time. frame.t is the current signed rate."""
    t: float
    site: tuple
    frame: Frame
    energy: float
    arrow: tuple

    @property
    def E(self):
        return self.energy

    @property
    def Q(self):
        return Frame(self.energy*self.frame.t, *self.arrow)

    @property
    def angles(self):
        return _angles(self.frame.t, self.arrow)


class FeedbackSample(NamedTuple):
    """One observation with the memory value in effect at that instant."""
    elapsed: float
    motion: MotionSample
    bit: int


@dataclass(frozen=True)
class Particle:
    """A Hurwitz number, an energy and a starting site.

    Travel follows the ordered product of the spin tangent and the spin.
    The signed local rate t advances or reverses both in the same sample.
    """
    q: Hurwitz
    position: tuple = (0, 0, 0)
    E: float = 1
    label: str = field(default='', compare=False, repr=False)

    def __post_init__(self):
        if not math.isfinite(self.E) or self.E <= 0:
            raise ValueError('E must be positive and finite')
        if not isinstance(self.q, tuple) or len(self.q) != 4:
            raise ValueError('Expected one Hurwitz number (t, x, y, z)')
        object.__setattr__(self, 'q', Hurwitz(*self.q))
        p = tuple(self.position)
        if len(p) != 3 or not all(map(math.isfinite, p)):
            raise ValueError('Use three finite site coordinates')
        object.__setattr__(self, 'position', p)

    def _preparation(self):
        return dict(hurwitz=self.q, energy=self.E, position=self.position)

    def sample(self, *, until=4, every=1, start=0, html=None, readouts=True):
        """Use the same spin as playback. The label is only used for HTML titles."""
        if not math.isfinite(until) or until < 0:
            raise ValueError('Expected finite nonnegative duration')
        if not math.isfinite(every) or every <= 0:
            raise ValueError('Expected finite positive sampling interval')
        page = Path(html).resolve() if html is not None else None
        if page and page.suffix.lower() != '.html':
            raise ValueError('Use an .html output path')
        if not math.isfinite(start):
            raise ValueError('Expected finite local start time')
        config = dict(self._preparation(), start=start, until=until, every=every, **_viewer_options(readouts))
        if page:
            library = _symbol_preparations()
            label = self.label or str(tuple(self.q))
            library[label] = self._preparation()
            config.update(html=str(page), label=label, symbols=library)
        return list(_samples(config))


def _samples(config, *, memory=None):
    """Yield SDK readings as the bridge produces them, including open-ended runs."""
    with Popen(['node', str(_BRIDGE), json.dumps(config, allow_nan=False)],
               stdin=PIPE if memory is not None else None, stdout=PIPE) as process:
        try:
            for line in process.stdout:
                if memory is not None:
                    message = json.loads(line)
                    if message == 'read':
                        process.stdin.write(bytes([memory[0]]))
                        process.stdin.flush()
                    elif isinstance(message, dict):
                        memory[0] = message['write']
                    else:
                        elapsed, t, site, frame, arrow, bit = message
                        motion = MotionSample(t, tuple(site), Frame(*frame), config['energy'], tuple(arrow))
                        yield FeedbackSample(elapsed, motion, bit)
                elif 'hurwitz' in config:
                    t, site, frame, arrow = json.loads(line)
                    yield MotionSample(t, tuple(site), Frame(*frame), config['energy'], tuple(arrow))
                else:
                    t, x, y, site, h, frame, arrow = json.loads(line)
                    yield Sample(t, tuple(x), tuple(y), tuple(site), h, Frame(*frame),
                                 config['energy'], tuple(arrow))
            if process.wait():
                raise RuntimeError("The N renderer failed. See the Node error above.")
        finally:
            if process.poll() is None:
                process.terminate()


def stream(body, *, every, until=None, start=0):
    """Iterate the same readings as sample(). Omit until to let Python decide when to stop."""
    if not math.isfinite(start) or not math.isfinite(every) or every <= 0:
        raise ValueError('Expected finite start and positive finite interval')
    if until is not None and (not math.isfinite(until) or until < 0):
        raise ValueError('Expected finite nonnegative duration')
    return _samples(dict(body._preparation(), start=start, until=until, every=every))


@dataclass(frozen=True)
class Addition:
    """The + symbol is a returning pair with two fixed one-bit operands."""
    label: str = '+'

    def __call__(self, a, b):
        """Read the actual output of one orbit, including the carry bit."""
        from array import array
        from periodic import run as orbit

        if any(type(bit) is not int or bit not in (0,1) for bit in (a,b)):
            raise ValueError('The + construction expects two bits')
        words = array('Q',[a,b,3,0])
        for _ in orbit(words, cycles=1):
            pass
        if words[3] != 1 or words[2] == 3:
            raise RuntimeError('Expected one complete addition')
        return words[2]

    def prepare(self, words):
        """Bind the pair to input, output and pulse words supplied by the caller."""
        from periodic import half_adder
        return half_adder(words)

    def _preparation(self, cycles=3):
        from array import array
        from periodic import PERIOD
        cases = [self.prepare(array('Q',[a,b,0,0])) for a,b in [(0,1),(0,0),(1,0),(1,1)]]
        return dict(experiments=_encounter_cases(cases, duration=cycles*PERIOD))

    def export(self, html, *, cycles=3):
        page = Path(html).resolve()
        if page.suffix.lower() != '.html':
            raise ValueError('Use an .html output path')
        symbols = _symbol_preparations()
        active = symbols[self.label] if cycles == 3 else self._preparation(cycles)
        config = dict(**active, html=str(page), label=self.label, symbols=symbols)
        run(['node',str(_BRIDGE),json.dumps(config,allow_nan=False)],check=True)
        return page


# Symbols name the entire construction, including multi-particle encounters.
symbol_library = MappingProxyType({
    "σ": Particle(Hurwitz(1, 1, 0, 0), label="σ"),
    "γ": Particle(Hurwitz(1, *_SEED), label="γ"),
    "ω": Particle(Hurwitz(1, 1, 0, 0), label="ω"),
    "+": Addition(),
})


def _symbol_preparations():
    return {name: body._preparation() for name, body in symbol_library.items()}
