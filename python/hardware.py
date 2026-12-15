"""Optional host I/O on ordinary SDK particles. No device state enters the force."""

import json
import math
import struct
from dataclasses import dataclass, replace
from subprocess import PIPE, Popen
from typing import Callable, Optional


@dataclass(frozen=True)
class Reading:
    """A sample boundary in observer time. arrow is the unit spin."""
    index: int
    elapsed: float
    site: tuple
    direction: tuple
    arrow: tuple
    energy: float
    t: float
    hand: Optional[int]


def _always(sample):
    return True


@dataclass(frozen=True)
class _Clock:
    source: object
    index: int
    rate: Callable
    start: Optional[Callable]
    when: Optional[Callable]

    def word(self):
        return self.source[self.index]


@dataclass(frozen=True)
class Binding:
    """A particle with optional host operations, carried separately from its state."""
    particle: object
    clock: Optional[_Clock] = None
    outputs: tuple = ()

    def read(self, source, index=0, *, rate=None, start=None, when=None):
        """Map one source word to signed t or to an initial local spin time.

        Default reads happen at launch. A predicate allows another rate read
        before each matching interval. A live read never changes the site.
        """
        if start is not None and (rate is not None or when is not None):
            raise ValueError('An initial spin time can only be read at launch')
        if self.clock:
            raise ValueError('Only one input can drive the local clock')
        return replace(self, clock=_Clock(source,index,rate or float,start,when))

    def write(self, target, index, value, *, when=_always):
        """Write value(reading) to a word at each matching observation."""
        def store(sample):
            target[index] = value(sample)
        return self.execute(store, when=when)

    def execute(self, instruction, *, when=_always):
        """Call a Python or native operation with a reading when its predicate holds."""
        return replace(self, outputs=self.outputs+((when,instruction),))

    def launch(self):
        """Resolve a single input read. Return the body and a local phase offset."""
        from n import Particle
        body,clock = self.particle,self.clock
        if not clock or clock.when is not None:
            return body,0
        if clock.start is not None:
            offset = clock.start(clock.word())
            if not math.isfinite(offset):
                raise ValueError('Expected a finite launch time')
            return body,offset
        rate = clock.rate(clock.word())
        if isinstance(body, Particle):
            return replace(body, q=(rate,*body.q[1:])),0
        return replace(body, t=rate),0

    def prepare(self):
        """Prepare a photon for contact at its original launch site."""
        from n import Particle, Photon
        body,offset = self.launch()
        if isinstance(body,Particle):
            body = Photon(-1,body.E,*body.q,position=body.position)
        if offset == 0:
            return body
        # Only the spin is sampled. Neither the site nor the direction of
        # travel is copied from a translated free trajectory.
        arrow = body.sample(start=offset,until=0)[0].arrow
        scale = math.hypot(body.x,body.y,body.z)/body.E
        x,y,z = (v*scale for v in arrow)
        return replace(body, x=x, y=y, z=z)

    @property
    def live(self):
        return self.clock is not None and self.clock.when is not None

    def next_rate(self, sample):
        if self.live and self.clock.when(sample):
            return self.clock.rate(self.clock.word())
        return sample.t


def bind(body):
    """Attach read, write and execute to a Particle or Photon without changing it."""
    from n import Particle, Photon
    if isinstance(body, Binding):
        return body
    if not isinstance(body,(Particle,Photon)):
        raise TypeError('Expected a Particle or Photon')
    return Binding(body)


def run_io(subject, *, steps, interval, refinement=1):
    """Yield a tuple of readings per observation, including launch and final state.

    interval is measured in Planck ticks, independent of viewer speed. At
    each boundary the SDK emits all effects in particle and registration
    order, then reads rates for the next interval. No implicit memory bus
    connects the particles. A closed iterator stops the live bridge.
    """
    from n import EncounterTrial, _BRIDGE, _encounter_cases
    if type(steps) is not int or not 0 <= steps < 2**53:
        raise ValueError('Expected a nonnegative whole number of intervals')
    if any(not math.isfinite(v) or v<=0 for v in (interval,refinement)):
        raise ValueError('Expected a finite positive interval and refinement')
    io = dict(steps=steps,interval=interval,refinement=refinement)
    if isinstance(subject,EncounterTrial):
        ports = tuple(bind(p) for p in (subject.first,subject.second,*subject.others))
        io['trial'], = _encounter_cases([subject],duration=interval)
    else:
        ports = (bind(subject),)
        body,start = ports[0].launch()
        io['body'] = dict(body._preparation(), start=start)
    io['live'] = any(p.live for p in ports)
    args = ['node',str(_BRIDGE),json.dumps(dict(io=io),allow_nan=False)]
    with Popen(args, stdin=PIPE, stdout=PIPE) as process:
        try:
            for i,line in enumerate(process.stdout):
                samples = tuple(Reading(i,i*interval,tuple(r['site']),tuple(r['direction']),
                                        tuple(r['arrow']),r['energy'],r['rate'],r.get('hand'))
                                for r in json.loads(line))
                for port,sample in zip(ports,samples):
                    for condition,action in port.outputs:
                        if condition(sample):
                            action(sample)
                yield samples
                if io['live'] and i < steps:
                    rates = [p.next_rate(s) for p,s in zip(ports,samples)]
                    if not all(math.isfinite(t) for t in rates):
                        raise ValueError('Non-finite clock rate')
                    if 'trial' in io and any(abs(t)!=1 for t in rates):
                        raise ValueError('Contact requires full-speed particles')
                    process.stdin.write(struct.pack('<'+'d'*len(rates),*rates))
                    process.stdin.flush()
            if process.wait():
                raise RuntimeError('Particle I/O failed')
        finally:
            if process.poll() is None:
                process.terminate()
