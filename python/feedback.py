"""Feed one bit of caller-owned RAM back into the motion of γ."""

from math import isfinite, pi
from pathlib import Path

from n import Hurwitz, _samples, _symbol_preparations
from symbols import γ


def flipper(memory: bytearray, *, E=pi/2, until=4, every=0.25, html=None):
    """Read memory[0] on each tick and immediately after a direction crossing.

    Directions are rays in the x-z plane. The sample interval only controls
    observation. The standalone viewer starts with its own copy of the bit.
    """
    if not isinstance(memory, bytearray) or not memory or memory[0] not in (0, 1):
        raise ValueError('Expected a bytearray with a 0 or 1 in the first byte')
    if not isfinite(until) or until < 0 or not isfinite(every) or every <= 0:
        raise ValueError('Expected finite nonnegative duration and positive sampling interval')
    southwest, northwest = (-1, -1), (-1, 1)
    states = (
        dict(rate=+1, target=southwest, write=1),
        dict(rate=-1, target=northwest, write=0),
    )
    bit = memory[0]
    x, z = states[1-bit]['target']
    body = γ(Hurwitz(states[bit]['rate'], x, 0, z), E=E)
    setup = dict(body._preparation(), feedback=dict(bit=bit, states=states))
    config = dict(setup, until=until, every=every)
    if html is not None:
        page = Path(html).resolve()
        if page.suffix.lower() != '.html':
            raise ValueError('Use an .html output path')
        label = 'γ · feedback'
        config.update(html=str(page), label=label, symbols={label: setup, **_symbol_preparations()})
    return list(_samples(config, memory=memory))


if __name__ == '__main__':
    ram = bytearray([1])
    for elapsed, motion, bit in flipper(ram, every=0.5, html=Path(__file__).with_suffix('.html')):
        print(elapsed, motion.frame, 'bit', bit)
