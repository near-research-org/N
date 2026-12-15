"""One continuous encounter supplies the arithmetic alphabet for Bend 2."""

from array import array
from dataclasses import dataclass, replace
from itertools import product
from math import isfinite
from pathlib import Path
from shutil import copytree
from subprocess import run
from tempfile import TemporaryDirectory

from n import EncounterTrial, run_io
from periodic import ENERGY, PERIOD, check_bracket, half_adder, residual


BEND = Path(__file__).resolve().parents[1] / 'bend'
INPUTS = tuple(product(range(2), repeat=2))
SPACING = 8
CHECKS = ('adder', 'math', 'volume', 'primes', 'flow', 'analytic', 'rh', 'examples')


class _Cell(array):
    """Count actual detector writes separately from the other spin's pulse."""
    writes = 0

    def __setitem__(self, index, value):
        if index == 2:
            self.writes += 1
        super().__setitem__(index, value)


@dataclass(frozen=True)
class Turn:
    outputs: tuple
    error: float

    def __post_init__(self):
        if len(self.outputs) != len(INPUTS) or any(
                type(word) is not int or not 0 <= word <= 2 for word in self.outputs):
            raise ArithmeticError('Invalid half-adder observation')
        if not isfinite(self.error) or not 0 <= self.error <= 1e-7:
            raise ArithmeticError(f'Loss of closure: {self.error}')

    def half(self, a, b):
        """Select a channel by its two input bits, returning low and high wires."""
        value = self.outputs[INPUTS.index((a, b))]
        return value & 1, value >> 1

    def column(self, a, b, carry):
        low, high = self.half(a, b)
        bit, extra = self.half(low, carry)
        out, overflow = self.half(high, extra)
        if overflow:
            raise ArithmeticError('Both carry wires fired in the same column')
        return bit, out

    def module(self):
        rows = (f'def b{a}{b}() -> Nat:\n  {v}n' for (a, b), v in zip(INPUTS, self.outputs))
        return 'import Base\n\n' + '\n\n'.join(rows) + '\n'


def turns(count):
    """Four copies run side by side in one field. No resets between turns."""
    if type(count) is not int or count < 1:
        raise ValueError('Expected a positive number of turns')
    if not check_bracket() or SPACING - PERIOD <= 2 * ENERGY:
        raise ArithmeticError('The return and separation bounds are required')
    memory = [_Cell('Q', [a, b, 3, 0]) for a, b in INPUTS]
    ports = []
    for i, words in enumerate(memory):
        pair = half_adder(words)
        for port in (pair.first, pair.second):
            body = port.particle
            x, y, z = body.position
            moved = replace(body, position=(x + i * SPACING, y, z))
            ports.append(replace(port, particle=moved))
    trial = EncounterTrial('+', *ports[:2], others=tuple(ports[2:]), driver='overlap', reach='rims')
    samples = 128
    # encounterSteps uses the square of total energy. Four separated pairs
    # at 1/4 refinement receive as many substeps as one pair at 4.
    flight = run_io(trial, steps=count*samples, interval=PERIOD/samples, refinement=.25)
    received = 0
    for i, state in enumerate(flight):
        if len(state) != len(ports):
            raise ArithmeticError('Incomplete state')
        if not all(isfinite(x) for s in state for x in
                   (*s.site, *s.direction, *s.arrow, s.t, s.energy)):
            raise ArithmeticError('Invalid particle state')
        if i == 0:
            start = state
        elif i % samples == 0:
            received += 1
            if any(row.writes != received or row[3] != received for row in memory):
                raise ArithmeticError('Missing or invalid detector pulse')
            yield Turn(tuple(row[2] for row in memory), residual(start, state))
    if received != count:
        raise ArithmeticError('Incomplete flight')


def streaming_add(a, b):
    """Read one binary column per turn, carrying the previous output forward."""
    if any(type(n) is not int or n < 0 for n in (a, b)):
        raise ValueError('Expected natural operands')
    width = max(a.bit_length(), b.bit_length(), 1)
    result = carry = 0
    for i, turn in enumerate(turns(width)):
        bit, carry = turn.column((a >> i) & 1, (b >> i) & 1, carry)
        result |= bit << i
    return result | (carry << width)


def verify(turn, source=BEND):
    """Recheck the actual measurements in an isolated copy of the library."""
    with TemporaryDirectory() as directory:
        library = copytree(source, Path(directory)/'bend')
        recorded = library/'adder'/'observed.bend'
        previous = recorded.read_text()
        recorded.write_text(turn.module())
        for name in CHECKS:
            entry = library/name/'check.bend'
            if not entry.is_file():
                raise ArithmeticError(f'Missing check for {name}')
            result = run(['bend', str(entry), '--verdict'], capture_output=True, text=True)
            if result.returncode or 'ALL PROOFS CHECK' not in result.stdout.splitlines():
                raise ArithmeticError(f'{entry.parent.name} failed\n{result.stdout}{result.stderr}')
            print(entry.relative_to(library), 'checked')
        for name in ('analytic', 'volume'):
            sample = library/name/'samples.bend'
            result = run(['bend', str(sample)], capture_output=True, text=True)
            if result.returncode or result.stdout.strip() != 'True{}':
                raise ArithmeticError(f'{name} sample failed\n{result.stdout}{result.stderr}')
            print(sample.relative_to(library), 'matched at runtime')
        if previous != turn.module():
            raise ArithmeticError('Recorded inputs differ from the current flight')


if __name__ == '__main__':
    first, second = turns(2)
    if first.outputs != second.outputs:
        raise ArithmeticError('The output changed after a return')
    print('Spin readings', first.outputs, 'maximum return error', max(first.error, second.error))
    verify(first)
