"""One increment in caller-owned memory per completed spin."""

from math import tau

from naturals import turns
from returns import prove_return
from symbols import γ


def increment(memory: bytearray):
    """Add one, carrying into the next byte only when necessary."""
    for i, digit in enumerate(memory):
        if digit < 255:
            memory[i] += 1
            return
        memory[i] = 0
    memory.append(1)


def run(body, memory: bytearray, *, until=None):
    """Count completed turns in either direction. Keep the low byte first."""
    for _ in turns(body, until=until):
        increment(memory)
        yield int.from_bytes(memory, 'little')


def returns_with_memory(proof, body, *, increase=0):
    """Check the return up to a proposed increase in the counter."""
    return proof.verifies(body) and abs(proof.turns[0]) == increase


if __name__ == '__main__':
    body = γ()
    memory = bytearray(1)
    print('Start', 0)
    for duration in (2*tau, 3*tau):
        print('Run', *run(body, memory, until=duration))
    proof = prove_return(body).repeat(5)
    print('Verified counter increase', returns_with_memory(
        proof, body, increase=int.from_bytes(memory, 'little')))
