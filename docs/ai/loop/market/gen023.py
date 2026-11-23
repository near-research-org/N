"""Round 023 populations. Numeral style from gen_pop.py (() is 1)."""
import sys
from gen_pop import num
def pop(tick=(3, 30), qreel=(2, 20), plus=(1, 20), times=None):
    out = []
    for n in range(tick[0], tick[1] + 1):
        out.append((f't.tick.{n}', f'tick({num(n)})'))
    for n in range(qreel[0], qreel[1] + 1):
        q = num(n)
        out.append((f't.qreel.q{n}', f'qreel({q}, (), ck({q}, {q}), (tw(ck({q}, {q}), pos)))'))
    for n in range(plus[0], plus[1] + 1):
        out.append((f't.plus.{n}', f'eq(plus({num(n)}, {num(n)}), {num(2*n)})'))
    if times:
        for a in range(times[0], times[1] + 1):
            for b in range(times[0], times[1] + 1):
                out.append((f't.times.{a}x{b}', f'eq(times({num(a)}, {num(b)}), {num(a*b)})'))
    return out
def write(path, module, uses, items, header):
    with open(path, 'w') as f:
        f.write(f'-- {header}\nmodule {module}\nuses {uses}\n')
        for name, st in items:
            f.write(f'target {name}: |- {st}\n')
