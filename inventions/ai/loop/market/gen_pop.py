"""Write the graded target population for exp 1 / exp 2."""
import sys, os
def num(n):  # tick n: () is 1
    s = '()'
    for _ in range(n - 1): s = '(' + s + ')'
    return s
def pop():
    out = []
    for n in range(3, 21):
        out.append((f't.tick.{n}', 'tick', n, f'tick({num(n)})'))
    for n in range(2, 15):
        q = p = num(n)
        out.append((f't.qreel.q{n}', 'qreel', n, f'qreel({q}, (), ck({q}, {p}), (tw(ck({q}, {p}), pos)))'))
    for n in range(1, 11):
        out.append((f't.plus.{n}', 'plus', n, f'eq(plus({num(n)}, {num(n)}), {num(2*n)})'))
    return out
if __name__ == '__main__':
    path, module, uses = sys.argv[1], sys.argv[2], sys.argv[3]
    with open(path, 'w') as f:
        f.write(f'-- Graded population: tick ladder 3..20, qreel.start at clocks 2..14, plus a+a 1..10.\n')
        f.write(f'module {module}\nuses {uses}\n')
        for name, fam, n, st in pop():
            f.write(f'target {name}: |- {st}\n')
