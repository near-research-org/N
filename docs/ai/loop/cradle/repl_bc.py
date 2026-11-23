#!/usr/bin/env python3
"""A cradle world: bash arithmetic, through bc. It speaks in expressions, one tick at a time, like the others.

    python3 -B loop/cradle/repl_bc.py LOGFILE

At home it says 1. Every tick it takes the expressions the baby wrote (lines E = V, each one the world said
before) and answers with every expression its operations make from two of them, a + b, a - b, a * b and
a ^ b, each with the value bc computes for it: (E1)+(E2) = V. bc is the only arithmetic in the world. One
rail: a power is only taken when its exponent is between 0 and 64, so bc never runs away. Every whole number
from 1 to 10^6 the world reaches for the first time is noted in LOGFILE (the baby never sees that note).
Ticks: a 4-byte length, then the tick's bytes, each way.
"""
import itertools, os, subprocess, sys
inp, out = sys.stdin.buffer, sys.stdout.buffer
logf = open(sys.argv[1], 'a')
bc = subprocess.Popen(['bc'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1,
                      env={**os.environ, 'BC_LINE_LENGTH': '0'})
said = {}                                  # text -> (expression, value) for everything the world has said
reached = set()


def value(expr):
    bc.stdin.write(expr + '\n'); bc.stdin.flush()
    return int(bc.stdout.readline().strip())


def answer(items):
    if not items:
        got = [('1', 1)]
    else:
        got = []
        for (e1, v1), (e2, v2) in itertools.product(items, repeat=2):
            for op in '+-*^':
                if op == '^' and not 0 <= v2 <= 64:
                    continue
                e = f'({e1}){op}({e2})'
                got.append((e, value(e)))
    lines, now = [], set()
    for e, v in got:
        text = f'{e} = {v}'
        if text in now:
            continue
        now.add(text)
        said[text] = (e, v)
        if 1 <= v <= 10 ** 6 and v not in reached:
            reached.add(v)
            logf.write(f'{v}\n'); logf.flush()
        lines.append(text)
    return '\n'.join(lines)


def send(msg):
    data = msg.encode()
    out.write(len(data).to_bytes(4, 'big') + data); out.flush()


def tick():
    n = inp.read(4)
    if len(n) < 4:
        return None
    return inp.read(int.from_bytes(n, 'big'))


send(answer([]))                           # home
while True:
    got = tick()
    if got is None:
        break
    items, distinct = [], set()
    for text in got.decode().split('\n'):
        if text in said and text not in distinct:
            distinct.add(text); items.append(said[text])
    send(answer(items))
