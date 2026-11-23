#!/usr/bin/env python3
"""The baby: N1's movie (lib/time.n, lib/play.n) playing against a world (loop/cradle/repl.py), unsupervised.

    python3 -B loop/cradle/baby.py OUT [DATABASE PREFIX]          the Metamath world (loop/cradle/repl.py)
    WORLD=repl_n.py python3 -B loop/cradle/baby.py OUT          N1's own world (loop/cradle/repl_n.py)
    WORLDS=repl.py:DB:PREFIX,repl_n.py,repl_bc.py ... baby.py OUT   several worlds at once (merged)

Every tick the baby writes bytes into the world and the world answers that tick. Nothing is random and
nothing is chosen: the baby is the birth rule, and that is the learning algorithm.
- What it sees: the world answers in expressions, one per line. Every expression it has not seen before
  joins what it has seen, in the order it saw them.
- Tick one is home. The world speaks first; the baby has nothing yet.
- S1, the tick. Every center clicks once. A center comes home when its period divides the tick, d times when
  its period to the d divides it (the carries, the depth). What comes home is merged, with depth, and that
  flower is what the baby writes this tick: the expressions of its centers, each as many times as it came home.
- S2, the birth. Where nothing comes home, a center is born. Its period is that tick, the tick it was born
  at; it waits that many ticks between its returns. It draws the flower of the birth count: the k-th birth
  draws the k-th expression it ever saw. It comes home at once.
So every expression the world ever shows is born in the order it was seen, the k-th as the k-th prime, and
the movie brings every combination of births home exactly once, in the order of the ticks (the Euler product).
The world (the rails) can be replaced without changing any of this.
OUT/GROWTH.txt: ticks, births, expressions seen, how many of the library's theorems the world was led to make
(the world notes that; the baby never sees it), and the newest expression.
"""
import os, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
out = sys.argv[1]
world_args = sys.argv[2:4]
EVERY = int(os.environ.get('EVERY', 1000))
os.makedirs(out, exist_ok=True)
log = os.path.join(out, 'rediscovered.txt')
WORLD = os.environ.get('WORLD', 'repl.py')            # which world the cradle opens onto (the rails)
# WORLDS=script[:database:prefix],... opens the cradle onto several worlds at once: the same baby, more senses.
specs = [w.split(':') for w in os.environ['WORLDS'].split(',')] if os.environ.get('WORLDS') else [[WORLD] + world_args]
worlds = []
for j, spec in enumerate(specs):
    tag = '' if len(specs) == 1 else f'.{j}.{os.path.basename(spec[1]) if len(spec) > 1 else spec[0]}'
    worlds.append(subprocess.Popen([sys.executable, '-B', os.path.join(HERE, spec[0]), log + tag] + spec[1:3],
                                   stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, bufsize=0))


def exact(k, world):
    got = b''
    while len(got) < k:
        chunk = world.stdout.read(k - len(got))
        if not chunk:
            raise SystemExit('the world closed')
        got += chunk
    return got


def tick(data):
    """One tick: the baby's bytes go to every world; their answers come back, in the worlds' order."""
    heard = []
    for world in worlds:
        if data is not None:
            world.stdin.write(len(data).to_bytes(4, 'big') + data)
    for world in worlds:
        heard.append(exact(int.from_bytes(exact(4, world), 'big'), world))
    return b'\n'.join(h for h in heard if h)


seen, known = [], set()                  # every expression seen, in the order seen


def see(answer):
    for e in answer.split(b'\n'):
        if e and e not in known:
            known.add(e); seen.append(e)


see(tick(None))                          # tick one: home
periods, drawn = [], {}                  # the centers in birth order: period -> the expression it draws
t0, T = time.time(), 1
while True:
    T += 1
    home, m = [], T
    for p in periods:                    # S1: who comes home at T, and how deep
        if p * p > m:
            break
        d = 0
        while m % p == 0:
            m //= p; d += 1
        if d:
            home.append((drawn[p], d))
    if m > 1 and m != T:                 # the one period left over, above the square root
        home.append((drawn[m], 1))
    if not home:                         # S2: nothing comes home, so a center is born at T
        k = len(periods)
        e = seen[k] if k < len(seen) else b''
        periods.append(T); drawn[T] = e
        home = [(e, 1)]
    flower = b'\n'.join(e for e, d in home for _ in range(d) if e)
    see(tick(flower))
    if T % EVERY == 0:
        import glob
        made, home = set(), set()
        for f in glob.glob(log + '*'):
            (home if f.endswith('.home') else made).update(open(f).read().split())
        with open(os.path.join(out, 'GROWTH.txt'), 'a') as f:
            f.write(f"tick {T}: {len(periods)} births, {len(seen)} expressions seen; the library's theorems: "
                    f"{len(home)} are its axioms, {len(made - home)} composed ({time.time() - t0:.0f}s); "
                    f"newest: {seen[-1][:80].decode('utf-8', 'replace')}\n")
