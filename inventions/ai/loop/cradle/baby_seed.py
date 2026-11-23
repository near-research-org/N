#!/usr/bin/env python3
"""The baby as the math states it (lib/time.n, S1 and S2), playing against one world.

    GOAL=drawn.bal python3 -B loop/cradle/baby_seed.py OUT        seeded arm (the world says the goal first)
    python3 -B loop/cradle/baby_seed.py OUT                       unseeded arm

- The flower of tick t is what the world answered at tick t. Tick one is home: the world speaks first.
- S1: at tick T every born center whose period divides T comes home (with depth); the baby writes the merge
  of what came home, in birth order.
- S2: where nothing comes home, a center is born at T. It draws the flower of tick K, where K is the number
  of births so far plus one: the k-th birth draws the whole flower of tick k.
Nothing is random and nothing is chosen. The world (loop/cradle/repl_n_goal.py) is the rails; the flowers
are separated by a blank line so the world can take from each in turn.
Ticks go to the world in blocks (see below). Stops at TICKS ticks, LIMIT seconds, or when the baby or the world uses more than MAXMB megabytes.
OUT/GROWTH.txt: one line every EVERY ticks.
"""
import array, os, resource, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
out = sys.argv[1]
os.makedirs(out, exist_ok=True)
EVERY, TICKS = int(os.environ.get('EVERY', 1000)), int(os.environ.get('TICKS', 10 ** 9))
SECONDS, MAXMB = float(os.environ.get('LIMIT', 1e15)), int(os.environ.get('MAXMB', 3000))
log = os.path.join(out, 'made.txt')
world = subprocess.Popen([sys.executable, '-B', os.path.join(HERE, os.environ.get('WORLDSCRIPT', 'repl_n_goal.py')), log],
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=open(os.path.join(out, 'world.err'), 'w'))


def exact(k):
    got = b''
    while len(got) < k:
        chunk = world.stdout.read(k - len(got))
        if not chunk:
            raise SystemExit('the world closed')
        got += chunk
    return got


texts = []                               # line number -> the line's text (the world numbers lines as it says them)
SEP = 0xFFFFFFFF                         # between flowers in what the baby sends


def answer():
    """One answer from the world: the lines it says for the first time, then the answer as line numbers."""
    for _ in range(int.from_bytes(exact(4), 'big')):
        texts.append(exact(int.from_bytes(exact(4), 'big')))
    n = int.from_bytes(exact(4), 'big')
    return tuple(array.array('I', exact(4 * n)))


def block(datas):
    """Send a block of ticks; the world answers each, in order."""
    world.stdin.write(len(datas).to_bytes(4, 'big') + b''.join(len(d).to_bytes(4, 'big') + d for d in datas))
    world.stdin.flush()
    return [answer() for _ in datas]


frames = [None]                          # frames[t]: the flower of tick t (what the world answered), as line numbers
same = {}                                # each distinct flower is kept once; most ticks repeat one


def keep(ans):
    frames.append(same.setdefault(ans, ans))


def text(flowers):
    return b'\n\n'.join(b'\n'.join(texts[x] for x in f) for f in flowers)


def rss_mb(pid):
    try:
        return int(subprocess.run(['ps', '-o', 'rss=', '-p', str(pid)], capture_output=True, text=True).stdout) // 1024
    except ValueError:
        return 0


keep(answer())                           # tick one: home
periods, drawn = [], {}
t0, T, why = time.time(), 1, 'ticks'
growth = open(os.path.join(out, 'GROWTH.txt'), 'a')
babble = open(os.path.join(out, 'BABBLE.txt'), 'a')   # what it says and what it hears, every EVERY ticks
heard, fresh, newest = set(), 0, None
BLOCK = int(os.environ.get('BLOCK', 20000))


def short(b, n=240):
    s = b.decode('utf-8', 'replace').replace('\n\n', ' ‖ ').replace('\n', ' | ')
    return s if len(s) <= n else s[:n] + '…'


while T < TICKS and why == 'ticks':
    # A block of ticks T+1 .. T+B. Every birth in it draws the flower of a tick K no later than T (K is the birth
    # count, far below T), so the whole block is known before the world answers any of it.
    B = 1 if T < 64 else min(BLOCK, T // 2, TICKS - T)
    wrote, births = [], []
    for t in range(T + 1, T + B + 1):
        home, m = [], t
        for p in periods:                # S1: who comes home at t (the depth only repeats a flower)
            if p * p > m:
                break
            if m % p == 0:
                while m % p == 0:
                    m //= p
                home.append(drawn[p])
        if m > 1 and m != t:
            home.append(drawn[m])
        if not home:                     # S2: a center is born at t and draws the flower of tick K
            K = len(periods) + 1
            assert K <= T, (K, T)
            periods.append(t); drawn[t] = frames[K]
            home = [drawn[t]]
        fl = [f for f in home if f]
        wrote.append(fl); births.append(len(periods))
    msgs = []
    for fl in wrote:
        nums = array.array('I')
        for j, f in enumerate(fl):
            if j:
                nums.append(SEP)
            nums.extend(f)
        msgs.append(nums.tobytes())
    for i, ans in enumerate(block(msgs)):
        t = T + 1 + i
        keep(ans)
        for x in ans:
            if x not in heard:
                heard.add(x); fresh += 1; newest = x
        if t % EVERY == 0:
            fl = wrote[i]
            babble.write(f"tick {t}: said {sum(len(f) for f in fl) + max(0, len(fl) - 1) if fl else 1} lines: {short(text(fl))}\n"
                         f"    heard {fresh} new in the last {EVERY} ticks ({len(heard)} distinct in all); newest: {short(texts[newest] if newest is not None else b'')}\n")
            babble.flush(); fresh = 0
            made = [l for l in (open(log).read().split('\n') if os.path.exists(log) else []) if l and int(l.split('\t')[0]) <= t]
            proved = {l.split('\t')[1] for l in made if l.endswith('proved')}
            cond = {l.split('\t')[1] for l in made if l.endswith('conditional')} - proved
            goal = '; '.join(l for l in (open(log + '.goal').read().strip().split('\n') if os.path.exists(log + '.goal') else [])
                             if l and int(l.split('\t')[0]) <= t)
            mb_b = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // (1 << 20)
            mb_w = rss_mb(world.pid)
            growth.write(f"tick {t}: {births[i]} births; theorems proved {sorted(proved)}, only conditional "
                         f"{sorted(cond)}; goal [{goal}]; {time.time() - t0:.0f}s; baby {mb_b}MB world {mb_w}MB\n")
            growth.flush()
            if time.time() - t0 > SECONDS and why == 'ticks':
                why = 'time limit'
            if max(mb_b, mb_w) > MAXMB:
                why = 'memory'
    T += B
growth.write(f"stopped at tick {T} ({why})\n")
world.kill()
