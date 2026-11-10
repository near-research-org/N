"""Press play (untrusted): run the movie of lib/play.n for N ticks and write it as N1 proofs.

Every frame is a line of one derivation, from play.start through play.click, S1's clicks, and play.home or
play.birth at each tick; the kernel checks every step. It then reads three things off the frames:
  counting        the flower the movie draws at tick n is the numeral n (the flower of n)
  multiplication  for m·n ≤ N, merging the flowers drawn at m and n gives the flower drawn at m·n
                  (checked by the kernel as eq((F_m* F_n*), F_mn), proved by eq.refl: one placement)
  the pull        at every tick it is exactly home (one pos left over); the law for every frame is
                  play.n's pull.home, by the movie's own induction
Writes lib/movie.n (the frame at tick N and the merges as theorems). Usage: python3 -B tactics/play.py 30
"""
import os
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
from kernel import P, app, show          # noqa: E402

A_ = lambda name: ('A', name)
NIL = A_('nil')
E = P([])


def clock(W, B, G):
    return app('clock', [W, B, G])


def dig_parts(G):
    from kernel import unapp
    return unapp(G)[1]


def dsg(F):
    return ('F', 'dsg', (F,))


def run(N, roll=False):
    lines = []
    counter = iter(range(1, 10**9))

    def emit(rule, sub, refs=()):
        lab = f"m{next(counter)}"
        lines.append((lab, rule, sub, list(refs)))
        return lab

    frames = {}                                   # tick chain -> (label, F, Cs placement, K, A)
    T, F, clocks, K, Acc = E, E, [], E, P([A_('pos')])
    frames[T] = (emit('play.start', {}), F, P([]), K, Acc)
    order = [T]
    rolls = {}                                    # tick chain -> (tmert label, M, reel label, R, X)
    if roll:
        rolls[T] = (emit('tm.one', {}), P([A_('pos')]), emit('reel.one', {}), A_('r1'), P([A_('pos')]),
                    emit('cls.one', {}), P([A_('pos')]), E,
                    emit('cls3.one', {}), A_('t1'), E, P([A_('pos')]), E)

    def inc(W, B, G):
        if G == NIL:
            lab = emit('S1.inc.top', {'W': W, 'B': B})
            return app('dig', [P([E]), NIL]), [], lab
        D, R = dig_parts(G)
        if D == B:
            G2r, Wsr, lr = inc(W, B, R)
            lab = emit('S1.inc.carry', {'W': W, 'B': B, 'R': R, 'R2': G2r, 'Ws': list(Wsr)}, [lr])
            return app('dig', [E, G2r]), Wsr + [W], lab
        ld = emit('distinct', {'A': D, 'B': B})
        lab = emit('S1.inc.step', {'D': D, 'B': B, 'W': W, 'R': R}, [ld])
        return app('dig', [P([D]), R]), [], lab

    for t in range(2, N + 1):
        cur = frames[T][0]
        cs = list(clocks)
        la = emit('play.click', {'T': T, 'F': F, 'Cs': [clock(*c) for c in cs], 'K': K, 'A': Acc}, [cur])
        done, petals, remaining = [], [], list(cs)
        while remaining:
            W, B, G = remaining.pop()
            G2, Ws, li = inc(W, B, G)
            la = emit('S1.adv.one', {'T': T, 'Ds': [clock(*d) for d in done], 'Cs': [clock(*r) for r in remaining],
                                     'W': W, 'B': B, 'G': G, 'Ps': list(petals), 'K': K, 'G2': G2, 'Ws': list(Ws)},
                      [la, li])
            done.append((W, B, G2))
            petals += Ws
        lp = emit('S1.adv.end', {'T': T, 'Ds': [clock(*d) for d in done], 'Ps': list(petals), 'K': K}, [la])
        Cs_now = [clock(*c) for c in cs]
        if petals:
            G = P(petals)
            NewAcc = P([('U', Acc), ('U', dsg(G))])
            cur = emit('play.home', {'T': T, 'F': F, 'Cs': Cs_now, 'K': K, 'A': Acc, 'Q': petals[0], 'Ps': petals[1:],
                                     'Ds': [clock(*d) for d in done]}, [cur, lp])
            T, F, clocks, Acc = P([T]), G, done, NewAcc
        else:
            lk, Wf, Cs_k, J, B_k = frames[K]
            G = P([Wf])
            NewAcc = P([('U', Acc), ('U', dsg(G))])
            newc = (Wf, P([T]), app('dig', [E, app('dig', [P([E]), NIL])]))
            cur = emit('play.birth', {'T': T, 'F': F, 'Cs': Cs_now, 'K': K, 'A': Acc, 'Ds': [clock(*d) for d in done],
                                      'W': Wf, 'Es': Cs_k, 'J': J, 'B': B_k}, [cur, lp, lk])
            T, F, clocks, K, Acc = P([T]), G, done + [newc], P([K]), NewAcc
        frames[T] = (cur, F, P([clock(*c) for c in clocks]), K, Acc)
        if roll:
            prev = order[-1]
            lm, M, lr, R, X, lc, G1, G3, l3, R3, H0, H1, H2 = rolls[prev]
            fr = frames[T]
            NewM = P([('U', M), ('U', ('F', 'mu', (F,)))])
            lm2 = emit('tm.next', {'T': prev, 'M': M, 'F': F, 'Cs': fr[2], 'K': fr[3], 'A': fr[4]}, [lm, cur])
            R2 = NEXT4[R]
            lnx = emit('nx.' + R[1][1], {})
            NewX = P([('U', X), ('U', ('F', 'tw4', (R2, ('F', 'mu', (F,)))))])
            lr2 = emit('reel.next', {'T': prev, 'R': R, 'X': X, 'R2': R2, 'F': F, 'Cs': fr[2], 'K': fr[3], 'A': fr[4]},
                       [lr, lnx, cur])
            mu = ('F', 'mu', (F,))
            G1n = P([('U', G1), ('U', mu)]) if R2[1] == 'r1' else G1
            G3n = P([('U', G3), ('U', mu)]) if R2[1] == 'r3' else G3
            lc2 = emit('cls.' + R2[1], {'T': prev, 'R': R, 'G1': G1, 'G3': G3, 'F': F, 'Cs': fr[2], 'K': fr[3], 'A': fr[4]},
                       [lc, lnx, cur])
            R3n = NEXT3[R3]
            ln3 = emit('nx3.' + R3[1][1], {})
            Hs = {'t0': H0, 't1': H1, 't2': H2}
            Hs[R3n[1]] = P([('U', Hs[R3n[1]]), ('U', mu)])
            l3n = emit('cls3.' + 'r' + R3n[1][1], {'T': prev, 'R': R3, 'G0': H0, 'G1': H1, 'G2': H2, 'F': F, 'Cs': fr[2],
                                                    'K': fr[3], 'A': fr[4]}, [l3, ln3, cur])
            rolls[T] = (lm2, NewM, lr2, R2, NewX, lc2, G1n, G3n, l3n, R3n, Hs['t0'], Hs['t1'], Hs['t2'])
        order.append(T)
    return frames, order, lines, rolls


NEXT3 = {('A', 't0'): ('A', 't1'), ('A', 't1'): ('A', 't2'), ('A', 't2'): ('A', 't0')}
NEXT4 = {('A', 'r0'): ('A', 'r1'), ('A', 'r1'): ('A', 'r2'), ('A', 'r2'): ('A', 'r3'), ('A', 'r3'): ('A', 'r0')}


def mu_value(F):
    """The arrow of a drawn flower, read off its petals: 0 if a birth repeats, else (-1)^(number of births)."""
    ps = list(F[1])
    return 0 if len(set(ps)) < len(ps) else (-1) ** len(ps)


def chi4(R):
    return {'r1': 1, 'r3': -1}.get(R[1], 0)


def main(N, write=True, roll=False, frames_path=None):
    sys.setrecursionlimit(max(10000, 20 * N))          # a tick is a chain: tick N is N placements deep
    from kernel import check_theorem
    from n import World
    from serial import brackets, numeral
    w = World(quiet=True)
    w.load('clock3' if roll else 'play')
    frames, order, lines, rolls = run(N, roll)
    last = order[-1]
    lab, F, Cs, K, Acc = frames[last]
    goal = app('frame', [last, F, Cs, K, Acc])
    if roll:
        lm, M, lr, R, X, lc, G1, G3, l3, R3, H0, H1, H2 = rolls[last]
        goal = app('cls3', [last, R3, H0, H1, H2])
    check_theorem('movie', [], goal, lines, w.rules)
    print(f"played {N} ticks: {len(lines)} steps, every frame checked by the N1 kernel")
    if roll:
        m = x = a = b = 0
        h = [0, 0, 0]
        print("the pulls the frames carry (read off the checked frames; an illustration, not a proof):")
        print("   tick   own M   rolled X   read 1: a   read 3: b   energy (a+b)^2+(a-b)^2 = 2a^2+2b^2   sqrt(tick)"
              "   3-clock readings   energies of its 3 rhythms (sum = 3 x readings)")
        marks = {10, 20, 50, 100, 200, 300, 500, 1000}
        for i, t in enumerate(order):
            n = i + 1
            Fn = frames[t][1]
            m += 1 if n == 1 else mu_value(Fn)
            v = 1 if n == 1 else mu_value(Fn)
            x += chi4(rolls[t][3]) * v
            a += v if rolls[t][3][1] == 'r1' else 0
            b += v if rolls[t][3][1] == 'r3' else 0
            h[n % 3] += v
            if n in marks or n == N:
                e = (a + b) ** 2 + (a - b) ** 2
                assert e == 2 * a * a + 2 * b * b
                g0, g1, g2 = h
                e0 = (g0 + g1 + g2) ** 2
                e1 = g0 * g0 + g1 * g1 + g2 * g2 - g0 * g1 - g1 * g2 - g0 * g2
                assert e0 + 2 * e1 == 3 * (g0 * g0 + g1 * g1 + g2 * g2)
                print(f"  {n:5d}   {m:+5d}   {x:+7d}   {a:+9d}   {b:+9d}   {e:12d}                          {n ** 0.5:6.1f}"
                      f"   {g0:+4d} {g1:+4d} {g2:+4d}     {e0:4d} {e1:4d} {e1:4d}")
    counted = all(frames[t][1] == numeral(i + 1) for i, t in enumerate(order))
    print(f"counting: the flower drawn at every tick 1..{N} is that tick's numeral: {counted}")
    flower = {i + 1: frames[t][1] for i, t in enumerate(order)}
    merges = []
    for m in range(2, N + 1):
        for n in range(m, N // m + 1):
            lhs = P([('U', flower[m]), ('U', flower[n])])
            steps = [('1', 'eq.refl', {'A': flower[m * n]}, [])]
            check_theorem(f'merge.{m}.{n}', [], app('eq', [lhs, flower[m * n]]), steps, w.rules)
            merges.append((m, n))
    print(f"multiplication: merging the flowers drawn at m and n gives the flower drawn at m·n, for all "
          f"{len(merges)} pairs with m·n ≤ {N}, each checked by the kernel (eq.refl)")
    for i, t in enumerate(order[:12]):
        print(f"  tick {i + 1:3d}  draws {brackets(frames[t][1])}")
    if frames_path:  # 2026-11-06: export every checked frame for the synced visual
        import json
        with open(frames_path, 'w') as fh:
            json.dump({"source": f"N1 kernel: play {N} (every frame checked)",
                       "frames": [{"tick": i + 1, "flower": brackets(frames[t][1])}
                                  for i, t in enumerate(order)]}, fh)
        print(f"frames written: {frames_path}")
    if write:
        out = ["-- Generated by tactics/play.py (untrusted): the movie of lib/play.n, pressed play for "
               f"{N} ticks. The kernel checks every step.",
               "-- movie.frame: the whole universe at the last tick, derived frame by frame from play.start.",
               "-- merge.M.N: the flower drawn at M·N is the merge of the flowers drawn at M and N.",
               "module movie", "uses play", ""]
        out.append(f"theorem movie.frame: |- {show(goal)}")
        out.append("proof")
        for l, rule, sub, refs in lines:
            vals = '; '.join(f"{k} := {('{' + ' '.join(show(x) for x in v) + '}') if isinstance(v, list) else show(v)}"
                             for k, v in sub.items())
            out.append(f"  {l}: {rule}" + (f" {{{vals}}}" if sub else '') + (f" ({', '.join(refs)})" if refs else ''))
        out.append("qed")
        out.append("")
        for m, n in merges:
            out.append(f"theorem merge.{m}.{n}: |- eq(({show(flower[m])}* {show(flower[n])}*), {show(flower[m * n])})")
            out.append("proof")
            out.append(f"  1: eq.refl {{A := {show(flower[m * n])}}}")
            out.append("qed")
            out.append("")
        open(os.path.join(HERE, 'lib', 'movie.n'), 'w').write('\n'.join(out) + '\n')
        print("wrote lib/movie.n")


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    main(int(args[0]) if args else 30, write='--roll' not in sys.argv, roll='--roll' in sys.argv)
