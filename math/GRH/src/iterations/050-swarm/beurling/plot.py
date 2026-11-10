"""Two panels from results_<X>.json: the walk L(x)/sqrt(x), and the chain-shift ratio."""
import json, sys
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

X = sys.argv[1] if len(sys.argv) > 1 else '100000000'
d = json.load(open(f'results_{X}.json'))
series = [('N', 'ℕ (integers)', '#2a78d6'),
          ('Ap(0.8)', 'A: zero at 0.8 (Poisson primes)', '#eb6834'),
          ('B(0.8,u0=1000)', 'B: ℕ minus thin primes > 1000, zero at 0.8', '#1baf7a'),
          ('D', 'D: doubled primes, no zeros right of 1/2', '#eda100')]
plt.rcParams.update({'font.size': 10, 'axes.edgecolor': '#999', 'axes.labelcolor': '#333',
                     'xtick.color': '#555', 'ytick.color': '#555'})
fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
for key, lab, col in series:
    c = d[key]['curve']
    xs = [r[0] for r in c]
    ax[0].plot(xs, [r[1] / r[0] ** 0.5 for r in c], color=col, lw=2, label=lab)
    sc = d[key]['shift_curve']
    ax[1].plot(xs[20:], [s / r[3] for s, r in zip(sc[20:], c[20:])], color=col, lw=2, label=lab)
for a in ax:
    a.set_xscale('log'); a.grid(True, color='#e6e6e6', lw=0.8); a.axhline(0, color='#999', lw=0.8)
    for sp in ('top', 'right'):
        a.spines[sp].set_visible(False)
ax[0].set_title('Direction walk L(x) / √x', loc='left')
ax[1].set_title('Chain shift law: Σ λ(word)·λ(next word) / #words', loc='left')
ax[0].set_xlabel('x (word size)'); ax[1].set_xlabel('x (word size)')
ax[0].legend(frameon=False, fontsize=8.5, loc='lower left')
fig.tight_layout()
fig.savefig('walks.png', dpi=140)
print('wrote walks.png')
