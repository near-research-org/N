import json, sys
d = json.load(open(sys.argv[1]))
for k, r in d.items():
    print(f"{k:16s} n={r['count']:>9d} c={r['c']:.4f} expL={r['exp_L']:.3f} expM={r['exp_M']:.3f} expNerr={r['exp_Nerr']:.3f} id={r['fold Σλ*1 = N(√x)'] and r['stacking L = Σ M(x/UU)'] and r['inverse stacking M = Σ μ(U) L(x/UU)']} L>0:{r['share L>0']:.3f}")
    print('   decades max|N-cx| / max|L| / sqrt:', [(row['decade'], round(row['max|N-cx|'],1), row['max|L|'], row['L(10^e)'], round(row['sqrt'])) for row in r['decades'][-3:]])
    print('   shift ratios', [round(s['ratio'], 4) for s in r['shift']], 'Σ', r['shift'][-1]['Σλλ_next'])
    if 'L/x^beta at decades' in r: print('   L/x^b', [round(a, 4) for a in r['L/x^beta at decades']])
    print('   firstpos', r['first pos(ab) != pos(a)pos(b)'], 'ties', r['near-ties'])
    for kk in ('Σ_{n,n+1∈B} λ(n)λ(n+1)', 'pairs n,n+1 in B', 'deleted primes', 'first primes', 'first deleted'):
        if kk in r: print('   ', kk, r[kk])
