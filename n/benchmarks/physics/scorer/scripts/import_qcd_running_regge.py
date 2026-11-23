#!/usr/bin/env python3
"""Rebuild QCD-running diagnostics and the Regge-curvature target offline.

The running uses Baikov--Chetyrkin--Kuehn (2017), Eqs. (1)--(5), nf=5,
with a lattice-only FLAG 2024 boundary. No flavour threshold is crossed.
--verify-rundec additionally checks independent CRunDec (rundec==0.7).
"""
import argparse
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
OUTPUT = HERE / 'catalogue' / 'qcd_running_regge.json'
ALPHA_MZ, ALPHA_ERROR, MZ = 0.1183, 0.0007, 91.1876
JADE = [
    # Q, central, statistical, experimental, hadronization, scale variation
    (14.0, 0.1605, 0.0044, 0.0065, 0.0148, 0.0073),
    (35.0, 0.1412, 0.0009, 0.0032, 0.0049, 0.0047),
    (43.8, 0.1297, 0.0019, 0.0028, 0.0033, 0.0034),
]


def coefficients(nf=5):
    # Coefficients for a=alpha_s/pi and t=ln(mu^2), not alpha_s/(4pi).
    z3, z4, z5 = 1.2020569031595942854, math.pi**4 / 90, 1.0369277551433699263
    return [
        (11 - 2 * nf / 3) / 4,
        (102 - 38 * nf / 3) / 16,
        (2857 / 2 - 5033 * nf / 18 + 325 * nf**2 / 54) / 64,
        (149753 / 6 + 3564 * z3 - (1078361 / 162 + 6508 * z3 / 27) * nf
         + (50065 / 162 + 6472 * z3 / 81) * nf**2 + 1093 * nf**3 / 729) / 256,
        (8157455 / 16 + 621885 * z3 / 2 - 88209 * z4 / 2 - 288090 * z5
         + nf * (-336460813 / 1944 - 4811164 * z3 / 81 + 33935 * z4 / 6 + 1358995 * z5 / 27)
         + nf**2 * (25960913 / 1944 + 698531 * z3 / 81 - 10526 * z4 / 9 - 381760 * z5 / 81)
         + nf**3 * (-630559 / 5832 - 48722 * z3 / 243 + 1618 * z4 / 27 + 460 * z5 / 9)
         + nf**4 * (1205 / 2916 - 152 * z3 / 81)) / 1024,
    ]


def evolve(alpha, start, end, loops=5, steps=2048):
    if not (0 < alpha < 1 and 10 <= start <= 100 and 10 <= end <= 100):
        raise ValueError('This nf=5 diagnostic only supports 10--100 GeV and 0<alpha<1')
    if loops not in range(1, 6) or steps < 1:
        raise ValueError('Invalid perturbative order or integration step count')
    beta = coefficients()[:loops]
    h = 2 * math.log(end / start) / steps
    a = alpha / math.pi

    def slope(value):
        return -sum(b * value**(i + 2) for i, b in enumerate(beta))

    for _ in range(steps):
        k1 = slope(a)
        k2 = slope(a + h * k1 / 2)
        k3 = slope(a + h * k2 / 2)
        k4 = slope(a + h * k3)
        a += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    return a * math.pi


def source(citation, year, url, locator):
    return dict(citation=citation, year=year, url=url, locator=locator)


def build():
    theory_source = source('P. A. Baikov, K. G. Chetyrkin and J. H. Kuehn, Phys. Rev. Lett. 118, 082002',
                           2017, 'https://arxiv.org/abs/1606.08659', 'Eqs. (1)--(5); checker numerical integration, nf=5')
    flag = source('Y. Aoki et al., FLAG Review 2024, arXiv:2411.04268v3',
                  2026, 'https://arxiv.org/abs/2411.04268v3', 'Sec. 9.10.2, Eq. (399): lattice-only alpha_s(MZ)=0.1183(7)')
    # Dots delimit the catalogue namespace; only the decimal scale separator is replaced.
    ids = [f'qcd.alpha_s.jade2009.q{str(q).replace(".0", "").replace(".", "p")}' for q, *_ in JADE]
    rows = []
    for ident, (q, val, stat, exp, had, theo) in zip(ids, JADE):
        central = evolve(ALPHA_MZ, MZ, q)
        lower = central - evolve(ALPHA_MZ - ALPHA_ERROR, MZ, q)
        upper = evolve(ALPHA_MZ + ALPHA_ERROR, MZ, q) - central
        truncation = float(f'{abs(central - evolve(ALPHA_MZ, MZ, q, loops=4)):.6g}')
        rows.append({
            'id': ident, 'area': 'strong', 'part': 'C',
            'quantity': f'MSbar alpha_s({q:g} GeV), JADE NNLO+NLLA event-shape extraction',
            'value': val, 'uncertainty': math.sqrt(stat**2 + exp**2 + had**2 + theo**2),
            'statistical': stat, 'systematic': math.sqrt(exp**2 + had**2 + theo**2),
            'uncertainty_components': {'experimental_systematic': exp, 'hadronization_model': had, 'scale_variation': theo},
            'units': '1', 'physical_domain': {'minimum': 0},
            'source': source('S. Bethke et al. (JADE), Eur. Phys. J. C64, 351--360', 2009,
                             'https://arxiv.org/abs/0810.1389v2', 'Table 5, NNLO+NLLA combined values (lower block); Sec. 5.5'),
            'tests': 'QCD running between the Z scale and PETRA energies, conditional on the QCD extraction model',
            'reference': {
                'value': central,
                'uncertainty': {'minus': math.hypot(lower, truncation), 'plus': math.hypot(upper, truncation)},
                'status': 'derived', 'source': theory_source,
                'input_ids': ['strong.alpha_s_mz'], 'input_sources': [flag],
                'boundary_condition': {'scale_GeV': MZ, 'value': ALPHA_MZ, 'uncertainty': ALPHA_ERROR,
                                       'scheme': 'MSbar', 'active_flavours': 5},
                'uncertainty_components': {'boundary_minus': lower, 'boundary_plus': upper,
                                           'four_to_five_loop_shift': truncation},
                'note': 'Five-loop running from a separate lattice-only boundary; not fitted to these JADE points. Error propagates the FLAG range and adds the four-to-five-loop shift in quadrature as a truncation proxy, not a rigorous Gaussian theory distribution. The Z reference scale is conventionally fixed at 91.1876 GeV.',
            },
            'correlated_with': [other for other in ids if other != ident] + ['strong.alpha_s_mz'],
            'likelihood_group': 'jade_event_shapes_running',
            'note': 'Quadrature total preserves the four published components. Hadronization and scale variations are model uncertainties, so the pull is diagnostic only. Shared extraction systematics, a common boundary condition and overlap with the PDG world average forbid an independent sum. This model-dependent coupling extraction is not a likelihood for arbitrary non-QCD event shapes.',
        })
    masses = {e['id']: e for e in json.loads((HERE / 'catalogue' / 'particles.json').read_text())['entries']}
    rid, aid, bid = 'pdg.m009m0', 'pdg.m012m0', 'pdg.m015m'
    r, a, b = (masses[i]['value'] / 1000 for i in (rid, aid, bid))

    def error(ident, side):
        value = masses[ident]['uncertainty']
        return (value[side] if isinstance(value, dict) else value) / 1000

    errors = {}
    for side, opposite in [('minus', 'plus'), ('plus', 'minus')]:
        errors[side] = math.sqrt((2*b*error(bid, side))**2 + (4*a*error(aid, opposite))**2 + (2*r*error(rid, side))**2)
    rows.append({
        'id': 'qcd.regge.rho_a2_rho3_curvature', 'area': 'strong', 'part': 'C',
        'quantity': 'Leading rho--a2 Regge curvature: M(rho3)^2 - 2 M(a2)^2 + M(rho0)^2',
        'value': b*b - 2*a*a + r*r, 'uncertainty': errors, 'units': 'GeV^2',
        'source': source('F. Takahashi et al. (Particle Data Group), Int. J. Mod. Phys. A 41, 2630011; derived combination',
                         2026, 'https://pdg.lbl.gov/2026/api/index.html', 'PDG API summaries M009M0/2026, M012M0/2026, M015M/2026'),
        'tests': 'Approximate linearity of squared masses with J=1,2,3 in the leading light-meson Regge sequence',
        'reference': {
            'value': None, 'uncertainty': None, 'status': 'open',
            'source': source('P. Masjuan, E. Ruiz Arriola and W. Broniowski, Phys. Rev. D 85, 094006', 2012,
                             'https://arxiv.org/abs/1203.4782', 'Sec. IV, Eq. (7), and resonance-definition discussion'),
            'note': 'Exact linearity gives zero curvature but is a phenomenological ansatz, not an uncertainty-qualified Standard Model result. Independent QCD corrections to this combination have not been imported.',
        },
        'correlated_with': [rid, aid, bid], 'likelihood_group': 'pdg_regge_mass_combination',
        'note': 'Derived from the pinned Part A masses, with first-order propagation of marginal errors and provisionally zero cross-mass covariance. The negative a2 coefficient reverses the uncertainty sides. This diagnostic reuses Part A observations and is excluded from aggregate chi-square. Resonance mass conventions matter; broad-state pole and fitted resonance masses are not interchangeable.',
    })
    # Twelve significant figures exceed the source precision while suppressing
    # last-bit libm/Python differences in generated propagated uncertainties.
    def canonical(value):
        if isinstance(value, float):
            return float(f'{value:.12g}')
        if isinstance(value, dict):
            return {key: canonical(item) for key, item in value.items()}
        if isinstance(value, list):
            return [canonical(item) for item in value]
        return value
    return canonical({'schema_version': 1, 'entries': rows, 'covariance_groups': []})


def verify():
    for q, *_ in JADE:
        exact = ALPHA_MZ / (1 + coefficients()[0] * ALPHA_MZ / math.pi * 2 * math.log(q/MZ))
        assert abs(evolve(ALPHA_MZ, MZ, q, loops=1) - exact) < 1e-12
        value = evolve(ALPHA_MZ, MZ, q)
        assert abs(value - evolve(ALPHA_MZ, MZ, q, steps=4096)) < 1e-12
        assert abs(evolve(value, q, MZ) - ALPHA_MZ) < 1e-12


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--verify-rundec', action='store_true')
    args = parser.parse_args()
    verify()
    if args.verify_rundec:
        import rundec
        from importlib.metadata import version
        if version('rundec') != '0.7':
            raise ValueError('Independent verification requires rundec==0.7')
        crd = rundec.CRunDec()
        differences = [abs(evolve(ALPHA_MZ, MZ, q, loops) - crd.AlphasExact(ALPHA_MZ, MZ, q, 5, loops))
                       for q, *_ in JADE for loops in (3, 4, 5)]
        assert max(differences) < 1e-9, differences
        print(f'CRunDec independent agreement: maximum difference {max(differences):.3g}')
    document = build()
    encoded = json.dumps(document, indent=2, ensure_ascii=False, allow_nan=False) + '\n'
    if args.check:
        if OUTPUT.read_text() != encoded:
            raise SystemExit('QCD running/Regge snapshot differs; review before regenerating')
        print('QCD running/Regge snapshot and numerical consistency checks passed')
    else:
        OUTPUT.write_text(encoded)
        print(f'Wrote {len(document["entries"])} observations')


if __name__ == '__main__':
    main()
