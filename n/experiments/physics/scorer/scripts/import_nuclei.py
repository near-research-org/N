#!/usr/bin/env python3
"""Rebuild 35 AME2020 binding-energy observations from a pinned source extract.

Default: offline rebuild. --check: compare without writing. --refresh: fetch the
pinned full official release and recreate the lossless selected-line snapshot.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import urllib.request

CHECKER = Path(__file__).resolve().parents[1]
SOURCE_URL = 'https://www-nds.iaea.org/amdc/ame2020/mass_1.mas20.txt'
SOURCE_SHA256 = 'e8599c6d7f724fac91934e59f1b9de8fb8f63e820f4b39456b790665ed2a3307'
SELECTED_ROWS_SHA256 = '248cee0c993e07076e00ce9ed3ea7c4bb713db3318e9a0eb44570a9f9c785407'
SNAPSHOT = CHECKER / 'catalogue' / 'sources' / 'ame2020_selected.json'
OUTPUT = CHECKER / 'catalogue' / 'nuclei.json'
REFERENCES = CHECKER / 'catalogue' / 'sources' / 'nuclear-binding-reference.json'
# Few-body systems; light and medium stable nuclei; the iron/nickel maximum;
# shell closures and neutron-rich stable systems; heavy and actinide nuclei.
SELECTION = (
    ('H', 2), ('H', 3), ('He', 3), ('He', 4), ('Li', 6), ('Li', 7),
    ('Be', 9), ('B', 10), ('B', 11), ('C', 12), ('C', 13), ('N', 14),
    ('O', 16), ('O', 18), ('Ne', 20), ('Na', 23), ('Mg', 24), ('Al', 27),
    ('Si', 28), ('P', 31), ('S', 32), ('Ar', 40), ('Ca', 40), ('Ca', 48),
    ('Fe', 56), ('Ni', 58), ('Ni', 62), ('Zr', 90), ('Mo', 100),
    ('Sn', 120), ('Xe', 132), ('Pb', 208), ('Th', 232), ('U', 235), ('U', 238),
)
PAPER = {
    'citation': 'M. Wang, W. J. Huang, F. G. Kondev, G. Audi and S. Naimi, The AME 2020 atomic mass evaluation (II). Tables, graphs and references, Chinese Physics C 45, 030003',
    'year': 2021,
    'url': 'https://doi.org/10.1088/1674-1137/abddaf',
    'data_url': SOURCE_URL,
    'methods_url': 'https://doi.org/10.1088/1674-1137/abddb0',
}


def dump(obj):
    return json.dumps(obj, indent=2, ensure_ascii=False, allow_nan=False) + '\n'


def parse(line):
    # Fortran format supplied in the source header; positions are zero-based.
    try:
        n, z, a = int(line[4:9]), int(line[9:14]), int(line[14:19])
    except ValueError:
        return None
    if n + z != a:
        raise ValueError('source neutron/proton/mass-number mismatch')
    symbol = line[20:23].strip()
    binding, error = line[54:67].strip(), line[68:78].strip()
    return {'symbol': symbol, 'N': n, 'Z': z, 'A': a, 'binding_text': binding,
            'uncertainty_text': error, 'origin': line[23:27].strip()}


def extract(raw):
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256:
        raise ValueError('official AME2020 file differs from pinned SHA256; review before updating')
    lines = raw.decode('ascii').splitlines()
    chosen = set(SELECTION)
    rows = []
    for index, line in enumerate(lines):
        parsed = parse(line)
        if parsed and (parsed['symbol'], parsed['A']) in chosen:
            if any(marker in parsed[field] for marker in ('#', '*') for field in ('binding_text', 'uncertainty_text')):
                raise ValueError('selected nuclide has extrapolated or missing binding energy/error')
            rows.append({'source_line': index + 1, 'raw': line})
    if len(rows) != len(SELECTION):
        raise ValueError('selected nuclides missing or duplicated in source')
    first_data = next(i for i, line in enumerate(lines) if parse(line) is not None)
    return {'release': 'AME2020; file timestamp 3 Mar 2021 22:41',
            'url': SOURCE_URL, 'full_file_sha256': SOURCE_SHA256,
            'header': lines[:first_data], 'rows': rows}


def build(snapshot):
    if snapshot.get('full_file_sha256') != SOURCE_SHA256 or snapshot.get('url') != SOURCE_URL:
        raise ValueError('unrecognized source snapshot')
    selected_bytes = ('\n'.join(row['raw'] for row in snapshot['rows']) + '\n').encode('ascii')
    if hashlib.sha256(selected_bytes).hexdigest() != SELECTED_ROWS_SHA256:
        raise ValueError('selected source lines differ from pinned extract')
    lookup = {}
    for row in snapshot['rows']:
        parsed = parse(row['raw'])
        if parsed is None:
            raise ValueError('invalid source row')
        key = parsed['symbol'], parsed['A']
        if key in lookup:
            raise ValueError('duplicate isotope in source snapshot')
        if any(marker in parsed[field] for marker in ('#', '*') for field in ('binding_text', 'uncertainty_text')):
            raise ValueError('extrapolated or missing selected value')
        lookup[key] = parsed, row
    if set(lookup) != set(SELECTION):
        raise ValueError('source snapshot does not match fixed isotope selection')
    ids = [f'nuclear.binding_per_nucleon.{symbol.lower()}{a}' for symbol, a in SELECTION]
    entries = []
    for ident, key in zip(ids, SELECTION):
        data, row = lookup[key]
        value, error = float(data['binding_text']), float(data['uncertainty_text'])
        if value <= 0 or error <= 0:
            raise ValueError('selected binding energy and uncertainty must be positive')
        symbol, a = key
        cite = dict(PAPER, locator=f'Table I; mass_1.mas20.txt line {row["source_line"]}, Z={data["Z"]}, N={data["N"]}, A={a}; B/A and its one-standard-deviation uncertainty')
        entries.append({
            'id': ident, 'area': 'nuclear', 'part': 'C',
            'quantity': f'{symbol}-{a} AME binding energy per nucleon',
            'kind': 'measurement', 'value': value, 'uncertainty': error, 'units': 'keV/nucleon',
            'source': cite,
            'tests': 'Nuclear binding across few-body systems, shell structure and the saturation curve.',
            'reference': {'value': None, 'uncertainty': None, 'status': 'open',
                          'note': 'No independent quantitative Standard Model nuclear calculation and uncertainty has been imported for this isotope. An empirical mass fit or this measured mass deficit is not itself a prediction.',
                          'source': dict(PAPER)},
            'correlated_with': [other for other in ids if other != ident],
            'likelihood_group': 'ame2020_mass_adjustment',
            'note': 'AME2020 evaluated, experimentally constrained value; no # extrapolation flag in B/A or its uncertainty. '
                    'Use the published AME convention B/A = [Z M(1H) + N M(n) - M(A,Z)] c^2 / A, from atomic masses, '
                    'rather than silently substituting a bare-nuclear mass convention. One-sigma uncertainty is copied directly, not recomputed from independent mass errors. '
                    'The selected values share the AME adjustment and hydrogen/neutron mass standards. Full covariance exists at AMDC but has not yet been transformed and imported here; marginal comparisons must not be summed.',
            'nuclide': {'symbol': symbol, 'Z': data['Z'], 'N': data['N'], 'A': a,
                        'ame_origin': data['origin'], 'extrapolated': False},
            'source_text': {'value': data['binding_text'], 'uncertainty': data['uncertainty_text']},
        })
    patch = json.loads(REFERENCES.read_text(encoding='utf-8'))
    if patch.get('schema_version') != 1 or set(patch['updates']) != {'nuclear.binding_per_nucleon.he4'}:
        raise ValueError('unreviewed binding-reference selection')
    for entry in entries:
        if entry['id'] not in patch['updates']:
            continue
        update = patch['updates'][entry['id']]
        reference = update['reference']
        # Recompute the sign and atomic/bare-nuclear convention from source inputs.
        nuclear, atomic = reference['nuclear_result'], reference['atomic_convention_conversion']
        correction = (atomic['He_I_eV'] + atomic['He_II_eV'] - 2 * atomic['H_I_eV']) / 4000
        prediction = -nuclear['energy_MeV'] * 1000 / 4 + correction
        statistical = nuclear['monte_carlo_statistical_error_MeV'] * 1000 / 4
        if (not math.isclose(prediction, reference['value'], rel_tol=0, abs_tol=1e-9)
                or not math.isclose(correction, atomic['correction_keV_per_nucleon'], rel_tol=0, abs_tol=1e-12)
                or reference['reported_uncertainty']['minus'] != statistical
                or reference['reported_uncertainty']['plus'] != statistical
                or reference['uncertainty'] is not None or nuclear['target_binding_fitted']):
            raise ValueError('binding reference conversion or uncertainty convention mismatch')
        entry['reference'] = reference
        entry['correlated_with'] = sorted(set(entry['correlated_with'] + update['add_correlated_with']))
        entry['note'] += ' ' + update['append_note']
    return {'schema_version': 1, 'entries': entries, 'covariance_groups': [],
            'provenance': {'source_url': SOURCE_URL, 'source_sha256': SOURCE_SHA256,
                           'snapshot': 'sources/ame2020_selected.json',
                           'reference_snapshot': 'sources/nuclear-binding-reference.json',
                           'selection': '35 experimentally constrained isotopes spanning few-body through actinide binding; one B/A observable per isotope.'}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refresh', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.refresh and args.check:
        parser.error('--refresh and --check are mutually exclusive')
    if args.refresh:
        request = urllib.request.Request(SOURCE_URL, headers={'User-Agent': 'N-physics-checker/1.0'})
        with urllib.request.urlopen(request, timeout=60) as response:
            snapshot = extract(response.read())
        SNAPSHOT.parent.mkdir(parents=True, exist_ok=True)
        SNAPSHOT.write_text(dump(snapshot), encoding='utf-8')
    else:
        snapshot = json.loads(SNAPSHOT.read_text(encoding='utf-8'))
    expected = dump(build(snapshot))
    if args.check:
        if OUTPUT.read_text(encoding='utf-8') != expected:
            raise SystemExit('nuclei.json differs from its pinned source snapshot')
        print('AME2020: 35 source rows reproduce nuclei.json exactly')
    else:
        OUTPUT.write_text(expected, encoding='utf-8')
        print('Wrote 35 AME2020 binding-energy observations')


if __name__ == '__main__':
    main()
