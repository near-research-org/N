#!/usr/bin/env python3
"""Rebuild 40 atomic-structure observations from the pinned official NIST ASD snapshot."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import subprocess

CHECKER = Path(__file__).resolve().parents[1]
SNAPSHOT = CHECKER / 'catalogue' / 'sources' / 'nist-asd-neutral-ionization-v5.12.csv'
OUTPUT = CHECKER / 'catalogue' / 'layers.json'
QUERY = 'https://physics.nist.gov/cgi-bin/ASD/ie.pl?spectra=H-U+I&units=1&format=2&order=0&at_num_out=on&sp_name_out=on&ion_charge_out=on&el_name_out=on&e_out=0&unc_out=on&biblio=on'
SHA256 = 'ba0431617d201c005cb6458d83ddfb531fc5af203e12113cbc2350ae03e73b0a'
# All neutral elements through krypton, excluding theoretical hydrogen, then five
# heavy representatives: alkali, alkaline earth, transition and post-transition.
SELECTED_Z = set(range(2, 37)) | {55, 56, 79, 80, 82}


def clean(cell):
    # NIST CSV protects precision with spreadsheet ="..." wrappers. Do not eval.
    if cell is None:
        return ''
    return cell[2:-1] if cell.startswith('="') and cell.endswith('"') else cell


def build(raw):
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError('NIST snapshot changed: review values/version and update the pinned hash explicitly')
    parsed = csv.DictReader(io.StringIO(raw.decode('utf-8').split('Notes:')[0]))
    selected = []
    for row in parsed:
        row = {key: clean(value) for key, value in row.items() if key}
        if not row.get('At. num'):
            continue
        z = int(row['At. num'])
        if z in SELECTED_Z:
            if row['Prefix'] or row['Suffix']:
                raise ValueError(f'{row["Sp. Name"]}: estimated/theoretical datum is not an observation')
            if int(row['Ion Charge']) != 0 or not row['Uncertainty (a) (eV)']:
                raise ValueError(f'{row["Sp. Name"]}: neutral atom or explicit uncertainty missing')
            selected.append(row)
    if {int(row['At. num']) for row in selected} != SELECTED_Z or len(selected) != len(SELECTED_Z):
        raise ValueError('Missing or duplicated selected NIST rows')
    entries = []
    for row in selected:
        symbol = row['Sp. Name'].split()[0]
        ident = f'atomic.ionization.{symbol.lower()}.neutral'
        src = {'citation': 'Kramida, Ralchenko, Reader and NIST ASD Team, Atomic Spectra Database v5.12',
               'year': 2024, 'url': QUERY,
               'locator': f'{row["Sp. Name"]}; ASD bibliography {row["References"]}'}
        refs = set(row['References'].split(','))
        related = [f'atomic.ionization.{other["Sp. Name"].split()[0].lower()}.neutral'
                   for other in selected if other != row and refs.intersection(other['References'].split(','))]
        entries.append({
            'id': ident, 'area': 'atomic_structure', 'part': 'C',
            'quantity': f'{row["El. Name"]} neutral-atom first ionization energy',
            'value': float(row['Ionization Energy (eV)']),
            'uncertainty': float(row['Uncertainty (a) (eV)']), 'units': 'eV',
            'source': src, 'tests': 'Atomic many-electron structure, shell filling and chemical binding scale.',
            'reference': {'value': None, 'uncertainty': None, 'status': 'open', 'source': src,
                          'note': 'NIST supplies an evaluated observation, not an independent Standard Model calculation. A quantified many-electron/QED prediction has not been supplied to this checker.'},
            'correlated_with': related,
            'note': 'First electron removed from the neutral ground state to the ionic ground state. Unbracketed ASD value: not a purely theoretical or semiempirical substitute. The ASD help specifies one-standard-deviation uncertainties. No stat/systematic decomposition is published in this export. Shared bibliography is conservatively flagged as possible correlation; actual covariance is not supplied.',
            'atomic_number': int(row['At. num']), 'ion_charge': 0,
            'source_value_text': row['Ionization Energy (eV)'],
            'source_uncertainty_text': row['Uncertainty (a) (eV)'],
            'source_reference_ids': sorted(refs),
            'uncertainty_source': {'citation': 'NIST ASD spectral-lines help: uncertainty convention for all ASD data',
                                   'year': 2024,
                                   'url': 'https://physics.nist.gov/PhysRefData/ASD/Html/lineshelp.html',
                                   'locator': 'Uncertainties of Observed and Ritz Wavelengths; Significant Figures'},
        })
    return {'schema_version': 1,
            'provenance': {'snapshot': str(SNAPSHOT.relative_to(CHECKER)), 'sha256': SHA256,
                           'url': QUERY, 'edition': 'NIST ASD 5.12 (2024)',
                           'retrieved_local_date': '2026-11-04',
                           'selection': 'Z=2..36 plus Cs, Ba, Au, Hg, Pb; exactly one first-ionization energy per atom. Hydrogen excluded because ASD marks its value theoretical.'},
            'entries': entries, 'covariance_groups': []}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='verify reproducibility without writing')
    parser.add_argument('--refresh', action='store_true', help='fetch the official snapshot and verify pinned content before writing')
    args = parser.parse_args()
    raw = subprocess.check_output(['curl', '--fail', '--silent', '--show-error', '--location', QUERY]) if args.refresh else SNAPSHOT.read_bytes()
    result = build(raw)
    content = json.dumps(result, indent=2, ensure_ascii=False, allow_nan=False) + '\n'
    if args.check:
        if OUTPUT.read_text(encoding='utf-8') != content:
            raise SystemExit(f'{OUTPUT}: differs from deterministic rebuild')
    else:
        if args.refresh:
            SNAPSHOT.write_bytes(raw)
        OUTPUT.write_text(content, encoding='utf-8')
    print(f'{len(result["entries"])} atomic observations; snapshot and deterministic rebuild verified')


if __name__ == '__main__':
    main()
