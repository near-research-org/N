#!/usr/bin/env python3
"""Rebuild the pinned PDG part-A snapshot (no network after package installation).

uv run --python 3.12 --with pdg==2026.0 python n/experiments/physics/scorer/scripts/import_pdg.py
Add --check to verify committed bytes without rewriting them.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import re

import pdg

VERSION = '2026.0'
EDITION = '2026'
ROOT = Path(__file__).resolve().parents[1]
# Curated conventional hadrons spanning light, strange, charm and bottom sectors.
# Explicit property identifiers avoid antiparticle duplicates, alternative unit
# representations, channel-specific averages, speculative states and silent API choices.
PROPERTIES = '''
S000M S043M S044M S126M S003M S004M S035M Q002M Q001M Q003M Q004M Q005M Q007TP
S008M S009M S014M M009M0 M009M5 M001M M002M M004M M011M M005M M008M M012M0 M015M M016M
S010M S011M M018M1 M018M2 M028MX M064M M022M1 M022M4 M060M M035M
S031M S032M M061M M062M S034M S074M M172M M173M M121M M148M
S041M S042M S085M S086M S087M S091M
M026M M070M M056M M055M M144M M057M M059M M071M M053M
M171M M049M M076M M077M M078M M052M M079M M080M M081M M048M M047M
S016M S017M S018M S019M S021M S020M B043M+ B043M0 B043M- S023M S022M B049M0 B049M- S024M
S033M B104M++ B104M+ B104M0 B115M++ B115M+ B115M0 S045M S048M S047M S068M S040M S069M- S070M0 S063M
S043W S044W S126W Q007W S014W M009W0 M009W5 M001W M002W M004W M011W M005W M008W M012W M013WX M015W M016W
M018W1 M018W2 M028WX M064W M022W1 M022W4 M060W M035W
M061W M062W S074W M172W M173W M121W M148W
M026W M070W M056W M055W M144W M057W M059W M071W M053W M171W M049W M052W M048W M047W
B043W+ B043W0 B043W- B049W0 B049W- B104W++ B104W+ B104W0 B115W++ B115W+ B115W0
S003T S004T S035T S008T S009T S010T S012T S013T S031T S032T S034T S041T S042T S086T S091T
S016T S017T S018T S019T S021T S020T S023T S022T S024T S033T S045T S048T S047T S068T S040T S069T- S070T0 S063T
'''.split()
ALIASES = {
    'S000M': 'particle.photon.mass',
    'S003M': 'particle.electron.mass', 'S003T': 'particle.electron.lifetime_limit',
    'S004M': 'particle.muon.mass', 'S004T': 'particle.muon.lifetime',
    'S035M': 'particle.tau.mass', 'S035T': 'particle.tau.lifetime',
    'S016M': 'particle.proton.mass', 'S016T': 'particle.proton.lifetime_limit',
    'S017M': 'particle.neutron.mass', 'S017T': 'particle.neutron.lifetime',
    'Q002M': 'particle.up.mass', 'Q001M': 'particle.down.mass',
    'Q003M': 'particle.strange.mass', 'Q004M': 'particle.charm.mass',
    'Q005M': 'particle.bottom.mass', 'Q007TP': 'particle.top.mass_direct',
    'Q007W': 'particle.top.width',
    'S043M': 'weak.w.mass', 'S043W': 'weak.w.width',
    'S044M': 'weak.z.mass', 'S044W': 'weak.z.width',
    'S126M': 'higgs.mass', 'S126W': 'higgs.width',
}
# M_Z is one electroweak input in the alpha(0), G_F, M_Z scheme.
INPUTS = {
    'S003M': 'sm.yukawa.electron', 'S004M': 'sm.yukawa.muon', 'S035M': 'sm.yukawa.tau',
    'Q002M': 'sm.yukawa.up', 'Q001M': 'sm.yukawa.down', 'Q003M': 'sm.yukawa.strange',
    'Q004M': 'sm.yukawa.charm', 'Q005M': 'sm.yukawa.bottom', 'Q007TP': 'sm.yukawa.top',
    'S126M': 'sm.higgs.mass', 'S044M': 'sm.electroweak.mz',
}
QUARKS = {'Q001M', 'Q002M', 'Q003M', 'Q004M', 'Q005M'}
# These second uncertainties are explicitly printed but omitted from the API's
# numeric error fields. Preserve both source components and combine in quadrature.
BOTTOMONIUM_SYSTEMATICS = {
    'M076M': 0.31, 'M077M': 0.31, 'M078M': 0.31,
    'M079M': 0.50, 'M080M': 0.50, 'M081M': 0.50,
}


def stable_id(baseid):
    return ALIASES.get(baseid, 'pdg.' + baseid.lower().replace('+', '_plus').replace('-', '_minus'))


def dump(value):
    return json.dumps(value, indent=2, ensure_ascii=False, allow_nan=False) + '\n'


def build():
    if pdg.__version__ != VERSION:
        raise RuntimeError(f'Expected pdg=={VERSION}, got {pdg.__version__}')
    api = pdg.connect(pedantic=True)
    if api.edition != EDITION:
        raise RuntimeError(f'Expected PDG {EDITION}, got {api.edition}')
    citation = re.sub(r'<[^>]+>', '', api.citation)
    entries, raw = [], {}
    parent_ids = {}
    for baseid in PROPERTIES:
        prop = api.get(baseid)
        values = prop.summary_values(summary_table_only=True)
        if baseid == 'S012T':
            values = [value for value in values if value.comment == 'Assuming CPT']
        if len(values) != 1:
            raise RuntimeError(f'{baseid}: require exactly one explicitly selected summary')
        value = values[0]
        raw[baseid] = {
            'parent_pdgid': prop.get_parent_pdgid(False),
            'data_type': prop.data_type, 'data_flags': prop.data_flags,
            'summary': dict(value),
        }
        parent = prop.get_parent_pdgid(False)
        parent_ids[baseid] = parent
        kind = {None: 'measurement', 'U': 'upper_limit', 'L': 'lower_limit'}.get(value.get('limit_type'))
        if kind is None or value.value is None or not math.isfinite(value.value):
            raise RuntimeError(f'{baseid}: ranges and nonnumeric values need manual handling')
        notes = ['PDG summary; statistical and systematic components are not separately exposed by this summary unless recorded below.']
        if value.comment:
            notes.append(value.comment + '.')
        if value.scale_factor and value.scale_factor != 1:
            notes.append(f'PDG scale factor {value.scale_factor:g} is already included in the published uncertainty.')
        uncertainty = None
        extra = {}
        if kind == 'measurement':
            minus, plus = value.error_negative, value.error_positive
            if minus is None or plus is None or min(minus, plus) <= 0:
                raise RuntimeError(f'{baseid}: measurement lacks positive numeric errors')
            if baseid in QUARKS:
                if value.confidence_level != 90.0:
                    raise RuntimeError(f'{baseid}: changed confidence convention')
                extra['published_interval'] = {'minus': minus, 'plus': plus, 'confidence_level': 0.9}
                minus, plus = minus / 1.645, plus / 1.645
                scheme = 'MSbar at 2 GeV' if baseid in {'Q001M', 'Q002M', 'Q003M'} else 'MSbar at its own mass, m(m)'
                notes += [scheme + '.', 'The published 90% interval is divided by 1.645 to recover the PDG scaled 1-sigma convention; not an independent direct mass measurement.']
                extra['uncertainty_source'] = {'citation': 'PDG 2026, Quark Masses, section 60.4 and quark summary table', 'year': 2026, 'url': 'https://pdg.lbl.gov/2026/reviews/rpp2026-rev-quark-masses.pdf', 'locator': 'section 60.4; https://pdg.lbl.gov/2026/tables/rpp2026-sum-quarks.pdf'}
            if baseid in BOTTOMONIUM_SYSTEMATICS:
                systematic = BOTTOMONIUM_SYSTEMATICS[baseid]
                # This checks the published text against our explicit transcription.
                tail = value.value_text.split('+-')[-1]
                if float(tail) != systematic:
                    raise RuntimeError(f'{baseid}: changed second uncertainty')
                extra['uncertainty_components'] = {'gamma_energy': minus, 'parent_mass': systematic}
                minus, plus = math.hypot(minus, systematic), math.hypot(plus, systematic)
                notes.append('The second published uncertainty is the shared parent-Upsilon mass error; combined in quadrature for this marginal error and flagged as correlated. PDG retains the older parent mass printed in its comment; this evaluation is not recomputed using the newer Upsilon mass average.')
            uncertainty = minus if minus == plus else {'minus': minus, 'plus': plus}
        if value.confidence_level is not None:
            extra['confidence_level'] = value.confidence_level / 100
        if baseid == 'Q007TP':
            notes.append('Direct reconstruction/Monte Carlo top mass; do not identify with the MSbar running or pole mass without a scheme-conversion uncertainty.')
        if baseid == 'S017T':
            notes.append('PDG selected neutron mean-life average; the beam-versus-bottle discrepancy requires separate measurements, not this single average.')
        if baseid == 'S021T':
            notes.append('Inferred from the Sigma-Lambda transition magnetic moment, not an independent lifetime measurement.')
        if baseid == 'S000M':
            notes.append('Solar-wind MHD bound (Ryutov 2007); no confidence level assigned by PDG.')
        source = {'citation': citation, 'year': 2026, 'url': f'https://pdglive.lbl.gov/DataBlock.action?node={baseid}', 'locator': f'{baseid}/{EDITION}, summary {value["id"]}; {value.value_text} {value.units}', 'edition_url': 'https://pdg.lbl.gov/2026/api/index.html'}
        reference = {'value': None, 'uncertainty': None, 'status': 'open', 'note': 'A quantitative Standard Model calculation with propagated theory uncertainty has not yet been imported. The PDG observation is not itself a prediction.', 'source': source}
        if baseid in INPUTS:
            reference = {'value': value.value, 'uncertainty': uncertainty, 'status': 'input', 'input_ids': [stable_id(baseid)], 'note': 'Measured parameter used to calibrate the reference; agreement here is not an independent test. M_Z belongs to the alpha(0), G_F, M_Z input scheme.' if baseid == 'S044M' else 'Measured mass calibrates a free Standard Model parameter; agreement here is not an independent prediction.', 'source': source}
        quantity = prop.description
        parent_description = api.get(parent).description
        if parent_description.lower() not in quantity.lower():
            quantity = f'{parent_description}: {quantity}'
        entry = {'id': stable_id(baseid), 'area': 'particles' if parent.startswith('S') and parent not in {'S043','S044','S126'} else 'strong', 'part': 'A', 'quantity': quantity, 'kind': kind, 'value': value.value, 'uncertainty': uncertainty, 'units': value.units or '1', 'source': source, 'tests': {'M': 'Particle mass spectrum and mass-setting parameters.', 'G': 'Total decay rate from the permitted interactions.', 'T': 'Particle stability and total decay rate.'}[prop.data_type], 'reference': reference, 'correlated_with': [], 'note': ' '.join(notes), 'pdg_id': f'{baseid}/{EDITION}', 'pdg_value_type': value.get('value_type'), **extra}
        if parent in {'S043','S044','S126'}: entry['area'] = 'weak'
        if parent.startswith(('M','B')): entry['area'] = 'strong'
        entries.append(entry)
    by_base = dict(zip(PROPERTIES, entries))
    # Measurements sharing a particle can share line-shape or lifetime fits.
    # Conservative exclusion until the joint measurement covariance is imported.
    for baseid, entry in by_base.items():
        peers = [x for x in PROPERTIES if x != baseid and parent_ids[x] == parent_ids[baseid]]
        if peers:
            entry['correlated_with'] = [stable_id(x) for x in peers]
            entry['likelihood_group'] = 'pdg.' + parent_ids[baseid].lower()
            entry['note'] += ' Same-particle properties are conservatively treated as potentially correlated until their joint experimental likelihood is available.'
        if raw[baseid]['summary']['value_type'] == 'FC':
            entry.setdefault('likelihood_group', 'pdg.unresolved_fit.' + baseid.lower())
            entry['note'] += ' This is a PDG multi-parameter fit summary; its joint covariance is not imported. FC alone does not imply a correlation with other FC records.'
    correlation_sets = [
        list(QUARKS),
        ['M076M', 'M077M', 'M078M', 'M052M'],
        ['M079M', 'M080M', 'M081M', 'M048M'],
        ['S003M', 'S004M', 'S016M'],
    ]
    for index, group in enumerate(correlation_sets):
        for baseid in group:
            entry = by_base[baseid]
            entry['correlated_with'] = sorted(set(entry['correlated_with']) | {stable_id(x) for x in group if x != baseid})
            entry.setdefault('likelihood_group', f'pdg.shared_fit.{index}')
    # Published independent predictions, never the full-fit column which includes
    # the observable being scored. These are frozen literature calculations, not
    # a rerun of HEPfit/Gfitter/HDECAY against this exact catalogue.
    electroweak_inputs = ['em.alpha_zero', 'weak.fermi_constant', 'weak.z.mass',
                          'particle.top.mass_direct', 'higgs.mass', 'strong.alpha_s_mz',
                          'em.delta_alpha_had5_mz']
    for baseid, prediction, sigma in [('S043M', 80.357, 0.006), ('S043W', 2.090, 0.001)]:
        by_base[baseid]['reference'] = {
            'value': prediction, 'uncertainty': sigma, 'status': 'derived',
            'input_ids': electroweak_inputs,
            'note': 'Published electroweak-fit prediction with both W mass and W width measurements excluded. Uses Z-pole data and fitted SM parameters; these predictions share data and theory errors. Top reconstruction-to-pole uncertainty is included by the source. No new fit is run here; the source input values and data selection are preserved rather than replaced by later or differently averaged catalogue values.',
            'source': {'citation': 'M. Gruenewald, A. Gurtu and J. Kretzschmar, PDG 2026, Mass and Width of the W Boson', 'year': 2026, 'url': 'https://pdg.lbl.gov/2026/reviews/rpp2026-rev-w-mass.pdf', 'locator': 'page 3, final paragraph'},
        }
        by_base[baseid]['likelihood_group'] = 'pdg.electroweak_reference_fit'
        by_base[baseid]['correlated_with'] += ['weak.z.mass', 'weak.z.width']
    by_base['S043M']['note'] += ' The 2026 world average excludes CDF Run-II 2022; that incompatible result must be displayed separately in the precision-test catalogue.'
    by_base['S044W']['reference'] = {
        'value': 2.4944, 'uncertainty': 0.0006, 'status': 'derived',
        'input_ids': electroweak_inputs,
        'note': 'Indirect determination from the global electroweak fit with the Z total-width datum omitted (Table 10.5 column 4). Other Z-pole and W observables constrain this prediction; covariance with those rows is unresolved. Do not sum these leave-one-out pulls as independent tests.',
        'source': {'citation': 'J. de Blas, S. Dittmaier and R. Kogler, PDG 2026, Electroweak Model and Constraints on New Physics', 'year': 2026, 'url': 'https://pdg.lbl.gov/2026/reviews/rpp2026-rev-standard-model.pdf', 'locator': 'Table 10.5, indirect determination column; section 10.5'},
    }
    by_base['S044W']['likelihood_group'] = 'pdg.electroweak_reference_fit'
    by_base['S044W']['correlated_with'] += ['weak.w.mass', 'weak.w.width']
    by_base['S126W']['reference'] = {
        'value': 4.1, 'uncertainty': None, 'status': 'derived',
        'published_benchmark': {'higgs_mass_GeV': 125.0, 'width_MeV': 4.1, 'uncertainty_MeV': 4.1 * 0.0137},
        'input_ids': ['higgs.mass', 'weak.fermi_constant', 'strong.alpha_s_mz', 'particle.bottom.mass', 'particle.charm.mass', 'particle.tau.mass', 'particle.top.mass_direct', 'weak.z.mass'],
        'note': 'Conditional SM benchmark at exactly m_H=125 GeV, with the published 1.37% relative theory-plus-parametric error. Uncertainty is null for scoring because this fixed-mass benchmark has not been reevaluated or propagated to the PDG 2026 mass 125.13 GeV. The observed width assumes the relation between on-shell and off-shell Higgs couplings. This row remains partial until that propagation and the experimental likelihood are supplied.',
        'source': {'citation': 'M. Cepeda, L. Reina and P. Savard, PDG 2026, Status of Higgs Boson Physics', 'year': 2026, 'url': 'https://pdg.lbl.gov/2026/reviews/rpp2026-rev-higgs-boson.pdf', 'locator': 'section 11.2.5.3, page 19, paragraph below Table 11.2'},
    }
    by_base['S126W']['note'] += ' Width extraction is conditional on the on/off-shell coupling model; no full experimental profile likelihood is imported.'
    # Cross-file CODATA and electroweak input dependencies are part of the contract.
    for baseid in ('S003M', 'S004M', 'S016M'):
        by_base[baseid]['correlated_with'] += ['em.alpha_zero', 'atomic.rydberg_constant']
        by_base[baseid]['likelihood_group'] = 'codata_2022_adjustment'
    by_base['S004T']['correlated_with'] += ['weak.fermi_constant', 'higgs.vev_fermi']
    for entry in entries:
        entry['correlated_with'] = sorted(set(entry['correlated_with']))
    sqlite_files = list(Path(pdg.__file__).parent.glob('*.sqlite'))
    metadata = {key: api.info(key) for key in api.info_keys()}
    metadata.update({'python_package': 'pdg==' + VERSION, 'database_sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sqlite_files}, 'api_documentation': 'https://pdgapi.lbl.gov/doc/pythonapi.html', 'license': api.license})
    catalogue = {'schema_version': 1, 'description': 'Part A: curated PDG 2026 masses, total widths and lifetimes. Reference calculations remain explicit gaps unless the quantity is a free input.', 'provenance': metadata, 'entries': entries}
    snapshot = {'schema_version': 1, 'entries': [], 'description': 'Lossless selected PDG summary records used by import_pdg.py; not additional catalogue observations.', 'provenance': metadata, 'pdg_summaries': raw}
    return {'particles.json': dump(catalogue), 'sources/pdg-summaries.json': dump(snapshot)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name, content in build().items():
        path = ROOT / 'catalogue' / name
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f'Out of date: {path}')
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        print(('Verified ' if args.check else 'Wrote ') + str(path.relative_to(ROOT)))


if __name__ == '__main__':
    main()
