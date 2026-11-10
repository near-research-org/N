#!/usr/bin/env python3
"""Evaluate pinned cosmology likelihoods, or run a bounded MCMC pilot.

Use uv run --project physics/scorer/cosmology --locked python physics/scorer/cosmology/run.py.
A completed pilot is not evidence of MCMC convergence.
"""
import argparse
from datetime import datetime, timezone
import hashlib
from importlib.metadata import version
import inspect
import json
import math
from numbers import Real
import os
from pathlib import Path
import platform
import re
import sys
import time

# Avoid allowing a point evaluation to occupy the whole local machine.
os.environ.setdefault('OMP_NUM_THREADS', '2')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '2')
os.environ.setdefault('MKL_NUM_THREADS', '2')
HERE = Path(__file__).resolve().parent
PINS = {'cobaya': '3.6.2', 'camb': '1.6.6'}
DATA_RELEASES = {
    'planck_native_data': {'tag': 'v1', 'commit': 'abcbf96ae4a88f966f572b4209ef45d35098c4b4'},
    'planck_supp_data_and_covmats': {'tag': 'v2.1', 'commit': '621f4c5db33b08f4d28527e3459a922476f49618'},
    'bao_data': {'tag': 'v2.6', 'commit': 'b7b8a36e9bccb063081f811f323cada21ab5fbdd'},
    'sn_data': {'tag': 'v1.8', 'commit': '61d96434cafc2770928322c38e5a750e686368ae'},
}


def digest(path):
    h = hashlib.sha256()
    with open(path, 'rb') as handle:
        while data := handle.read(1024 * 1024):
            h.update(data)
    return h.hexdigest()


def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(value, indent=2, allow_nan=False) + '\n')
    temporary.replace(path)


def manifest(packages, path, record=False):
    packages = packages.resolve()
    expected_versions = {
        'bao_data': 'v2.6', 'sn_data': 'v1.8',
        'planck_2018_lowT_native': 'v1', 'planck_2018_lowE_native': 'v1',
        'planck_2018_pliklite_native': 'v1', 'planck_supp_data_and_covmats': 'v2.1',
    }
    installed_versions = {name: (packages / 'data' / name / 'version.dat').read_text().strip()
                          for name in expected_versions}
    if installed_versions != expected_versions:
        raise ValueError('Installed likelihood data releases differ from pinned versions')
    if record:
        files = []
        for item in sorted((packages / 'data').rglob('*')):
            if item.is_file() and '__pycache__' not in item.parts and item.suffix not in ('.pyc', '.log'):
                if not item.resolve().is_relative_to(packages):
                    raise ValueError('Likelihood data symlink escapes package root')
                files.append({'path': item.relative_to(packages).as_posix(), 'bytes': item.stat().st_size, 'sha256': digest(item)})
        if not files:
            raise ValueError('No installed likelihood data to record')
        atomic_json(path, {'schema_version': 1, 'releases': DATA_RELEASES, 'files': files})
    data = json.loads(path.read_text())
    if data.get('schema_version') != 1 or data.get('releases') != DATA_RELEASES:
        raise ValueError('Data manifest release metadata differs from pinned sources')
    for item in data['files']:
        relative = Path(item['path'])
        if relative.is_absolute() or '..' in relative.parts:
            raise ValueError('Unsafe data manifest path')
        target = packages / relative
        if not target.resolve().is_relative_to(packages):
            raise ValueError('Likelihood data symlink escapes package root')
        if not target.is_file() or target.stat().st_size != item['bytes'] or digest(target) != item['sha256']:
            raise ValueError(f"Likelihood data hash mismatch or absent: {item['path']}")
    return {'sha256': digest(path), 'file_count': len(data['files']), 'bytes': sum(f['bytes'] for f in data['files']), 'releases': DATA_RELEASES, 'verified_installed_versions': installed_versions}


class ContractUnavailable(ValueError):
    """The evaluation may be valid, but its comparison identity is not covered."""


def finite_scalar(value, name):
    if isinstance(value, bool) or not isinstance(value, Real):
        raise ValueError(f'{name} must be a finite numeric scalar')
    try:
        number = float(value)
    except (ValueError, OverflowError) as error:
        raise ValueError(f'{name} must be a finite numeric scalar') from error
    if not math.isfinite(number):
        raise ValueError(f'{name} must be a finite numeric scalar')
    return number


def parse_point(text):
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError(f'Duplicate point parameter: {key}')
            result[key] = value
        return result
    value = json.loads(text, object_pairs_hook=pairs)
    if not isinstance(value, dict):
        raise ValueError('--point must be a JSON object of sampled parameter values')
    return value


def resolve_point(resolved_info, sampled_names, overrides):
    sampled_names = list(sampled_names)
    if not isinstance(overrides, dict):
        raise ValueError('Point overrides must be a mapping')
    unknown = set(overrides) - set(sampled_names)
    if unknown:
        raise ValueError('Point overrides must name sampled parameters only: ' + ', '.join(sorted(unknown)))
    point = {}
    for name in sampled_names:
        value = overrides.get(name, resolved_info['params'][name].get('ref'))
        point[name] = finite_scalar(value, f'Point {name} (supply --point if its ref is not scalar)')
    return point


DIAGNOSTIC_SETTINGS = {'speed', 'stop_at_error', 'debug', 'timing'}
SUPPORTED_LIKELIHOODS = {
    'planck_2018_lowl.TT', 'planck_2018_lowl.EE',
    'planck_2018_highl_plik.TTTEEE_lite_native', 'planck_2018_lensing.native',
    'bao.desi_dr2.desi_bao_all', 'bao.desi_dr1.desi_bao_all', 'sn.pantheonplus',
}


def canonical_setting(value, packages):
    """Keep scientific options, normalizing only the installation root."""
    if value is None or isinstance(value, bool):
        return value
    if isinstance(value, str):
        root = str(packages)
        return '<packages>' + value[len(root):] if value == root or value.startswith(root + os.sep) else value
    if isinstance(value, Real):
        return finite_scalar(value, 'Likelihood setting')
    if isinstance(value, (tuple, list)):
        return [canonical_setting(item, packages) for item in value]
    if isinstance(value, dict) and all(isinstance(key, str) for key in value):
        return {key: canonical_setting(value[key], packages) for key in sorted(value)
                if key not in DIAGNOSTIC_SETTINGS}
    raise ContractUnavailable(f'Unsupported likelihood setting type: {type(value).__name__}')


def implementation_hash(root):
    """Hash names and bytes of the complete installed Cobaya Python/YAML tree."""
    files = sorted(path for path in root.rglob('*') if path.suffix in {'.py', '.yaml'} and path.is_file())
    if not files or any(not path.resolve().is_relative_to(root) for path in files):
        raise ContractUnavailable('Cobaya implementation tree is empty or contains external symlinks')
    entries = [{'path': path.relative_to(root).as_posix(), 'sha256': digest(path)} for path in files]
    return hashlib.sha256(json.dumps(entries, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def build_comparison_contract(model, packages, manifest_path, data_record):
    """Construct an intentionally narrow identity from initialized built-in likelihoods.

    The explicit file adapters mirror the pinned Cobaya readers. New readers need an
    audited adapter; unknown readers or code are evaluable but not comparable here.
    """
    import cobaya
    from getdist import IniFile
    packages = packages.resolve()
    if digest(manifest_path) != data_record['sha256']:
        raise ContractUnavailable('Data manifest changed after verification')
    entries = json.loads(manifest_path.read_text())['files']
    verified = {}
    for entry in entries:
        relative = Path(entry['path'])
        target = (packages / relative).resolve()
        if relative.is_absolute() or '..' in relative.parts or not target.is_relative_to(packages):
            raise ContractUnavailable('Manifest path escapes verified package root')
        if target in verified:
            raise ContractUnavailable('Manifest contains duplicate resolved data paths')
        verified[target] = entry

    def covered(path):
        target = Path(path).resolve()
        entry = verified.get(target)
        if entry is None or not target.is_relative_to(packages):
            raise ContractUnavailable(f'Likelihood file is outside the verified manifest: {path}')
        if not target.is_file() or target.stat().st_size != entry['bytes'] or digest(target) != entry['sha256']:
            raise ContractUnavailable(f'Likelihood file changed after verification: {entry["path"]}')
        return entry['path']

    def covered_directory(path):
        resolved = Path(path).resolve()
        if not resolved.is_relative_to(packages) or not any(item.is_relative_to(resolved) for item in verified):
            raise ContractUnavailable(f'Likelihood data directory is outside verified packages: {path}')

    code_root = Path(cobaya.__file__).resolve().parent
    code_hash = implementation_hash(code_root)
    components = {}
    resolved = model.info()['likelihood']
    for name, component in model.likelihood.items():
        options = resolved[name]
        source = Path(inspect.getfile(type(component))).resolve()
        if name not in SUPPORTED_LIKELIHOODS or not source.is_relative_to(code_root) or not type(component).__module__.startswith('cobaya.likelihoods.'):
            raise ContractUnavailable(f'No audited built-in implementation/data adapter for {name}')
        if any(options.get(key) is not None for key in ('external', 'class', 'python_path')):
            raise ContractUnavailable(f'External or custom likelihood implementation: {name}')
        actual_options = {key: getattr(component, key, value) for key, value in options.items()
                          if key not in DIAGNOSTIC_SETTINGS}
        files = []
        dataset_parameters = {}
        if name.startswith('planck_2018_lowl.'):
            directory = Path(component.get_path(str(packages)))
            covered_directory(directory)
            filenames = ['cov.txt', 'mu.txt', 'mu_sigma.txt', 'cl2x_1.txt', 'cl2x_2.txt'] if name.endswith('.TT') else ['prob_table.txt']
            files = [covered(directory / filename) for filename in filenames]
        elif name.startswith('bao.'):
            directory = Path(component.path or packages / 'data')
            covered_directory(directory)
            actual_options['path'] = str(directory)
            for key in ('measurements_file', 'cov_file', 'invcov_file', 'prob_dist', 'grid_file'):
                value = getattr(component, key, None)
                if value:
                    files.append(covered(directory / value))
        else:
            covered_directory(component.path)
            dataset = Path(component.dataset_filename)
            files.append(covered(dataset))
            # getdist can expand environment variables and follow recursive includes.
            # Such datasets need a separate adapter, so do not claim coverage here.
            dataset_text = dataset.read_text()
            if re.search(r'^\s*(?:INCLUDE|DEFAULT)\s*\(', dataset_text, flags=re.MULTILINE | re.IGNORECASE) or '$(' in dataset_text:
                raise ContractUnavailable('Dataset includes or environment expansion need an audited initialization-state adapter')
            ini = IniFile(str(dataset))
            ini.params.update(component._default_dataset_params)
            ini.params.update(component.dataset_params or {})
            dataset_parameters = ini.params
            if name == 'planck_2018_highl_plik.TTTEEE_lite_native':
                for key in ('data', 'blmin', 'blmax', 'weights'):
                    files.append(covered(ini.relativeFileName(key)))
                binary = ini.relativeFileName('cov_file_binary')
                files.append(covered(binary if Path(binary).is_file() else ini.relativeFileName('cov_file')))
            elif name == 'sn.pantheonplus':
                for key in ('data_file', 'mag_covmat_file'):
                    files.append(covered(Path(component.path) / ini.string(key)))
            elif name == 'planck_2018_lensing.native':
                keys = ['cl_hat_file']
                if component.like_approx == 'HL':
                    keys.append('cl_fiducial_file')
                if component.like_approx != 'gaussian' or ini.bool('cl_hat_includes_noise', False):
                    keys.append('cl_noise_file')
                if component.like_approx != 'exact':
                    keys.append('covmat_fiducial')
                stems = ['bin_window'] if component.binned else []
                if 'linear_correction_fiducial_file' in ini.params:
                    keys.append('linear_correction_fiducial_file')
                    stems.append('linear_correction_bin_window')
                if ini.hasKey('nuisance_params'):
                    keys.append('nuisance_params')
                elif ini.string('calibration_param', ''):
                    keys.append('calibration_param')
                files.extend(covered(ini.relativeFileName(key)) for key in keys)
                for stem in stems:
                    pattern = ini.relativeFileName(stem + '_files')
                    files.extend(covered(pattern % (index + 1 + component.bin_min)) for index in range(component.nbins_used))
        components[name] = {'implementation_sha256': code_hash, 'settings': {
            'options': canonical_setting(actual_options, packages),
            'dataset_parameters': canonical_setting(dataset_parameters, packages),
            'resolved_data_files': sorted(set(files)),
            'dependency_versions': {package: version(package) for package in ('getdist', 'pandas')},
        }}
    if not components:
        raise ContractUnavailable('No likelihood components to compare')
    return {'schema_version': 1, 'data_sha256': data_record['sha256'], 'components': components,
            'runtime_versions': {package: version(package) for package in ('cobaya', 'numpy', 'scipy')}}


def inventory_value(value):
    """Represent metadata honestly even for unevaluated expressions/custom priors."""
    if callable(value):
        return {'unavailable': 'Python callable; no portable value representation'}
    if isinstance(value, dict):
        return {str(key): inventory_value(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [inventory_value(item) for item in value]
    if value is None or isinstance(value, (str, bool)):
        return value
    if isinstance(value, Real):
        number = float(value)
        return number if math.isfinite(number) else {'unavailable': 'nonfinite value'}
    return {'unavailable': f'Unsupported {type(value).__name__} metadata'}


def parameter_inventory(model, point, posterior):
    info = model.info()
    params = info['params']
    derived = list(model.parameterization.derived_params())
    return {
        'sampled': {name: {'value': value, 'prior': inventory_value(params[name].get('prior')),
                           'reference': inventory_value(params[name].get('ref'))} for name, value in point.items()},
        'fixed': {name: {'value': inventory_value(value)} for name, value in model.parameterization.constant_params().items()},
        'derived': {name: {'value': inventory_value(value)} for name, value in zip(derived, posterior.derived)},
        'external_priors': inventory_value(info.get('prior', {})),
        'prior_note': 'Configured sampled priors and external prior definitions; logprior values are reported separately and excluded from the likelihood statistic.',
    }


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--config', type=Path, default=HERE / 'lcdm.yaml')
    p.add_argument('--packages', type=Path, default=HERE.parent / 'work' / 'cosmology-packages')
    p.add_argument('--output', type=Path, default=HERE.parent / 'work' / 'cosmology-evaluation')
    p.add_argument('--data-manifest', type=Path, default=HERE / 'data-manifest.json')
    p.add_argument('--point', help='JSON object overriding sampled parameters for an evaluation; other values require scalar refs')
    p.add_argument('--label', help='Human-readable model/point label; does not affect comparison identity')
    p.add_argument('--install', action='store_true', help='Install the pinned Cobaya likelihood data releases')
    p.add_argument('--record-data', action='store_true', help='Record initial data hashes; subsequent evaluations verify them')
    p.add_argument('--mode', choices=['evaluate', 'mcmc'], default='evaluate')
    p.add_argument('--max-samples', type=int, default=200, help='Accepted samples for a bounded pilot, not convergence evidence')
    p.add_argument('--seed', type=int, default=271828)
    p.add_argument('--compute-hourly-usd', type=float, default=0.0, help='Verified on-demand compute rate; excludes setup/storage/network')
    args = p.parse_args(argv)
    args.packages, args.output = args.packages.resolve(), args.output.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    started = datetime.now(timezone.utc).isoformat()
    began = time.monotonic()
    result = {'schema_version': 1, 'status': 'started', 'mode': args.mode, 'started_utc': started,
              'platform': platform.platform(), 'python': platform.python_version(),
              'label': args.label or 'Configured model point',
              'conditioning': 'Configured parameter point; no optimization or posterior inference is claimed.',
              'limitations': ['Likelihood additive constants are implementation-specific; no universal goodness-of-fit p-value is inferred.',
                              'Do not combine overlapping data or add this statistic to overlapping catalogue summary pulls.',
                              'A bounded MCMC pilot does not establish convergence.']}
    exit_code = 0
    model = None
    hourly_rate = 0.0
    try:
        result.update(config_sha256=digest(args.config), lock_sha256=digest(HERE / 'uv.lock'),
                      driver_sha256=digest(Path(__file__)),
                      versions={name: version(name) for name in (*PINS, 'numpy', 'scipy')})
        if any(result['versions'][name] != pinned for name, pinned in PINS.items()):
            raise ValueError(f'Package version mismatch: expected {PINS}')
        if args.max_samples < 1 or not math.isfinite(args.compute_hourly_usd) or args.compute_hourly_usd < 0:
            raise ValueError('Invalid sample bound or hourly cost')
        hourly_rate = args.compute_hourly_usd
        overrides = parse_point(args.point) if args.point is not None else {}
        if args.point is not None and args.mode != 'evaluate':
            raise ValueError('--point is supported for evaluate mode only')
        from cobaya.yaml import yaml_load_file
        from cobaya.model import get_model
        info = yaml_load_file(str(args.config))
        if not isinstance(info, dict):
            raise ValueError('Configuration must be a mapping')
        info['packages_path'] = str(args.packages)
        info['stop_at_error'] = True
        if args.mode == 'mcmc':
            result.update(label=args.label or 'Configured MCMC pilot',
                          conditioning='Bounded seeded sampling of the configured model and priors; convergence is not claimed.')
        elif result['config_sha256'] == digest(HERE / 'lcdm.yaml') and not overrides:
            result.update(label=args.label or 'Representative LCDM reference point',
                          conditioning='Representative Planck 2018 posterior-mean LCDM point, not a joint-data best fit.')
        else:
            result['conditioning'] = 'Configured scalar reference point, with supplied sampled-parameter overrides applied; fixed parameters retain their configured values. No joint-data best fit is claimed.'
        if 'planck_2018_highl_plik.TTTEEE_lite_native' in info.get('likelihood', {}):
            result['limitations'].append('Plik-lite is foreground-marginalized, not the explicit full Plik nuisance fit.')
        if args.install:
            from cobaya.install import install
            install(info, path=str(args.packages), code=False, data=True, no_set_global=True)
        result['data'] = manifest(args.packages, args.data_manifest, args.record_data)
        if args.mode == 'evaluate':
            model = get_model(info)
            point = resolve_point(model.info(), model.parameterization.sampled_params(), overrides)
            result['point'] = point
            posterior = model.logposterior(point)
            values = [float(value) for value in posterior.loglikes]
            priors = [float(value) for value in posterior.logpriors]
            if not priors or not all(math.isfinite(value) for value in priors):
                raise ValueError('Point is outside the prior or has a nonfinite prior; likelihood evaluation was not completed')
            if not values or len(values) != len(model.likelihood) or not all(math.isfinite(value) for value in values):
                raise ValueError('Likelihood evaluation is empty, incomplete or nonfinite')
            statistic = -2 * math.fsum(values)
            component_statistics = [-2 * value for value in values]
            if not math.isfinite(statistic) or not all(math.isfinite(value) for value in component_statistics):
                raise ValueError('Joint or component likelihood statistic is nonfinite')
            result.update(status='evaluated', point=point,
                          likelihoods=[{'name': name, 'loglike': value, 'minus2_loglike': component_statistic}
                                       for name, value, component_statistic in zip(model.likelihood, values, component_statistics)],
                          joint_minus2_loglike=statistic, logpriors=priors,
                          parameter_inventory=parameter_inventory(model, point, posterior))
            try:
                result['comparison_contract'] = build_comparison_contract(model, args.packages, args.data_manifest, result['data'])
            except ContractUnavailable as error:
                result.update(comparison_contract=None, comparison_unavailable_reason=str(error))
        else:
            from cobaya.run import run
            info['output'] = str(args.output / 'chain')
            info['sampler'] = {'mcmc': {'max_samples': args.max_samples, 'burn_in': 20,
                                       'Rminus1_stop': 0.01, 'Rminus1_cl_stop': 0.2,
                                       'learn_proposal': True, 'seed': args.seed}}
            _, sampler = run(info)
            model = sampler.model
            result.update(status='pilot_completed', max_samples=args.max_samples,
                          seed=args.seed, convergence_claim=False,
                          products=[path.name for path in sorted(args.output.glob('chain*'))])
    except Exception as error:
        result.update(status='failed', error=f'{type(error).__name__}: {error}')
        exit_code = 2
        print(result['error'], file=sys.stderr)
    finally:
        if model is not None:
            try:
                model.close()
            except Exception as error:
                result.update(status='failed', close_error=f'{type(error).__name__}: {error}')
                exit_code = 2
        elapsed = time.monotonic() - began
        result.update(finished_utc=datetime.now(timezone.utc).isoformat(), runtime_seconds=elapsed,
                      compute_cost_estimate_usd=elapsed / 3600 * hourly_rate,
                      compute_hourly_usd=hourly_rate,
                      cost_scope='Process runtime only; total EC2 billing, bootstrap, storage and transfer require cloud lifecycle ledger.')
        atomic_json(args.output / 'result.json', result)
    print(json.dumps({'status': result['status'], 'runtime_seconds': result['runtime_seconds'],
                      'result': str(args.output / 'result.json')}, indent=2))
    return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
