"""Validated external likelihood receipts and conservative matched comparisons.

Receipts describe evaluations, not fitted models. Their provenance is an assertion
by the evaluator, not a cryptographic attestation of the scientific calculation.
"""
import json
import math
import re

from scoring import ValidationError, read_json


def _number(value):
    try:
        return not isinstance(value, bool) and isinstance(value, (int, float)) and math.isfinite(value)
    except OverflowError:
        return False


def _digest(value):
    return isinstance(value, str) and re.fullmatch(r'[0-9a-f]{64}', value) is not None


def _json_settings(value):
    if value is None or isinstance(value, (str, bool)) or _number(value):
        return True
    if isinstance(value, list):
        return all(_json_settings(v) for v in value)
    return isinstance(value, dict) and all(isinstance(k, str) and _json_settings(v) for k, v in value.items())


def validate_result(result):
    if not isinstance(result, dict) or result.get('schema_version') != 1 or result.get('status') != 'evaluated':
        raise ValidationError('likelihood report must be a completed schema-1 evaluation')
    rows = result.get('likelihoods')
    if not isinstance(rows, list) or not rows:
        raise ValidationError('likelihood report needs component values')
    names = set()
    for row in rows:
        if not isinstance(row, dict):
            raise ValidationError('likelihood components must be objects')
        name = row.get('name')
        if not isinstance(name, str) or not name or name in names:
            raise ValidationError('likelihood report needs unique component names')
        names.add(name)
        if not all(_number(row.get(k)) for k in ('loglike', 'minus2_loglike')):
            raise ValidationError('nonfinite or invalid likelihood value')
        if not math.isclose(row['minus2_loglike'], -2 * row['loglike'], rel_tol=1e-12, abs_tol=1e-12):
            raise ValidationError('inconsistent likelihood component')
    total = result.get('joint_minus2_loglike')
    if not _number(total):
        raise ValidationError('invalid joint likelihood')
    try:
        component_sum = math.fsum(row['minus2_loglike'] for row in rows)
    except OverflowError as error:
        raise ValidationError('likelihood component total overflows') from error
    if not math.isclose(total, component_sum, rel_tol=1e-12, abs_tol=1e-12):
        raise ValidationError('inconsistent joint likelihood total')
    if 'conditioning' in result and not isinstance(result['conditioning'], str):
        raise ValidationError('likelihood conditioning must be text')
    if 'limitations' in result and (not isinstance(result['limitations'], list) or
                                  not all(isinstance(x, str) for x in result['limitations'])):
        raise ValidationError('likelihood limitations must be a list of text')
    contract = result.get('comparison_contract')
    if contract is not None:
        if not isinstance(contract, dict) or contract.get('schema_version') != 1:
            raise ValidationError('invalid likelihood comparison contract version')
        if not _digest(contract.get('data_sha256')):
            raise ValidationError('likelihood comparison contract needs data SHA-256')
        if not isinstance(result.get('data'), dict) or result['data'].get('sha256') != contract['data_sha256']:
            raise ValidationError('likelihood comparison data hash disagrees with receipt')
        versions = contract.get('runtime_versions')
        if not isinstance(versions, dict) or not {'cobaya', 'numpy', 'scipy'} <= versions.keys() or not all(
                isinstance(k, str) and isinstance(v, str) and v for k, v in versions.items()):
            raise ValidationError('likelihood comparison needs runtime versions')
        reported_versions = result.get('versions', {})
        if not isinstance(reported_versions, dict) or any(
                reported_versions[k] != versions[k] for k in versions.keys() & reported_versions.keys()):
            raise ValidationError('likelihood comparison runtime versions contradict receipt')
        components = contract.get('components')
        if not isinstance(components, dict) or set(components) != names:
            raise ValidationError('likelihood comparison contract components differ from evaluated components')
        for component in components.values():
            if not isinstance(component, dict) or not _digest(component.get('implementation_sha256')):
                raise ValidationError('likelihood comparison needs implementation SHA-256')
            if not isinstance(component.get('settings'), dict) or not _json_settings(component['settings']):
                raise ValidationError('likelihood comparison needs finite JSON settings')
    return result


def load_likelihood_result(path):
    return validate_result(read_json(path))


def _difference(theory, reference):
    value = theory - reference
    if not _number(value):
        raise ValidationError('likelihood difference overflows')
    return value


def compare_likelihoods(reference, theory):
    """Only report deltas for complete, matching evaluation contracts.

    Parameter values/theory backend may differ; data, likelihood implementation,
    configuration and numeric library versions must match. Priors are never added.
    Missing or mismatched evidence remains visible with no statistical verdict.
    """
    for result in (reference, theory):
        if result is not None:
            validate_result(result)
    ref_rows = {r['name']: r for r in reference['likelihoods']} if reference else {}
    theory_rows = {r['name']: r for r in theory['likelihoods']} if theory else {}
    reasons = []
    if reference is None:
        reasons.append('No reference likelihood evaluation supplied.')
    if theory is None:
        reasons.append('No theory likelihood evaluation supplied.')
    if reference is not None and theory is not None:
        a, b = reference.get('comparison_contract'), theory.get('comparison_contract')
        if not a or not b:
            reasons.append('At least one evaluation lacks a verified-data and implementation comparison contract.')
        if set(ref_rows) != set(theory_rows):
            reasons.append('Evaluated likelihood component sets differ.')
        if a and b:
            if a['data_sha256'] != b['data_sha256']:
                reasons.append('Likelihood data manifest hashes differ.')
            if a['runtime_versions'] != b['runtime_versions']:
                reasons.append('Likelihood runtime versions differ.')
            for name in sorted(set(a['components']) & set(b['components'])):
                left, right = a['components'][name], b['components'][name]
                if left['implementation_sha256'] != right['implementation_sha256']:
                    reasons.append(f'{name}: likelihood implementation hashes differ.')
                if json.dumps(left['settings'], sort_keys=True) != json.dumps(right['settings'], sort_keys=True):
                    reasons.append(f'{name}: resolved likelihood settings differ.')
    matched = not reasons
    rows = []
    for name in sorted(ref_rows.keys() | theory_rows.keys()):
        r, t = ref_rows.get(name), theory_rows.get(name)
        rows.append({'name': name,
                     'reference_minus2_loglike': r['minus2_loglike'] if r else None,
                     'theory_minus2_loglike': t['minus2_loglike'] if t else None,
                     'delta_minus2_loglike': _difference(t['minus2_loglike'], r['minus2_loglike']) if matched else None,
                     'reference_status': 'evaluated' if r else 'open',
                     'theory_status': 'evaluated' if t else 'open'})
    return {'status': 'matched' if matched else 'unavailable', 'reasons': reasons,
            'components': rows,
            'reference_joint_minus2_loglike': reference['joint_minus2_loglike'] if reference else None,
            'theory_joint_minus2_loglike': theory['joint_minus2_loglike'] if theory else None,
            'delta_joint_minus2_loglike': _difference(theory['joint_minus2_loglike'], reference['joint_minus2_loglike']) if matched else None,
            'method': 'Delta is theory minus reference at the supplied points; priors are excluded.',
            'limitations': ['Separate from scalar catalogue chi-square; overlapping data must not be added twice.',
                            'No best-fit, p-value, model ranking, or complexity-adjusted inference follows from fixed-point likelihood differences.',
                            'Matching verifies receipt provenance fields, not the truth of an external evaluator.']}
