"""Compose explicitly reviewed disjoint observations without hiding exclusions."""
import hashlib
import json
import math

from likelihoods import validate_result
from scoring import ValidationError


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':'),
                                     ensure_ascii=False, allow_nan=False).encode()).hexdigest()


def observation_fingerprint(entry):
    return fingerprint({key: value for key, value in entry.items() if key != 'reference'})


def covariance_fingerprint(catalogue, ids):
    groups = [group for group in catalogue.get('covariance_groups', []) if set(group['ids']) & set(ids)]
    return fingerprint(sorted(groups, key=lambda group: group['id']))


def validate_policy(policy, catalogue):
    if not isinstance(policy, dict) or policy.get('schema_version') != 1:
        raise ValidationError('composition policy must be a schema-1 object')
    if not isinstance(policy.get('id'), str) or not policy['id']:
        raise ValidationError('composition policy needs an ID')
    digest = policy.get('likelihood_contract_sha256')
    if not isinstance(digest, str) or len(digest) != 64 or any(c not in '0123456789abcdef' for c in digest):
        raise ValidationError('composition policy needs a likelihood-contract hash')
    areas = policy.get('likelihood_areas')
    if not isinstance(areas, dict) or not areas or any(not isinstance(k, str) or not k or
            not isinstance(v, str) or not v for k, v in areas.items()):
        raise ValidationError('composition policy needs likelihood-to-area assignments')
    selected = policy.get('independent_scalar_entries')
    if not isinstance(selected, list):
        raise ValidationError('composition policy needs an explicit scalar entry list')
    entries = {entry['id']: entry for entry in catalogue['entries']}
    seen = set()
    for item in selected:
        if not isinstance(item, dict) or item.get('id') not in entries or item['id'] in seen:
            raise ValidationError('composition policy has unknown or duplicate scalar IDs')
        seen.add(item['id'])
        if not isinstance(item.get('basis'), str) or not item['basis']:
            raise ValidationError('composition policy needs each scalar independence basis')
        if item.get('observation_sha256') != observation_fingerprint(entries[item['id']]):
            raise ValidationError(f"composition policy observation fingerprint mismatch: {item['id']}")
    if policy.get('measurement_covariance_sha256') != covariance_fingerprint(catalogue, seen):
        raise ValidationError('composition policy measurement covariance fingerprint mismatch')
    if not isinstance(policy.get('assumptions'), list) or not policy['assumptions'] or not all(
            isinstance(s, str) and s for s in policy['assumptions']):
        raise ValidationError('composition policy needs explicit factorization assumptions')
    return seen


def compose_statistics(catalogue, scalar_score, evaluation, policy):
    """Return area/total -2lnL only for the reviewed likelihood/data selection.

    Existing scalar chi-square remains unchanged. Symmetric Gaussian components
    include log(det(2*pi*C)), so different prediction errors cannot improve the
    likelihood merely by inflating error bars. Unknown/asymmetric/periodic
    densities and unreviewed overlaps remain outside this composition.
    """
    result = {'status': 'unavailable', 'total_minus2_loglike': None, 'areas': {},
              'components': [], 'excluded_scalar_components': [], 'reasons': [],
              'policy_id': policy.get('id') if isinstance(policy, dict) else None,
              'policy_sha256': fingerprint(policy) if policy is not None else None,
              'limitations': ['A selected-data likelihood under the stated factorization assumptions, not a full-catalogue goodness of fit.',
                             'Absolute Gaussian density values depend on catalogue units; only matching data/units can be compared.',
                             'No priors, best-fit claim, p-value or model-complexity penalty is included.']}
    if policy is None:
        result['reasons'].append('No reviewed scalar/full-likelihood composition policy supplied.')
        return result
    allowed = validate_policy(policy, catalogue)
    result['assumptions'] = policy['assumptions']
    if evaluation is None:
        result['reasons'].append('No full-likelihood evaluation supplied.')
        return result
    validate_result(evaluation)
    contract = evaluation.get('comparison_contract')
    if not contract or fingerprint(contract) != policy['likelihood_contract_sha256']:
        result['reasons'].append('Evaluation contract does not match the reviewed composition policy.')
        return result
    if {row['name'] for row in evaluation['likelihoods']} != set(policy['likelihood_areas']):
        raise ValidationError('composition policy area assignments differ from evaluated likelihoods')
    if scalar_score is not None:
        for component in scalar_score['components']:
            reason = None
            if not set(component['ids']) <= allowed:
                reason = 'Independence from the full-likelihood data has not been established by this policy.'
            elif not component.get('gaussian_likelihood'):
                reason = 'No normalized symmetric Gaussian density is available for this component.'
            if reason:
                result['excluded_scalar_components'].append({'id': component['id'], 'ids': component['ids'], 'reason': reason})
                continue
            kind = 'covariance' if component['method'] == 'joint Gaussian covariance' else 'independent'
            result['components'].append({'id': 'scalar:' + kind + ':' + component['id'], 'catalogue_ids': component['ids'],
                'areas': component['areas'], 'kind': 'normalized Gaussian',
                'minus2_loglike': component['gaussian_likelihood']['minus2_loglike'],
                'chi2': component['chi2'], 'log_normalization': component['gaussian_likelihood']['log_normalization'],
                'density_units': component['gaussian_likelihood']['density_units']})
    for row in evaluation['likelihoods']:
        result['components'].append({'id': 'likelihood:' + row['name'], 'catalogue_ids': [],
            'areas': [policy['likelihood_areas'][row['name']]], 'kind': 'native full likelihood',
            'minus2_loglike': row['minus2_loglike']})
    try:
        total = math.fsum(row['minus2_loglike'] for row in result['components'])
        if not math.isfinite(total):
            raise OverflowError
        area_names = sorted({area for row in result['components'] for area in row['areas']})
        for area in area_names:
            # A cross-area covariance component belongs to the total only.
            members = [row for row in result['components'] if row['areas'] == [area]]
            result['areas'][area] = {'minus2_loglike': math.fsum(row['minus2_loglike'] for row in members) if members else None,
                                     'component_ids': [row['id'] for row in members]}
    except OverflowError as error:
        raise ValidationError('composed likelihood arithmetic exceeds finite precision') from error
    result.update(status='composed', total_minus2_loglike=total,
                  included_scalar_entries=sum(len(row['catalogue_ids']) for row in result['components']),
                  native_likelihood_components=len(evaluation['likelihoods']))
    return result


def compare_compositions(reference, theory, likelihood_comparison):
    reasons = []
    if reference['status'] != 'composed' or theory['status'] != 'composed':
        reasons.append('Both sides need an available composed likelihood.')
    if reference.get('policy_sha256') != theory.get('policy_sha256'):
        reasons.append('Composition policies differ.')
    if likelihood_comparison['status'] != 'matched':
        reasons.append('The native likelihood evaluations are not matched.')
    for result in (reference, theory):
        ids = [row['id'] for row in result['components']]
        if len(ids) != len(set(ids)):
            raise ValidationError('duplicate composed likelihood component IDs')
    left = {row['id']: (row['catalogue_ids'], row.get('density_units')) for row in reference['components']}
    right = {row['id']: (row['catalogue_ids'], row.get('density_units')) for row in theory['components']}
    if left != right:
        reasons.append('Composed scalar coverage or catalogue units differ.')
    delta = None
    if not reasons:
        delta = theory['total_minus2_loglike'] - reference['total_minus2_loglike']
        if not math.isfinite(delta):
            raise ValidationError('composed likelihood difference exceeds finite precision')
    return {'status': 'matched' if not reasons else 'unavailable', 'reasons': reasons,
            'delta_minus2_loglike': delta,
            'convention': 'Theory minus reference for exactly matching selected data and units; includes Gaussian normalization, excludes priors.'}
