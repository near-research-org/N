"""Fail-closed ownership checks for this one disposable checker stack."""
import hashlib

ALLOWED = {
    'aws_iam_instance_profile.worker', 'aws_iam_role.deadline', 'aws_iam_role.worker',
    'aws_iam_role_policy.deadline', 'aws_iam_role_policy.worker_artifacts',
    'aws_iam_role_policy_attachment.worker_ssm', 'aws_instance.worker',
    'aws_internet_gateway.worker', 'aws_route.worker', 'aws_route_table.worker',
    'aws_route_table_association.worker', 'aws_scheduler_schedule.deadline',
    'aws_security_group.worker', 'aws_subnet.worker', 'aws_vpc.worker',
}
DATA = {'data.aws_caller_identity.current', 'data.aws_partition.current'}
TAGGED = {'aws_iam_instance_profile', 'aws_iam_role', 'aws_instance',
          'aws_internet_gateway', 'aws_route_table', 'aws_security_group',
          'aws_subnet', 'aws_vpc'}
PROVIDERS = {'registry.opentofu.org/hashicorp/aws', 'registry.terraform.io/hashicorp/aws'}


class GuardError(ValueError):
    pass


def owner_tags(values, expected):
    tags = values.get('tags') or {}
    if any(tags.get(k) != v for k, v in {'Project':'N','Run':expected['run_id'],
                                       'SourceSHA256':expected['source_sha256']}.items()):
        raise GuardError('Resource does not have this run/source ownership tags')


def names(address, values, expected):
    stem = 'n1-' + expected['run_id']
    expected_name = {'aws_iam_role.worker':stem+'-worker',
                     'aws_iam_role.deadline':stem+'-deadline',
                     'aws_iam_instance_profile.worker':stem+'-worker',
                     'aws_scheduler_schedule.deadline':stem+'-deadline'}.get(address)
    if expected_name and values.get('name') != expected_name:
        raise GuardError(f'{address}: wrong owned name')
    role = {'aws_iam_instance_profile.worker':stem+'-worker',
            'aws_iam_role_policy_attachment.worker_ssm':stem+'-worker',
            'aws_iam_role_policy.worker_artifacts':stem+'-worker',
            'aws_iam_role_policy.deadline':stem+'-deadline'}.get(address)
    if role and values.get('role') not in (None, role):
        raise GuardError(f'{address}: wrong parent IAM role')
    if values.get('arn') and address.startswith(('aws_iam_', 'aws_scheduler_')):
        if ':'+expected['aws_account_id']+':' not in values['arn']:
            raise GuardError(f'{address}: wrong AWS account in ARN')


def flatten(module):
    result = list(module.get('resources', []))
    for child in module.get('child_modules', []):
        result.extend(flatten(child))
    return result


def validate_plan(plan, expected):
    """Launch plan: every expected resource is a new create, never an update/delete."""
    found = set()
    for resource in plan.get('resource_changes', []):
        address = resource['address']
        if resource.get('provider_name') not in PROVIDERS:
            raise GuardError(f'{address}: unexpected provider')
        if resource.get('mode', 'managed') == 'data':
            if address not in DATA or resource['change']['actions'] not in (['read'], ['no-op']):
                raise GuardError('Unexpected data resource/action')
            continue
        if address not in ALLOWED or address in found:
            raise GuardError(f'Unexpected or duplicate managed resource: {address}')
        found.add(address)
        change = resource['change']
        if change['actions'] != ['create'] or change.get('before') is not None:
            raise GuardError(f'{address}: launch plan must only create new resources')
        values = change.get('after') or {}
        names(address, values, expected)
        if address.split('.')[0] in TAGGED:
            owner_tags(values, expected)
    if found != ALLOWED:
        raise GuardError('Launch plan is missing expected resources')
    planned = flatten(plan.get('planned_values', {}).get('root_module', {}))
    if {r['address'] for r in planned if r.get('mode') == 'managed'} != ALLOWED:
        raise GuardError('Planned resource set differs from expected stack')


def validate_binding(plan, variables, preflight, plan_bytes):
    """Bind every saved plan variable, file bytes, market and current account."""
    if hashlib.sha256(plan_bytes).hexdigest() != preflight['plan_sha256']:
        raise GuardError('Saved worker plan SHA differs from reviewed preflight')
    actual = {k:v['value'] for k,v in plan.get('variables', {}).items()}
    if actual != variables:
        raise GuardError('Saved plan variables differ from prepared variables')
    if variables['run_id'] != preflight['run_id'] or variables['source_sha256'] != preflight['source_sha256']:
        raise GuardError('Run/source differs from preflight')
    worker = next(r['change']['after'] for r in plan['resource_changes'] if r['address']=='aws_instance.worker')
    if worker.get('instance_type') != variables['instance_type'] or worker.get('ami') != variables['ami_id']:
        raise GuardError('Worker type/AMI differs from prepared variables')
    shutdown = worker.get('instance_initiated_shutdown_behavior')
    if preflight['market'] == 'spot':
        if shutdown is not None:
            raise GuardError('Spot must omit the unsupported instance-initiated shutdown option')
    elif shutdown != 'terminate':
        raise GuardError('On-demand worker shutdown must terminate')
    disks = worker.get('root_block_device') or []
    if isinstance(disks,dict): disks=[disks]
    if len(disks)!=1 or disks[0].get('volume_size') != variables['volume_gib'] or not disks[0].get('encrypted') or not disks[0].get('delete_on_termination'):
        raise GuardError('Worker disk differs from bounded encrypted configuration')
    resources={r['address']:r['change'].get('after') or {} for r in plan['resource_changes']}
    if resources['aws_subnet.worker'].get('availability_zone') != variables['availability_zone']:
        raise GuardError('Subnet location differs from prepared variables')
    schedule=resources['aws_scheduler_schedule.deadline']
    if schedule.get('schedule_expression') != 'at('+variables['terminate_at_utc']+')' or schedule.get('action_after_completion') != 'DELETE':
        raise GuardError('Independent termination deadline differs from prepared variables')
    script=worker.get('user_data') or ''
    if f'N1_MAX_MINUTES="{variables["max_minutes"]}"' not in script or f'--on-active={variables["max_minutes"]}m' not in script:
        raise GuardError('Worker runtime budget differs from prepared variables')
    markets = worker.get('instance_market_options') or []
    if isinstance(markets, dict): markets = [markets]
    if preflight['market']=='spot':
        if len(markets)!=1 or markets[0].get('market_type')!='spot':
            raise GuardError('Saved plan is not the reviewed Spot market')
        options=markets[0].get('spot_options') or []
        if isinstance(options,dict):options=[options]
        if len(options)!=1 or options[0].get('spot_instance_type')!='one-time' or options[0].get('instance_interruption_behavior')!='terminate' or float(options[0].get('max_price',0)) != preflight['ec2_usd_per_hour_ceiling']:
            raise GuardError('Spot lifetime/interruption/price differs from preflight')
    elif markets:
        raise GuardError('Unexpected Spot options in on-demand plan')


def validate_state(document, expected):
    """Partial state may contain a subset, but every item must belong to this run."""
    resources = flatten(document.get('values', {}).get('root_module', {}))
    found = {}
    for resource in resources:
        address = resource['address']
        if resource.get('mode') == 'data':
            if address not in DATA:
                raise GuardError('Unexpected data resource in state')
            continue
        if address not in ALLOWED or address in found or resource.get('provider_name') not in PROVIDERS:
            raise GuardError(f'Unexpected/duplicate/provider-mismatched state resource: {address}')
        values = resource.get('values') or {}
        if not isinstance(values.get('id'), str) or not values['id']:
            raise GuardError(f'{address}: missing state resource identity')
        found[address] = values
        names(address, values, expected)
        if address.split('.')[0] in TAGGED:
            owner_tags(values, expected)
    def ident(address):
        if address not in found or not found[address].get('id'):
            raise GuardError(f'Missing owned parent: {address}')
        return found[address]['id']
    for address, values in found.items():
        kind=address.split('.')[0]
        if kind in ('aws_subnet','aws_route_table','aws_security_group','aws_internet_gateway'):
            if values.get('vpc_id') != ident('aws_vpc.worker'):
                raise GuardError(f'{address}: wrong owned VPC')
        if kind == 'aws_route':
            if values.get('route_table_id') != ident('aws_route_table.worker') or values.get('gateway_id') != ident('aws_internet_gateway.worker'):
                raise GuardError('Route parents are not owned')
        if kind == 'aws_route_table_association':
            if values.get('route_table_id') != ident('aws_route_table.worker') or values.get('subnet_id') != ident('aws_subnet.worker'):
                raise GuardError('Route association parents are not owned')
        if kind == 'aws_instance':
            if values.get('subnet_id') != ident('aws_subnet.worker') or values.get('iam_instance_profile') != found.get('aws_iam_instance_profile.worker',{}).get('name'):
                raise GuardError('Instance parents are not owned')
        if kind in ('aws_iam_role_policy','aws_iam_role_policy_attachment'):
            parent = 'aws_iam_role.deadline' if address=='aws_iam_role_policy.deadline' else 'aws_iam_role.worker'
            ident(parent)
            if not found[parent].get('name') or values.get('role') != found[parent]['name']:
                raise GuardError('IAM policy parent is not owned')
        if kind == 'aws_iam_instance_profile':
            ident('aws_iam_role.worker')
            if values.get('role') != found['aws_iam_role.worker'].get('name'):
                raise GuardError('Instance profile parent is not owned')
        if kind == 'aws_scheduler_schedule':
            ident('aws_iam_role.deadline')
            import json
            target=values.get('target') or []
            if isinstance(target,dict):target=[target]
            if len(target)!=1 or target[0].get('role_arn') != found.get('aws_iam_role.deadline',{}).get('arn'):
                raise GuardError('Scheduler role is not owned')
            if json.loads(target[0].get('input','{}')).get('InstanceIds') != [ident('aws_instance.worker')]:
                raise GuardError('Scheduler target is not owned')
    return found


def validate_destroy_plan(plan, owned):
    seen=set()
    for resource in plan.get('resource_changes', []):
        address=resource['address']
        if resource.get('provider_name') not in PROVIDERS:
            raise GuardError('Unexpected destroy provider')
        if resource.get('mode')=='data':
            if address not in DATA: raise GuardError('Unexpected destroy data resource')
            continue
        if address in seen: raise GuardError('Duplicate destroy resource')
        seen.add(address)
        if address not in owned or resource['change']['actions'] not in (['delete'],['no-op']):
            raise GuardError('Destroy plan includes unowned resource or non-delete action')
        if resource['change'].get('before',{}).get('id') != owned[address].get('id'):
            raise GuardError('Destroy plan resource identity changed')
