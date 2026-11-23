"""Ownership and cost-scope regressions using synthetic, credential-free plans."""
import copy
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'cloud'))
from guards import ALLOWED, TAGGED, GuardError, validate_binding, validate_destroy_plan, validate_plan, validate_state

PROVIDER = 'registry.opentofu.org/hashicorp/aws'
EXPECTED = {'run_id': 'check-fixture', 'source_sha256': 'a' * 64, 'aws_account_id': '111122223333'}
VARIABLES = {
    'run_id': EXPECTED['run_id'], 'source_sha256': EXPECTED['source_sha256'],
    'region': 'us-east-1', 'ami_id': 'ami-0123456789abcdef0',
    'artifact_bucket': 'test-fixture-bucket', 'source_key': 'sources/checker/test.tar.gz',
    'instance_type': 'c7i.xlarge', 'availability_zone': 'us-east-1a',
    'volume_gib': 80, 'jobs': 4, 'max_minutes': 60, 'terminate_at_utc': '2026-11-05T07:00:00',
}
PLAN_BYTES = b'synthetic plan bytes, never executed'


def fixtures():
    stem = 'n1-' + EXPECTED['run_id']
    values = {address: {'id': address.replace('.', '-')} for address in ALLOWED}
    for address, value in values.items():
        if address.split('.')[0] in TAGGED:
            value['tags'] = {'Project': 'N', 'Run': EXPECTED['run_id'], 'SourceSHA256': EXPECTED['source_sha256']}
    for role in ('worker', 'deadline'):
        values['aws_iam_role.' + role].update(name=stem + '-' + role,
            arn='arn:aws:iam::111122223333:role/' + stem + '-' + role)
    values['aws_iam_instance_profile.worker'].update(name=stem+'-worker', role=stem+'-worker',
        arn='arn:aws:iam::111122223333:instance-profile/'+stem+'-worker')
    for resource in ('aws_iam_role_policy.worker_artifacts', 'aws_iam_role_policy_attachment.worker_ssm'):
        values[resource]['role'] = stem + '-worker'
    values['aws_iam_role_policy.deadline']['role'] = stem + '-deadline'
    for resource in ('aws_subnet.worker', 'aws_route_table.worker', 'aws_security_group.worker', 'aws_internet_gateway.worker'):
        values[resource]['vpc_id'] = values['aws_vpc.worker']['id']
    values['aws_subnet.worker']['availability_zone'] = VARIABLES['availability_zone']
    values['aws_route.worker'].update(route_table_id=values['aws_route_table.worker']['id'], gateway_id=values['aws_internet_gateway.worker']['id'])
    values['aws_route_table_association.worker'].update(route_table_id=values['aws_route_table.worker']['id'], subnet_id=values['aws_subnet.worker']['id'])
    values['aws_instance.worker'].update(subnet_id=values['aws_subnet.worker']['id'],
        iam_instance_profile=stem+'-worker', ami=VARIABLES['ami_id'], instance_type='c7i.xlarge',
        user_data='N1_MAX_MINUTES="60"\nsystemd-run --on-active=60m shutdown -h now\n',
        root_block_device=[{'volume_size': 80, 'delete_on_termination': True, 'encrypted': True}],
        instance_market_options=[{'market_type':'spot', 'spot_options':[{'spot_instance_type':'one-time',
            'instance_interruption_behavior':'terminate', 'max_price':'0.1785'}]}])
    values['aws_scheduler_schedule.deadline'].update(name=stem+'-deadline',
        schedule_expression='at('+VARIABLES['terminate_at_utc']+')', schedule_expression_timezone='UTC',
        action_after_completion='DELETE',
        arn='arn:aws:scheduler:us-east-1:111122223333:schedule/default/'+stem+'-deadline',
        target=[{'role_arn': values['aws_iam_role.deadline']['arn'],
                 'input': json.dumps({'InstanceIds': [values['aws_instance.worker']['id']]})}])
    def record(address, value):
        return {'address': address, 'mode': 'managed', 'provider_name': PROVIDER, 'values': copy.deepcopy(value)}
    resources = [record(address, value) for address, value in sorted(values.items())]
    plan = {
        'variables': {key:{'value':value} for key,value in VARIABLES.items()},
        'resource_changes': [{'address':address, 'mode':'managed', 'provider_name':PROVIDER,
            'change':{'actions':['create'], 'before':None, 'after':copy.deepcopy(value)}} for address,value in sorted(values.items())],
        'planned_values': {'root_module': {'resources': copy.deepcopy(resources)}},
    }
    state = {'values': {'root_module': {'resources': copy.deepcopy(resources)}}}
    preflight = {**EXPECTED, 'market':'spot', 'ec2_usd_per_hour_ceiling':.1785,
                 'plan_sha256':hashlib.sha256(PLAN_BYTES).hexdigest()}
    return plan, state, preflight


def change(plan, address):
    return next(record for record in plan['resource_changes'] if record['address'] == address)


def resource(state, address):
    return next(record for record in state['values']['root_module']['resources'] if record['address'] == address)


class CloudPlanGuards(unittest.TestCase):
    def setUp(self):
        self.plan, self.state, self.preflight = fixtures()

    def test_complete_owned_create_only_plan_is_allowed(self):
        validate_plan(self.plan, EXPECTED)
        validate_binding(self.plan, VARIABLES, self.preflight, PLAN_BYTES)

    def test_updates_deletes_and_replacements_are_rejected(self):
        for actions in [['update'], ['delete'], ['delete', 'create'], ['no-op']]:
            with self.subTest(actions=actions), self.assertRaises(GuardError):
                plan = copy.deepcopy(self.plan)
                change(plan, 'aws_instance.worker')['change']['actions'] = actions
                validate_plan(plan, EXPECTED)

    def test_create_cannot_claim_an_existing_prior_resource(self):
        change(self.plan, 'aws_instance.worker')['change']['before'] = {'id':'foreign-worker'}
        with self.assertRaises(GuardError):
            validate_plan(self.plan, EXPECTED)

    def test_extra_storage_resource_and_missing_deadline_are_rejected(self):
        extra = copy.deepcopy(self.plan['resource_changes'][0])
        extra['address'] = 'aws_s3_bucket.shared'
        self.plan['resource_changes'].append(extra)
        with self.assertRaises(GuardError):
            validate_plan(self.plan, EXPECTED)
        plan, _, _ = fixtures()
        plan['resource_changes'] = [r for r in plan['resource_changes'] if r['address'] != 'aws_scheduler_schedule.deadline']
        with self.assertRaises(GuardError):
            validate_plan(plan, EXPECTED)

    def test_duplicate_address_and_unexpected_provider_are_rejected(self):
        self.plan['resource_changes'].append(copy.deepcopy(self.plan['resource_changes'][0]))
        with self.assertRaises(GuardError):
            validate_plan(self.plan, EXPECTED)
        plan, _, _ = fixtures()
        change(plan, 'aws_instance.worker')['provider_name'] = 'example.org/untrusted/aws'
        with self.assertRaises(GuardError):
            validate_plan(plan, EXPECTED)

    def test_foreign_run_or_source_tag_cannot_claim_ownership(self):
        for key, value in [('Run', 'someone-elses-job'), ('SourceSHA256', 'b'*64)]:
            with self.subTest(key=key), self.assertRaises(GuardError):
                plan = copy.deepcopy(self.plan)
                change(plan, 'aws_instance.worker')['change']['after']['tags'][key] = value
                validate_plan(plan, EXPECTED)

    def test_saved_bytes_and_all_variables_are_bound(self):
        with self.assertRaises(GuardError):
            validate_binding(self.plan, VARIABLES, self.preflight, b'changed plan')
        for key, value in [('max_minutes', 1440), ('instance_type', 'p5.48xlarge'), ('region', 'eu-west-1')]:
            with self.subTest(key=key), self.assertRaises(GuardError):
                plan = copy.deepcopy(self.plan)
                plan['variables'][key]['value'] = value
                validate_binding(plan, VARIABLES, self.preflight, PLAN_BYTES)

    def test_market_price_and_interruption_behavior_are_bound(self):
        for key,value in [('max_price', '999'), ('spot_instance_type', 'persistent'), ('instance_interruption_behavior', 'stop')]:
            with self.subTest(key=key), self.assertRaises(GuardError):
                plan = copy.deepcopy(self.plan)
                change(plan,'aws_instance.worker')['change']['after']['instance_market_options'][0]['spot_options'][0][key] = value
                validate_binding(plan, VARIABLES, self.preflight, PLAN_BYTES)
        change(self.plan,'aws_instance.worker')['change']['after']['instance_market_options'] = []
        with self.assertRaises(GuardError):
            validate_binding(self.plan, VARIABLES, self.preflight, PLAN_BYTES)

    def test_shutdown_attribute_is_market_specific(self):
        # AWS rejects changing this attribute on one-time Spot instances.
        validate_binding(self.plan, VARIABLES, self.preflight, PLAN_BYTES)
        worker = change(self.plan, 'aws_instance.worker')['change']['after']
        worker['instance_initiated_shutdown_behavior'] = None
        validate_binding(self.plan, VARIABLES, self.preflight, PLAN_BYTES)
        for value in ('terminate', 'stop'):
            with self.subTest(spot_shutdown=value), self.assertRaises(GuardError):
                worker['instance_initiated_shutdown_behavior'] = value
                validate_binding(self.plan, VARIABLES, self.preflight, PLAN_BYTES)
        worker['instance_market_options'] = []
        self.preflight['market'] = 'on-demand'
        worker['instance_initiated_shutdown_behavior'] = 'terminate'
        validate_binding(self.plan, VARIABLES, self.preflight, PLAN_BYTES)
        for value in (None, 'stop'):
            with self.subTest(on_demand_shutdown=value), self.assertRaises(GuardError):
                worker['instance_initiated_shutdown_behavior'] = value
                validate_binding(self.plan, VARIABLES, self.preflight, PLAN_BYTES)

    def test_planned_worker_fields_cannot_override_safe_variables(self):
        for key,value in [('instance_type','p5.48xlarge'), ('ami','ami-00000000'),
                          ('instance_initiated_shutdown_behavior','stop'),
                          ('user_data','N1_MAX_MINUTES="1440"\nsystemd-run --on-active=1440m shutdown -h now')]:
            with self.subTest(key=key), self.assertRaises(GuardError):
                plan = copy.deepcopy(self.plan)
                change(plan,'aws_instance.worker')['change']['after'][key] = value
                validate_binding(plan, VARIABLES, self.preflight, PLAN_BYTES)
        for key,value in [('volume_size',10000), ('encrypted',False), ('delete_on_termination',False)]:
            with self.subTest(disk_field=key), self.assertRaises(GuardError):
                plan = copy.deepcopy(self.plan)
                change(plan,'aws_instance.worker')['change']['after']['root_block_device'][0][key] = value
                validate_binding(plan, VARIABLES, self.preflight, PLAN_BYTES)

    def test_planned_zone_and_deadline_cannot_override_safe_variables(self):
        for address,key,value in [('aws_subnet.worker','availability_zone','eu-west-1a'),
                                  ('aws_scheduler_schedule.deadline','schedule_expression','at(2099-01-01T00:00:00)'),
                                  ('aws_scheduler_schedule.deadline','action_after_completion','NONE')]:
            with self.subTest(field=key), self.assertRaises(GuardError):
                plan = copy.deepcopy(self.plan)
                change(plan,address)['change']['after'][key] = value
                validate_binding(plan, VARIABLES, self.preflight, PLAN_BYTES)


class CloudStateGuards(unittest.TestCase):
    def setUp(self):
        self.plan, self.state, self.preflight = fixtures()

    def test_full_and_safe_partial_owned_states_are_allowed(self):
        self.assertEqual(set(validate_state(self.state, EXPECTED)), ALLOWED)
        partial = {'values':{'root_module':{'resources':[resource(self.state,'aws_vpc.worker')]}}}
        self.assertEqual(set(validate_state(partial, EXPECTED)), {'aws_vpc.worker'})

    def test_foreign_account_iam_role_rejected(self):
        resource(self.state,'aws_iam_role.worker')['values']['arn'] = 'arn:aws:iam::999999999999:role/n1-check-fixture-worker'
        with self.assertRaises(GuardError):
            validate_state(self.state, EXPECTED)

    def test_owned_tags_do_not_authorize_foreign_parent_resources(self):
        for address, key in [('aws_subnet.worker','vpc_id'), ('aws_route.worker','gateway_id'),
                             ('aws_route_table_association.worker','route_table_id'),
                             ('aws_instance.worker','iam_instance_profile'),
                             ('aws_iam_role_policy.worker_artifacts','role')]:
            with self.subTest(address=address), self.assertRaises(GuardError):
                state = copy.deepcopy(self.state)
                resource(state,address)['values'][key] = 'foreign-parent'
                validate_state(state, EXPECTED)

    def test_scheduler_cannot_target_another_worker(self):
        resource(self.state,'aws_scheduler_schedule.deadline')['values']['target'][0]['input'] = json.dumps({'InstanceIds':['foreign-worker']})
        with self.assertRaises(GuardError):
            validate_state(self.state, EXPECTED)

    def test_shared_bucket_cannot_enter_destroy_state(self):
        self.state['values']['root_module']['resources'].append({'address':'aws_s3_bucket.shared',
            'mode':'managed', 'provider_name':PROVIDER, 'values':{'id':'shared-bucket'}})
        with self.assertRaises(GuardError):
            validate_state(self.state, EXPECTED)

    def test_missing_state_id_cannot_claim_an_owned_resource(self):
        resource(self.state,'aws_vpc.worker')['values']['id'] = None
        with self.assertRaises(GuardError):
            validate_state(self.state, EXPECTED)

    def test_absent_parent_cannot_match_a_null_parent_field(self):
        for address in ('aws_iam_role_policy.worker_artifacts', 'aws_iam_instance_profile.worker'):
            with self.subTest(address=address), self.assertRaises(GuardError):
                item = copy.deepcopy(resource(self.state,address))
                item['values']['role'] = None
                validate_state({'values':{'root_module':{'resources':[item]}}}, EXPECTED)

    def test_destroy_plan_uses_only_verified_ids_and_deletions(self):
        owned = validate_state(self.state, EXPECTED)
        destroy = {'resource_changes':[{'address':address, 'mode':'managed', 'provider_name':PROVIDER,
                    'change':{'actions':['delete'], 'before':values, 'after':None}} for address,values in owned.items()]}
        validate_destroy_plan(destroy, owned)
        for edit in ('foreign_id', 'update', 'extra', 'provider', 'duplicate'):
            with self.subTest(edit=edit), self.assertRaises(GuardError):
                modified = copy.deepcopy(destroy)
                if edit == 'foreign_id':
                    modified['resource_changes'][0]['change']['before']['id'] = 'another-resource'
                elif edit == 'update':
                    modified['resource_changes'][0]['change']['actions'] = ['update']
                elif edit == 'extra':
                    modified['resource_changes'][0]['address'] = 'aws_s3_bucket.shared'
                elif edit == 'provider':
                    modified['resource_changes'][0]['provider_name'] = 'example.org/untrusted/aws'
                else:
                    modified['resource_changes'].append(copy.deepcopy(modified['resource_changes'][0]))
                validate_destroy_plan(modified, owned)


if __name__ == '__main__':
    unittest.main()
