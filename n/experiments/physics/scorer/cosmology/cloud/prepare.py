#!/usr/bin/env python3
"""Prepare an isolated bounded worker plan; never upload, apply or destroy."""
import argparse
import datetime as dt
import gzip
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tarfile
from guards import validate_plan

ROOT = Path(__file__).resolve().parents[6]
CHECKER = ROOT / 'n/experiments/physics/scorer'


def run(args, *, env=None, text=True):
    completed = subprocess.run(args, cwd=ROOT, env=env, check=True, capture_output=True, text=text)
    return completed.stdout


def tool(name):
    found = shutil.which(name)
    if found:
        return found
    matches = sorted(Path('/nix/store').glob(f'*{name if name != "tofu" else "opentofu"}*/bin/{name}'))
    if not matches:
        raise SystemExit(f'{name} not found; enter nix develop .#cosmology-deploy')
    return str(matches[-1])


def aws_environment(aws):
    # Provider login_session support varies; pass the CLI's current temporary session
    # only in the child process environment. Never print or write credential values.
    credentials = json.loads(run([aws, 'configure', 'export-credentials', '--format', 'process']))
    env = os.environ.copy()
    env.update({'AWS_ACCESS_KEY_ID': credentials['AccessKeyId'],
                'AWS_SECRET_ACCESS_KEY': credentials['SecretAccessKey'],
                'AWS_SESSION_TOKEN': credentials['SessionToken'], 'AWS_PAGER': ''})
    return env


def source_names():
    required = ['flake.nix', 'flake.lock']
    tracked = run(['git', 'ls-files', '-z', '--', 'n/experiments/physics/scorer'], text=False).decode().split('\0')
    untracked = run(['git', 'ls-files', '-z', '--others', '--exclude-standard', '--', 'n/experiments/physics/scorer'], text=False).decode().split('\0')
    names = sorted(set(required + [x for x in tracked + untracked if x]))
    return names


def bundle(state):
    names = source_names()
    records = []
    for name in names:
        path = ROOT / name
        if not path.is_file() or path.is_symlink():
            raise SystemExit(f'Not a regular source file: {name}')
        if '/work/' in name or '/.venv/' in name:
            raise SystemExit(f'Unexpected local state in bundle list: {name}')
        records.append({'path': name, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()})
    archive = state / 'source.tar.gz'
    with archive.open('wb') as raw, gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode='w') as tar:
            for name in names:
                path = ROOT / name
                info = tar.gettarinfo(str(path), arcname=name)
                info.uid = info.gid = info.mtime = 0
                info.uname = info.gname = ''
                info.mode = 0o755 if path.stat().st_mode & 0o111 else 0o644
                with path.open('rb') as handle:
                    tar.addfile(info, handle)
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    manifest = {'archive_sha256': digest, 'files': records,
                'git_head': run(['git', 'rev-parse', 'HEAD']).strip(),
                'working_tree_changes': run(['git', 'status', '--short', '--', 'flake.nix', 'flake.lock', 'n/experiments/physics/scorer']).splitlines()}
    (state / 'source-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    return digest


def availability_zone(value):
    if not re.fullmatch(r"[a-z]{2}(?:-[a-z]+)+-[0-9]+[a-z]", value):
        raise argparse.ArgumentTypeError('Use a concrete standard availability zone, such as us-east-1a')
    return value


def offered_zones(zones, requested, region):
    if not zones:
        raise SystemExit('Requested instance type not offered')
    if requested is None:
        return zones
    if not re.fullmatch(re.escape(region) + r"[a-z]", requested):
        raise SystemExit('Requested availability zone does not belong to the configured region')
    if requested not in zones:
        raise SystemExit('Requested instance type is not offered in the requested availability zone')
    return [requested]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--state', type=Path, default=CHECKER / 'work/cloud/pilot')
    p.add_argument('--existing-vars', type=Path, default=ROOT.parent / 'N/.n-cloud/worker/terraform.tfvars.json')
    p.add_argument('--minutes', type=int, default=60)
    p.add_argument('--market', choices=['on-demand','spot'], default='on-demand')
    p.add_argument('--run-id')
    p.add_argument('--availability-zone', type=availability_zone,
                   help='Restrict the worker to this offered zone; Spot still requires a price below the ceiling')
    a = p.parse_args()
    state = a.state.resolve()
    if not state.is_relative_to(CHECKER / 'work'):
        raise SystemExit('State must remain under checker/work/')
    if not 10 <= a.minutes <= 90:
        raise SystemExit('Pilot budget must be 10–90 minutes')
    if state.exists() and any(state.glob('terraform.tfstate*')):
        raise SystemExit('Refusing to prepare over existing state; inspect and clean up that run first')
    state.mkdir(parents=True, exist_ok=True)
    base = json.loads(a.existing_vars.read_text())
    aws, tofu, nix = tool('aws'), tool('tofu'), tool('nix')
    env = aws_environment(aws)
    nix_command = [nix, '--extra-experimental-features', 'nix-command flakes']
    config = Path(run([*nix_command, 'build', '--print-out-paths', '--no-link',
                       f'{ROOT}#cosmology-deploy-config'], env=env).strip())
    settings = json.loads((config / 'settings.json').read_text())
    now = dt.datetime.now(dt.timezone.utc)
    run_id = a.run_id or now.strftime('check-%m%d-%H%M%S')
    region, ami = base['region'], base['ami_id']
    def call(*args):
        return json.loads(run([aws, *args, '--region', region, '--output', 'json', '--no-cli-pager'], env=env))
    account_id = call('sts', 'get-caller-identity')['Account']
    images = call('ec2', 'describe-images', '--image-ids', ami)['Images']
    if len(images) != 1 or images[0]['State'] != 'available' or images[0]['Architecture'] != 'x86_64' or images[0]['OwnerId'] != settings['amiOwner']:
        raise SystemExit('Pinned AMI verification failed')
    instance_type = settings['instanceType']
    offers = call('ec2', 'describe-instance-type-offerings', '--location-type', 'availability-zone',
                  '--filters', f'Name=instance-type,Values={instance_type}')['InstanceTypeOfferings']
    zones = offered_zones(sorted(x['Location'] for x in offers), a.availability_zone, region)
    filters = [{'Type':'TERM_MATCH','Field':k,'Value':v} for k,v in {
        'instanceType':instance_type,'location':'US East (N. Virginia)', 'operatingSystem':'Linux',
        'tenancy':'Shared','preInstalledSw':'NA','capacitystatus':'Used'}.items()]
    price_response = call('pricing', 'get-products', '--service-code', 'AmazonEC2', '--filters', json.dumps(filters))
    prices=[]
    for product in map(json.loads, price_response['PriceList']):
        for term in product['terms'].get('OnDemand', {}).values():
            for dimension in term['priceDimensions'].values():
                if dimension['unit'] == 'Hrs':
                    prices.append(float(dimension['pricePerUnit']['USD']))
    if len(set(prices)) != 1:
        raise SystemExit('Expected one on-demand hourly price')
    if prices[0] != float(settings['hourlyUsd']):
        raise SystemExit('Verified price changed: review the hourly rate in flake.nix before planning')
    # Deadline adds fifteen minutes for launch/boot but remains bounded. Costs are
    # conservative estimates, not an account-level hard billing cap.
    deadline = now + dt.timedelta(minutes=a.minutes + 15)
    estimate = (a.minutes + 15) / 60 * (prices[0] + 0.005 + settings['volumeGiB'] * 0.08 / 730)
    if estimate > 4:
        raise SystemExit('Pilot estimate exceeds $4 before $1 request/storage allowance')
    quota_code = 'L-34B43A08' if a.market == 'spot' else 'L-1216C47A'
    quota = call('service-quotas', 'get-service-quota', '--service-code', 'ec2', '--quota-code', quota_code)['Quota']['Value']
    running = call('ec2', 'describe-instances', '--filters', 'Name=instance-state-name,Values=pending,running')
    standard = [i for reservation in running['Reservations'] for i in reservation['Instances']
                if i['InstanceType'][0] in 'acdhimrtz' and (i.get('InstanceLifecycle') == 'spot') == (a.market == 'spot')]
    active_types = sorted({i['InstanceType'] for i in standard} | {instance_type})
    type_info = call('ec2', 'describe-instance-types', '--instance-types', *active_types)['InstanceTypes']
    cpus = {i['InstanceType']: i['VCpuInfo']['DefaultVCpus'] for i in type_info}
    used = sum(cpus[i['InstanceType']] for i in standard)
    if used + cpus[instance_type] > quota:
        raise SystemExit(f'{a.market} Standard vCPU quota exhausted: {used}+{cpus[instance_type]} > {quota}; do not disturb another worker')
    spot_observation = None
    if a.market == 'spot':
        history = call('ec2', 'describe-spot-price-history', '--instance-types', instance_type,
                       '--product-descriptions', 'Linux/UNIX', '--start-time', now.isoformat())['SpotPriceHistory']
        eligible = [x for x in history if x['AvailabilityZone'] in zones and float(x['SpotPrice']) <= prices[0]]
        if not eligible:
            raise SystemExit('No current Spot price below the on-demand ceiling in an offered zone')
        spot_observation = min(eligible, key=lambda x: float(x['SpotPrice']))
        zones = [spot_observation['AvailabilityZone']]
    digest = bundle(state)
    validation = state/'source-validation'
    if validation.exists():
        shutil.rmtree(validation)
    validation.mkdir()
    with tarfile.open(state/'source.tar.gz', 'r:gz') as archive:
        archive.extractall(validation, filter='data')
    output = 'cosmology-spot-json' if a.market == 'spot' else 'cosmology-json'
    run([*nix_command, 'eval', '--raw',
         f'path:{validation}#packages.x86_64-linux.{output}.drvPath'], env=env)
    run([*nix_command, 'eval', '--raw',
         f'path:{validation}#devShells.x86_64-linux.cosmology-job.drvPath'], env=env)
    frozen_config = Path(run([*nix_command, 'build', '--print-out-paths', '--no-link',
                              f'path:{validation}#cosmology-deploy-config'], env=env).strip())
    if frozen_config != config:
        raise SystemExit('Worker configuration changed during preparation; rerun preflight')
    variables = {'region': region, 'ami_id': ami, 'run_id': run_id, 'artifact_bucket':base['artifact_bucket'],
                 'source_key': f'sources/checker/{digest}.tar.gz', 'source_sha256':digest,
                 'instance_type':instance_type,'availability_zone':zones[0], 'volume_gib':settings['volumeGiB'],
                 'jobs':settings['jobs'],'max_minutes':a.minutes,'terminate_at_utc':deadline.strftime('%Y-%m-%dT%H:%M:%S')}
    (state / 'terraform.tfvars.json').write_text(json.dumps(variables, indent=2)+'\n')
    os.chmod(state / 'terraform.tfvars.json', 0o600)
    shutil.copyfile(frozen_config / '.terraform.lock.hcl', state / '.terraform.lock.hcl')
    run([*nix_command, 'build', f'path:{validation}#{output}',
         '--out-link', str(state/'config.tf.json')], env=env)
    run([tofu, f'-chdir={state}', 'init', '-input=false', '-no-color', '-lockfile=readonly'], env=env)
    plan_output = run([tofu, f'-chdir={state}', 'plan', '-input=false', '-no-color', '-out=worker.plan'], env=env)
    (state/'plan.txt').write_text(plan_output)
    plan = json.loads(run([tofu, f'-chdir={state}', 'show', '-json', 'worker.plan'], env=env))
    validate_plan(plan, {'run_id':run_id,'source_sha256':digest,'aws_account_id':account_id})
    changes = [{'address':x['address'],'actions':x['change']['actions']} for x in plan.get('resource_changes',[])]
    if any(x['actions'] not in [['create'], ['read'], ['no-op']] for x in changes):
        raise SystemExit('Refusing a plan that changes/deletes existing resources')
    summary = {'prepared_at_utc':now.isoformat(), 'aws_account_id':account_id,
               'plan_sha256':hashlib.sha256((state/'worker.plan').read_bytes()).hexdigest(), 'run_id':run_id, 'instance_type':instance_type,
               'market':a.market, 'availability_zone':variables['availability_zone'],
               'requested_availability_zone':a.availability_zone, 'quota_vcpus':quota, 'used_vcpus':used,
               'spot_price_observation':spot_observation, 'bundle_infra_eval':'passed', 'bundle_science_shell_eval':'passed',
               'max_minutes':a.minutes,'deadline_utc':variables['terminate_at_utc'],
               'source_sha256':digest,'archive_bytes':(state/'source.tar.gz').stat().st_size,
               'ec2_usd_per_hour_ceiling':prices[0], 'estimated_compute_disk_ipv4_usd':estimate,
               'request_storage_allowance_usd':1, 'estimated_total_usd':estimate+1,
               'billing_note':'Estimate, not hard billing cap; S3 retention and egress are additional and tracked separately.',
               'price_source':'AWS Price List API AmazonEC2, us-east-1, Linux shared on-demand',
               'changes':changes, 'applied':False, 'source_uploaded':False}
    (state/'preflight.json').write_text(json.dumps(summary,indent=2)+'\n')
    (state/'ec2-price.json').write_text(json.dumps(price_response,indent=2)+'\n')
    print(json.dumps(summary,indent=2))

if __name__ == '__main__':
    main()
