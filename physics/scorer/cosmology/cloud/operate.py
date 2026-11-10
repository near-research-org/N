#!/usr/bin/env python3
"""Explicit actions on a prepared, owned checker worker; never automatic."""
import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile

from prepare import CHECKER, ROOT, aws_environment, run, tool
from guards import (GuardError, TAGGED, owner_tags, validate_plan, validate_binding,
                    validate_state, validate_destroy_plan)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=['apply','status','collect','destroy'])
    parser.add_argument('--state',type=Path,default=CHECKER/'work/cloud/pilot')
    args=parser.parse_args();state=args.state.resolve()
    if not state.is_relative_to(CHECKER/'work'):
        raise SystemExit('State must remain under checker/work/')
    variables=json.loads((state/'terraform.tfvars.json').read_text())
    preflight=json.loads((state/'preflight.json').read_text())
    aws,tofu=tool('aws'),tool('tofu');env=aws_environment(aws)
    region=variables['region'];run_id=variables['run_id'];digest=variables['source_sha256']
    expected={'run_id':run_id,'source_sha256':digest,'aws_account_id':preflight['aws_account_id']}
    if preflight['run_id']!=run_id or not run_id.startswith('check-'):
        raise GuardError('Not a matching checker preflight')
    def command(command_args):
        return subprocess.run(command_args,cwd=ROOT,env=env,check=True,text=True)
    def aws_json(*command_args, absent=()):
        cmd=[aws,*command_args,'--region',region,'--output','json','--no-cli-pager']
        result=subprocess.run(cmd,cwd=ROOT,env=env,capture_output=True,text=True)
        if result.returncode:
            if any(f'({code})' in result.stderr for code in absent):return None
            raise subprocess.CalledProcessError(result.returncode,cmd,stderr=result.stderr)
        return json.loads(result.stdout) if result.stdout.strip() else {}
    account=aws_json('sts','get-caller-identity')['Account']
    if account!=expected['aws_account_id']:
        raise GuardError('Active AWS account differs from prepared account')
    # Every lifecycle action uses the same reviewed account, region, bucket and plan.
    plan_bytes=(state/'worker.plan').read_bytes()
    plan=json.loads(run([tofu,f'-chdir={state}','show','-json','worker.plan'],env=env))
    validate_binding(plan,variables,preflight,plan_bytes)
    validate_plan(plan,expected)
    def save():
        (state/'preflight.json').write_text(json.dumps(preflight,indent=2)+'\n')
    def state_owned():
        if not (state/'terraform.tfstate').exists():return {}
        document=json.loads(run([tofu,f'-chdir={state}','show','-json'],env=env))
        return validate_state(document,expected)
    def live_ownership(owned):
        """Check real tags before trusting state IDs for destructive operations."""
        methods={
          'aws_vpc':('describe-vpcs','--vpc-ids','Vpcs','InvalidVpcID.NotFound'),
          'aws_subnet':('describe-subnets','--subnet-ids','Subnets','InvalidSubnetID.NotFound'),
          'aws_route_table':('describe-route-tables','--route-table-ids','RouteTables','InvalidRouteTableID.NotFound'),
          'aws_security_group':('describe-security-groups','--group-ids','SecurityGroups','InvalidGroup.NotFound'),
          'aws_internet_gateway':('describe-internet-gateways','--internet-gateway-ids','InternetGateways','InvalidInternetGatewayID.NotFound'),
        }
        for address,value in owned.items():
            kind=address.split('.')[0]
            if kind not in TAGGED:continue
            if kind in methods:
                method,flag,key,missing=methods[kind]
                result=aws_json('ec2',method,flag,value['id'],absent=(missing,))
                objects=[] if result is None else result[key]
            elif kind=='aws_instance':
                result=aws_json('ec2','describe-instances','--instance-ids',value['id'],absent=('InvalidInstanceID.NotFound',))
                objects=[] if result is None else [i for r in result['Reservations'] for i in r['Instances']]
            elif kind=='aws_iam_role':
                result=aws_json('iam','get-role','--role-name',value['name'],absent=('NoSuchEntity',))
                objects=[] if result is None else [result['Role']]
            elif kind=='aws_iam_instance_profile':
                result=aws_json('iam','get-instance-profile','--instance-profile-name',value['name'],absent=('NoSuchEntity',))
                objects=[] if result is None else [result['InstanceProfile']]
            else:raise GuardError('Missing live-ownership adapter')
            for obj in objects:
                tags={t['Key']:t['Value'] for t in obj.get('Tags',[])}
                owner_tags({'tags':tags},expected)
    def claim_matches():
        result=aws_json('s3api','get-object','--bucket',variables['artifact_bucket'],
                        '--key',f'runs/{run_id}/checker-claim.json',str(state/'claim-readback.json'))
        claim=json.loads((state/'claim-readback.json').read_text())
        for key in ['run_id','source_sha256','aws_account_id','plan_sha256']:
            if claim.get(key)!=preflight.get(key):raise GuardError('Run claim ownership mismatch')
        return claim
    def destroy_owned():
        claim_matches()
        owned=state_owned()
        live_ownership(owned)
        if not owned:return
        command([tofu,f'-chdir={state}','plan','-destroy','-refresh=false','-input=false','-no-color','-out=cleanup.plan'])
        cleanup=json.loads(run([tofu,f'-chdir={state}','show','-json','cleanup.plan'],env=env))
        validate_destroy_plan(cleanup,owned)
        command([tofu,f'-chdir={state}','apply','-input=false','-no-color','cleanup.plan'])
    def terminate_created():
        """After a partial apply, act only on this claim's exact source-tagged worker."""
        claim=claim_matches()
        owned=state_owned()  # Foreign state is a hard stop, never broaden the target.
        recorded=owned.get('aws_instance.worker',{}).get('id')
        if recorded:
            result=aws_json('ec2','describe-instances','--instance-ids',recorded,absent=('InvalidInstanceID.NotFound',))
        else:
            result=aws_json('ec2','describe-instances','--filters',f'Name=tag:Run,Values={run_id}',
                            f'Name=tag:SourceSHA256,Values={digest}','Name=tag:Project,Values=N',
                            'Name=instance-state-name,Values=pending,running,stopping,stopped')
        ids=[]
        for reservation in (result or {}).get('Reservations',[]):
            for instance in reservation['Instances']:
                owner_tags({'tags':{t['Key']:t['Value'] for t in instance.get('Tags',[])}},expected)
                launched=dt.datetime.fromisoformat(instance['LaunchTime'].replace('Z','+00:00'))
                claimed=dt.datetime.fromisoformat(claim['claimed_at_utc'])
                if launched < claimed-dt.timedelta(seconds=2):raise GuardError('Worker predates this run claim')
                if instance['State']['Name'] not in ('terminated','shutting-down'):ids.append(instance['InstanceId'])
        if ids:
            preflight['recorded_instance_ids']=ids;save()
            command([aws,'ec2','terminate-instances','--instance-ids',*ids,'--region',region,'--no-cli-pager'])
    if args.action=='apply':
        if (state/'terraform.tfstate').exists() or preflight.get('launch_requested_at_utc') or preflight.get('source_uploaded'):
            raise GuardError('Run already used; inspect it and prepare a new run ID')
        now=dt.datetime.now(dt.timezone.utc)
        deadline=dt.datetime.fromisoformat(variables['terminate_at_utc']).replace(tzinfo=dt.timezone.utc)
        if deadline-now<dt.timedelta(minutes=variables['max_minutes']+5):
            raise GuardError('Plan deadline too close: prepare a fresh plan')
        archive=state/'source.tar.gz';manifest=json.loads((state/'source-manifest.json').read_text())
        if hashlib.sha256(archive.read_bytes()).hexdigest()!=digest or manifest['archive_sha256']!=digest:
            raise GuardError('Source archive hash mismatch')
        files={r['path']:r['sha256'] for r in manifest['files']}
        with tarfile.open(archive,'r:gz') as bundle:
            members=bundle.getmembers()
            if len(members)!=len(files) or {m.name for m in members}!=set(files):
                raise GuardError('Archive file list differs from frozen manifest')
            for member in members:
                if not member.isfile() or member.name.startswith('/') or '..' in Path(member.name).parts:
                    raise GuardError('Unsafe archive member')
                if hashlib.sha256(bundle.extractfile(member).read()).hexdigest()!=files[member.name]:
                    raise GuardError('Archived source hash mismatch')
        # Read-only collision probes, then atomic reservation: a run ID is never reused.
        existing=aws_json('ec2','describe-instances','--filters',f'Name=tag:Run,Values={run_id}')
        if any(r['Instances'] for r in existing['Reservations']):raise GuardError('Run ID already has EC2 history')
        if aws_json('ec2','describe-vpcs','--filters',f'Name=tag:Run,Values={run_id}')['Vpcs']:
            raise GuardError('Run ID already has VPC resources')
        stem='n1-'+run_id
        for suffix in ['worker','deadline']:
            if aws_json('iam','get-role','--role-name',stem+'-'+suffix,absent=('NoSuchEntity',)) is not None:
                raise GuardError('Run ID already has an IAM role')
        if aws_json('iam','get-instance-profile','--instance-profile-name',stem+'-worker',absent=('NoSuchEntity',)) is not None:
            raise GuardError('Run ID already has an instance profile')
        if aws_json('scheduler','get-schedule','--name',stem+'-deadline',absent=('ResourceNotFoundException',)) is not None:
            raise GuardError('Run ID already has a scheduler resource')
        objects=aws_json('s3api','list-objects-v2','--bucket',variables['artifact_bucket'],'--prefix',f'runs/{run_id}/','--max-keys','1')
        if objects.get('KeyCount',0):raise GuardError('Run ID already has S3 artifacts or a claim')
        claim={k:preflight[k] for k in ['run_id','source_sha256','aws_account_id','plan_sha256']}
        claim['claimed_at_utc']=now.isoformat();claim['owner']='checker-cosmology'
        claim_file=state/'claim.json';claim_file.write_text(json.dumps(claim,indent=2)+'\n')
        command([aws,'s3api','put-object','--bucket',variables['artifact_bucket'],
                 '--key',f'runs/{run_id}/checker-claim.json','--body',str(claim_file),
                 '--if-none-match','*','--region',region,'--no-cli-pager'])
        preflight['launch_requested_at_utc']=now.isoformat();save()
        upload_args=[aws,'s3api','put-object','--bucket',variables['artifact_bucket'],
                     '--key',variables['source_key'],'--body',str(archive),'--if-none-match','*',
                     '--metadata',f'sha256={digest}','--region',region,'--no-cli-pager']
        upload=subprocess.run(upload_args,cwd=ROOT,env=env,capture_output=True,text=True)
        if upload.returncode:
            if not any(f'({code})' in upload.stderr for code in ['PreconditionFailed','ConditionalRequestConflict']):
                raise subprocess.CalledProcessError(upload.returncode,upload_args,stderr=upload.stderr)
            head=aws_json('s3api','head-object','--bucket',variables['artifact_bucket'],'--key',variables['source_key'])
            if head.get('ContentLength')!=archive.stat().st_size or head.get('Metadata',{}).get('sha256')!=digest:
                raise GuardError('Existing source metadata/length mismatch')
            readback=state/'source-readback.tar.gz'
            command([aws,'s3api','get-object','--bucket',variables['artifact_bucket'],'--key',variables['source_key'],
                     str(readback),'--region',region,'--no-cli-pager'])
            if hashlib.sha256(readback.read_bytes()).hexdigest()!=digest:raise GuardError('Source read-back mismatch')
            print('Reusing verified identical source object.')
        preflight['source_uploaded']=True;save()
        try:
            command([tofu,f'-chdir={state}','apply','-input=false','-no-color','worker.plan'])
        except (subprocess.CalledProcessError,KeyboardInterrupt):
            try:
                terminate_created()
                destroy_owned()
            except (subprocess.CalledProcessError,GuardError,KeyboardInterrupt) as error:
                print(f'Automatic cleanup stopped: {error}. Inspect this checker run immediately.')
            raise
        owned=state_owned()
        preflight.update(applied=True,applied_at_utc=dt.datetime.now(dt.timezone.utc).isoformat(),
                         recorded_instance_ids=[owned['aws_instance.worker']['id']])
        save()
    elif args.action=='destroy':
        destroy_owned();preflight['destroyed_at_utc']=dt.datetime.now(dt.timezone.utc).isoformat();save()
    elif args.action=='collect':
        claim_matches()
        destination=state/'artifacts';destination.mkdir(exist_ok=True)
        command([aws,'s3','sync',f's3://{variables["artifact_bucket"]}/runs/{run_id}/',str(destination),
                 '--only-show-errors','--region',region,'--no-cli-pager'])
        print('Collected artifacts:',destination)
    else:
        result=aws_json('ec2','describe-instances','--filters',f'Name=tag:Run,Values={run_id}',f'Name=tag:SourceSHA256,Values={digest}')
        print(json.dumps({'run_id':run_id,'instances':[{'id':i['InstanceId'],'state':i['State']['Name'],'launch_time':i['LaunchTime']}
              for r in result['Reservations'] for i in r['Instances']]},indent=2))
        objects=aws_json('s3api','list-objects-v2','--bucket',variables['artifact_bucket'],'--prefix',f'runs/{run_id}/')
        print(json.dumps({'artifact_count':objects.get('KeyCount',0),'result_present':any(x['Key'].endswith('/worker-result.json') for x in objects.get('Contents',[]))}))

if __name__=='__main__':
    main()
