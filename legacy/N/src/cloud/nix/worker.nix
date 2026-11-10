# The cloud machine for one run. Created per run, destroyed when the run ends.
{ ... }:
let
  # Startup script the machine runs (Terraform escaping is applied below).
  script = ''
#!/usr/bin/env bash
set -Eeuo pipefail
umask 077
source /var/lib/n/worker.env
export PATH="/nix/var/nix/profiles/default/bin:/run/current-system/sw/bin:/usr/local/bin:/usr/bin:/bin:/usr/sbin:/sbin:$PATH"
# A transient systemd unit has no HOME; uv, Nix and Lake keep caches beneath it.
export HOME="''${HOME:-/root}"
export AWS_DEFAULT_REGION="$N1_REGION" AWS_PAGER=""
export N1_JOBS N1_SOURCE_SHA256 N1_BUCKET N1_RUN_ID N1_REGION
export N1_CLOUD_BUILD=1
export NIX_CONFIG=$'experimental-features = nix-command flakes\naccept-flake-config = false'
work=/var/lib/n1
output="$work/artifacts"
mkdir -p "$output"
exec > >(tee -a "$output/worker.log") 2>&1
started=$(date -u +%Y-%m-%dT%H:%M:%SZ)
status=failed

finish() {
  result=$?
  trap - EXIT
  set +e
  printf '{"schema":1,"run_id":"%s","status":"%s","exit_code":%s,"source_sha256":"%s","started":"%s","finished":"%s"}\n' \
    "$N1_RUN_ID" "$status" "$result" "$N1_SOURCE_SHA256" "$started" "$(date -u +%Y-%m-%dT%H:%M:%SZ)" > "$output/worker-result.json"
  # Scope units are siblings of this worker, so terminate them explicitly before
  # snapshotting interrupted build output or uploading completion markers.
  upload=0
  stopped=1
  timeout 30 systemctl stop "n1-''${N1_RUN_ID}-*.scope" || { upload=1; stopped=0; }
  cache_script="$work/source/n/cloud/lean_cache.py"
  if [[ "$stopped" == 1 && -f "$cache_script" && -f "$output/build-report.json" \
        && -f "$output/resources.env" && ! -f "$output/lean-cache.json" ]]; then
    source "$output/resources.env"
    # Best effort within the shutdown reserve. The .partial file and absent
    # completion marker prevent an interrupted backup from being published.
    timeout --signal=TERM --kill-after=10 180 nix develop "path:$work/source/n/nix" --command \
      python "$work/source/n/cloud/resources.py" run --memory-mb "$N1_BUILD_MEMORY_MB" --label exit-cache -- \
      python "$cache_script" --slice "$work/slice" --output "$output" || upload=1
    timeout 30 systemctl stop "n1-''${N1_RUN_ID}-*.scope" || upload=1
  fi
  sync
  if [[ -f "$cache_script" ]]; then
    # The helper checks completed archive hashes, skips .partial/.tmp, honors
    # the upload ledger, and publishes each manifest after its prerequisites.
    python3 "$cache_script" --output "$output" --upload-ready || upload=1
  else
    # A bootstrap failure may occur before source extraction. No archives can
    # be certified then; preserve only ordinary diagnostics.
    while IFS= read -r -d ''' item; do
      key="''${item#"$output/"}"
      case "$key" in *.tmp|*.partial|*.tar.zst|lean-cache.json|n1-package-*.json|.uploaded) continue ;; esac
      timeout 60 aws s3 cp "$item" "s3://$N1_BUCKET/runs/$N1_RUN_ID/$key" --only-show-errors || upload=1
    done < <(find "$output" -type f ! -name worker-result.json -print0)
  fi
  python3 - "$output/worker-result.json" "$upload" <<'PY'
import json
import pathlib
import sys

path = pathlib.Path(sys.argv[1])
result = json.loads(path.read_text())
result["artifact_upload_status"] = "failed" if int(sys.argv[2]) else "passed"
if int(sys.argv[2]) and result["status"] == "passed":
    result["status"] = "artifact_upload_failed"
path.write_text(json.dumps(result, indent=2) + "\n")
PY
  timeout 60 aws s3 cp "$output/worker-result.json" "s3://$N1_BUCKET/runs/$N1_RUN_ID/worker-result.json" --only-show-errors || upload=1
  printf 'Build exit=%s; artifact upload failure=%s. Shutting down.\n' "$result" "$upload"
  shutdown -h now
  if [[ "$upload" != 0 && "$result" == 0 ]]; then result=74; fi
  exit "$result"
}
trap finish EXIT
for tool in nix aws python3 timeout tar sha256sum systemd-run systemctl; do command -v "$tool"; done
nix --version
aws --version
timeout 300 aws s3 cp "s3://$N1_BUCKET/$N1_SOURCE_KEY" "$work/source.tar.gz" --only-show-errors
printf '%s  %s\n' "$N1_SOURCE_SHA256" "$work/source.tar.gz" | sha256sum --check --strict
mkdir -p "$work/source"
python3 - "$work/source.tar.gz" "$work/source" <<'PY'
import pathlib
import sys
import tarfile

archive, destination = sys.argv[1:]
with tarfile.open(archive, "r:gz") as bundle:
    for member in bundle.getmembers():
        path = pathlib.PurePosixPath(member.name)
        if path.is_absolute() or ".." in path.parts or not (member.isfile() or member.isdir()):
            raise SystemExit(f"Unsafe archive member: {member.name}")
    bundle.extractall(destination, filter="data")
PY
cd "$work/source"
test -f src/nix/flake.lock
test -f src/uv.lock
test -f src/environment/dependency-lock.json
cp src/nix/flake.lock src/uv.lock src/environment/dependency-lock.json "$output/"
budget=$((N1_MAX_MINUTES * 60 - 300))
timeout --signal=TERM --kill-after=30 "$budget" nix develop "path:$PWD/src/nix" --command bash src/cloud/job.sh
status=passed
'';
  worker = builtins.replaceStrings [ "\${" ] [ "$\${" ] script;
  lock = builtins.fromJSON (builtins.readFile ./flake.lock);
  bootstrap = "github:NixOS/nixpkgs/${lock.nodes.nixpkgs.locked.rev}";
  name = "n1-\${var.run_id}";
in {
  terraform = {
    required_version = ">= 1.8.0, < 2.0.0";
    required_providers.aws = { source = "hashicorp/aws"; version = "6.62.0"; };
  };
  provider.aws = { region = "\${var.region}"; };
  variable = {
    region = {
      type = "string"; description = "AWS region of the pinned AMI and artifact bucket.";
      validation = [{ condition = "\${can(regex(\"^[a-z]{2}(-[a-z]+)+-[0-9]+$\", var.region))}"; error_message = "Use a concrete AWS region name."; }];
    };
    ami_id = {
      type = "string";
      description = "Pinned x86_64 NixOS AMI with systemd, Nix and SSM Agent; tools bootstrap from the flake's exact Nixpkgs revision.";
      validation = [{ condition = "\${can(regex(\"^ami-[0-9a-f]{8,17}$\", var.ami_id))}"; error_message = "Provide a concrete AMI ID, not an alias or latest lookup."; }];
    };
    run_id = {
      type = "string";
      validation = [{ condition = "\${can(regex(\"^[a-z0-9][a-z0-9-]{0,23}$\", var.run_id))}"; error_message = "run_id must contain 1–24 lowercase letters, digits, or hyphens."; }];
    };
    artifact_bucket = {
      type = "string";
      validation = [{ condition = "\${can(regex(\"^[a-z0-9][a-z0-9.-]{1,61}[a-z0-9]$\", var.artifact_bucket))}"; error_message = "Provide the bucket created by the separate storage stack."; }];
    };
    source_key = {
      type = "string";
      validation = [{ condition = "\${can(regex(\"^sources/[a-zA-Z0-9/_.,-]+[.]tar[.]gz$\", var.source_key))}"; error_message = "The source object must be a .tar.gz beneath sources/."; }];
    };
    source_sha256 = {
      type = "string";
      validation = [{ condition = "\${can(regex(\"^[a-f0-9]{64}$\", var.source_sha256))}"; error_message = "source_sha256 must be the archive's lowercase SHA256."; }];
    };
    instance_type = { type = "string"; default = "r7i.4xlarge"; };
    availability_zone = {
      type = "string"; default = "";
      description = "Zone of the worker subnet; choose one that offers instance_type (empty lets AWS choose).";
    };
    volume_gib = { type = "number"; default = 300; };
    jobs = {
      type = "number"; default = 12;
      validation = [{ condition = "\${var.jobs >= 1 && var.jobs <= 64 && floor(var.jobs) == var.jobs}"; error_message = "jobs must be an integer from 1 to 64."; }];
    };
    max_minutes = {
      type = "number"; default = 720;
      validation = [{ condition = "\${var.max_minutes >= 10 && var.max_minutes <= 1440 && floor(var.max_minutes) == var.max_minutes}"; error_message = "The worker budget must be an integer from 10 to 1440 minutes."; }];
    };
    terminate_at_utc = {
      type = "string";
      description = "Independent AWS termination deadline, UTC YYYY-MM-DDTHH:MM:SS, at most 24h after launch.";
      validation = [{ condition = "\${can(regex(\"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}$\", var.terminate_at_utc))}"; error_message = "Use UTC YYYY-MM-DDTHH:MM:SS without a trailing Z."; }];
    };
  };
  data.aws_caller_identity.current = {};
  data.aws_partition.current = {};
  resource = {
    aws_vpc.worker = {
      cidr_block = "10.231.0.0/24";
      enable_dns_support = true;
      enable_dns_hostnames = true;
      tags = { Name = name; Project = "N"; Run = "\${var.run_id}"; };
    };
    aws_internet_gateway.worker = { vpc_id = "\${aws_vpc.worker.id}"; };
    aws_subnet.worker = {
      vpc_id = "\${aws_vpc.worker.id}";
      cidr_block = "10.231.0.0/25";
      availability_zone = "\${var.availability_zone == \"\" ? null : var.availability_zone}";
      map_public_ip_on_launch = true;
    };
    aws_route_table.worker = {
      vpc_id = "\${aws_vpc.worker.id}";
    };
    aws_route.worker = {
      route_table_id = "\${aws_route_table.worker.id}";
      destination_cidr_block = "0.0.0.0/0";
      gateway_id = "\${aws_internet_gateway.worker.id}";
    };
    aws_route_table_association.worker = {
      subnet_id = "\${aws_subnet.worker.id}";
      route_table_id = "\${aws_route_table.worker.id}";
    };
    aws_security_group.worker = {
      name_prefix = "${name}-";
      description = "N1 ephemeral builder: no inbound ports, HTTPS egress only";
      vpc_id = "\${aws_vpc.worker.id}";
      egress = [{ from_port = 443; to_port = 443; protocol = "tcp"; cidr_blocks = [ "0.0.0.0/0" ]; ipv6_cidr_blocks = []; prefix_list_ids = []; security_groups = []; self = false; description = "Source fetches, Nix cache, S3 and SSM"; }];
    };
    aws_iam_role.worker = {
      name = "${name}-worker";
      assume_role_policy = builtins.toJSON {
        Version = "2012-10-17";
        Statement = [{ Effect = "Allow"; Principal.Service = "ec2.amazonaws.com"; Action = "sts:AssumeRole"; }];
      };
    };
    aws_iam_role_policy_attachment.worker_ssm = {
      role = "\${aws_iam_role.worker.name}";
      policy_arn = "arn:\${data.aws_partition.current.partition}:iam::aws:policy/AmazonSSMManagedInstanceCore";
    };
    aws_iam_role_policy.worker_artifacts = {
      name = "source-and-run-artifacts";
      role = "\${aws_iam_role.worker.id}";
      policy = builtins.toJSON {
        Version = "2012-10-17";
        Statement = [
          { Effect = "Allow"; Action = [ "s3:GetObject" ]; Resource = "arn:\${data.aws_partition.current.partition}:s3:::\${var.artifact_bucket}/\${var.source_key}"; }
          { Effect = "Allow"; Action = [ "s3:PutObject" "s3:AbortMultipartUpload" ]; Resource = "arn:\${data.aws_partition.current.partition}:s3:::\${var.artifact_bucket}/runs/\${var.run_id}/*"; }
        ];
      };
    };
    aws_iam_instance_profile.worker = { name = "${name}-worker"; role = "\${aws_iam_role.worker.name}"; };
    aws_instance.worker = {
      ami = "\${var.ami_id}";
      instance_type = "\${var.instance_type}";
      subnet_id = "\${aws_subnet.worker.id}";
      vpc_security_group_ids = [ "\${aws_security_group.worker.id}" ];
      iam_instance_profile = "\${aws_iam_instance_profile.worker.name}";
      associate_public_ip_address = true;
      instance_initiated_shutdown_behavior = "terminate";
      user_data_replace_on_change = true;
      metadata_options = { http_endpoint = "enabled"; http_tokens = "required"; http_put_response_hop_limit = 1; };
      root_block_device = { volume_type = "gp3"; volume_size = "\${var.volume_gib}"; encrypted = true; delete_on_termination = true; };
      lifecycle.precondition = [{
        condition = "\${timecmp(format(\"%sZ\", var.terminate_at_utc), timestamp()) > 0 && timecmp(format(\"%sZ\", var.terminate_at_utc), timeadd(timestamp(), \"24h\")) <= 0}";
        error_message = "The AWS termination deadline must be in the future and no more than 24 hours away.";
      }];
      depends_on = [ "aws_route_table_association.worker" "aws_route.worker" "aws_iam_role_policy.worker_artifacts" "aws_iam_role_policy_attachment.worker_ssm" ];
      tags = { Name = name; Project = "N"; Run = "\${var.run_id}"; SourceSHA256 = "\${var.source_sha256}"; };
      user_data = ''
        #!/usr/bin/env bash
        set -euo pipefail
        install -d -m 0700 /var/lib/n1
        cat > /var/lib/n/worker.env <<'N1_ENV'
        N1_REGION="''${var.region}"
        N1_RUN_ID="''${var.run_id}"
        N1_BUCKET="''${var.artifact_bucket}"
        N1_SOURCE_KEY="''${var.source_key}"
        N1_SOURCE_SHA256="''${var.source_sha256}"
        N1_JOBS="''${var.jobs}"
        N1_MAX_MINUTES="''${var.max_minutes}"
        N1_ENV
        cat > /var/lib/n/worker.sh <<'N1_WORKER'
        ${worker}
        N1_WORKER
        chmod 0700 /var/lib/n/worker.sh
        systemd-run --unit=n1-emergency-shutdown --on-active=''${var.max_minutes}m "$(command -v shutdown)" -h now
        systemd-run --unit=n1-build --property=Type=exec --property=KillMode=control-group \
          "$(command -v nix)" --extra-experimental-features 'nix-command flakes' shell \
          '${bootstrap}#awscli2' '${bootstrap}#python312' '${bootstrap}#bash' \
          '${bootstrap}#coreutils' '${bootstrap}#findutils' '${bootstrap}#gnutar' '${bootstrap}#gzip' \
          --command bash /var/lib/n/worker.sh
      '';
    };
    aws_iam_role.deadline = {
      name = "${name}-deadline";
      assume_role_policy = builtins.toJSON {
        Version = "2012-10-17";
        Statement = [{ Effect = "Allow"; Principal.Service = "scheduler.amazonaws.com"; Action = "sts:AssumeRole"; Condition.StringEquals."aws:SourceAccount" = "\${data.aws_caller_identity.current.account_id}"; }];
      };
    };
    aws_iam_role_policy.deadline = {
      role = "\${aws_iam_role.deadline.id}";
      policy = builtins.toJSON {
        Version = "2012-10-17";
        Statement = [{ Effect = "Allow"; Action = "ec2:TerminateInstances"; Resource = "\${aws_instance.worker.arn}"; }];
      };
    };
    aws_scheduler_schedule.deadline = {
      name = "${name}-deadline";
      schedule_expression = "at(\${var.terminate_at_utc})";
      schedule_expression_timezone = "UTC";
      action_after_completion = "DELETE";
      flexible_time_window = { mode = "OFF"; };
      target = {
        arn = "arn:\${data.aws_partition.current.partition}:scheduler:::aws-sdk:ec2:terminateInstances";
        role_arn = "\${aws_iam_role.deadline.arn}";
        input = builtins.toJSON { InstanceIds = [ "\${aws_instance.worker.id}" ]; };
        retry_policy = { maximum_event_age_in_seconds = 3600; maximum_retry_attempts = 10; };
      };
      depends_on = [ "aws_iam_role_policy.deadline" ];
    };
  };
  output = {
    instance_id.value = "\${aws_instance.worker.id}";
    artifact_prefix.value = "s3://\${var.artifact_bucket}/runs/\${var.run_id}/";
    deadline_utc.value = "\${var.terminate_at_utc}";
  };
}
