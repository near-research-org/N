{
  description = "N: canonical notation, Bend 2 frontend and Lean checks";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    cloudNixpkgs.url = "github:NixOS/nixpkgs/9d3b8db48266c17be0b5f9c6360c3ecfbac3d1f5";
    terranix.url = "github:terranix/terranix/b6c05a45b2435cb3471d6f135ddb0b3c2934cc45";
    terranix.inputs.nixpkgs.follows = "cloudNixpkgs";
  };

  outputs = { self, nixpkgs, cloudNixpkgs ? null, terranix ? null, ... }:
    let
      # Stock Bend, pinned to the release the README's fresh-checkout steps are checked against.
      bendVersion = "2.0.29";
      bendReleases = {
        x86_64-linux   = { arch = "linux-x64";    hash = "sha256-4P9PpEWBtC9gJNKhEo5+UYIZpQLLcmAwxxSlwj1hcm4="; };
        aarch64-linux  = { arch = "linux-arm64";  hash = "sha256-dLec78pXm2lNpibE3jJrdwY6P5E+tGq7ft/bi43iV+Q="; };
        aarch64-darwin = { arch = "darwin-arm64"; hash = "sha256-QL/xPI4zq2Xf48CbGGPB8TA1sc87ra/DQKAQdmzK+JU="; };
        x86_64-darwin  = { arch = "darwin-x64";   hash = "sha256-Ooq+02Dx/msirFXDWCMM5xyK1f/TsfEEdkQpuYemHQI="; };
      };
      forAllSystems = f: nixpkgs.lib.genAttrs (builtins.attrNames bendReleases)
        (system: f system nixpkgs.legacyPackages.${system});
      # N1 modules formerly depended on separate repositories that no longer resolve.
      # Use the vendored checker and local copies of the same dependency layers.
      ftn = "legacy/FTN";
      toe = "physics/ToE";
      fte = "economics/FTE";
      n1Modules = {
        FTN = { roots = [ ftn ]; core = true; };
        ToE = { roots = [ toe ftn ]; core = true; };
        FTE = { roots = [ fte toe ftn ]; core = true; };
        AssetPricing.roots = [ "economics/AssetPricing" fte toe ftn ];
        GE.roots = [ "economics/GE" fte toe ftn ];
        GameTheory.roots = [ "economics/GameTheory" fte toe ftn ];
        SocialChoice.roots = [ "economics/SocialChoice" fte toe ftn ];
        Cosmology.roots = [ "physics/Cosmology" toe ftn ];
        GR.roots = [ "physics/GR" toe ftn ];
        SM.roots = [ "physics/SM" toe ftn ];
      };
      n1Check = pkgs: name: { roots, core ? false }: pkgs.runCommand "n-check-${name}" { } ''
        export N1_PATH=${nixpkgs.lib.escapeShellArg (nixpkgs.lib.concatMapStringsSep ":" (dir: "${self}/${dir}") roots)}
        ${pkgs.python3}/bin/python3 -B ${self}/legacy/N/src/lang/n.py check ${name} ${nixpkgs.lib.optionalString (!core) "--downstream"} > "$out" || { cat "$out"; exit 1; }
        tail -n 1 "$out"
      '';

      cloudSystems = [ "aarch64-darwin" "x86_64-linux" "aarch64-linux" ];
      cloudPkgs = system: import cloudNixpkgs { inherit system; };
      cosmologySettings = {
        amiOwner = "427812963091";
        awsProviderVersion = "6.62.0";
        instanceType = "c7i.xlarge";
        hourlyUsd = "0.1785";
        volumeGiB = 80;
        jobs = 4;
      };
      cosmologyProviderHashes = [
        "h1:5x/4mMlIqSyeMJQ8tD0A+FTNynpdHW8IA7F2zqrgpwU="
        "h1:Etlx1tUvlB7sqFWPciSn9Yz1g50ctM+dGlyVMpu720I="
        "h1:FBnaqFZDf3DdVb4SVpCPoT+TZQUSChNmmDViEGPV1rw="
        "h1:MRIBAtFWiQAyo4kpbBUtIvxlSmpQ9Eel0nLMYCb6MH4="
        "h1:MeMP80kzq1meAJQ0l+kU6KVW1S+4EhIRSy6q3L++LPU="
        "h1:N8W8KgcjlG1kb9mPapfieH/vYzyNrJBsb4RS0axwg5Y="
        "h1:OB5obEZKuaX4gQ7DYxYvAMaf4I6v2keeKOPfOpFMkgI="
        "h1:WnhkO4yQc0QvVgx/xJFI+UbM1y8BC8yvApoDUlhb5XY="
        "h1:fN9PvxrT2/rAiT86Hen0vicyMbKXAZG6VC/TEP9ZpD8="
        "h1:kRrdLje5ab/tmObt9lOKOi2KCyIB8B3xZCKhcfdS2K0="
        "h1:l5VASLhVAOCr2Q+7ywGqWb+JSEIJ5UjilOMBjFMdQ7U="
        "h1:mugvZRK3/kSysUmpt664tMNpOZtGbQd6nGKaM4p3kwo="
        "h1:nY4ct0BTUQ7se8gbnzXsPCN2tiP4mZsGnEw2juSpXNs="
        "h1:qRFHk1ksyfMj2KOrs9pEntzagM+Tzqm+qznJfxVrJj0="
        "h1:szVx4GPJr2hJt9t82VilK2Gu/N9WR/KbdeLZ9wb0Nek="
        "zh:072d542e40ca0b8c5e081c9f834e3e41aa2ad31c01219522f314685d5c482823"
        "zh:0b2643473f5bb154d724e64e75632814d74acda5fd81b6488d0ed13f413152b2"
        "zh:108b3e175886e45c4e955f1ef323aa849dfd82fc450108238be2ab7c0d1f0c2e"
        "zh:3586ca03a5d07e40a67b01b7fdebc6f7636a42c2a2f6ab88635ffca8f6928dfe"
        "zh:47bd626153ee94e6b45533c7c02f579dc6d586d6d9580e03a040643f647be50b"
        "zh:49aafbe6f665b3c4c97522905fd09229f2758a782c7cfc508280607030134ef8"
        "zh:6e3397227c3f8f3becc04f95ebcb977d7012f025c9921f9ef5e603fe6d5da665"
        "zh:70f4478658a13eeb57725e3b424329494a0ffbd78ac2734effea4e60d802cfa2"
        "zh:774d4357447f94a5d4981c7569f85cd140ac577974174c5e7b477d834c6bfb43"
        "zh:7971ef7bc532ab0edb3ee739ac3010b46321ec8541f873956a20dabbd6a0f189"
        "zh:8ec18fba906468a9e6ce15329aa098dfb45ab1b9dca446a8fc2079a0d6ef590c"
        "zh:98328661edd4dfc4e4782fd03a7010854218d3fbf35435837ac33e7ee8aafe7e"
        "zh:9cbbf5033116f72749ebd4cf9add6aadf7e9e4bc7704eec86a8f4c139c16c120"
        "zh:9faf944474f9233ddbb3606bc495570d4b952fea21f09c28676f9847d619e50f"
        "zh:d0636d6de8a7b0b0bcc2add80556ee7118981d738998d4772558b9de0df99af1"
      ];
      cosmologyDeployConfig = pkgs:
        let
          settings = pkgs.writeText "cosmology-settings.json" (builtins.toJSON cosmologySettings);
          providerLock = pkgs.writeText "cosmology-provider.lock.hcl" ''
            provider "registry.opentofu.org/hashicorp/aws" {
              version     = "${cosmologySettings.awsProviderVersion}"
              constraints = "${cosmologySettings.awsProviderVersion}"
              hashes = [
            ${nixpkgs.lib.concatMapStrings (hash: "    ${builtins.toJSON hash},\n") cosmologyProviderHashes}  ]
            }
          '';
        in pkgs.runCommand "cosmology-deploy-config" { } ''
          mkdir -p "$out"
          cp ${settings} "$out/settings.json"
          cp ${providerLock} "$out/.terraform.lock.hcl"
        '';
      cosmologyDeploy = pkgs: pkgs.mkShell {
        packages = with pkgs; [ awscli2 opentofu git jq python312 uv curl zstd gnutar gzip ];
      };
      terraform = system: spot: terranix.lib.terranixConfiguration {
        inherit system;
        modules = [ (cosmology { inherit spot; }) ];
      };

      # The cloud machine for one run. Created per run, destroyed when the run ends.
      cosmologyWorker = bootstrapRevision:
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
      export COSMOLOGY_ARTIFACTS="$output"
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
        upload=0
        timeout 30 systemctl stop "n1-''${N1_RUN_ID}-*.scope" || upload=1
        sync
        # Upload ordinary diagnostics and finalized cosmology outputs.
        while IFS= read -r -d ''' item; do
          key="''${item#"$output/"}"
          case "$key" in *.tmp|*.partial|*.tar.zst|lean-cache.json|n1-package-*.json|.uploaded) continue ;; esac
          timeout 60 aws s3 cp "$item" "s3://$N1_BUCKET/runs/$N1_RUN_ID/$key" --only-show-errors || upload=1
        done < <(find "$output" -type f ! -name worker-result.json -print0)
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
      cp flake.lock physics/scorer/cosmology/uv.lock "$output/"
      budget=$((N1_MAX_MINUTES * 60 - 300))
      timeout --signal=TERM --kill-after=30 "$budget" nix develop "path:$PWD#cosmology-job" \
        --command bash physics/scorer/cosmology/cloud/job.sh
      status=passed
      '';
        worker = builtins.replaceStrings [ "\${" ] [ "$\${" ] script;
        bootstrap = "github:NixOS/nixpkgs/${bootstrapRevision}";
        name = "n1-\${var.run_id}";
      in {
        terraform = {
          required_version = ">= 1.8.0, < 2.0.0";
          required_providers.aws = { source = "hashicorp/aws"; version = cosmologySettings.awsProviderVersion; };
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
      };

      cosmology = { spot }: { ... }:
        let
          base = cosmologyWorker cloudNixpkgs.rev;
          owner = { Project = "N"; Run = "\${var.run_id}"; SourceSHA256 = "\${var.source_sha256}"; Checker = "cosmology"; };
          tagKinds = [ "aws_iam_instance_profile" "aws_iam_role" "aws_instance" "aws_internet_gateway" "aws_route_table" "aws_security_group" "aws_subnet" "aws_vpc" ];
          tagged = builtins.mapAttrs (kind: items:
            if builtins.elem kind tagKinds then builtins.mapAttrs (_: item: item // { tags = (item.tags or {}) // owner; }) items
            else items) base.resource;
          worker = tagged.aws_instance.worker;
          spotWorker = (builtins.removeAttrs worker [ "instance_initiated_shutdown_behavior" ]) // {
            instance_market_options = {
              market_type = "spot";
              spot_options = {
                instance_interruption_behavior = "terminate";
                spot_instance_type = "one-time";
                max_price = cosmologySettings.hourlyUsd;
              };
            };
          };
        in base // {
          resource = tagged // {
            aws_instance = tagged.aws_instance // { worker = if spot then spotWorker else worker; };
          };
        };
      cosmologyPython = pkgs:
        let
          lockFile = ./physics/scorer/cosmology/uv.lock;
          lock = builtins.fromTOML (builtins.readFile lockFile);
          project = builtins.head (builtins.filter (pkg: pkg.source ? virtual) lock.package);
          dependencies = map (dep: dep.name + dep.specifier) project.metadata.requires-dist;
          manifest = pkgs.writeText "cosmology-pyproject.toml" ''
            [project]
            name = ${builtins.toJSON project.name}
            version = ${builtins.toJSON project.version}
            requires-python = ${builtins.toJSON lock.requires-python}
            dependencies = ${builtins.toJSON dependencies}

            [tool.uv]
            package = false
          '';
          projectDir = pkgs.runCommand "cosmology-uv-project" { } ''
            mkdir -p "$out"
            cp ${manifest} "$out/pyproject.toml"
            cp ${lockFile} "$out/uv.lock"
          '';
        in pkgs.writeShellScriptBin "cosmology-python" ''
          export UV_PYTHON_DOWNLOADS=never
          cache="''${XDG_CACHE_HOME:-$HOME/.cache}/n/cosmology"
          environment="${builtins.baseNameOf (toString projectDir)}/${builtins.baseNameOf (toString pkgs.python312)}"
          export UV_PROJECT_ENVIRONMENT="''${UV_PROJECT_ENVIRONMENT:-$cache/$environment}"
          ${pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
            export LD_LIBRARY_PATH=${pkgs.lib.makeLibraryPath [
              pkgs.glibc pkgs.stdenv.cc.cc.lib pkgs.gfortran.cc.lib pkgs.zlib
            ]}"''${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
          ''}
          exec ${pkgs.uv}/bin/uv run --project ${projectDir} --locked \
            --python ${pkgs.python312}/bin/python3.12 python "$@"
        '';

      cosmologyJob = (
        # The Linux shell the cosmology job runs in on the AWS machine:
        # pinned Python plus the libraries Linux scientific wheels need.
        { pkgs }:
        pkgs.mkShell {
          packages = with pkgs; [ awscli2 opentofu git jq python312 curl zstd gnutar gzip (cosmologyPython pkgs) ];
          COSMOLOGY_HOURLY_USD = cosmologySettings.hourlyUsd;
        }
      );

      workerTools = bundle: worker: { stdenv, lib }:
      assert builtins.hashFile "sha256" (bundle + "/source/compiler.n") == worker.pins.compilerSha256;
      stdenv.mkDerivation {
        pname = "n-worker-tools";
        version = builtins.substring 0 12 worker.pins.compilerSha256;
        src = bundle + "/source";
        dontConfigure = true;
        doCheck = true;

        buildPhase = ''
          runHook preBuild
          $CC -std=c11 -O2 -I. compiler.c -o n-seed
          ./n-seed compiler.n stage2.c
          cmp compiler.c stage2.c
          $CC -std=c11 -O2 -I. stage2.c -o n-compiler
          ./n-compiler compiler.n stage3.c
          cmp stage2.c stage3.c
          $CC -std=c11 -O2 -I. -Dmain=n_compiler_main -c stage2.c -o compiler.o
          $CC -std=c11 -O2 -I. -DN_INSPECT_ONLY n_cli.c compiler.o -o N
          $CC -std=c11 -O2 -I. hypertui.c model.c -o hypertui
          runHook postBuild
        '';

        checkPhase = ''
          runHook preCheck
          printf ':q\n' | ./hypertui > page.txt
          grep -q '^URI: hypertui://' page.txt
          printf '%s\n' 'open compiler.n' 'inspect' 'quit' | ./N > inspection.jsonl
          test "$(grep -c '"kind":"program"' inspection.jsonl)" -eq 2
          runHook postCheck
        '';

        installPhase = ''
          runHook preInstall
          install -Dm755 n-compiler "$out/bin/n-compiler"
          install -Dm755 N "$out/bin/N"
          install -Dm755 hypertui "$out/bin/hypertui"
          install -Dm644 n_program.h "$out/include/n_program.h"
          install -Dm644 n_blob.h "$out/include/n_blob.h"
          install -Dm644 n_letters.inc "$out/include/n_letters.inc"
          runHook postInstall
        '';

        meta.platforms = lib.platforms.linux;
      };

      workerCodex = { fetchurl, lib, stdenvNoCC }:

      let
        version = "0.166.0";
        binary = "codex-x86_64-unknown-linux-musl";
      in
      stdenvNoCC.mkDerivation {
        pname = "codex";
        inherit version;

        src = fetchurl {
          url = "https://github.com/openai/codex/releases/download/rust-v${version}/${binary}.tar.gz";
          hash = "sha256-oL9XLS+T8FbGcSpto0jpYHjchPOIX9e+Z4B+84nLOXg=";
        };

        unpackPhase = ''
          runHook preUnpack
          tar -xzf "$src"
          runHook postUnpack
        '';
        dontConfigure = true;
        dontBuild = true;
        dontStrip = true;
        dontPatchELF = true;

        installPhase = ''
          runHook preInstall
          install -Dm755 ${binary} "$out/bin/codex"
          runHook postInstall
        '';

        doInstallCheck = stdenvNoCC.buildPlatform.canExecute stdenvNoCC.hostPlatform;
        installCheckPhase = ''
          runHook preInstallCheck
          test "$("$out/bin/codex" --version)" = "codex-cli ${version}"
          runHook postInstallCheck
        '';

        meta = {
          description = "Official Codex CLI release for the AWS worker";
          homepage = "https://github.com/openai/codex";
          license = lib.licenses.asl20;
          mainProgram = "codex";
          platforms = [ "x86_64-linux" ];
        };
      };

      workerBridge = bundle: { patchelf, stdenv, swift }:

      let
        upstreamRevision = "ac503f7f61067caca0588cf4dc0e44510311ed47";
        source = bundle + "/hypertui-codex.swift";
        # near-research-org/hypertui, app/client/Sources/hypertui-codex/main.swift.
        sourceDigest = "6e238c1db8e86c26d9defefd3abc2e8e865b12cf764ff68a8c8803fa3e94cfa1";
      in
      assert builtins.hashFile "sha256" source == sourceDigest;
      stdenv.mkDerivation {
        pname = "n-hypertui-codex-bridge";
        version = builtins.substring 0 12 upstreamRevision;
        nativeBuildInputs = [ patchelf swift ];
        disallowedReferences = [ swift ];
        dontUnpack = true;
        dontConfigure = true;

        buildPhase = ''
          runHook preBuild
          cp ${source} main.swift
          swiftc -swift-version 5 -O main.swift -o hypertui-codex
          runHook postBuild
        '';

        installPhase = ''
          runHook preInstall
          install -Dm755 hypertui-codex "$out/bin/hypertui-codex"
          # The compiler's library paths run through symlinks in the full Swift SDK.
          # Resolve them to the individual runtime libraries used by the executable.
          ${stdenv.cc.libc.bin}/bin/ldd "$out/bin/hypertui-codex" > dependencies
          if grep -q 'not found' dependencies; then
            cat dependencies >&2
            exit 1
          fi
          rpath="$(
            awk '$2 == "=>" && $3 ~ /^\// { print $3 }' dependencies |
              while IFS= read -r library; do
                dirname "$(readlink -f "$library")"
              done |
              sort -u | paste -sd: -
          )"
          test -n "$rpath"
          patchelf --force-rpath --set-rpath "$rpath" "$out/bin/hypertui-codex"
          runHook postInstall
        '';

        passthru = { inherit upstreamRevision sourceDigest; };
        meta.platforms = [ "x86_64-linux" ];
      };

      workerHarness = bundle: { pkgs, codex, tools, bridge, ... }:

      let
        account = "n-codex";
        state = "/var/lib/n-codex";
        home = "${state}/home";
        prepareState = ''
          if [[ "$(id -un)" != "${account}" ]]; then
            echo "Run this command as the n-codex service account." >&2
            exit 1
          fi
          if ! mountpoint -q ${state} || [[ ! -w ${home} ]]; then
            echo "The Codex state volume is not ready. Check n-codex-state.service." >&2
            exit 1
          fi
          umask 077
          export HOME=${home}
          export CODEX_HOME="$HOME/.codex"
          unset CODEX_ACCESS_TOKEN CODEX_API_KEY OPENAI_API_KEY
        '';
        harness = pkgs.writeShellApplication {
          name = "n-codex";
          runtimeInputs = [ pkgs.bubblewrap pkgs.coreutils pkgs.ripgrep pkgs.util-linux ];
          text = ''
            ${prepareState}
            exec ${codex}/bin/codex \
              -c 'cli_auth_credentials_store="file"' \
              -c 'forced_login_method="chatgpt"' "$@"
          '';
        };
        provider = pkgs.writeShellScript "n-hypertui-mcp" ''
          exec ${pkgs.python3}/bin/python3 ${bundle + "/n-hypertui-mcp.py"} \
            --world-executable ${tools}/bin/hypertui --state ${home}/release.n
        '';
        hypertui = pkgs.writeShellApplication {
          name = "n-hypertui-codex";
          runtimeInputs = [ pkgs.coreutils pkgs.util-linux ];
          text = ''
            if [[ $# -ne 1 ]]; then
              echo "Usage: n-hypertui-codex PROMPT" >&2
              exit 2
            fi
            ${prepareState}
            export CODEX=${harness}/bin/n-codex
            export HYPERTUI_MCP=${provider}
            unset HYPERTUI_PAGE_FILE HYPERTUI_CODEX_CONFIG_JSON HYPERTUI_INSTRUCTIONS
            HYPERTUI_RUNTIME_DIR="$(mktemp -d)"
            export HYPERTUI_RUNTIME_DIR
            trap 'rm -rf -- "$HYPERTUI_RUNTIME_DIR"' EXIT
            export HYPERTUI_WORK_DIR="$HYPERTUI_RUNTIME_DIR/work"
            mkdir "$HYPERTUI_WORK_DIR"
            cd "$HYPERTUI_WORK_DIR"
            if [[ ! -s "$CODEX_HOME/models_cache.json" ]]; then
              timeout 60s "$CODEX" debug models >/dev/null
            fi
            ${bridge}/bin/hypertui-codex "$1"
          '';
        };
      in
      {
        users.groups.${account}.gid = 1680;
        users.users.${account} = {
          isSystemUser = true;
          group = account;
          uid = 1680;
          inherit home;
        };

        environment.systemPackages = [ harness hypertui ];
        environment.etc."codex/requirements.toml".text = ''
          allowed_sandbox_modes = ["read-only", "workspace-write"]

          [permissions.filesystem]
          deny_read = ["${home}/.codex"]
        '';

        systemd.services.n-codex-state = {
          description = "Mount the persistent Codex state volume";
          wantedBy = [ "multi-user.target" ];
          wants = [ "fetch-ec2-metadata.service" ];
          after = [ "fetch-ec2-metadata.service" ];
          path = [ pkgs.e2fsprogs pkgs.util-linux ];
          unitConfig.StartLimitIntervalSec = 0;
          serviceConfig = {
            Type = "oneshot";
            RemainAfterExit = true;
            Restart = "on-failure";
            RestartSec = "10s";
          };
          script = ''
            volume="$(cat /etc/ec2-metadata/user-data)"
            if [[ ! "$volume" =~ ^vol-([a-f0-9]{8}|[a-f0-9]{17})$ ]]; then
              echo "Missing or invalid Codex state volume ID in EC2 user data." >&2
              exit 1
            fi
            disk="/dev/disk/by-id/nvme-Amazon_Elastic_Block_Store_vol''${volume#vol-}"
            test -b "$disk"
            mkdir -p ${state}
            if ! mountpoint -q ${state}; then
              signature="$(wipefs --noheadings --output TYPE "$disk")"
              case "$signature" in
                "") mkfs.ext4 -q "$disk" ;;
                ext4) ;;
                *) echo "Unexpected filesystem signature on the Codex state volume." >&2; exit 1 ;;
              esac
              mount -t ext4 -o nodev,nosuid "$disk" ${state}
            fi
            install -d -m 0700 -o ${account} -g ${account} ${home}
          '';
        };
      };

      # Used by the portable worker-image bundle without evaluating this flake's other outputs.
      mkWorkerImage = workerNixpkgs: bundle:
        let
          worker = builtins.fromJSON (builtins.readFile (bundle + "/worker.json"));
          pkgs = import workerNixpkgs { inherit (worker) system; };
          tools = pkgs.callPackage (workerTools bundle worker) { };
          codex = pkgs.callPackage workerCodex { };
          bridge = pkgs.callPackage (workerBridge bundle) { };
          configuration = workerNixpkgs.lib.nixosSystem {
            specialArgs = { inherit worker tools codex bridge; };
            modules = [
              "${workerNixpkgs}/nixos/maintainers/scripts/ec2/amazon-image.nix"
              (
                {
                  lib,
                  pkgs,
                  worker,
                  tools,
                  ...
                }:
                {
                  imports = [ (workerHarness bundle) ];

                  nixpkgs.hostPlatform = worker.system;
                  system.stateVersion = "26.05";
                  system.nixos.versionSuffix = ".${builtins.substring 0 7 worker.pins.nixpkgsRev}";

                  ec2.efi = true;
                  virtualisation.amazon-init.enable = false;
                  amazonImage.format = "vpc";
                  image.baseName = "n-worker";
                  virtualisation.diskSize = worker.rootMiB;

                  services.openssh.enable = lib.mkForce false;
                  services.amazon-ssm-agent.enable = true;
                  networking.firewall.enable = true;

                  nix.settings.experimental-features = [
                    "nix-command"
                    "flakes"
                  ];
                  nix.channel.enable = false;
                  environment.etc."n-worker/toolchain.json".source = (bundle + "/worker.json");
                  environment.systemPackages = [
                    tools
                    pkgs.awscli2
                    pkgs.git
                  ];
                }
              )
            ];
          };
          image = configuration.config.system.build.amazonImage;
        in {
          nixosConfigurations.worker = configuration;
          packages.${worker.system} = { inherit image tools codex bridge; default = image; };
        };

      leanToolchain = "leanprover/lean4:v4.34.1";
      mathlibUrl = "https://github.com/leanprover-community/mathlib4.git";
      mathlibRevision = "d13f23b723b8a846827a245b89c10fc7d3f11612";
      foxMooneyToolchain = "leanprover/lean4:v4.35.0";
      foxMooneyMathlibRevision = "56a005855ea17e0b0958f73ec801ae140b0a1679";

      lakeDependency = name: url: scope: inputRev: rev: configFile: {
        inherit name url scope inputRev rev configFile;
        type = "git";
        subDir = null;
        manifestFile = "lake-manifest.json";
        inherited = scope != "";
      };
      lakeManifest = {
        version = "1.2.0";
        packagesDir = ".lake/packages";
        packages = [
          (lakeDependency "mathlib" mathlibUrl "" mathlibRevision mathlibRevision "lakefile.lean")
            (lakeDependency "plausible" "https://github.com/leanprover-community/plausible" "leanprover-community" "main" "118aa17ee84656b8bd727fef7c458ee8c833385c" "lakefile.toml")
            (lakeDependency "LeanSearchClient" "https://github.com/leanprover-community/LeanSearchClient" "leanprover-community" "main" "ddf04cf3949fa556442341e87d47f9f6e6074707" "lakefile.toml")
            (lakeDependency "importGraph" "https://github.com/leanprover-community/import-graph" "leanprover-community" "main" "e928b72544873815af278d38681b31c0293588e3" "lakefile.toml")
            (lakeDependency "proofwidgets" "https://github.com/leanprover-community/ProofWidgets4" "leanprover-community" "main" "106ff4fafc74ef4ac99d81dbf3ab399118f497a5" "lakefile.lean")
            (lakeDependency "aesop" "https://github.com/leanprover-community/aesop" "leanprover-community" "master" "355695d523e41d0554926416cba2a2b3544fbbc9" "lakefile.toml")
            (lakeDependency "Qq" "https://github.com/leanprover-community/quote4" "leanprover-community" "master" "6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259" "lakefile.toml")
            (lakeDependency "batteries" "https://github.com/leanprover-community/batteries" "leanprover-community" "main" "f2effa3d803fda822b1f97b806c47cf2adfbcbc2" "lakefile.toml")
            (lakeDependency "Cli" "https://github.com/leanprover/lean4-cli" "leanprover" "v4.34.0" "e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204" "lakefile.toml")
        ];
        name = "FTN";
        lakeDir = ".lake";
        fixedToolchain = false;
      };
      leanConfig = pkgs:
        let
          toolchain = pkgs.writeText "n-lean-toolchain" "${leanToolchain}\n";
          foxToolchain = pkgs.writeText "fox-mooney-lean-toolchain" "${foxMooneyToolchain}\n";
          manifest = pkgs.writeText "n-lake-manifest.json" (builtins.toJSON lakeManifest + "\n");
          lakefile = pkgs.writeText "n-lakefile.toml" ''
            name = "FTN"
            version = "0.1.0"
            defaultTargets = ["FTN"]

            [[require]]
            name = "mathlib"
            git = "${mathlibUrl}"
            rev = "${mathlibRevision}"

            [[lean_lib]]
            name = "FTN"
            srcDir = "src/lean"

            [[lean_lib]]
            name = "NCanonical"
            roots = ["NCanonical.ScopeViews"]
          '';
          foxLakefile = pkgs.writeText "fox-mooney-lakefile.toml" ''
            name = "FoxMooney"

            [[require]]
            name = "mathlib"
            git = "${mathlibUrl}"
            rev = "${foxMooneyMathlibRevision}"
          '';
        in pkgs.runCommand "n-lean-config" { } ''
          mkdir -p "$out/math/FoxMooney" "$out/math/GRH/src/foundations"
          cp ${toolchain} "$out/lean-toolchain"
          cp ${toolchain} "$out/math/GRH/src/foundations/lean-toolchain"
          cp ${manifest} "$out/lake-manifest.json"
          cp ${lakefile} "$out/lakefile.toml"
          cp ${foxToolchain} "$out/math/FoxMooney/lean-toolchain"
          cp ${foxLakefile} "$out/math/FoxMooney/lakefile.toml"
        '';
      configureLean = pkgs: pkgs.writeShellApplication {
        name = "configure-lean";
        runtimeInputs = [ pkgs.coreutils pkgs.diffutils pkgs.git ];
        text = ''
          root=$(git rev-parse --show-toplevel)
          if [[ ! -f "$root/src/lean/FTN.n" || ! -f "$root/flake.nix" ]]; then
            printf '%s\n' 'Run configure-lean inside the N checkout.' >&2
            exit 2
          fi
          case "''${1:-}" in
            ""|--refresh) ;;
            *) printf 'Usage: configure-lean [--refresh]\n' >&2; exit 2 ;;
          esac
          config=${leanConfig pkgs}
          files=(lean-toolchain lakefile.toml lake-manifest.json
                 math/FoxMooney/lean-toolchain math/FoxMooney/lakefile.toml
                 math/GRH/src/foundations/lean-toolchain)
          for file in "''${files[@]}"; do
            target="$root/$file"
            if [[ -L "$target" || ( -e "$target" && ! -f "$target" ) ]]; then
              printf 'Cannot install Lean configuration at %s.\n' "$target" >&2
              exit 2
            fi
            if [[ -f "$target" && "''${1:-}" != --refresh ]] &&
               ! cmp -s "$config/$file" "$target"; then
              printf 'Local %s differs from the Nix configuration. Use configure-lean --refresh to replace it.\n' "$file" >&2
              exit 2
            fi
          done
          for file in "''${files[@]}"; do
            target="$root/$file"
            if ! cmp -s "$config/$file" "$target"; then
              temporary=$(mktemp "$target.XXXXXXXX")
              trap 'rm -f "$temporary"' EXIT
              install -m 0644 "$config/$file" "$temporary"
              if [[ "''${1:-}" == --refresh ]]; then
                mv -fT "$temporary" "$target"
              else
                mv -nT "$temporary" "$target"
                if ! cmp -s "$config/$file" "$target"; then
                  printf 'Local %s changed during setup.\n' "$file" >&2
                  exit 2
                fi
              fi
              rm -f "$temporary"
              trap - EXIT
            fi
          done
        '';
      };

      # Instructions for AI coding agents. Agents read AGENTS.md from the working
      # directory, so `nix develop` writes this to the root (Git-ignored).
      agentsText = ''
        # FTN: the theory and science repository

        Pedro consolidated the theory and its benchmarks here on 2026-11-09.
        N1 and the former standalone N checkout are retired. Start new cloud work
        from [the overview](src/OVERVIEW.md#fresh-checkout) on GitHub `main`. The application repository is
        `near-research-org/hypertui`. Preserved AI research describes
        earlier models. This file is generated from `flake.nix` by `nix develop`; edit it there.

        - **Canonical working syntax:** start from `research/NOTATION.md`. On
          2026-11-16 Pedro selected the newer notation developed with his mathematics
          collaborator: `ε`, `↑` / `↓`, `≅`, and no explicit zero-turn token. The
          latest correction uses `τ` for one full turn and writes repetitions out.
          Do not use numeric multipliers such as `2·τ` or `2t`, repetition counts,
          or ellipses to compress N terms. Radian conversions and numeric arithmetic
          belong in the ordinary-math translation. This does not restore causal ticks.
          Generate chat notation from the requested file using `n chat FILE.n`.
          In chat, raise forward turns, lower reverse turns, and display an open
          conjecture’s relation as `≅?`. Write `≅?` on the goal in ordinary `.n`
          source too. Givens and established comparisons use `≅`.
          Present the user's statement first and ordinary math directly underneath;
          there are no native calculus operators or invented coefficient expressions.
          Scopes now constrain both amounts and bases. Define subdivisions through
          repeated terms, and distinguish accumulated amounts from circular endpoints.
          `research/EXAMPLES.md` states its ordinary-math interpretations explicitly;
          its real-exponential examples do not silently change the angular reading.
        - The earlier time-based N3D / 3D + Time version is set aside. Its ticks,
          evolution rules, and historical task instructions must not be imported into
          the current syntax work. `research/NOTATION-HISTORY.md` preserves the record.
        - `src/bend/main.bend` defaults to the canonical UTF-8 frontend and JSON IR.
          `src/bin/n.py` invokes that Bend frontend and the explicit ordinary-mathematics
          backend in `src/canonical/`. See `src/canonical/README.md`; validate the
          documented corpus with `n examples` and the canonical tests.
          A successful Bend `check` asserts syntax validity, not mathematical truth.
        - `src/lean/FTN.n`, the historical Bend kernel modules, and generated `src/lean/FTN.lean`
          retain N3D. Access them through `legacy-check` / `legacy-transpile`.
          Their namespace `N` and scientific proof targets remain historical;
          the new compiler does not silently migrate their mathematical meaning.
        - For work on the retained proof model, proposed theory changes must be
          changes to `Isomorphism` itself. Use RQI
          for a concrete proposal before adoption; do not add an external detector or
          economic law as a substitute. Continue derivations from the unchanged rule.
        - `math/GRH` contains unconditional RH and GRH targets and derived mathematics.
        - `math/PvsNP` contains independent Cook–Levin and P ≠ NP targets.
        - `math/Millennium` contains unforced 3D Navier–Stokes, smooth Poincaré in
          dimension four and BSD; `math/NumberTheory` contains independent open targets.
        - `benchmarks/math.json` registers every Millennium family. Hodge uses the
          dedicated pinned library in `third_party/hodge`; Yang–Mills remains explicitly
          statement-incomplete until a faithful formalization is supplied.
        - `physics/ToE` is the physics model; `physics/SM`, `physics/GR` and
          `physics/Cosmology` hold its domains. `physics/scorer` owns observations.
        - `economics/FTE` contains economics, with the other economics domains beside it.
        - `legacy/FTN` and `legacy/N/src/lang` keep the old N1 module checker used by
          `nix flake check`. Historical code is not another authoritative theory.
        - No new axioms, `sorry`, `admit`, or assumed open conjectures to make a target
          pass. Final benchmark theorems are unconditional. Keep open proofs red.
        - Do not add new conjectures or extra open diagnostic targets. Work on proofs
          and calculations for the existing objectives; report unresolved steps there.
        - `nix run .#check -- --with-observations` checks the shared theory, math targets,
          and strict empirical gate. Exit 1 means proof/statement/interpretation gaps;
          exit 2 means setup/build failure. No invalid proxy may count as a Millennium target.
        - A failed proof does not by itself prove an inference rule is insufficient.
          Distinguish missing proofs, missing interpretations and false predictions.
        - Physics/economics scripts remain prior model calculations until proved linked
          to FTN. Moving them here does not establish that link. Do not label their
          fitted inputs or older matches as new predictions from FTN.
        - Empirical theory runs use the full system. The user's expanded mathematical
          suite explicitly includes Navier–Stokes; this supersedes the earlier RH-only
          scope. Do not introduce subsystem simulations into the empirical run.
        - Keep edits to scientific formulas distinct from path/infrastructure migration.

        Status: the newer notation is canonical; the time-based implementation is
        retained as earlier work. Its mathematical proofs remain open and empirical
        model integration unfinished. No RH or P-versus-NP proof is claimed.
      '';

      # Git ignore rules. The dev shell and repo apps point core.excludesFile here,
      # so the repository needs no .gitignore.
      gitIgnoreText = ''
          /AGENTS.md
          .agents/
          .build/
          .lake/
          /build/
          __pycache__/
          .pytest_cache/
          *.pyc
          .DS_Store
          result
          result-*
          /lean-toolchain
          /lakefile.toml
          /lake-manifest.json
          /math/FoxMooney/lean-toolchain
          /math/FoxMooney/lakefile.toml
          /math/GRH/src/foundations/lean-toolchain
      '';
      # Write the ignore rules to .git/info/exclude (inside .git, never visible).
      useGitIgnore = pkgs: ''
        if n_git_dir=$(${pkgs.git}/bin/git rev-parse --git-common-dir 2>/dev/null); then
          mkdir -p "$n_git_dir/info"
          printf '%s' ${nixpkgs.lib.escapeShellArg gitIgnoreText} > "$n_git_dir/info/exclude"
          ${pkgs.git}/bin/git config --unset core.excludesFile 2>/dev/null || true
        fi
      '';

      python = pkgs: pkgs.python3.withPackages (ps: [ ps.sympy ps.pytest ]);
      # These modules use native objects; use their canonical Lean checks, not the N1 parser.
      # Repo commands: `nix run .#check` (proof gate) and `nix run .#test` (pytest suite).
      repoApp = pkgs: name: command: {
        type = "app";
        program = "${pkgs.writeShellScriptBin "n-${name}" ''
          export PATH=${nixpkgs.lib.makeBinPath [ pkgs.elan pkgs.git ]}:$PATH
          root=$(git rev-parse --show-toplevel) || exit 1
          cd "$root"
          generated="lean-toolchain lakefile.toml lake-manifest.json math/FoxMooney/lean-toolchain math/FoxMooney/lakefile.toml math/GRH/src/foundations/lean-toolchain"
          trap 'cd "$root" && rm -f $generated' EXIT
          export PYTHONDONTWRITEBYTECODE=1
          ${useGitIgnore pkgs}
          ${configureLean pkgs}/bin/configure-lean --refresh || exit $?
          ${python pkgs}/bin/python3 ${command} "$@"
        ''}/bin/n-${name}";
      };
      leanCheck = pkgs: suite: {
        type = "app";
        program = "${pkgs.writeShellScriptBin "n-check-${suite}" ''
          export PATH=${nixpkgs.lib.makeBinPath [ pkgs.elan pkgs.git ]}:$PATH
          root=$(git rev-parse --show-toplevel) || exit 1
          cd "$root"
          generated="lean-toolchain lakefile.toml lake-manifest.json math/FoxMooney/lean-toolchain math/FoxMooney/lakefile.toml math/GRH/src/foundations/lean-toolchain"
          trap 'cd "$root" && rm -f $generated' EXIT
          export PYTHONDONTWRITEBYTECODE=1
          ${useGitIgnore pkgs}
          ${configureLean pkgs}/bin/configure-lean --refresh || exit $?
          ${python pkgs}/bin/python3 src/check.py --only ${suite} "$@"
        ''}/bin/n-check-${suite}";
      };
    in
    {
      lib = { inherit mkWorkerImage; };
      checks = forAllSystems (_: pkgs: nixpkgs.lib.mapAttrs (n1Check pkgs) n1Modules);
      apps = forAllSystems (_: pkgs: {
        check = repoApp pkgs "check" "src/check.py";
        test = repoApp pkgs "test" "-m pytest -p no:cacheprovider tests";
        configure-lean = {
          type = "app";
          program = "${configureLean pkgs}/bin/configure-lean";
        };
        check-grh = leanCheck pkgs "grh-suite";
        check-pvsnp = leanCheck pkgs "complexity";
      });
      packages = forAllSystems (system: pkgs: rec {
        # The upstream binary is used as shipped (no patchelf): it runs on the
        # Codespaces Ubuntu base and on macOS, not on bare NixOS.
        bend = pkgs.stdenvNoCC.mkDerivation {
          pname = "bend";
          version = bendVersion;
          src = pkgs.fetchurl {
            url = "https://github.com/bendlang/bend/releases/download/v${bendVersion}/bend-${bendVersion}-${bendReleases.${system}.arch}.tar.gz";
            hash = bendReleases.${system}.hash;
          };
          dontUnpack = true;
          dontFixup = true;
          installPhase = ''
            mkdir -p $out
            tar -xzf $src -C $out --strip-components=1
          '';
        };
        default = bend;
      } // nixpkgs.lib.optionalAttrs (builtins.elem system cloudSystems) {
        cosmology-deploy-config = cosmologyDeployConfig (cloudPkgs system);
        cosmology-json = terraform system false;
        cosmology-spot-json = terraform system true;
      });

      devShells = forAllSystems (system: pkgs: {
        default = pkgs.mkShell {
          packages = [
            self.packages.${system}.bend
            pkgs.clang
            (python pkgs)
            pkgs.elan
            (configureLean pkgs)
            pkgs.git
            pkgs.nil
            pkgs.nixfmt
          ];
          # Native N builds link -lsqlite3 -lz (src/bin/n-build).
          buildInputs = [ pkgs.sqlite pkgs.zlib ];
          shellHook = ''
            export FTN_BEND=${self.packages.${system}.bend}/bin/bend
            export BEND_NO_TELEMETRY=1
            export PYTHONDONTWRITEBYTECODE=1
            ${useGitIgnore pkgs}
            if project_root=$(git rev-parse --show-toplevel 2>/dev/null) &&
               [[ -f "$project_root/src/lean/FTN.n" && -f "$project_root/flake.nix" ]]; then
              export PATH="$project_root/src/bin:$PATH"
              printf '%s' ${nixpkgs.lib.escapeShellArg agentsText} > "$project_root/AGENTS.md"
            fi
          '';
        };
        cosmology = pkgs.mkShell {
          packages = [ (cosmologyPython pkgs) ];
        };
        economics = pkgs.mkShell {
          packages = [ (pkgs.python3.withPackages (ps: [ ps.sympy ps.mpmath ])) ];
        };
      } // nixpkgs.lib.optionalAttrs (builtins.elem system cloudSystems) (
        { cosmology-deploy = cosmologyDeploy (cloudPkgs system); }
        // nixpkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
          cosmology-job = cosmologyJob { pkgs = cloudPkgs system; };
        }
      ));
    };
}
