{
  description = "N: Lean 4 formal theories";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    terranix = {
      url = "github:terranix/terranix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { self, nixpkgs, terranix, ... }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" "x86_64-darwin" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems
        (system: f system nixpkgs.legacyPackages.${system});

      leanToolchain = "leanprover/lean4:v4.34.1";

      lakefileToml = ''
        name = "N"
        version = "0.1.0"
        defaultTargets = ["Kernel", "ToN", "Riemann", "TonCli"]
        srcDir = $sourcePath
        buildDir = "build"
        enableArtifactCache = false
        moreLeanArgs = ["-DwarningAsError=true"]

        [[lean_lib]]
        name = "Kernel"
        srcDir = "."
        roots = ["ToN.Kernel"]

        [[lean_lib]]
        name = "ToN"
        srcDir = "."
        roots = ["ToN"]

        [[lean_lib]]
        name = "Riemann"
        srcDir = "."
        roots = ["riemann.Main"]

        [[lean_exe]]
        name = "TonCli"
        srcDir = "ToN"
        root = "TonCli"
        supportInterpreter = true
      '';

      gitIgnore = pkgs: pkgs.writeText "n-gitignore" ''
        .agents/
        .build/
        .lake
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
      '';

      useGitIgnore = pkgs: ''
        if _n_git_root=$(${pkgs.git}/bin/git rev-parse --show-toplevel 2>/dev/null); then
          ${pkgs.git}/bin/git -C "$_n_git_root" config --local core.excludesFile ${gitIgnore pkgs} 2>/dev/null || true
        fi
      '';

      lakeManifestJson = builtins.toJSON {
        version = "1.2.0";
        packagesDir = ".lake/packages";
        name = "N";
        lakeDir = ".lake";
        fixedToolchain = false;
        packages = [];
      };

      lakeWrapper = pkgs: pkgs.writeShellScriptBin "lake" ''
        set -euo pipefail
        export ELAN_TOOLCHAIN=${leanToolchain}
        ${useGitIgnore pkgs}
        repoRoot=$(${pkgs.git}/bin/git rev-parse --show-toplevel)
        cacheRoot=$(${pkgs.coreutils}/bin/realpath -m "''${XDG_CACHE_HOME:-$HOME/.cache}/N/lake")
        case "$cacheRoot/" in
          "$repoRoot/"*) echo "Lake needs an XDG cache directory outside $repoRoot" >&2; exit 1 ;;
        esac

        # Keep each checkout's live sources and incremental build outputs paired.
        workspaceId=$(printf '%s\0%s' "$repoRoot" "$cacheRoot" | ${pkgs.git}/bin/git hash-object --stdin)
        workspace="$cacheRoot/workspaces/$workspaceId"
        export LAKE_CACHE_DIR="$cacheRoot/cache"
        mkdir -p "$workspace"
        sourcePath=$(${pkgs.jq}/bin/jq -cn --arg path "$repoRoot" '$path')

        # Publish complete files so simultaneous Lake invocations can load them.
        scratch=$(mktemp "$workspace/.config.XXXXXXXX")
        trap 'rm -f "$scratch"' EXIT
        if [[ ! -f "$workspace/lake-manifest.json" ]]; then
          printf '%s\n' '${lakeManifestJson}' > "$scratch"
          mv "$scratch" "$workspace/lake-manifest.json"
        fi
        cat > "$scratch" <<TOML
        ${lakefileToml}TOML
        mv "$scratch" "$workspace/lakefile.toml"

        args=()
        for arg in "$@"; do
          if [[ "$arg" == "-DwarningAsError=true" ]]; then
            args+=(--wfail)
          else
            args+=("$arg")
          fi
        done

        exec ${pkgs.elan}/bin/lake --dir "$workspace" "''${args[@]}"
      '';

      tonWrapper = pkgs: pkgs.writeShellScriptBin "ton" ''
        set -euo pipefail
        export ELAN_TOOLCHAIN=${leanToolchain}
        export PATH="$PATH:${pkgs.elan}/bin:${pkgs.coreutils}/bin:${pkgs.git}/bin"
        cacheRoot=$(${pkgs.coreutils}/bin/realpath -m "''${XDG_CACHE_HOME:-$HOME/.cache}/N/lake")

        repoRoot=""
        if gitRoot=$(${pkgs.git}/bin/git rev-parse --show-toplevel 2>/dev/null) && [[ -f "$gitRoot/ToN/Kernel.lean" ]]; then
          repoRoot=$(${pkgs.coreutils}/bin/realpath -m "$gitRoot")
        elif [[ -n "''${N_REPO_ROOT:-}" ]]; then
          cand=$(${pkgs.coreutils}/bin/realpath -m "$N_REPO_ROOT")
          if [[ -f "$cand/ToN/Kernel.lean" ]]; then
            repoRoot="$cand"
          fi
        fi

        workspace=""
        if [[ -n "$repoRoot" ]]; then
          case "$cacheRoot/" in
            "$repoRoot/"*) echo "Lake needs an XDG cache directory outside $repoRoot" >&2; exit 1 ;;
          esac
          workspaceId=$(printf '%s\0%s' "$repoRoot" "$cacheRoot" | ${pkgs.git}/bin/git hash-object --stdin)
          workspace="$cacheRoot/workspaces/$workspaceId"
        else
          for ws in "$cacheRoot"/workspaces/*; do
            [[ -x "$ws/build/bin/TonCli" && -f "$ws/lakefile.toml" ]] || continue
            rawSrc=$(${pkgs.gnused}/bin/sed -n 's/^srcDir = //p' "$ws/lakefile.toml" | head -n 1)
            candRoot=$(printf '%s\n' "$rawSrc" | ${pkgs.jq}/bin/jq -r . 2>/dev/null || true)
            if [[ -n "$candRoot" ]]; then
              candRoot=$(${pkgs.coreutils}/bin/realpath -m "$candRoot")
              if [[ -f "$candRoot/ToN/Kernel.lean" ]]; then
                expectedId=$(printf '%s\0%s' "$candRoot" "$cacheRoot" | ${pkgs.git}/bin/git hash-object --stdin)
                if [[ "$ws" == "$cacheRoot/workspaces/$expectedId" ]]; then
                  if [[ -z "$workspace" || "$ws/build/bin/TonCli" -nt "$workspace/build/bin/TonCli" ]]; then
                    repoRoot="$candRoot"
                    workspace="$ws"
                  fi
                fi
              fi
            fi
          done
        fi

        if [[ -z "$workspace" || -z "$repoRoot" ]]; then
          echo "ton: TonCli is not built yet or N repository could not be located. Run 'lake build' inside the N checkout first." >&2
          exit 1
        fi

        tonBin="$workspace/build/bin/TonCli"
        kernelOlean="$workspace/build/lib/lean/ToN/Kernel.olean"
        if [[ ! -x "$tonBin" || ! -f "$kernelOlean" ]]; then
          echo "ton: TonCli or Kernel.olean is not built yet (expected $tonBin). Run 'lake build' first." >&2
          exit 1
        fi

        leanPrefix=$(${pkgs.elan}/bin/lean --print-prefix)
        export LEAN_SYSROOT="$leanPrefix"
        export LEAN_PATH="$workspace/build/lib/lean:$leanPrefix/lib/lean''${LEAN_PATH:+:$LEAN_PATH}"
        if [[ "$(${pkgs.coreutils}/bin/uname -s)" == "Darwin" ]]; then
          export DYLD_LIBRARY_PATH="$leanPrefix/lib/lean''${DYLD_LIBRARY_PATH:+:$DYLD_LIBRARY_PATH}"
        else
          export LD_LIBRARY_PATH="$leanPrefix/lib/lean''${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
        fi
        export N_REPO_ROOT="$repoRoot"

        exec "$tonBin" "$@"
      '';

      # amazon-init reads NixOS configuration directly from EC2 user data. Its
      # channel header pins the rebuilt OS to this flake's locked nixpkgs.
      leanWorker = ''
        ### https://github.com/NixOS/nixpkgs/archive/${nixpkgs.rev}.tar.gz nixos
        { pkgs, modulesPath, ... }: {
          imports = [ (modulesPath + "/virtualisation/amazon-image.nix") ];
          system.stateVersion = "24.11";
          nix.settings.experimental-features = [ "nix-command" "flakes" ];
          programs.nix-ld.enable = true;
          programs.nix-ld.libraries = with pkgs; [ stdenv.cc.cc.lib gmp zlib ];
          environment.systemPackages = with pkgs; [ elan git rsync zstd curl jq ripgrep ];
          fileSystems."/mnt/ram" = {
            device = "tmpfs";
            fsType = "tmpfs";
            options = [ "size=50%" "mode=0755" "nodev" "nosuid" ];
          };
          systemd.services.n-lean-toolchain = {
            description = "Install the pinned Lean toolchain";
            wantedBy = [ "multi-user.target" ];
            wants = [ "network-online.target" ];
            after = [ "network-online.target" ];
            path = [ pkgs.elan ];
            environment.HOME = "/root";
            serviceConfig = {
              Type = "oneshot";
              RemainAfterExit = true;
              Restart = "on-failure";
              RestartSec = "30s";
            };
            script = "elan default ${leanToolchain} && lean --version";
          };
          systemd.timers.n-idle-guard = {
            wantedBy = [ "timers.target" ];
            timerConfig = { OnBootSec = "1min"; OnUnitActiveSec = "1min"; };
          };
          systemd.services.n-idle-guard = {
            description = "Power off an idle Lean builder";
            path = with pkgs; [ coreutils procps systemd ];
            serviceConfig.Type = "oneshot";
            script = '''
              set -eu
              stamp=/run/n-last-active
              now=$(date +%s)
              if [ ! -e "$stamp" ] || pgrep -x 'lean|leanc|lake|TonCli|elan|rsync|nix|nix-build' >/dev/null ||
                 pgrep -f '^sshd(-session)?: [^ ]+@' >/dev/null; then
                echo "$now" > "$stamp"
              elif (( now - $(cat "$stamp") >= ''${var.idle_shutdown_minutes} * 60 )); then
                systemctl poweroff
              fi
            ''';
          };
        }
      '';

      terraform = system: spot: terranix.lib.terranixConfiguration {
        inherit system;
        modules = [ {
          terraform.required_providers.aws = { source = "hashicorp/aws"; version = "= 5.100.0"; };
          provider.aws = {
            region = "\${var.region}";
            default_tags.tags = { Project = "N"; ManagedBy = "terranix"; };
          };
          variable = {
            region = { type = "string"; default = "us-east-1"; };
            availability_zone = { type = "string"; default = "us-east-1c"; };
            instance_type = { type = "string"; default = if spot then "c7a.24xlarge" else "c7a.12xlarge"; };
            ami_releases = {
              type = "list(string)";
              default = [ "26.05" "25.11" "25.05" ];
              description = "Official NixOS base AMI releases to consider, newest image first.";
              validation = [{
                condition = "\${length(var.ami_releases) > 0 && alltrue([for r in var.ami_releases : can(regex(\"^[0-9]{2}[.][0-9]{2}$\", r))])}";
                error_message = "Supply one or more NixOS releases in YY.MM format.";
              }];
            };
            operator_cidr = {
              type = "string";
              validation = [{
                condition = "\${can(cidrnetmask(var.operator_cidr)) && endswith(var.operator_cidr, \"/32\")}";
                error_message = "SSH requires a single operator IPv4 address with a /32 prefix.";
              }];
            };
            ssh_public_key.type = "string";
            idle_shutdown_minutes = {
              type = "number"; default = 90;
              validation = [{
                condition = "\${var.idle_shutdown_minutes > 0 && floor(var.idle_shutdown_minutes) == var.idle_shutdown_minutes}";
                error_message = "Idle minutes must be a positive integer.";
              }];
            };
          };
          data = {
            aws_ami.nixos = {
              owners = [ "427812963091" ];
              most_recent = true;
              filter = [
                { name = "name"; values = "\${[for r in var.ami_releases : format(\"nixos/%s.*-x86_64-linux\", r)]}"; }
                { name = "architecture"; values = [ "x86_64" ]; }
                { name = "virtualization-type"; values = [ "hvm" ]; }
                { name = "root-device-type"; values = [ "ebs" ]; }
                { name = "state"; values = [ "available" ]; }
              ];
            };
            aws_vpc.default.default = true;
            aws_subnet.worker = {
              vpc_id = "\${data.aws_vpc.default.id}";
              availability_zone = "\${var.availability_zone}";
              default_for_az = true;
            };
          };
          resource = {
            aws_key_pair.worker = { key_name_prefix = "n-lean-"; public_key = "\${var.ssh_public_key}"; };
            aws_security_group.worker = {
              name_prefix = "n-lean-";
              vpc_id = "\${data.aws_vpc.default.id}";
            };
            aws_vpc_security_group_ingress_rule.ssh = {
              security_group_id = "\${aws_security_group.worker.id}";
              ip_protocol = "tcp"; from_port = 22; to_port = 22;
              cidr_ipv4 = "\${var.operator_cidr}";
            };
            aws_vpc_security_group_egress_rule.outbound = {
              security_group_id = "\${aws_security_group.worker.id}";
              ip_protocol = "-1"; cidr_ipv4 = "0.0.0.0/0";
            };
            aws_instance.worker = {
              ami = "\${data.aws_ami.nixos.id}";
              instance_type = "\${var.instance_type}";
              subnet_id = "\${data.aws_subnet.worker.id}";
              key_name = "\${aws_key_pair.worker.key_name}";
              vpc_security_group_ids = [ "\${aws_security_group.worker.id}" ];
              associate_public_ip_address = true;
              depends_on = [ "aws_vpc_security_group_egress_rule.outbound" ];
              root_block_device = {
                volume_type = "gp3"; volume_size = 200; iops = 16000; throughput = 750;
                encrypted = true; delete_on_termination = true;
              };
              metadata_options = { http_endpoint = "enabled"; http_tokens = "required"; };
              tags.Name = "n-lean-nixos";
              user_data = leanWorker;
              user_data_replace_on_change = true;
            } // (if spot then {
              instance_market_options = {
                market_type = "spot";
                spot_options = { spot_instance_type = "one-time"; instance_interruption_behavior = "terminate"; };
              };
            } else { instance_initiated_shutdown_behavior = "terminate"; });
          };
          output = {
            region.value = "\${var.region}";
            instance_id.value = "\${aws_instance.worker.id}";
            public_ip.value = "\${aws_instance.worker.public_ip}";
          };
        } ];
      };

      leanAws = system: pkgs:
        let sshTransport = pkgs.writeShellScript "lean-aws-ssh" ''
          exec ssh -i "$LEAN_AWS_KEY" -o IdentitiesOnly=yes -o StrictHostKeyChecking=accept-new \
            -o "UserKnownHostsFile=$LEAN_AWS_STATE/known_hosts" -o ConnectTimeout=8 -o ServerAliveInterval=30 "$@"
        '';
        in pkgs.writeShellApplication {
        name = "lean-aws";
        runtimeInputs = with pkgs; [ opentofu awscli2 rsync curl openssh git jq coreutils flock ];
        text = ''
          usage() {
            cat <<'HELP'
          lean-aws up [--ondemand] [--yes] [--type TYPE] [--az ZONE] [--idle MINUTES] [--ami-release YY.MM]
          lean-aws ip | status | ssh [COMMAND ...] | sync | build [TARGET ...] | down [--yes]
          Run sync from the N checkout. Build runs Lake in its synced tree on /mnt/ram.
          HELP
          }
          die() { echo "$*" >&2; exit 2; }
          command=''${1:-help}
          shift || true
          case "$command" in
            help|-h|--help) usage; exit 0 ;;
            up|build|ssh|down) ;;
            sync|ip|status) (( $# == 0 )) || die "Unexpected arguments to $command" ;;
            *) usage >&2; exit 2 ;;
          esac

          # Keep the NixOS deployment separate from existing builders in N/tofu.
          state=$(realpath -m "''${XDG_CACHE_HOME:-$HOME/.cache}/N/tofu/nixos")
          ancestor=$state
          while [[ ! -d "$ancestor" ]]; do ancestor=$(dirname "$ancestor"); done
          if git -C "$ancestor" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
            die "OpenTofu needs an XDG cache directory outside the checkout"
          fi
          export TF_DATA_DIR="$state/.terraform" TF_WORKSPACE=default
          tofu_state() { tofu -chdir="$state" "$@"; }
          key="$HOME/.ssh/n-aws-lean"
          export LEAN_AWS_STATE="$state" LEAN_AWS_KEY="$key"
          public_ip() {
            local ip
            ip=$(tofu_state output -raw public_ip) || return
            [[ "$ip" =~ ^([0-9]{1,3}\.){3}[0-9]{1,3}$ ]] || die "No public IP in NixOS builder state"
            printf '%s\n' "$ip"
          }
          remote() {
            local ip
            ip=$(public_ip) || return
            ${sshTransport} "root@$ip" "$@"
          }
          lock_state() {
            exec 9>"$state/.lean-aws.lock"
            flock -x 9
          }
          aws_credentials() {
            # The pinned AWS provider predates AWS CLI login profiles.
            local credentials
            credentials=$(aws configure export-credentials --format env)
            eval "$credentials"
          }

          case "$command" in
            up)
              mode=spot
              auto_approve=()
              type="" az="" idle="" release=""
              while (( $# )); do
                case "$1" in
                  --ondemand) mode=ondemand; shift; continue ;;
                  --yes|-y) auto_approve=(-auto-approve); shift; continue ;;
                  --type|--az|--idle|--ami-release)
                    (( $# >= 2 )) && [[ -n "$2" && "$2" != --* ]] || die "$1 requires a value" ;;
                  *) die "Unknown up option $1" ;;
                esac
                case "$1" in
                  --type) type=$2 ;;
                  --az) az=$2 ;;
                  --idle) [[ "$2" =~ ^[1-9][0-9]*$ ]] || die "Idle minutes must be positive"; idle=$2 ;;
                  --ami-release) [[ "$2" =~ ^[0-9]{2}\.[0-9]{2}$ ]] || die "Use a YY.MM release"; release=$2 ;;
                esac
                shift 2
              done
              umask 077
              mkdir -p "$state" "$(dirname "$key")"
              lock_state
              aws_credentials
              if [[ ! -f "$key" ]]; then ssh-keygen -q -t ed25519 -N "" -f "$key"; fi
              pubkey=$(ssh-keygen -y -f "$key")
              address=$(curl -4fsS https://checkip.amazonaws.com)
              vars=$(mktemp "$state/.vars.XXXXXXXX")
              trap 'rm -f "$vars"' EXIT
              jq -n --arg ip "$address" --arg key "$pubkey" --arg type "$type" --arg az "$az" \
                --arg region "''${az%?}" --arg idle "$idle" --arg release "$release" '
                {operator_cidr: ($ip + "/32"), ssh_public_key: $key, instance_type: $type,
                 availability_zone: $az, region: $region, idle_shutdown_minutes: $idle, ami_releases: $release}
                | with_entries(select(.value != ""))
                | if has("idle_shutdown_minutes") then .idle_shutdown_minutes |= tonumber else . end
                | if has("ami_releases") then .ami_releases |= [.] else . end' > "$vars"
              mv "$vars" "$state/terraform.tfvars.json"
              case "$mode" in
                spot) config=${self.packages.${system}.aws-lean-tf-spot} ;;
                ondemand) config=${self.packages.${system}.aws-lean-tf-ondemand} ;;
              esac
              install -m 0600 "$config" "$vars"
              mv "$vars" "$state/config.tf.json"
              tofu_state init -input=false
              tofu_state apply "''${auto_approve[@]}"
              ip=$(public_ip)
              echo "Waiting for the Lean toolchain on $ip"
              for ((attempt=0; attempt<120; attempt++)); do
                if ${sshTransport} -o BatchMode=yes "root@$ip" \
                  'systemctl is-active --quiet n-lean-toolchain.service && mountpoint -q /mnt/ram && lean --version' 2>/dev/null; then
                  exit 0
                fi
                sleep 5
              done
              die "Bootstrap timed out. Inspect lean-aws ssh journalctl -u amazon-init -u n-lean-toolchain"
              ;;
            status)
              if [[ ! -s "$state/terraform.tfstate" ]] || ! iid=$(tofu_state output -raw instance_id 2>/dev/null); then
                echo "No NixOS Lean builder in $state"; exit 0
              fi
              region=$(tofu_state output -raw region)
              aws ec2 describe-instances --region "$region" --instance-ids "$iid" --output table \
                --query 'Reservations[].Instances[].[InstanceId,State.Name,InstanceType,Placement.AvailabilityZone,PublicIpAddress]'
              ;;
            ip) public_ip ;;
            ssh) remote "$@" ;;
            sync)
              repo=$(git rev-parse --show-toplevel)
              [[ -f "$repo/ToN/Kernel.lean" ]] || die "Run sync from the N checkout"
              ip=$(public_ip)
              ${sshTransport} "root@$ip" 'mkdir -p /mnt/ram/work/N && git -C /mnt/ram/work/N init -q'
              rsync -az --delete-delay --delay-updates --exclude=/.git --exclude=.lake --exclude=build \
                --exclude=.DS_Store -e ${sshTransport} "$repo/" "root@$ip:/mnt/ram/work/N/"
              ;;
            build)
              build='cd /mnt/ram/work/N && export XDG_CACHE_HOME=/mnt/ram/cache && nix develop path:. --command lake build'
              for target in "$@"; do printf -v arg ' %q' "$target"; build+="$arg"; done
              remote "$build"
              ;;
            down)
              auto_approve=()
              while (( $# )); do
                case "$1" in
                  --yes|-y) auto_approve=(-auto-approve); shift ;;
                  *) die "Unknown down option $1" ;;
                esac
              done
              lock_state
              aws_credentials
              tofu_state destroy "''${auto_approve[@]}"
              ;;
          esac
        '';
      };
    in
    {
      packages = forAllSystems (system: _: {
        aws-lean-tf-spot = terraform system true;
        aws-lean-tf-ondemand = terraform system false;
      });
      devShells = forAllSystems (system: pkgs: {
        default = pkgs.mkShell {
          packages = [
            (lakeWrapper pkgs)
            (tonWrapper pkgs)
            (leanAws system pkgs)
            pkgs.elan
            pkgs.git
            pkgs.nil
            pkgs.nixfmt
          ];
          ELAN_TOOLCHAIN = leanToolchain;
          shellHook = ''
            ${useGitIgnore pkgs}
            if _n_root=$(${pkgs.git}/bin/git rev-parse --show-toplevel 2>/dev/null) && [[ -f "$_n_root/ToN/Kernel.lean" ]]; then
              export N_REPO_ROOT="$(${pkgs.coreutils}/bin/realpath -m "$_n_root")"
            fi
          '';
        };
      });
    };
}
