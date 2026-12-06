{
  description = "N: Proof of the Mathematical Quasi-Theory of Everything (FTN) in self-hosted nc and zero-axiom Lean 4";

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
        defaultTargets = ["ToN", "Riemann"]
        srcDir = $sourcePath
        buildDir = "build"
        enableArtifactCache = false
        moreLeanArgs = ["-DwarningAsError=true"]

        [[lean_lib]]
        name = "ToN"
        srcDir = "."
        roots = ["ToN"]
        precompileModules = true

        [[lean_lib]]
        name = "Riemann"
        srcDir = "."
        roots = [
          "riemann.grh.TheoremA",
          "riemann.grh.TheoremB",
          "riemann.grh.TheoremC",
          "riemann.grh.Main",
          "riemann.rh.ZetaSystem",
          "riemann.rh.Main",
          "riemann.Main",
        ]
      '';

      gitIgnore = pkgs: pkgs.writeText "n-gitignore" ''
        .agents/*
        !.agents/plugins.json
        .build/
        .lake
        .lake/
        /build/
        /nc/bin/
        /nc/build/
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
          _n_excludes=${gitIgnore pkgs}
          if [[ "$(${pkgs.git}/bin/git -C "$_n_git_root" config --local --get core.excludesFile 2>/dev/null || true)" != "$_n_excludes" ]]; then
            ${pkgs.git}/bin/git -C "$_n_git_root" config --local core.excludesFile "$_n_excludes" 2>/dev/null || true
          fi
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

        # Publish complete files safely across parallel Lake invocations.
        configScratch=$(mktemp "$workspace/.config.$$.XXXXXXXX")
        manifestScratch=$(mktemp "$workspace/.manifest.$$.XXXXXXXX")
        trap 'rm -f "$configScratch" "$manifestScratch"' EXIT
        printf '%s\n' '${lakeManifestJson}' > "$manifestScratch"
        cat > "$configScratch" <<TOML
        ${lakefileToml}TOML
        (
          ${pkgs.flock}/bin/flock -x 9
          if [[ ! -f "$workspace/lake-manifest.json" ]] || ! ${pkgs.diffutils}/bin/cmp -s "$manifestScratch" "$workspace/lake-manifest.json"; then
            mv -f "$manifestScratch" "$workspace/lake-manifest.json"
          fi
          if [[ ! -f "$workspace/lakefile.toml" ]] || ! ${pkgs.diffutils}/bin/cmp -s "$configScratch" "$workspace/lakefile.toml"; then
            mv -f "$configScratch" "$workspace/lakefile.toml"
          fi
        ) 9>"$workspace/.config.lock"
        rm -f "$configScratch" "$manifestScratch"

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
          environment.systemPackages = with pkgs; [
            clang gcc python3 elan git rsync zstd curl jq ripgrep coreutils diffutils
          ];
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
            description = "Power off an idle Lean/FTN builder";
            path = with pkgs; [ coreutils procps systemd ];
            serviceConfig.Type = "oneshot";
            script = '''
              set -eu
              stamp=/run/n-last-active
              now=$(date +%s)
              if [ ! -e "$stamp" ] || pgrep -x 'lean|leanc|lake|TonCli|elan|rsync|nix|nix-build|nc|nc_stage1|clang|gcc|python3' >/dev/null ||
                 pgrep -f 'verify_ftn\.sh' >/dev/null ||
                 pgrep -f '^sshd(-session)?: [^ ]+@' >/dev/null; then
                echo "$now" > "$stamp"
              elif (( now - $(cat "$stamp") >= ''${var.idle_shutdown_minutes} * 60 )); then
                systemctl poweroff
              fi
            ''';
          };
        }
      '';

      terraform = system: arch: spot:
        assert builtins.elem arch [ "x86_64" "arm64" ];
        let
          isArm64 = arch == "arm64";
          defaultInstanceType =
            if isArm64
            then (if spot then "c7g.16xlarge" else "c7g.12xlarge")
            else (if spot then "c7a.24xlarge" else "c7a.12xlarge");
          amiSuffix = if isArm64 then "aarch64-linux" else "x86_64-linux";
          workerTag = if isArm64 then "n-lean-nixos-arm64" else "n-lean-nixos";
        in terranix.lib.terranixConfiguration {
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
            instance_type = { type = "string"; default = defaultInstanceType; };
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
                { name = "name"; values = "\${[for r in var.ami_releases : format(\"nixos/%s.*-${amiSuffix}\", r)]}"; }
                { name = "architecture"; values = [ arch ]; }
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
              tags.Name = workerTag;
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

      verifyFtn = pkgs: pkgs.writeShellApplication {
        name = "verify-ftn";
        runtimeInputs = with pkgs; [ clang python3 elan coreutils diffutils findutils gnugrep gawk gnused git ];
        text = ''
          set -euo pipefail
          export ELAN_TOOLCHAIN="${leanToolchain}"
          export PATH="$HOME/.elan/bin:$PATH"

          if ! elan toolchain list 2>/dev/null | grep -q 'leanprover/lean4:v4\.34\.1'; then
            echo "[verify-ftn] Installing pinned Lean toolchain ${leanToolchain} via elan..."
            elan toolchain install "${leanToolchain}"
          fi

          repoRoot=""
          if gitRoot=$(git rev-parse --show-toplevel 2>/dev/null) && [[ -x "$gitRoot/nc/verify_ftn.sh" ]]; then
            repoRoot="$gitRoot"
          elif [[ -x "$PWD/nc/verify_ftn.sh" ]]; then
            repoRoot="$PWD"
          else
            echo "[verify-ftn] ERROR: run from the N repository checkout containing nc/verify_ftn.sh" >&2
            exit 1
          fi

          exec "$repoRoot/nc/verify_ftn.sh" "$@"
        '';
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
          lean-aws [--arch x86_64|arm64] up [--ondemand] [--yes] [--type TYPE] [--az ZONE] [--idle MINUTES] [--ami-release YY.MM] [--arch x86_64|arm64]
          lean-aws [--arch x86_64|arm64] ip | status | ssh [COMMAND ...] | sync | verify-ftn | verify-ftn-v2 | verify-all | build [TARGET ...] | down [--yes] [--arch x86_64|arm64]
          Run sync from the N checkout (excludes nc/bin and nc/build so AWS NixOS builds nc from scratch).
          verify-ftn runs ./nc/verify_ftn.sh (3-stage bootstrap, nc check, Lean 4 export parity, and 302/302 zero-axiom audit) on /mnt/ram.
          verify-ftn-v2 runs the same checks for FTN v2 with a 398/398 zero-axiom audit.
          verify-all syncs the checkout, runs both audits, and verifies the N1 MCP plugin with Lean enabled.
          build runs Lake in its synced tree on /mnt/ram.
          HELP
          }
          die() { echo "$*" >&2; exit 2; }
          set_arch() {
            case "$1" in
              x86_64|arm64) arch=$1 ;;
              *) die "Unsupported --arch $1 (expected x86_64 or arm64)" ;;
            esac
            if [[ "$arch" == "arm64" ]]; then
              state=$(realpath -m "''${XDG_CACHE_HOME:-$HOME/.cache}/N/tofu/nixos-arm64")
            else
              state=$(realpath -m "''${XDG_CACHE_HOME:-$HOME/.cache}/N/tofu/nixos")
            fi
            ancestor=$state
            while [[ ! -d "$ancestor" ]]; do ancestor=$(dirname "$ancestor"); done
            if git -C "$ancestor" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
              die "OpenTofu needs an XDG cache directory outside the checkout"
            fi
            export TF_DATA_DIR="$state/.terraform" TF_WORKSPACE=default LEAN_AWS_STATE="$state"
          }
          set_arch "''${LEAN_AWS_ARCH:-x86_64}"
          while (( $# )) && [[ "$1" == --arch ]]; do
            (( $# >= 2 )) && [[ -n "$2" && "$2" != --* ]] || die "--arch requires x86_64 or arm64"
            set_arch "$2"
            shift 2
          done
          command=''${1:-help}
          shift || true
          while (( $# )) && [[ "$1" == --arch ]]; do
            (( $# >= 2 )) && [[ -n "$2" && "$2" != --* ]] || die "--arch requires x86_64 or arm64"
            set_arch "$2"
            shift 2
          done
          case "$command" in
            help|-h|--help) usage; exit 0 ;;
            up|build|verify-ftn|verify-ftn-v2|verify-all|ssh|down|sync|ip|status) ;;
            *) usage >&2; exit 2 ;;
          esac
          if [[ "$command" != "ssh" && "$command" != "up" && "$command" != "down" ]]; then
            filtered_args=()
            while (( $# )); do
              if [[ "$1" == --arch ]]; then
                (( $# >= 2 )) && [[ -n "$2" && "$2" != --* ]] || die "--arch requires x86_64 or arm64"
                set_arch "$2"
                shift 2
              else
                filtered_args+=("$1")
                shift
              fi
            done
            set -- "''${filtered_args[@]}"
            case "$command" in
              sync|ip|status|verify-ftn|verify-ftn-v2|verify-all)
                (( $# == 0 )) || die "Unexpected arguments to $command" ;;
            esac
          fi

          tofu_state() { tofu -chdir="$state" "$@"; }
          key="$HOME/.ssh/n-aws-lean"
          export LEAN_AWS_KEY="$key"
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
          sync_repo() {
            local repo ip
            repo=$(git rev-parse --show-toplevel)
            [[ -f "$repo/nc/ftn/FTN.n" || -f "$repo/ToN/Kernel.lean" ]] || die "Run sync from the N checkout"
            ip=$(public_ip)
            ${sshTransport} "root@$ip" 'mkdir -p /mnt/ram/work/N && git -C /mnt/ram/work/N init -q'
            rsync -az --delete-delay --delay-updates --exclude=/.git --exclude=/.lake --exclude=/build \
              --exclude=/nc/bin --exclude=/nc/build --exclude=.DS_Store \
              -e ${sshTransport} "$repo/" "root@$ip:/mnt/ram/work/N/"
          }
          remote_verify() {
            remote "mountpoint -q /mnt/ram && cd /mnt/ram/work/N &&
              export PATH=\"/root/.elan/bin:\$PATH\" ELAN_TOOLCHAIN=${leanToolchain} TMPDIR=/mnt/ram/work &&
              $1"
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
                  --type|--az|--idle|--ami-release|--arch)
                    (( $# >= 2 )) && [[ -n "$2" && "$2" != --* ]] || die "$1 requires a value" ;;
                  *) die "Unknown up option $1" ;;
                esac
                case "$1" in
                  --type) type=$2 ;;
                  --az) az=$2 ;;
                  --idle) [[ "$2" =~ ^[1-9][0-9]*$ ]] || die "Idle minutes must be positive"; idle=$2 ;;
                  --ami-release) [[ "$2" =~ ^[0-9]{2}\.[0-9]{2}$ ]] || die "Use a YY.MM release"; release=$2 ;;
                  --arch) set_arch "$2" ;;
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
              case "$arch:$mode" in
                x86_64:spot) config=${self.packages.${system}.aws-lean-tf-spot} ;;
                x86_64:ondemand) config=${self.packages.${system}.aws-lean-tf-ondemand} ;;
                arm64:spot) config=${self.packages.${system}.aws-lean-tf-arm64-spot} ;;
                arm64:ondemand) config=${self.packages.${system}.aws-lean-tf-arm64-ondemand} ;;
              esac
              install -m 0600 "$config" "$vars"
              mv "$vars" "$state/config.tf.json"
              tofu_state init -input=false
              tofu_state apply "''${auto_approve[@]}"
              ip=$(public_ip)
              echo "Waiting for the Lean toolchain on $ip ($arch)"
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
            sync) sync_repo ;;
            verify-ftn) remote_verify './nc/verify_ftn.sh' ;;
            verify-ftn-v2) remote_verify './nc/verify_ftn.sh --v2' ;;
            verify-all)
              remote 'mountpoint -q /mnt/ram'
              sync_repo
              remote_verify './nc/verify_ftn.sh && ./nc/verify_ftn.sh --v2 &&
                N1_VERIFY_LEAN=1 bash plugins/n1/test/verify-n1-mcp.sh'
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
                  --arch)
                    (( $# >= 2 )) && [[ -n "$2" && "$2" != --* ]] || die "$1 requires a value"
                    set_arch "$2"
                    shift 2
                    ;;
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

      ncSrc = pkgs: pkgs.lib.fileset.toSource {
        root = ./.;
        fileset = ./nc;
      };

      ncCompiler = pkgs: let
        nativeArm64 = pkgs.stdenv.hostPlatform.system == "aarch64-darwin";
        stdenv = if nativeArm64 then pkgs.stdenvNoCC else pkgs.stdenv;
      in stdenv.mkDerivation {
        name = "nc";
        src = pkgs.lib.fileset.toSource {
          root = ./.;
          fileset = pkgs.lib.fileset.unions ([ ./nc/bootstrap.sh ./nc/src ]
            ++ (if nativeArm64 then [ ./nc/seed/nc-arm64.gz ] else [ ./nc/stage0_boot.py ./nc/runtime ]));
        };
        nativeBuildInputs = with pkgs; [ coreutils ] ++ (if nativeArm64 then [ gzip ] else [ python3 diffutils ]);
        dontConfigure = true;
        dontStrip = nativeArm64;
        buildPhase = ''
          runHook preBuild
          bash ./nc/bootstrap.sh
          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          install -Dm755 nc/bin/nc "$out/bin/nc"
          runHook postInstall
        '';
      };

      peerReviewPaper = pkgs: pkgs.writeShellApplication {
        name = "peer-review-paper";
        runtimeInputs = with pkgs; [ elan tectonic ];
        text = ''
          export ELAN_TOOLCHAIN="${leanToolchain}"
          exec ${ncCompiler pkgs}/bin/nc peer-review-paper "$@"
        '';
      };

      ncFtnCheck = pkgs: { name, spec, artifact, proved, probes }:
        pkgs.runCommand name {
          src = ncSrc pkgs;
          nativeBuildInputs = with pkgs; [ (ncCompiler pkgs) coreutils diffutils gnugrep gawk ];
        } ''
          cd "$src"
          nc check ${spec} > "$TMPDIR/nc-check.log"
          grep -Fx 'KERNEL SUMMARY: ${toString proved} proved, ${toString probes} CAD tear/saddle/Lob probes verified, 0 unexpected failures.' \
            "$TMPDIR/nc-check.log"

          lean_out="$TMPDIR/FTN.lean"
          nc export-lean ${spec} -o "$lean_out"
          cmp "$lean_out" ${artifact}
          test "$(head -n 1 "$lean_out")" = prelude
          if grep -nE '^[[:space:]]*((private|protected)[[:space:]]+)?(import|axiom)([[:space:]]|$)|(^|[^[:alnum:]_])(sorry|sorryAx)([^[:alnum:]_]|$)' "$lean_out"; then
            echo "ERROR: forbidden import, axiom, or sorry in ${artifact}" >&2
            exit 1
          fi
          test "$(grep -c '^-- \[PROVED |' "$lean_out")" -eq ${toString proved}
          grep -qE '^(def|theorem) ftn_theorem[[:space:]]*:' "$lean_out"
          grep -qE '^(def|theorem) ftn_ceiling_theorem[[:space:]]*:' "$lean_out"
          # Each UTF-8 code point contributes one byte after dropping continuation bytes.
          LC_ALL=C awk '
            { gsub(/[\200-\277]/, ""); if (length > width) width = length }
            END {
              if (width > 160) {
                printf "ERROR: Lean max line width %d exceeds 160\n", width > "/dev/stderr"
                exit 1
              }
              printf "Lean max line width %d <= 160\n", width
            }
          ' "$lean_out"
          touch "$out"
        '';

      nPluginSrc = pkgs: pkgs.lib.fileset.toSource {
        root = ./.;
        fileset = pkgs.lib.fileset.unions [ ./nc ./plugins ];
      };

      n1McpPkg = pkgs: pkgs.stdenv.mkDerivation {
        pname = "n1-mcp";
        version = "1.0.0";
        src = nPluginSrc pkgs;
        nativeBuildInputs = with pkgs; [ python3 coreutils diffutils gzip ];
        dontConfigure = true;
        dontStrip = true;
        buildPhase = ''
          runHook preBuild
          sh plugins/n1/bin/launch-n1-mcp --build-only
          if [[ $(uname -sm) == 'Darwin arm64' ]]; then
            nc/bin/nc-arm64 compile-arm64 plugins/n1/server/n1_json.n \
              plugins/n1/hooks/enforce_n1_mcp.n -o nc/bin/enforce-n1-mcp
          else
            nc/bin/nc compile plugins/n1/server/n1_json.n \
              plugins/n1/hooks/enforce_n1_mcp.n -o nc/build/n1-hook.c --rt n_rt.h
            "$CC" -std=c17 -D_POSIX_C_SOURCE=200809L -O2 -I nc/runtime \
              nc/build/n1-hook.c -o nc/bin/enforce-n1-mcp -lm
          fi
          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          mkdir -p "$out/libexec/nc" "$out/share/n1-plugin" "$out/bin"
          if [[ $(uname -sm) == 'Darwin arm64' ]]; then
            install -m755 nc/bin/nc-arm64 "$out/libexec/nc/nc-arm64"
          else
            install -m755 nc/bin/nc "$out/libexec/nc/nc"
          fi
          install -m755 nc/bin/n1-mcp "$out/bin/n1-mcp"
          cp -r plugins/n1/* "$out/share/n1-plugin/"
          install -m755 nc/bin/enforce-n1-mcp "$out/share/n1-plugin/hooks/enforce-n1-mcp"
          ln -sf ../../../bin/n1-mcp "$out/share/n1-plugin/bin/launch-n1-mcp"
          runHook postInstall
        '';
      };
    in
    {
      packages = forAllSystems (system: pkgs: {
        default = n1McpPkg pkgs;
        n1-mcp = n1McpPkg pkgs;
        aws-lean-tf-spot = terraform system "x86_64" true;
        aws-lean-tf-ondemand = terraform system "x86_64" false;
        aws-lean-tf-arm64-spot = terraform system "arm64" true;
        aws-lean-tf-arm64-ondemand = terraform system "arm64" false;
      });
      apps = forAllSystems (system: pkgs: {
        default = {
          type = "app";
          program = "${n1McpPkg pkgs}/bin/n1-mcp";
        };
        n1-mcp = {
          type = "app";
          program = "${n1McpPkg pkgs}/bin/n1-mcp";
        };
        verify-ftn = {
          type = "app";
          program = "${verifyFtn pkgs}/bin/verify-ftn";
        };
        lean-aws = {
          type = "app";
          program = "${leanAws system pkgs}/bin/lean-aws";
        };
        peer-review-paper = {
          type = "app";
          program = "${peerReviewPaper pkgs}/bin/peer-review-paper";
        };
      });
      checks = forAllSystems (system: pkgs: {
        nc-ftn-check = ncFtnCheck pkgs {
          name = "check-nc-ftn";
          spec = "nc/ftn/FTN.n";
          artifact = "nc/lean_out/FTN.lean";
          proved = 302;
          probes = 30;
        };
        nc-ftn-v2-check = ncFtnCheck pkgs {
          name = "check-nc-ftn-v2";
          spec = "nc/nt/FTN_v2_4Pillar.n";
          artifact = "nc/lean_out/FTN_v2_4Pillar.lean";
          proved = 398;
          probes = 38;
        };
        n1-mcp-check = pkgs.stdenv.mkDerivation {
          name = "check-n1-mcp";
          src = nPluginSrc pkgs;
          nativeBuildInputs = with pkgs; [ python3 coreutils diffutils git ];
          dontConfigure = true;
          doCheck = true;
          checkPhase = ''
            runHook preCheck
            export HOME="$TMPDIR"
            if [[ $(uname -sm) == 'Darwin arm64' ]]; then
              install -Dm755 "${n1McpPkg pkgs}/libexec/nc/nc-arm64" nc/bin/nc-arm64
            else
              install -Dm755 "${n1McpPkg pkgs}/libexec/nc/nc" nc/bin/nc
            fi
            install -Dm755 "${n1McpPkg pkgs}/bin/n1-mcp" nc/bin/n1-mcp
            install -Dm755 "${n1McpPkg pkgs}/share/n1-plugin/hooks/enforce-n1-mcp" nc/bin/enforce-n1-mcp
            sh plugins/n1/test/verify-n1-mcp.sh "$PWD/nc/bin/n1-mcp"
            runHook postCheck
          '';
          installPhase = ''
            touch "$out"
          '';
        };
        scripts-syntax = pkgs.runCommand "check-scripts-syntax" {
          nativeBuildInputs = [ pkgs.bash pkgs.gnugrep ];
          src = ncSrc pkgs;
        } ''
          bash -n "$src/nc/bootstrap.sh"
          bash -n "$src/nc/verify_ftn.sh"
          bash -n ${lakeWrapper pkgs}/bin/lake
          bash -n ${leanAws system pkgs}/bin/lean-aws
          bash -n ${verifyFtn pkgs}/bin/verify-ftn
          grep -q 'leanprover/lean4:v4.34.1' ${lakeWrapper pkgs}/bin/lake
          grep -q 'verify-ftn' ${leanAws system pkgs}/bin/lean-aws
          grep -q -- '--exclude=/nc/bin' ${leanAws system pkgs}/bin/lean-aws
          grep -q -- '--exclude=/nc/build' ${leanAws system pkgs}/bin/lean-aws
          grep -q 'leanprover/lean4:v4.34.1' ${verifyFtn pkgs}/bin/verify-ftn
          touch "$out"
        '';
        terranix-spot = pkgs.runCommand "check-terranix-spot" {
          nativeBuildInputs = [ pkgs.jq ];
        } ''
          jq -e '
            .resource.aws_instance.worker.instance_market_options.market_type == "spot"
            and (.data.aws_ami.nixos.filter | any(.name == "architecture" and .values == ["x86_64"]))
            and (.data.aws_ami.nixos.filter | any(.name == "name" and (.values | contains("x86_64-linux"))))
            and (.resource.aws_instance.worker.user_data | contains("clang"))
            and (.resource.aws_instance.worker.user_data | contains("python3"))
            and (.resource.aws_instance.worker.user_data | contains("${leanToolchain}"))
            and (.resource.aws_instance.worker.user_data | contains("${nixpkgs.rev}"))
          ' ${self.packages.${system}.aws-lean-tf-spot} > /dev/null
          touch "$out"
        '';
        terranix-ondemand = pkgs.runCommand "check-terranix-ondemand" {
          nativeBuildInputs = [ pkgs.jq ];
        } ''
          jq -e '
            .resource.aws_instance.worker.instance_initiated_shutdown_behavior == "terminate"
            and (.data.aws_ami.nixos.filter | any(.name == "architecture" and .values == ["x86_64"]))
            and (.data.aws_ami.nixos.filter | any(.name == "name" and (.values | contains("x86_64-linux"))))
            and (.resource.aws_instance.worker.user_data | contains("clang"))
            and (.resource.aws_instance.worker.user_data | contains("python3"))
            and (.resource.aws_instance.worker.user_data | contains("${leanToolchain}"))
            and (.resource.aws_instance.worker.user_data | contains("${nixpkgs.rev}"))
          ' ${self.packages.${system}.aws-lean-tf-ondemand} > /dev/null
          touch "$out"
        '';
        terranix-arm64-spot = pkgs.runCommand "check-terranix-arm64-spot" {
          nativeBuildInputs = [ pkgs.jq ];
        } ''
          jq -e '
            .resource.aws_instance.worker.instance_market_options.market_type == "spot"
            and (.data.aws_ami.nixos.filter | any(.name == "architecture" and .values == ["arm64"]))
            and (.data.aws_ami.nixos.filter | any(.name == "name" and (.values | contains("aarch64-linux"))))
            and (.resource.aws_instance.worker.user_data | contains("clang"))
            and (.resource.aws_instance.worker.user_data | contains("python3"))
            and (.resource.aws_instance.worker.user_data | contains("${leanToolchain}"))
            and (.resource.aws_instance.worker.user_data | contains("${nixpkgs.rev}"))
          ' ${self.packages.${system}.aws-lean-tf-arm64-spot} > /dev/null
          touch "$out"
        '';
        terranix-arm64-ondemand = pkgs.runCommand "check-terranix-arm64-ondemand" {
          nativeBuildInputs = [ pkgs.jq ];
        } ''
          jq -e '
            .resource.aws_instance.worker.instance_initiated_shutdown_behavior == "terminate"
            and (.data.aws_ami.nixos.filter | any(.name == "architecture" and .values == ["arm64"]))
            and (.data.aws_ami.nixos.filter | any(.name == "name" and (.values | contains("aarch64-linux"))))
            and (.resource.aws_instance.worker.user_data | contains("clang"))
            and (.resource.aws_instance.worker.user_data | contains("python3"))
            and (.resource.aws_instance.worker.user_data | contains("${leanToolchain}"))
            and (.resource.aws_instance.worker.user_data | contains("${nixpkgs.rev}"))
          ' ${self.packages.${system}.aws-lean-tf-arm64-ondemand} > /dev/null
          touch "$out"
        '';
      });
      devShells = forAllSystems (system: pkgs: {
        default = pkgs.mkShell {
          packages = [
            (n1McpPkg pkgs)
            (lakeWrapper pkgs)
            (leanAws system pkgs)
            pkgs.clang
            pkgs.python3
            pkgs.elan
            pkgs.tectonic
            pkgs.git
            pkgs.nil
            pkgs.nixfmt
          ];
          ELAN_TOOLCHAIN = leanToolchain;
          shellHook = ''
            ${useGitIgnore pkgs}
            if _n_root=$(${pkgs.git}/bin/git rev-parse --show-toplevel 2>/dev/null) && [[ -f "$_n_root/nc/ftn/FTN.n" || -f "$_n_root/ToN/Kernel.lean" ]]; then
              export N_REPO_ROOT="$(${pkgs.coreutils}/bin/realpath -m "$_n_root")"
            fi
          '';
        };
      });
    };
}
