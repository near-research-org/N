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
      # Stock Bend, pinned to the release N's CLOUD.md is checked against.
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
      terraform = system: spot: terranix.lib.terranixConfiguration {
        inherit system;
        modules = [ (cosmology { workerModule = ./legacy/N/src/cloud/nix/worker.nix; inherit spot; }) ];
      };
      cosmology = (
        # Cosmology checker runs: N's worker machine, tagged for the checker, running the
        # checker's job in the cosmology job shell. spot = true asks for a one-time
        # Spot machine (separate quota from N's On-Demand builds).
        { spot ? false, workerModule }:
        { lib, ... }:
        let
          base = import workerModule {};
          original = base.resource.aws_instance.worker.user_data;
          old = ''nix develop "path:$PWD/src/nix" --command bash src/cloud/job.sh'';
          replacement = ''nix develop "path:$PWD#cosmology-job" --command bash physics/scorer/cosmology/cloud/job.sh'';
          parts = lib.splitString old original;
          owner = { Project = "N"; Run = "\${var.run_id}"; SourceSHA256 = "\${var.source_sha256}"; Checker = "cosmology"; };
          tagKinds = [ "aws_iam_instance_profile" "aws_iam_role" "aws_instance" "aws_internet_gateway" "aws_route_table" "aws_security_group" "aws_subnet" "aws_vpc" ];
          tagged = builtins.mapAttrs (kind: items:
            if builtins.elem kind tagKinds then builtins.mapAttrs (_: item: item // { tags = (item.tags or {}) // owner; }) items
            else items) base.resource;
          worker = tagged.aws_instance.worker // {
            user_data = builtins.replaceStrings [ old ] [ replacement ] original;
          };
          spotWorker = (builtins.removeAttrs worker [ "instance_initiated_shutdown_behavior" ]) // {
            instance_market_options = {
              market_type = "spot";
              spot_options = {
                instance_interruption_behavior = "terminate";
                spot_instance_type = "one-time";
                max_price = "0.1785";
              };
            };
          };
        in
        assert builtins.length parts == 2;
        base // {
          resource = tagged // {
            aws_instance = tagged.aws_instance // { worker = if spot then spotWorker else worker; };
          };
        }
      );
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

      python = pkgs: pkgs.python3.withPackages (ps: [ ps.sympy ]);
      # These modules use native objects; use their canonical Lean checks, not the N1 parser.
      leanCheck = pkgs: suite: {
        type = "app";
        program = "${pkgs.writeShellScriptBin "n-check-${suite}" ''
          export PATH=${nixpkgs.lib.makeBinPath [ pkgs.elan pkgs.git ]}:$PATH
          root=$(git rev-parse --show-toplevel) || exit 1
          cd "$root"
          exec ${python pkgs}/bin/python3 check.py --only ${suite} "$@"
        ''}/bin/n-check-${suite}";
      };
    in
    {
      lib = { inherit mkWorkerImage; };
      checks = forAllSystems (_: pkgs: nixpkgs.lib.mapAttrs (n1Check pkgs) n1Modules);
      apps = forAllSystems (_: pkgs: {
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
            pkgs.git
            pkgs.nil
            pkgs.nixfmt
          ];
          # Native N builds link -lsqlite3 -lz (src/bin/n-build).
          buildInputs = [ pkgs.sqlite pkgs.zlib ];
          shellHook = ''
            export FTN_BEND=${self.packages.${system}.bend}/bin/bend
            export BEND_NO_TELEMETRY=1
          '';
        };
        cosmology = pkgs.mkShell {
          packages = [ (cosmologyPython pkgs) ];
        };
        economics = pkgs.mkShell {
          packages = [ (pkgs.python3.withPackages (ps: [ ps.sympy ps.mpmath ])) ];
        };
      } // nixpkgs.lib.optionalAttrs (builtins.elem system cloudSystems) (
        { cosmology-deploy = import ./legacy/N/src/cloud/nix/deploy.nix { pkgs = cloudPkgs system; }; }
        // nixpkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
          cosmology-job = cosmologyJob { pkgs = cloudPkgs system; };
        }
      ));
    };
}
