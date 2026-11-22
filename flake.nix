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
      cosmologyJob = (
        # The Linux shell the cosmology job runs in on the AWS machine:
        # pinned Python plus the libraries Linux scientific wheels need.
        { pkgs }:
        pkgs.mkShell {
          packages = with pkgs; [ awscli2 opentofu git jq python312 uv curl zstd gnutar gzip ];
          LD_LIBRARY_PATH = pkgs.lib.makeLibraryPath [ pkgs.glibc pkgs.stdenv.cc.cc.lib pkgs.gfortran.cc.lib pkgs.zlib ];
          UV_PYTHON = "${pkgs.python312}/bin/python3.12";
          UV_PYTHON_DOWNLOADS = "never";
        }
      );

      # Used by the portable worker-image bundle without evaluating this flake's other outputs.
      mkWorkerImage = workerNixpkgs: bundle:
        let
          worker = builtins.fromJSON (builtins.readFile (bundle + "/worker.json"));
          pkgs = import workerNixpkgs { inherit (worker) system; };
          tools = pkgs.callPackage (bundle + "/worker-tools.nix") { };
          codex = pkgs.callPackage (bundle + "/worker-codex.nix") { };
          bridge = pkgs.callPackage (bundle + "/worker-hypertui-codex.nix") { };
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
                  imports = [ (bundle + "/codex-harness.nix") ];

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
