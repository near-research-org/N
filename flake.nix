{
  description = "N: Lean 4 formal theories";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = { self, nixpkgs, ... }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" "x86_64-darwin" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems
        (system: f system nixpkgs.legacyPackages.${system});

      leanToolchain = "leanprover/lean4:v4.34.1";

      lakefileToml = ''
        name = "N"
        version = "0.1.0"
        defaultTargets = ["Kernel", "FTN", "RH", "ERH", "GrandRH"]
        srcDir = $sourcePath
        buildDir = "build"
        enableArtifactCache = false

        [[lean_lib]]
        name = "Kernel"
        srcDir = "ToN/kernel"
        roots = ["Kernel", "Kernel.Ledger", "Kernel.Ledger.Powers", "Kernel.ICNet", "ProverDemo", "TonOpt"]

        [[lean_lib]]
        name = "FTN"
        srcDir = "ToN/kernel"

        [[lean_lib]]
        name = "RH"
        srcDir = "math/rh"
        roots = ["grh.Scales", "grh.RealComplex", "grh.Arithmetic", "grh.LFunctions", "grh.Landau", "grh.Endgame",
                 "grh.CongruenceFrame", "grh.CongruenceAttack", "grh.GridCoefficients", "grh.TestedDenominators", "grh.DyadicLines", "grh.DyadicPlanes",
                 "grh.BernoulliTwists", "grh.QuadraticBernoulli", "grh.AdelicTwists", "grh.Heights", "grh.AlgebraicHeight", "grh.Data", "grh.ThickPlaces",
                 "grh.JetDivisibility", "grh.JetDegrees", "grh.ValuedJets", "grh.FrameJets", "grh.WeylCoordinates", "grh.NullFrames", "grh.RamifiedFrames",
                 "grh.FrameFrobenius", "grh.MixedCost", "grh.MixedDet", "grh.MixedFrames", "grh.NullConeJets"]

        [[lean_lib]]
        name = "ERH"
        srcDir = "math/rh"
        roots = ["erh.ERHCore", "erh.CMFixedField", "erh.ClearingOperator",
                 "erh.NonCMFrontier", "erh.DihedralEuler", "erh.CubicPrimes", "erh.PureCubicField",
                 "erh.EisensteinRay", "erh.EisensteinIdeals", "erh.EisensteinPrimes",
                 "erh.JacobiResidues", "erh.CubicCharacters", "erh.CubicJacobi", "erh.CubicEuler",
                 "erh.CubicIntegers", "erh.CubicPrimeIdeals", "erh.EulerConvergence", "erh.RationalEuler"]

        [[lean_lib]]
        name = "GrandRH"
        srcDir = "math/rh"
        roots = ["grand.BrandtLedger", "grand.SplitBrandt", "grand.BrandtGenerators", "grand.BrandtTree"]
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

        exec ${pkgs.elan}/bin/lake --dir "$workspace" "$@"
      '';
    in
    {
      devShells = forAllSystems (_: pkgs: {
        default = pkgs.mkShell {
          packages = [
            (lakeWrapper pkgs)
            pkgs.elan
            pkgs.git
            pkgs.nil
            pkgs.nixfmt
          ];
          ELAN_TOOLCHAIN = leanToolchain;
        };
      });
    };
}
