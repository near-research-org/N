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
        defaultTargets = ["Kernel", "FTN"]

        [[require]]
        name = "mathlib"
        git = "https://github.com/leanprover-community/mathlib4.git"
        rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"

        [[lean_lib]]
        name = "Kernel"
        srcDir = "ToN/kernel"

        [[lean_lib]]
        name = "FTN"
        srcDir = "ToN/kernel"
      '';

      lakeManifestJson = builtins.toJSON {
        version = "1.2.0";
        packagesDir = ".lake/packages";
        name = "N";
        lakeDir = ".lake";
        fixedToolchain = false;
        packages = [
          {
            url = "https://github.com/leanprover-community/mathlib4.git";
            type = "git";
            subDir = null;
            scope = "";
            rev = "d13f23b723b8a846827a245b89c10fc7d3f11612";
            name = "mathlib";
            manifestFile = "lake-manifest.json";
            inputRev = "d13f23b723b8a846827a245b89c10fc7d3f11612";
            inherited = false;
            configFile = "lakefile.lean";
          }
          {
            url = "https://github.com/leanprover-community/plausible";
            type = "git";
            subDir = null;
            scope = "leanprover-community";
            rev = "118aa17ee84656b8bd727fef7c458ee8c833385c";
            name = "plausible";
            manifestFile = "lake-manifest.json";
            inputRev = "main";
            inherited = true;
            configFile = "lakefile.toml";
          }
          {
            url = "https://github.com/leanprover-community/LeanSearchClient";
            type = "git";
            subDir = null;
            scope = "leanprover-community";
            rev = "ddf04cf3949fa556442341e87d47f9f6e6074707";
            name = "LeanSearchClient";
            manifestFile = "lake-manifest.json";
            inputRev = "main";
            inherited = true;
            configFile = "lakefile.toml";
          }
          {
            url = "https://github.com/leanprover-community/import-graph";
            type = "git";
            subDir = null;
            scope = "leanprover-community";
            rev = "e928b72544873815af278d38681b31c0293588e3";
            name = "importGraph";
            manifestFile = "lake-manifest.json";
            inputRev = "main";
            inherited = true;
            configFile = "lakefile.toml";
          }
          {
            url = "https://github.com/leanprover-community/ProofWidgets4";
            type = "git";
            subDir = null;
            scope = "leanprover-community";
            rev = "106ff4fafc74ef4ac99d81dbf3ab399118f497a5";
            name = "proofwidgets";
            manifestFile = "lake-manifest.json";
            inputRev = "main";
            inherited = true;
            configFile = "lakefile.lean";
          }
          {
            url = "https://github.com/leanprover-community/aesop";
            type = "git";
            subDir = null;
            scope = "leanprover-community";
            rev = "355695d523e41d0554926416cba2a2b3544fbbc9";
            name = "aesop";
            manifestFile = "lake-manifest.json";
            inputRev = "master";
            inherited = true;
            configFile = "lakefile.toml";
          }
          {
            url = "https://github.com/leanprover-community/quote4";
            type = "git";
            subDir = null;
            scope = "leanprover-community";
            rev = "6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259";
            name = "Qq";
            manifestFile = "lake-manifest.json";
            inputRev = "master";
            inherited = true;
            configFile = "lakefile.toml";
          }
          {
            url = "https://github.com/leanprover-community/batteries";
            type = "git";
            subDir = null;
            scope = "leanprover-community";
            rev = "f2effa3d803fda822b1f97b806c47cf2adfbcbc2";
            name = "batteries";
            manifestFile = "lake-manifest.json";
            inputRev = "main";
            inherited = true;
            configFile = "lakefile.toml";
          }
          {
            url = "https://github.com/leanprover/lean4-cli";
            type = "git";
            subDir = null;
            scope = "leanprover";
            rev = "e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204";
            name = "Cli";
            manifestFile = "lake-manifest.json";
            inputRev = "v4.34.0";
            inherited = true;
            configFile = "lakefile.toml";
          }
        ];
      };

      leanConfig = pkgs: {
        toolchain = pkgs.writeText "lean-toolchain" "${leanToolchain}\n";
        lakefile = pkgs.writeText "lakefile.toml" lakefileToml;
        manifest = pkgs.writeText "lake-manifest.json" "${lakeManifestJson}\n";
      };

      lakeWrapper = pkgs:
        let cfg = leanConfig pkgs; in
        pkgs.writeShellScriptBin "lake" ''
          export ELAN_TOOLCHAIN=${leanToolchain}
          exec ${pkgs.elan}/bin/lake -f ${cfg.lakefile} "$@"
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
          LAKE_CONFIG = (leanConfig pkgs).lakefile;
          LAKE_MANIFEST = (leanConfig pkgs).manifest;
        };
      });
    };
}
