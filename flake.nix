{
  description = "N: canonical notation, Bend 2 frontend and Lean checks";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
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
    in
    {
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
      });

      devShells = forAllSystems (system: pkgs: {
        default = pkgs.mkShell {
          packages = [
            self.packages.${system}.bend
            pkgs.clang
            (pkgs.python3.withPackages (ps: [ ps.sympy ]))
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
      });
    };
}
