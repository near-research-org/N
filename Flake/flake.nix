{
  description = "Develop and build N in Linux containers on Apple Silicon and Linux";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
  inputs.axiomAudit = {
    url = "github:leanprover-community/axiom-audit";
    flake = false;
  };

  outputs = { self, nixpkgs, axiomAudit, ... }:
    let
      forHosts = nixpkgs.lib.genAttrs [ "aarch64-darwin" "aarch64-linux" "x86_64-linux" ];
      containers = forHosts (host:
        let
          pkgs = nixpkgs.legacyPackages.${host};
          linux = nixpkgs.legacyPackages.${pkgs.stdenv.hostPlatform.parsed.cpu.name + "-linux"};
          toolchain = pkgs.callPackage ./Nix/Lean.nix { auditSource = axiomAudit; };
        in pkgs.callPackage ./Nix/Docker.nix {
          inherit linux;
          revision = self.rev or self.dirtyRev or "unknown";
          inherit (toolchain) lean prepareLake;
        });
    in
    {
      packages = forHosts (host: {
        inherit (containers.${host}) image verify;
        default = containers.${host}.image;
        docker = containers.${host}.run;
      });
      devShells = forHosts (host:
        let pkgs = nixpkgs.legacyPackages.${host};
        in {
          default = pkgs.mkShellNoCC {
            packages = [ containers.${host}.run pkgs.git ];
          };
        });
    };
}
