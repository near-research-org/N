{
  description = "Develop and build N in Linux containers on Apple Silicon";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
  inputs.axiomAudit = {
    url = "github:leanprover-community/axiom-audit";
    flake = false;
  };

  outputs = { self, nixpkgs, axiomAudit, ... }:
    let
      host = "aarch64-darwin";
      pkgs = nixpkgs.legacyPackages.${host};
      toolchain = pkgs.callPackage ./Nix/Lean.nix { auditSource = axiomAudit; };
      container = pkgs.callPackage ./Nix/Docker.nix {
        linux = nixpkgs.legacyPackages.aarch64-linux;
        revision = self.rev or self.dirtyRev or "unknown";
        inherit (toolchain) lean prepareLake;
      };
    in
    {
      packages.${host} = {
        inherit (container) image;
        default = container.image;
        docker = container.run;
        verify = container.run;
      };
      devShells.${host}.default = pkgs.mkShellNoCC {
        packages = [ container.run pkgs.git ];
      };
    };
}
