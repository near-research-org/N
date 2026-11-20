{
  description = "Pinned NixOS EC2 worker image for N";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/@NIXPKGS_REV@";

  outputs =
    { nixpkgs, ... }:
    let
      worker = builtins.fromJSON (builtins.readFile ./worker.json);
      pkgs = import nixpkgs { inherit (worker) system; };
      tools = pkgs.callPackage ./worker-tools.nix { };
      codex = pkgs.callPackage ./worker-codex.nix { };
      bridge = pkgs.callPackage ./worker-hypertui-codex.nix { };
      configuration = nixpkgs.lib.nixosSystem {
        specialArgs = { inherit worker tools codex bridge; };
        modules = [
          "${nixpkgs}/nixos/maintainers/scripts/ec2/amazon-image.nix"
          ./worker.nix
        ];
      };
    in
    {
      nixosConfigurations.worker = configuration;
      packages.${worker.system} = {
        image = configuration.config.system.build.amazonImage;
        inherit tools codex bridge;
        default = configuration.config.system.build.amazonImage;
      };
    };
}
