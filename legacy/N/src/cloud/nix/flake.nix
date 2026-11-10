{
  description = "N's AWS machines: the disposable worker stack, the durable storage stack, and the tools to deploy them";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/9d3b8db48266c17be0b5f9c6360c3ecfbac3d1f5";
    terranix.url = "github:terranix/terranix/b6c05a45b2435cb3471d6f135ddb0b3c2934cc45";
    terranix.inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs = { self, nixpkgs, terranix }:
    let
      systems = [ "aarch64-darwin" "x86_64-linux" "aarch64-linux" ];
      eachSystem = f: nixpkgs.lib.genAttrs systems (system: f (import nixpkgs { inherit system; }));
      terraform = pkgs: module: terranix.lib.terranixConfiguration {
        system = pkgs.stdenv.hostPlatform.system;
        modules = [ module ];
      };
    in {
      devShells = eachSystem (pkgs: { default = import ./deploy.nix { inherit pkgs; }; });
      packages = eachSystem (pkgs: {
        infra-json = terraform pkgs ./worker.nix;
        infra-storage-json = terraform pkgs ./storage.nix;
        default = terraform pkgs ./worker.nix;
      });
    };
}
