{
  description = "Cosmology checker runs: the checker's machine, layered on N's worker, and the shell its job runs in";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/9d3b8db48266c17be0b5f9c6360c3ecfbac3d1f5";
    terranix.url = "github:terranix/terranix/b6c05a45b2435cb3471d6f135ddb0b3c2934cc45";
    terranix.inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs = { self, nixpkgs, terranix }:
    let
      systems = [ "aarch64-darwin" "x86_64-linux" "aarch64-linux" ];
      eachSystem = f: nixpkgs.lib.genAttrs systems (system: f (import nixpkgs { inherit system; }));
      cosmology = import ./cosmology.nix;
      terraform = pkgs: module: terranix.lib.terranixConfiguration {
        system = pkgs.stdenv.hostPlatform.system;
        modules = [ module ];
      };
      # N's worker and deploy tools, read from this checkout. Outputs that use them
      # need the whole repository: use ./physics/scorer/cosmology/cloud/nix, not path:.
      # The AWS machine only enters the job shell, which needs nothing outside this folder.
      workerModule = ../../../../../legacy/N/src/cloud/nix/worker.nix;
    in {
      devShells = eachSystem (pkgs: {
        default = import ../../../../../legacy/N/src/cloud/nix/deploy.nix { inherit pkgs; };
      } // pkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
        job = import ./job.nix { inherit pkgs; };
      });
      packages = eachSystem (pkgs: {
        cosmology-json = terraform pkgs (cosmology { inherit workerModule; });
        cosmology-spot-json = terraform pkgs (cosmology { inherit workerModule; spot = true; });
        default = terraform pkgs (cosmology { inherit workerModule; });
      });
    };
}
