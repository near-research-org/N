{
  description = "N: the kernel and library (checkModule for N modules), the pinned Lean, the dev shells";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/9d3b8db48266c17be0b5f9c6360c3ecfbac3d1f5";

  outputs = { nixpkgs, ... }:
    let
      # The pinned nixpkgs no longer evaluates x86_64-darwin.
      systems = [ "aarch64-darwin" "x86_64-linux" "aarch64-linux" ];
      pkgsFor = system: import nixpkgs { inherit system; };
      eachSystem = f: nixpkgs.lib.genAttrs systems (system:
        let pkgs = pkgsFor system; in f pkgs (import ./dev.nix { inherit pkgs; }));
      # N's language: kernel, loader and standard library (src/lang). Python's standard library only.
      # Needs the whole repository (github: or git+ fetches); a path: fetch of src/nix alone lacks it.
      lang = builtins.path {
        path = ../lang;
        name = "n-lang";
        filter = path: type: baseNameOf path != "__pycache__";
      };
      kernelFor = pkgs: pkgs.writeShellScriptBin "n-kernel" ''
        exec ${pkgs.python3}/bin/python3 -B ${lang}/n.py "$@"
      '';
    in {
      packages = eachSystem (pkgs: dev: { lean = dev.lean; default = dev.lean; kernel = kernelFor pkgs; });
      devShells = eachSystem (pkgs: dev: {
        default = dev.shell;
      } // pkgs.lib.optionalAttrs (pkgs.stdenv.hostPlatform.system == "x86_64-linux") {
        leanhammer = import ./hammer.nix { inherit pkgs; inherit (dev) lean; };
      });
      lib = {
        inherit systems;
        forAllSystems = nixpkgs.lib.genAttrs systems;
        # Check an N module with N's kernel. src: the folder holding NAME.n; deps: the folders of the
        # modules it uses beyond N's standard library (its core and that core's own deps). Only a core
        # may add rules of space, logic, imports or axioms; any other module is checked --downstream
        # and may add only definitions (library rules), theorems and targets.
        checkModule = { system, name, src, deps ? [ ], core ? false }:
          let pkgs = pkgsFor system; in
          pkgs.runCommand "n-check-${name}" { } ''
            export N1_PATH=${nixpkgs.lib.concatMapStringsSep ":" toString ([ src ] ++ deps)}
            ${kernelFor pkgs}/bin/n-kernel check ${name} ${nixpkgs.lib.optionalString (!core) "--downstream"} > $out \
              || { cat $out; exit 1; }
            tail -n 1 $out
          '';
      };
    };
}
