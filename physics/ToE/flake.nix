{
  description = "ToE: an N module (the theory of everything: the physics core)";

  # N, pinned by flake.lock. Move to a newer N with: nix flake update n
  inputs.n.url = "git+https://github.com/near-research-org/fundamental-theory-of-n?dir=src/nix&shallow=1";

  # The core beneath this one: FTN. Only a core may add rules of space, logic, imports or axioms.
  inputs.ftn.url = "git+https://github.com/near-research-org/FTN?shallow=1";
  inputs.ftn.inputs.n.follows = "n";

  outputs = { self, n, ftn }: {
    # The module folders N's kernel loads for ToE: this one and those beneath it.
    nRoots = [ self ] ++ ftn.nRoots;

    # nix flake check: N's kernel checks ToE.n and everything it uses.
    checks = n.lib.forAllSystems (system: {
      default = n.lib.checkModule { inherit system; name = "ToE"; src = self; deps = ftn.nRoots; core = true; };
    });
  };
}
