{
  description = "Cosmology: an N module (cosmology (ΛCDM))";

  # N, pinned by flake.lock. Move to a newer N with: nix flake update n
  inputs.n.url = "git+https://github.com/near-research-org/fundamental-theory-of-n?dir=src/nix&shallow=1";

  # Its core: ToE. Only a core may add rules of space, logic, imports or axioms.
  inputs.toe.url = "git+https://github.com/near-research-org/ToE?shallow=1";
  inputs.toe.inputs.n.follows = "n";
  inputs.toe.inputs.ftn.inputs.n.follows = "n";

  outputs = { self, n, toe }: {
    # The module folders N's kernel loads for Cosmology: this one and those beneath it.
    nRoots = [ self ] ++ toe.nRoots;

    # nix flake check: N's kernel checks Cosmology.n and everything it uses, downstream: definitions, theorems and targets only.
    checks = n.lib.forAllSystems (system: {
      default = n.lib.checkModule { inherit system; name = "Cosmology"; src = self; deps = toe.nRoots; };
    });
  };
}
