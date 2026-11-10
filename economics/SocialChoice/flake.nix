{
  description = "SocialChoice: an N module (social choice)";

  # N, pinned by flake.lock. Move to a newer N with: nix flake update n
  inputs.n.url = "git+https://github.com/near-research-org/fundamental-theory-of-n?dir=src/nix&shallow=1";

  # Its core: FTE. Only a core may add rules of space, logic, imports or axioms.
  inputs.fte.url = "git+https://github.com/near-research-org/FTE?shallow=1";
  inputs.fte.inputs.n.follows = "n";
  inputs.fte.inputs.toe.inputs.n.follows = "n";
  inputs.fte.inputs.ftn.inputs.n.follows = "n";

  outputs = { self, n, fte }: {
    # The module folders N's kernel loads for SocialChoice: this one and those beneath it.
    nRoots = [ self ] ++ fte.nRoots;

    # nix flake check: N's kernel checks SocialChoice.n and everything it uses, downstream: definitions, theorems and targets only.
    checks = n.lib.forAllSystems (system: {
      default = n.lib.checkModule { inherit system; name = "SocialChoice"; src = self; deps = fte.nRoots; };
    });
  };
}
