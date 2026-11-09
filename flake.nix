{
  description = "FTN: an N module (the fundamental theory of N; the core of the math modules)";

  # N, pinned by flake.lock. Move to a newer N with: nix flake update n
  inputs.n.url = "git+https://github.com/near-research-org/fundamental-theory-of-n?dir=src/nix&shallow=1";

  outputs = { self, n }: {
    # The module folders N's kernel loads for FTN: this one and those beneath it.
    nRoots = [ self ];

    # nix flake check: N's kernel checks FTN.n and everything it uses.
    checks = n.lib.forAllSystems (system: {
      default = n.lib.checkModule { inherit system; name = "FTN"; src = self; deps = [ ]; core = true; };
    });
  };
}
