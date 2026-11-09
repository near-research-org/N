{
  description = "FTN: an N module (the fundamental theory of N)";

  # N, pinned by flake.lock. Move to a newer N with: nix flake update n
  inputs.n.url = "git+https://github.com/near-research-org/fundamental-theory-of-n?dir=src/nix&shallow=1";

  outputs = { self, n }: {
    # nix flake check: N's kernel checks FTN.n and everything it uses.
    checks = n.lib.forAllSystems (system: {
      default = n.lib.checkModule { inherit system; name = "FTN"; src = self; };
    });
  };
}
