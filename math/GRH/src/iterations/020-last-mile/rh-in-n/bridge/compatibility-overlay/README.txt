Compatibility overlay for Gaussian/PNT and Anthropic Weil imports

The three Zeta23/FromPNTPlus adapters import the canonical PNT modules rather
than loading duplicate mathematical declarations. Zeta23/RvM/ZetaGrowth.lean
redirects its ZetaBounds import to canonical PNT. The exact adapter source is
preserved here. Historical diffs and original verification reports remain in
Git commit 5c2b428595992bf17a18ad789658b5759a242f0a.

The builder uses src/build_support.py to read the historical compiler environment
and rebase the foundation build path to src/foundations/.build. It retains the
absolute upstream slice path. Restore the pinned packages and source overlays
before using it in another checkout. Run build.py through the shared Lean
process gate described in src/README.md.

The script writes to ../pnt-build/Zeta23, supplying read-only symlinks for
unchanged Zeta23 modules because Lean resolves each package prefix in the first
matching LEAN_PATH directory. It never writes through upstream symlinks.

Bridge commands require:
  LEAN_PATH=<bridge>/pnt-build:<rebased compiler environment LEAN_PATH>
  PATH=<pinned Lean executable directory>:<existing PATH>

After building these adapters and the needed PNT modules, use the retained
iterations/021-recovered-frontier/verify_frontier.py to build and audit the
current endpoint modules. A successful source/axiom audit is distinct from a
fresh kernel replay. This source consolidation did not perform either build.
