# N Compiler & Proof Workflow Rules (MCP-Only, Single Unified N)

- **N is available exclusively through the `n` MCP tool:** Every read, search, edit, write, delete, verification, bootstrap, CAD query, and Lean 4 export for `.n` files goes through the single `n` MCP tool.
- **No CLI:** Never invoke any standalone N CLI (`nc`, `nc/bin/nc`, `nc/bootstrap.sh`, `nc/verify_ftn.sh`, `nc/stage0_boot.py`, `n_hv`, etc.). All compiler execution happens inside the `n` MCP server.
- **No editing `.n` files by hand:** Never use `edit_file`, `write_file`, or shell commands to create, edit, or delete `.n` files. Use `n` with `write`, `edit`, `apply`, or `delete`, which compile-gate every change atomically before touching disk.
- **One unified N compiler:** `nc` (`nc/src/01_ast_lex.n` through `nc/src/08_lean_theory_export.n`) is the single canonical N compiler. Never create parallel N dialects, alternate VMs, or secondary N versions.
- **Every `.n` file compiles cleanly:** Compiler changes under `nc/src/*.n` must preserve the 3-stage self-hosted fixed point (`stage1.c == stage2.c == stage3.c`) and pass `nc/ftn/FTN.n` (256 proved, 24 probes, 0 unexpected failures).
- **Respect Paper 1 locked files:** Do not modify `PAPER.*`, `nc/ftn/FTN.n`, `nc/ftn/01..03`, `nc/lean_out/FTN.lean`, or `kernel/` unless explicitly instructed.
