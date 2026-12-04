# N Self-Hosted Continuous Quaternionic CAD Prover (`.n` / `nlang/`)

`nlang/` is the self-hosted continuous algebraic, quaternionic, and time-staged reflective prover for Theory of N, replacing discrete `Equal.cong` symbol-shuffling with native 4D quaternionic polynomial normalization (`PolyHQ`), cofactor-tracked Gröbner manifold reduction, exact rational `LDLT` Sum-of-Squares Positivstellensatz synthesis, Riemannian $S^3$ CAD Tear/Saddle/Sweep analysis, and strict $s < t$ Russian-doll reflection.

## 1. Self-Hosting Bootstrap Fixed Point (`stage1.c == stage2.c == stage3.c`)

Run:
```bash
./nlang/bootstrap.sh
```
1. `stage0_boot.py` compiles `nlang/src/*.n` to `nlang/build/stage1.c` (`nlang/bin/nc_stage1`).
2. `nc_stage1` compiles its own `.n` source (`01_ast_lex.n` .. `05_driver.n`) to `nlang/build/stage2.c` (`nlang/bin/nc`).
3. `nc` recompiles itself to `nlang/build/stage3.c`.
4. `cmp` and `shasum -a 256` verify `stage1.c == stage2.c == stage3.c` bit-for-bit.

## 2. Continuous CAD & Proof Showcase

```bash
./nlang/bin/nc check nlang/demos/showcase.n
./nlang/bin/nc cad-json nlang/demos/showcase.n
```

## 3. Live HyperTUI MCP Tool Server

```bash
python3 nlang/hypertui_cad_server.py
```
Drive from Antigravity's `hyperTUI` MCP tool:
- `:o! http://127.0.0.1:7778/`
- `:cad_prove "<declarative .n space>"`
- `:load_preset showcase`
- `:append_claim "claim ..."`
