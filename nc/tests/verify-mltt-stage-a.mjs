#!/usr/bin/env node
// Run from the repository root after bootstrapping both compilers.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

const theory = `theory StageAPlus (stage 8) {
  reflect foundation from FTN_Synthesis.ftn_theorem;
  thm grounded : cad_prop("FTN_Synthesis.ftn_theorem") = cad_wit("FTN_Synthesis.ftn_theorem");
  let add_nt : Nat -> Nat -> Nat = lam(n, m) => nat_ind(lam(_) => Nat, n, m, lam(k, ih) => succ(ih));
  thm chain : Pi(a : Nat, b : Nat, c : Nat, d : Nat, ab : Eq(Nat, a, b), cb : Eq(Nat, c, b), cd : Eq(Nat, c, d)) => Eq(Nat, d, a) = auto;
  thm succ_cong : Pi(x : Nat, ih : Eq(Nat, add_nt(x, zero), x)) => Eq(Nat, succ(add_nt(x, zero)), succ(x)) = auto;
  thm add_zero_r : Pi(n : Nat) => Eq(Nat, add_nt(n, zero), n) = lam(n) => nat_ind(lam(k) => Eq(Nat, add_nt(k, zero), k), n, refl, lam(x, ih) => auto);
  thm binary_app : Pi(f : Nat -> Nat -> Nat, a : Nat, b : Nat, c : Nat, d : Nat, ab : Eq(Nat, a, b), cd : Eq(Nat, c, d)) => Eq(Nat, f(a, c), f(b, d)) = auto;
  thm function_app : Pi(f : Nat -> Nat, g : Nat -> Nat, a : Nat, b : Nat, fg : Eq(Nat -> Nat, f, g), ab : Eq(Nat, a, b)) => Eq(Nat, f(a), g(b)) = auto;
  thm quotient_rounds : Pi(f : Nat -> Nat, g : Nat -> Nat, a : Nat, b : Nat, c : Nat, d : Nat, ab : Eq(Nat, a, b), fc : Eq(Nat, f(b), c), gd : Eq(Nat, g(c), d)) => Eq(Nat, g(f(a)), d) = auto;
  thm pair_cong : Pi(a : Nat, b : Nat, c : Nat, d : Nat, ab : Eq(Nat, a, b), cd : Eq(Nat, c, d)) => Eq(Pair(Nat, Nat), dpair(a, c, Pair(Nat, Nat)), dpair(b, d, Pair(Nat, Nat))) = auto;
  thm fst_cong : Pi(p : Pair(Nat, Nat), q : Pair(Nat, Nat), pq : Eq(Pair(Nat, Nat), p, q)) => Eq(Nat, fst(p), fst(q)) = auto;
  thm snd_cong : Pi(p : Pair(Nat, Nat), q : Pair(Nat, Nat), pq : Eq(Pair(Nat, Nat), p, q)) => Eq(Nat, snd(p), snd(q)) = auto;
  thm inl_cong : Pi(a : Nat, b : Nat, ab : Eq(Nat, a, b)) => Eq(Sum(Nat, Nat), inl(a, Sum(Nat, Nat)), inl(b, Sum(Nat, Nat))) = auto;
  thm inr_cong : Pi(a : Nat, b : Nat, ab : Eq(Nat, a, b)) => Eq(Sum(Nat, Nat), inr(a, Sum(Nat, Nat)), inr(b, Sum(Nat, Nat))) = auto;
  probe_paradox unrelated : Pi(a : Nat, b : Nat, c : Nat, ab : Eq(Nat, a, b)) => Eq(Nat, a, c) = auto;
  thm stuck_add_zero : Pi(n : Nat) => Eq(Nat, add_nt(n, zero), n) = lam(n) => refl;
}
`;
const theorems = ["chain", "succ_cong", "add_zero_r", "binary_app", "function_app", "quotient_rounds",
  "pair_cong", "fst_cong", "snd_cong", "inl_cong", "inr_cong"];
for (const compiler of ["nc/bin/nc", "nc/bin/nc-arm64"]) {
  test(compiler, (t) => {
    const work = mkdtempSync(join(tmpdir(), "nc-mltt-stage-a-"));
    t.after(() => rmSync(work, { recursive: true, force: true }));
    const input = join(work, "stage_a_plus.n");
    writeFileSync(input, theory);
    const run = spawnSync(compiler, ["check", input], { encoding: "utf8" });
    if (run.error) throw run.error;
    const output = run.stdout.slice(run.stdout.indexOf("THEORY StageAPlus"));
    console.log(compiler, output, run.stderr);
    assert.equal(run.status, 1, "the deliberately stuck theorem must fail");
    for (const name of theorems) {
      assert.match(output, new RegExp("\\[PROVED\\s*\\| CertMLTT\\s*\\] " + name + " :"));
    }
    assert.match(output, /\[PARADOX BLOCKED\s*\] unrelated/);
    const failure = output.slice(output.indexOf("[FAIL"));
    assert.match(failure, /MLTT-THM\s*\] stuck_add_zero/);
    assert.match(failure, /lhs\s*[:=]\s*nat_ind/i);
    assert.match(failure, /rhs\s*[:=]\s*n\b/i);
    assert.match(failure, /add_zero_r/);
    assert.match(failure, /nat_ind[^\n]*\bn\b/i);
    assert.match(output, /1 unexpected failures?\./);
  });
}
