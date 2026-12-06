#!/usr/bin/env node
// Run from the repository root after bootstrapping both compilers.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

const groundedTheory = `theory NeonConditionalAudit (stage 8) {
  reflect foundation from FTN_Synthesis.ftn_theorem;
  unconditional thm outright : cad_prop("FTN_Synthesis.ftn_theorem") = cad_wit("FTN_Synthesis.ftn_theorem");
`;

const accepted = groundedTheory + `
  conditional thm explicit_hyp (hyp : Empty) : Empty = hyp;
  thm implicit_hyp : Pi(hyp : Empty) => Empty = lam(hyp) => hyp;
  conjecture open_rh : Empty;
  conjecture open_poly.{u} (A : U(u), a : A) : Eq(A, a, a);
  probe_paradox use_open_rh : Empty = open_rh;
  probe_paradox use_open_poly : Eq(Nat, zero, zero) = open_poly.{0}(Nat, zero);
}
`;

const rejected = groundedTheory + `
  unconditional thm blocked (hyp : Empty) : Empty = hyp;
  conjecture ill_typed : zero;
}
`;

function run(compiler, args, status) {
  const result = spawnSync(compiler, args, { encoding: "utf8" });
  if (result.error) throw result.error;
  assert.equal(result.status, status, result.stderr || result.stdout);
  return result.stdout;
}

function assertAudit(stdout, summary, explicit, implicit, conjectures) {
  const start = stdout.indexOf("\nTHEORY NeonConditionalAudit  ");
  assert.ok(start >= 0, "the test theory must be checked");
  // Count the FTN proof labels independently of the audit banner.
  const ftn = stdout.slice(0, start);
  const ftnUnconditional = [...ftn.matchAll(/ : \[UNCONDITIONAL\] /g)].length;
  const ftnImplicit = [...ftn.matchAll(/ : \[CONDITIONAL: /g)].length;
  const implicitTotal = ftnImplicit + implicit;
  const names = conjectures.length ? " [" + conjectures.join(", ") + "]" : "";
  assert.equal(stdout.slice(stdout.indexOf("KERNEL SUMMARY:")).trimEnd(), [
    summary,
    "=".repeat(80),
    "*** CONDITIONAL / OPEN FRONTIER AUDIT ***",
    `  Unconditional theorems : ${ftnUnconditional + 1}`,
    `  Conditional theorems   : ${explicit + implicitTotal} (${explicit} explicit, ${implicitTotal} implicit — review!)`,
    `  Open conjectures       : ${conjectures.length}${names}`,
    "*****************************************",
  ].join("\n"));
}

for (const compiler of ["nc/bin/nc", "nc/bin/nc-arm64"]) {
  test(compiler, (t) => {
    const work = mkdtempSync(join(tmpdir(), "nc-neon-conditional-"));
    t.after(() => rmSync(work, { recursive: true, force: true }));
    const validPath = join(work, "accepted.n");
    const invalidPath = join(work, "rejected.n");
    writeFileSync(validPath, accepted);
    writeFileSync(invalidPath, rejected);

    const stdout = run(compiler, ["check", validPath], 0);
    assert.match(stdout, /^  \[PROVED \| CertMLTT \] outright : \[UNCONDITIONAL\]/m);
    assert.match(stdout, /^  \[PROVED \| CertMLTT \] explicit_hyp : \[CONDITIONAL \| EXPLICIT: 1 hyps \(hyp\)\]/m);
    assert.doesNotMatch(stdout, /explicit_hyp[^\n]*NEON-WARN/);
    assert.match(stdout, /^  \[PROVED \| CertMLTT \] implicit_hyp : \[CONDITIONAL: 1 hyps \(hyp\) \| NEON-WARN: implicit conditional — mark 'conditional thm' if intentional, or 'unconditional thm' to prove outright\]/m);
    assert.match(stdout, /^  \[OPEN CONJECTURE   \] open_rh : Empty \(UNPROVED FRONTIER — NOT AN AXIOM\)$/m);
    assert.match(stdout, /^  \[OPEN CONJECTURE   \] open_poly : Pi\(A : U\(u\)\) => Pi\(a : A\) => Eq\(A, a, a\) \(UNPROVED FRONTIER — NOT AN AXIOM\)$/m);
    assert.match(stdout, /^  \[PARADOX BLOCKED   \] use_open_rh : Kernel rejected \([^\n]*open_rh[^\n]*\)$/m);
    assert.match(stdout, /^  \[PARADOX BLOCKED   \] use_open_poly : Kernel rejected \([^\n]*open_poly[^\n]*\)$/m);
    assertAudit(stdout, "KERNEL SUMMARY: 306 proved, 32 CAD tear/saddle/Lob probes verified, 0 unexpected failures.",
      1, 1, ["open_rh", "open_poly"]);

    const failures = run(compiler, ["check", invalidPath], 1);
    assert.match(failures, /^  \[FAIL   \| COND-BLK\] blocked : Unconditional theorem rejected \(1 uninstantiated hypothesis\/parameter\(s\): hyp\)$/m);
    assert.match(failures, /^  \[FAIL   \| MLTT-TY \] ill_typed : Expected a type in some universe U\(k\)$/m);
    assert.doesNotMatch(failures, /\[OPEN CONJECTURE   \] ill_typed/);
    assertAudit(failures, "KERNEL SUMMARY: 304 proved, 30 CAD tear/saddle/Lob probes verified, 2 unexpected failures.", 0, 0, []);

    if (compiler === "nc/bin/nc") {
      const leanPath = join(work, "accepted.lean");
      run(compiler, ["export-lean", validPath, "-o", leanPath], 0);
      const lean = readFileSync(leanPath, "utf8");
      assert.match(lean, /^-- \[OPEN CONJECTURE\] open_rh : Empty \(unproved frontier, not an axiom\)$/m);
      assert.match(lean, /^-- \[OPEN CONJECTURE\] open_poly : Pi\(A : U\(u\)\) => Pi\(a : A\) => Eq\(A, a, a\) \(unproved frontier, not an axiom\)$/m);
      const leanCode = lean.split("\n").filter((line) => !line.trimStart().startsWith("--")).join("\n");
      assert.doesNotMatch(leanCode, /\b(?:open_rh|open_poly|sorry)\b|^\s*axiom\s/m);
    }
  });
}
