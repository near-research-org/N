#!/usr/bin/env node
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawn, spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PLUGIN_ROOT = path.resolve(__dirname, "..");
const REPO_ROOT = path.resolve(PLUGIN_ROOT, "../..");
const SERVER_PATH = path.join(PLUGIN_ROOT, "server/n1_mcp.mjs");
const HOOK_PATH = path.join(PLUGIN_ROOT, "hooks/enforce-n1-mcp");

class McpClient {
  constructor(env = {}, framing = "jsonl") {
    this.framing = framing;
    this.nextId = 1;
    this.pending = new Map();
    this.buf = Buffer.alloc(0);
    this.proc = spawn(process.execPath, [SERVER_PATH], {
      cwd: REPO_ROOT,
      env: { ...process.env, PLUGIN_ROOT, ...env },
      stdio: ["pipe", "pipe", "pipe"],
    });
    this.stderr = "";
    this.proc.stderr.on("data", (d) => { this.stderr += d.toString("utf8"); });
    this.proc.stdout.on("data", (chunk) => {
      this.buf = Buffer.concat([this.buf, chunk]);
      this.drain();
    });
  }

  drain() {
    while (this.buf.length > 0) {
      if (this.framing === "content-length") {
        const sep = this.buf.indexOf("\r\n\r\n");
        if (sep === -1) return;
        const header = this.buf.subarray(0, sep).toString("utf8");
        const m = /Content-Length:\s*(\d+)/i.exec(header);
        assert.ok(m, `Missing Content-Length header: ${header}`);
        const len = parseInt(m[1], 10);
        const total = sep + 4 + len;
        if (this.buf.length < total) return;
        const msg = JSON.parse(this.buf.subarray(sep + 4, total).toString("utf8"));
        this.buf = this.buf.subarray(total);
        this.resolve(msg);
      } else {
        const nl = this.buf.indexOf(0x0a);
        if (nl === -1) return;
        const line = this.buf.subarray(0, nl).toString("utf8").trim();
        this.buf = this.buf.subarray(nl + 1);
        if (!line) continue;
        this.resolve(JSON.parse(line));
      }
    }
  }

  resolve(msg) {
    const entry = this.pending.get(msg.id);
    if (entry) {
      this.pending.delete(msg.id);
      entry.resolve(msg);
    }
  }

  request(method, params = {}) {
    const id = this.nextId++;
    const payload = JSON.stringify({ jsonrpc: "2.0", id, method, params });
    const wire =
      this.framing === "content-length"
        ? `Content-Length: ${Buffer.byteLength(payload, "utf8")}\r\n\r\n${payload}`
        : payload + "\n";
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.proc.stdin.write(wire);
    });
  }

  async callN1(args) {
    const resp = await this.request("tools/call", { name: "n1", arguments: args });
    assert.ok(resp.result, `Expected result, got: ${JSON.stringify(resp)}`);
    const text = resp.result.content[0].text;
    let json = null;
    if (args.format === "json" || args.action === "cad_json") {
      try { json = JSON.parse(text); } catch {}
    }
    return { isError: Boolean(resp.result.isError), text, json };
  }

  close() {
    this.proc.stdin.end();
    this.proc.kill();
  }
}

function runHook(toolCall) {
  const res = spawnSync(HOOK_PATH, [], {
    input: JSON.stringify({ hookEventName: "PreToolUse", toolCall }),
    encoding: "utf8",
  });
  assert.equal(res.status, 0, `Hook crashed: ${res.stderr}`);
  return JSON.parse(res.stdout);
}

async function run() {
  const tmpCache = fs.mkdtempSync(path.join(os.tmpdir(), "n1-mcp-test-cache-"));
  const client = new McpClient({ N1_MCP_CACHE_DIR: tmpCache }, "jsonl");
  try {
    // 1. Handshake & single-tool `n1` contract
    const init = await client.request("initialize", { protocolVersion: "2024-11-05" });
    assert.equal(init.result.serverInfo.name, "n1");

    const ping = await client.request("ping");
    assert.deepEqual(ping.result, {});

    const list = await client.request("tools/list");
    assert.equal(list.result.tools.length, 1);
    assert.equal(list.result.tools[0].name, "n1");

    // 2. HyperTUI v3 Category Web (`@/`, `go FTN`, `go 01_photon`, `read` chalkboard projection)
    const home = await client.callN1({ input: "/" });
    assert.equal(home.isError, false, home.text);
    assert.match(home.text, /@\/  \[N1 category web/);
    assert.match(home.text, /FTN\(U₄,s4/);
    assert.match(home.text, /HurwitzLedger/);
    assert.match(home.text, /HostileIO/);
    assert.match(home.text, /> go <name\|file\|sym\|obs>/);

    const goFtn = await client.callN1({ input: "go FTN" });
    assert.equal(goFtn.isError, false, goFtn.text);
    assert.match(goFtn.text, /@FTN < /);
    assert.match(goFtn.text, /\[U₄ · s4 theory · lean✓ 0ax\]/);
    assert.match(goFtn.text, /scope:/);
    assert.match(goFtn.text, /> go <name\|\.\.\|\/>/);

    const goPhoton = await client.callN1({ input: "go 01_photon" });
    assert.equal(goPhoton.isError, false, goPhoton.text);
    assert.match(goPhoton.text, /@Rung1_Photon_UnitaryBoundary < FTN/);
    assert.match(goPhoton.text, /vars   q:ℍ\[‖q‖² = 1\]/);
    assert.match(goPhoton.text, /V̇\(q, om·q\) = 0/);
    assert.match(goPhoton.text, /⊘/);

    const readShowcase = await client.callN1({ input: "read nc/demos/showcase.n" });
    assert.equal(readShowcase.isError, false, readShowcase.text);
    assert.match(readShowcase.text, /ℍ/);
    assert.match(readShowcase.text, /‖q‖² = 1/);
    assert.match(readShowcase.text, /✓/);

    // 3. 3-stage self-hosted bootstrap fixed point + FTN 302/302 + byte-for-byte FTN.lean parity
    const boot = await client.callN1({ action: "bootstrap", format: "json" });
    assert.equal(boot.isError, false, boot.text);
    assert.match(boot.json.fixed_point_sha256, /^[a-f0-9]{64}$/);

    const ftnCheck = await client.callN1({ action: "check", path: "nc/ftn/FTN.n", format: "json" });
    assert.equal(ftnCheck.isError, false, ftnCheck.text);
    assert.equal(
      ftnCheck.json.summary,
      "KERNEL SUMMARY: 302 proved, 30 CAD tear/saddle/Lob probes verified, 0 unexpected failures."
    );

    const ftnLean = await client.callN1({ action: "export_lean", path: "nc/ftn/FTN.n", format: "json" });
    assert.equal(ftnLean.isError, false, ftnLean.text);
    const committedLean = fs.readFileSync(path.join(REPO_ROOT, "nc/lean_out/FTN.lean"), "utf8");
    assert.equal(ftnLean.json.lean_code, committedLean);

    // 4. Live N1 HyperTUI v3 Zero-Keyword Chalkboard (no `var`, `type`, `obs`, `refute`, `matches`, `[Eff]` needed!)
    const newBoard = await client.callN1({ input: "new HurwitzChalk space 5 FTN" });
    assert.equal(newBoard.isError, false, newBoard.text);
    assert.match(newBoard.text, /@HurwitzChalk < FTN.*\[U₀ · s5 space/);

    const addLines = await client.callN1({
      input: [
        "UnitHQ := { ‖q‖² = 1 }",
        "TEST_P5 := 5 ± 0",
        "gen, norm_acc := 0",
        "‖a·b‖² = ‖a‖²·‖b‖²",
        "a·b ≠ b·a",
        "In(1B*) ▷ to_upper ▷ fnv_step ▷ Out",
        "write(pay) ▷ fsync() ▷ commit(super)",
        "¬(@ U₀ ▷ ram.load64(p))",
      ].join("\n"),
    });
    assert.equal(addLines.isError, false, addLines.text);
    // Stateful minimal diff on same node!
    assert.match(addLines.text, /@HurwitzChalk/);
    assert.match(addLines.text, /\+   UnitHQ := \{ ‖q‖² = 1 \}/);
    assert.match(addLines.text, /\+   state  gen, norm_acc := 0/);
    assert.match(addLines.text, /\+    1  ‖a·b‖² = ‖a‖²·‖b‖²  ✓/);
    assert.match(addLines.text, /\+    2  a·b ≠ b·a  ⊘/);
    assert.match(addLines.text, /\+    3  In\(1B\*\) ▷ to_upper ▷ fnv_step ▷ Out  ✓ \[In,Out · streaming IO safe\]/);
    assert.match(addLines.text, /\+    4  write\(pay\) ▷ fsync\(\) ▷ commit\(super\)  ✓ \[Disk · Disk:Clean\]/);
    assert.match(addLines.text, /\+    5  ¬\(@ U₀ ▷ ram\.load64\(p\)\)  ⊘/);

    // FTN 4D HQ closure MUST reject bare 1D scalar `R` or `C` in post-FTN chalkboard space!
    const bareRBoard = await client.callN1({ input: "x : ℝ" });
    assert.equal(bareRBoard.isError, true, "Bare 1D scalar R must be rejected in post-FTN space");
    assert.match(bareRBoard.text, /FTN-GUARD.*4D HQ/i);

    const bareCBoard = await client.callN1({ input: "z : ℂ" });
    assert.equal(bareCBoard.isError, true, "Bare 2D C must be rejected in post-FTN space");
    assert.match(bareCBoard.text, /FTN-GUARD.*4D HQ/i);

    // Zero-mutation probe on a false law must fail with diagnostic and leave board untouched
    const badProbe = await client.callN1({ input: "? a·b = b·a" });
    assert.equal(badProbe.isError, true, "False non-commutative quaternion law must be rejected");
    assert.match(badProbe.text, /⊘ rejected/);

    // Dirty->commit without fsync() on Universal IO chalkboard pipeline must be rejected
    const badIoPipe = await client.callN1({ input: "write(pay) ▷ commit(super)" });
    assert.equal(badIoPipe.isError, true, "Dirty->commit without fsync must be rejected");
    assert.match(badIoPipe.text, /fsync/i);

    // Board Lean 4 export of chalkboard laws produces standalone prelude Lean 4
    const boardLean = await client.callN1({ input: "!lean" });
    assert.equal(boardLean.isError, false, boardLean.text);
    assert.match(boardLean.text, /prelude/);

    // Undo and clear
    const undone = await client.callN1({ input: "undo" });
    assert.equal(undone.isError, false, undone.text);
    assert.match(undone.text, /undid last chalkboard edit/);
    await client.callN1({ input: "!clear" });

    // 4b. Verify `nc` compiler ITSELF enforces FTN 4D HQ closure on post-FTN spaces (rejects R, R_nonneg, and C)
    const bareRNc = await client.callN1({
      action: "check",
      source: [
        "space BadScalarEscape (stage 5) {",
        "  reflect ftn_norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative",
        "  var x : R",
        "  claim trivial: x == x",
        "}",
      ].join("\n"),
    });
    assert.equal(bareRNc.isError, true, "nc must reject bare 1D scalar R in post-FTN space");
    assert.match(bareRNc.text, /FTN-GUARD.*non-4D variable/i);

    const bareCNc = await client.callN1({
      action: "check",
      source: [
        "space BadComplexEscape (stage 5) {",
        "  reflect ftn_norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative",
        "  var z : C",
        "  claim trivial: z == z",
        "}",
      ].join("\n"),
    });
    assert.equal(bareCNc.isError, true, "nc must reject bare 2D C in post-FTN space");
    assert.match(bareCNc.text, /FTN-GUARD.*non-4D variable/i);

    // 4c. Stage 1 Self-Hosted Native N1: `nc_core` directly lexes, parses, auto-binds 4D HQ,
    //     and proves zero-keyword N1 chalkboard files with ZERO JS lowering!
    const nativeN1 = await client.callN1({
      action: "check",
      source: [
        "P5_NORM := 5 ± 0",
        "P13_NORM := 13 ± 0",
        "category NativeN1Chalkboard @ U₀ {",
        "  ← FTN_RecursiveCompass_Chain.prime_norm_multiplicative",
        "  ‖a·b‖² = ‖a‖²·‖b‖²",
        "  ‖ā‖² = ‖a‖²",
        "  a·b ≠ b·a",
        "  ‖P₅‖² ≈ P5_NORM",
        "  ‖P₅‖² ≉ P13_NORM",
        "}",
      ].join("\n"),
      format: "json",
    });
    assert.equal(nativeN1.isError, false, nativeN1.text);
    assert.equal(nativeN1.json.chalkboard, false, "Must bypass JS lowering and run directly in self-hosted nc_core");
    assert.match(nativeN1.json.summary, /306 proved, 32 CAD tear\/saddle\/Lob probes verified, 0 unexpected failures/);

    // Native `nc_core` MUST also reject `@ U₆` universe inflation directly!
    const nativeBadU = await client.callN1({
      action: "check",
      source: "category BadU @ U₆ {\n  ← FTN_RecursiveCompass_Chain.prime_norm_multiplicative\n  ‖a·b‖² = ‖a‖²·‖b‖²\n}\n",
    });
    assert.equal(nativeBadU.isError, true, "nc_core must natively reject @ U₆ universe inflation");
    assert.match(nativeBadU.text, /Universe inflation/i);

    // 5. All static N1 guards MUST reject invalid programs cleanly
    // 5a. Universe inflation (@ U₆ on pure @ U₀)
    const badU = await client.callN1({
      action: "check",
      source: "category Inflated @ U₆ {\n  math sq(x) = x²\n  fn main() → u64 { sq(3) }\n}\n",
    });
    assert.equal(badU.isError, true);
    assert.match(badU.text, /Universe inflation/i);

    // 5b. Observation quarantine leak into pure law
    const badObs = await client.callN1({
      action: "check",
      source: "category Leaky @ U₀ {\n  obs SECRET = 5 ± 0\n  law sneak(x) @ U₀ : x + SECRET = x + 5\n}\n",
    });
    assert.equal(badObs.isError, true);
    assert.match(badObs.text, /quarantine violation/i);

    // 5c. Pure @ U₀ function sneaking a [Ram] effect
    const badEff = await client.callN1({
      action: "check",
      source: "category BadEff @ U₀ {\n  fn sneak(p: u64) @ U₀ → u64 { ram.load64(p) }\n}\n",
    });
    assert.equal(badEff.isError, true);
    assert.match(badEff.text, /effect violation/i);

    // 5d. Disk crash-safety typestate violation (commit without fsync)
    const badDisk = await client.callN1({
      action: "check",
      source: [
        "category BadDisk @ U₀ {",
        "  region BUF: u8[32]",
        "  fn buggy() [Ram, Disk] → u64 {",
        "    disk.write(2, &BUF)",
        "    disk.commit(0, &BUF)",
        "    0",
        "  }",
        "}",
      ].join("\n"),
    });
    assert.equal(badDisk.isError, true);
    assert.match(badDisk.text, /crash-safety typestate/i);

    // 5e. Non-exhaustive match on enum
    const badMatch = await client.callN1({
      action: "check",
      source: [
        "category BadMatch @ U₀ {",
        "  enum Outcome { Ok(v: u64), Err }",
        "  fn test() @ U₀ → u64 {",
        "    match Outcome.Ok(1) {",
        "      Outcome.Ok(v) ⇒ v",
        "    }",
        "  }",
        "}",
      ].join("\n"),
    });
    assert.equal(badMatch.isError, true);
    assert.match(badMatch.text, /non-exhaustive match.*Outcome\.Err/i);

    // 5f. Static out-of-bounds region access
    const badOob = await client.callN1({
      action: "check",
      source: "category BadOob @ U₀ {\n  region BUF: u8[16]\n  fn main() [Ram] → u64 { BUF[16] }\n}\n",
    });
    assert.equal(badOob.isError, true);
    assert.match(badOob.text, /out-of-bounds/i);

    // 6. Universal IO execution: hostile 1-byte streaming IO
    const hostileIoSrc = [
      "category HostileIO @ U₀ {",
      "  region IN: u8[16]",
      "  region OUT: u8[16]",
      "  fn main() [Ram, In, Out] → u64 {",
      "    let mut total = 0",
      "    let mut reads = 0",
      "    while 1 {",
      "      let n = sys.in(&IN, 8)",
      "      if n == 0 { break }",
      "      reads = reads + 1",
      "      let mut i = 0",
      "      while i < n {",
      "        let ch = IN[i]",
      "        if ch ≥ 97 && ch ≤ 122 { OUT[i] = ch − 32 } else { OUT[i] = ch }",
      "        total = total + 1",
      "        i = i + 1",
      "      }",
      "      sys.out(&OUT, n)",
      "    }",
      "    0",
      "  }",
      "}",
    ].join("\n");
    const ioRun = await client.callN1({
      action: "run",
      source: hostileIoSrc,
      stdin: "hello n1!",
      chunk_size: 1,
      format: "json",
    });
    assert.equal(ioRun.isError, false, ioRun.text);
    assert.equal(ioRun.json.ok, true);
    assert.equal(ioRun.json.native, true, "HostileIO must execute as a native binary compiled by nc_core");
    assert.equal(ioRun.json.stdout, "HELLO N1!");

    // 7. Flagship unified N1 HurwitzLedger showcase (math + obs + crash-safe Disk IO + power-loss recovery!)
    const ledgerPath = "nc/demos/n1_hurwitz_ledger.n";
    if (fs.existsSync(path.join(REPO_ROOT, ledgerPath))) {
      const checkLedger = await client.callN1({ action: "check", path: ledgerPath });
      assert.equal(checkLedger.isError, false, checkLedger.text);
      assert.match(checkLedger.text, /✓ verified/);

      const run1 = await client.callN1({ action: "run", path: ledgerPath, format: "json" });
      assert.equal(run1.isError, false, run1.text);
      assert.equal(run1.json.ok, true);
      assert.match(run1.json.stdout, /committed gen=2 norm_acc=131 cube\(3\)=27/);

      // Simulate power-loss crash during next run before fsync; disk must stay at gen=2!
      const crashRun = await client.callN1({
        action: "run",
        path: ledgerPath,
        disk_state: run1.json.disk_state,
        crash_after_writes: 1,
        format: "json",
      });
      assert.ok(crashRun.json.crashed);

      // Recovery run after simulated crash must recover gen=2 cleanly and commit gen=3 (131 + 51 = 182)!
      const run2 = await client.callN1({
        action: "run",
        path: ledgerPath,
        disk_state: crashRun.json.disk_state,
        format: "json",
      });
      assert.equal(run2.isError, false, run2.text);
      assert.match(run2.json.stdout, /recovered gen=2 txs=2 norm_acc=131/);
      assert.match(run2.json.stdout, /committed gen=3 norm_acc=182/);
    }

    // 8. Compile-gated write / edit / apply / delete + Paper 1 lock
    const testRel = "nc/demos/_n1_smoke_test.n";
    const testAbs = path.join(REPO_ROOT, testRel);
    try {
      const badWrite = await client.callN1({
        action: "write",
        path: testRel,
        content: "category BadWrite @ U₀ {\n  law wrong(x) @ U₀ : x² = x\n}\n",
      });
      assert.equal(badWrite.isError, true);
      assert.equal(fs.existsSync(testAbs), false);

      const goodWrite = await client.callN1({
        action: "write",
        path: testRel,
        content: "category GoodWrite @ U₀ {\n  law norm_mult(a: ℍ, b: ℍ) @ U₀ : ‖a·b‖² = ‖a‖²·‖b‖²\n}\n",
      });
      assert.equal(goodWrite.isError, false, goodWrite.text);
      assert.equal(fs.existsSync(testAbs), true);

      const lockCheck = await client.callN1({ action: "write", path: "nc/ftn/FTN.n", content: "# blocked\n" });
      assert.equal(lockCheck.isError, true);
      assert.match(lockCheck.text, /Paper 1 locked/);

      const del = await client.callN1({ action: "delete", path: testRel });
      assert.equal(del.isError, false, del.text);
      assert.equal(fs.existsSync(testAbs), false);
    } finally {
      fs.rmSync(testAbs, { force: true });
    }

    // 9. Content-Length framing support
    const clClient = new McpClient({ N1_MCP_CACHE_DIR: tmpCache }, "content-length");
    try {
      const clInit = await clClient.request("initialize", { protocolVersion: "2024-11-05" });
      assert.equal(clInit.result.serverInfo.name, "n1");
    } finally {
      clClient.close();
    }

    // 10. PreToolUse enforcement hook tests
    assert.equal(runHook({ name: "edit_file", args: { Path: "/repo/nc/demos/a.n" } }).decision, "deny");
    assert.equal(runHook({ name: "write_file", args: { Path: "/repo/foo.n" } }).decision, "deny");
    assert.equal(runHook({ name: "delete_file", args: { path: "/repo/foo.N" } }).decision, "deny");
    assert.equal(runHook({ name: "edit_file", args: { Path: "/repo/README.md" } }).decision, "allow");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "./nc/bin/nc check nc/ftn/FTN.n" } }).decision, "deny");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "nc check nc/demos/showcase.n" } }).decision, "deny");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "./nc/bootstrap.sh" } }).decision, "deny");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "cat > nc/demos/bad.n" } }).decision, "deny");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "git status && nix flake check" } }).decision, "allow");

    console.log("ALL N1 MCP PLUGIN TESTS PASSED");
  } finally {
    client.close();
    fs.rmSync(tmpCache, { recursive: true, force: true });
  }
}

run().catch((err) => {
  console.error(err);
  process.exit(1);
});
