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
const SERVER_PATH = path.join(PLUGIN_ROOT, "server/n_mcp.mjs");
const HOOK_PATH = path.join(PLUGIN_ROOT, "hooks/enforce-n-mcp.mjs");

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
    this.proc.stderr.on("data", (d) => {
      this.stderr += d.toString("utf8");
    });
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

  async callN(args) {
    const resp = await this.request("tools/call", { name: "n", arguments: args });
    assert.ok(resp.result, `Expected result, got: ${JSON.stringify(resp)}`);
    const text = resp.result.content[0].text;
    return {
      isError: Boolean(resp.result.isError),
      text,
      json: resp.result.isError ? null : JSON.parse(text),
    };
  }

  close() {
    this.proc.stdin.end();
    this.proc.kill();
  }
}

function runHook(toolCall) {
  const res = spawnSync(process.execPath, [HOOK_PATH], {
    input: JSON.stringify({ hookEventName: "PreToolUse", toolCall }),
    encoding: "utf8",
  });
  assert.equal(res.status, 0, `Hook crashed: ${res.stderr}`);
  return JSON.parse(res.stdout);
}

async function run() {
  const tmpCache = fs.mkdtempSync(path.join(os.tmpdir(), "n-mcp-test-cache-"));
  const client = new McpClient({ N_MCP_CACHE_DIR: tmpCache }, "jsonl");
  try {
    // 1. Handshake & single-tool contract
    const init = await client.request("initialize", { protocolVersion: "2024-11-05" });
    assert.equal(init.result.serverInfo.name, "n");

    const ping = await client.request("ping");
    assert.deepEqual(ping.result, {});

    const list = await client.request("tools/list");
    assert.equal(list.result.tools.length, 1);
    assert.equal(list.result.tools[0].name, "n");

    // 2. Status, ls, read, search
    const status = await client.callN({ action: "status" });
    assert.equal(status.isError, false);
    assert.equal(status.json.repo_root, REPO_ROOT);
    assert.ok(status.json.n_file_count >= 50);

    const ls = await client.callN({ action: "ls", path: "nc/src" });
    assert.equal(ls.isError, false);
    assert.equal(ls.json.count, 8);

    const rd = await client.callN({ action: "read", path: "nc/lib/stdlib.n", start_line: 1, end_line: 10 });
    assert.equal(rd.isError, false);
    assert.ok(rd.json.content.includes("1: "));

    const search = await client.callN({ action: "search", path: "nc/lib", query: "def P5" });
    assert.equal(search.isError, false);
    assert.ok(search.json.matches.some((m) => m.path === "nc/lib/stdlib.n"));

    // 3. 3-stage self-hosted bootstrap fixed point + FTN check + Lean parity
    const boot = await client.callN({ action: "bootstrap" });
    assert.equal(boot.isError, false, boot.text);
    assert.equal(boot.json.ok, true);
    assert.match(boot.json.fixed_point_sha256, /^[a-f0-9]{64}$/);

    const ftnCheck = await client.callN({ action: "check", path: "nc/ftn/FTN.n" });
    assert.equal(ftnCheck.isError, false, ftnCheck.text);
    assert.equal(ftnCheck.json.ok, true);
    assert.equal(
      ftnCheck.json.summary,
      "KERNEL SUMMARY: 256 proved, 24 CAD tear/saddle/Lob probes verified, 0 unexpected failures."
    );

    const ftnLean = await client.callN({ action: "export_lean", path: "nc/ftn/FTN.n" });
    assert.equal(ftnLean.isError, false, ftnLean.text);
    const committedLean = fs.readFileSync(path.join(REPO_ROOT, "nc/lean_out/FTN.lean"), "utf8");
    assert.equal(ftnLean.json.lean_code, committedLean, "FTN.lean export must match committed FTN.lean byte-for-byte");

    // 4. Inline zero-mutation check & cad_json
    const validSpec = [
      "space InlineSmoke (stage 5) {",
      "  reflect ftn_norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative",
      "  var q : HQ",
      "  claim id_norm: norm_sq(conj(q)) == norm_sq(q)",
      "}",
      "",
    ].join("\n");

    const inlineOk = await client.callN({ action: "check", source: validSpec });
    assert.equal(inlineOk.isError, false, inlineOk.text);
    assert.equal(inlineOk.json.ok, true, inlineOk.text);

    const cadJson = await client.callN({ action: "cad_json", source: validSpec });
    assert.equal(cadJson.isError, false, cadJson.text);
    assert.equal(cadJson.json.ok, true, cadJson.text);

    // 5. Compile-gated write, edit, apply, delete (and atomic rejection on invalid N)
    const testRel = "nc/demos/_mcp_smoke_test.n";
    const testAbs = path.join(REPO_ROOT, testRel);
    const testRel2 = "nc/demos/_mcp_smoke_test_2.n";
    const testAbs2 = path.join(REPO_ROOT, testRel2);
    try {
      // Invalid write must be rejected without creating file
      const badWrite = await client.callN({
        action: "write",
        path: testRel,
        content: [
          "space BadSmoke (stage 5) {",
          "  reflect ftn_norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative",
          "  var q : HQ",
          "  claim false_claim: norm_sq(q) == -1",
          "}",
          "",
        ].join("\n"),
      });
      assert.equal(badWrite.isError, true, "Broken .n write must be rejected");
      assert.equal(fs.existsSync(testAbs), false, "Rejected write must not touch disk");

      // Valid write must succeed
      const goodWrite = await client.callN({
        action: "write",
        path: testRel,
        content: [
          "space GoodSmoke (stage 5) {",
          "  reflect ftn_norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative",
          "  var q : HQ",
          "  claim conj_norm: norm_sq(conj(q)) == norm_sq(q)",
          "}",
          "",
        ].join("\n"),
      });
      assert.equal(goodWrite.isError, false, goodWrite.text);
      assert.equal(fs.existsSync(testAbs), true);

      // Invalid edit must be rejected and leave original file intact
      const badEdit = await client.callN({
        action: "edit",
        path: testRel,
        target: "norm_sq(conj(q)) == norm_sq(q)",
        replacement: "norm_sq(conj(q)) == 0",
      });
      assert.equal(badEdit.isError, true, "Broken .n edit must be rejected");
      assert.ok(fs.readFileSync(testAbs, "utf8").includes("norm_sq(conj(q)) == norm_sq(q)"));

      // Valid edit must commit
      const goodEdit = await client.callN({
        action: "edit",
        path: testRel,
        target: "claim conj_norm: norm_sq(conj(q)) == norm_sq(q)",
        replacement:
          "claim conj_norm: norm_sq(conj(q)) == norm_sq(q)\n  claim re_conj: re(conj(q)) == re(q)",
      });
      assert.equal(goodEdit.isError, false, goodEdit.text);
      assert.ok(fs.readFileSync(testAbs, "utf8").includes("re_conj"));

      // Atomic multi-file apply: rollback all on failure, commit all on success
      const badApply = await client.callN({
        action: "apply",
        changes: [
          {
            path: testRel2,
            content: [
              "space GoodTwo (stage 5) {",
              "  reflect ftn_norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative",
              "  var q : HQ",
              "  claim bad_two: norm_sq(q) == -1",
              "}",
              "",
            ].join("\n"),
          },
          {
            path: testRel,
            target: "re_conj",
            replacement: "re_conj_renamed",
          },
        ],
      });
      assert.equal(badApply.isError, true, "Failed multi-file apply must reject");
      assert.equal(fs.existsSync(testAbs2), false, "Rejected apply must not create files");
      assert.ok(!fs.readFileSync(testAbs, "utf8").includes("re_conj_renamed"));

      const goodApply = await client.callN({
        action: "apply",
        changes: [
          {
            path: testRel2,
            content: [
              "space GoodTwo (stage 5) {",
              "  reflect ftn_norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative",
              "  var q : HQ",
              "  claim ok_two: norm_sq(-q) == norm_sq(q)",
              "}",
              "",
            ].join("\n"),
          },
          {
            path: testRel,
            target: "re_conj",
            replacement: "re_conj_ok",
          },
        ],
      });
      assert.equal(goodApply.isError, false, goodApply.text);
      assert.equal(fs.existsSync(testAbs2), true);
      assert.ok(fs.readFileSync(testAbs, "utf8").includes("re_conj_ok"));

      // Paper 1 lock check
      const lockCheck = await client.callN({
        action: "write",
        path: "nc/ftn/FTN.n",
        content: "# blocked\n",
      });
      assert.equal(lockCheck.isError, true);
      assert.match(lockCheck.text, /Paper 1 locked/);

      // Delete cleanup
      const del1 = await client.callN({ action: "delete", path: testRel });
      const del2 = await client.callN({ action: "delete", path: testRel2 });
      assert.equal(del1.isError, false, del1.text);
      assert.equal(del2.isError, false, del2.text);
      assert.equal(fs.existsSync(testAbs), false);
      assert.equal(fs.existsSync(testAbs2), false);
    } finally {
      fs.rmSync(testAbs, { force: true });
      fs.rmSync(testAbs2, { force: true });
    }

    // 6. Content-Length framing support
    const clClient = new McpClient({ N_MCP_CACHE_DIR: tmpCache }, "content-length");
    try {
      const clInit = await clClient.request("initialize", { protocolVersion: "2024-11-05" });
      assert.equal(clInit.result.serverInfo.name, "n");
    } finally {
      clClient.close();
    }

    // 7. PreToolUse enforcement hook tests
    assert.equal(runHook({ name: "edit_file", args: { Path: "/repo/nc/demos/a.n" } }).decision, "deny");
    assert.equal(runHook({ name: "write_file", args: { Path: "/repo/foo.n" } }).decision, "deny");
    assert.equal(runHook({ name: "edit_file", args: { Path: "/repo/README.md" } }).decision, "allow");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "./nc/bin/nc check nc/ftn/FTN.n" } }).decision, "deny");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "nc check nc/demos/showcase.n" } }).decision, "deny");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "./nc/bootstrap.sh" } }).decision, "deny");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "python3 nc/stage0_boot.py" } }).decision, "deny");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "cat > nc/demos/bad.n" } }).decision, "deny");
    assert.equal(runHook({ name: "run_command", args: { CommandLine: "git status && nix flake check" } }).decision, "allow");

    console.log("ALL N MCP PLUGIN TESTS PASSED");
  } finally {
    client.close();
    fs.rmSync(tmpCache, { recursive: true, force: true });
  }
}

run().catch((err) => {
  console.error(err);
  process.exit(1);
});
