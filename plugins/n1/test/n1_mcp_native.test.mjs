import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { setTimeout as delay } from "node:timers/promises";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../../../", import.meta.url));
const binary = path.join(root, "nc/bin/n1-mcp-native");
const graph = path.join(root, "nc/bin/n1-graph-native");
const hook = path.join(root, "plugins/n1/hooks/enforce-n1-mcp");

function graphFiles(cwd) {
  const result = spawnSync(graph, ["ls", "nc"], { cwd, encoding: "utf8", timeout: 15_000 });
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stderr);
  return result.stdout.split("\n").filter((line) => line.startsWith("  • ")).map((line) => line.slice(4));
}

function diskFiles(dir) {
  return fs.readdirSync(path.join(root, dir), { withFileTypes: true })
    .filter(({ name }) => !name.startsWith(".") && name !== "bin" && name !== "build")
    .flatMap((entry) => {
      const relative = `${dir}/${entry.name}`;
      if (entry.isDirectory()) return diskFiles(relative);
      return entry.isFile() && relative.endsWith(".n") ? [relative] : [];
    });
}

const indexed = graphFiles(root);
assert.deepEqual(indexed, diskFiles("nc").sort());
console.log(`Standalone graph discovered all ${indexed.length} .n files under nc/`);

const fixture = fs.mkdtempSync(path.join(os.tmpdir(), "n1-graph-native-"));
try {
  const base = path.join(fixture, "nc");
  fs.mkdirSync(path.join(base, "deep", "child"), { recursive: true });
  fs.mkdirSync(path.join(base, "build"));
  fs.writeFileSync(path.join(base, "deep", "child", "NewNode.n"), "fn demo() { return 0; }\n");
  fs.writeFileSync(path.join(base, "build", "generated.n"), "");
  fs.symlinkSync(base, path.join(base, "loop"));
  fs.symlinkSync("deep/child/NewNode.n", path.join(base, "Alias.n"));
  assert.deepEqual(graphFiles(fixture), ["nc/deep/child/NewNode.n"]);
} finally {
  fs.rmSync(fixture, { recursive: true, force: true });
}

async function* responses(stdout, framed) {
  let buffer = Buffer.alloc(0);
  for await (const chunk of stdout) {
    buffer = Buffer.concat([buffer, chunk]);
    while (buffer.length > 0) {
      if (framed) {
        const separator = buffer.indexOf("\r\n\r\n");
        if (separator < 0) break;
        const header = buffer.subarray(0, separator).toString("ascii");
        const match = /^Content-Length: (\d+)$/.exec(header);
        assert.ok(match, header);
        const start = separator + 4;
        const end = start + Number(match[1]);
        if (buffer.length < end) break;
        yield JSON.parse(buffer.subarray(start, end).toString("utf8"));
        buffer = buffer.subarray(end);
      } else {
        const newline = buffer.indexOf("\n");
        if (newline < 0) break;
        yield JSON.parse(buffer.subarray(0, newline).toString("utf8"));
        buffer = buffer.subarray(newline + 1);
      }
    }
  }
  assert.equal(buffer.length, 0, "Incomplete response");
}

async function session(framed) {
  const label = framed ? "Content-Length" : "JSONL";
  const child = spawn(binary, ["--root", root], {
    cwd: os.tmpdir(),
    stdio: ["pipe", "pipe", "pipe"],
  });
  const closed = once(child, "close");
  const timeout = setTimeout(() => child.kill(), 20_000);
  const receive = responses(child.stdout, framed);
  let stderr = "";
  child.stderr.setEncoding("utf8").on("data", (chunk) => { stderr += chunk; });
  let counter = 0;
  const wire = (payload) => Buffer.from(framed
    ? `content-type: application/json\r\ncOnTeNt-LeNgTh: ${Buffer.byteLength(payload)}\r\n\r\n${payload}`
    : `${payload}\n`);
  function encode(message) {
    return wire(JSON.stringify({ jsonrpc: "2.0", ...message }));
  }
  async function request(method, params, { id = ++counter, fragment = false } = {}) {
    const bytes = encode({ method, params, id });
    if (fragment) {
      const unicode = bytes.indexOf(Buffer.from("ℍ"));
      assert.ok(unicode > 0);
      child.stdin.write(bytes.subarray(0, 7));
      await delay(10);
      child.stdin.write(bytes.subarray(7, unicode + 1));
      await delay(10);
      child.stdin.write(bytes.subarray(unicode + 1));
    } else {
      child.stdin.write(bytes);
    }
    const { value, done } = await receive.next();
    assert.equal(done, false, stderr);
    assert.equal(value.jsonrpc, "2.0");
    assert.equal(value.id, id);
    return value;
  }
  async function n1(args, options) {
    const response = await request("tools/call", { name: "n1", arguments: args }, options);
    assert.ok(response.result, JSON.stringify(response));
    const [item] = response.result.content;
    assert.equal(item.type, "text");
    return { text: item.text, isError: response.result.isError === true };
  }
  try {
    const initialized = await request("initialize", { protocolVersion: "2024-11-05" });
    assert.deepEqual(initialized.result, {
      protocolVersion: "2024-11-05", capabilities: { tools: {} },
      serverInfo: { name: "n1", version: "1.0.0" },
    });
    console.log(`${label} initialize: ${JSON.stringify(initialized.result)}`);

    // Push the notification and ping in one write. Only the ping may reply.
    child.stdin.write(Buffer.concat([
      encode({ method: "notifications/initialized" }),
      encode({ method: "ping", id: "ping ℍ" }),
    ]));
    assert.deepEqual((await receive.next()).value, { jsonrpc: "2.0", id: "ping ℍ", result: {} });
    console.log(`${label} ping: {}`);

    const list = await request("tools/list");
    assert.deepEqual(list.result.tools.map(({ name }) => name), ["n1"]);
    console.log(`${label} tools/list: ${JSON.stringify(list.result.tools.map(({ name }) => name))}`);

    for (const [input, expected] of [
      ["/", /N1 category web/],
      ["go FTN", /^@FTN < .*\[U₄ · s4 theory/],
      ["ls nc/nt", /nc\/nt\/NTheory\.n/],
      ["search Hurwitz", /\[[1-9]\d* hits/],
      ["read nc/nt/NTheory.n", /nc\/nt\/NTheory\.n/],
      ["status", new RegExp(`${indexed.length} \\.n files`)],
    ]) {
      const result = await n1({ input });
      assert.equal(result.isError, false, result.text);
      assert.match(result.text, expected);
      console.log(`${label} tools/call ${input}: ${result.text.split("\n", input === "status" ? 2 : 1).join("\n")}`);
    }

    const source = "category NativeMcp @ U₀ {\n law identity(q: ℍ) : q = q\n}";
    assert.deepEqual(await n1({ action: "guards", source }, { id: "guards ℍ", fragment: true }), {
      text: "N1 static guards passed.", isError: false,
    });
    const lowered = await n1({ input: `lower-nc\n${source}` });
    assert.equal(lowered.isError, false, lowered.text);
    assert.match(lowered.text, /claim identity: q == q/);
    const violation = await n1({ action: "guards", source: "category Inflated @ U₆ {\n math square(x) @ U₆ = x²\n}" });
    assert.equal(violation.isError, true);
    assert.match(violation.text, /universe inflation/i);
    const malformed = await n1({ action: "guards", source: "struct Box { invalid field }" });
    assert.equal(malformed.isError, true);
    assert.match(malformed.text, /invalid struct field/);
    const trailing = await n1({ action: "guards", source: source + "\ncategory Extra @ U₆ {}" });
    assert.equal(trailing.isError, true);
    assert.match(trailing.text, /one chalkboard declaration block/);
    assert.equal((await n1({ input: "go NoSuchNode" })).isError, true);
    const unavailable = await n1({ action: "check", source });
    assert.equal(unavailable.isError, true);
    assert.match(unavailable.text, /JavaScript N1 MCP server/);

    child.stdin.write(wire("{"));
    assert.equal((await receive.next()).value.error.code, -32700);
    assert.equal((await request("unknown")).error.code, -32601);
    assert.deepEqual((await request("ping", { padding: "界".repeat(12_000) }, { id: "ping\n\u0000" })).result, {});
    console.log(`${label} guards/lower-nc, fragmented UTF-8 and request recovery: PASS`);

    child.stdin.end();
    assert.equal((await receive.next()).done, true, "Unexpected extra response");
    assert.deepEqual(await closed, [0, null], stderr);
    assert.equal(stderr, "");
  } finally {
    clearTimeout(timeout);
    child.kill();
  }
}

await session(false);
await session(true);

function hookCall(name, args) {
  return JSON.stringify({ hookEventName: "PreToolUse", toolCall: { name, args } });
}

const cases = [
  ["edit .n", hookCall("edit_file", { Path: "/repo/nc/demos/a.n" }), "deny"],
  ["write .n", hookCall("write_file", { Path: "/repo/foo.n" }), "deny"],
  ["delete .N", hookCall("delete_file", { path: "/repo/foo.N" }), "deny"],
  ["edit Markdown", hookCall("edit_file", { Path: "/repo/README.md" }), "allow"],
  ["path compiler", hookCall("run_command", { CommandLine: "./nc/bin/nc check nc/ftn/FTN.n" }), "deny"],
  ["bare compiler", hookCall("run_command", { CommandLine: "nc check nc/demos/showcase.n" }), "deny"],
  ["bootstrap script", hookCall("run_command", { CommandLine: "./nc/bootstrap.sh" }), "deny"],
  ["shell redirection", hookCall("run_command", { CommandLine: "cat > nc/demos/bad.n" }), "deny"],
  ["git and nix", hookCall("run_command", { CommandLine: "git status && nix flake check" }), "allow"],
  ["escaped file name", '{"toolCall":{"name":"WRITE_FILE","args":{"path":"a\\u002en"}}}', "deny"],
  ["Unicode whitespace", hookCall("write_file", { path: "a.n\u2009" }), "deny"],
  ["stage compiler", hookCall("run_command", { command: "true && ./nc/bin/nc_stage3 check a.n" }), "deny"],
  ["FTN verifier", hookCall("run_command", { command: "./nc/verify_ftn.sh" }), "deny"],
  ["remove .n", hookCall("run_command", { command: "rm 'a.n'" }), "deny"],
  ["read .n", hookCall("run_command", { command: "cat a.n" }), "allow"],
  ["unrelated tool", hookCall("mcp__n1__n1", { input: "read a.n" }), "allow"],
  ["malformed JSON", "{", "allow"],
];
for (const [name, input, decision] of cases) {
  const result = spawnSync(hook, {
    cwd: root, input, encoding: "utf8", timeout: 15_000,
    env: { ...process.env, CC: "false" },
  });
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stderr);
  assert.equal(JSON.parse(result.stdout).decision, decision, `${name}: ${result.stdout}`);
  console.log(`Hook ${name}: ${decision}`);
}
console.log(`ALL NATIVE N1 MCP TESTS PASSED (${cases.length} hook cases)`);
