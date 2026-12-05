import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  emitN1UniversalIOToNc,
  isN1ChalkboardSource,
  lowerN1ToCanonicalNc,
  parseN1Document,
  runN1StaticGuards,
} from "../server/n1_chalkboard.mjs";

const root = fileURLToPath(new URL("../../../", import.meta.url));
const nc = path.join(root, "nc/bin/nc");
const runtime = path.join(root, "nc/runtime/n_rt.h");
const scratch = fs.mkdtempSync(path.join(os.tmpdir(), "n1-chalkboard-native-"));
const commands = ["is-chalkboard", "guards", "lower-nc", "lower-uio"];

function run(bin, args, options = {}) {
  const result = spawnSync(bin, args, { cwd: root, encoding: "utf8", timeout: 60_000, ...options });
  assert.ifError(result.error);
  assert.equal(result.signal, null, `${bin} ${args.join(" ")}`);
  return { status: result.status, stdout: result.stdout, stderr: result.stderr };
}

function requireSuccess(result, label) {
  assert.equal(result.status, 0, `${label}\n${result.stdout}${result.stderr}`);
  return result.stdout;
}

function compile(source, name, ...modules) {
  const generated = path.join(scratch, `${name}.c`);
  const binary = path.join(scratch, name);
  requireSuccess(run(nc, ["compile", source, ...modules, "-o", generated, "--rt", runtime]), `nc compile ${name}`);
  console.log(`nc compile ${name}: exit 0`);
  requireSuccess(run("cc", [
    "-Wall", "-Werror", "-Wno-unused-variable", "-Wno-unused-function", "-O2",
    generated, "-o", binary, "-lm",
  ]), `cc ${name}`);
  console.log(`cc -Wall -Werror -Wno-unused-variable -Wno-unused-function -O2 ${name}: exit 0`);
  return binary;
}

function expected(command, source) {
  const ok = (stdout) => ({ status: 0, stdout, stderr: "" });
  const fail = (message) => ({ status: 1, stdout: "", stderr: `${message}\n` });
  try {
    if (command === "is-chalkboard") return ok(`${isN1ChalkboardSource(source)}\n`);
    const doc = parseN1Document(source);
    if (command === "lower-nc") return ok(lowerN1ToCanonicalNc(doc).ncSource);
    if (command === "lower-uio") return ok(emitN1UniversalIOToNc(doc));
    const guards = runN1StaticGuards(doc);
    return guards.ok ? ok("") : fail(guards.errors.join("\n"));
  } catch (error) {
    return fail(error.message);
  }
}

const cases = [
  ["universe inflation", `category Inflated @ U₆ {
    math square(x) @ U₆ = x²
    law inflate @ U₆ : a = a
  }`],
  ["law and prove quarantine", `obs SENSOR₁ = 5 ± 0
  obs SENSOR₂ = 6 ± 0
  law leaking : SENSOR₂ + SENSOR₁ = SENSOR₂
  prove leaking_again : SENSOR₁ = 5`],
  ["fn quarantine", `obs SENSOR = 5 ± 0
  fn main() @ U₀ → u64 { return SENSOR }`],
  ["math, claim and let quarantine", `obs SENSOR = 5 ± 0
  math leak(x) = x + SENSOR
  claim leaking : SENSOR = 5
  let copied = SENSOR`],
  ["pure Ram effect", `fn main() @ U₀ → u64 { return ram.load64(0) }`],
  ["other primitive effects", `fn main() @ U₀ → u64 {
    sys.in(0, 1)
    sys.out(0, 1)
    disk.read(0, 0)
    clock.ns()
  }`],
  ["callee effects", `fn sample() [Clock] → u64 { return clock.ns() }
  fn main() @ U₀ → u64 { return sample() }`],
  ["disk commit while dirty", `fn main() [Disk] → u64 {
    disk.write(2, 0)
    disk.commit(0, 0)
    return 0
  }`],
  ["disk commit after fsync", `fn main() [Disk] → u64 {
    disk.write(2, 0)
    disk.fsync()
    disk.commit(0, 0)
    return 0
  }`],
  ["non-exhaustive enum match", `enum State { Ready(count: u64), Empty, Bad }
  fn main() @ U₀ → u64 {
    match State.Ready(4) { State.Ready(n) ⇒ { return n } }
    return 0
  }`],
  ["exhaustive enum wildcard", `enum State { Ready, Empty }
  fn main() @ U₀ → u64 {
    match State.Ready {
      State.Ready => { return 0 }
      _ => { return 1 }
    }
    return 0
  }`],
  ["region OOB", `region BUF: u8[32]
  fn main() [Ram] → u64 {
    BUF[32] = 0
    return BUF[-1]
  }`],
  ["struct field checks", `struct Box { value: u64 }
  region CELL: Box
  fn peek_box(x: *Box) [Ram] → u64 { return x.missing }
  fn main() [Ram] → u64 { return CELL.missing }`],
  ["post-FTN R, C and nonnegative R", `space Overreach @ U₀ (stage 5) {
    var x : R
    var y : C
    var z : ℝ≥0
  }`],
  ["Unicode proof lowering", `category Glyphs₃ @ U₀ {
    math glyphs(a₁, b₉) @ U₀ = (a₁² · b₉³ − a₁⁴) ÷ 2
    law four_square @ U₀ : ‖a·b‖² = ‖a‖²·‖b‖²
    prove coordinate(a₁: ℍ) : ‖a₁, b₂, c₃, d₄‖² ≥ 0
    prove product : ⟨a,b⟩ = Re (a·b) + Im(b)
    prove primes : P₃ ≠ P₅
    prove prime_bound : Re(P₇) ≤ Re(h₁)
    refute a·b = b·a # order₉
  }`],
  ["matches and refute with big rationals", `category Exact @ U₀ {
    const BIG = 100000000000000000000000000000000000000
    obs EXPECTED = BIG / 3 ± 0.01
    obs FLOOR ≥ 7/13
    obs CEILING ≤ 7/13
    math third(x) = x ÷ 3
    third(BIG) + 0.009 matches EXPECTED
    refute third(BIG) + 0.011 matches EXPECTED
    7/13 matches FLOOR
    7/13 matches CEILING
  }`],
  ["failed and invalid matches", `obs TARGET = 1/3
  1/2 matches TARGET
  refute 1/3 matches TARGET
  5 matches MISSING
  1/0 matches TARGET
  unknown(2) matches TARGET
  2^-2 matches TARGET`],
  ["IO streams and string escapes", String.raw`region BUF: u8[32]
  fn main() [Ram, In, Out] → u64 {
    let count = sys.in(&BUF, 32)
    if count > 0 {
      sys.out(&BUF, count)
    } else {
      sys.out_str("nothing # { \"quoted\" }\n")
    }
    0
  }`],
  ["classic fn marker exclusion", `# const
  const MAGIC = 3
  fn main() { return 0 }`],
  ["multiline classic fn marker exclusion", `const MAGIC = 3
  fn
  main (
    args
  )
  { return 0 }`],
  ["Unicode whitespace around matches", "obs TARGET = 3\n3\u00a0matches\u2009TARGET"],
  ["malformed struct", "struct Box { invalid field }"],
  ["unclosed category", "category Open @ U₀ {\n  math square(x) = x²"],
];

try {
  const binary = compile(path.join(root, "plugins/n1/server/n1_chalkboard.n"), "n1-chalkboard",
    path.join(root, "plugins/n1/server/n1_chalkboard_cli.n"));
  const repoFiles = ["nc/demos/n1_hurwitz_ledger.n", "nc/demos/showcase.n", "nc/ftn/FTN.n"];
  const fixtures = repoFiles.map((file) => [file, path.join(root, file)]);
  for (const [label, source] of cases) {
    const file = path.join(scratch, `case-${fixtures.length}.n`);
    fs.writeFileSync(file, `${source}\n`);
    fixtures.push([label, file]);
  }
  for (const [label, file] of fixtures) {
    const source = fs.readFileSync(file, "utf8");
    const results = commands.map((command) => {
      const result = run(binary, [command, file]);
      assert.deepEqual(result, expected(command, source), `${label}: ${command}`);
      return result;
    });
    console.log(`PASS ${label} (is-chalkboard=${results[0].stdout.trim()}, guards exit=${results[1].status})`);
  }
  const ledger = fixtures[0][1];
  const stdin = fs.readFileSync(ledger, "utf8");
  for (const command of commands) {
    const env = { ...process.env, N1_CHUNK_SIZE: "3" };
    assert.deepEqual(run(binary, [command, "-"], { input: stdin, env }), expected(command, stdin), `stdin: ${command}`);
  }
  console.log(`PARITY: ${fixtures.length} files, ${commands.length} commands each, plus all four stdin commands`);

  const proof = path.join(scratch, "ledger-proof.n");
  fs.writeFileSync(proof, requireSuccess(run(binary, ["lower-nc", ledger]), "lower-nc ledger"));
  const checked = requireSuccess(run(nc, ["check", proof]), "nc check ledger proof");
  const summary = checked.match(/^KERNEL SUMMARY: .* 0 unexpected failures\.$/m);
  assert.ok(summary, checked);
  console.log(summary[0]);

  const io = path.join(scratch, "ledger-io.n");
  fs.writeFileSync(io, requireSuccess(run(binary, ["lower-uio", ledger]), "lower-uio ledger"));
  const ioBinary = compile(io, "ledger-io");
  const env = { ...process.env, N1_DISK_FILE: path.join(scratch, "ledger.disk") };
  const fresh = requireSuccess(run(ioBinary, [], { env }), "fresh ledger");
  assert.match(fresh, /committed gen=2 norm_acc=131 cube\(3\)=27/);
  const crash = run(ioBinary, [], { env: { ...env, N1_CRASH_AFTER_WRITES: "1" } });
  assert.equal(crash.status, 99, crash.stdout + crash.stderr);
  assert.match(crash.stderr, /POWER_LOSS/);
  const recovered = requireSuccess(run(ioBinary, [], { env }), "ledger recovery");
  assert.match(recovered, /recovered gen=2 txs=2 norm_acc=131/);
  assert.match(recovered, /committed gen=3 norm_acc=182/);
  process.stdout.write(fresh + crash.stderr + recovered);

  const echo = path.join(scratch, "echo-io.n");
  const echoSource = `region BUF: u8[16]
  fn main() [Ram, In, Out] → u64 {
    let n = io.in(&BUF, 16)
    if n > 0 {
      io.out(&BUF, n)
      return main()
    }
    0
  }`;
  assert.equal(requireSuccess(run(binary, ["guards"], { input: echoSource }), "io alias guards"), "");
  fs.writeFileSync(echo, requireSuccess(run(binary, ["lower-uio"], { input: echoSource }), "lower-uio echo"));
  const echoBinary = compile(echo, "echo-io");
  const echoed = requireSuccess(run(echoBinary, [], { input: "partial reads\n", env: { ...env, N1_CHUNK_SIZE: "3" } }), "echo IO");
  assert.equal(echoed, "partial reads\n");
  console.log("PASS io.in/io.out aliases and recursive main");
} finally {
  fs.rmSync(scratch, { recursive: true, force: true });
}
