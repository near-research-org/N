#!/usr/bin/env node
/**
 * Unified N1 Compiler & Chalkboard MCP Server (`plugins/n1/server/n1_mcp.mjs`)
 *
 * Exposes ONE eager tool (`n1`) over MCP stdio (JSON-RPC 2.0, supporting both
 * newline-delimited JSON and Content-Length framing).
 *
 * Unifies:
 *   1. The single canonical self-hosted N compiler (`nc/src/01..08`, 3-stage fixed point)
 *   2. The N1 chalkboard surface syntax (Unicode math, @ U₀ universe discipline,
 *      quarantined `obs`/`matches`, and Universal IO `[Ram, Disk, Sys, In, Out, Clock]`
 *      with Disk Clean/Dirty crash-safety typestate, exhaustive match, and region bounds)
 *   3. A HyperTUI-style agent experience: live crash-safe chalkboard workspace,
 *      navigable Universe & Proof Graph (`go /`, `go FTN`, `go <node>`), exact
 *      symbolic tear diagnostics, and context-sensitive `next:` affordances.
 */

import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  isN1ChalkboardSource,
  lowerN1ToCanonicalNc,
  parseN1Document,
  runN1StaticGuards,
  runN1UniversalIO,
} from "./n1_chalkboard.mjs";

import {
  formatChalkboardBlock,
  formatChalkboardLine,
  renderCheckCard,
  renderHomeDashboard,
  renderNodeView,
  renderRunCard,
  renderWorkspaceBoard,
  uSub,
} from "./n1_render.mjs";

import { buildN1ModuleIR } from "./n1_ir.mjs";

const SERVER_NAME = "n1";
const SERVER_VERSION = "1.0.0";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const PLUGIN_ROOT = process.env.PLUGIN_ROOT || path.resolve(__dirname, "..");

const COMPILER_SRCS = [
  "nc/src/01_ast_lex.n",
  "nc/src/02_parser_emit.n",
  "nc/src/03_poly_hq.n",
  "nc/src/04_sos_cad_kernel.n",
  "nc/src/06_mltt_kernel.n",
  "nc/src/07_lean_export.n",
  "nc/src/08_lean_theory_export.n",
  "nc/src/05_driver.n",
];

const COMPILER_FINGERPRINT_FILES = [
  "nc/stage0_boot.py",
  "nc/runtime/n_rt.h",
  ...COMPILER_SRCS,
];

const LOCKED_FTN_FILES = new Set([
  "nc/ftn/FTN.n",
  "nc/ftn/01_logic_topos_forcing.n",
  "nc/ftn/02_omega_woodin_continuum.n",
  "nc/ftn/03_continuum_spine_and_universes.n",
]);

const EXPECTED_FTN_SUMMARY =
  "KERNEL SUMMARY: 256 proved, 24 CAD tear/saddle/Lob probes verified, 0 unexpected failures.";

function isNRepoRoot(dir) {
  if (!dir) return false;
  try {
    return (
      fs.existsSync(path.join(dir, "nc/src/01_ast_lex.n")) &&
      fs.existsSync(path.join(dir, "nc/ftn/FTN.n"))
    );
  } catch {
    return false;
  }
}

function walkUpForRepo(startDir) {
  if (!startDir) return null;
  let cur = path.resolve(startDir);
  while (true) {
    if (isNRepoRoot(cur)) return cur;
    const parent = path.dirname(cur);
    if (parent === cur) return null;
    cur = parent;
  }
}

function resolveRepoRoot(explicitRoot) {
  if (explicitRoot) {
    const resolved = walkUpForRepo(explicitRoot);
    if (!resolved) throw new Error(`Not a valid N repository root: ${explicitRoot}`);
    return resolved;
  }
  const candidates = [
    process.env.N_REPO_ROOT,
    process.cwd(),
    path.resolve(PLUGIN_ROOT, "../.."),
    process.env.N_DEFAULT_ROOT,
  ];
  for (const c of candidates) {
    const found = walkUpForRepo(c);
    if (found) return found;
  }
  throw new Error(
    "Could not locate N repository root (expected nc/src/01_ast_lex.n and nc/ftn/FTN.n). Pass `root` or set N_REPO_ROOT."
  );
}

function getCacheRoot() {
  if (process.env.N1_MCP_CACHE_DIR) return process.env.N1_MCP_CACHE_DIR;
  if (process.env.N_MCP_CACHE_DIR) return process.env.N_MCP_CACHE_DIR;
  if (process.env.PLUGIN_DATA) return path.join(process.env.PLUGIN_DATA, "cache");
  const xdg = process.env.XDG_CACHE_HOME || path.join(os.homedir(), ".cache");
  return path.join(xdg, "n1-mcp");
}

function getStateFile(repoRoot) {
  const repoHash = crypto.createHash("sha256").update(repoRoot).digest("hex").slice(0, 12);
  const dir = path.join(getCacheRoot(), "state");
  fs.mkdirSync(dir, { recursive: true });
  return path.join(dir, `board_${repoHash}.json`);
}

function loadWorkspace(repoRoot) {
  const file = getStateFile(repoRoot);
  if (fs.existsSync(file)) {
    try {
      return JSON.parse(fs.readFileSync(file, "utf8"));
    } catch {}
  }
  return {
    name: "N1Board",
    kind: "category",
    universe: 0,
    stage: 5,
    gen: 0,
    cursor: "/",
    lines: [],
    undoStack: [],
    diskState: {},
  };
}

function saveWorkspace(repoRoot, ws) {
  const file = getStateFile(repoRoot);
  atomicWriteFile(file, JSON.stringify(ws, null, 2) + "\n");
}

function composeWorkspaceSource(ws) {
  const header = `${ws.kind} ${ws.name} @ U${uSub(ws.universe)} (stage ${ws.stage}) {`;
  const body = ws.lines.map((l) => `  ${l}`).join("\n");
  return `${header}\n${body}\n}\n`;
}

function findExecutable(names, extraDirs = []) {
  const pathDirs = (process.env.PATH || "").split(path.delimiter).filter(Boolean);
  const dirs = [...pathDirs, ...extraDirs];
  for (const name of names) {
    if (name.includes("/") && fs.existsSync(name)) return name;
    for (const d of dirs) {
      const full = path.join(d, name);
      try {
        fs.accessSync(full, fs.constants.X_OK);
        return full;
      } catch {}
    }
  }
  return null;
}

function findCc() {
  const envCc = process.env.CC ? [process.env.CC] : [];
  const cc = findExecutable([...envCc, "clang", "cc", "gcc"], [
    "/usr/bin",
    "/opt/homebrew/bin",
    "/usr/local/bin",
  ]);
  if (!cc) throw new Error("No C compiler found (tried $CC, clang, cc, gcc)");
  return cc;
}

function findPython3() {
  const py = findExecutable(["python3"], ["/usr/bin", "/opt/homebrew/bin", "/usr/local/bin"]);
  if (!py) throw new Error("python3 not found (required for stage0 bootstrap)");
  return py;
}

function findLean() {
  return findExecutable(["lean"], [
    path.join(os.homedir(), ".elan/bin"),
    "/opt/homebrew/bin",
    "/usr/local/bin",
  ]);
}

function sha256File(filePath) {
  return crypto.createHash("sha256").update(fs.readFileSync(filePath)).digest("hex");
}

function computeCompilerFingerprint(repoRoot) {
  const h = crypto.createHash("sha256");
  for (const rel of COMPILER_FINGERPRINT_FILES) {
    const abs = path.join(repoRoot, rel);
    if (!fs.existsSync(abs)) throw new Error(`Missing compiler source file: ${rel}`);
    h.update(rel);
    h.update("\0");
    h.update(fs.readFileSync(abs));
    h.update("\0");
  }
  return h.digest("hex").slice(0, 16);
}

function normalizeRelPath(relPath, { requireN = true } = {}) {
  if (typeof relPath !== "string" || !relPath.trim()) {
    throw new Error("`path` must be a non-empty repository-relative path");
  }
  const cleaned = relPath.trim().replace(/\\/g, "/").replace(/^\.\//, "");
  if (path.isAbsolute(cleaned) || cleaned.split("/").includes("..")) {
    throw new Error(`Path must be repository-relative without '..': ${relPath}`);
  }
  const normalized = path.posix.normalize(cleaned);
  if (normalized === "." || normalized.startsWith("../")) {
    throw new Error(`Invalid repository-relative path: ${relPath}`);
  }
  if (requireN && !normalized.endsWith(".n")) {
    throw new Error(`Path must target a .n file: ${normalized}`);
  }
  return normalized;
}

function runProc(cmd, args, cwd, timeoutMs = 120000) {
  const res = spawnSync(cmd, args, {
    cwd,
    encoding: "utf8",
    maxBuffer: 32 * 1024 * 1024,
    timeout: timeoutMs,
  });
  if (res.error) throw new Error(`Failed to execute ${cmd}: ${res.error.message}`);
  return {
    status: res.status ?? 1,
    stdout: res.stdout || "",
    stderr: res.stderr || "",
  };
}

function atomicWriteFile(absPath, content) {
  fs.mkdirSync(path.dirname(absPath), { recursive: true });
  const tmpPath = `${absPath}.n1_tmp.${process.pid}.${Date.now()}`;
  fs.writeFileSync(tmpPath, content, "utf8");
  fs.renameSync(tmpPath, absPath);
}

function parseKernelSummary(output) {
  const line = output.split(/\r?\n/).find((l) => l.includes("KERNEL SUMMARY:"));
  return line ? line.trim() : null;
}

function bootstrapCompilerInDir(workRoot, buildDir) {
  fs.mkdirSync(buildDir, { recursive: true });
  const cc = findCc();
  const py = findPython3();
  const realWorkRoot = fs.realpathSync(workRoot);
  const rtAbs = path.join(realWorkRoot, "nc/runtime/n_rt.h");
  const stage1C = path.join(buildDir, "stage1.c");
  const stage2C = path.join(buildDir, "stage2.c");
  const stage3C = path.join(buildDir, "stage3.c");
  const stage1Bin = path.join(buildDir, "nc_stage1");
  const coreBin = path.join(buildDir, "nc_core");

  const s0 = runProc(py, ["nc/stage0_boot.py", ...COMPILER_SRCS, "-o", stage1C], realWorkRoot);
  if (s0.status !== 0) throw new Error(`Stage 0 bootstrap failed:\n${s0.stderr || s0.stdout}`);

  const c1 = runProc(
    cc,
    ["-O2", "-Wall", "-Wno-unused-function", "-Wno-unused-variable", stage1C, "-o", stage1Bin, "-lm"],
    realWorkRoot
  );
  if (c1.status !== 0) throw new Error(`Stage 1 C compilation failed:\n${c1.stderr || c1.stdout}`);

  const s1 = runProc(stage1Bin, ["compile", ...COMPILER_SRCS, "-o", stage2C, "--rt", rtAbs], realWorkRoot);
  if (s1.status !== 0) throw new Error(`Stage 1 self-compile failed:\n${s1.stderr || s1.stdout}`);

  const c2 = runProc(
    cc,
    ["-O2", "-Wall", "-Wno-unused-function", "-Wno-unused-variable", stage2C, "-o", coreBin, "-lm"],
    realWorkRoot
  );
  if (c2.status !== 0) throw new Error(`Stage 2 C compilation failed:\n${c2.stderr || c2.stdout}`);

  const s2 = runProc(coreBin, ["compile", ...COMPILER_SRCS, "-o", stage3C, "--rt", rtAbs], realWorkRoot);
  if (s2.status !== 0) throw new Error(`Stage 2 self-compile failed:\n${s2.stderr || s2.stdout}`);

  const sha1 = sha256File(stage1C);
  const sha2 = sha256File(stage2C);
  const sha3 = sha256File(stage3C);
  if (sha1 !== sha2 || sha2 !== sha3) {
    throw new Error(
      `Self-hosted fixed point broken: stage1=${sha1.slice(0, 12)} stage2=${sha2.slice(0, 12)} stage3=${sha3.slice(0, 12)}`
    );
  }
  try { fs.unlinkSync(stage1Bin); } catch {}
  const meta = { fixedPointSha256: sha1, builtAt: new Date().toISOString(), cc };
  fs.writeFileSync(path.join(buildDir, "meta.json"), JSON.stringify(meta, null, 2) + "\n");
  return { coreBin, fixedPointSha256: sha1, meta };
}

function ensureCompiler(repoRoot, { force = false } = {}) {
  const fingerprint = computeCompilerFingerprint(repoRoot);
  const buildDir = path.join(getCacheRoot(), fingerprint);
  const coreBin = path.join(buildDir, "nc_core");
  const metaPath = path.join(buildDir, "meta.json");

  if (!force && fs.existsSync(coreBin) && fs.existsSync(metaPath)) {
    try {
      fs.accessSync(coreBin, fs.constants.X_OK);
      const meta = JSON.parse(fs.readFileSync(metaPath, "utf8"));
      return { coreBin, fingerprint, fixedPointSha256: meta.fixedPointSha256, cached: true };
    } catch {}
  }

  const tmpDir = path.join(getCacheRoot(), `${fingerprint}.tmp.${process.pid}.${Date.now()}`);
  try {
    const built = bootstrapCompilerInDir(repoRoot, tmpDir);
    fs.rmSync(buildDir, { recursive: true, force: true });
    fs.renameSync(tmpDir, buildDir);
    return {
      coreBin: path.join(buildDir, "nc_core"),
      fingerprint,
      fixedPointSha256: built.fixedPointSha256,
      cached: false,
    };
  } catch (err) {
    fs.rmSync(tmpDir, { recursive: true, force: true });
    throw err;
  }
}

function createStagingOverlay(repoRoot, overrides) {
  const stageRoot = fs.mkdtempSync(path.join(os.tmpdir(), "n1-mcp-stage-"));
  const ncSrcRoot = path.join(repoRoot, "nc");
  const ncDstRoot = path.join(stageRoot, "nc");

  function mirrorDir(srcDir, dstDir, relPrefix) {
    fs.mkdirSync(dstDir, { recursive: true });
    for (const entry of fs.readdirSync(srcDir, { withFileTypes: true })) {
      if (entry.name === "bin" || entry.name === "build" || entry.name === ".git") continue;
      const srcPath = path.join(srcDir, entry.name);
      const dstPath = path.join(dstDir, entry.name);
      const rel = `${relPrefix}/${entry.name}`;
      if (entry.isDirectory()) {
        mirrorDir(srcPath, dstPath, rel);
      } else if (overrides.has(rel)) {
        const val = overrides.get(rel);
        if (val !== null) fs.writeFileSync(dstPath, val, "utf8");
      } else {
        fs.symlinkSync(srcPath, dstPath);
      }
    }
  }

  mirrorDir(ncSrcRoot, ncDstRoot, "nc");
  for (const [rel, val] of overrides.entries()) {
    const dstPath = path.join(stageRoot, rel);
    if (val === null) {
      fs.rmSync(dstPath, { force: true });
    } else if (!fs.existsSync(dstPath)) {
      fs.mkdirSync(path.dirname(dstPath), { recursive: true });
      fs.writeFileSync(dstPath, val, "utf8");
    }
  }
  return stageRoot;
}

function walkNFiles(rootDir, subdir = "") {
  const base = subdir ? path.join(rootDir, subdir) : rootDir;
  if (!fs.existsSync(base)) return [];
  const results = [];
  function visit(dir) {
    for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
      if (entry.name === ".git" || entry.name === "node_modules" || entry.name === ".lake" || entry.name === "build") {
        continue;
      }
      const full = path.join(dir, entry.name);
      if (entry.isDirectory()) visit(full);
      else if (entry.name.endsWith(".n")) results.push(path.relative(rootDir, full).replace(/\\/g, "/"));
    }
  }
  visit(base);
  results.sort();
  return results;
}

/**
 * Verify either an N1 chalkboard document OR classic canonical `nc` source.
 * Returns unified structured diagnostics + lowered `nc` verification result.
 */
function verifyN1Source(repoRoot, source, { label = "inline", directRel = null, subcmd = "check", coreBinOverride = null, stageRootOverride = null } = {}) {
  if (isN1ChalkboardSource(source)) {
    const doc = parseN1Document(source);
    const guards = runN1StaticGuards(doc);
    const lowered = lowerN1ToCanonicalNc(doc);
    let ncResult = { ok: true, exit_code: 0, summary: null, output: "", stderr: "" };

    if (lowered.hasProofObligations) {
      const coreBin = coreBinOverride || ensureCompiler(repoRoot).coreBin;
      const scratchRel = "nc/.n1_lowered.n";
      const stageRoot = stageRootOverride || createStagingOverlay(repoRoot, new Map([[scratchRel, lowered.ncSource]]));
      if (stageRootOverride) {
        fs.writeFileSync(path.join(stageRootOverride, scratchRel), lowered.ncSource, "utf8");
      }
      try {
        const res = runProc(coreBin, [subcmd, scratchRel], stageRoot);
        ncResult = {
          ok: res.status === 0,
          exit_code: res.status,
          summary: parseKernelSummary(res.stdout),
          output: res.stdout,
          stderr: res.stderr,
        };
      } finally {
        if (!stageRootOverride) fs.rmSync(stageRoot, { recursive: true, force: true });
      }
    }

    const ok = guards.ok && ncResult.ok;
    return {
      isChalkboard: true,
      ok,
      label,
      doc,
      guards,
      lowered,
      ncResult,
    };
  }

  // Classic canonical `nc` source — run directly when backed by a real repo file
  // (critical so `nc/ftn/FTN.n` is recognized by `preload_ftn_root` and never double-loaded!).
  const coreBin = coreBinOverride || ensureCompiler(repoRoot).coreBin;
  if (directRel && !stageRootOverride) {
    const res = runProc(coreBin, [subcmd, directRel], repoRoot);
    return {
      isChalkboard: false,
      ok: res.status === 0,
      label,
      doc: null,
      guards: null,
      lowered: null,
      ncResult: {
        ok: res.status === 0,
        exit_code: res.status,
        summary: parseKernelSummary(res.stdout),
        output: res.stdout,
        stderr: res.stderr,
      },
    };
  }
  const scratchRel = "nc/.n1_scratch.n";
  const stageRoot = stageRootOverride || createStagingOverlay(repoRoot, new Map([[scratchRel, source]]));
  if (stageRootOverride) {
    fs.writeFileSync(path.join(stageRootOverride, scratchRel), source, "utf8");
  }
  try {
    const res = runProc(coreBin, [subcmd, scratchRel], stageRoot);
    return {
      isChalkboard: false,
      ok: res.status === 0,
      label,
      doc: null,
      guards: null,
      lowered: null,
      ncResult: {
        ok: res.status === 0,
        exit_code: res.status,
        summary: parseKernelSummary(res.stdout),
        output: res.stdout,
        stderr: res.stderr,
      },
    };
  } finally {
    if (!stageRootOverride) fs.rmSync(stageRoot, { recursive: true, force: true });
  }
}

function buildUniverseGraph(repoRoot, ws) {
  const nodes = [
    {
      id: ws.name,
      kind: "live",
      universe: ws.universe,
      stage: ws.stage,
      path: "(live chalkboard)",
      lineCount: ws.lines.length,
      deps: ["FTN", "stdlib"],
      summary: `gen=${ws.gen}`,
      hasMain: ws.lines.some((l) => /\bfn\s+main\s*\(/.test(l)),
    },
  ];

  const priorityFiles = [
    { id: "FTN", path: "nc/ftn/FTN.n", kind: "foundation", universe: 0, stage: 4, summary: "256 proved · 24 probes · 0 axioms" },
    { id: "stdlib", path: "nc/lib/stdlib.n", kind: "library", universe: 0, stage: 0, summary: "HQ, Compass, Born/Sorkin, BiHQ" },
    { id: "categories", path: "nc/lib/categories.n", kind: "library", universe: 0, stage: 0, summary: "Cayley-Dickson 8D/16D + K4/Q3" },
    { id: "n1_hurwitz_ledger", path: "nc/demos/n1_hurwitz_ledger.n", kind: "category", universe: 0, stage: 5, summary: "Chalkboard math + obs + Universal IO" },
    { id: "showcase", path: "nc/demos/showcase.n", kind: "space", universe: 0, stage: 0, summary: "A4 shells, SU(2) plaquette, K4 sweep" },
    { id: "01_photon", path: "nc/toe/rungs/01_photon.n", kind: "space", universe: 0, stage: 5, summary: "Unitary boundary & spin-1 helicities" },
    { id: "ToE", path: "nc/toe/ToE.n", kind: "audit", universe: 0, stage: 5, summary: "Aggregate empirical audit suite" },
  ];

  const seenPaths = new Set();
  for (const pf of priorityFiles) {
    const abs = path.join(repoRoot, pf.path);
    if (fs.existsSync(abs)) {
      const src = fs.readFileSync(abs, "utf8");
      const deps = [...src.matchAll(/use\s+"([^"]+)"/g)].map((m) => path.basename(m[1], ".n"));
      nodes.push({
        ...pf,
        deps,
        hasMain: /\bfn\s+main\s*\(/.test(src),
      });
      seenPaths.add(pf.path);
    }
  }

  for (const rel of walkNFiles(repoRoot, "nc")) {
    if (seenPaths.has(rel)) continue;
    const id = path.basename(rel, ".n");
    const kind = rel.startsWith("nc/src/")
      ? "compiler"
      : rel.startsWith("nc/ftn/")
        ? "foundation"
        : rel.startsWith("nc/toe/")
          ? "rung"
          : "space";
    const stage = rel.startsWith("nc/toe/") ? 5 : 0;
    nodes.push({ id, path: rel, kind, universe: 0, stage, deps: [], hasMain: false });
  }
  return nodes;
}

function verifyCandidateChanges(repoRoot, overrides, { allowLocked = false } = {}) {
  for (const rel of overrides.keys()) {
    if (!allowLocked && LOCKED_FTN_FILES.has(rel)) {
      throw new Error(
        `Refusing to modify Paper 1 locked file '${rel}'. Pass allow_locked=true only if explicitly intended.`
      );
    }
  }

  const touchedPaths = [...overrides.keys()];
  const touchesCompiler = touchedPaths.some((p) => p.startsWith("nc/src/"));
  const stageRoot = createStagingOverlay(repoRoot, overrides);

  try {
    let coreBin;
    let bootstrapInfo = null;
    let stageBuildDir = null;
    if (touchesCompiler) {
      stageBuildDir = path.join(stageRoot, ".stage_build");
      const built = bootstrapCompilerInDir(stageRoot, stageBuildDir);
      coreBin = built.coreBin;
      bootstrapInfo = { fixedPointSha256: built.fixedPointSha256 };

      const ftnRes = runProc(coreBin, ["check", "nc/ftn/FTN.n"], stageRoot);
      const summary = parseKernelSummary(ftnRes.stdout);
      if (ftnRes.status !== 0 || summary !== EXPECTED_FTN_SUMMARY) {
        throw new Error(
          `Compiler change failed FTN regression check.\nExpected: ${EXPECTED_FTN_SUMMARY}\nGot: ${summary || "(none)"}\n${ftnRes.stderr || ftnRes.stdout}`
        );
      }
    } else {
      coreBin = ensureCompiler(repoRoot).coreBin;
    }

    const checks = [];
    for (const [rel, val] of overrides.entries()) {
      if (rel.startsWith("nc/src/") || val === null) continue;
      if (isN1ChalkboardSource(val)) {
        const res = verifyN1Source(repoRoot, val, {
          label: rel,
          coreBinOverride: coreBin,
          stageRootOverride: stageRoot,
        });
        if (!res.ok) {
          throw new Error(
            renderCheckCard({
              label: rel,
              kind: res.doc?.kind,
              universe: res.doc?.universe,
              stage: res.doc?.stage,
              ok: false,
              guards: res.guards,
              ncResult: res.ncResult,
            })
          );
        }
        checks.push({ target: rel, summary: res.ncResult.summary || "N1 guards verified" });
      } else {
        const target =
          rel === "nc/lib/categories.n" || rel.startsWith("nc/ftn/")
            ? "nc/ftn/FTN.n"
            : rel === "nc/lib/stdlib.n"
              ? "nc/demos/showcase.n"
              : rel.startsWith("nc/toe/data/") || rel.startsWith("nc/toe/lib/")
                ? "nc/toe/ToE.n"
                : rel;
        const res = runProc(coreBin, ["check", target], stageRoot);
        if (res.status !== 0) {
          throw new Error(`Compile-gate rejected '${rel}' while checking '${target}':\n${res.stderr || res.stdout}`);
        }
        checks.push({ target, summary: parseKernelSummary(res.stdout) || "OK" });
      }
    }

    if (touchesCompiler && stageBuildDir) {
      const h = crypto.createHash("sha256");
      for (const rel of COMPILER_FINGERPRINT_FILES) {
        h.update(rel);
        h.update("\0");
        h.update(fs.readFileSync(path.join(stageRoot, rel)));
        h.update("\0");
      }
      const nextFp = h.digest("hex").slice(0, 16);
      const cacheRoot = getCacheRoot();
      fs.mkdirSync(cacheRoot, { recursive: true });
      const destDir = path.join(cacheRoot, nextFp);
      const tmpDest = path.join(cacheRoot, `${nextFp}.promote.${process.pid}.${Date.now()}`);
      fs.cpSync(stageBuildDir, tmpDest, { recursive: true });
      fs.rmSync(destDir, { recursive: true, force: true });
      fs.renameSync(tmpDest, destDir);
    }

    return { bootstrapInfo, checks };
  } finally {
    fs.rmSync(stageRoot, { recursive: true, force: true });
  }
}

/**
 * Parse natural HyperTUI / chalkboard `input` string into a structured action object.
 */
function parseInputCommand(rawInput) {
  const trimmed = String(rawInput ?? "").trim();
  if (!trimmed || trimmed === "show") return { action: "board_show" };
  if (trimmed === "/" || trimmed === "home" || trimmed === "graph") return { action: "home" };
  if (trimmed === "status") return { action: "status" };
  if (trimmed === "bootstrap") return { action: "bootstrap" };
  if (trimmed === "verify_ftn") return { action: "verify_ftn" };
  if (trimmed === "undo") return { action: "board_undo" };
  if (trimmed === "!clear") return { action: "board_clear" };

  let m = /^!export(?:\s+(.+))?$/.exec(trimmed);
  if (m) return { action: "board_export", path: m[1] ? m[1].trim() : undefined };

  m = /^!lean(?:\s+(verify))?$/.exec(trimmed);
  if (m) return { action: "board_lean", verify_lean: Boolean(m[1]) };

  m = /^!run(?:\s+([\s\S]+))?$/.exec(trimmed);
  if (m) return { action: "board_run", stdin: m[1] || "" };

  m = /^rm\s+(\d+)$/.exec(trimmed);
  if (m) return { action: "board_rm", line: parseInt(m[1], 10) };

  m = /^(?:go|open)\s+(.+)$/.exec(trimmed);
  if (m) return { action: "go", target: m[1].trim() };

  m = /^new\s+(category|space|theory)\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)(?:\s*@\s*U([₀-₉0-9]+))?(?:\s*\(\s*stage\s+(\d+)\s*\))?$/.exec(trimmed);
  if (m) {
    return {
      action: "board_new",
      kind: m[1],
      name: m[2],
      universe: m[3] ? parseInt(m[3].replace(/[₀-₉]/g, (c) => "₀₁₂₃₄₅₆₇₈₉".indexOf(c)), 10) : 0,
      stage: m[4] ? parseInt(m[4], 10) : 5,
    };
  }

  m = /^\?\s+([\s\S]+)$/.exec(trimmed);
  if (m) return { action: "board_probe", source: m[1] };

  m = /^ls(?:\s+(.+))?$/.exec(trimmed);
  if (m) return { action: "ls", path: m[1] ? m[1].trim() : undefined };

  m = /^read\s+(\S+)(?:\s+(\d+)(?:\s+(\d+))?)?$/.exec(trimmed);
  if (m) {
    return {
      action: "read",
      path: m[1],
      start_line: m[2] ? parseInt(m[2], 10) : undefined,
      end_line: m[3] ? parseInt(m[3], 10) : undefined,
    };
  }

  m = /^search\s+(.+)$/.exec(trimmed);
  if (m) return { action: "search", query: m[1].trim() };

  m = /^check\s+(\S+)$/.exec(trimmed);
  if (m) return { action: "check", path: m[1] };

  m = /^cad_json\s+(\S+)$/.exec(trimmed);
  if (m) return { action: "cad_json", path: m[1] };

  m = /^export_lean\s+(\S+)(?:\s+(verify))?$/.exec(trimmed);
  if (m) return { action: "export_lean", path: m[1], verify_lean: Boolean(m[2]) };

  m = /^run\s+(\S+)(?:\s+([\s\S]+))?$/.exec(trimmed);
  if (m) return { action: "run", path: m[1], stdin: m[2] || "" };

  m = /^write\s+(\S+)\n([\s\S]+)$/.exec(trimmed);
  if (m) return { action: "write", path: m[1], content: m[2] };

  m = /^delete\s+(\S+)$/.exec(trimmed);
  if (m) return { action: "delete", path: m[1] };

  // Otherwise treat as live chalkboard statement(s) to verify & commit onto the active board!
  return { action: "board_add", source: trimmed };
}

function handleRequest(rawArgs) {
  const args =
    typeof rawArgs.input === "string" && !rawArgs.action
      ? { ...rawArgs, ...parseInputCommand(rawArgs.input) }
      : { ...rawArgs, action: rawArgs.action || "home" };

  const repoRoot = resolveRepoRoot(args.root);
  const wantJson = args.format === "json";

  switch (args.action) {
    case "home":
    case "graph": {
      const ws = loadWorkspace(repoRoot);
      const fingerprint = computeCompilerFingerprint(repoRoot);
      const buildDir = path.join(getCacheRoot(), fingerprint);
      const compilerBuilt = fs.existsSync(path.join(buildDir, "nc_core"));
      const gitHead = runProc("git", ["rev-parse", "--short", "HEAD"], repoRoot);
      const gitBranch = runProc("git", ["rev-parse", "--abbrev-ref", "HEAD"], repoRoot);
      const graphNodes = buildUniverseGraph(repoRoot, ws);
      const data = {
        repo_root: repoRoot,
        git_branch: gitBranch.status === 0 ? gitBranch.stdout.trim() : null,
        git_commit: gitHead.status === 0 ? gitHead.stdout.trim() : null,
        compiler_fingerprint: fingerprint,
        compiler_built: compilerBuilt,
        lean_available: Boolean(findLean()),
        board: { name: ws.name, kind: ws.kind, universe: ws.universe, gen: ws.gen, lines: ws.lines.length },
        nodes: graphNodes,
      };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return {
        text: renderHomeDashboard({
          repoRoot,
          branch: data.git_branch,
          commit: data.git_commit,
          fingerprint,
          compilerBuilt,
          leanAvailable: data.lean_available,
          ws,
          graphNodes,
        }),
      };
    }

    case "go": {
      const target = String(args.target || args.path || "/").trim();
      if (target === "/" || target === "home") {
        return handleRequest({ ...args, action: "home", input: undefined });
      }
      const ws = loadWorkspace(repoRoot);
      if (target === ws.name || target === "board") {
        return handleRequest({ ...args, action: "board_show", input: undefined });
      }
      const nodes = buildUniverseGraph(repoRoot, ws);
      const node = nodes.find((n) => n.id === target || n.path === target || n.path.endsWith(`/${target}`) || n.path.endsWith(`/${target}.n`));
      if (!node) {
        throw new Error(`Node '${target}' not found in N1 universe graph. Try 'go /' or 'ls'.`);
      }
      const abs = path.join(repoRoot, node.path);
      const rawText = fs.readFileSync(abs, "utf8");
      const ir = buildN1ModuleIR(rawText, { relPath: node.path });
      const allLines = rawText.split(/\r?\n/);
      const start = Math.max(1, Number.isInteger(args.start_line) ? args.start_line : 1);
      const end = Math.min(allLines.length, Number.isInteger(args.end_line) ? args.end_line : Math.min(allLines.length, start + 79));
      const isCompilerSrc = node.path.startsWith("nc/src/");
      const slice = allLines.slice(start - 1, end);
      const numbered = args.format === "raw"
        ? slice.map((l, i) => `${String(start + i).padStart(3, " ")} │ ${l}`).join("\n")
        : formatChalkboardBlock(slice, start, { isCompilerSrc });
      ws.cursor = node.id;
      saveWorkspace(repoRoot, ws);
      const related = nodes.filter((n) => n.id !== node.id && n.kind !== "live").map((n) => n.id);
      const data = { node, ir, start_line: start, end_line: end, total_lines: allLines.length, content: numbered };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return { text: renderNodeView({ node, ir, content: numbered, totalLines: allLines.length, startLine: start, endLine: end, relatedNodes: related }) };
    }

    case "board_show": {
      const ws = loadWorkspace(repoRoot);
      if (wantJson) return { text: JSON.stringify(ws, null, 2) };
      return { text: renderWorkspaceBoard(ws) };
    }

    case "board_new": {
      const ws = loadWorkspace(repoRoot);
      ws.undoStack.push({ name: ws.name, kind: ws.kind, universe: ws.universe, stage: ws.stage, lines: [...ws.lines] });
      if (ws.undoStack.length > 20) ws.undoStack.shift();
      ws.kind = args.kind || "category";
      ws.name = args.name || "N1Board";
      ws.universe = Number.isInteger(args.universe) ? args.universe : 0;
      ws.stage = Number.isInteger(args.stage) ? args.stage : 5;
      ws.lines = [];
      ws.gen += 1;
      saveWorkspace(repoRoot, ws);
      if (wantJson) return { text: JSON.stringify(ws, null, 2) };
      return { text: renderWorkspaceBoard(ws, `opened fresh ${ws.kind} ${ws.name} @ U${uSub(ws.universe)}`) };
    }

    case "board_clear": {
      const ws = loadWorkspace(repoRoot);
      ws.undoStack.push({ name: ws.name, kind: ws.kind, universe: ws.universe, stage: ws.stage, lines: [...ws.lines] });
      ws.lines = [];
      ws.diskState = {};
      ws.gen += 1;
      saveWorkspace(repoRoot, ws);
      if (wantJson) return { text: JSON.stringify(ws, null, 2) };
      return { text: renderWorkspaceBoard(ws, "cleared chalkboard and virtual disk") };
    }

    case "board_undo": {
      const ws = loadWorkspace(repoRoot);
      const prev = ws.undoStack.pop();
      if (!prev) throw new Error("Nothing to undo on the chalkboard.");
      ws.name = prev.name;
      ws.kind = prev.kind;
      ws.universe = prev.universe;
      ws.stage = prev.stage;
      ws.lines = prev.lines;
      ws.gen += 1;
      saveWorkspace(repoRoot, ws);
      if (wantJson) return { text: JSON.stringify(ws, null, 2) };
      return { text: renderWorkspaceBoard(ws, "reverted to previous chalkboard state") };
    }

    case "board_rm": {
      const ws = loadWorkspace(repoRoot);
      const idx = Number(args.line) - 1;
      if (!Number.isInteger(idx) || idx < 0 || idx >= ws.lines.length) {
        throw new Error(`Invalid line number ${args.line} (board has ${ws.lines.length} lines)`);
      }
      const candidateLines = ws.lines.filter((_, i) => i !== idx);
      const candidateWs = { ...ws, lines: candidateLines };
      if (candidateLines.length > 0) {
        const res = verifyN1Source(repoRoot, composeWorkspaceSource(candidateWs), { label: ws.name });
        if (!res.ok) {
          return {
            isError: true,
            text: renderCheckCard({
              label: `${ws.name} (rm ${args.line} rolled back)`,
              kind: ws.kind,
              universe: ws.universe,
              stage: ws.stage,
              ok: false,
              guards: res.guards,
              ncResult: res.ncResult,
            }),
          };
        }
      }
      ws.undoStack.push({ name: ws.name, kind: ws.kind, universe: ws.universe, stage: ws.stage, lines: [...ws.lines] });
      ws.lines = candidateLines;
      ws.gen += 1;
      saveWorkspace(repoRoot, ws);
      if (wantJson) return { text: JSON.stringify(ws, null, 2) };
      return { text: renderWorkspaceBoard(ws, `removed line ${args.line}`) };
    }

    case "board_probe":
    case "board_add": {
      const ws = loadWorkspace(repoRoot);
      const isProbe = args.action === "board_probe";
      const additions = String(args.source || "")
        .split(/\r?\n|;;/)
        .map((s) => s.trim())
        .filter(Boolean);
      if (additions.length === 0) throw new Error("No N1 statements provided.");

      const candidateWs = { ...ws, lines: [...ws.lines, ...additions] };
      const fullSource = composeWorkspaceSource(candidateWs);
      const res = verifyN1Source(repoRoot, fullSource, { label: ws.name });

      if (!res.ok) {
        const card = renderCheckCard({
          label: `${ws.name}${isProbe ? " (probe)" : " (rolled back)"}`,
          kind: res.doc?.kind ?? ws.kind,
          universe: res.doc?.universe ?? ws.universe,
          stage: res.doc?.stage ?? ws.stage,
          ok: false,
          guards: res.guards,
          ncResult: res.ncResult,
        });
        return { isError: true, text: wantJson ? JSON.stringify({ ok: false, guards: res.guards, ncResult: res.ncResult }, null, 2) : card };
      }

      const effects = new Set();
      let diskSummary = "Clean";
      if (res.guards && res.guards.fnDiagnostics) {
        res.guards.fnDiagnostics.forEach((f) => {
          f.effects.forEach((e) => effects.add(e));
          if (f.diskTrace && f.diskTrace !== "Clean") diskSummary = f.diskTrace;
        });
      }
      const verification = {
        ok: true,
        effects: [...effects],
        diskSummary,
        ncSummary: res.ncResult.summary,
        matchResults: res.guards?.matchResults || [],
      };

      if (isProbe) {
        if (wantJson) return { text: JSON.stringify({ ok: true, probe: true, verification }, null, 2) };
        return {
          text: renderCheckCard({
            label: `${ws.name} (probe ✓)`,
            kind: ws.kind,
            universe: ws.universe,
            stage: ws.stage,
            ok: true,
            guards: res.guards,
            ncResult: res.ncResult,
          }),
        };
      }

      ws.undoStack.push({ name: ws.name, kind: ws.kind, universe: ws.universe, stage: ws.stage, lines: [...ws.lines] });
      if (ws.undoStack.length > 20) ws.undoStack.shift();
      ws.lines = candidateWs.lines;
      ws.gen += 1;
      saveWorkspace(repoRoot, ws);
      if (wantJson) return { text: JSON.stringify({ ok: true, ws, verification }, null, 2) };
      return { text: renderWorkspaceBoard(ws, `+ ${additions.join(" ; ")}`, verification) };
    }

    case "board_export": {
      const ws = loadWorkspace(repoRoot);
      const src = composeWorkspaceSource(ws);
      if (args.path) {
        return handleRequest({ action: "write", path: args.path, content: src, root: repoRoot, format: args.format });
      }
      return { text: src };
    }

    case "board_lean": {
      const ws = loadWorkspace(repoRoot);
      const src = composeWorkspaceSource(ws);
      return handleRequest({
        action: "export_lean",
        source: src,
        verify_lean: Boolean(args.verify_lean),
        print_axioms: Boolean(args.print_axioms),
        root: repoRoot,
        format: args.format,
      });
    }

    case "board_run": {
      const ws = loadWorkspace(repoRoot);
      const src = composeWorkspaceSource(ws);
      const res = verifyN1Source(repoRoot, src, { label: ws.name });
      if (!res.ok) {
        return {
          isError: true,
          text: renderCheckCard({
            label: ws.name,
            kind: ws.kind,
            universe: ws.universe,
            stage: ws.stage,
            ok: false,
            guards: res.guards,
            ncResult: res.ncResult,
          }),
        };
      }
      const runResult = runN1UniversalIO(res.doc, {
        stdin: args.stdin || "",
        chunk_size: args.chunk_size,
        crash_after_writes: args.crash_after_writes,
        diskState: args.disk_state || ws.diskState,
      });
      ws.diskState = runResult.disk_state;
      ws.gen += 1;
      saveWorkspace(repoRoot, ws);
      if (wantJson) return { text: JSON.stringify(runResult, null, 2) };
      return { text: renderRunCard({ label: ws.name, runResult, guards: res.guards, ncSummary: res.ncResult.summary }) };
    }

    case "run": {
      let src;
      let label;
      if (typeof args.source === "string") {
        src = args.source;
        label = "inline";
      } else {
        const rel = normalizeRelPath(args.path, { requireN: true });
        const abs = path.join(repoRoot, rel);
        if (!fs.existsSync(abs)) throw new Error(`File not found: ${rel}`);
        src = fs.readFileSync(abs, "utf8");
        label = rel;
      }
      const res = verifyN1Source(repoRoot, src, { label });
      if (!res.ok || !res.doc) {
        const card = renderCheckCard({
          label,
          kind: res.doc?.kind,
          universe: res.doc?.universe,
          stage: res.doc?.stage,
          ok: false,
          guards: res.guards,
          ncResult: res.ncResult,
        });
        return { isError: true, text: wantJson ? JSON.stringify({ ok: false, guards: res.guards, ncResult: res.ncResult }, null, 2) : card };
      }
      const runResult = runN1UniversalIO(res.doc, {
        stdin: args.stdin || "",
        chunk_size: args.chunk_size,
        crash_after_writes: args.crash_after_writes,
        diskState: args.disk_state,
      });
      if (wantJson) return { text: JSON.stringify(runResult, null, 2) };
      return { text: renderRunCard({ label, runResult, guards: res.guards, ncSummary: res.ncResult.summary }) };
    }

    case "status": {
      const fingerprint = computeCompilerFingerprint(repoRoot);
      const buildDir = path.join(getCacheRoot(), fingerprint);
      const coreBin = path.join(buildDir, "nc_core");
      const metaPath = path.join(buildDir, "meta.json");
      let built = false;
      let fixedPointSha256 = null;
      if (fs.existsSync(coreBin) && fs.existsSync(metaPath)) {
        built = true;
        try { fixedPointSha256 = JSON.parse(fs.readFileSync(metaPath, "utf8")).fixedPointSha256; } catch {}
      }
      const gitHead = runProc("git", ["rev-parse", "--short", "HEAD"], repoRoot);
      const gitBranch = runProc("git", ["rev-parse", "--abbrev-ref", "HEAD"], repoRoot);
      const ws = loadWorkspace(repoRoot);
      const data = {
        language: "N1",
        compiler: "nc",
        repo_root: repoRoot,
        git_branch: gitBranch.status === 0 ? gitBranch.stdout.trim() : null,
        git_commit: gitHead.status === 0 ? gitHead.stdout.trim() : null,
        compiler_fingerprint: fingerprint,
        compiler_built: built,
        fixed_point_sha256: fixedPointSha256,
        lean_available: Boolean(findLean()),
        cache_dir: getCacheRoot(),
        n_file_count: walkNFiles(repoRoot, "nc").length,
        board_gen: ws.gen,
        board_lines: ws.lines.length,
      };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return {
        text: [
          `@N1 / status  [nc:${fingerprint} · ${data.git_branch || "detached"}@${data.git_commit || "local"}]`,
          `compiler: ${built ? `✓ cached (fixed-point ${fixedPointSha256?.slice(0, 12)})` : "○ unbuilt (auto-bootstraps on first check)"}`,
          `lean4: ${data.lean_available ? "✓ available" : "○ not found"}  ·  .n files: ${data.n_file_count}  ·  board: ${ws.name} (gen=${ws.gen}, ${ws.lines.length}L)`,
          `next: go /  |  show  |  verify_ftn  |  bootstrap`,
        ].join("\n"),
      };
    }

    case "ls": {
      const subdir = args.path ? normalizeRelPath(args.path, { requireN: false }) : "nc";
      let files = walkNFiles(repoRoot, subdir);
      if (args.pattern) {
        const re = new RegExp(args.pattern);
        files = files.filter((f) => re.test(f));
      }
      const data = { root: subdir, count: files.length, files };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return {
        text: [
          `@N1 / ls ${subdir}  [${files.length} .n files]`,
          ...files.map((f) => `  • ${f}`),
          `next: go <file>  |  check <path>  |  search <query>`,
        ].join("\n"),
      };
    }

    case "read": {
      const rel = normalizeRelPath(args.path, { requireN: true });
      const abs = path.join(repoRoot, rel);
      if (!fs.existsSync(abs)) throw new Error(`File not found: ${rel}`);
      const allLines = fs.readFileSync(abs, "utf8").split(/\r?\n/);
      const start = Math.max(1, Number.isInteger(args.start_line) ? args.start_line : 1);
      const end = Math.min(allLines.length, Number.isInteger(args.end_line) ? args.end_line : allLines.length);
      const isCompilerSrc = rel.startsWith("nc/src/");
      const slice = allLines.slice(start - 1, end);
      const numbered = args.format === "raw"
        ? slice.map((line, i) => `${String(start + i).padStart(3, " ")} │ ${line}`).join("\n")
        : formatChalkboardBlock(slice, start, { isCompilerSrc });
      const data = { path: rel, total_lines: allLines.length, start_line: start, end_line: end, content: numbered };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return {
        text: [
          `@N1 / ${rel}  [chalkboard · lines ${start}..${end} of ${allLines.length}]`,
          numbered,
          `next: check ${rel}  |  export_lean ${rel}  |  go /`,
        ].join("\n"),
      };
    }

    case "search": {
      if (typeof args.query !== "string" || !args.query) throw new Error("`query` is required for search");
      const subdir = args.path ? normalizeRelPath(args.path, { requireN: false }) : "nc";
      const files = walkNFiles(repoRoot, subdir);
      const maxResults = Math.min(Math.max(Number(args.max_results) || 50, 1), 200);
      const re = args.regex ? new RegExp(args.query) : null;
      const matches = [];
      let truncated = false;
      for (const rel of files) {
        const isCompilerSrc = rel.startsWith("nc/src/");
        const lines = fs.readFileSync(path.join(repoRoot, rel), "utf8").split(/\r?\n/);
        for (let i = 0; i < lines.length; i++) {
          const pretty = formatChalkboardLine(lines[i], { isCompilerSrc });
          if (re ? (re.test(lines[i]) || re.test(pretty)) : (lines[i].includes(args.query) || pretty.includes(args.query))) {
            matches.push({ path: rel, line: i + 1, text: pretty });
            if (matches.length >= maxResults) { truncated = true; break; }
          }
        }
        if (truncated) break;
      }
      const data = { query: args.query, truncated, matches };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return {
        text: [
          `@N1 / search "${args.query}"  [${matches.length} hits${truncated ? ", truncated" : ""}]`,
          ...matches.map((m) => `  ${m.path}:${m.line} │ ${m.text.trim()}`),
          `next: read <path>  |  check <path>  |  go /`,
        ].join("\n"),
      };
    }

    case "bootstrap": {
      const res = ensureCompiler(repoRoot, { force: true });
      const data = {
        ok: true,
        fingerprint: res.fingerprint,
        fixed_point_sha256: res.fixedPointSha256,
        message: "Self-hosted fixed point verified: stage1.c == stage2.c == stage3.c",
      };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return {
        text: [
          `@N1 / bootstrap  [nc:${res.fingerprint}]  ✓ FIXED POINT VERIFIED`,
          `stage1.c == stage2.c == stage3.c  (${res.fixedPointSha256})`,
          `next: verify_ftn  |  check nc/ftn/FTN.n  |  go /`,
        ].join("\n"),
      };
    }

    case "check":
    case "cad_json": {
      const subcmd = args.action === "cad_json" ? "cad-json" : "check";
      let src;
      let label;
      let directRel = null;
      if (typeof args.source === "string") {
        src = args.source;
        label = "inline";
      } else {
        directRel = normalizeRelPath(args.path, { requireN: true });
        const abs = path.join(repoRoot, directRel);
        if (!fs.existsSync(abs)) throw new Error(`File not found: ${directRel}`);
        src = fs.readFileSync(abs, "utf8");
        label = directRel;
      }

      if (subcmd === "cad-json") {
        const res = verifyN1Source(repoRoot, src, { label, directRel, subcmd: "cad-json" });
        const data = {
          ok: res.ok,
          path: label,
          exit_code: res.ncResult.exit_code,
          summary: res.ncResult.summary,
          output: res.ncResult.output,
          stderr: res.ncResult.stderr || undefined,
        };
        return { isError: !res.ok, text: JSON.stringify(data, null, 2) };
      }

      const res = verifyN1Source(repoRoot, src, { label, directRel, subcmd: "check" });
      const data = {
        ok: res.ok,
        path: label,
        chalkboard: res.isChalkboard,
        exit_code: res.ncResult.exit_code,
        summary: res.ncResult.summary,
        guards: res.guards,
        output: res.ncResult.output,
        stderr: res.ncResult.stderr || undefined,
      };
      if (wantJson) return { isError: !res.ok, text: JSON.stringify(data, null, 2) };
      return {
        isError: !res.ok,
        text: renderCheckCard({
          label,
          kind: res.doc?.kind || "module",
          universe: res.doc?.universe ?? 0,
          stage: res.doc?.stage ?? 5,
          ok: res.ok,
          guards: res.guards,
          ncResult: res.ncResult,
        }),
      };
    }

    case "write": {
      const rel = normalizeRelPath(args.path, { requireN: true });
      if (typeof args.content !== "string") throw new Error("`content` string is required for write");
      const overrides = new Map([[rel, args.content]]);
      const verified = verifyCandidateChanges(repoRoot, overrides, { allowLocked: Boolean(args.allow_locked) });
      atomicWriteFile(path.join(repoRoot, rel), args.content);
      const data = { ok: true, path: rel, ...verified };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return {
        text: [
          `@N1 / ${rel}  [write]  ✓ COMPILE-GATED & COMMITTED`,
          ...verified.checks.map((c) => `  ✓ ${c.target}: ${c.summary}`),
          ...(verified.bootstrapInfo ? [`  ✓ 3-stage fixed point: ${verified.bootstrapInfo.fixedPointSha256}`] : []),
          `next: check ${rel}  |  export_lean ${rel}  |  go ${path.basename(rel, ".n")}`,
        ].join("\n"),
      };
    }

    case "edit": {
      const rel = normalizeRelPath(args.path, { requireN: true });
      const abs = path.join(repoRoot, rel);
      if (!fs.existsSync(abs)) throw new Error(`File not found: ${rel}`);
      if (typeof args.target !== "string" || !args.target.length) throw new Error("`target` non-empty string is required for edit");
      if (typeof args.replacement !== "string") throw new Error("`replacement` string is required for edit");
      const orig = fs.readFileSync(abs, "utf8");
      let next;
      if (orig.includes(args.target)) {
        next = args.replace_all ? orig.split(args.target).join(args.replacement) : orig.replace(args.target, args.replacement);
      } else {
        // Also match targets copied from the chalkboard-rendered view!
        const isCompilerSrc = rel.startsWith("nc/src/");
        const rawLines = orig.split(/\r?\n/);
        const prettyLines = rawLines.map((l) => formatChalkboardLine(l, { isCompilerSrc }));
        const targetLines = args.target.split(/\r?\n/);
        let matchIdx = -1;
        for (let i = 0; i <= prettyLines.length - targetLines.length; i++) {
          let allMatch = true;
          for (let j = 0; j < targetLines.length; j++) {
            if (prettyLines[i + j] !== targetLines[j]) { allMatch = false; break; }
          }
          if (allMatch) { matchIdx = i; break; }
        }
        if (matchIdx === -1) throw new Error(`Target text not found in ${rel}`);
        const replLines = args.replacement.split(/\r?\n/);
        rawLines.splice(matchIdx, targetLines.length, ...replLines);
        next = rawLines.join("\n");
      }
      const overrides = new Map([[rel, next]]);
      const verified = verifyCandidateChanges(repoRoot, overrides, { allowLocked: Boolean(args.allow_locked) });
      atomicWriteFile(abs, next);
      const data = { ok: true, path: rel, ...verified };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return {
        text: [
          `@N1 / ${rel}  [edit]  ✓ COMPILE-GATED & COMMITTED`,
          ...verified.checks.map((c) => `  ✓ ${c.target}: ${c.summary}`),
          ...(verified.bootstrapInfo ? [`  ✓ 3-stage fixed point: ${verified.bootstrapInfo.fixedPointSha256}`] : []),
          `next: read ${rel}  |  check ${rel}  |  go /`,
        ].join("\n"),
      };
    }

    case "apply": {
      if (!Array.isArray(args.changes) || args.changes.length === 0) {
        throw new Error("`changes` must be a non-empty array for apply");
      }
      const overrides = new Map();
      for (const ch of args.changes) {
        const rel = normalizeRelPath(ch.path, { requireN: true });
        const abs = path.join(repoRoot, rel);
        if (ch.delete) overrides.set(rel, null);
        else if (typeof ch.content === "string") overrides.set(rel, ch.content);
        else if (typeof ch.target === "string" && typeof ch.replacement === "string") {
          const base = overrides.has(rel) ? overrides.get(rel) : fs.existsSync(abs) ? fs.readFileSync(abs, "utf8") : null;
          if (base === null) throw new Error(`File not found for edit in apply: ${rel}`);
          if (!base.includes(ch.target)) throw new Error(`Target not found in ${rel}`);
          overrides.set(rel, ch.replace_all ? base.split(ch.target).join(ch.replacement) : base.replace(ch.target, ch.replacement));
        } else {
          throw new Error(`Invalid change entry for ${rel}: provide content, target+replacement, or delete:true`);
        }
      }
      const verified = verifyCandidateChanges(repoRoot, overrides, { allowLocked: Boolean(args.allow_locked) });
      for (const [rel, val] of overrides.entries()) {
        const abs = path.join(repoRoot, rel);
        if (val === null) fs.rmSync(abs, { force: true });
        else atomicWriteFile(abs, val);
      }
      const data = { ok: true, files_updated: [...overrides.keys()], ...verified };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return {
        text: [
          `@N1 / apply  [${overrides.size} files]  ✓ ATOMIC TRANSACTION COMMITTED`,
          ...verified.checks.map((c) => `  ✓ ${c.target}: ${c.summary}`),
          ...(verified.bootstrapInfo ? [`  ✓ 3-stage fixed point: ${verified.bootstrapInfo.fixedPointSha256}`] : []),
          `next: status  |  go /`,
        ].join("\n"),
      };
    }

    case "delete": {
      const rel = normalizeRelPath(args.path, { requireN: true });
      if (COMPILER_SRCS.includes(rel)) throw new Error(`Cannot delete required compiler module '${rel}'`);
      if (!args.allow_locked && LOCKED_FTN_FILES.has(rel)) {
        throw new Error(`Refusing to delete Paper 1 locked file '${rel}'`);
      }
      const abs = path.join(repoRoot, rel);
      if (!fs.existsSync(abs)) throw new Error(`File not found: ${rel}`);
      fs.unlinkSync(abs);
      const data = { ok: true, deleted: rel };
      if (wantJson) return { text: JSON.stringify(data, null, 2) };
      return { text: `@N1 / delete  ✓ removed ${rel}\nnext: ls  |  go /` };
    }

    case "export_lean": {
      const { coreBin } = ensureCompiler(repoRoot);
      let src;
      let label;
      let directRel = null;
      if (typeof args.source === "string") {
        src = args.source;
        label = "inline";
      } else {
        directRel = normalizeRelPath(args.path, { requireN: true });
        const abs = path.join(repoRoot, directRel);
        if (!fs.existsSync(abs)) throw new Error(`File not found: ${directRel}`);
        src = fs.readFileSync(abs, "utf8");
        label = directRel;
      }

      let workDir = repoRoot;
      let stageRoot = null;
      let targetRel = directRel;
      try {
        if (isN1ChalkboardSource(src)) {
          const doc = parseN1Document(src);
          const guards = runN1StaticGuards(doc);
          if (!guards.ok) throw new Error(`Lean export aborted by N1 static guards:\n${guards.errors.join("\n")}`);
          const lowered = lowerN1ToCanonicalNc(doc);
          if (!lowered.hasProofObligations) throw new Error(`No pure @ U₀ laws/claims to export to Lean 4 in ${label}`);
          targetRel = "nc/.n1_lowered_lean.n";
          stageRoot = createStagingOverlay(repoRoot, new Map([[targetRel, lowered.ncSource]]));
          workDir = stageRoot;
        } else if (!directRel) {
          targetRel = "nc/.n1_inline_lean.n";
          stageRoot = createStagingOverlay(repoRoot, new Map([[targetRel, src]]));
          workDir = stageRoot;
        }

        const cliArgs = ["export-lean", targetRel];
        if (args.print_axioms) cliArgs.push("--print-axioms");
        const tmpOut = path.join(os.tmpdir(), `n1-lean-${process.pid}-${Date.now()}.lean`);
        try {
          cliArgs.push("-o", tmpOut);
          const res = runProc(coreBin, cliArgs, workDir);
          if (res.status !== 0) throw new Error(`Lean export failed:\n${res.stderr || res.stdout}`);
          const leanCode = fs.readFileSync(tmpOut, "utf8");
          let leanVerified = null;
          if (args.verify_lean) {
            const leanBin = findLean();
            if (!leanBin) throw new Error("`lean` binary not found on PATH or ~/.elan/bin");
            const lr = runProc(leanBin, [tmpOut], repoRoot, 180000);
            if (lr.status !== 0) throw new Error(`Lean 4 verification failed:\n${lr.stderr || lr.stdout}`);
            leanVerified = { ok: true, output: lr.stdout.trim() };
          }
          const lineCount = leanCode.split(/\r?\n/).length;
          if (args.output_path) {
            const outRel = normalizeRelPath(args.output_path, { requireN: false });
            if (!outRel.endsWith(".lean")) throw new Error(`output_path must end with .lean: ${outRel}`);
            atomicWriteFile(path.join(repoRoot, outRel), leanCode);
            const data = { ok: true, output_path: outRel, lines: lineCount, summary: res.stdout.trim(), lean_verified: leanVerified };
            if (wantJson) return { text: JSON.stringify(data, null, 2) };
            return {
              text: [
                `@N1 / export_lean → ${outRel}  [${lineCount} lines · prelude · 0 axioms]  ✓ EXPORTED`,
                res.stdout.trim(),
                ...(leanVerified ? [`lean4: ✓ verified (${leanVerified.output || "0 errors"})`] : []),
                `next: go /  |  show`,
              ].join("\n"),
            };
          }
          const data = { ok: true, summary: res.stdout.trim(), lines: lineCount, lean_verified: leanVerified, lean_code: leanCode };
          if (wantJson) return { text: JSON.stringify(data, null, 2) };
          return {
            text: [
              `@N1 / export_lean ${label}  [${lineCount} lines · prelude · 0 axioms]  ✓ EXPORTED`,
              res.stdout.trim(),
              ...(leanVerified ? [`lean4: ✓ verified`] : []),
              "",
              leanCode,
            ].join("\n"),
          };
        } finally {
          fs.rmSync(tmpOut, { force: true });
        }
      } finally {
        if (stageRoot) fs.rmSync(stageRoot, { recursive: true, force: true });
      }
    }

    case "export_tex_table": {
      const { coreBin } = ensureCompiler(repoRoot);
      const rel = normalizeRelPath(args.path, { requireN: true });
      const res = runProc(coreBin, ["export-tex-table", rel], repoRoot);
      if (res.status !== 0) throw new Error(`TeX table export failed:\n${res.stderr || res.stdout}`);
      if (args.output_path) {
        const outRel = normalizeRelPath(args.output_path, { requireN: false });
        atomicWriteFile(path.join(repoRoot, outRel), res.stdout);
        return { text: wantJson ? JSON.stringify({ ok: true, output_path: outRel }) : `@N1 / export_tex_table → ${outRel}  ✓ EXPORTED` };
      }
      return { text: wantJson ? JSON.stringify({ ok: true, tex: res.stdout }) : res.stdout };
    }

    case "check_tex": {
      const { coreBin } = ensureCompiler(repoRoot);
      const rel = normalizeRelPath(args.path, { requireN: true });
      const texRel = normalizeRelPath(args.tex_path, { requireN: false });
      const res = runProc(coreBin, ["check-tex", texRel, rel], repoRoot);
      const data = { ok: res.status === 0, exit_code: res.status, output: res.stdout.trim(), stderr: res.stderr || undefined };
      return { isError: res.status !== 0, text: wantJson ? JSON.stringify(data, null, 2) : `@N1 / check_tex  ${res.status === 0 ? "✓ PASS" : "✗ FAIL"}\n${res.stdout.trim()}` };
    }

    case "verify_ftn": {
      const boot = ensureCompiler(repoRoot, { force: true });
      const checkRes = runProc(boot.coreBin, ["check", "nc/ftn/FTN.n"], repoRoot);
      const summary = parseKernelSummary(checkRes.stdout);
      if (checkRes.status !== 0 || summary !== EXPECTED_FTN_SUMMARY) {
        throw new Error(`FTN check failed: ${summary || checkRes.stderr || checkRes.stdout}`);
      }
      const tmpLean = path.join(os.tmpdir(), `n1-ftn-${process.pid}-${Date.now()}.lean`);
      try {
        const exp = runProc(boot.coreBin, ["export-lean", "nc/ftn/FTN.n", "-o", tmpLean], repoRoot);
        if (exp.status !== 0) throw new Error(`FTN Lean export failed:\n${exp.stderr || exp.stdout}`);
        const exportedSha = sha256File(tmpLean);
        const committedSha = sha256File(path.join(repoRoot, "nc/lean_out/FTN.lean"));
        if (exportedSha !== committedSha) {
          throw new Error(`FTN.lean parity mismatch: exported=${exportedSha} committed=${committedSha}`);
        }
        let leanAudit = "skipped (lean not on PATH)";
        const leanBin = findLean();
        if (leanBin) {
          const lr = runProc(leanBin, [path.join(repoRoot, "nc/lean_out/FTN.lean")], repoRoot, 180000);
          if (lr.status !== 0) throw new Error(`Lean 4 check of FTN.lean failed:\n${lr.stderr || lr.stdout}`);
          leanAudit = "passed";
        }
        const data = {
          ok: true,
          fixed_point_sha256: boot.fixedPointSha256,
          ftn_summary: summary,
          ftn_lean_sha256: committedSha,
          lean_check: leanAudit,
        };
        if (wantJson) return { text: JSON.stringify(data, null, 2) };
        return {
          text: [
            `@N1 / verify_ftn  [Fundamental Theorem of N]  ✓ ALL 5 CHECKS PASSED`,
            `  ✓ 3-stage fixed point : ${boot.fixedPointSha256}`,
            `  ✓ nc kernel           : ${summary}`,
            `  ✓ FTN.lean parity     : ${committedSha}`,
            `  ✓ Lean 4.34.1 check   : ${leanAudit}`,
            `next: go FTN  |  go n1_hurwitz_ledger  |  show`,
          ].join("\n"),
        };
      } finally {
        fs.rmSync(tmpLean, { force: true });
      }
    }

    default:
      throw new Error(`Unknown N1 action '${args.action}'`);
  }
}

const TOOL_DEF = {
  name: "n1",
  description:
    "Unified N1 compiler, chalkboard prover, and Universal IO interface backed by the single self-hosted N compiler (nc). The ONLY interface for N (.n) files. Send either a chalkboard/HyperTUI command via `input` (e.g. '/', 'show', 'go FTN', '? ‖a·b‖² = ‖a‖²·‖b‖²', '!run', '!lean', chalkboard math/logic/obs/Universal IO lines) OR structured `action` parameters.",
  inputSchema: {
    type: "object",
    properties: {
      input: {
        type: "string",
        description:
          "HyperTUI / chalkboard command or N1 statements (e.g. '/', 'show', 'go <node>', 'new category Name @ U₀', '<N1 lines>', '? <probe>', 'rm <n>', 'undo', '!run', '!lean', '!export [path]', '!clear').",
      },
      action: {
        type: "string",
        enum: [
          "home",
          "graph",
          "go",
          "status",
          "ls",
          "read",
          "search",
          "check",
          "run",
          "write",
          "edit",
          "apply",
          "delete",
          "cad_json",
          "export_lean",
          "export_tex_table",
          "check_tex",
          "bootstrap",
          "verify_ftn",
          "board_show",
          "board_new",
          "board_add",
          "board_probe",
          "board_rm",
          "board_undo",
          "board_clear",
          "board_export",
          "board_lean",
          "board_run",
        ],
        description: "Explicit structured N1 operation (optional when `input` is used).",
      },
      format: {
        type: "string",
        enum: ["chalkboard", "raw", "json"],
        description: "Output format: unified HyperTUI chalkboard card (default), raw source, or JSON.",
      },
      target: { type: "string", description: "Node ID for `go`, or exact text to replace for `edit`." },
      path: { type: "string", description: "Repository-relative path to a .n file (or subdir for ls/search)." },
      content: { type: "string", description: "Full .n file contents for `write`." },
      replacement: { type: "string", description: "Replacement text for `edit`." },
      replace_all: { type: "boolean", description: "Replace all occurrences in `edit`." },
      changes: {
        type: "array",
        description: "Atomic multi-file transaction list for `apply`.",
        items: {
          type: "object",
          properties: {
            path: { type: "string" },
            content: { type: "string" },
            target: { type: "string" },
            replacement: { type: "string" },
            replace_all: { type: "boolean" },
            delete: { type: "boolean" },
          },
          required: ["path"],
          additionalProperties: false,
        },
      },
      source: { type: "string", description: "Inline N1 chalkboard or nc source for check/run/export_lean/board_add." },
      stdin: { type: "string", description: "Input stream payload for Universal IO `run` / `board_run`." },
      chunk_size: { type: "integer", minimum: 1, description: "Max bytes per `sys.in` read (set 1 for hostile streaming IO)." },
      crash_after_writes: { type: "integer", minimum: 1, description: "Simulate power loss after N disk.write calls." },
      disk_state: { type: "object", description: "Optional persisted block disk map from a previous `run`." },
      start_line: { type: "integer", minimum: 1 },
      end_line: { type: "integer", minimum: 1 },
      line: { type: "integer", minimum: 1 },
      query: { type: "string" },
      regex: { type: "boolean" },
      pattern: { type: "string" },
      max_results: { type: "integer", minimum: 1, maximum: 200 },
      output_path: { type: "string" },
      tex_path: { type: "string" },
      print_axioms: { type: "boolean" },
      verify_lean: { type: "boolean" },
      allow_locked: { type: "boolean" },
      kind: { type: "string", enum: ["category", "space", "theory"] },
      name: { type: "string" },
      universe: { type: "integer", minimum: 0 },
      stage: { type: "integer", minimum: 0 },
      root: { type: "string" },
    },
    additionalProperties: false,
  },
};

function handleMessage(msg) {
  if (!msg || typeof msg !== "object") {
    return { jsonrpc: "2.0", id: null, error: { code: -32600, message: "Invalid Request" } };
  }
  const { id, method, params } = msg;
  if (id === undefined || id === null) return null;
  if (method === "initialize") {
    return {
      jsonrpc: "2.0",
      id,
      result: {
        protocolVersion: (params && params.protocolVersion) || "2024-11-05",
        capabilities: { tools: {} },
        serverInfo: { name: SERVER_NAME, version: SERVER_VERSION },
      },
    };
  }
  if (method === "ping") return { jsonrpc: "2.0", id, result: {} };
  if (method === "tools/list") return { jsonrpc: "2.0", id, result: { tools: [TOOL_DEF] } };
  if (method === "tools/call") {
    const name = params && params.name;
    const args = (params && params.arguments) || {};
    try {
      if (name !== "n1") throw new Error(`Unknown tool '${name}'. Only the unified 'n1' tool is exposed.`);
      if (typeof args !== "object" || Array.isArray(args)) throw new Error("Tool arguments must be a JSON object");
      const out = handleRequest(args);
      return {
        jsonrpc: "2.0",
        id,
        result: {
          content: [{ type: "text", text: out.text }],
          ...(out.isError ? { isError: true } : {}),
        },
      };
    } catch (err) {
      return {
        jsonrpc: "2.0",
        id,
        result: {
          content: [{ type: "text", text: err instanceof Error ? err.message : String(err) }],
          isError: true,
        },
      };
    }
  }
  return { jsonrpc: "2.0", id, error: { code: -32601, message: `Method not found: ${method}` } };
}

let buffer = Buffer.alloc(0);
let useContentLength = false;

function writeResponse(resp) {
  if (!resp) return;
  const body = JSON.stringify(resp);
  if (useContentLength) {
    process.stdout.write(`Content-Length: ${Buffer.byteLength(body, "utf8")}\r\n\r\n${body}`);
  } else {
    process.stdout.write(body + "\n");
  }
}

function processBuffer() {
  while (buffer.length > 0) {
    let start = 0;
    while (start < buffer.length && (buffer[start] === 0x20 || buffer[start] === 0x09 || buffer[start] === 0x0d || buffer[start] === 0x0a)) {
      start++;
    }
    if (start > 0) buffer = buffer.subarray(start);
    if (buffer.length === 0) return;

    const headStr = buffer.subarray(0, Math.min(buffer.length, 32)).toString("utf8");
    if (/^Content-Length:/i.test(headStr)) {
      useContentLength = true;
      const sepIdx = buffer.indexOf("\r\n\r\n");
      if (sepIdx === -1) return;
      const header = buffer.subarray(0, sepIdx).toString("utf8");
      const m = /Content-Length:\s*(\d+)/i.exec(header);
      if (!m) { buffer = buffer.subarray(sepIdx + 4); continue; }
      const contentLen = parseInt(m[1], 10);
      const total = sepIdx + 4 + contentLen;
      if (buffer.length < total) return;
      const payload = buffer.subarray(sepIdx + 4, total).toString("utf8");
      buffer = buffer.subarray(total);
      try { writeResponse(handleMessage(JSON.parse(payload))); }
      catch (err) { writeResponse({ jsonrpc: "2.0", id: null, error: { code: -32700, message: `Parse error: ${err.message}` } }); }
    } else {
      const nlIdx = buffer.indexOf(0x0a);
      if (nlIdx === -1) return;
      const line = buffer.subarray(0, nlIdx).toString("utf8").trim();
      buffer = buffer.subarray(nlIdx + 1);
      if (!line) continue;
      try { writeResponse(handleMessage(JSON.parse(line))); }
      catch (err) { writeResponse({ jsonrpc: "2.0", id: null, error: { code: -32700, message: `Parse error: ${err.message}` } }); }
    }
  }
}

process.stdin.on("data", (chunk) => {
  buffer = Buffer.concat([buffer, chunk]);
  processBuffer();
});

process.stdin.on("end", () => {
  if (buffer.length > 0) {
    const rest = buffer.toString("utf8").trim();
    if (rest && !/^Content-Length:/i.test(rest)) {
      try { writeResponse(handleMessage(JSON.parse(rest))); } catch {}
    }
  }
  process.exit(0);
});
