#!/usr/bin/env node
/**
 * Unified N Compiler MCP Server (`plugins/n/server/n_mcp.mjs`)
 *
 * Exposes ONE tool (`n`) over MCP stdio (JSON-RPC 2.0, supporting both
 * newline-delimited JSON and Content-Length framing). Backed exclusively by
 * the single canonical self-hosted `nc` compiler (`nc/src/01_ast_lex.n`..`08_lean_theory_export.n`).
 *
 * No standalone CLI is exposed; the compiled `nc_core` binary lives in a
 * private cache keyed by the SHA-256 fingerprint of the compiler sources.
 * Every `.n` write/edit/apply is atomically compile-gated before touching disk.
 */

import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const SERVER_NAME = "n";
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
    if (!resolved) {
      throw new Error(`Not a valid N repository root: ${explicitRoot}`);
    }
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
  if (process.env.N_MCP_CACHE_DIR) return process.env.N_MCP_CACHE_DIR;
  if (process.env.PLUGIN_DATA) return path.join(process.env.PLUGIN_DATA, "cache");
  const xdg = process.env.XDG_CACHE_HOME || path.join(os.homedir(), ".cache");
  return path.join(xdg, "n-mcp");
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
  const py = findExecutable(["python3"], [
    "/usr/bin",
    "/opt/homebrew/bin",
    "/usr/local/bin",
  ]);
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
    if (!fs.existsSync(abs)) {
      throw new Error(`Missing compiler source file: ${rel}`);
    }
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
  if (res.error) {
    throw new Error(`Failed to execute ${cmd}: ${res.error.message}`);
  }
  return {
    status: res.status ?? 1,
    stdout: res.stdout || "",
    stderr: res.stderr || "",
  };
}

/**
 * Bootstrap the single canonical `nc` compiler from `workRoot` into `buildDir`.
 * Verifies the 3-stage self-hosted fixed point: stage1.c === stage2.c === stage3.c.
 */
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
  if (s0.status !== 0) {
    throw new Error(`Stage 0 bootstrap failed:\n${s0.stderr || s0.stdout}`);
  }

  const c1 = runProc(
    cc,
    ["-O2", "-Wall", "-Wno-unused-function", "-Wno-unused-variable", stage1C, "-o", stage1Bin, "-lm"],
    realWorkRoot
  );
  if (c1.status !== 0) {
    throw new Error(`Stage 1 C compilation failed:\n${c1.stderr || c1.stdout}`);
  }

  const s1 = runProc(stage1Bin, ["compile", ...COMPILER_SRCS, "-o", stage2C, "--rt", rtAbs], realWorkRoot);
  if (s1.status !== 0) {
    throw new Error(`Stage 1 self-compile failed:\n${s1.stderr || s1.stdout}`);
  }

  const c2 = runProc(
    cc,
    ["-O2", "-Wall", "-Wno-unused-function", "-Wno-unused-variable", stage2C, "-o", coreBin, "-lm"],
    realWorkRoot
  );
  if (c2.status !== 0) {
    throw new Error(`Stage 2 C compilation failed:\n${c2.stderr || c2.stdout}`);
  }

  const s2 = runProc(coreBin, ["compile", ...COMPILER_SRCS, "-o", stage3C, "--rt", rtAbs], realWorkRoot);
  if (s2.status !== 0) {
    throw new Error(`Stage 2 self-compile failed:\n${s2.stderr || s2.stdout}`);
  }

  const sha1 = sha256File(stage1C);
  const sha2 = sha256File(stage2C);
  const sha3 = sha256File(stage3C);
  if (sha1 !== sha2 || sha2 !== sha3) {
    throw new Error(
      `Self-hosted fixed point broken: stage1=${sha1.slice(0, 12)} stage2=${sha2.slice(0, 12)} stage3=${sha3.slice(0, 12)}`
    );
  }

  try {
    fs.unlinkSync(stage1Bin);
  } catch {}

  const meta = {
    fixedPointSha256: sha1,
    builtAt: new Date().toISOString(),
    cc,
  };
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

/**
 * Create a lightweight symlink-overlay of `nc/` inside a temporary directory
 * with `overrides` (Map<relPath, string | null>, where null means delete).
 */
function createStagingOverlay(repoRoot, overrides) {
  const stageRoot = fs.mkdtempSync(path.join(os.tmpdir(), "n-mcp-stage-"));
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
      } else {
        if (overrides.has(rel)) {
          const val = overrides.get(rel);
          if (val !== null) {
            fs.writeFileSync(dstPath, val, "utf8");
          }
        } else {
          fs.symlinkSync(srcPath, dstPath);
        }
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
      if (entry.isDirectory()) {
        visit(full);
      } else if (entry.name.endsWith(".n")) {
        results.push(path.relative(rootDir, full).replace(/\\/g, "/"));
      }
    }
  }
  visit(base);
  results.sort();
  return results;
}

function atomicWriteFile(absPath, content) {
  fs.mkdirSync(path.dirname(absPath), { recursive: true });
  const tmpPath = `${absPath}.n_mcp_tmp.${process.pid}.${Date.now()}`;
  fs.writeFileSync(tmpPath, content, "utf8");
  fs.renameSync(tmpPath, absPath);
}

function parseKernelSummary(output) {
  const line = output
    .split(/\r?\n/)
    .find((l) => l.includes("KERNEL SUMMARY:"));
  return line ? line.trim() : null;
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

    const targets = new Set();
    for (const [rel, val] of overrides.entries()) {
      if (rel.startsWith("nc/src/")) continue;
      if (val === null) continue;
      if (rel === "nc/lib/categories.n" || rel.startsWith("nc/ftn/")) {
        targets.add("nc/ftn/FTN.n");
      } else if (rel === "nc/lib/stdlib.n") {
        targets.add("nc/demos/showcase.n");
        targets.add("nc/toe/rungs/01_photon.n");
      } else if (rel.startsWith("nc/toe/data/") || rel.startsWith("nc/toe/lib/")) {
        targets.add("nc/toe/ToE.n");
      } else {
        targets.add(rel);
      }
    }

    const checks = [];
    for (const target of targets) {
      const res = runProc(coreBin, ["check", target], stageRoot);
      const summary = parseKernelSummary(res.stdout);
      if (res.status !== 0) {
        throw new Error(
          `Compile-gate rejected change while checking '${target}':\n${res.stderr || res.stdout}`
        );
      }
      checks.push({ target, summary: summary || "OK" });
    }

    if (touchesCompiler && stageBuildDir) {
      // Promote verified stage build directly into private cache keyed by new fingerprint.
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

function handleAction(args) {
  const action = args.action;
  const repoRoot = resolveRepoRoot(args.root);

  switch (action) {
    case "status": {
      const fingerprint = computeCompilerFingerprint(repoRoot);
      const buildDir = path.join(getCacheRoot(), fingerprint);
      const coreBin = path.join(buildDir, "nc_core");
      const metaPath = path.join(buildDir, "meta.json");
      let built = false;
      let fixedPointSha256 = null;
      if (fs.existsSync(coreBin) && fs.existsSync(metaPath)) {
        built = true;
        try {
          fixedPointSha256 = JSON.parse(fs.readFileSync(metaPath, "utf8")).fixedPointSha256;
        } catch {}
      }
      const gitHead = runProc("git", ["rev-parse", "--short", "HEAD"], repoRoot);
      const gitBranch = runProc("git", ["rev-parse", "--abbrev-ref", "HEAD"], repoRoot);
      return {
        repo_root: repoRoot,
        git_branch: gitBranch.status === 0 ? gitBranch.stdout.trim() : null,
        git_commit: gitHead.status === 0 ? gitHead.stdout.trim() : null,
        compiler_fingerprint: fingerprint,
        compiler_built: built,
        fixed_point_sha256: fixedPointSha256,
        lean_available: Boolean(findLean()),
        cache_dir: getCacheRoot(),
        n_file_count: walkNFiles(repoRoot, "nc").length,
      };
    }

    case "ls": {
      const subdir = args.path ? normalizeRelPath(args.path, { requireN: false }) : "nc";
      let files = walkNFiles(repoRoot, subdir);
      if (args.pattern) {
        const re = new RegExp(args.pattern);
        files = files.filter((f) => re.test(f));
      }
      return { root: subdir, count: files.length, files };
    }

    case "read": {
      const rel = normalizeRelPath(args.path, { requireN: true });
      const abs = path.join(repoRoot, rel);
      if (!fs.existsSync(abs)) throw new Error(`File not found: ${rel}`);
      const allLines = fs.readFileSync(abs, "utf8").split(/\r?\n/);
      const start = Math.max(1, Number.isInteger(args.start_line) ? args.start_line : 1);
      const end = Math.min(
        allLines.length,
        Number.isInteger(args.end_line) ? args.end_line : allLines.length
      );
      const slice = allLines.slice(start - 1, end);
      const numbered = slice.map((line, i) => `${start + i}: ${line}`).join("\n");
      return {
        path: rel,
        total_lines: allLines.length,
        start_line: start,
        end_line: end,
        content: numbered,
      };
    }

    case "search": {
      if (typeof args.query !== "string" || !args.query) {
        throw new Error("`query` is required for search");
      }
      const subdir = args.path ? normalizeRelPath(args.path, { requireN: false }) : "nc";
      const files = walkNFiles(repoRoot, subdir);
      const maxResults = Math.min(Math.max(Number(args.max_results) || 50, 1), 200);
      const re = args.regex ? new RegExp(args.query) : null;
      const matches = [];
      for (const rel of files) {
        const lines = fs.readFileSync(path.join(repoRoot, rel), "utf8").split(/\r?\n/);
        for (let i = 0; i < lines.length; i++) {
          const hit = re ? re.test(lines[i]) : lines[i].includes(args.query);
          if (hit) {
            matches.push({ path: rel, line: i + 1, text: lines[i] });
            if (matches.length >= maxResults) {
              return { query: args.query, truncated: true, matches };
            }
          }
        }
      }
      return { query: args.query, truncated: false, matches };
    }

    case "bootstrap": {
      const res = ensureCompiler(repoRoot, { force: true });
      return {
        ok: true,
        fingerprint: res.fingerprint,
        fixed_point_sha256: res.fixedPointSha256,
        message: "Self-hosted fixed point verified: stage1.c == stage2.c == stage3.c",
      };
    }

    case "check":
    case "cad_json": {
      const { coreBin } = ensureCompiler(repoRoot);
      const subcmd = action === "cad_json" ? "cad-json" : "check";
      if (typeof args.source === "string") {
        const scratchRel = "nc/.scratch_inline.n";
        const overrides = new Map([[scratchRel, args.source]]);
        const stageRoot = createStagingOverlay(repoRoot, overrides);
        try {
          const res = runProc(coreBin, [subcmd, scratchRel], stageRoot);
          return {
            ok: res.status === 0,
            exit_code: res.status,
            summary: parseKernelSummary(res.stdout),
            output: res.stdout,
            stderr: res.stderr || undefined,
          };
        } finally {
          fs.rmSync(stageRoot, { recursive: true, force: true });
        }
      }
      const rel = normalizeRelPath(args.path, { requireN: true });
      if (!fs.existsSync(path.join(repoRoot, rel))) {
        throw new Error(`File not found: ${rel}`);
      }
      const res = runProc(coreBin, [subcmd, rel], repoRoot);
      return {
        ok: res.status === 0,
        path: rel,
        exit_code: res.status,
        summary: parseKernelSummary(res.stdout),
        output: res.stdout,
        stderr: res.stderr || undefined,
      };
    }

    case "write": {
      const rel = normalizeRelPath(args.path, { requireN: true });
      if (typeof args.content !== "string") {
        throw new Error("`content` string is required for write");
      }
      const overrides = new Map([[rel, args.content]]);
      const verified = verifyCandidateChanges(repoRoot, overrides, {
        allowLocked: Boolean(args.allow_locked),
      });
      atomicWriteFile(path.join(repoRoot, rel), args.content);
      if (rel.startsWith("nc/src/")) {
        ensureCompiler(repoRoot, { force: false });
      }
      return {
        ok: true,
        path: rel,
        ...verified,
      };
    }

    case "edit": {
      const rel = normalizeRelPath(args.path, { requireN: true });
      const abs = path.join(repoRoot, rel);
      if (!fs.existsSync(abs)) throw new Error(`File not found: ${rel}`);
      if (typeof args.target !== "string" || !args.target.length) {
        throw new Error("`target` non-empty string is required for edit");
      }
      if (typeof args.replacement !== "string") {
        throw new Error("`replacement` string is required for edit");
      }
      const orig = fs.readFileSync(abs, "utf8");
      if (!orig.includes(args.target)) {
        throw new Error(`Target text not found in ${rel}`);
      }
      const next = args.replace_all
        ? orig.split(args.target).join(args.replacement)
        : orig.replace(args.target, args.replacement);
      const overrides = new Map([[rel, next]]);
      const verified = verifyCandidateChanges(repoRoot, overrides, {
        allowLocked: Boolean(args.allow_locked),
      });
      atomicWriteFile(abs, next);
      if (rel.startsWith("nc/src/")) {
        ensureCompiler(repoRoot, { force: false });
      }
      return {
        ok: true,
        path: rel,
        ...verified,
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
        if (ch.delete) {
          overrides.set(rel, null);
        } else if (typeof ch.content === "string") {
          overrides.set(rel, ch.content);
        } else if (typeof ch.target === "string" && typeof ch.replacement === "string") {
          const base = overrides.has(rel)
            ? overrides.get(rel)
            : fs.existsSync(abs)
              ? fs.readFileSync(abs, "utf8")
              : null;
          if (base === null) throw new Error(`File not found for edit in apply: ${rel}`);
          if (!base.includes(ch.target)) throw new Error(`Target not found in ${rel}`);
          const next = ch.replace_all
            ? base.split(ch.target).join(ch.replacement)
            : base.replace(ch.target, ch.replacement);
          overrides.set(rel, next);
        } else {
          throw new Error(`Invalid change entry for ${rel}: provide content, target+replacement, or delete:true`);
        }
      }
      const verified = verifyCandidateChanges(repoRoot, overrides, {
        allowLocked: Boolean(args.allow_locked),
      });
      let touchedCompiler = false;
      for (const [rel, val] of overrides.entries()) {
        const abs = path.join(repoRoot, rel);
        if (rel.startsWith("nc/src/")) touchedCompiler = true;
        if (val === null) {
          fs.rmSync(abs, { force: true });
        } else {
          atomicWriteFile(abs, val);
        }
      }
      if (touchedCompiler) {
        ensureCompiler(repoRoot, { force: false });
      }
      return {
        ok: true,
        files_updated: [...overrides.keys()],
        ...verified,
      };
    }

    case "delete": {
      const rel = normalizeRelPath(args.path, { requireN: true });
      if (COMPILER_SRCS.includes(rel)) {
        throw new Error(`Cannot delete required compiler module '${rel}'`);
      }
      if (!args.allow_locked && LOCKED_FTN_FILES.has(rel)) {
        throw new Error(`Refusing to delete Paper 1 locked file '${rel}'`);
      }
      const abs = path.join(repoRoot, rel);
      if (!fs.existsSync(abs)) throw new Error(`File not found: ${rel}`);
      fs.unlinkSync(abs);
      return { ok: true, deleted: rel };
    }

    case "export_lean": {
      const { coreBin } = ensureCompiler(repoRoot);
      const cliArgs = ["export-lean"];
      let workDir = repoRoot;
      let stageRoot = null;
      try {
        let targetRel;
        if (typeof args.source === "string") {
          targetRel = "nc/.scratch_inline.n";
          stageRoot = createStagingOverlay(repoRoot, new Map([[targetRel, args.source]]));
          workDir = stageRoot;
        } else {
          targetRel = normalizeRelPath(args.path, { requireN: true });
          if (!fs.existsSync(path.join(repoRoot, targetRel))) {
            throw new Error(`File not found: ${targetRel}`);
          }
        }
        cliArgs.push(targetRel);
        if (args.print_axioms) cliArgs.push("--print-axioms");

        const tmpOut = path.join(os.tmpdir(), `n-mcp-lean-${process.pid}-${Date.now()}.lean`);
        try {
          cliArgs.push("-o", tmpOut);
          const res = runProc(coreBin, cliArgs, workDir);
          if (res.status !== 0) {
            throw new Error(`Lean export failed:\n${res.stderr || res.stdout}`);
          }
          const leanCode = fs.readFileSync(tmpOut, "utf8");
          let leanVerified = null;
          if (args.verify_lean) {
            const leanBin = findLean();
            if (!leanBin) throw new Error("`lean` binary not found on PATH or ~/.elan/bin");
            const lr = runProc(leanBin, [tmpOut], repoRoot, 180000);
            if (lr.status !== 0) {
              throw new Error(`Lean verification failed:\n${lr.stderr || lr.stdout}`);
            }
            leanVerified = { ok: true, output: lr.stdout.trim() };
          }
          if (args.output_path) {
            const outRel = normalizeRelPath(args.output_path, { requireN: false });
            if (!outRel.endsWith(".lean")) {
              throw new Error(`output_path must end with .lean: ${outRel}`);
            }
            atomicWriteFile(path.join(repoRoot, outRel), leanCode);
            return {
              ok: true,
              output_path: outRel,
              lines: leanCode.split(/\r?\n/).length,
              summary: res.stdout.trim(),
              lean_verified: leanVerified,
            };
          }
          return {
            ok: true,
            summary: res.stdout.trim(),
            lines: leanCode.split(/\r?\n/).length,
            lean_verified: leanVerified,
            lean_code: leanCode,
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
      if (res.status !== 0) {
        throw new Error(`TeX table export failed:\n${res.stderr || res.stdout}`);
      }
      if (args.output_path) {
        const outRel = normalizeRelPath(args.output_path, { requireN: false });
        atomicWriteFile(path.join(repoRoot, outRel), res.stdout);
        return { ok: true, output_path: outRel, bytes: Buffer.byteLength(res.stdout, "utf8") };
      }
      return { ok: true, tex: res.stdout };
    }

    case "check_tex": {
      const { coreBin } = ensureCompiler(repoRoot);
      const rel = normalizeRelPath(args.path, { requireN: true });
      const texRel = normalizeRelPath(args.tex_path, { requireN: false });
      const res = runProc(coreBin, ["check-tex", texRel, rel], repoRoot);
      return {
        ok: res.status === 0,
        exit_code: res.status,
        output: res.stdout.trim(),
        stderr: res.stderr || undefined,
      };
    }

    case "verify_ftn": {
      const boot = ensureCompiler(repoRoot, { force: true });
      const checkRes = runProc(boot.coreBin, ["check", "nc/ftn/FTN.n"], repoRoot);
      const summary = parseKernelSummary(checkRes.stdout);
      if (checkRes.status !== 0 || summary !== EXPECTED_FTN_SUMMARY) {
        throw new Error(`FTN check failed: ${summary || checkRes.stderr || checkRes.stdout}`);
      }
      const tmpLean = path.join(os.tmpdir(), `n-mcp-ftn-${process.pid}-${Date.now()}.lean`);
      try {
        const exp = runProc(boot.coreBin, ["export-lean", "nc/ftn/FTN.n", "-o", tmpLean], repoRoot);
        if (exp.status !== 0) {
          throw new Error(`FTN Lean export failed:\n${exp.stderr || exp.stdout}`);
        }
        const exportedSha = sha256File(tmpLean);
        const committedSha = sha256File(path.join(repoRoot, "nc/lean_out/FTN.lean"));
        if (exportedSha !== committedSha) {
          throw new Error(
            `FTN.lean parity mismatch: exported=${exportedSha} committed=${committedSha}`
          );
        }
        let leanAudit = "skipped (lean not on PATH)";
        const leanBin = findLean();
        if (leanBin) {
          const lr = runProc(leanBin, [path.join(repoRoot, "nc/lean_out/FTN.lean")], repoRoot, 180000);
          if (lr.status !== 0) {
            throw new Error(`Lean 4 check of FTN.lean failed:\n${lr.stderr || lr.stdout}`);
          }
          leanAudit = "passed";
        }
        return {
          ok: true,
          fixed_point_sha256: boot.fixedPointSha256,
          ftn_summary: summary,
          ftn_lean_sha256: committedSha,
          lean_check: leanAudit,
        };
      } finally {
        fs.rmSync(tmpLean, { force: true });
      }
    }

    default:
      throw new Error(`Unknown action '${action}'`);
  }
}

const TOOL_DEF = {
  name: "n",
  description:
    "Unified N compiler and prover interface. The ONLY way to read, search, write, edit, verify, bootstrap, and export N (.n) files. All writes/edits are atomically compile-gated by the single self-hosted nc compiler.",
  inputSchema: {
    type: "object",
    properties: {
      action: {
        type: "string",
        enum: [
          "status",
          "ls",
          "read",
          "search",
          "check",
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
        ],
        description: "Operation to run on the unified N compiler and workspace.",
      },
      path: {
        type: "string",
        description: "Repository-relative path to a .n file (or subdirectory for ls/search).",
      },
      content: {
        type: "string",
        description: "Full file contents for `write`.",
      },
      target: {
        type: "string",
        description: "Exact target text to replace for `edit`.",
      },
      replacement: {
        type: "string",
        description: "Replacement text for `edit`.",
      },
      replace_all: {
        type: "boolean",
        description: "Replace all occurrences in `edit` (default false).",
      },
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
      source: {
        type: "string",
        description: "Inline N source code for zero-mutation `check`, `cad_json`, or `export_lean`.",
      },
      start_line: { type: "integer", minimum: 1 },
      end_line: { type: "integer", minimum: 1 },
      query: { type: "string", description: "Search string or regex for `search`." },
      regex: { type: "boolean", description: "Treat `query` as a regex in `search`." },
      pattern: { type: "string", description: "Optional regex filter for `ls`." },
      max_results: { type: "integer", minimum: 1, maximum: 200 },
      output_path: { type: "string", description: "Optional output path for `export_lean` or `export_tex_table`." },
      tex_path: { type: "string", description: "LaTeX file path for `check_tex`." },
      print_axioms: { type: "boolean", description: "Append `#print axioms` checks in `export_lean`." },
      verify_lean: { type: "boolean", description: "Run `lean` to verify exported Lean 4 code." },
      allow_locked: { type: "boolean", description: "Explicitly allow modifying Paper 1 locked FTN files." },
      root: { type: "string", description: "Optional N repository root override." },
    },
    required: ["action"],
    additionalProperties: false,
  },
};

function handleMessage(msg) {
  if (!msg || typeof msg !== "object") {
    return { jsonrpc: "2.0", id: null, error: { code: -32600, message: "Invalid Request" } };
  }
  const { id, method, params } = msg;
  if (id === undefined || id === null) {
    return null; // notification
  }
  if (method === "initialize") {
    const requested = (params && params.protocolVersion) || "2024-11-05";
    return {
      jsonrpc: "2.0",
      id,
      result: {
        protocolVersion: requested,
        capabilities: { tools: {} },
        serverInfo: { name: SERVER_NAME, version: SERVER_VERSION },
      },
    };
  }
  if (method === "ping") {
    return { jsonrpc: "2.0", id, result: {} };
  }
  if (method === "tools/list") {
    return { jsonrpc: "2.0", id, result: { tools: [TOOL_DEF] } };
  }
  if (method === "tools/call") {
    const name = params && params.name;
    const args = (params && params.arguments) || {};
    try {
      if (name !== "n") {
        throw new Error(`Unknown tool '${name}'. Only the unified 'n' tool is exposed.`);
      }
      if (typeof args !== "object" || Array.isArray(args)) {
        throw new Error("Tool arguments must be a JSON object");
      }
      const result = handleAction(args);
      return {
        jsonrpc: "2.0",
        id,
        result: {
          content: [{ type: "text", text: JSON.stringify(result, null, 2) }],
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
  return {
    jsonrpc: "2.0",
    id,
    error: { code: -32601, message: `Method not found: ${method}` },
  };
}

// Stdio transport supporting both newline-delimited JSON and Content-Length framing.
let buffer = Buffer.alloc(0);
let useContentLength = false;

function writeResponse(resp) {
  if (!resp) return;
  const body = JSON.stringify(resp);
  if (useContentLength) {
    const len = Buffer.byteLength(body, "utf8");
    process.stdout.write(`Content-Length: ${len}\r\n\r\n${body}`);
  } else {
    process.stdout.write(body + "\n");
  }
}

function processBuffer() {
  while (buffer.length > 0) {
    // Skip leading whitespace/newlines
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
      if (!m) {
        buffer = buffer.subarray(sepIdx + 4);
        continue;
      }
      const contentLen = parseInt(m[1], 10);
      const total = sepIdx + 4 + contentLen;
      if (buffer.length < total) return;
      const payload = buffer.subarray(sepIdx + 4, total).toString("utf8");
      buffer = buffer.subarray(total);
      try {
        writeResponse(handleMessage(JSON.parse(payload)));
      } catch (err) {
        writeResponse({
          jsonrpc: "2.0",
          id: null,
          error: { code: -32700, message: `Parse error: ${err.message}` },
        });
      }
    } else {
      const nlIdx = buffer.indexOf(0x0a);
      if (nlIdx === -1) return;
      const line = buffer.subarray(0, nlIdx).toString("utf8").trim();
      buffer = buffer.subarray(nlIdx + 1);
      if (!line) continue;
      try {
        writeResponse(handleMessage(JSON.parse(line)));
      } catch (err) {
        writeResponse({
          jsonrpc: "2.0",
          id: null,
          error: { code: -32700, message: `Parse error: ${err.message}` },
        });
      }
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
      try {
        writeResponse(handleMessage(JSON.parse(rest)));
      } catch {}
    }
  }
  process.exit(0);
});
