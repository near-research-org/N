/**
 * Unified N1 Module & Universe Node IR (`plugins/n1/server/n1_ir.mjs`)
 *
 * Parses ANY `.n` file in the repository (`nc/ftn/FTN.n`, `nc/lib/stdlib.n`,
 * `nc/demos/*`, `nc/toe/rungs/*`, `nc/src/*`, or live N1 chalkboard categories)
 * into ONE canonical structured `N1ModuleIR` data structure so rendering,
 * HyperTUI navigation, dependency tracing, and diagnostics are 100% AST-driven.
 */

import path from "node:path";
import { isN1ChalkboardSource, parseN1Document, runN1StaticGuards } from "./n1_chalkboard.mjs";

const SUB_DIGITS = ["₀", "₁", "₂", "₃", "₄", "₅", "₆", "₇", "₈", "₉"];
const uSub = (n) => String(n).split("").map((d) => SUB_DIGITS[Number(d)] ?? d).join("");

function stripComment(line) {
  let inStr = false;
  for (let i = 0; i < line.length; i++) {
    const ch = line[i];
    if (ch === "\\" && inStr) { i++; continue; }
    if (ch === '"') { inStr = !inStr; continue; }
    if (!inStr && ch === "#") return line.slice(0, i);
  }
  return line;
}

function findMatchingBrace(src, openIdx) {
  let depth = 0, inStr = false, inComment = false;
  for (let i = openIdx; i < src.length; i++) {
    const ch = src[i];
    if (inComment) { if (ch === "\n") inComment = false; continue; }
    if (inStr) { if (ch === "\\") i++; else if (ch === '"') inStr = false; continue; }
    if (ch === "#") { inComment = true; continue; }
    if (ch === '"') { inStr = true; continue; }
    if (ch === "{") depth++;
    else if (ch === "}") { depth--; if (depth === 0) return i; }
  }
  return -1;
}

function lineAt(src, idx) {
  let ln = 1;
  for (let i = 0; i < idx && i < src.length; i++) if (src[i] === "\n") ln++;
  return ln;
}

/**
 * Parse ANY `.n` source into a structured `N1ModuleIR`.
 */
export function buildN1ModuleIR(source, { relPath = "inline.n" } = {}) {
  const isCompilerSrc = relPath.startsWith("nc/src/");
  const isLockedFtn = /^nc\/ftn\//.test(relPath);
  const name = path.basename(relPath, ".n");
  const lines = source.split(/\r?\n/);

  const ir = {
    name,
    path: relPath,
    totalLines: lines.length,
    isCompilerSrc,
    isLockedFtn,
    isNativeChalkboard: isN1ChalkboardSource(source),
    uses: [],
    deps: [],
    maxStage: 0,
    universeMin: 0,
    universeMax: 0,
    summaryCounts: {
      blocks: 0,
      defs: 0,
      obs: 0,
      laws: 0,
      probes: 0,
      reflects: 0,
      structs: 0,
      enums: 0,
      regions: 0,
      fns: 0,
    },
    effects: [],
    diskSummary: null,
    blocks: [],
    topDefs: [],
    topObs: [],
    topFns: [],
    topEnums: [],
  };

  // Extract `use "..."` imports
  for (let i = 0; i < lines.length; i++) {
    const m = /^\s*use\s+"([^"]+)"/.exec(stripComment(lines[i]));
    if (m) {
      ir.uses.push({ path: m[1], nodeId: path.basename(m[1], ".n"), line: i + 1 });
      ir.deps.push(path.basename(m[1], ".n"));
    }
  }

  // Case 1: Native N1 chalkboard `category` document
  if (ir.isNativeChalkboard && /^\s*(?:#[^\n]*\n|\s)*category\b/.test(source)) {
    const doc = parseN1Document(source);
    const guards = runN1StaticGuards(doc);
    const effSet = new Set();
    const diskTraces = [];
    for (const fd of guards.fnDiagnostics) {
      fd.effects.forEach((e) => effSet.add(e));
      if (fd.diskTrace && fd.diskTrace !== "Clean") diskTraces.push(`${fd.name}: ${fd.diskTrace}`);
    }
    ir.effects = [...effSet];
    ir.diskSummary = diskTraces.length > 0 ? diskTraces.join(" | ") : (doc.fns.length > 0 ? "Clean" : null);
    ir.maxStage = doc.stage;
    ir.universeMin = doc.universe;
    ir.universeMax = doc.universe;

    const block = {
      kind: doc.kind,
      name: doc.name,
      universe: doc.universe,
      stage: doc.stage,
      line: 1,
      reflects: doc.reflects,
      vars: doc.vars,
      wheres: doc.wheres,
      obs: doc.obs,
      defs: [
        ...doc.maths.map((m) => ({ kind: m.kind, name: m.name, params: m.params, universe: m.universe, body: m.body, line: m.line })),
        ...doc.consts.map((c) => ({ kind: "const", name: c.name, params: [], universe: 0, body: c.expr, line: c.line })),
        ...doc.lets.map((l) => ({ kind: "let", name: l.name, params: [], universe: 0, body: l.expr, line: l.line })),
      ],
      laws: doc.laws.filter((l) => l.kind !== "probe_tear" && l.kind !== "probe_saddle"),
      probes: doc.laws.filter((l) => l.kind === "probe_tear" || l.kind === "probe_saddle"),
      matches: guards.matchResults,
      structs: doc.structs,
      enums: doc.enums,
      regions: doc.regions,
      fns: doc.fns.map((f, idx) => ({
        name: f.name,
        params: f.params,
        universe: f.universe,
        effects: f.effects,
        retType: f.retType,
        diskTrace: guards.fnDiagnostics[idx]?.diskTrace || "Clean",
        line: f.line,
      })),
    };
    ir.blocks.push(block);
    recountIR(ir);
    return ir;
  }

  // Case 2: Compiler source modules (`nc/src/*.n`)
  if (isCompilerSrc) {
    for (let i = 0; i < lines.length; i++) {
      const s = stripComment(lines[i]).trim();
      let m = /^enum\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/.exec(s);
      if (m) {
        ir.topEnums.push({ name: m[1], line: i + 1 });
        continue;
      }
      m = /^fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)/.exec(s);
      if (m) {
        const params = m[2].trim() ? m[2].split(",").map((p) => ({ name: p.trim(), type: "any" })) : [];
        ir.topFns.push({ name: m[1], params, universe: 0, effects: [], retType: "val", line: i + 1 });
      }
    }
    recountIR(ir);
    return ir;
  }

  // Case 3: Canonical `nc` specs, libraries, FTN, demos, and physics rungs
  // Scan top-level `def`, `data`, `bound`, `space`, `theory` blocks structurally!
  let pos = 0;
  const n = source.length;
  while (pos < n) {
    while (pos < n && /\s/.test(source[pos])) pos++;
    if (pos >= n) break;
    if (source[pos] === "#") { while (pos < n && source[pos] !== "\n") pos++; continue; }

    const rest = source.slice(pos);
    const startLine = lineAt(source, pos);

    // Top-level `space Name (stage k) { ... }` or `theory Name (stage k) { ... }`
    let m = /^(space|theory)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*@\s*U([₀-₉0-9]+))?(?:\s*\(\s*stage\s+(\d+)\s*\))?\s*\{/.exec(rest);
    if (m) {
      const openIdx = pos + m[0].length - 1;
      const closeIdx = findMatchingBrace(source, openIdx);
      const bodyStr = closeIdx === -1 ? source.slice(openIdx + 1) : source.slice(openIdx + 1, closeIdx);
      const stage = m[4] !== undefined ? parseInt(m[4], 10) : 0;
      const universe = m[3] !== undefined ? parseInt(m[3], 10) : (m[1] === "theory" ? stage : 0);
      if (stage > ir.maxStage) ir.maxStage = stage;
      if (universe > ir.universeMax) ir.universeMax = universe;

      const block = parseCanonicalBlock(m[1], m[2], universe, stage, bodyStr, lineAt(source, openIdx + 1));
      for (const rf of block.reflects) {
        const srcSpace = rf.target.split(".")[0];
        if (srcSpace && !ir.deps.includes(srcSpace)) ir.deps.push(srcSpace);
      }
      ir.blocks.push(block);
      pos = closeIdx === -1 ? n : closeIdx + 1;
      continue;
    }

    // Top-level `def`
    m = /^def\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*\(([^)]*)\))?\s*=\s*([^\n]+(?:\n[ \t]+[^\n]+)*)/.exec(rest);
    if (m) {
      const params = m[2] ? m[2].split(",").map((s) => s.trim()).filter(Boolean) : [];
      ir.topDefs.push({
        kind: "def",
        name: m[1],
        params,
        universe: 0,
        body: m[3].replace(/\s+/g, " ").trim(),
        line: startLine,
      });
      pos += m[0].length;
      continue;
    }

    // Top-level `data` / `bound` (quarantined empirical measurements!)
    m = /^(data|bound)\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:=|<=|≤)\s*([^\n]+)/.exec(rest);
    if (m) {
      ir.topObs.push({
        kind: m[1],
        name: m[2],
        raw: stripComment(m[3]).trim(),
        line: startLine,
      });
      pos += m[0].length;
      continue;
    }

    // Advance to next line
    const nl = source.indexOf("\n", pos);
    pos = nl === -1 ? n : nl + 1;
  }

  recountIR(ir);
  return ir;
}

function parseCanonicalBlock(kind, name, universe, stage, bodyStr, baseLine) {
  const block = {
    kind,
    name,
    universe,
    stage,
    line: baseLine,
    reflects: [],
    vars: [],
    wheres: [],
    obs: [],
    defs: [],
    laws: [],
    probes: [],
    matches: [],
    structs: [],
    enums: [],
    regions: [],
    fns: [],
  };

  const rawLines = bodyStr.split(/\r?\n/);
  for (let i = 0; i < rawLines.length; i++) {
    const lineNo = baseLine + i;
    const raw = stripComment(rawLines[i]).trim();
    if (!raw) continue;

    // Split semicolon-separated declarations on one line (common in FTN.n: `var a : HQ; var b : HQ;`)
    const parts = raw.split(";").map((s) => s.trim()).filter(Boolean);
    for (const p of parts) {
      let m;
      if ((m = /^reflect\s+([A-Za-z_][A-Za-z0-9_]*)\s+from\s+([A-Za-z_][A-Za-z0-9_.]*)/.exec(p))) {
        block.reflects.push({ alias: m[1], target: m[2], line: lineNo });
      } else if ((m = /^var\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^\s]+)(?:\s+on\s+(.+))?/.exec(p))) {
        block.vars.push({ name: m[1], type: m[2], on: m[3] || null, line: lineNo });
      } else if ((m = /^where\s+(.+)/.exec(p))) {
        block.wheres.push({ expr: m[1], line: lineNo });
      } else if ((m = /^let\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)/.exec(p))) {
        block.defs.push({ kind: "let", name: m[1], params: [], universe, body: m[2], line: lineNo });
      } else if ((m = /^(claim|thm|audit)\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.*)/.exec(p))) {
        let expr = m[3];
        if (!expr && i + 1 < rawLines.length) expr = stripComment(rawLines[i + 1]).trim();
        block.laws.push({ kind: m[1], name: m[2], params: [], universe, expr, line: lineNo });
      } else if ((m = /^(probe_tear|probe_saddle|paradox|expect_tear|expect_saddle|expect_lob_block|sweep)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*\(([^)]*)\))?\s*:\s*(.*)/.exec(p))) {
        block.probes.push({ kind: m[1], name: m[2], extra: m[3] || null, expr: m[4], line: lineNo });
      } else if ((m = /^def\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)/.exec(p))) {
        block.defs.push({ kind: "def", name: m[1], params: [], universe, body: m[2], line: lineNo });
      }
    }
  }
  return block;
}

function recountIR(ir) {
  const c = ir.summaryCounts;
  c.blocks = ir.blocks.length;
  c.defs = ir.topDefs.length;
  c.obs = ir.topObs.length;
  c.enums = ir.topEnums.length;
  c.fns = ir.topFns.length;
  for (const b of ir.blocks) {
    c.defs += b.defs.length;
    c.obs += b.obs.length;
    c.laws += b.laws.length;
    c.probes += b.probes.length;
    c.reflects += b.reflects.length;
    c.structs += b.structs.length;
    c.enums += b.enums.length;
    c.regions += b.regions.length;
    c.fns += b.fns.length;
  }
}

export { uSub };
