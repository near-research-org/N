/**
 * N1 Unified Category Web, Zero-Boilerplate Chalkboard Parser & Universal IO Engine
 * (`plugins/n1/server/n1_graph.mjs`)
 *
 * Every `.n` file in the repository AND every live chalkboard node shares ONE
 * unified data structure (`N1Graph`: nodes, symbols, obs, ports, state, entries,
 * receipts, cursor, history) — zero raw code dumps, zero boilerplate keywords.
 */

import fs from "node:fs";
import path from "node:path";
import {
  isN1ChalkboardSource,
  normalizeMathExpr,
  normalizeSubscripts,
  parseN1Document,
  runN1StaticGuards,
  runN1UniversalIO,
} from "./n1_chalkboard.mjs";

const SUB_DIGITS = ["₀", "₁", "₂", "₃", "₄", "₅", "₆", "₇", "₈", "₉"];
export const uTag = (k) =>
  "U" + String(k).split("").map((d) => SUB_DIGITS[Number(d)] ?? d).join("");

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

/**
 * Pretty-format an expression into pure chalkboard math notation.
 */
export function chalkExpr(raw) {
  let s = String(raw || "").trim().replace(/;$/, "");
  s = s.replace(/\bU\((\d+)\)/g, (_, d) => uTag(Number(d)));
  s = s.replace(/<->/g, "↔").replace(/=>/g, "⇒").replace(/->/g, "→");
  s = s.replace(/!=/g, "≠").replace(/<=/g, "≤").replace(/>=/g, "≥").replace(/==/g, "=");
  s = s.replace(/\bconj\s*\(([A-Za-z_][A-Za-z0-9_₀-₉]*)\)/g, "$1\u0304");
  // Nested norm_sq -> ‖...‖² (3 passes for nesting, after conj so norm_sq(conj(a)) -> ‖ā‖²)
  for (let pass = 0; pass < 3; pass++) {
    s = s.replace(/\bnorm_sq\s*\(([^()]+)\)/g, "‖$1‖²");
  }
  s = s.replace(/\bdot3\s*\(([^(),]+),\s*([^()]+)\)/g, "⟨$1, $2⟩");
  s = s.replace(/\bdot4\s*\(([^(),]+),\s*([^()]+)\)/g, "⟨$1, $2⟩");
  s = s.replace(/\bcompass_eig\s*\(/g, "λ(");
  s = s.replace(/\bcompass_gap\s*\(/g, "gap(");
  s = s.replace(/\blyapunov_dV\s*\(/g, "V̇(");
  s = s.replace(/\bre\s*\(/g, "Re(").replace(/\bim\s*\(/g, "Im(");
  s = s.replace(/\s*\*\s*/g, "·").replace(/\s+-\s+/g, " − ").replace(/(^|[(=,]\s*)-(?=[A-Za-z0-9‖(])/g, "$1−");
  s = s.replace(/\^2\b/g, "²").replace(/\^3\b/g, "³").replace(/\^4\b/g, "⁴");
  s = s.replace(/\bPureHQ\b/g, "ℍ₀").replace(/\bHQ\b/g, "ℍ").replace(/\bR_nonneg\b/g, "ℝ≥0");
  s = s.replace(/\bPi\s*\(/g, "∀(").replace(/\bSigma\s*\(/g, "∃(").replace(/\blam\s*\(/g, "λ(");
  s = s.replace(/\bNot\s*\(/g, "¬(").replace(/\bEmpty\b/g, "⊥").replace(/\bUnit\b/g, "⊤");
  s = s.replace(/\b([PhkEBguzafxy])([0-9])\b/g, (_, ch, d) => `${ch}${SUB_DIGITS[Number(d)]}`);
  s = s.replace(/\(1\s*\/\s*2\)/g, "½").replace(/\(1\s*\/\s*4\)/g, "¼");
  return s;
}

export function chalkType(t) {
  const clean = String(t || "").trim();
  const map = { HQ: "ℍ", PureHQ: "ℍ₀", R: "ℝ", R_nonneg: "ℝ≥0", C: "ℂ", Nat: "ℕ", Bool: "𝔹", Empty: "⊥", Unit: "⊤" };
  return map[clean] || clean;
}

/**
 * Compute true lowest universe U_k actually needed by a node (enforces no universe inflation!).
 */
export function computeMinUniverse(node) {
  if (node.kind === "theory") {
    let maxU = 0;
    for (const e of node.entries || []) {
      const txt = `${e.raw || ""} ${e.expr || ""}`;
      for (const m of txt.matchAll(/U\(?([0-9₀-₉]+)\)?/g)) {
        const k = parseInt(normalizeSubscripts(m[1]), 10);
        if (Number.isFinite(k) && k > maxU) maxU = k;
      }
    }
    return Math.max(maxU, node.stage === 4 ? 4 : 0);
  }
  return 0;
}

function walkAllNFiles(repoRoot) {
  const out = [];
  const rootDir = path.join(repoRoot, "nc");
  if (!fs.existsSync(rootDir)) return out;
  function visit(absDir) {
    for (const ent of fs.readdirSync(absDir, { withFileTypes: true })) {
      if (ent.name === "bin" || ent.name === "build" || ent.name.startsWith(".")) continue;
      const abs = path.join(absDir, ent.name);
      if (ent.isDirectory()) visit(abs);
      else if (ent.isFile() && ent.name.endsWith(".n")) {
        out.push(path.relative(repoRoot, abs).replace(/\\/g, "/"));
      }
    }
  }
  visit(rootDir);
  return out.sort();
}

/**
 * Build the unified N1 Category Web directly from ALL `.n` files in the repository
 * merged with persisted live chalkboard edits/nodes/receipts!
 */
export function buildUnifiedGraph(repoRoot, persisted = null) {
  const graph = {
    version: 3,
    cursor: persisted?.cursor || "/",
    history: persisted?.history || [],
    nodes: {},
    fileIndex: {},
    obs: { ...(persisted?.obs || {}) },
    receipts: { ...(persisted?.receipts || {}) },
    diskState: { ...(persisted?.diskState || {}) },
  };

  // Priority ordering for foundational & flagship files first so parent chains link cleanly
  const prioritySpecs = [
    { rel: "nc/ftn/01_logic_topos_forcing.n", group: "math", defaultParent: null, leanVerified: true },
    { rel: "nc/ftn/02_omega_woodin_continuum.n", group: "math", defaultParent: "FTN_Logic_And_Boundary", leanVerified: true },
    { rel: "nc/ftn/03_continuum_spine_and_universes.n", group: "math", defaultParent: "FTN_Topos_NNO_Yoneda", leanVerified: true },
    { rel: "nc/ftn/FTN.n", group: "FTN", defaultParent: "FTN_RecursiveCompass_Chain", leanVerified: true },
    { rel: "nc/lib/stdlib.n", group: "math", defaultParent: "FTN_RecursiveCompass_Chain", leanVerified: true },
    { rel: "nc/lib/categories.n", group: "math", defaultParent: "stdlib", leanVerified: true },
    { rel: "nc/demos/n1_hurwitz_ledger.n", group: "io", defaultParent: "FTN_RecursiveCompass_Chain", leanVerified: false },
    { rel: "nc/toe/rungs/01_photon.n", group: "physics", defaultParent: "FTN", leanVerified: true },
  ];

  const seen = new Set();
  for (const spec of prioritySpecs) {
    const abs = path.join(repoRoot, spec.rel);
    if (!fs.existsSync(abs)) continue;
    seen.add(spec.rel);
    ingestFileIntoGraph(graph, fs.readFileSync(abs, "utf8"), spec);
  }

  // Ingest EVERY remaining `.n` file in `nc/` so ALL files live in the same chalkboard category web
  for (const rel of walkAllNFiles(repoRoot)) {
    if (seen.has(rel)) continue;
    seen.add(rel);
    const abs = path.join(repoRoot, rel);
    const group = rel.startsWith("nc/ftn/")
      ? "FTN"
      : rel.startsWith("nc/lib/")
        ? "math"
        : rel.startsWith("nc/toe/")
          ? "physics"
          : rel.startsWith("nc/src/")
            ? "nc"
            : "demos";
    const defaultParent = group === "physics" ? "FTN" : group === "nc" ? "nc_core" : "FTN_RecursiveCompass_Chain";
    ingestFileIntoGraph(graph, fs.readFileSync(abs, "utf8"), {
      rel,
      group,
      defaultParent,
      leanVerified: false,
    });
  }

  // Always include a clean HostileIO universal IO chalkboard node if not already in persisted
  if (!graph.nodes.HostileIO) {
    graph.nodes.HostileIO = {
      id: "HostileIO",
      kind: "io",
      group: "io",
      stage: 5,
      parent: "HurwitzLedger",
      deps: ["HurwitzLedger"],
      sourcePath: null,
      ports: ["In(1B*)", "Out", "Ram"],
      state: [
        { name: "reads", type: "u64", init: "0" },
        { name: "bytes", type: "u64", init: "0" },
        { name: "fnv64", type: "u64", init: "14695981039346656037" },
      ],
      types: {},
      vars: [],
      where: [],
      symbols: [
        { name: "to_upper", params: ["ch"], body: "a..z → A..Z", raw: "to_upper(ch) = a..z → A..Z" },
        { name: "fnv_step", params: ["h", "b"], body: "(h ^ b)·1099511628211", raw: "fnv_step(h, b) = (h ^ b)·1099511628211" },
      ],
      entries: [
        {
          op: "io_flow",
          name: "stream_upper",
          effects: ["Ram", "In", "Out"],
          pipeline: ["In(1B*)", "to_upper", "fnv_step", "Out"],
          raw: "In(1B*) ▷ to_upper ▷ fnv_step ▷ Out",
          verdict: "Ram,In,Out · 1B safe",
        },
        {
          op: "io_refute",
          name: "pure_sneak_ram",
          raw: "¬(@ U₀ ▷ ram.load64(p))",
          verdict: "Ram blocked at @ U₀",
        },
      ],
    };
    graph.receipts.HostileIO = graph.receipts.HostileIO || { nc_ok: true, proved: 1, probes: 1 };
  }

  // Merge user-created or live-edited persisted nodes on top
  if (persisted && persisted.nodes) {
    for (const [nid, pnode] of Object.entries(persisted.nodes)) {
      if (pnode._userOwned) {
        graph.nodes[nid] = pnode;
      }
    }
  }

  // Provide clean alias links so `go FTN`, `go Photon`, `go HurwitzLedger` work effortlessly
  return graph;
}

/**
 * Project a `.n` file into clean chalkboard N1 graph node(s) — zero raw code noise!
 */
export function ingestFileIntoGraph(graph, src, { rel, group, defaultParent, leanVerified }) {
  const baseName = path.basename(rel, ".n");

  // 1. Native N1 chalkboard `category` file (e.g. `nc/demos/n1_hurwitz_ledger.n`)
  if (isN1ChalkboardSource(src) && /^\s*(?:#[^\n]*\n|\s)*category\b/.test(src)) {
    const doc = parseN1Document(src);
    const guards = runN1StaticGuards(doc);
    const nid = doc.name || baseName;

    // Register isolated obs in `graph.obs`
    for (const o of doc.obs) {
      graph.obs[o.name] = {
        id: o.name,
        kind: o.op === "=" ? "data" : "bound",
        value: o.valueExpr,
        error: o.tolExpr,
        bound: o.valueExpr,
        source: nid,
      };
    }

    const effSet = new Set();
    for (const fd of guards.fnDiagnostics) fd.effects.forEach((e) => effSet.add(e));
    const hasDisk = effSet.has("Disk");

    const entries = [];
    for (const r of doc.reflects) {
      entries.push({ op: "reflect", name: r.alias, from: r.target, raw: `← ${r.target}` });
    }
    for (const l of doc.laws) {
      const exprC = chalkExpr(l.expr.replace(/\s+/g, " "));
      const isProbe = l.kind === "probe_tear" || l.kind === "probe_saddle";
      const display = isProbe ? formatRefuteChalk(exprC) : exprC;
      entries.push({
        op: isProbe ? "probe_space" : "claim",
        name: l.name,
        expr: exprC,
        raw: `${display} # ${l.name}`,
      });
    }
    for (const mr of guards.matchResults) {
      const exprC = chalkExpr(mr.expr);
      entries.push({
        op: "match",
        name: `m_${mr.obsName}_${mr.line}`,
        obs: mr.obsName,
        expect: mr.refute ? "fail" : "pass",
        raw: `${exprC} ${mr.refute ? "≉" : "≈"} ${mr.obsName}`,
        verdict: `(${mr.lhs} vs ${mr.target})`,
      });
    }
    // Project Universal IO functions cleanly as chalkboard transitions / signatures (NO imperative C loops!)
    for (let i = 0; i < doc.fns.length; i++) {
      const fn = doc.fns[i];
      const fd = guards.fnDiagnostics[i];
      const effs = fn.effects.length > 0 ? `[${fn.effects.join(", ")}]` : "@ U₀";
      const retEnum = doc.enums.find((e) => e.name === fn.retType);
      const retStr = retEnum
        ? retEnum.variants.map((v) => (v.params.length ? `${v.name}(${v.params.map((p) => p.name).join(",")})` : v.name)).join(" | ")
        : fn.retType;
      const diskSuffix = fd && fd.diskTrace && fd.diskTrace !== "Clean" ? ` · ${fd.diskTrace.replace(/ · /g, " ▷ ")}` : "";
      const sig = `${fn.name}(${fn.params.map((p) => p.name).join(", ")}) : ${effs} → ${retStr}${diskSuffix}`;
      entries.push({
        op: "io_flow",
        name: fn.name,
        effects: fn.effects,
        diskTrace: fd?.diskTrace || "Clean",
        raw: sig,
        verdict: fd?.diskTrace?.includes("commit✓") ? "Disk:Clean✓" : (retEnum ? "exhaustive" : ""),
      });
    }

    const ports = [];
    if (effSet.has("Sys") || effSet.has("In")) ports.push("In");
    if (effSet.has("Sys") || effSet.has("Out")) ports.push("Out");
    if (hasDisk) ports.push("Disk(4KiB, CoW)");
    if (effSet.has("Ram")) ports.push("Ram");
    if (effSet.has("Clock")) ports.push("Clock");

    const stateVars = [];
    const stateRegion = doc.regions.find((r) => r.name === "STATE");
    const stateStruct = stateRegion && doc.structs.find((s) => s.name === stateRegion.type);
    if (stateStruct) {
      for (const f of stateStruct.fields) stateVars.push({ name: f.name, type: f.type, init: "0" });
    }

    graph.nodes[nid] = {
      id: nid,
      kind: doc.fns.length > 0 ? "io" : "space",
      group: doc.fns.length > 0 ? "io" : group,
      stage: doc.stage,
      parent: defaultParent,
      deps: defaultParent ? [defaultParent] : [],
      sourcePath: rel,
      ports,
      state: stateVars,
      types: {},
      vars: doc.vars.map((v) => ({ name: v.name, type: chalkType(v.type), on: v.on })),
      where: doc.wheres.map((w) => chalkExpr(w.expr)),
      symbols: doc.maths.map((m) => ({
        name: m.name,
        params: m.params,
        body: chalkExpr(m.body),
        raw: `${m.name}${m.params.length ? `(${m.params.join(", ")})` : ""} = ${chalkExpr(m.body)}`,
      })),
      entries,
    };
    graph.receipts[nid] = graph.receipts[nid] || {
      nc_ok: guards.ok,
      lean_ok: false,
      axioms_ok: false,
      proved: doc.laws.length,
      probes: guards.matchResults.filter((m) => m.refute).length,
      disk: hasDisk ? "Clean" : null,
    };
    graph.fileIndex[rel] = [nid];
    graph.fileIndex[baseName] = [nid];
    return;
  }

  // 2. Pure library / data / compiler files (`nc/lib/*.n`, `nc/toe/data/*.n`, `nc/toe/lib/*.n`, `nc/src/*.n`)
  if (
    rel.startsWith("nc/lib/") ||
    rel.startsWith("nc/toe/data/") ||
    rel.startsWith("nc/toe/lib/") ||
    rel.startsWith("nc/src/")
  ) {
    const symbols = [];
    const entries = [];
    const lines = src.split(/\r?\n/);
    for (let i = 0; i < lines.length; i++) {
      const clean = stripComment(lines[i]).trim();
      if (!clean) continue;
      let m;
      if ((m = /^def\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*\(([^)]*)\))?\s*=\s*(.+)$/.exec(clean))) {
        const params = m[2] ? m[2].split(",").map((p) => p.trim()).filter(Boolean) : [];
        const body = chalkExpr(m[3]);
        const raw = `${m[1]}${params.length ? `(${params.join(", ")})` : ""} = ${body}`;
        symbols.push({ name: m[1], params, body, raw });
        entries.push({ op: "def", name: m[1], raw });
      } else if ((m = /^data\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+?)\s*\+-\s*(.+?)(?:\s+"([^"]*)")?/.exec(clean))) {
        graph.obs[m[1]] = {
          id: m[1],
          kind: "data",
          value: m[2].trim(),
          error: m[3].trim(),
          source: m[4] || baseName,
        };
        entries.push({ op: "obs", name: m[1], raw: `obs ${m[1]} = ${m[2].trim()} ± ${m[3].trim()}` });
      } else if ((m = /^bound\s+([A-Za-z_][A-Za-z0-9_]*)\s*<=\s*(.+?)(?:\s+"([^"]*)")?/.exec(clean))) {
        graph.obs[m[1]] = {
          id: m[1],
          kind: "bound",
          bound: m[2].trim(),
          source: m[3] || baseName,
        };
        entries.push({ op: "obs", name: m[1], raw: `obs ${m[1]} ≤ ${m[2].trim()}` });
      } else if ((m = /^enum\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/.exec(clean))) {
        symbols.push({ name: m[1], params: [], body: "ADT", raw: `type ${m[1]}` });
        entries.push({ op: "type", name: m[1], raw: `type ${m[1]}` });
      } else if ((m = /^fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)/.exec(clean))) {
        const params = m[2] ? m[2].split(",").map((p) => p.trim()).filter(Boolean) : [];
        const raw = `${m[1]}(${params.join(", ")})`;
        symbols.push({ name: m[1], params, body: "fn", raw });
        entries.push({ op: "fn", name: m[1], raw });
      }
    }
    const nid = baseName;
    graph.nodes[nid] = {
      id: nid,
      kind: rel.startsWith("nc/src/") ? "compiler" : "space",
      group,
      stage: rel.startsWith("nc/toe/") ? 5 : rel.startsWith("nc/src/") ? 0 : 3,
      parent: defaultParent,
      deps: defaultParent ? [defaultParent] : [],
      sourcePath: rel,
      ports: [],
      state: [],
      types: {},
      vars: [],
      where: [],
      symbols,
      entries,
    };
    graph.receipts[nid] = graph.receipts[nid] || {
      nc_ok: true,
      lean_ok: Boolean(leanVerified),
      axioms_ok: Boolean(leanVerified),
    };
    graph.fileIndex[rel] = [nid];
    graph.fileIndex[baseName] = [nid];
    return;
  }

  // 3. Canonical `nc` spaces & theories (`FTN.n`, `01_logic_topos_forcing.n`, `showcase.n`, `01_photon.n`, etc.)
  let pos = 0;
  const n = src.length;
  let lastNodeId = defaultParent;
  const createdIds = [];
  while (pos < n) {
    while (pos < n && /\s/.test(src[pos])) pos++;
    if (pos >= n) break;
    if (src[pos] === "#") { while (pos < n && src[pos] !== "\n") pos++; continue; }
    const rest = src.slice(pos);
    const m = /^(space|theory)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*\(\s*stage\s+(\d+)\s*\))?\s*\{/.exec(rest);
    if (m) {
      const kind = m[1];
      const rawId = m[2];
      const stage = m[3] ? parseInt(m[3], 10) : 0;
      const openIdx = pos + m[0].length - 1;
      const closeIdx = findMatchingBrace(src, openIdx);
      const bodyStr = closeIdx === -1 ? src.slice(openIdx + 1) : src.slice(openIdx + 1, closeIdx);

      // Compact canonical display ID for flagship nodes
      const nid = rawId === "FTN_Synthesis" ? "FTN" : rawId;
      const parsedBlock = extractChalkboardNodeFromCanonical(nid, kind, stage, bodyStr, {
        group: stage === 4 ? "FTN" : group,
        parent: lastNodeId,
        sourcePath: rel,
      });
      graph.nodes[nid] = parsedBlock;
      graph.receipts[nid] = graph.receipts[nid] || {
        nc_ok: true,
        lean_ok: Boolean(leanVerified),
        axioms_ok: Boolean(leanVerified),
      };
      createdIds.push(nid);
      lastNodeId = nid;
      pos = closeIdx === -1 ? n : closeIdx + 1;
      continue;
    }
    const nl = src.indexOf("\n", pos);
    pos = nl === -1 ? n : nl + 1;
  }
  if (createdIds.length > 0) {
    graph.fileIndex[rel] = createdIds;
    graph.fileIndex[baseName] = createdIds;
  } else {
    // Fallback index-only file (e.g. `nc/toe/ToE.n` which only `use`s other files)
    const uses = [...src.matchAll(/use\s+"([^"]+)"/g)].map((u) => u[1]);
    graph.nodes[baseName] = {
      id: baseName,
      kind: "space",
      group,
      stage: rel.startsWith("nc/toe/") ? 5 : 0,
      parent: defaultParent,
      deps: uses.map((u) => path.basename(u, ".n")),
      sourcePath: rel,
      ports: [],
      state: [],
      types: {},
      vars: [],
      where: [],
      symbols: [],
      entries: uses.map((u, idx) => ({ op: "reflect", name: `u_${idx}`, from: u, raw: `use ${path.basename(u, ".n")}` })),
    };
    graph.receipts[baseName] = graph.receipts[baseName] || { nc_ok: true, lean_ok: false, axioms_ok: false };
    graph.fileIndex[rel] = [baseName];
    graph.fileIndex[baseName] = [baseName];
  }
}

function extractChalkboardNodeFromCanonical(nid, kind, stage, bodyStr, { group, parent, sourcePath }) {
  const vars = [];
  const where = [];
  const symbols = [];
  const entries = [];
  const deps = parent ? [parent] : [];

  const rawLines = bodyStr.split(/\r?\n/);
  for (let i = 0; i < rawLines.length; i++) {
    const clean = stripComment(rawLines[i]).trim();
    if (!clean) continue;
    for (const part of clean.split(";").map((s) => s.trim()).filter(Boolean)) {
      let m;
      if ((m = /^var\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^\s]+)(?:\s+on\s+(.+))?/.exec(part))) {
        const onStr = m[3] ? chalkExpr(m[3]) : null;
        vars.push({ name: chalkExpr(m[1]), type: onStr ? `${chalkType(m[2])}[${onStr}]` : chalkType(m[2]) });
      } else if ((m = /^where\s+(.+)/.exec(part))) {
        where.push(chalkExpr(m[1]));
      } else if ((m = /^let\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)/.exec(part))) {
        const nm = chalkExpr(m[1]);
        const bd = chalkExpr(m[2]);
        symbols.push({ name: nm, params: [], body: bd, raw: `${nm} = ${bd}` });
      } else if ((m = /^reflect\s+([A-Za-z_][A-Za-z0-9_]*)\s+from\s+([A-Za-z_][A-Za-z0-9_.]*)/.exec(part))) {
        const srcNode = m[2].split(".")[0];
        if (srcNode && !deps.includes(srcNode)) deps.push(srcNode);
        entries.push({ op: "reflect", name: m[1], from: m[2], raw: `← ${m[2]}` });
      } else if ((m = /^(claim|thm)\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.*)/.exec(part))) {
        let rhs = m[3];
        // Collect multi-line theorem/claim type up to `:=` or next declaration keyword
        let k = i + 1;
        while (
          k < rawLines.length &&
          !rhs.includes(":=") &&
          !/^\s*(claim|thm|probe_tear|probe_saddle|paradox|expect_|var|where|let|reflect|def|sweep|audit)\b/.test(stripComment(rawLines[k]))
        ) {
          const nxt = stripComment(rawLines[k]).trim();
          if (!nxt) break;
          rhs = `${rhs} ${nxt}`.trim();
          k++;
        }
        let typeOnly = rhs.includes(":=") ? rhs.split(":=")[0].trim() : rhs;
        if (m[1] === "thm" && typeOnly.includes(" = ")) typeOnly = typeOnly.split(" = ")[0].trim();
        const exprC = chalkExpr(typeOnly.replace(/\s+/g, " "));
        entries.push({ op: m[1], name: m[2], expr: exprC, raw: `${exprC} # ${m[2]}` });
      } else if ((m = /^(probe_tear|probe_saddle|paradox|expect_tear|expect_saddle|expect_lob_block)\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.*)/.exec(part))) {
        let rhs = m[3];
        let k = i + 1;
        while (
          k < rawLines.length &&
          !rhs.includes(":=") &&
          !/^\s*(claim|thm|probe_tear|probe_saddle|paradox|expect_|var|where|let|reflect|def|sweep|audit)\b/.test(stripComment(rawLines[k]))
        ) {
          const nxt = stripComment(rawLines[k]).trim();
          if (!nxt) break;
          rhs = `${rhs} ${nxt}`.trim();
          k++;
        }
        let typeOnly = rhs.includes(":=") ? rhs.split(":=")[0].trim() : rhs;
        if (m[1] === "thm" && typeOnly.includes(" = ")) typeOnly = typeOnly.split(" = ")[0].trim();
        const exprC = chalkExpr(typeOnly.replace(/\s+/g, " "));
        entries.push({ op: "probe_space", name: m[2], expr: exprC, raw: `${formatRefuteChalk(exprC)} # ${m[2]}` });
      } else if ((m = /^sweep\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*:\s*(.*)/.exec(part))) {
        const exprC = chalkExpr(m[3]);
        entries.push({ op: "claim", name: m[1], expr: exprC, raw: `sweep(${m[2]}) ${exprC} # ${m[1]}` });
      } else if ((m = /^def\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^:=]+?)(?::=.*)?$/.exec(part))) {
        const ty = chalkExpr(m[2]);
        symbols.push({ name: m[1], params: [], body: ty, raw: `${m[1]} : ${ty}` });
      }
    }
  }

  return {
    id: nid,
    kind,
    group,
    stage,
    parent,
    deps,
    sourcePath,
    ports: [],
    state: [],
    types: {},
    vars,
    where,
    symbols,
    entries,
  };
}

export function symbolMap(graph) {
  const map = {};
  for (const [nid, node] of Object.entries(graph.nodes)) {
    for (const s of node.symbols || []) {
      map[s.name] = {
        name: s.name,
        owner: nid,
        stage: node.stage,
        def: s.raw || `${s.name} = ${s.body}`,
        uses: [],
      };
    }
  }
  for (const [nid, node] of Object.entries(graph.nodes)) {
    for (const e of node.entries || []) {
      const txt = e.raw || "";
      for (const sname of Object.keys(map)) {
        if (map[sname].owner !== nid && new RegExp(`\\b${sname.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\b`).test(txt)) {
          if (map[sname].uses.length < 12) map[sname].uses.push([nid, txt]);
        }
      }
    }
  }
  return map;
}

export function stageChain(graph, nid) {
  const chain = [nid];
  let cur = graph.nodes[nid];
  while (cur && cur.parent && graph.nodes[cur.parent]) {
    const p = cur.parent;
    if (chain.includes(p)) break;
    chain.push(p);
    cur = graph.nodes[p];
  }
  return chain.join(" < ");
}

function formatRefuteChalk(exprC) {
  // Turn `lhs = rhs` into `lhs ≠ rhs`; turn inequalities/other props into `¬(...)`
  if (/ = /.test(exprC) && !/[≥≤<>]/.test(exprC)) {
    return exprC.replace(" = ", " ≠ ");
  }
  return `¬(${exprC})`;
}

/**
 * Parse ONE zero-keyword chalkboard statement inside a node (Math, Logic, Obs, AND Universal IO).
 *
 * Zero-keyword forms:
 *   - `UnitHQ := { ‖q‖² = 1 }`                   (refinement subobject of ℍ)
 *   - `P5_NORM := 5 ± 0` / `ZERO_GAP := ≤ 0`     (quarantined obs)
 *   - `gen, norm_acc := 0`                       (typed/untyped state)
 *   - `← Node.decl`                              (strict s < t reflection)
 *   - `f(q) = ‖q‖² − Re(q)²`                     (pure symbol def)
 *   - `‖a·b‖² = ‖a‖²·‖b‖²`                       (4D ℍ claim, free vars default to ℍ)
 *   - `a·b ≠ b·a` / `¬(expr)`                    (refutation / tear probe)
 *   - `‖P₅‖² ≈ P5_NORM` / `‖P₅‖² ≉ P13_NORM`    (quarantined obs match / mismatch)
 *   - `In(1B*) ▷ to_upper ▷ Out`                 (Universal IO flow, effects inferred)
 *   - `write(pay) ▷ fsync() ▷ commit(super)`     (Disk Clean→Dirty→fsync→Clean→commit)
 *   - `¬(@ U₀ ▷ ram.load64(p))`                  (IO effect refutation)
 */
export function parseChalkboardStatement(graph, node, rawLine) {
  const raw = rawLine.trim();
  const tagMatch = /#\s*([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*$/.exec(raw);
  const tag = tagMatch ? normalizeSubscripts(tagMatch[1]) : null;
  const body = stripComment(raw).trim();

  // 0a. Zero-keyword `:=` declarations: subobject `{ ... }`, quarantined obs (`±` / `≤`), or state (`0`)
  let m = /^([A-Za-z_][A-Za-z0-9_₀-₉,\s]*)\s*:=\s*([\s\S]+)$/.exec(body);
  if (m) {
    const lhs = m[1].trim();
    const rhs = m[2].trim();
    // Subobject refinement: `UnitHQ := { ‖q‖² = 1 }` or `UnitHQ := { q : ℍ₀, ‖q‖² = 1 }`
    const braceM = /^\{\s*([\s\S]+?)\s*\}$/.exec(rhs);
    if (braceM) {
      const inner = braceM[1].trim();
      const typedM = /^([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^,}]+)(?:,\s*([\s\S]+))?$/.exec(inner);
      if (typedM) {
        return { op: "type_def", name: lhs, base: chalkType(typedM[2].trim()), on: typedM[3] ? typedM[3].trim() : null, raw };
      }
      return { op: "type_def", name: lhs, base: "ℍ", on: inner, raw };
    }
    // Quarantined obs bound: `ZERO_GAP := ≤ 0` or `ZERO_GAP := <= 0`
    const boundM = /^(?:≤|<=)\s*(.+)$/.exec(rhs);
    if (boundM) {
      return {
        op: "obs_def",
        id: lhs,
        obs: { id: lhs, kind: "bound", bound: boundM[1].trim(), source: node.id },
        raw,
      };
    }
    // Quarantined obs measurement: `P5_NORM := 5 ± 0`
    if (/±|\+-/.test(rhs)) {
      const parts = rhs.split(/±|\+-/).map((s) => s.trim());
      return {
        op: "obs_def",
        id: lhs,
        obs: { id: lhs, kind: "data", value: parts[0] || "0", error: parts[1] || "0", source: node.id },
        raw,
      };
    }
    // State registers: `gen, norm_acc := 0`
    const names = lhs.split(",").map((s) => s.trim()).filter(Boolean);
    return {
      op: "state",
      items: names.map((nm) => ({ name: nm, type: "u64", init: rhs })),
      raw,
    };
  }

  // 1. Legacy `ports In, Out, Disk(CoW), Ram`
  m = /^ports\s+(.+)$/.exec(body);
  if (m) {
    return { op: "ports", ports: m[1].split(",").map((s) => s.trim()).filter(Boolean), raw };
  }

  // 2. Legacy `state gen:u64 = 0, acc:u64 = 0`
  m = /^state\s+(.+)$/.exec(body);
  if (m) {
    const items = m[1].split(",").map((chunk) => {
      const sm = /^([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*:\s*([A-Za-z0-9_]+)(?:\s*=\s*(.+))?$/.exec(chunk.trim());
      if (!sm) throw new Error(`bad state decl '${chunk.trim()}'`);
      return { name: sm[1], type: sm[2], init: (sm[3] || "0").trim() };
    });
    return { op: "state", items, raw };
  }

  // 3. Legacy `type UnitHQ = { q : ℍ, ‖q‖² = 1 }`
  m = /^type\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*\{\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^,}]+)(?:,\s*([^}]+))?\s*\}$/.exec(body);
  if (m) {
    return { op: "type_def", name: m[1], base: chalkType(m[3].trim()), on: m[4] ? m[4].trim() : null, raw };
  }

  // 4. Reflection: `← Node.decl` or `from Node.decl` (strict s < t!)
  m = /^(?:←|from)\s+([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_]*)$/.exec(body);
  if (m) {
    const srcNode = graph.nodes[m[1]];
    if (srcNode && srcNode.stage >= node.stage) {
      throw new Error(`Lob arrow-of-time block: s${node.stage} cannot reflect ${m[1]} (s${srcNode.stage}); requires s < t`);
    }
    return { op: "reflect", name: tag || `r_${m[2]}`, from: `${m[1]}.${m[2]}`, raw: `← ${m[1]}.${m[2]}` };
  }

  // 5. Subobject / explicit variable annotation: `q : ℍ₀` or `a, b : ℍ` (optional in post-FTN spaces!)
  m = /^(?:vars\s+)?([A-Za-z_][A-Za-z0-9_₀-₉,\s]*)\s*:\s*(ℍ₀|ℍ|ℝ≥0|ℝ|ℂ|HQ|PureHQ|R_nonneg|R|C|UnitHQ|[A-Z][A-Za-z0-9_]*)(?:\s*\|\s*(.+))?$/.exec(body);
  if (m && !body.includes("▷") && !body.includes("→") && !body.includes("matches") && !body.includes("≈") && !body.includes("≉")) {
    const vnames = m[1].split(",").map((s) => s.trim()).filter(Boolean);
    const rawType = m[2].trim();
    const vtype = chalkType(rawType);
    if (node.stage > 4 && (rawType === "R" || rawType === "R_nonneg" || rawType === "C" || rawType === "ℝ" || rawType === "ℝ≥0" || rawType === "ℂ")) {
      throw new Error(
        `FTN-GUARD: non-4D variable '${rawType}' leaves FTN's 4D HQ closure (use ℍ / ℍ₀ and extract scalars via Re(q) or ‖q‖²)`
      );
    }
    const wheres = m[3] ? [m[3].trim()] : [];
    return { op: "vars", vars: vnames.map((nm) => ({ name: nm, type: vtype })), wheres, raw };
  }

  // 6. Universal IO chalkboard pipeline (`▷`), effects inferred automatically:
  //    `In(1B*) ▷ to_upper ▷ fnv_step ▷ Out`
  //    `write(pay) ▷ fsync() ▷ commit(super)`
  //    `¬(@ U₀ ▷ ram.load64(p))`
  if (body.includes("▷")) {
    let isRefute = false;
    let rest = body;
    if (/^¬\s*\(([\s\S]+)\)$/.test(body)) {
      isRefute = true;
      rest = body.replace(/^¬\s*\(([\s\S]+)\)$/, "$1").trim();
    } else if (/^refute\s+/.test(body)) {
      isRefute = true;
      rest = body.replace(/^refute\s+/, "").trim();
    }
    const nmMatch = /^([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*:\s*([\s\S]+)$/.exec(rest);
    const name = nmMatch ? nmMatch[1] : (tag || `io_${(node.entries?.length || 0) + 1}`);
    const rhs = nmMatch ? nmMatch[2].trim() : rest;
    const effMatch = /\[([^\]]+)\]/.exec(rhs);
    const declaredEffs = effMatch ? effMatch[1].split(",").map((s) => s.trim()) : null;
    const flowPart = rhs.includes("·") ? rhs.slice(rhs.indexOf("·") + 1).trim() : rhs;
    const steps = flowPart.split("▷").map((s) => s.trim()).filter(Boolean);
    const check = verifyIOPipelineSteps(steps, declaredEffs);

    if (isRefute) {
      if (check.ok) {
        throw new Error(`refutation failed: IO flow '${flowPart}' is actually valid (${check.verdict})`);
      }
      return { op: "io_refute", name, raw: `¬(${flowPart})`, verdict: check.reason };
    }
    if (!check.ok) {
      throw new Error(check.reason);
    }
    const effs = declaredEffs || check.inferredEffects;
    const effTag = effs.length > 0 ? `${effs.join(",")} · ` : "";
    return {
      op: "io_flow",
      name,
      effects: effs,
      pipeline: steps,
      raw: flowPart,
      verdict: `${effTag}${check.verdict}`,
    };
  }

  // 7. Quarantined Obs match / mismatch: `expr ≈ OBS` | `expr ≉ OBS` (and legacy `matches`)
  m = /^([\s\S]+?)\s*(≈|≉)\s*([A-Za-z_][A-Za-z0-9_]*)$/.exec(body);
  if (m) {
    const obsId = m[3];
    if (!graph.obs[obsId]) throw new Error(`unknown obs '${obsId}' (define with '${obsId} := val ± err')`);
    return {
      op: "match",
      name: tag || `m_${obsId}`,
      expr: m[1].trim(),
      obs: obsId,
      expect: m[2] === "≉" ? "fail" : "pass",
      raw,
    };
  }
  m = /^(refute\s+)?([\s\S]+?)\s+matches\s+([A-Za-z_][A-Za-z0-9_]*)$/.exec(body);
  if (m) {
    const obsId = m[3];
    if (!graph.obs[obsId]) throw new Error(`unknown obs '${obsId}' (define with '${obsId} := val ± err')`);
    return {
      op: "match",
      name: tag || `m_${obsId}`,
      expr: m[2].trim(),
      obs: obsId,
      expect: m[1] ? "fail" : "pass",
      raw: `${m[2].trim()} ${m[1] ? "≉" : "≈"} ${obsId}`,
    };
  }

  // 8. Pure symbol definition: `f(x, y) = expr` (where LHS is not a built-in operator call)
  const BUILTINS = new Set(["Re", "re", "Im", "im", "norm_sq", "conj", "qx", "qy", "qz", "λ", "compass_eig", "gap", "V̇", "quat"]);
  m = /^([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*\(([^()]*)\)\s*=\s*([^=].*)$/.exec(body);
  if (m && !BUILTINS.has(m[1]) && !body.includes("==")) {
    const params = m[2].split(",").map((s) => s.trim()).filter(Boolean);
    for (const oid of Object.keys(graph.obs)) {
      if (new RegExp(`\\b${oid}\\b`).test(m[3])) {
        throw new Error(`obs quarantine violation: '${oid}' cannot enter pure symbol '${m[1]}'`);
      }
    }
    return { op: "symbol", name: m[1], params, body: m[3].trim(), raw };
  }

  // 9. Zero-keyword refutation probes: `a·b ≠ b·a` | `¬(expr)` | legacy `refute expr`
  if (body.includes("≠") || body.includes("!=")) {
    const eqExpr = body.replace(/≠|!=/, "=");
    return { op: "probe_space", name: tag || `tear_${(node.entries?.length || 0) + 1}`, expr: eqExpr, raw };
  }
  m = /^¬\s*\(([\s\S]+)\)$/.exec(body);
  if (m) {
    return { op: "probe_space", name: tag || `tear_${(node.entries?.length || 0) + 1}`, expr: m[1].trim(), raw };
  }
  m = /^refute\s+(.+)$/.exec(body);
  if (m) {
    return { op: "probe_space", name: tag || `tear_${(node.entries?.length || 0) + 1}`, expr: m[1].trim(), raw: formatRefuteChalk(m[1].trim()) };
  }

  // 10. Bare chalkboard claim / equation / inequality: `‖a·b‖² = ‖a‖²·‖b‖²` (free vars default to ℍ)
  if (/[=≤≥<>]/.test(body)) {
    for (const oid of Object.keys(graph.obs)) {
      if (new RegExp(`\\b${oid}\\b`).test(body)) {
        throw new Error(`obs quarantine violation: '${oid}' cannot enter pure claim; use '<expr> ≈ ${oid}'`);
      }
    }
    return { op: "claim", name: tag || `law_${(node.entries?.length || 0) + 1}`, expr: body, raw };
  }

  throw new Error(`unrecognized chalkboard line '${raw}'`);
}

/**
 * Verify a Universal IO chalkboard pipeline (`step₁ ▷ step₂ ▷ ...`):
 *   - Checks graded effects (`@ U₀` pure vs `[Ram, Disk, In, Out, Sys, Clock]`)
 *   - Checks Disk `Clean → Dirty → fsync → Clean → commit` crash-safety typestate!
 */
export function verifyIOPipelineSteps(steps, declaredEffs) {
  let diskState = "Clean";
  const needed = new Set();
  const isPureExplicit = steps.some((s) => /@\s*U[₀0]/.test(s));

  for (const step of steps) {
    if (/\b(?:write|disk\.write)\s*\(/.test(step)) {
      needed.add("Disk");
      diskState = "Dirty";
    } else if (/\b(?:fsync|disk\.fsync)\s*\(/.test(step)) {
      needed.add("Disk");
      diskState = "Clean";
    } else if (/\b(?:commit|disk\.commit)\s*\(/.test(step)) {
      needed.add("Disk");
      if (diskState !== "Clean") {
        return { ok: false, reason: "Dirty→commit blocked: insert fsync() barrier before commit()", inferredEffects: [...needed] };
      }
    } else if (/\b(?:read|disk\.read|recover)\s*\(/.test(step)) {
      needed.add("Disk");
    } else if (/\b(?:ram\.|load64|store64|load8|store8)/.test(step)) {
      needed.add("Ram");
    } else if (/\b(?:In\b|sys\.in)/.test(step)) {
      needed.add("In");
    } else if (/\b(?:Out\b|sys\.out)/.test(step)) {
      needed.add("Out");
    } else if (/\b(?:clock\.ns)/.test(step)) {
      needed.add("Clock");
    }
  }

  if (isPureExplicit && needed.size > 0) {
    return { ok: false, reason: `effect [${[...needed].join(", ")}] blocked at @ U₀`, inferredEffects: [...needed] };
  }

  if (declaredEffs) {
    const dec = new Set(declaredEffs);
    const has = (e) => dec.has(e) || ((e === "In" || e === "Out") && dec.has("Sys"));
    const missing = [...needed].filter((e) => !has(e));
    if (missing.length > 0) {
      return { ok: false, reason: `undeclared effect [${missing.join(", ")}] (declared [${declaredEffs.join(", ")}])`, inferredEffects: [...needed] };
    }
  }

  const verdict = needed.has("Disk")
    ? `Disk:${diskState}`
    : needed.has("In") && needed.has("Out")
      ? "streaming IO safe"
      : "verified";
  return { ok: true, verdict, inferredEffects: [...needed] };
}

/**
 * Resolve any navigation target (`/`, `..`, `obs:X`, `sym:X`, node ID, file basename, or rel path).
 */
export function resolveGraphTarget(graph, rawTarget) {
  const t = String(rawTarget || "/").trim();
  if (!t || t === "/" || t === "home") return "/";
  if (t === "..") {
    const cur = graph.cursor || "/";
    if (cur === "/" || cur.startsWith("obs:") || cur.startsWith("sym:")) return "/";
    const node = graph.nodes[cur];
    if (node && node.parent && graph.nodes[node.parent]) return node.parent;
    return "/";
  }
  if (t.startsWith("obs:") || t.startsWith("sym:")) return t;
  if (graph.nodes[t]) return t;
  if (graph.fileIndex && graph.fileIndex[t] && graph.fileIndex[t].length > 0) {
    return graph.fileIndex[t][0];
  }
  const stripped = t.replace(/\.n$/, "");
  if (graph.nodes[stripped]) return stripped;
  if (graph.fileIndex && graph.fileIndex[stripped] && graph.fileIndex[stripped].length > 0) {
    return graph.fileIndex[stripped][0];
  }
  if (graph.obs && graph.obs[t]) return `obs:${t}`;
  const syms = symbolMap(graph);
  if (syms[t]) return `sym:${t}`;
  // Case-insensitive fallback on node IDs and file basenames
  const lower = stripped.toLowerCase();
  for (const nid of Object.keys(graph.nodes)) {
    if (nid.toLowerCase() === lower) return nid;
  }
  for (const [k, ids] of Object.entries(graph.fileIndex || {})) {
    if (k.toLowerCase() === lower || k.toLowerCase().endsWith(`/${lower}.n`)) {
      if (ids.length > 0) return ids[0];
    }
  }
  return null;
}

/**
 * Compile a live chalkboard graph node into N1 chalkboard source for `nc` verification / Lean 4 export.
 */
export function compileNodeToN1Source(graph, node) {
  const uk = computeMinUniverse(node);
  const lines = [];
  const hasReflect = (node.entries || []).some((e) => e.op === "reflect");
  if (node.stage > 4 && !hasReflect) {
    lines.push("  reflect ftn_norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative");
  }
  // Include any obs referenced by matches in this node
  const usedObs = new Set();
  for (const e of node.entries || []) {
    if (e.op === "match" && e.obs && graph.obs[e.obs]) usedObs.add(e.obs);
  }
  for (const oid of usedObs) {
    const o = graph.obs[oid];
    if (o.kind === "bound") lines.push(`  obs ${oid} ≤ ${o.bound}`);
    else lines.push(`  obs ${oid} = ${o.value} ± ${o.error}`);
  }
  for (const v of node.vars || []) {
    const rawT = v.type.replace(/\[.*\]$/, "");
    const canonT = rawT === "ℍ" ? "HQ" : rawT === "ℍ₀" ? "PureHQ" : rawT === "ℂ" ? "C" : rawT === "ℝ≥0" ? "R_nonneg" : rawT === "ℝ" ? "R" : rawT;
    const onM = /\[(.+)\]$/.exec(v.type);
    lines.push(`  var ${v.name} : ${canonT}${onM ? ` on ${onM[1]}` : ""}`);
  }
  for (const w of node.where || []) {
    lines.push(`  where ${w}`);
  }
  for (const s of node.symbols || []) {
    if (s.body && s.body !== "fn" && s.body !== "ADT") {
      lines.push(`  math ${s.name}${s.params && s.params.length ? `(${s.params.join(", ")})` : ""} = ${s.body}`);
    }
  }
  for (const e of node.entries || []) {
    if (e.op === "reflect") {
      lines.push(`  reflect ${e.name} from ${e.from}`);
    } else if (e.op === "claim" && e.expr) {
      lines.push(`  law ${e.name} : ${e.expr}`);
    } else if (e.op === "probe_space" && e.expr) {
      lines.push(`  probe_tear ${e.name} : ${e.expr}`);
    } else if (e.op === "match") {
      lines.push(`  ${e.expect === "fail" ? "refute " : ""}${e.expr} matches ${e.obs}`);
    }
  }
  return `category ${node.id} @ ${uTag(uk)} (stage ${node.stage}) {\n${lines.join("\n")}\n}\n`;
}
