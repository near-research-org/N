/**
 * N1 HyperTUI v3 Chalkboard Frame & Stateful Diff Renderer
 * (`plugins/n1/server/n1_render.mjs`)
 *
 * Pure chalkboard frames (zero code dumps, zero URLs, zero Markdown walls):
 *   - `@/`          Category web grouped by math / FTN / physics / io / obs
 *   - `@Node < ...` Chalkboard node with true lowest universe U_k, types, ports,
 *                   state, vars, defs, 1-indexed bare entries (✓ / ⊘), scope/locked
 *   - `@sym:<name>` Symbol definition & backlinks across the category web
 *   - `@obs:<id>`   Quarantined observation & every match/refutation verdict
 *   - Compact unified diffs when editing in place on the same node!
 */

import { computeMinUniverse, stageChain, symbolMap, uTag } from "./n1_graph.mjs";

export function uSub(n) {
  return uTag(n).slice(1);
}

/**
 * Render the current cursor of the unified N1 graph as a crisp chalkboard frame.
 */
export function renderGraphFrame(graph, note = "") {
  const cur = graph.cursor || "/";
  const nodes = graph.nodes || {};
  const obs = graph.obs || {};
  const receipts = graph.receipts || {};
  const syms = symbolMap(graph);

  const lines = [];
  if (note) lines.push(note);

  // 1. Root category web `@/`
  if (cur === "/") {
    const totalNodes = Object.keys(nodes).length;
    const totalFiles = Object.keys(graph.fileIndex || {}).filter((k) => k.endsWith(".n")).length;
    lines.push(`@/  [N1 category web · ${totalFiles} .n files · ${totalNodes} nodes · 4D ℍ closure · nc✓]`);
    const groups = { math: [], FTN: [], physics: [], io: [], demos: [], nc: [] };
    for (const [nid, n] of Object.entries(nodes)) {
      const g = n.group || (n.kind === "io" ? "io" : n.stage === 4 ? "FTN" : n.stage >= 5 ? "physics" : "math");
      (groups[g] || groups.math).push(nid);
    }
    const maxPerGroup = { math: 6, FTN: 4, physics: 5, io: 4, demos: 4, nc: 4 };
    for (const gname of ["math", "FTN", "physics", "io", "demos", "nc"]) {
      const list = groups[gname] || [];
      if (list.length === 0) continue;
      const cap = maxPerGroup[gname] || 5;
      const shown = list.slice(0, cap).map((nid) => {
        const n = nodes[nid];
        const r = receipts[nid] || {};
        const mark = r.lean_ok && r.axioms_ok ? "✓L" : r.nc_ok ? "✓" : "·";
        const uk = uTag(computeMinUniverse(n));
        return `${nid}(${uk},s${n.stage},${(n.entries || []).length}${mark})`;
      });
      const extra = list.length > cap ? `  (+${list.length - cap})` : "";
      lines.push(`  ${gname.padEnd(7, " ")}  ${shown.join("  ")}${extra}`);
    }
    const obsKeys = Object.keys(obs);
    if (obsKeys.length > 0) {
      const cap = 6;
      const tags = obsKeys.slice(0, cap).map((oid) => {
        let p = 0, f = 0;
        for (const n of Object.values(nodes)) {
          for (const e of n.entries || []) {
            if (e.op === "match" && e.obs === oid) {
              if (e.expect === "pass") p++;
              else f++;
            }
          }
        }
        return `${oid}(${p}+/${f}-)`;
      });
      const extra = obsKeys.length > cap ? `  (+${obsKeys.length - cap})` : "";
      lines.push(`  obs      ${tags.join("  ")}${extra}`);
    }
    lines.push("> go <name|file|sym|obs> | new <id> <theory|space|io> <stage> [parent] | obs <spec> | !lean");
    return lines.join("\n");
  }

  // 2. Quarantined Obs inspector `@obs:<id>`
  if (cur.startsWith("obs:")) {
    const oid = cur.slice(4);
    const o = obs[oid];
    if (!o) return `unknown obs '${oid}'\n> go /`;
    const spec = o.kind === "bound" ? `≤ ${o.bound}` : `${o.value} ± ${o.error}`;
    lines.push(`@obs:${oid}  [${spec} · ${o.source || "quarantined"}]`);
    for (const [nid, n] of Object.entries(nodes)) {
      for (const e of n.entries || []) {
        if (e.op === "match" && e.obs === oid) {
          const tag = e.expect === "pass" ? "✓" : "⊘";
          lines.push(`  ${tag}  ${nid}: ${e.raw}  ${e.verdict || ""}`.trimEnd());
        }
      }
    }
    lines.push("> go <node|..|/>");
    return lines.join("\n");
  }

  // 3. Symbol / Morphism inspector `@sym:<name>`
  if (cur.startsWith("sym:")) {
    const sname = cur.slice(4);
    const info = syms[sname];
    if (!info) return `unknown symbol '${sname}'\n> go /`;
    lines.push(`@sym:${sname}  [s${info.stage} · born in ${info.owner}]`);
    lines.push(`  ${info.def}`);
    for (const [nid, raw] of info.uses) {
      lines.push(`  ← ${nid}: ${raw}`);
    }
    lines.push("> go <node|..|/>");
    return lines.join("\n");
  }

  // 4. Category / Theory / Space / IO Node `@<id>`
  const n = nodes[cur];
  if (!n) {
    graph.cursor = "/";
    return renderGraphFrame(graph, note);
  }
  const rec = receipts[cur] || {};
  const uk = uTag(computeMinUniverse(n));
  const status = rec.lean_ok && rec.axioms_ok ? "lean✓ 0ax" : rec.nc_ok ? "nc✓" : "draft";
  const diskTag = rec.disk ? ` · Disk:${rec.disk}` : "";
  lines.push(`@${stageChain(graph, cur)}  [${uk} · s${n.stage} ${n.kind} · ${status}${diskTag}]`);

  // Refinement subobjects (omit redundant `q : ℍ` when carrier is ℍ)
  for (const [tname, rf] of Object.entries(n.types || {})) {
    if (rf.base === "ℍ" && rf.on) {
      lines.push(`  ${tname} := { ${rf.on} }`);
    } else {
      const onS = rf.on ? `, ${rf.on}` : "";
      lines.push(`  ${tname} := { q : ${rf.base}${onS} }`);
    }
  }
  // Universal IO ports & typed state (for IO nodes)
  if (n.ports && n.ports.length > 0) {
    lines.push(`  ports  ${n.ports.join(", ")}`);
  }
  if (n.state && n.state.length > 0) {
    const allSameInit = n.state.every((s) => s.init === n.state[0].init);
    if (allSameInit && n.state.length > 1) {
      lines.push(`  state  ${n.state.map((s) => s.name).join(", ")} := ${n.state[0].init}`);
    } else {
      lines.push(`  state  ${n.state.map((s) => `${s.name} := ${s.init}`).join(", ")}`);
    }
  }
  // Domain vars & where constraints
  if (n.vars && n.vars.length > 0) {
    const vStr = n.vars.map((v) => `${v.name}:${v.type}`).join(", ");
    const wStr = n.where && n.where.length > 0 ? ` | ${n.where.join(", ")}` : "";
    lines.push(`  vars   ${vStr}${wStr}`);
  }
  // Pure symbols born here
  if (n.symbols && n.symbols.length > 0) {
    const names = n.symbols.map((s) => s.name);
    lines.push(`  defs   ${names.slice(0, 14).join("  ")}${names.length > 14 ? `  (+${names.length - 14})` : ""}`);
  }

  // 1-indexed pure chalkboard entries
  const entries = n.entries || [];
  const limit = 40;
  entries.slice(0, limit).forEach((e, idx) => {
    const num = String(idx + 1).padStart(2, " ");
    const isRefute = e.op === "probe_space" || e.op === "probe_paradox" || e.op === "probe_lob" || e.op === "io_refute" || (e.op === "match" && e.expect === "fail");
    const mark = isRefute ? "⊘" : "✓";
    const extra = e.verdict ? ` ${e.verdict.startsWith("(") || e.verdict.startsWith("[") ? e.verdict : `[${e.verdict}]`}` : "";
    lines.push(`  ${num}  ${e.raw}  ${mark}${extra}`);
  });
  if (entries.length > limit) {
    lines.push(`  … +${entries.length - limit} more entries`);
  }

  // Compact legal scope vs arrow-of-time locked symbols (prioritize stdlib & FTN backbone)
  const coreOwners = new Set(["stdlib", "categories", "FTN", n.id, n.parent, ...(n.deps || [])]);
  const inScopeAll = Object.values(syms).filter((s) => s.stage <= n.stage && (coreOwners.has(s.owner) || s.owner.startsWith("FTN_")));
  const inScope = [...new Set(inScopeAll.map((s) => s.name))].sort();
  const lockedAll = Object.values(syms).filter((s) => s.stage > n.stage && s.owner !== "01_ast_lex" && !s.owner.startsWith("0"));
  const locked = [...new Set(lockedAll.map((s) => s.name))].sort();
  if (inScope.length > 0) {
    lines.push(`scope: ${inScope.slice(0, 14).join(" ")}${inScope.length > 14 ? ` (+${inScope.length - 14})` : ""}`);
  }
  if (locked.length > 0) {
    lines.push(`locked: ${locked.slice(0, 10).join(" ")}`);
  }

  const runHint = n.kind === "io" ? " | !run [stdin]" : "";
  lines.push(`> go <name|..|/> | <stmt> | ? <expr>${runHint} | rm <n> | !lean`);
  return lines.join("\n");
}

/**
 * Compute ultra-compact stateful diff between prior frame and current frame on the same node.
 */
export function compactFrameDiff(cursor, prevFrame, nextFrame) {
  if (prevFrame === nextFrame) return `@${cursor} (no changes)`;
  const prevLines = prevFrame.split("\n");
  const nextLines = nextFrame.split("\n");
  const out = [`@${cursor}`];
  const prevSet = new Set(prevLines);
  const nextSet = new Set(nextLines);
  for (const l of prevLines) {
    if (!nextSet.has(l)) out.push(`- ${l}`);
  }
  for (const l of nextLines) {
    if (!prevSet.has(l)) out.push(`+ ${l}`);
  }
  return out.join("\n");
}

/**
 * Render Universal IO execution card in matching minimal N1 chalkboard style.
 */
export function renderRunFrame({ label, runResult, diskStateLabel }) {
  const lines = [];
  const badge = runResult.crashed
    ? "⚡ power_loss"
    : runResult.ok
      ? `✓ exit 0 · ${runResult.io_ops} IO ops · ${runResult.committed_blocks} blocks`
      : `⊘ exit ${runResult.exit_code}`;
  lines.push(`@${label}  [!run · ${badge}${diskStateLabel ? ` · Disk:${diskStateLabel}` : ""}]`);
  if (runResult.crashed) {
    lines.push(`  ⚡ ${runResult.crashed} (un-fsynced writes discarded; committed superblock intact)`);
  }
  const out = (runResult.stdout || "").trimEnd();
  if (out) {
    for (const l of out.split("\n")) lines.push(`  │ ${l}`);
  }
  if (runResult.io_trace && runResult.io_trace.length > 0) {
    lines.push(`  trace: ${runResult.io_trace.slice(0, 10).join(" ▷ ")}${runResult.io_ops > 10 ? " ▷ …" : ""}`);
  }
  lines.push(`> !run | go ${label} | go / | !lean`);
  return lines.join("\n");
}

/**
 * Render static check / rejection card cleanly (zero code wall!).
 */
export function renderCheckFrame({ label, ok, summary, errors = [], matchResults = [], hints = [] }) {
  const lines = [];
  lines.push(`@${label}  [${ok ? "✓ verified" : "⊘ rejected"}${summary ? ` · ${summary.replace(/^KERNEL SUMMARY:\s*/, "")}` : ""}]`);
  for (const e of errors) lines.push(`  ⊘ ${e}`);
  for (const m of matchResults) {
    lines.push(`  ${m.ok ? "✓" : "⊘"} ${m.refute ? "refute " : ""}${m.expr} matches ${m.obsName}  (${m.lhs} vs ${m.target})`);
  }
  for (const h of hints) lines.push(`  → ${h}`);
  lines.push(`> go ${label} | ? <expr> | go /`);
  return lines.join("\n");
}
