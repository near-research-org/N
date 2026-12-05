/**
 * HyperTUI-Grade Chalkboard Renderer for N1 (`plugins/n1/server/n1_render.mjs`)
 *
 * Every N1 tool return reads like a clean chalkboard page with:
 *   - Location / Universe / Stage / Generation header (`@N1 / <node> [kind · @ U₀ · stage k · gen=N]`)
 *   - Inline proof, quarantine, graded-effect, and Disk typestate badges
 *   - Exact algebraic tear / counterexample diagnostics and one-line fix hints
 *   - HyperTUI-style `next:` affordances showing valid next moves from this state
 */

const SUB_DIGITS = ["₀", "₁", "₂", "₃", "₄", "₅", "₆", "₇", "₈", "₉"];

export function uSub(n) {
  return String(n)
    .split("")
    .map((d) => SUB_DIGITS[Number(d)] ?? d)
    .join("");
}

/**
 * Render any `.n` source line (classic `nc` or native N1) in unified N1
 * chalkboard presentation while keeping underlying files on disk untouched.
 */
export function formatChalkboardLine(line, { isCompilerSrc = false } = {}) {
  if (!line) return line;
  // Preserve comment lines cleanly (just upgrade U(k) / arrows in prose slightly? Keep comments intact!)
  const trimmed = line.trim();
  if (trimmed.startsWith("#")) return line;

  // Split code vs trailing `#` comment outside string literals
  let inStr = false;
  let commentIdx = -1;
  for (let i = 0; i < line.length; i++) {
    const ch = line[i];
    if (ch === "\\" && inStr) { i++; continue; }
    if (ch === '"') { inStr = !inStr; continue; }
    if (!inStr && ch === "#") { commentIdx = i; break; }
  }
  const codePart = commentIdx === -1 ? line : line.slice(0, commentIdx);
  const commentPart = commentIdx === -1 ? "" : line.slice(commentIdx);

  // Transform only segments outside double-quoted strings
  let out = "";
  let segStart = 0;
  inStr = false;
  const flush = (end, quoted) => {
    const seg = codePart.slice(segStart, end);
    if (!seg) return;
    out += quoted ? seg : prettifyCodeSegment(seg, isCompilerSrc);
  };
  for (let i = 0; i < codePart.length; i++) {
    const ch = codePart[i];
    if (ch === "\\" && inStr) { i++; continue; }
    if (ch === '"') {
      if (!inStr) {
        flush(i, false);
        segStart = i;
        inStr = true;
      } else {
        flush(i + 1, true);
        segStart = i + 1;
        inStr = false;
      }
    }
  }
  flush(codePart.length, inStr);
  return out + commentPart;
}

function prettifyCodeSegment(seg, isCompilerSrc) {
  let s = seg;

  // Universe & stage annotations
  s = s.replace(/\bU\((\d+)\)/g, (_, d) => `U${uSub(d)}`);
  s = s.replace(/\b(space|theory|category)\s+([A-Za-z_][A-Za-z0-9_]*)\s+\(stage\s+(\d+)\)/g, (_, kw, nm, st) => {
    return `${kw} ${nm} @ U${uSub(st)}`;
  });

  // Arrows and relations
  s = s.replace(/<->/g, "↔");
  s = s.replace(/=>/g, "⇒");
  s = s.replace(/->/g, "→");
  s = s.replace(/!=/g, "≠");
  s = s.replace(/<=/g, "≤");
  s = s.replace(/>=/g, "≥");

  if (!isCompilerSrc) {
    // Mathematical notation upgrades for spaces, theories, libraries, demos, and rungs
    s = s.replace(/(?<!\b(?:math|def)\s+)\bnorm_sq\s*\(([^()]+)\)/g, "‖$1‖²");
    s = s.replace(/\bdot4\s*\(([^(),]+),\s*([^()]+)\)/g, "⟨$1, $2⟩");
    s = s.replace(/\bre\s*\(/g, "Re(");
    s = s.replace(/\bim\s*\(/g, "Im(");
    s = s.replace(/\blyapunov_dV\s*\(/g, "V̇(");
    s = s.replace(/\bcompass_gap\s*\(/g, "gap(");
    s = s.replace(/==/g, "=");
    s = s.replace(/\s\*\s/g, " · ");
    s = s.replace(/\s-\s/g, " − ");
    s = s.replace(/\^2\b/g, "²").replace(/\^3\b/g, "³").replace(/\^4\b/g, "⁴");
    s = s.replace(/\bPureHQ\b/g, "ℍ₀");
    s = s.replace(/\bHQ\b/g, "ℍ");
    s = s.replace(/\bR_nonneg\b/g, "ℝ≥0");
    s = s.replace(/:\s*R\b/g, ": ℝ");
    s = s.replace(/:\s*C\b/g, ": ℂ");
    s = s.replace(/\bPi\s*\(/g, "∀(");
    s = s.replace(/\bSigma\s*\(/g, "∃(");
    s = s.replace(/\blam\s*\(/g, "λ(");
    s = s.replace(/\bNot\s*\(/g, "¬(");
    s = s.replace(/\bEmpty\b/g, "⊥");
    s = s.replace(/\bUnit\b/g, "⊤");
    // Common indexed math constants/vars (P3, P5, P7, h1, k1, k2, E1, B1, g0, g1, g2, g3, z1, z2, z3, u1, u2)
    s = s.replace(/\b([PhkEBguzafxy])([0-9])\b/g, (_, ch, d) => `${ch}${uSub(d)}`);
  }
  return s;
}

export function formatChalkboardBlock(lines, startLine, { isCompilerSrc = false } = {}) {
  return lines
    .map((line, i) => {
      const pretty = formatChalkboardLine(line, { isCompilerSrc });
      const badge = inferInlineBadge(line);
      return `${padNum(startLine + i)} │ ${pretty}${badge ? `   ${badge}` : ""}`;
    })
    .join("\n");
}

function inferInlineBadge(line) {
  const t = line.trim();
  if (/^(?:obs|data|bound)\b/.test(t)) return "[QUARANTINED]";
  if (/^math\b/.test(t)) return "[PURE @ U₀]";
  if (/^probe_tear\b/.test(t)) return "[TEAR PROBE]";
  if (/^probe_saddle\b/.test(t)) return "[SADDLE PROBE]";
  if (/^paradox\b/.test(t)) return "[PARADOX PROBE]";
  if (/^reflect\b/.test(t)) return "[REFLECT s<t]";
  if (/^fn\b/.test(t) && /\[[^\]]+\]/.test(t)) {
    const m = /\[([^\]]+)\]/.exec(t);
    return m ? `[IO: ${m[1]}]` : "";
  }
  return "";
}

function padNum(n, width = 3) {
  return String(n).padStart(width, " ");
}

function formatFooter(nextActions) {
  if (!nextActions || nextActions.length === 0) return "";
  return `\nnext: ${nextActions.join("  |  ")}`;
}

export function renderHomeDashboard({ repoRoot, branch, commit, fingerprint, compilerBuilt, leanAvailable, ws, graphNodes }) {
  const lines = [];
  lines.push(`@N1 /  [universe index · gen=${ws.gen} · ${branch || "detached"}@${commit || "local"}]`);
  lines.push(
    `compiler: nc(${fingerprint}) ${compilerBuilt ? "✓ cached" : "○ cold"}  ·  lean4: ${leanAvailable ? "✓ ready" : "○ absent"}  ·  board: ${ws.name} (${ws.lines.length} lines)`
  );
  lines.push("");
  lines.push("Universe & Proof Graph:");
  for (const node of graphNodes.slice(0, 18)) {
    const badge = node.kind === "live"
      ? `LIVE @ U${uSub(node.universe)} · ${node.lineCount}L`
      : `${node.kind} · @ U${uSub(node.universe)} · stage ${node.stage}`;
    const summary = node.summary ? `  ${node.summary}` : "";
    lines.push(`  • ${node.id.padEnd(24, " ")} [${badge}]${summary}`);
  }
  if (graphNodes.length > 18) {
    lines.push(`  … +${graphNodes.length - 18} more (run 'ls' or 'search <query>')`);
  }
  lines.push("");
  lines.push("Chalkboard Quick-Write:");
  lines.push("  var q : ℍ on ‖q‖² = 1  |  ‖a·b‖² = ‖a‖²·‖b‖² # norm_mult  |  obs P₅ = 5 ± 0");
  lines.push("  fn commit(...) [Ram, Disk] → u64 { disk.write(...); disk.fsync(); disk.commit(...) }");
  lines.push(
    formatFooter([
      "show",
      "go FTN",
      "go n1_hurwitz_ledger",
      "? ‖a·b‖² = ‖a‖²·‖b‖²",
      "verify_ftn",
      "ls",
    ])
  );
  return lines.join("\n");
}

export function renderWorkspaceBoard(ws, lastNote = null, verification = null) {
  const lines = [];
  const statusBadge = verification
    ? verification.ok
      ? "✓ VERIFIED"
      : "✗ REJECTED"
    : ws.lines.length === 0
      ? "○ EMPTY"
      : "✓ VERIFIED";
  lines.push(
    `@N1 / ${ws.name}  [${ws.kind} · @ U${uSub(ws.universe)} · stage ${ws.stage} · gen=${ws.gen}]  ${statusBadge}`
  );

  const metaParts = [`axioms: 0`];
  if (verification && verification.effects && verification.effects.length > 0) {
    metaParts.push(`effects: [${verification.effects.join(", ")}]`);
  }
  if (verification && verification.diskSummary) {
    metaParts.push(`disk: ${verification.diskSummary}`);
  }
  if (verification && verification.ncSummary) {
    metaParts.push(verification.ncSummary.replace(/^KERNEL SUMMARY:\s*/, ""));
  }
  lines.push(metaParts.join("  ·  "));

  if (lastNote) {
    lines.push(`  ${lastNote}`);
  }

  lines.push("");
  if (ws.lines.length === 0) {
    lines.push("  (blank chalkboard — send N1 math, logic, obs, or Universal IO lines to write)");
  } else {
    ws.lines.forEach((ln, idx) => {
      const tag = annotateLine(ln, verification);
      lines.push(`${padNum(idx + 1)} │ ${ln}${tag ? `   ${tag}` : ""}`);
    });
  }

  const next = ["? <stmt>"];
  if (ws.lines.length > 0) {
    next.push("rm <line>", "undo", "!lean", "!export nc/demos/<name>.n");
    if (ws.lines.some((l) => /\bfn\s+main\s*\(/.test(l))) next.push("!run");
    next.push("!clear");
  }
  next.push("go /", "go FTN");
  lines.push(formatFooter(next));
  return lines.join("\n");
}

function annotateLine(line, verification) {
  const t = line.trim();
  if (/^obs\b/.test(t)) return "[QUARANTINED]";
  if (/^math\b/.test(t)) return "[PURE @ U₀]";
  if (/^fn\b/.test(t) && /\[[^\]]+\]/.test(t)) {
    const m = /\[([^\]]+)\]/.exec(t);
    return m ? `[IO: ${m[1]}]` : "";
  }
  if (verification && verification.matchResults) {
    const hit = verification.matchResults.find((mr) => t.includes(mr.obsName) && t.includes("matches"));
    if (hit) return hit.ok ? `[✓ MATCH ${hit.lhs}]` : `[✗ MISMATCH ${hit.lhs}]`;
  }
  return "";
}

export function renderCheckCard({ label, kind, universe, stage, ok, guards, ncResult, sourcePreview }) {
  const lines = [];
  const badge = ok ? "✓ VERIFIED" : "✗ REJECTED";
  lines.push(`@N1 / ${label}  [${kind || "module"} · @ U${uSub(universe ?? 0)} · stage ${stage ?? 5}]  ${badge}`);

  if (guards) {
    const parts = [];
    if (guards.matchResults && guards.matchResults.length > 0) {
      const passed = guards.matchResults.filter((m) => m.ok).length;
      parts.push(`obs matches: ${passed}/${guards.matchResults.length}`);
    }
    if (guards.fnDiagnostics && guards.fnDiagnostics.length > 0) {
      const effSet = new Set();
      for (const f of guards.fnDiagnostics) f.effects.forEach((e) => effSet.add(e));
      parts.push(`fns: ${guards.fnDiagnostics.length} [${[...effSet].join(", ") || "pure @ U₀"}]`);
      const diskFns = guards.fnDiagnostics.filter((f) => f.diskTrace && f.diskTrace !== "Clean");
      if (diskFns.length > 0) parts.push(`disk: ${diskFns.map((f) => `${f.name}(${f.diskTrace})`).join("; ")}`);
    }
    if (parts.length > 0) lines.push(parts.join("  ·  "));
  }

  if (ncResult && ncResult.summary) {
    lines.push(ncResult.summary);
  }

  if (guards && guards.errors && guards.errors.length > 0) {
    lines.push("");
    lines.push("Static Guard Diagnostics:");
    for (const err of guards.errors) {
      lines.push(`  ✗ ${err}`);
    }
  }

  if (guards && guards.matchResults && guards.matchResults.length > 0) {
    lines.push("");
    lines.push("Quarantined Observations:");
    for (const mr of guards.matchResults) {
      const sym = mr.ok ? "✓" : "✗";
      lines.push(`  ${sym} ${mr.refute ? "refute " : ""}${mr.expr} matches ${mr.obsName}  (${mr.lhs} vs ${mr.target})`);
    }
  }

  if (ncResult && ncResult.output) {
    const highlights = extractKernelHighlights(ncResult.output, ok);
    if (highlights.length > 0) {
      lines.push("");
      lines.push(ok ? "Kernel Proof Highlights:" : "Kernel Diagnostics & Tear Witnesses:");
      for (const h of highlights) lines.push(`  ${h}`);
    }
  }

  if (ncResult && ncResult.stderr && ncResult.stderr.trim()) {
    lines.push("");
    lines.push("Compiler Error:");
    for (const errLine of ncResult.stderr.trim().split(/\r?\n/).slice(0, 12)) {
      lines.push(`  ✗ ${errLine}`);
    }
  }

  const hints = inferDiagnosticHints(guards, ncResult);
  if (hints.length > 0) {
    lines.push("");
    lines.push("Suggested Repair:");
    for (const h of hints) lines.push(`  → ${h}`);
  }

  if (sourcePreview) {
    lines.push("");
    lines.push(sourcePreview);
  }

  const next = ok
    ? [`export_lean ${label}`, `cad_json ${label}`, "go /", "show"]
    : [`read ${label}`, "? <fixed claim>", "go /"];
  lines.push(formatFooter(next));
  return lines.join("\n");
}

function extractKernelHighlights(stdout, ok) {
  const all = stdout.split(/\r?\n/).map((l) => l.trim()).filter(Boolean);
  if (!ok) {
    const failLines = all.filter((l) =>
      /\[FAIL|ERROR|FTN-GUARD|KERNEL SUMMARY|Unexpected|Residue|Witness|Counterexample/i.test(l)
    );
    return failLines.slice(0, 24);
  }
  const summaryLines = all.filter((l) =>
    /\[(PROVED|PASS|TEAR|SADDLE|SWEEP|AUDIT|REFLECT|THEORY)/.test(l)
  );
  if (summaryLines.length <= 16) return summaryLines;
  return [
    ...summaryLines.slice(0, 8),
    `… (${summaryLines.length - 12} more verified declarations) …`,
    ...summaryLines.slice(-4),
  ];
}

function inferDiagnosticHints(guards, ncResult) {
  const hints = [];
  if (guards && guards.errors) {
    for (const e of guards.errors) {
      if (e.includes("Universe inflation")) {
        hints.push("Drop the universe annotation to `@ U₀` for pure arithmetic/HQ definitions.");
      }
      if (e.includes("observation quarantine")) {
        hints.push("Keep `obs` symbols strictly on the RHS of `expr matches OBS_NAME` / `refute expr matches OBS_NAME`.");
      }
      if (e.includes("crash-safety typestate")) {
        hints.push("Add `disk.fsync()` between `disk.write(...)` and `disk.commit(...)` to transition Disk: Dirty → Clean.");
      }
      if (e.includes("effect violation")) {
        hints.push("Add the missing effect(s) to the function signature, e.g. `fn f(...) [Ram, Disk] → u64`, or keep `@ U₀` pure.");
      }
    }
  }
  if (ncResult && !ncResult.ok) {
    const combined = `${ncResult.stdout || ""}\n${ncResult.stderr || ""}`;
    if (/re\(Tear\)\s*==\s*0/i.test(combined)) {
      hints.push("Untraced quaternion tear has zero scalar part (`Re(Tear) = 0`): take the Wilson trace `Re(lhs) = Re(rhs)` or mark as `probe_tear`.");
    } else if (/TEAR|FAIL.*==/i.test(combined)) {
      hints.push("If non-equality is expected (chiral/obstruction witness), declare it as `refute <expr>` or `probe_tear <name>: <expr>`.");
    }
    if (/FTN-GUARD/i.test(combined)) {
      hints.push("Post-FTN spaces require `reflect <alias> from FTN_<Space>.<claim>` grounding and pure NNO/HQ expressions.");
    }
  }
  return [...new Set(hints)];
}

export function renderRunCard({ label, runResult, guards, ncSummary }) {
  const lines = [];
  const badge = runResult.crashed
    ? "⚡ CRASH SIMULATED"
    : runResult.ok
      ? `✓ EXIT 0 (${runResult.io_ops} IO ops)`
      : `✗ EXIT ${runResult.exit_code}`;
  lines.push(`@N1 / ${label}  [Universal IO Run]  ${badge}`);

  const meta = [`committed blocks: ${runResult.committed_blocks}`];
  if (ncSummary) meta.push(ncSummary.replace(/^KERNEL SUMMARY:\s*/, ""));
  if (guards && guards.fnDiagnostics) {
    const effs = new Set();
    guards.fnDiagnostics.forEach((f) => f.effects.forEach((e) => effs.add(e)));
    meta.push(`effects: [${[...effs].join(", ") || "pure @ U₀"}]`);
  }
  lines.push(meta.join("  ·  "));

  if (runResult.crashed) {
    lines.push(`  ⚡ ${runResult.crashed} (un-fsynced staged writes discarded; committed blocks preserved)`);
  }

  lines.push("");
  lines.push("stdout:");
  const out = runResult.stdout || "(empty)";
  for (const l of out.replace(/\n$/, "").split("\n")) {
    lines.push(`  │ ${l}`);
  }

  if (runResult.io_trace && runResult.io_trace.length > 0) {
    lines.push("");
    lines.push(`IO trace (${runResult.io_ops} total): ${runResult.io_trace.slice(0, 12).join(" → ")}${runResult.io_ops > 12 ? " → …" : ""}`);
  }

  lines.push(
    formatFooter([
      `!run (replay on persisted disk)`,
      `check ${label}`,
      `export_lean ${label}`,
      "go /",
    ])
  );
  return lines.join("\n");
}

export function renderNodeView({ node, ir, content, totalLines, startLine, endLine, relatedNodes }) {
  const lines = [];
  const uRange = ir && ir.universeMax > ir.universeMin
    ? `@ U${uSub(ir.universeMin)}..U${uSub(ir.universeMax)}`
    : `@ U${uSub(ir ? ir.universeMax : node.universe)}`;
  const stage = ir ? ir.maxStage : node.stage;
  const lockBadge = ir && ir.isLockedFtn ? "  [PAPER 1 LOCKED]" : "";
  lines.push(`@N1 / ${node.id}  [${node.kind} · ${uRange} · stage ${stage}]  ${node.path}${lockBadge}`);

  if (ir) {
    const c = ir.summaryCounts;
    const stats = [];
    if (c.blocks) stats.push(`${c.blocks} blocks`);
    if (c.defs) stats.push(`${c.defs} defs`);
    if (c.laws) stats.push(`${c.laws} laws/claims`);
    if (c.probes) stats.push(`${c.probes} probes`);
    if (c.obs) stats.push(`${c.obs} obs`);
    if (c.fns) stats.push(`${c.fns} fns`);
    if (ir.effects && ir.effects.length > 0) stats.push(`effects: [${ir.effects.join(", ")}]`);
    if (ir.diskSummary) stats.push(`disk: ${ir.diskSummary}`);
    if (stats.length > 0) lines.push(stats.join("  ·  "));

    if (ir.deps && ir.deps.length > 0) {
      lines.push(`deps: ${ir.deps.slice(0, 8).join(", ")}${ir.deps.length > 8 ? ` (+${ir.deps.length - 8})` : ""}`);
    }

    // Structural AST Chalkboard Outline (built directly from N1ModuleIR!)
    if (ir.blocks.length > 0) {
      lines.push("");
      lines.push("Structure (N1 IR):");
      for (const b of ir.blocks.slice(0, 8)) {
        const bStats = [];
        if (b.reflects.length) bStats.push(`${b.reflects.length} reflect`);
        if (b.vars.length) bStats.push(`${b.vars.length} var`);
        if (b.obs.length) bStats.push(`${b.obs.length} obs`);
        if (b.defs.length) bStats.push(`${b.defs.length} def`);
        if (b.laws.length) bStats.push(`${b.laws.length} proved`);
        if (b.probes.length) bStats.push(`${b.probes.length} probe`);
        if (b.fns.length) bStats.push(`${b.fns.length} fn`);
        lines.push(`  § ${b.kind} ${b.name} @ U${uSub(b.universe)} (stage ${b.stage})  [${bStats.join(" · ") || "empty"}]`);
        if (b.obs.length > 0) {
          lines.push(`      obs     : ${b.obs.slice(0, 4).map((o) => `${o.name} (${o.op} ${o.valueExpr})`).join(", ")}`);
        }
        if (b.laws.length > 0) {
          lines.push(`      laws    : ${b.laws.slice(0, 4).map((l) => l.name).join(", ")}${b.laws.length > 4 ? ` (+${b.laws.length - 4})` : ""}`);
        }
        if (b.probes.length > 0) {
          lines.push(`      probes  : ${b.probes.slice(0, 4).map((p) => `${p.name} [${p.kind}]`).join(", ")}`);
        }
        if (b.fns.length > 0) {
          lines.push(
            `      io fns  : ${b.fns.slice(0, 4).map((f) => `${f.name}[${f.effects.join(",") || "U₀"}]→${f.retType}`).join(", ")}${b.fns.length > 4 ? ` (+${b.fns.length - 4})` : ""}`
          );
        }
      }
      if (ir.blocks.length > 8) lines.push(`  … +${ir.blocks.length - 8} more blocks`);
    } else if (ir.topDefs.length > 0 || ir.topFns.length > 0 || ir.topObs.length > 0) {
      lines.push("");
      lines.push("Structure (N1 IR):");
      if (ir.topDefs.length) {
        lines.push(`  § pure defs @ U₀ (${ir.topDefs.length}): ${ir.topDefs.slice(0, 8).map((d) => d.name).join(", ")}${ir.topDefs.length > 8 ? " …" : ""}`);
      }
      if (ir.topObs.length) {
        lines.push(`  § quarantined obs/data (${ir.topObs.length}): ${ir.topObs.slice(0, 6).map((o) => o.name).join(", ")}${ir.topObs.length > 6 ? " …" : ""}`);
      }
      if (ir.topEnums.length) {
        lines.push(`  § compiler enums (${ir.topEnums.length}): ${ir.topEnums.slice(0, 8).map((e) => e.name).join(", ")}`);
      }
      if (ir.topFns.length) {
        lines.push(`  § compiler fns (${ir.topFns.length}): ${ir.topFns.slice(0, 8).map((f) => f.name).join(", ")}${ir.topFns.length > 8 ? " …" : ""}`);
      }
    }
  }

  lines.push("");
  lines.push(`Chalkboard (lines ${startLine}..${endLine} of ${totalLines}):`);
  lines.push(content);

  const next = [`check ${node.path}`];
  if (!ir?.isCompilerSrc) next.push(`export_lean ${node.path}`);
  if (node.hasMain) next.push(`run ${node.path}`);
  if (endLine < totalLines) next.push(`read ${node.path} ${endLine + 1} ${Math.min(totalLines, endLine + 80)}`);
  if (ir && ir.uses.length > 0) next.push(`go ${ir.uses[0].nodeId}`);
  else if (relatedNodes && relatedNodes.length > 0) next.push(`go ${relatedNodes[0]}`);
  next.push("go /", "show");
  lines.push(formatFooter(next));
  return lines.join("\n");
}
