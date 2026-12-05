/**
 * N1 Chalkboard Frontend, Static Guard Engine & Universal IO Runtime
 * (`plugins/n1/server/n1_chalkboard.mjs`)
 *
 * Unifies chalkboard mathematics, constructive logic (@ U₀..Uₖ), quarantined
 * empirical observations (`obs` / `matches` / `refute`), and Universal IO
 * (`[Ram, Disk, Sys, In, Out, Clock]`, typed `struct`/`enum`/`region`, and
 * Disk `Clean`/`Dirty` crash-safety typestate) on top of the single canonical
 * `nc` compiler backend (`nc/src/01_ast_lex.n`..`08_lean_theory_export.n`).
 */

const SUBSCRIPT_MAP = {
  "₀": "0", "₁": "1", "₂": "2", "₃": "3", "₄": "4",
  "₅": "5", "₆": "6", "₇": "7", "₈": "8", "₉": "9",
};

export const CHALKBOARD_MARKERS =
  /(?:^\s*category\b|^\s*math\b|^\s*law\b|^\s*prove\b|^\s*obs\b|^\s*struct\b|^\s*region\b|^\s*const\b|@\s*U[₀-₉0-9]|\bmatches\b|‖|[·−²³⁴≠≤≥→⇒↔¬∀∃λ⊥⊤±ℍℝℂℕ𝔹₀-₉]|\[(?:Ram|Disk|Sys|In|Out|Clock)(?:\s*,\s*(?:Ram|Disk|Sys|In|Out|Clock))*\])/m;

export function isN1ChalkboardSource(src) {
  if (!src || typeof src !== "string") return false;
  // Compiler implementation modules (`nc/src/*.n`) use `enum`/`fn` with classic `nc` syntax.
  if (/^\s*fn\s+\w+\s*\([^:)]*\)\s*\{/m.test(src) && !/^\s*category\b|@\s*U[₀-₉0-9]|‖|[·−²³⁴→⇒]/.test(src)) {
    return false;
  }
  return CHALKBOARD_MARKERS.test(src);
}

export function normalizeSubscripts(s) {
  return s.replace(/[₀-₉]/g, (ch) => SUBSCRIPT_MAP[ch] ?? ch);
}

/**
 * Normalize Unicode chalkboard math expressions into canonical `nc` expressions.
 */
export function normalizeMathExpr(expr) {
  let out = expr.trim();

  // Strip inline chalkboard comments (`# ...`) outside strings
  out = stripTrailingComment(out).trim();

  // Expand ‖a, b, c, d‖² (multi-component) and ‖q‖² (single quaternion)
  out = expandNormSquared(out);

  // Inner product ⟨a, b⟩ -> dot4(a, b)
  out = out.replace(/⟨([^,⟨⟩]+),([^⟨⟩]+)⟩/g, "dot4($1, $2)");

  // Chalkboard shorthands
  out = out.replace(/\bRe\s*\(/g, "re(");
  out = out.replace(/\bIm\s*\(/g, "im(");
  out = out.replace(/V̇\s*\(/g, "lyapunov_dV(");
  out = out.replace(/\bgap\s*\(/g, "compass_gap(");

  // Unicode operators & constants
  out = out
    .replace(/·/g, "*")
    .replace(/−/g, "-")
    .replace(/÷/g, "/")
    .replace(/≠/g, "!=")
    .replace(/≤/g, "<=")
    .replace(/≥/g, ">=")
    .replace(/⇒/g, "=>")
    .replace(/→/g, "->")
    .replace(/↔/g, "<->")
    .replace(/×/g, "*")
    .replace(/ℍ₀/g, "PureHQ")
    .replace(/ℍ/g, "HQ")
    .replace(/ℝ≥0/g, "R_nonneg")
    .replace(/ℝ/g, "R")
    .replace(/ℂ/g, "C");

  // Normalize subscripts on identifiers (a₁ -> a1, P₅ -> P5, h₁ -> h1, k₁ -> k1)
  out = normalizeSubscripts(out);

  // Superscript powers: (expr)² -> (expr)^2, ident² -> ident^2, 3⁴ -> 3^4
  out = expandSuperscripts(out);

  return out;
}

function stripTrailingComment(line) {
  let inStr = false;
  for (let i = 0; i < line.length; i++) {
    const ch = line[i];
    if (ch === "\\" && inStr) { i++; continue; }
    if (ch === '"') { inStr = !inStr; continue; }
    if (!inStr && ch === "#") return line.slice(0, i);
  }
  return line;
}

function expandNormSquared(src) {
  let out = src;
  let guard = 0;
  while (out.includes("‖") && guard++ < 64) {
    const open = out.indexOf("‖");
    const close = out.indexOf("‖", open + 1);
    if (close === -1) break;
    const inner = out.slice(open + 1, close).trim();
    const after = out.slice(close + 1);
    const hasSq = after.startsWith("²") || after.startsWith("^2");
    const skipLen = after.startsWith("²") ? 1 : after.startsWith("^2") ? 2 : 0;

    // Split top-level commas inside ‖...‖
    const parts = splitTopLevel(inner, ",");
    let repl;
    if (parts.length > 1) {
      repl = "(" + parts.map((p) => `((${p.trim()})*(${p.trim()}))`).join(" + ") + ")";
    } else {
      repl = `norm_sq(${inner})`;
    }
    if (!hasSq) {
      // Allow ‖q‖² without explicit ² to still lower to norm_sq when used directly
      repl = parts.length > 1 ? repl : `norm_sq(${inner})`;
    }
    out = out.slice(0, open) + repl + out.slice(close + 1 + skipLen);
  }
  return out;
}

function expandSuperscripts(src) {
  const map = { "²": "^2", "³": "^3", "⁴": "^4" };
  return src.replace(/[²³⁴]/g, (ch) => map[ch]);
}

function splitTopLevel(str, sep) {
  const parts = [];
  let depth = 0;
  let cur = "";
  let inStr = false;
  for (let i = 0; i < str.length; i++) {
    const ch = str[i];
    if (ch === "\\" && inStr) { cur += ch + (str[++i] || ""); continue; }
    if (ch === '"') { inStr = !inStr; cur += ch; continue; }
    if (!inStr) {
      if (ch === "(" || ch === "[" || ch === "{") depth++;
      else if (ch === ")" || ch === "]" || ch === "}") depth--;
      else if (depth === 0 && ch === sep) {
        parts.push(cur);
        cur = "";
        continue;
      }
    }
    cur += ch;
  }
  parts.push(cur);
  return parts;
}

/**
 * Split balanced top-level blocks from an N1 chalkboard document.
 */
function findMatchingBrace(src, openIdx) {
  let depth = 0;
  let inStr = false;
  let inComment = false;
  for (let i = openIdx; i < src.length; i++) {
    const ch = src[i];
    if (inComment) {
      if (ch === "\n") inComment = false;
      continue;
    }
    if (inStr) {
      if (ch === "\\") { i++; continue; }
      if (ch === '"') inStr = false;
      continue;
    }
    if (ch === "#") { inComment = true; continue; }
    if (ch === '"') { inStr = true; continue; }
    if (ch === "{") depth++;
    else if (ch === "}") {
      depth--;
      if (depth === 0) return i;
    }
  }
  return -1;
}

function lineNumberAt(src, idx) {
  let line = 1;
  for (let i = 0; i < idx && i < src.length; i++) {
    if (src[i] === "\n") line++;
  }
  return line;
}

function splitTopLevelStatements(body, baseLine) {
  const stmts = [];
  let i = 0;
  const n = body.length;
  while (i < n) {
    while (i < n && (body[i] === " " || body[i] === "\t" || body[i] === "\r" || body[i] === "\n" || body[i] === ";")) {
      i++;
    }
    if (i >= n) break;
    if (body[i] === "#") {
      while (i < n && body[i] !== "\n") i++;
      continue;
    }
    const start = i;
    const line = baseLine + lineNumberAt(body, start) - 1;
    let braceDepth = 0;
    let parenDepth = 0;
    let inStr = false;
    let seenBrace = false;

    while (i < n) {
      const ch = body[i];
      if (inStr) {
        if (ch === "\\") { i += 2; continue; }
        if (ch === '"') inStr = false;
        i++;
        continue;
      }
      if (ch === '"') { inStr = true; i++; continue; }
      if (ch === "#") {
        // Inline comment ends the physical line
        while (i < n && body[i] !== "\n") i++;
        if (braceDepth === 0 && parenDepth === 0) break;
        continue;
      }
      if (ch === "(") parenDepth++;
      else if (ch === ")") parenDepth = Math.max(0, parenDepth - 1);
      else if (ch === "{") { braceDepth++; seenBrace = true; }
      else if (ch === "}") {
        braceDepth--;
        if (braceDepth === 0 && seenBrace) { i++; break; }
      } else if (ch === "\n" && braceDepth === 0 && parenDepth === 0) {
        // Check if current statement continues onto next line (trailing operator / colon / `=`)
        const soFar = stripTrailingComment(body.slice(start, i)).trimEnd();
        const continues = /[:=+\-·*,(/−]$/.test(soFar);
        if (!continues) {
          // Also check if next non-space line starts with a continuation binary operator or `{`
          let k = i + 1;
          while (k < n && (body[k] === " " || body[k] === "\t")) k++;
          const nextCh = body[k];
          if (nextCh !== "{" && nextCh !== "+" && nextCh !== "−" && nextCh !== "·" && nextCh !== "*") {
            i++;
            break;
          }
        }
      }
      i++;
    }
    const text = body.slice(start, i).trim();
    if (text) stmts.push({ line, text });
  }
  return stmts;
}

/**
 * Parse an N1 chalkboard document into structured AST:
 *   - Header metadata (`kind`: category|space|theory, `name`, `universe`, `stage`)
 *   - `obs` (quarantined empirical observations)
 *   - `maths` (`math`/`def` pure definitions)
 *   - `laws` (`law`/`prove`/`claim`/`probe_tear`/`probe_saddle`/`sweep` obligations)
 *   - `matches` (`expr matches OBS` / `refute expr matches OBS`)
 *   - `vars`, `wheres`, `reflects`, `lets`, `uses`
 *   - `consts`, `structs`, `enums`, `regions`, `fns` (Universal IO & systems layer)
 */
export function parseN1Document(src) {
  const doc = {
    kind: "category",
    name: "N1Workspace",
    universe: 0,
    universeExplicit: false,
    stage: 5,
    uses: [],
    reflects: [],
    vars: [],
    wheres: [],
    obs: [],
    maths: [],
    lets: [],
    laws: [],
    matches: [],
    consts: [],
    structs: [],
    enums: [],
    regions: [],
    fns: [],
    rawStatements: [],
  };

  let body = src;
  let bodyBaseLine = 1;

  // Check for top-level `category Name @ U₀ (stage k) { ... }` or `space Name @ U₀ { ... }`
  const headerRe = /^\s*(?:#[^\n]*\n|\s)*(category|space|theory)\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)(?:\s*@\s*U([₀-₉0-9]+))?(?:\s*\(\s*stage\s+(\d+)\s*\))?\s*\{/;
  const hm = headerRe.exec(src);
  if (hm) {
    doc.kind = hm[1];
    doc.name = normalizeSubscripts(hm[2]);
    if (hm[3] !== undefined) {
      doc.universe = parseInt(normalizeSubscripts(hm[3]), 10);
      doc.universeExplicit = true;
    }
    if (hm[4] !== undefined) {
      doc.stage = parseInt(hm[4], 10);
    } else {
      doc.stage = doc.kind === "category" ? 5 : 5;
    }
    const openIdx = hm.index + hm[0].length - 1;
    const closeIdx = findMatchingBrace(src, openIdx);
    if (closeIdx === -1) {
      throw new Error(`Unclosed '{' in ${doc.kind} ${doc.name}`);
    }
    body = src.slice(openIdx + 1, closeIdx);
    bodyBaseLine = lineNumberAt(src, openIdx + 1);
  }

  const stmts = splitTopLevelStatements(body, bodyBaseLine);
  doc.rawStatements = stmts;

  for (const st of stmts) {
    const clean = st.text.trim();
    const firstLine = stripTrailingComment(clean).trim();
    if (!firstLine) continue;

    // use "..."
    let m = /^use\s+"([^"]+)"\s*;?$/.exec(firstLine);
    if (m) {
      doc.uses.push({ line: st.line, path: m[1] });
      continue;
    }

    // reflect alias from Space.decl
    m = /^reflect\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)\s+from\s+([A-Za-z_][A-Za-z0-9_.]*)\s*;?$/.exec(firstLine);
    if (m) {
      doc.reflects.push({ line: st.line, alias: normalizeSubscripts(m[1]), target: m[2] });
      continue;
    }

    // obs NAME = val ± tol  |  obs NAME <= bound  |  obs NAME ≤ bound
    m = /^obs\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*(=|<=|≤|>=|≥)\s*(.+)$/.exec(firstLine);
    if (m) {
      const name = normalizeSubscripts(m[1]);
      const op = m[2] === "≤" ? "<=" : m[2] === "≥" ? ">=" : m[2];
      const rhs = m[3].trim();
      let valueExpr = rhs;
      let tolExpr = "0";
      if (op === "=" && (rhs.includes("±") || /\+\/-/.test(rhs))) {
        const parts = rhs.split(/±|\+\/-/);
        valueExpr = parts[0].trim();
        tolExpr = (parts[1] || "0").trim();
      }
      doc.obs.push({
        line: st.line,
        name,
        op,
        valueExpr: normalizeMathExpr(valueExpr),
        tolExpr: normalizeMathExpr(tolExpr),
        raw: clean,
      });
      continue;
    }

    // var x : Type [on constraint]
    m = /^var\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*:\s*([^\s;]+)(?:\s+on\s+(.+))?;?$/.exec(firstLine);
    if (m) {
      const vname = normalizeSubscripts(m[1]);
      const vtype = normalizeMathExpr(m[2]);
      const onExpr = m[3] ? normalizeMathExpr(m[3]) : null;
      doc.vars.push({ line: st.line, name: vname, type: vtype, on: onExpr, raw: clean });
      continue;
    }

    // where expr
    m = /^where\s+(.+);?$/.exec(firstLine);
    if (m) {
      doc.wheres.push({ line: st.line, expr: normalizeMathExpr(m[1]), raw: clean });
      continue;
    }

    // const NAME = expr
    m = /^const\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*=\s*(.+);?$/.exec(firstLine);
    if (m) {
      doc.consts.push({
        line: st.line,
        name: normalizeSubscripts(m[1]),
        expr: normalizeMathExpr(m[2]),
        raw: clean,
      });
      continue;
    }

    // struct Name { field: type, ... }
    m = /^struct\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*\{([\s\S]*)\}$/.exec(clean);
    if (m) {
      const fields = [];
      for (const piece of m[2].split(/[,\n]/)) {
        const p = stripTrailingComment(piece).trim();
        if (!p) continue;
        const fm = /^([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*:\s*([A-Za-z0-9_*[\]]+)$/.exec(p);
        if (!fm) throw new Error(`Line ${st.line}: invalid struct field '${p}'`);
        fields.push({ name: normalizeSubscripts(fm[1]), type: fm[2] });
      }
      doc.structs.push({ line: st.line, name: normalizeSubscripts(m[1]), fields });
      continue;
    }

    // enum Name { Variant, Variant2(a: u64, ...), ... }
    m = /^enum\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*\{([\s\S]*)\}$/.exec(clean);
    if (m) {
      const variants = [];
      const bodyStr = m[2].trim();
      const rawVariants = splitTopLevel(bodyStr.replace(/\n/g, ","), ",");
      for (const rv of rawVariants) {
        const v = stripTrailingComment(rv).trim();
        if (!v) continue;
        const vm = /^([A-Za-z_][A-Za-z0-9_₀-₉]*)(?:\s*\(([^)]*)\))?$/.exec(v);
        if (!vm) throw new Error(`Line ${st.line}: invalid enum variant '${v}'`);
        const params = [];
        if (vm[2] && vm[2].trim()) {
          for (const param of vm[2].split(",")) {
            const pm = /^([A-Za-z_][A-Za-z0-9_₀-₉]*)(?:\s*:\s*([A-Za-z0-9_*[\]]+))?$/.exec(param.trim());
            if (pm) params.push({ name: normalizeSubscripts(pm[1]), type: pm[2] || "u64" });
          }
        }
        variants.push({ name: normalizeSubscripts(vm[1]), params });
      }
      doc.enums.push({ line: st.line, name: normalizeSubscripts(m[1]), variants });
      continue;
    }

    // region NAME: Type[len] | region NAME: StructName
    m = /^region\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)(?:\[(\d+)\])?\s*;?$/.exec(firstLine);
    if (m) {
      doc.regions.push({
        line: st.line,
        name: normalizeSubscripts(m[1]),
        type: m[2],
        length: m[3] ? parseInt(m[3], 10) : null,
      });
      continue;
    }

    // math name(params) [@ U_k] = body   OR   def name[(params)] = body
    m = /^(math|def)\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)(?:\s*\(([^)]*)\))?(?:\s*@\s*U([₀-₉0-9]+))?\s*=\s*([\s\S]+)$/.exec(clean);
    if (m) {
      const params = m[3]
        ? m[3].split(",").map((p) => normalizeSubscripts(p.trim().split(":")[0].trim())).filter(Boolean)
        : [];
      const u = m[4] !== undefined ? parseInt(normalizeSubscripts(m[4]), 10) : 0;
      const uExplicit = m[4] !== undefined;
      doc.maths.push({
        line: st.line,
        kind: m[1],
        name: normalizeSubscripts(m[2]),
        params,
        universe: u,
        universeExplicit: uExplicit,
        body: normalizeMathExpr(m[5]),
        raw: clean,
      });
      continue;
    }

    // let name = expr
    m = /^let\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*=\s*([\s\S]+)$/.exec(clean);
    if (m && !clean.startsWith("let mut ")) {
      doc.lets.push({
        line: st.line,
        name: normalizeSubscripts(m[1]),
        expr: normalizeMathExpr(m[2].replace(/;$/, "")),
        raw: clean,
      });
      continue;
    }

    // law / prove / claim / probe_tear / probe_saddle
    m = /^(law|prove|claim|probe_tear|probe_saddle)\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)(?:\s*\(([^)]*)\))?(?:\s*@\s*U([₀-₉0-9]+))?\s*:\s*([\s\S]+)$/.exec(clean);
    if (m) {
      const params = m[3]
        ? m[3].split(",").map((p) => {
            const [pn, pt] = p.split(":").map((s) => s.trim());
            return { name: normalizeSubscripts(pn), type: pt ? normalizeMathExpr(pt) : "HQ" };
          }).filter((p) => p.name)
        : [];
      const u = m[4] !== undefined ? parseInt(normalizeSubscripts(m[4]), 10) : 0;
      const uExplicit = m[4] !== undefined;
      doc.laws.push({
        line: st.line,
        kind: m[1],
        name: normalizeSubscripts(m[2]),
        params,
        universe: u,
        universeExplicit: uExplicit,
        expr: normalizeMathExpr(m[5]),
        raw: clean,
      });
      continue;
    }

    // refute expr matches OBS   |   expr matches OBS
    m = /^(refute\s+)?([\s\S]+?)\s+matches\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*;?$/.exec(firstLine);
    if (m) {
      doc.matches.push({
        line: st.line,
        refute: Boolean(m[1]),
        expr: normalizeMathExpr(m[2]),
        obsName: normalizeSubscripts(m[3]),
        raw: clean,
      });
      continue;
    }

    // Bare chalkboard refute: `refute expr # name`
    m = /^refute\s+(.+)$/.exec(firstLine);
    if (m) {
      const tagMatch = /#\s*([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*$/.exec(clean);
      const name = tagMatch ? normalizeSubscripts(tagMatch[1]) : `refute_L${st.line}`;
      doc.laws.push({
        line: st.line,
        kind: "probe_tear",
        name,
        params: [],
        universe: 0,
        universeExplicit: false,
        expr: normalizeMathExpr(m[1]),
        raw: clean,
      });
      continue;
    }

    // fn name(params) [@ U_k] [[Effects]] (->|→) RetType { body }
    m = /^fn\s+([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*\(([^)]*)\)(?:\s*@\s*U([₀-₉0-9]+))?(?:\s*\[([^\]]*)\])?(?:\s*(?:->|→)\s*([A-Za-z0-9_*[\]]+))?\s*\{([\s\S]*)\}$/.exec(clean);
    if (m) {
      const params = m[2].trim()
        ? m[2].split(",").map((p) => {
            const [pn, pt] = p.split(":").map((s) => s.trim());
            return { name: normalizeSubscripts(pn), type: pt || "u64" };
          })
        : [];
      const u = m[3] !== undefined ? parseInt(normalizeSubscripts(m[3]), 10) : 0;
      const uExplicit = m[3] !== undefined;
      const effects = m[4] !== undefined
        ? m[4].split(",").map((e) => e.trim()).filter(Boolean)
        : [];
      doc.fns.push({
        line: st.line,
        name: normalizeSubscripts(m[1]),
        params,
        universe: u,
        universeExplicit: uExplicit,
        effects,
        retType: m[5] || "u64",
        body: m[6],
        raw: clean,
      });
      continue;
    }

    // Bare chalkboard equation / inequality: `‖a·b‖² = ‖a‖²·‖b‖² # norm_mult`
    if (/[=≠≤≥<>]/.test(firstLine) && !firstLine.startsWith("fn ")) {
      const tagMatch = /#\s*([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*$/.exec(clean);
      const name = tagMatch ? normalizeSubscripts(tagMatch[1]) : `law_L${st.line}`;
      doc.laws.push({
        line: st.line,
        kind: "claim",
        name,
        params: [],
        universe: 0,
        universeExplicit: false,
        expr: normalizeMathExpr(firstLine),
        raw: clean,
      });
      continue;
    }

    throw new Error(`Line ${st.line}: unrecognized N1 chalkboard statement:\n  ${clean}`);
  }

  return doc;
}

function extractIdentifiers(expr) {
  const ids = new Set();
  const re = /\b([A-Za-z_][A-Za-z0-9_]*)\b/g;
  let m;
  while ((m = re.exec(expr)) !== null) ids.add(m[1]);
  return ids;
}

/**
 * Evaluate a constant rational/integer pure expression over `consts` and `maths`
 * (used for exact `matches` / `refute ... matches` quarantine checks!).
 */
function evalExactScalar(expr, doc, env = new Map()) {
  const tokens = tokenizeExpr(expr);
  let pos = 0;

  function peek() { return tokens[pos]; }
  function eat(val) {
    const t = tokens[pos];
    if (!t || (val !== undefined && t.v !== val)) {
      throw new Error(`Expected '${val}' in scalar expression '${expr}', got '${t ? t.v : "EOF"}'`);
    }
    pos++;
    return t;
  }

  function parseAdd() {
    let left = parseMul();
    while (peek() && (peek().v === "+" || peek().v === "-")) {
      const op = eat().v;
      const right = parseMul();
      left = op === "+" ? ratAdd(left, right) : ratSub(left, right);
    }
    return left;
  }

  function parseMul() {
    let left = parsePow();
    while (peek() && (peek().v === "*" || peek().v === "/")) {
      const op = eat().v;
      const right = parsePow();
      left = op === "*" ? ratMul(left, right) : ratDiv(left, right);
    }
    return left;
  }

  function parsePow() {
    let base = parseUnary();
    if (peek() && peek().v === "^") {
      eat("^");
      const exp = parseUnary();
      if (exp.d !== 1n || exp.n < 0n) throw new Error(`Exponent must be non-negative integer in '${expr}'`);
      let acc = rat(1n, 1n);
      for (let i = 0n; i < exp.n; i++) acc = ratMul(acc, base);
      return acc;
    }
    return base;
  }

  function parseUnary() {
    if (peek() && peek().v === "-") {
      eat("-");
      const v = parseUnary();
      return rat(-v.n, v.d);
    }
    return parseAtom();
  }

  function parseAtom() {
    const t = peek();
    if (!t) throw new Error(`Unexpected end of expression in '${expr}'`);
    if (t.k === "NUM") {
      eat();
      if (t.v.includes(".")) {
        const [whole, frac] = t.v.split(".");
        const scale = 10n ** BigInt(frac.length);
        return rat(BigInt(whole + frac), scale);
      }
      return rat(BigInt(t.v), 1n);
    }
    if (t.v === "(") {
      eat("(");
      const v = parseAdd();
      eat(")");
      return v;
    }
    if (t.k === "ID") {
      const name = eat().v;
      if (peek() && peek().v === "(") {
        eat("(");
        const args = [];
        if (peek() && peek().v !== ")") {
          args.push(parseAdd());
          while (peek() && peek().v === ",") {
            eat(",");
            args.push(parseAdd());
          }
        }
        eat(")");
        const fn = doc.maths.find((m) => m.name === name);
        if (fn) {
          if (fn.params.length !== args.length) {
            throw new Error(`Arity mismatch calling '${name}': expected ${fn.params.length}, got ${args.length}`);
          }
          const subEnv = new Map();
          fn.params.forEach((p, idx) => subEnv.set(p, args[idx]));
          return evalExactScalar(fn.body, doc, subEnv);
        }
        if (name === "norm_sq" && args.length === 1) return args[0];
        throw new Error(`Unknown pure math function '${name}' in matches expression`);
      }
      if (env.has(name)) return env.get(name);
      const c = doc.consts.find((k) => k.name === name);
      if (c) return evalExactScalar(c.expr, doc, new Map());
      const m0 = doc.maths.find((m) => m.name === name && m.params.length === 0);
      if (m0) return evalExactScalar(m0.body, doc, new Map());
      throw new Error(`Unbound symbol '${name}' in matches expression`);
    }
    throw new Error(`Unexpected token '${t.v}' in '${expr}'`);
  }

  const val = parseAdd();
  if (pos < tokens.length) {
    throw new Error(`Unexpected trailing token '${tokens[pos].v}' in '${expr}'`);
  }
  return val;
}

function gcdBig(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) { const t = a % b; a = b; b = t; }
  return a || 1n;
}

function rat(n, d = 1n) {
  if (d === 0n) throw new Error("Division by zero");
  if (d < 0n) { n = -n; d = -d; }
  const g = gcdBig(n, d);
  return { n: n / g, d: d / g };
}

const ratAdd = (a, b) => rat(a.n * b.d + b.n * a.d, a.d * b.d);
const ratSub = (a, b) => rat(a.n * b.d - b.n * a.d, a.d * b.d);
const ratMul = (a, b) => rat(a.n * b.n, a.d * b.d);
const ratDiv = (a, b) => rat(a.n * b.d, a.d * b.n);
const ratCmp = (a, b) => {
  const diff = a.n * b.d - b.n * a.d;
  return diff < 0n ? -1 : diff > 0n ? 1 : 0;
};
const ratAbs = (a) => rat(a.n < 0n ? -a.n : a.n, a.d);
const ratStr = (a) => (a.d === 1n ? a.n.toString() : `${a.n}/${a.d}`);

function tokenizeExpr(expr) {
  const out = [];
  let i = 0;
  while (i < expr.length) {
    const ch = expr[i];
    if (/\s/.test(ch)) { i++; continue; }
    if (/[0-9]/.test(ch)) {
      let j = i;
      if (expr.slice(i, i + 2).toLowerCase() === "0x") {
        j += 2;
        while (j < expr.length && /[0-9a-fA-F]/.test(expr[j])) j++;
        out.push({ k: "NUM", v: BigInt(expr.slice(i, j)).toString() });
      } else {
        while (j < expr.length && /[0-9.]/.test(expr[j])) j++;
        out.push({ k: "NUM", v: expr.slice(i, j) });
      }
      i = j;
      continue;
    }
    if (/[A-Za-z_]/.test(ch)) {
      let j = i;
      while (j < expr.length && /[A-Za-z0-9_]/.test(expr[j])) j++;
      out.push({ k: "ID", v: expr.slice(i, j) });
      i = j;
      continue;
    }
    out.push({ k: "OP", v: ch });
    i++;
  }
  return out;
}

/**
 * Run all N1 static guards:
 *   1. Lowest-universe `@ U₀` enforcement (rejects universe inflation like `@ U₆` on pure blocks!)
 *   2. Strict `obs` quarantine (forbids `obs` symbols inside `math`/`law`/`prove`/`claim`/`fn`)
 *   3. Exact quarantined `matches` / `refute ... matches` evaluation
 *   4. Universal IO graded effect checking (`pure` vs `[Ram, Disk, Sys, In, Out, Clock]`)
 *   5. Disk crash-safety typestate (`Clean` -> `disk.write` -> `Dirty` -> `disk.fsync` -> `Clean` -> `disk.commit`)
 *   6. Exhaustive `enum`/`match` checking
 *   7. Static `region` bounds checking (`BUF[idx]` where `idx >= len`)
 */
export function runN1StaticGuards(doc) {
  const errors = [];
  const obsNames = new Set(doc.obs.map((o) => o.name));
  const obsMap = new Map(doc.obs.map((o) => [o.name, o]));
  const enumMap = new Map(doc.enums.map((e) => [e.name, e]));
  const structMap = new Map(doc.structs.map((s) => [s.name, s]));
  const regionMap = new Map(doc.regions.map((r) => [r.name, r]));
  const fnMap = new Map(doc.fns.map((f) => [f.name, f]));

  // 0. FTN 4D HQ category closure: post-FTN spaces (stage > 4) live strictly in 4D HQ / PureHQ
  if (doc.stage > 4) {
    for (const v of doc.vars) {
      if (v.type === "R" || v.type === "R_nonneg" || v.type === "C") {
        errors.push(
          `FTN-GUARD (line ${v.line}): non-4D variable '${v.name} : ${v.type}' leaves FTN's 4D HQ closure (use HQ / PureHQ; extract scalars via re(q) or norm_sq(q))`
        );
      }
    }
  }

  // 1. Lowest-universe enforcement (rejects universe inflation on pure U₀ categories/decls)
  const needsHigherUniverse = doc.kind === "theory" || doc.reflects.length > 0;
  if (doc.universeExplicit && doc.universe > 0 && !needsHigherUniverse) {
    errors.push(
      `Universe inflation: ${doc.kind} '${doc.name}' declares @ U${doc.universe}, but only uses @ U₀ constructs. Annotate with @ U₀.`
    );
  }
  for (const m of doc.maths) {
    if (m.universeExplicit && m.universe > 0) {
      errors.push(`Line ${m.line}: universe inflation on pure math '${m.name}' (@ U${m.universe}); pure algebra must sit at @ U₀.`);
    }
  }
  for (const l of doc.laws) {
    if (l.universeExplicit && l.universe > 0) {
      errors.push(`Line ${l.line}: universe inflation on law '${l.name}' (@ U${l.universe}); polynomial/HQ laws must sit at @ U₀.`);
    }
  }

  // 2. Strict `obs` quarantine
  const checkNoObs = (kind, name, line, text) => {
    const ids = extractIdentifiers(normalizeSubscripts(text));
    for (const id of ids) {
      if (obsNames.has(id)) {
        errors.push(
          `Line ${line}: observation quarantine violation — obs '${id}' cannot appear inside pure ${kind} '${name}'. Use '${id}' only on the RHS of 'matches' / 'refute ... matches'.`
        );
      }
    }
  };
  for (const m of doc.maths) checkNoObs("math", m.name, m.line, m.body);
  for (const l of doc.laws) checkNoObs(l.kind, l.name, l.line, l.expr);
  for (const lt of doc.lets) checkNoObs("let", lt.name, lt.line, lt.expr);
  for (const f of doc.fns) checkNoObs("fn", f.name, f.line, f.body);

  // 3. Quarantined `matches` / `refute ... matches` evaluation
  const matchResults = [];
  for (const mr of doc.matches) {
    const obs = obsMap.get(mr.obsName);
    if (!obs) {
      errors.push(`Line ${mr.line}: unknown observation '${mr.obsName}' in matches check.`);
      continue;
    }
    try {
      const lhsVal = evalExactScalar(mr.expr, doc);
      const targetVal = evalExactScalar(obs.valueExpr, doc);
      const tolVal = evalExactScalar(obs.tolExpr, doc);
      let matched = false;
      if (obs.op === "=") {
        matched = ratCmp(ratAbs(ratSub(lhsVal, targetVal)), tolVal) <= 0;
      } else if (obs.op === "<=") {
        matched = ratCmp(lhsVal, targetVal) <= 0;
      } else if (obs.op === ">=") {
        matched = ratCmp(lhsVal, targetVal) >= 0;
      }
      const ok = mr.refute ? !matched : matched;
      matchResults.push({
        line: mr.line,
        refute: mr.refute,
        expr: mr.expr,
        obsName: mr.obsName,
        lhs: ratStr(lhsVal),
        target: obs.op === "=" ? `${ratStr(targetVal)} ± ${ratStr(tolVal)}` : `${obs.op} ${ratStr(targetVal)}`,
        ok,
      });
      if (!ok) {
        errors.push(
          `Line ${mr.line}: ${mr.refute ? "refute " : ""}matches check failed — ${mr.expr} evaluated to ${ratStr(lhsVal)}, obs ${mr.obsName} is ${obs.op === "=" ? `${ratStr(targetVal)} ± ${ratStr(tolVal)}` : `${obs.op} ${ratStr(targetVal)}`}.`
        );
      }
    } catch (e) {
      errors.push(`Line ${mr.line}: could not evaluate matches expression '${mr.expr}': ${e.message}`);
    }
  }

  // 4, 5, 6, 7. Universal IO static checks across every `fn`
  const fnDiagnostics = [];
  for (const fn of doc.fns) {
    const declared = new Set(fn.effects);
    // Normalize Sys <-> In/Out compatibility
    const hasEffect = (eff) => {
      if (declared.has(eff)) return true;
      if ((eff === "In" || eff === "Out") && declared.has("Sys")) return true;
      if (eff === "Sys" && (declared.has("In") || declared.has("Out"))) return true;
      return false;
    };

    const usedEffects = new Set();
    const bodyClean = normalizeSubscripts(fn.body);

    // Detect primitive effects
    if (/\bram\.(load8|load64|store8|store64)\s*\(/.test(bodyClean)) usedEffects.add("Ram");
    for (const r of doc.regions) {
      const rRe = new RegExp(`\\b${r.name}\\b`);
      if (rRe.test(bodyClean)) usedEffects.add("Ram");
    }
    // Pointer deref params (`s: *Struct` with `s.field`)
    for (const p of fn.params) {
      if (p.type.startsWith("*")) {
        const pRe = new RegExp(`\\b${p.name}\\.[A-Za-z_]`);
        if (pRe.test(bodyClean)) usedEffects.add("Ram");
      }
    }
    if (/\b(?:sys|io)\.in\s*\(/.test(bodyClean)) usedEffects.add("In");
    if (/\b(?:sys|io)\.(?:out|out_str)\s*\(/.test(bodyClean)) usedEffects.add("Out");
    if (/\bdisk\.(read|write|fsync|commit)\s*\(/.test(bodyClean)) usedEffects.add("Disk");
    if (/\bclock\.ns\s*\(/.test(bodyClean)) usedEffects.add("Clock");

    // Detect callee effects
    for (const callee of doc.fns) {
      if (callee.name === fn.name) continue;
      const callRe = new RegExp(`\\b${callee.name}\\s*\\(`);
      if (callRe.test(bodyClean)) {
        for (const ce of callee.effects) usedEffects.add(ce);
      }
    }

    const missing = [...usedEffects].filter((e) => !hasEffect(e));
    if (missing.length > 0) {
      errors.push(
        `Line ${fn.line}: effect violation in fn '${fn.name}' — declared [${fn.effects.join(", ") || "pure @ U₀"}], but body requires [${missing.join(", ")}].`
      );
    }

    // Static region array bounds check (`REGION[const_idx]`)
    for (const r of doc.regions) {
      if (r.length !== null) {
        const idxRe = new RegExp(`\\b${r.name}\\s*\\[\\s*(-?\\d+)\\s*\\]`, "g");
        let im;
        while ((im = idxRe.exec(bodyClean)) !== null) {
          const idx = parseInt(im[1], 10);
          if (idx < 0 || idx >= r.length) {
            errors.push(
              `Line ${fn.line}: out-of-bounds region access '${r.name}[${idx}]' (region ${r.name}: ${r.type}[${r.length}], valid indices 0..${r.length - 1}).`
            );
          }
        }
      }
    }

    // Struct field check (`REGION.field` or `param.field`)
    const checkField = (owner, structName, field) => {
      const s = structMap.get(structName);
      if (s && !s.fields.some((f) => f.name === field)) {
        errors.push(`Line ${fn.line}: unknown field '${field}' on struct '${structName}' (accessed via '${owner}.${field}').`);
      }
    };
    for (const r of doc.regions) {
      if (structMap.has(r.type)) {
        const fRe = new RegExp(`\\b${r.name}\\.([A-Za-z_][A-Za-z0-9_]*)`, "g");
        let fm;
        while ((fm = fRe.exec(bodyClean)) !== null) checkField(r.name, r.type, fm[1]);
      }
    }
    for (const p of fn.params) {
      const baseType = p.type.replace(/^\*/, "");
      if (structMap.has(baseType)) {
        const fRe = new RegExp(`\\b${p.name}\\.([A-Za-z_][A-Za-z0-9_]*)`, "g");
        let fm;
        while ((fm = fRe.exec(bodyClean)) !== null) checkField(p.name, baseType, fm[1]);
      }
    }

    // Exhaustive `match` check on enums
    const matchRe = /\bmatch\s+([^{]+)\{/g;
    let mm;
    while ((mm = matchRe.exec(bodyClean)) !== null) {
      const openIdx = mm.index + mm[0].length - 1;
      const closeIdx = findMatchingBrace(bodyClean, openIdx);
      if (closeIdx === -1) {
        errors.push(`Line ${fn.line}: unclosed match block in fn '${fn.name}'.`);
        continue;
      }
      const matchBody = bodyClean.slice(openIdx + 1, closeIdx);
      const armRe = /\b([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_]*)\s*(?:\([^)]*\))?\s*(?:=>|⇒)/g;
      const hasWildcard = /(?:^|[\n;{])\s*_\s*(?:=>|⇒)/.test(matchBody);
      let enumName = null;
      const covered = new Set();
      let am;
      while ((am = armRe.exec(matchBody)) !== null) {
        enumName = am[1];
        covered.add(am[2]);
      }
      if (enumName && enumMap.has(enumName) && !hasWildcard) {
        const edef = enumMap.get(enumName);
        const missingArms = edef.variants.map((v) => v.name).filter((v) => !covered.has(v));
        if (missingArms.length > 0) {
          errors.push(
            `Line ${fn.line}: non-exhaustive match on enum '${enumName}' in fn '${fn.name}' — missing variant(s): ${missingArms.map((v) => `${enumName}.${v}`).join(", ")}.`
          );
        }
      }
    }

    // Disk crash-safety typestate (`Clean` -> `disk.write` -> `Dirty` -> `disk.fsync` -> `Clean` -> `disk.commit`)
    const diskTrace = checkDiskTypestate(bodyClean, fn.name, fn.line, errors);

    fnDiagnostics.push({
      name: fn.name,
      effects: fn.effects,
      retType: fn.retType,
      diskTrace,
    });
  }

  return {
    ok: errors.length === 0,
    errors,
    matchResults,
    fnDiagnostics,
  };
}

function checkDiskTypestate(body, fnName, baseLine, errors) {
  let state = "Clean";
  const trace = [];
  const lines = body.split(/\r?\n/);
  for (let i = 0; i < lines.length; i++) {
    const line = stripTrailingComment(lines[i]).trim();
    if (!line) continue;
    const opRe = /\bdisk\.(read|write|fsync|commit)\s*\(/g;
    let m;
    while ((m = opRe.exec(line)) !== null) {
      const op = m[1];
      if (op === "write") {
        state = "Dirty";
        trace.push("write→Dirty");
      } else if (op === "fsync") {
        state = "Clean";
        trace.push("fsync→Clean");
      } else if (op === "commit") {
        if (state !== "Clean") {
          errors.push(
            `Line ${baseLine + i}: crash-safety typestate violation in fn '${fnName}' — disk.commit() called while Disk is Dirty. Insert disk.fsync() barrier before disk.commit().`
          );
          trace.push("commit[DIRTY-ERR]");
        } else {
          trace.push("commit✓");
        }
      } else if (op === "read") {
        trace.push("read");
      }
    }
  }
  return trace.length > 0 ? trace.join(" · ") : "Clean";
}

/**
 * Lower the pure mathematics, laws, claims, and probes of an N1 chalkboard document
 * into canonical `nc` source so the ONE unified `nc_core` prover verifies every
 * algebraic identity symbolically (exact rationals, 4D HQ, Groebner, LDL^T SOS)
 * and exports zero-axiom standalone `prelude` Lean 4!
 */
export function lowerN1ToCanonicalNc(doc) {
  const NC_BUILTINS = new Set([
    "norm_sq", "re", "im", "qx", "qy", "qz", "conj", "dot", "cross",
    "comm", "plaquette", "compass", "compass_eig", "quat",
  ]);
  // Prevent user multi-arg math defs (e.g. `math norm_sq(a,b,c,d)`) from shadowing nc's 1-arg built-ins
  const renameMap = new Map();
  for (const m of doc.maths) {
    if (NC_BUILTINS.has(m.name)) {
      renameMap.set(m.name, { to: `__n1_${m.name}`, arity: m.params.length });
    }
  }
  const applyRenames = (expr) => {
    let out = expr;
    for (const [from, info] of renameMap.entries()) {
      const re = new RegExp(`\\b${from}\\s*\\(`, "g");
      let res = "";
      let last = 0;
      let match;
      while ((match = re.exec(out)) !== null) {
        const openIdx = match.index + match[0].length - 1;
        let depth = 0, commas = 0, closeIdx = -1;
        for (let i = openIdx; i < out.length; i++) {
          if (out[i] === "(") depth++;
          else if (out[i] === ")") { depth--; if (depth === 0) { closeIdx = i; break; } }
          else if (out[i] === "," && depth === 1) commas++;
        }
        const inner = closeIdx !== -1 ? out.slice(openIdx + 1, closeIdx).trim() : "";
        const callArity = inner ? commas + 1 : 0;
        if (callArity === info.arity) {
          res += out.slice(last, match.index) + `${info.to}(`;
          last = openIdx + 1;
        }
      }
      res += out.slice(last);
      out = res;
    }
    return out;
  };

  const lines = [];
  for (const u of doc.uses) {
    lines.push(`use "${u.path}"`);
  }
  for (const m of doc.maths) {
    const lname = renameMap.get(m.name)?.to || m.name;
    const lbody = applyRenames(m.body);
    if (m.params.length === 0) {
      lines.push(`def ${lname} = ${lbody}`);
    } else {
      lines.push(`def ${lname}(${m.params.join(", ")}) = ${lbody}`);
    }
  }

  if (doc.laws.length === 0 && doc.vars.length === 0 && doc.lets.length === 0) {
    return { hasProofObligations: false, ncSource: "" };
  }

  const stage = Math.max(doc.stage || 5, 5);
  const spaceName = doc.name || "N1Chalkboard";
  lines.push(`space ${spaceName} (stage ${stage}) {`);

  // Ensure FTN grounding for post-FTN spaces
  if (doc.reflects.length > 0) {
    for (const r of doc.reflects) {
      lines.push(`  reflect ${r.alias} from ${r.target}`);
    }
  } else {
    lines.push("  reflect _n1_ftn_ground from FTN_RecursiveCompass_Chain.prime_norm_multiplicative");
  }

  const declaredVars = new Map();
  for (const v of doc.vars) {
    declaredVars.set(v.name, v.type);
    lines.push(v.on ? `  var ${v.name} : ${v.type} on ${v.on}` : `  var ${v.name} : ${v.type}`);
  }

  // Collect explicit law parameters (deduplicated) as space variables
  for (const l of doc.laws) {
    for (const p of l.params) {
      if (!declaredVars.has(p.name)) {
        declaredVars.set(p.name, p.type);
        lines.push(`  var ${p.name} : ${p.type}`);
      }
    }
  }

  // Auto-infer undeclared symbolic variables in bare chalkboard claims (e.g., `‖a·b‖² = ‖a‖²·‖b‖²`)
  const knownSymbols = new Set([
    ...declaredVars.keys(),
    ...doc.maths.map((m) => m.name),
    ...doc.lets.map((lt) => lt.name),
    ...doc.consts.map((c) => c.name),
    // Built-in nc & stdlib symbols
    "quat", "re", "im", "qx", "qy", "qz", "conj", "norm_sq", "dot", "cross",
    "comm", "plaquette", "compass", "compass_eig", "dot3", "dot4", "spin_act",
    "cayley_rot", "compass_gap", "wilson_action", "precession_dt", "lyapunov_dV",
    "P3", "P5", "P7", "h1", "i", "j", "k",
  ]);
  for (const l of doc.laws) {
    const ids = extractIdentifiers(l.expr);
    const usesHq = /\b(?:norm_sq|re|im|qx|qy|qz|conj|comm|plaquette|compass|compass_eig|compass_gap|spin_act|dot3|dot4|lyapunov_dV)\s*\(/.test(l.expr);
    for (const id of ids) {
      if (!knownSymbols.has(id) && !/^\d/.test(id)) {
        const inferredType = "HQ";
        knownSymbols.add(id);
        declaredVars.set(id, inferredType);
        lines.push(`  var ${id} : ${inferredType}`);
      }
    }
  }

  for (const w of doc.wheres) {
    lines.push(`  where ${toNcRelation(applyRenames(w.expr))}`);
  }
  for (const lt of doc.lets) {
    lines.push(`  let ${lt.name} = ${applyRenames(lt.expr)}`);
  }

  for (const l of doc.laws) {
    const rel = toNcRelation(applyRenames(l.expr));
    if (l.kind === "probe_tear") {
      lines.push(`  probe_tear ${l.name}: ${rel}`);
    } else if (l.kind === "probe_saddle") {
      lines.push(`  probe_saddle ${l.name}: ${rel}`);
    } else {
      lines.push(`  claim ${l.name}: ${rel}`);
    }
  }

  lines.push("}");
  return { hasProofObligations: true, ncSource: lines.join("\n") + "\n" };
}

function toNcRelation(expr) {
  // Convert single `=` to `==` while preserving `==`, `!=`, `<=`, `>=`
  return expr.replace(/(?<![=!<>])=(?!=)/g, "==");
}


/**
 * Compile a verified N1 Universal IO document (`const`, `struct`, `enum`, `region`,
 * `math`, `fn`) directly into canonical `nc` source targeting the native POSIX
 * Universal IO runtime in `nc/runtime/n_rt.h` — ZERO JS interpreter!
 */
export function emitN1UniversalIOToNc(doc) {
  const mainFn = doc.fns.find((f) => f.name === "main");
  if (!mainFn) throw new Error(`No 'fn main()' found in ${doc.name}`);

  const structMap = new Map(doc.structs.map((s) => [s.name, s]));
  const enumMap = new Map(doc.enums.map((e) => [e.name, e]));
  const constMap = new Map();
  for (const c of doc.consts) {
    const val = evalExactScalar(c.expr, doc);
    constMap.set(c.name, BigInt.asUintN(64, val.n / val.d));
  }

  // Deterministic 4 KiB-aligned byte layout in native `g_uio_ram`
  const regionMap = new Map();
  let nextAddr = 0;
  for (const r of doc.regions) {
    regionMap.set(r.name, {
      name: r.name,
      type: r.type,
      addr: nextAddr,
      isStruct: structMap.has(r.type),
      length: r.length || 64,
    });
    nextAddr += Math.max(4096, r.length || 4096);
  }

  function fieldOffset(structName, fieldName) {
    const s = structMap.get(structName);
    if (!s) throw new Error(`Unknown struct '${structName}'`);
    const idx = s.fields.findIndex((f) => f.name === fieldName);
    if (idx === -1) throw new Error(`Unknown field '${structName}.${fieldName}'`);
    return idx * 8;
  }

  const out = [];

  // 1. Emit enums directly as native `nc` ADTs
  for (const en of doc.enums) {
    const vars = en.variants.map((v) =>
      v.params.length > 0
        ? `${en.name}_${v.name}(${v.params.map((p) => p.name).join(", ")})`
        : `${en.name}_${v.name}`
    );
    out.push(`enum ${en.name} { ${vars.join(", ")} }`);
  }

  // 2. Emit pure @ U0 `math` functions as native u64 `nc` functions
  for (const m of doc.maths) {
    const expr = emitExpr(m.body, { isMath: true, paramTypes: new Map() });
    out.push(`fn _n1_m_${m.name}(${m.params.join(", ")}) { return ${expr}; }`);
  }

  // 3. Emit every N1 Universal IO `fn` as a native `nc` function
  for (const fn of doc.fns) {
    const paramTypes = new Map();
    for (const pr of fn.params) {
      if (pr.type && pr.type.startsWith("*")) paramTypes.set(pr.name, pr.type.slice(1));
    }
    const fname = fn.name === "main" ? "_n1_main" : `_n1_fn_${fn.name}`;
    const bodyLines = emitBlock(fn.body, { isMath: false, paramTypes, isTail: true });
    out.push(`fn ${fname}(${fn.params.map((p) => p.name).join(", ")}) {`);
    for (const bl of bodyLines) out.push(`  ${bl}`);
    out.push("}");
  }

  out.push("fn main() { let rc = _n1_main(); if (rc != 0) { exit_code(rc); } }");
  return out.join("\n") + "\n";

  function emitBlock(src, ctx) {
    const stmts = splitImpStmts(src);
    const lines = [];
    for (let i = 0; i < stmts.length; i++) {
      const st = stmts[i].trim();
      if (!st) continue;
      const isLast = ctx.isTail && i === stmts.length - 1;
      lines.push(...emitStmt(st, { ...ctx, isTail: isLast }));
    }
    return lines;
  }

  function emitStmt(st, ctx) {
    let m;
    if (st === "break") return ["break;"];
    if (st === "continue") return ["continue;"];
    if ((m = /^return\s+([\s\S]+)$/.exec(st))) {
      return [`return ${emitExpr(m[1], ctx)};`];
    }
    if ((m = /^let\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*=\s*([\s\S]+)$/.exec(st))) {
      return [`let ${normalizeSubscripts(m[1])} = ${emitExpr(m[2], ctx)};`];
    }
    if ((m = /^while\s+([\s\S]+?)\s*\{([\s\S]*)\}$/.exec(st))) {
      const cond = m[1].trim() === "1" ? "true" : emitCond(m[1], ctx);
      const inner = emitBlock(m[2], { ...ctx, isTail: false });
      return [`while (${cond}) {`, ...inner.map((l) => `  ${l}`), "}"];
    }
    if (/^if\s+/.test(st)) {
      return emitIfChain(st, ctx);
    }
    if ((m = /^match\s+([\s\S]+?)\s*\{([\s\S]*)\}$/.exec(st))) {
      const scr = emitExpr(m[1], ctx);
      const arms = parseMatchArms(m[2]);
      const lines = [`match (${scr}) {`];
      for (const arm of arms) {
        const pat = arm.variant ? `${arm.enumName}_${arm.variant}${arm.binds.length ? `(${arm.binds.join(", ")})` : ""}` : "_";
        const body = emitBlock(arm.body, { ...ctx, isTail: false });
        lines.push(`  ${pat} => {`, ...body.map((l) => `    ${l}`), "  }");
      }
      lines.push("}");
      return lines;
    }
    // Region byte write: `BUF[idx] = val`
    if ((m = /^([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*\[([\s\S]+?)\]\s*=\s*([\s\S]+)$/.exec(st))) {
      const rname = normalizeSubscripts(m[1]);
      const reg = regionMap.get(rname);
      if (!reg) throw new Error(`Unknown region '${rname}'`);
      return [`uio_store8(u64_add(${reg.addr}, ${emitExpr(m[2], ctx)}), ${emitExpr(m[3], ctx)});`];
    }
    // Region/pointer struct field write: `OBJ.field = val`
    if ((m = /^([A-Za-z_][A-Za-z0-9_₀-₉]*)\.([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([\s\S]+)$/.exec(st))) {
      const oname = normalizeSubscripts(m[1]);
      const reg = regionMap.get(oname);
      if (reg && reg.isStruct) {
        const off = fieldOffset(reg.type, m[2]);
        return [`uio_store64(u64_add(${reg.addr}, ${off}), ${emitExpr(m[3], ctx)});`];
      }
      if (ctx.paramTypes.has(oname)) {
        const off = fieldOffset(ctx.paramTypes.get(oname), m[2]);
        return [`uio_store64(u64_add(${oname}, ${off}), ${emitExpr(m[3], ctx)});`];
      }
    }
    // Local variable reassignment: `x = val`
    if ((m = /^([A-Za-z_][A-Za-z0-9_₀-₉]*)\s*=\s*([^=][\s\S]*)$/.exec(st))) {
      return [`${normalizeSubscripts(m[1])} = ${emitExpr(m[2], ctx)};`];
    }
    // Bare expression (tail return if last statement of fn)
    const e = emitExpr(st, ctx);
    return [ctx.isTail ? `return ${e};` : `${e};`];
  }

  function emitIfChain(src, ctx) {
    const branches = parseIfBranches(src);
    const lines = [];
    for (let i = 0; i < branches.length; i++) {
      const br = branches[i];
      const inner = emitBlock(br.body, { ...ctx, isTail: false });
      if (i === 0) {
        lines.push(`if (${emitCond(br.cond, ctx)}) {`);
      } else if (br.cond !== null) {
        lines.push(`} else if (${emitCond(br.cond, ctx)}) {`);
      } else {
        lines.push("} else {");
      }
      for (const l of inner) lines.push(`  ${l}`);
    }
    lines.push("}");
    return lines;
  }

  function emitCond(raw, ctx) {
    const e = emitExpr(raw, { ...ctx, wantBool: true });
    if (/^(?:u64_lt|u64_le|u64_gt|u64_ge)\(/.test(e) || /==|!=|&&|\|\|/.test(e)) return e;
    return `(${e} != 0)`;
  }

  function emitExpr(raw, ctx) {
    const norm = normalizeMathExpr(raw);
    const toks = tokenizeImpExpr(norm);
    let pos = 0;
    const peek = () => toks[pos];
    const eat = () => toks[pos++];

    function parseOr() {
      let l = parseAnd();
      while (peek()?.k === "OP" && peek().v === "||") { eat(); l = `(${l} || ${parseAnd()})`; }
      return l;
    }
    function parseAnd() {
      let l = parseBitOr();
      while (peek()?.k === "OP" && peek().v === "&&") { eat(); l = `(${l} && ${parseBitOr()})`; }
      return l;
    }
    function parseBitOr() {
      let l = parseBitXor();
      while (peek()?.k === "OP" && peek().v === "|") { eat(); l = `u64_bor(${l}, ${parseBitXor()})`; }
      return l;
    }
    function parseBitXor() {
      let l = parseBitAnd();
      while (peek()?.k === "OP" && peek().v === "^") {
        eat();
        const r = parseBitAnd();
        l = ctx.isMath ? `u64_pow(${l}, ${r})` : `u64_bxor(${l}, ${r})`;
      }
      return l;
    }
    function parseBitAnd() {
      let l = parseEq();
      while (peek()?.k === "OP" && peek().v === "&") { eat(); l = `u64_band(${l}, ${parseEq()})`; }
      return l;
    }
    function parseEq() {
      let l = parseRel();
      while (peek()?.k === "OP" && (peek().v === "==" || peek().v === "!=")) {
        const op = eat().v;
        l = `(${l} ${op} ${parseRel()})`;
      }
      return l;
    }
    function parseRel() {
      let l = parseShift();
      while (peek()?.k === "OP" && ["<", "<=", ">", ">="].includes(peek().v)) {
        const op = eat().v;
        const r = parseShift();
        const fn = op === "<" ? "u64_lt" : op === "<=" ? "u64_le" : op === ">" ? "u64_gt" : "u64_ge";
        l = `${fn}(${l}, ${r})`;
      }
      return l;
    }
    function parseShift() {
      let l = parseAdd();
      while (peek()?.k === "OP" && (peek().v === "<<" || peek().v === ">>")) {
        const op = eat().v;
        l = `${op === "<<" ? "u64_shl" : "u64_shr"}(${l}, ${parseAdd()})`;
      }
      return l;
    }
    function parseAdd() {
      let l = parseMul();
      while (peek()?.k === "OP" && (peek().v === "+" || peek().v === "-")) {
        const op = eat().v;
        l = `${op === "+" ? "u64_add" : "u64_sub"}(${l}, ${parseMul()})`;
      }
      return l;
    }
    function parseMul() {
      let l = parsePow();
      while (peek()?.k === "OP" && (peek().v === "*" || peek().v === "/" || peek().v === "%")) {
        const op = eat().v;
        const fn = op === "*" ? "u64_mul" : op === "/" ? "u64_div" : "u64_mod";
        l = `${fn}(${l}, ${parsePow()})`;
      }
      return l;
    }
    function parsePow() {
      let l = parseUnary();
      if (peek()?.k === "OP" && peek().v === "**") {
        eat();
        l = `u64_pow(${l}, ${parsePow()})`;
      }
      return l;
    }
    function parseUnary() {
      if (peek()?.k === "OP" && peek().v === "&") {
        eat();
        const id = eat().v;
        const reg = regionMap.get(id);
        if (!reg) throw new Error(`Cannot take address of unknown region '${id}'`);
        return String(reg.addr);
      }
      if (peek()?.k === "OP" && peek().v === "-") {
        eat();
        return `u64_sub(0, ${parseUnary()})`;
      }
      return parsePrimary();
    }
    function parsePrimary() {
      const t = peek();
      if (!t) return "0";
      if (t.k === "NUM") {
        eat();
        const bi = BigInt(t.v);
        return bi <= 4611686018427387903n ? bi.toString() : `u64_from_str("${bi.toString()}")`;
      }
      if (t.k === "STR") {
        eat();
        return JSON.stringify(t.v);
      }
      if (t.k === "OP" && t.v === "(") {
        eat();
        const e = parseOr();
        if (peek()?.k === "OP" && peek().v === ")") eat();
        return e;
      }
      if (t.k === "ID") {
        const name = eat().v;
        // Qualified member: `sys.in(...)`, `disk.write(...)`, `Recovery.Ready(...)`, `SUPER_A.gen`
        if (peek()?.k === "OP" && peek().v === ".") {
          eat();
          const field = eat().v;
          if (peek()?.k === "OP" && peek().v === "(") {
            const args = parseCallArgs();
            const q = `${name}.${field}`;
            const uioMap = {
              "ram.load8": "uio_load8", "ram.store8": "uio_store8",
              "ram.load64": "uio_load64", "ram.store64": "uio_store64",
              "sys.in": "uio_sys_in", "sys.out": "uio_sys_out", "sys.out_str": "uio_sys_out_str",
              "disk.read": "uio_disk_read", "disk.write": "uio_disk_write",
              "disk.fsync": "uio_disk_fsync", "disk.commit": "uio_disk_commit",
              "clock.ns": "uio_clock_ns",
            };
            if (uioMap[q]) return `${uioMap[q]}(${args.join(", ")})`;
            if (enumMap.has(name)) return `${name}_${field}(${args.join(", ")})`;
            throw new Error(`Unknown qualified call '${q}'`);
          }
          if (enumMap.has(name)) return `${name}_${field}`;
          const reg = regionMap.get(name);
          if (reg && reg.isStruct) return `uio_load64(u64_add(${reg.addr}, ${fieldOffset(reg.type, field)}))`;
          if (ctx.paramTypes.has(name)) return `uio_load64(u64_add(${name}, ${fieldOffset(ctx.paramTypes.get(name), field)}))`;
          throw new Error(`Unknown field access '${name}.${field}'`);
        }
        // Array index: `BUF[i]`
        if (peek()?.k === "OP" && peek().v === "[") {
          eat();
          const idx = parseOr();
          if (peek()?.k === "OP" && peek().v === "]") eat();
          const reg = regionMap.get(name);
          if (!reg) throw new Error(`Unknown region '${name}'`);
          return `uio_load8(u64_add(${reg.addr}, ${idx}))`;
        }
        // Function / math call
        if (peek()?.k === "OP" && peek().v === "(") {
          const args = parseCallArgs();
          if (doc.maths.some((m) => m.name === name)) return `_n1_m_${name}(${args.join(", ")})`;
          if (doc.fns.some((f) => f.name === name)) return `_n1_fn_${name}(${args.join(", ")})`;
          throw new Error(`Unknown call '${name}'`);
        }
        if (constMap.has(name)) {
          const bi = constMap.get(name);
          return bi <= 4611686018427387903n ? bi.toString() : `u64_from_str("${bi.toString()}")`;
        }
        if (regionMap.has(name)) return String(regionMap.get(name).addr);
        return name;
      }
      throw new Error(`Unexpected token '${t.v}' in Universal IO expression '${raw}'`);
    }
    function parseCallArgs() {
      eat(); // (
      const args = [];
      if (!(peek()?.k === "OP" && peek().v === ")")) {
        args.push(parseOr());
        while (peek()?.k === "OP" && peek().v === ",") { eat(); args.push(parseOr()); }
      }
      if (peek()?.k === "OP" && peek().v === ")") eat();
      return args;
    }

    return parseOr();
  }
}

function splitImpStmts(body) {
  const out = [];
  let i = 0;
  const n = body.length;
  while (i < n) {
    while (i < n && /\s/.test(body[i])) i++;
    if (i >= n) break;
    if (body[i] === "#") { while (i < n && body[i] !== "\n") i++; continue; }
    const start = i;
    let brace = 0, paren = 0, inStr = false, seenBrace = false;
    while (i < n) {
      const ch = body[i];
      if (inStr) { if (ch === "\\") i += 2; else { if (ch === '"') inStr = false; i++; } continue; }
      if (ch === '"') { inStr = true; i++; continue; }
      if (ch === "#") { while (i < n && body[i] !== "\n") i++; if (brace === 0 && paren === 0) break; continue; }
      if (ch === "(") paren++;
      else if (ch === ")") paren = Math.max(0, paren - 1);
      else if (ch === "{") { brace++; seenBrace = true; }
      else if (ch === "}") {
        brace--;
        if (brace === 0 && seenBrace) {
          i++;
          // Keep `else if` / `else` attached to `if`
          let k = i;
          while (k < n && /\s/.test(body[k])) k++;
          if (body.slice(k, k + 4) === "else" && /\s|\{/.test(body[k + 4] || " ")) {
            i = k;
            seenBrace = false;
            continue;
          }
          break;
        }
      } else if ((ch === "\n" || ch === ";") && brace === 0 && paren === 0) {
        i++;
        break;
      }
      i++;
    }
    const text = body.slice(start, i).trim().replace(/;$/, "").trim();
    if (text) out.push(text);
  }
  return out;
}

function parseIfBranches(src) {
  const branches = [];
  let i = 0;
  const n = src.length;
  while (i < n) {
    while (i < n && /\s/.test(src[i])) i++;
    let cond = null;
    if (src.slice(i, i + 2) === "if") {
      i += 2;
      const braceIdx = src.indexOf("{", i);
      cond = src.slice(i, braceIdx).trim();
      i = braceIdx;
    } else if (src.slice(i, i + 4) === "else") {
      i += 4;
      while (i < n && /\s/.test(src[i])) i++;
      if (src.slice(i, i + 2) === "if") {
        i += 2;
        const braceIdx = src.indexOf("{", i);
        cond = src.slice(i, braceIdx).trim();
        i = braceIdx;
      }
    }
    const open = src.indexOf("{", i);
    const close = findMatchingBrace(src, open);
    branches.push({ cond, body: src.slice(open + 1, close) });
    i = close + 1;
  }
  return branches;
}

function parseMatchArms(body) {
  const arms = [];
  let i = 0;
  const n = body.length;
  while (i < n) {
    while (i < n && /[\s,]/.test(body[i])) i++;
    if (i >= n) break;
    const arrow = body.indexOf("=>", i) !== -1 && (body.indexOf("⇒", i) === -1 || body.indexOf("=>", i) < body.indexOf("⇒", i))
      ? { idx: body.indexOf("=>", i), len: 2 }
      : { idx: body.indexOf("⇒", i), len: 1 };
    if (arrow.idx === -1) break;
    const patRaw = body.slice(i, arrow.idx).trim();
    i = arrow.idx + arrow.len;
    while (i < n && /\s/.test(body[i])) i++;
    let armBody;
    if (body[i] === "{") {
      const close = findMatchingBrace(body, i);
      armBody = body.slice(i + 1, close);
      i = close + 1;
    } else {
      const nl = body.indexOf("\n", i);
      armBody = nl === -1 ? body.slice(i) : body.slice(i, nl);
      i = nl === -1 ? n : nl + 1;
    }
    const pm = /^([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_]*)(?:\(([^)]*)\))?$/.exec(patRaw);
    arms.push(pm ? {
      enumName: pm[1],
      variant: pm[2],
      binds: pm[3] ? pm[3].split(",").map((s) => normalizeSubscripts(s.trim())).filter(Boolean) : [],
      body: armBody,
    } : { enumName: null, variant: null, binds: [], body: armBody });
  }
  return arms;
}

function tokenizeImpExpr(expr) {
  const out = [];
  let i = 0;
  while (i < expr.length) {
    const ch = expr[i];
    if (/\s/.test(ch)) { i++; continue; }
    if (ch === '"') {
      let s = "";
      i++;
      while (i < expr.length && expr[i] !== '"') {
        if (expr[i] === "\\" && i + 1 < expr.length) {
          const e = expr[++i];
          s += e === "n" ? "\n" : e === "t" ? "\t" : e === "r" ? "\r" : e;
        } else s += expr[i];
        i++;
      }
      i++;
      out.push({ k: "STR", v: s });
      continue;
    }
    if (/[0-9]/.test(ch)) {
      let j = i;
      if (expr.slice(i, i + 2).toLowerCase() === "0x") {
        j += 2;
        while (j < expr.length && /[0-9a-fA-F]/.test(expr[j])) j++;
        out.push({ k: "NUM", v: BigInt(expr.slice(i, j)).toString() });
      } else {
        while (j < expr.length && /[0-9]/.test(expr[j])) j++;
        out.push({ k: "NUM", v: expr.slice(i, j) });
      }
      i = j;
      continue;
    }
    if (/[A-Za-z_]/.test(ch)) {
      let j = i;
      while (j < expr.length && /[A-Za-z0-9_]/.test(expr[j])) j++;
      out.push({ k: "ID", v: expr.slice(i, j) });
      i = j;
      continue;
    }
    const two = expr.slice(i, i + 2);
    if (["==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "=>", "->", "**"].includes(two)) {
      out.push({ k: "OP", v: two });
      i += 2;
      continue;
    }
    out.push({ k: "OP", v: ch });
    i++;
  }
  return out;
}
