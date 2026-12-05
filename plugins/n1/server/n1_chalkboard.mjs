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
 * Deterministic Universal IO Virtual Machine for executing verified N1 `fn main()`.
 * Supports:
 *   - Pure `@ U₀` `math` calls and 64-bit unsigned arithmetic/bitwise ops
 *   - Typed `struct` + `region` memory + `ram.load8/load64/store8/store64`
 *   - Tagged `enum` values + exhaustive `match`
 *   - Hostile chunked `sys.in` / `sys.out` / `sys.out_str` (`In` / `Out` / `Sys`)
 *   - Crash-safe block `disk.read` / `disk.write` / `disk.fsync` / `disk.commit`
 *     (supports power-loss simulation via `crashAfterWrites` and persistent block disk!)
 *   - Deterministic `clock.ns()`
 */
export function runN1UniversalIO(doc, options = {}) {
  const mainFn = doc.fns.find((f) => f.name === "main");
  if (!mainFn) {
    throw new Error(`No 'fn main()' found in ${doc.name}`);
  }

  const stdinBuf = Buffer.from(options.stdin || "", "utf8");
  const chunkSize = Math.max(1, Number(options.chunk_size) || 64);
  let stdinPos = 0;
  let stdoutChunks = [];
  let clockNs = 1_000_000_000n;
  const ioTrace = [];

  // Block disk (4 KiB blocks, committed + volatile staged writes for crash-safety testing!)
  const committedDisk = new Map();
  if (options.diskState && typeof options.diskState === "object") {
    for (const [blk, b64] of Object.entries(options.diskState)) {
      committedDisk.set(Number(blk), Buffer.from(b64, "base64"));
    }
  }
  const stagedDisk = new Map();
  let diskWrites = 0;
  const crashAfterWrites = options.crash_after_writes ? Number(options.crash_after_writes) : null;

  // Allocate typed regions & raw RAM
  const regions = new Map();
  const ram = new Map(); // byte address -> BigInt (u8)
  const regionAddrs = new Map();
  let nextAddr = 0x40200000n;

  const structMap = new Map(doc.structs.map((s) => [s.name, s]));
  const enumMap = new Map(doc.enums.map((e) => [e.name, e]));
  const fnMap = new Map(doc.fns.map((f) => [f.name, f]));
  const mathMap = new Map(doc.maths.map((m) => [m.name, m]));
  const constMap = new Map();
  for (const c of doc.consts) {
    const val = evalExactScalar(c.expr, doc);
    constMap.set(c.name, val.n / val.d);
  }

  for (const r of doc.regions) {
    const addr = nextAddr;
    regionAddrs.set(r.name, addr);
    if (structMap.has(r.type)) {
      const s = structMap.get(r.type);
      const obj = { __kind: "struct", __type: r.type, __addr: addr, fields: {} };
      for (const f of s.fields) obj.fields[f.name] = 0n;
      regions.set(r.name, obj);
      nextAddr += 4096n;
    } else {
      const len = r.length || 64;
      const arr = new Uint8Array(len);
      regions.set(r.name, { __kind: "bytes", __type: r.type, __addr: addr, data: arr });
      nextAddr += BigInt(Math.max(4096, len));
    }
  }

  const addrToRegion = (addr) => {
    for (const r of regions.values()) {
      if (addr >= r.__addr && addr < r.__addr + 4096n) return r;
    }
    return null;
  };

  const MASK64 = (1n << 64n) - 1n;
  const u64 = (v) => BigInt.asUintN(64, v);

  function readByte(addr) {
    const r = addrToRegion(addr);
    if (r && r.__kind === "bytes") {
      const off = Number(addr - r.__addr);
      return BigInt(r.data[off] || 0);
    }
    return ram.get(addr) ?? 0n;
  }

  function writeByte(addr, val) {
    const b = Number(val & 0xffn);
    const r = addrToRegion(addr);
    if (r && r.__kind === "bytes") {
      const off = Number(addr - r.__addr);
      if (off >= 0 && off < r.data.length) r.data[off] = b;
      return;
    }
    ram.set(addr, BigInt(b));
  }

  function serializeTargetToBlock(target) {
    const buf = Buffer.alloc(4096);
    if (target && target.__kind === "struct") {
      const s = structMap.get(target.__type);
      s.fields.forEach((f, idx) => {
        buf.writeBigUInt64LE(u64(target.fields[f.name] ?? 0n), idx * 8);
      });
    } else if (target && target.__kind === "bytes") {
      Buffer.from(target.data).copy(buf, 0);
    }
    return buf;
  }

  function deserializeBlockToTarget(buf, target) {
    if (target && target.__kind === "struct") {
      const s = structMap.get(target.__type);
      s.fields.forEach((f, idx) => {
        target.fields[f.name] = buf.readBigUInt64LE(idx * 8);
      });
    } else if (target && target.__kind === "bytes") {
      buf.copy(Buffer.from(target.data.buffer, target.data.byteOffset, target.data.byteLength), 0, 0, target.data.length);
    }
  }

  class ReturnSignal {
    constructor(val) { this.val = val; }
  }
  class BreakSignal {}
  class CrashSignal {
    constructor(msg) { this.msg = msg; }
  }

  let stepBudget = 200000;

  function evalFn(fn, argVals) {
    const env = new Map();
    fn.params.forEach((p, idx) => env.set(p.name, argVals[idx] ?? 0n));
    try {
      return execBlock(normalizeSubscripts(fn.body), env);
    } catch (sig) {
      if (sig instanceof ReturnSignal) return sig.val;
      throw sig;
    }
  }

  function execBlock(code, env) {
    const stmts = splitBlockStmts(code);
    let last = 0n;
    for (const s of stmts) {
      if (--stepBudget <= 0) throw new Error("Execution step budget exceeded (possible infinite loop)");
      last = execStmt(s, env);
    }
    return last;
  }

  function splitBlockStmts(code) {
    const out = [];
    let i = 0;
    const n = code.length;
    while (i < n) {
      while (i < n && /[\s;]/.test(code[i])) i++;
      if (i >= n) break;
      if (code[i] === "#") { while (i < n && code[i] !== "\n") i++; continue; }
      const start = i;
      let bDepth = 0, pDepth = 0, inStr = false;
      while (i < n) {
        const ch = code[i];
        if (inStr) {
          if (ch === "\\") { i += 2; continue; }
          if (ch === '"') inStr = false;
          i++; continue;
        }
        if (ch === '"') { inStr = true; i++; continue; }
        if (ch === "#") {
          while (i < n && code[i] !== "\n") i++;
          if (bDepth === 0 && pDepth === 0) break;
          continue;
        }
        if (ch === "(") pDepth++;
        else if (ch === ")") pDepth = Math.max(0, pDepth - 1);
        else if (ch === "{") bDepth++;
        else if (ch === "}") {
          bDepth--;
          if (bDepth === 0 && pDepth === 0) {
            i++;
            // Check for `else` / `else if` continuation
            let k = i;
            while (k < n && /\s/.test(code[k])) k++;
            if (code.slice(k).startsWith("else") && !/[A-Za-z0-9_]/.test(code[k + 4] || "")) {
              i = k;
              continue;
            }
            break;
          }
        } else if ((ch === "\n" || ch === ";") && bDepth === 0 && pDepth === 0) {
          i++; break;
        }
        i++;
      }
      const text = code.slice(start, i).trim();
      if (text) out.push(text);
    }
    return out;
  }

  function execStmt(raw, env) {
    const s = stripTrailingComment(raw).trim();
    if (!s) return 0n;
    if (s === "break") throw new BreakSignal();
    if (s.startsWith("return")) {
      const rest = s.slice(6).trim();
      throw new ReturnSignal(rest ? evalVal(rest, env) : 0n);
    }
    let m = /^let\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([\s\S]+)$/.exec(s);
    if (m) {
      const val = evalVal(m[2], env);
      env.set(m[1], val);
      return val;
    }
    if (s.startsWith("while ")) {
      const openIdx = s.indexOf("{");
      const closeIdx = findMatchingBrace(s, openIdx);
      const condStr = s.slice(6, openIdx).trim();
      const bodyStr = s.slice(openIdx + 1, closeIdx);
      while (truthy(evalVal(condStr, env))) {
        if (--stepBudget <= 0) throw new Error("Execution step budget exceeded in while loop");
        try {
          execBlock(bodyStr, env);
        } catch (sig) {
          if (sig instanceof BreakSignal) break;
          throw sig;
        }
      }
      return 0n;
    }
    if (s.startsWith("if ")) {
      return execIfChain(s, env);
    }
    if (s.startsWith("match ")) {
      const openIdx = s.indexOf("{");
      const closeIdx = findMatchingBrace(s, openIdx);
      const scrut = evalVal(s.slice(6, openIdx).trim(), env);
      const armsStr = s.slice(openIdx + 1, closeIdx);
      return execMatch(scrut, armsStr, env);
    }
    // Assignment: TARGET = EXPR (where `=` is not `==`, `!=`, `<=`, `>=`)
    const eqIdx = findAssignEq(s);
    if (eqIdx !== -1) {
      const lhs = s.slice(0, eqIdx).trim();
      const rhs = evalVal(s.slice(eqIdx + 1).trim(), env);
      assignLhs(lhs, rhs, env);
      return rhs;
    }
    return evalVal(s, env);
  }

  function execIfChain(s, env) {
    let cur = s.trim();
    while (cur.startsWith("if ")) {
      const openIdx = cur.indexOf("{");
      const closeIdx = findMatchingBrace(cur, openIdx);
      const condStr = cur.slice(3, openIdx).trim();
      const thenBody = cur.slice(openIdx + 1, closeIdx);
      if (truthy(evalVal(condStr, env))) {
        return execBlock(thenBody, env);
      }
      cur = cur.slice(closeIdx + 1).trim();
      if (cur.startsWith("else if ")) {
        cur = cur.slice(5).trim();
        continue;
      }
      if (cur.startsWith("else")) {
        const eOpen = cur.indexOf("{");
        const eClose = findMatchingBrace(cur, eOpen);
        return execBlock(cur.slice(eOpen + 1, eClose), env);
      }
      break;
    }
    return 0n;
  }

  function execMatch(scrut, armsStr, env) {
    let i = 0;
    const n = armsStr.length;
    while (i < n) {
      while (i < n && /[\s,]/.test(armsStr[i])) i++;
      if (i >= n) break;
      if (armsStr[i] === "#") { while (i < n && armsStr[i] !== "\n") i++; continue; }
      const arrowIdx = findArrow(armsStr, i);
      if (arrowIdx === -1) break;
      const pat = armsStr.slice(i, arrowIdx).trim();
      let j = arrowIdx + (armsStr[arrowIdx] === "⇒" ? 1 : 2);
      while (j < n && /\s/.test(armsStr[j])) j++;
      let body;
      if (armsStr[j] === "{") {
        const close = findMatchingBrace(armsStr, j);
        body = armsStr.slice(j + 1, close);
        i = close + 1;
      } else {
        const start = j;
        while (j < n && armsStr[j] !== "\n") j++;
        body = armsStr.slice(start, j).trim();
        i = j + 1;
      }
      if (pat === "_") return execBlock(body, new Map(env));
      const pm = /^([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_]*)(?:\(([^)]*)\))?$/.exec(pat);
      if (pm && scrut && scrut.__kind === "enum" && scrut.__enum === pm[1] && scrut.__variant === pm[2]) {
        const subEnv = new Map(env);
        if (pm[3] && pm[3].trim()) {
          const names = pm[3].split(",").map((x) => x.trim());
          names.forEach((nm, idx) => subEnv.set(nm, scrut.args[idx] ?? 0n));
        }
        return execBlock(body, subEnv);
      }
    }
    throw new Error(`No matching arm for value ${JSON.stringify(scrut)}`);
  }

  function findArrow(str, from) {
    for (let i = from; i < str.length; i++) {
      if (str[i] === "⇒") return i;
      if (str[i] === "=" && str[i + 1] === ">") return i;
    }
    return -1;
  }

  function findAssignEq(s) {
    let p = 0, b = 0, inStr = false;
    for (let i = 0; i < s.length; i++) {
      const ch = s[i];
      if (inStr) { if (ch === "\\") i++; else if (ch === '"') inStr = false; continue; }
      if (ch === '"') { inStr = true; continue; }
      if (ch === "(" || ch === "[") p++;
      else if (ch === ")" || ch === "]") p--;
      else if (ch === "{") b++;
      else if (ch === "}") b--;
      else if (p === 0 && b === 0 && ch === "=") {
        const prev = s[i - 1], next = s[i + 1];
        if (prev !== "=" && prev !== "!" && prev !== "<" && prev !== ">" && next !== "=" && next !== ">") {
          return i;
        }
      }
    }
    return -1;
  }

  function assignLhs(lhs, rhs, env) {
    let m = /^([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_]*)$/.exec(lhs);
    if (m) {
      const obj = env.get(m[1]) || regions.get(m[1]);
      if (!obj || obj.__kind !== "struct") throw new Error(`Cannot assign field '${lhs}'`);
      obj.fields[m[2]] = u64(rhs);
      return;
    }
    m = /^([A-Za-z_][A-Za-z0-9_]*)\[([\s\S]+)\]$/.exec(lhs);
    if (m) {
      const r = regions.get(m[1]);
      const idx = Number(evalVal(m[2], env));
      if (!r || r.__kind !== "bytes") throw new Error(`Cannot index '${lhs}'`);
      if (idx < 0 || idx >= r.data.length) throw new Error(`Runtime bounds error: ${m[1]}[${idx}]`);
      r.data[idx] = Number(rhs & 0xffn);
      return;
    }
    env.set(lhs, rhs);
  }

  const truthy = (v) => (typeof v === "bigint" ? v !== 0n : Boolean(v));

  function evalVal(rawExpr, env, { powCaret = false } = {}) {
    // Expand Unicode superscripts into multiplication before runtime lexing so `^` remains bitwise XOR in fns!
    const preExpr = String(rawExpr)
      .replace(/(\([^()]+\)|[A-Za-z_][A-Za-z0-9_₀-₉]*|\d+)²/g, "(($1)*($1))")
      .replace(/(\([^()]+\)|[A-Za-z_][A-Za-z0-9_₀-₉]*|\d+)³/g, "(($1)*($1)*($1))")
      .replace(/(\([^()]+\)|[A-Za-z_][A-Za-z0-9_₀-₉]*|\d+)⁴/g, "((($1)*($1))*(($1)*($1)))");
    const expr = normalizeMathExpr(preExpr);
    const toks = lexRuntime(expr);
    let p = 0;
    const peek = () => toks[p];
    const eat = (v) => {
      const t = toks[p];
      if (!t || (v !== undefined && t.v !== v)) throw new Error(`Expected '${v}' in '${expr}', got '${t ? t.v : "EOF"}'`);
      p++;
      return t;
    };
    const numVal = (v) => (v && typeof v === "object" && typeof v.__addr === "bigint" ? v.__addr : v);

    const parseOr = () => {
      let l = parseAnd();
      while (peek() && peek().v === "||") { eat("||"); l = truthy(l) || truthy(parseAnd()) ? 1n : 0n; }
      return l;
    };
    const parseAnd = () => {
      let l = parseBitOr();
      while (peek() && peek().v === "&&") { eat("&&"); l = truthy(l) && truthy(parseBitOr()) ? 1n : 0n; }
      return l;
    };
    const parseBitOr = () => {
      let l = parseBitXor();
      while (peek() && peek().v === "|") { eat("|"); l = u64(l | parseBitXor()); }
      return l;
    };
    const parseBitXor = () => {
      let l = parseBitAnd();
      while (!powCaret && peek() && peek().v === "^") { eat("^"); l = u64(l ^ parseBitAnd()); }
      return l;
    };
    const parseBitAnd = () => {
      let l = parseEq();
      while (peek() && peek().v === "&") { eat("&"); l = u64(l & parseEq()); }
      return l;
    };
    const parseEq = () => {
      let l = parseCmp();
      while (peek() && (peek().v === "==" || peek().v === "!=")) {
        const op = eat().v;
        const r = parseCmp();
        l = (op === "==" ? l === r : l !== r) ? 1n : 0n;
      }
      return l;
    };
    const parseCmp = () => {
      let l = parseShift();
      while (peek() && (peek().v === "<" || peek().v === "<=" || peek().v === ">" || peek().v === ">=")) {
        const op = eat().v;
        const r = parseShift();
        l = (op === "<" ? l < r : op === "<=" ? l <= r : op === ">" ? l > r : l >= r) ? 1n : 0n;
      }
      return l;
    };
    const parseShift = () => {
      let l = parseAdd();
      while (peek() && (peek().v === "<<" || peek().v === ">>")) {
        const op = eat().v;
        const r = parseAdd();
        l = op === "<<" ? u64(l << (r & 63n)) : u64(l >> (r & 63n));
      }
      return l;
    };
    const parseAdd = () => {
      let l = parseMul();
      while (peek() && (peek().v === "+" || peek().v === "-")) {
        const op = eat().v;
        const r = parseMul();
        l = op === "+" ? u64(numVal(l) + numVal(r)) : u64(numVal(l) - numVal(r));
      }
      return l;
    };
    const parseMul = () => {
      let l = parsePow();
      while (peek() && (peek().v === "*" || peek().v === "/" || peek().v === "%")) {
        const op = eat().v;
        const r = parsePow();
        const lv = numVal(l), rv = numVal(r);
        if (op === "*") l = u64(lv * rv);
        else if (op === "/") l = rv === 0n ? 0n : u64(lv / rv);
        else l = rv === 0n ? 0n : u64(lv % rv);
      }
      return l;
    };
    const parsePow = () => {
      let base = parseUnary();
      if (powCaret && peek() && peek().v === "^") {
        eat("^");
        const exp = numVal(parseUnary());
        let acc = 1n;
        for (let i = 0n; i < exp; i++) acc = u64(acc * numVal(base));
        return acc;
      }
      return base;
    };
    const parseUnary = () => {
      if (peek() && peek().v === "-") { eat("-"); return u64(-parseUnary()); }
      if (peek() && peek().v === "&") {
        eat("&");
        const name = eat().v;
        const r = regions.get(name);
        if (!r) throw new Error(`Unknown region '&${name}'`);
        return r;
      }
      return parsePostfix();
    };
    const parsePostfix = () => {
      let v = parseAtom();
      while (peek()) {
        if (peek().v === ".") {
          eat(".");
          const field = eat().v;
          if (peek() && peek().v === "(") {
            eat("(");
            const args = [];
            if (peek() && peek().v !== ")") {
              args.push(parseOr());
              while (peek() && peek().v === ",") { eat(","); args.push(parseOr()); }
            }
            eat(")");
            v = callNamespaced(v, field, args);
          } else if (v && v.__kind === "enum_ns") {
            v = { __kind: "enum", __enum: v.__name, __variant: field, args: [] };
          } else if (v && v.__kind === "struct") {
            v = v.fields[field] ?? 0n;
          } else {
            throw new Error(`Invalid field access '.${field}'`);
          }
        } else if (peek().v === "[") {
          eat("[");
          const idx = Number(parseOr());
          eat("]");
          if (v && v.__kind === "bytes") {
            v = BigInt(v.data[idx] || 0);
          } else {
            throw new Error(`Cannot index non-array value`);
          }
        } else if (v && v.__kind === "bytes" && peek().v === "+") {
          // Pointer arithmetic on `&NUM_BUF + offset`
          eat("+");
          const off = parseMul();
          v = u64(v.__addr + off);
        } else {
          break;
        }
      }
      return v;
    };
    const parseAtom = () => {
      const t = peek();
      if (!t) throw new Error(`Unexpected end of expression '${expr}'`);
      if (t.k === "NUM") { eat(); return u64(BigInt(t.v)); }
      if (t.k === "STR") { eat(); return t.v; }
      if (t.v === "(") { eat("("); const v = parseOr(); eat(")"); return v; }
      if (t.k === "ID") {
        const name = eat().v;
        if (peek() && peek().v === "(") {
          eat("(");
          const args = [];
          if (peek() && peek().v !== ")") {
            args.push(parseOr());
            while (peek() && peek().v === ",") { eat(","); args.push(parseOr()); }
          }
          eat(")");
          if (fnMap.has(name)) return evalFn(fnMap.get(name), args);
          if (mathMap.has(name)) {
            const m = mathMap.get(name);
            const subEnv = new Map();
            m.params.forEach((pm, idx) => subEnv.set(pm, args[idx] ?? 0n));
            return evalVal(m.body, subEnv, { powCaret: true });
          }
          throw new Error(`Unknown function '${name}'`);
        }
        if (env.has(name)) return env.get(name);
        if (regions.has(name)) return regions.get(name);
        if (constMap.has(name)) return u64(constMap.get(name));
        if (enumMap.has(name)) return { __kind: "enum_ns", __name: name };
        if (name === "sys" || name === "io" || name === "disk" || name === "ram" || name === "clock") {
          return { __kind: "port", __name: name };
        }
        throw new Error(`Unbound variable '${name}' in '${expr}'`);
      }
      throw new Error(`Unexpected token '${t.v}' in '${expr}'`);
    };

    const res = parseOr();
    return res;
  }

  function callNamespaced(ns, method, args) {
    if (ns && ns.__kind === "enum_ns") {
      return { __kind: "enum", __enum: ns.__name, __variant: method, args };
    }
    if (!ns || ns.__kind !== "port") throw new Error(`Cannot call '.${method}' on non-port`);
    const port = ns.__name;

    if (port === "sys" || port === "io") {
      if (method === "out_str") {
        const s = String(args[0] ?? "");
        stdoutChunks.push(Buffer.from(s, "utf8"));
        ioTrace.push(`sys.out_str(${JSON.stringify(s)})`);
        return BigInt(Buffer.byteLength(s, "utf8"));
      }
      if (method === "out") {
        const ptr = typeof args[0] === "bigint" ? args[0] : args[0].__addr;
        const len = Number(args[1] ?? 0n);
        const buf = Buffer.alloc(len);
        for (let i = 0; i < len; i++) buf[i] = Number(readByte(ptr + BigInt(i)));
        stdoutChunks.push(buf);
        ioTrace.push(`sys.out(${len}B)`);
        return BigInt(len);
      }
      if (method === "in") {
        const ptr = typeof args[0] === "bigint" ? args[0] : args[0].__addr;
        const cap = Number(args[1] ?? 0n);
        const rem = stdinBuf.length - stdinPos;
        if (rem <= 0) return 0n;
        const take = Math.min(rem, cap, chunkSize);
        for (let i = 0; i < take; i++) writeByte(ptr + BigInt(i), BigInt(stdinBuf[stdinPos + i]));
        stdinPos += take;
        ioTrace.push(`sys.in(${take}B)`);
        return BigInt(take);
      }
    }
    if (port === "ram") {
      if (method === "load8") return readByte(args[0]);
      if (method === "store8") { writeByte(args[0], args[1]); return 0n; }
      if (method === "load64") {
        let v = 0n;
        for (let i = 0; i < 8; i++) v |= readByte(args[0] + BigInt(i)) << BigInt(i * 8);
        return u64(v);
      }
      if (method === "store64") {
        const val = u64(args[1]);
        for (let i = 0; i < 8; i++) writeByte(args[0] + BigInt(i), (val >> BigInt(i * 8)) & 0xffn);
        return 0n;
      }
    }
    if (port === "disk") {
      if (method === "read") {
        const blk = Number(args[0]);
        const target = args[1];
        const buf = stagedDisk.get(blk) || committedDisk.get(blk) || Buffer.alloc(4096);
        deserializeBlockToTarget(buf, target);
        ioTrace.push(`disk.read(blk=${blk})`);
        return 0n;
      }
      if (method === "write") {
        const blk = Number(args[0]);
        const target = args[1];
        stagedDisk.set(blk, serializeTargetToBlock(target));
        diskWrites++;
        ioTrace.push(`disk.write(blk=${blk})[Dirty]`);
        if (crashAfterWrites !== null && diskWrites >= crashAfterWrites) {
          throw new CrashSignal(`Simulated power-loss after ${diskWrites} un-fsynced disk.write(s)`);
        }
        return 0n;
      }
      if (method === "fsync") {
        for (const [blk, buf] of stagedDisk.entries()) committedDisk.set(blk, buf);
        stagedDisk.clear();
        ioTrace.push("disk.fsync()[Clean]");
        return 0n;
      }
      if (method === "commit") {
        const blk = Number(args[0]);
        const target = args[1];
        for (const [b, buf] of stagedDisk.entries()) committedDisk.set(b, buf);
        stagedDisk.clear();
        committedDisk.set(blk, serializeTargetToBlock(target));
        ioTrace.push(`disk.commit(blk=${blk})[Durable]`);
        return 0n;
      }
    }
    if (port === "clock" && method === "ns") {
      clockNs += 1000n;
      return clockNs;
    }
    throw new Error(`Unsupported port operation '${port}.${method}'`);
  }

  let exitCode = 0n;
  let crashed = null;
  try {
    exitCode = evalFn(mainFn, []);
  } catch (e) {
    if (e instanceof CrashSignal) {
      crashed = e.msg;
      stagedDisk.clear(); // Un-fsynced volatile writes lost on crash!
    } else {
      throw e;
    }
  }

  const outDiskState = {};
  for (const [blk, buf] of committedDisk.entries()) {
    outDiskState[String(blk)] = buf.toString("base64");
  }

  return {
    ok: crashed === null && exitCode === 0n,
    exit_code: Number(exitCode),
    crashed,
    stdout: Buffer.concat(stdoutChunks).toString("utf8"),
    io_ops: ioTrace.length,
    io_trace: ioTrace.slice(0, 40),
    committed_blocks: committedDisk.size,
    disk_state: outDiskState,
  };
}

function lexRuntime(expr) {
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
        } else {
          s += expr[i];
        }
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
    if (["==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "=>", "->"].includes(two)) {
      out.push({ k: "OP", v: two });
      i += 2;
      continue;
    }
    out.push({ k: "OP", v: ch });
    i++;
  }
  return out;
}
