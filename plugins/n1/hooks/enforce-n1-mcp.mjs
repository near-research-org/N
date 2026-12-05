#!/usr/bin/env node
/**
 * Antigravity PreToolUse guard enforcing that N1 (.n files and N compiler
 * operations) is accessed exclusively through the unified `n1` MCP tool.
 */

import fs from "node:fs";

function deny(reason) {
  process.stdout.write(JSON.stringify({ decision: "deny", reason }) + "\n");
  process.exit(0);
}

function allow() {
  process.stdout.write(JSON.stringify({ decision: "allow" }) + "\n");
  process.exit(0);
}

let raw = "";
try { raw = fs.readFileSync(0, "utf8"); } catch { allow(); }

let payload;
try { payload = JSON.parse(raw); } catch { allow(); }

const toolCall = payload && payload.toolCall;
if (!toolCall || typeof toolCall !== "object") allow();

const name = String(toolCall.name || "").toLowerCase();
const args = (toolCall.args && typeof toolCall.args === "object") ? toolCall.args : {};

if (name === "edit_file" || name === "write_file") {
  const targetPath = String(args.Path || args.path || "");
  if (/\.n$/i.test(targetPath.trim())) {
    deny(
      `Direct ${name} on '${targetPath}' is blocked. N1 (.n) files must be edited exclusively through the unified 'n1' MCP tool (write, edit, apply, or live chalkboard).`
    );
  }
  allow();
}

if (name === "run_command") {
  const cmd = String(args.CommandLine || args.command || "");

  const cliPatterns = [
    /(?:^|[;&|(\s])(?:\.\/)?(?:[\w./-]*\/)?nc\/bin\/nc(?:_stage\d+)?(?:\s|$)/,
    /(?:^|[;&|(\s])(?:\.\/)?(?:[\w./-]*\/)?nc\/bootstrap\.sh(?:\s|$)/,
    /(?:^|[;&|(\s])(?:\.\/)?(?:[\w./-]*\/)?nc\/verify_ftn\.sh(?:\s|$)/,
    /(?:^|[;&|(\s])(?:python3?\s+)?(?:\.\/)?(?:[\w./-]*\/)?nc\/stage0_boot\.py(?:\s|$)/,
    /(?:^|[;&|(\s])(?:\.\/)?(?:[\w./-]*\/)?n_hv(?:\s|$)/,
    /(?:^|[;&|(\s])nc\s+(?:compile|check|cad-json|export-lean|lean|export-tex-table|check-tex)(?:\s|$)/,
  ];
  for (const re of cliPatterns) {
    if (re.test(cmd)) {
      deny(
        "Standalone N compiler CLI execution is blocked. Use the unified 'n1' MCP tool (check, run, cad_json, export_lean, bootstrap, verify_ftn)."
      );
    }
  }

  const shellEditPatterns = [
    /(?:^|[;&|(\s])(?:cat|printf|echo|tee)\b[^;&|\n]*>{1,2}\s*["']?[^\s"'`;&|]+\.n\b/,
    /(?:^|[;&|(\s])(?:sed|perl)\s+[^;&|\n]*-i\b[^;&|\n]*\.n\b/,
    /(?:^|[;&|(\s])(?:cp|mv|rm|touch|truncate)\s+[^;&|\n]*\.n(?:\s|$|["'])/,
    />\s*["']?[^\s"'`;&|]+\.n(?:\s|$|["'])/,
  ];
  for (const re of shellEditPatterns) {
    if (re.test(cmd)) {
      deny(
        "Modifying or deleting .n files from the shell is blocked. Use the unified 'n1' MCP tool (write, edit, apply, delete)."
      );
    }
  }

  allow();
}

allow();
