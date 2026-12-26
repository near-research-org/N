import { indexSource, sourceImports, type AxisIndex } from './language.ts'
import { isProgramPath, KERNEL } from './paths.ts'
import { spawn, type ChildProcessWithoutNullStreams } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import fs from 'node:fs'
import fsp from 'node:fs/promises'
import os from 'node:os'
import path from 'node:path'
import type { Diagnostic, FileEntry, HealthResponse, VerifyResult } from './types'

export { KERNEL }

function resolveRoot(): string {
  let dir = process.cwd()
  for (let i = 0; i < 4; i++) {
    if (fs.existsSync(path.join(dir, KERNEL))) return dir
    const parent = path.resolve(dir, '..')
    if (parent === dir) break
    dir = parent
  }
  return path.resolve(process.cwd(), '../..')
}

export const ROOT = resolveRoot()
export const STUDIO = path.join(ROOT, 'N/Studio')
export const TEMP = path.join(STUDIO, '.studio-scratch')
export const SCRATCH = path.join(STUDIO, 'scratch')

// Non-domain workspace directories and Stage-0 Lean meta-toolchain files under N/.
const SYSTEM_DIRS = new Set(['Flake'])
const EXCLUDED_PATHS = new Set([
  'N/Studio',
  'N/Verifier.lean',
  'N/World.lean',
  'N/Parser.lean',
  'N/Formatter.lean',
  'N/Cli.lean',
  'N/Linter.lean',
  'N/Lsp.lean',
  'N/Compiler.lean',
  'N/Runtime.lean',
])
export const SCRATCH_NAME = /^[A-Za-z][A-Za-z0-9_]{0,63}\.lean$/

function discoverDomains(): string[] {
  const dirs: string[] = []
  for (const entry of fs.readdirSync(/* turbopackIgnore: true */ ROOT, { withFileTypes: true })) {
    if (!entry.isDirectory() || entry.name.startsWith('.') || SYSTEM_DIRS.has(entry.name)) continue
    dirs.push(entry.name)
  }
  return dirs.sort()
}

export const STARTER = 'import N\n'

const CONTAINER_ARGS = [
  'exec', '-w', '/workspace/N/Flake/Lean', 'n-dev',
  'env', '-u', 'GIT_DIR', '-u', 'GIT_WORK_TREE',
]
const DOCKER_ENV_ARGS = [...CONTAINER_ARGS, 'lake', 'env']

const LEAN_FLAGS = [
  '--trust=0',
  '-DwarningAsError=true',
  '-DautoImplicit=false',
  '-Dstructure.strictResolutionOrder=true',
  '-DstructureDiamondWarning=true',
  '-Dsimp.rfl.checkTransparency=true',
  '-Dlinter.all=true',
  '-Dlinter.defProp=true',
  '-Dlinter.extra=true',
  '-Dlinter.tacticCheckInstances=true',
  '-Dlinter.unusedVariables.analyzeTactics=true',
]

export class StudioHttpError extends Error {
  status: number
  constructor(status: number, message: string) {
    super(message)
    this.status = status
  }
}

export function requireCondition(condition: unknown, status = 403, message = 'Forbidden path'): asserts condition {
  if (!condition) throw new StudioHttpError(status, message)
}

function allowedHosts(): Set<string> {
  const fromEnv = (process.env.STUDIO_ALLOWED_HOSTS ?? 'pedroavj.com,pedros-mac-mini-1.tail90fb4c.ts.net,100.105.208.2')
    .split(',')
    .map(s => s.trim().toLowerCase())
    .filter(Boolean)
  return new Set([
    'localhost',
    '127.0.0.1',
    '[::1]',
    os.hostname().toLowerCase(),
    ...fromEnv,
  ])
}

function extractHostname(hostHeader: string): string {
  if (!/^(?:[a-z0-9.-]+|\[::1\])(?::\d+)?$/i.test(hostHeader)) return ''
  try {
    return new URL(`http://${hostHeader}`).hostname.toLowerCase()
  } catch {
    return ''
  }
}

export function assertTrustedRequest(req: Pick<Request, 'headers'>): void {
  const trusted = allowedHosts()
  const host = req.headers.get('host') ?? ''
  const hostname = extractHostname(host)
  requireCondition(hostname && trusted.has(hostname), 403, 'Invalid host')
  const origin = req.headers.get('origin')
  if (origin) {
    let parsed: URL
    try {
      parsed = new URL(origin)
    } catch {
      throw new StudioHttpError(403, 'Invalid origin')
    }
    requireCondition(
      (parsed.protocol === 'http:' || parsed.protocol === 'https:') && trusted.has(parsed.hostname.toLowerCase()),
      403,
      'Invalid origin',
    )
  }
}

// Call after assertTrustedRequest. Keep editing the running example local to
// this machine and its trusted Tailscale host, including the browser origin.
export function canEditProgram(headers: Headers): boolean {
  const host = extractHostname(headers.get('host') ?? '')
  const local = (name: string) => ['localhost', '127.0.0.1', '[::1]'].includes(name) || name.endsWith('.ts.net')
  const origin = headers.get('origin')
  return local(host) && (!origin || local(new URL(origin).hostname))
}

export function jailedPath(target: string): string {
  const resolved = path.resolve(target)
  requireCondition(resolved === target && resolved.startsWith(ROOT + path.sep), 403, 'Forbidden path')
  const st = fs.lstatSync(target, { throwIfNoEntry: false })
  if (st) {
    requireCondition(!st.isSymbolicLink(), 403, 'Forbidden path')
    const real = fs.realpathSync(target)
    requireCondition(real === resolved, 403, 'Forbidden path')
  }
  return resolved
}

// Re-scan on every snapshot so the event stream also sees additions and renames.
function domainSources(): Set<string> {
  const sources = new Set<string>()
  function visit(rel: string) {
    if (EXCLUDED_PATHS.has(rel)) return
    const full = path.join(/* turbopackIgnore: true */ ROOT, rel)
    try {
      const stat = fs.lstatSync(full, { throwIfNoEntry: false })
      if (!stat || stat.isSymbolicLink()) return
      if (stat.isDirectory() && !isProgramPath(rel)) {
        for (const name of fs.readdirSync(jailedPath(full)).sort()) {
          if (!name.startsWith('.') && !name.includes('\\')) visit(rel + '/' + name)
        }
      } else if (stat.isFile() && stat.nlink === 1 && (isProgramPath(rel) || rel.endsWith('.lean')) && fs.realpathSync(full) === full) {
        sources.add(rel)
      }
    } catch (err) {
      // A directory can be renamed between the stat and the read.
      if ((err as NodeJS.ErrnoException).code !== 'ENOENT') throw err
    }
  }
  for (const domain of discoverDomains()) visit(domain)
  return sources
}

export function resolveSourcePath(relPath: unknown): string {
  requireCondition(typeof relPath === 'string' && !relPath.includes('\0'), 403, 'Forbidden path')
  if (relPath.startsWith('N/Studio/scratch/')) {
    requireCondition(SCRATCH_NAME.test(relPath.slice('N/Studio/scratch/'.length)))
    jailedPath(SCRATCH)
  } else {
    requireCondition(domainSources().has(relPath))
  }
  // Workspace files are live inputs, never deployment assets.
  const target = jailedPath(path.join(/* turbopackIgnore: true */ ROOT, relPath))
  if (fs.existsSync(target)) {
    const st = fs.lstatSync(target)
    requireCondition(st.isFile() && st.nlink === 1, 403, 'Forbidden path')
  }
  return target
}

export function listFiles(editProgram = false): FileEntry[] {
  const paths = [...domainSources()]
  if (fs.existsSync(SCRATCH)) {
    const scratchDir = jailedPath(SCRATCH)
    if (fs.lstatSync(scratchDir).isDirectory()) {
      const entries = fs.readdirSync(scratchDir).sort()
      for (const name of entries) {
        if (!SCRATCH_NAME.test(name)) continue
        const full = path.join(scratchDir, name)
        const st = fs.lstatSync(full)
        if (!st.isSymbolicLink() && st.isFile() && st.nlink === 1) {
          paths.push(`N/Studio/scratch/${name}`)
        }
      }
    }
  }
  return paths.map(p => ({
    path: p,
    name: path.basename(p),
    readonly: isProgramPath(p) && !editProgram,
    group: p.startsWith('N/Studio/') ? 'Scratch' : p.split('/')[0],
  }))
}

export function readStringField(body: Record<string, unknown>, key: string, fallback?: string): string {
  const value = key in body ? body[key] : fallback
  requireCondition(typeof value === 'string' && !value.includes('\0'), 400, `Invalid ${key}`)
  return value
}

// Serialized write mutex + bounded job semaphore
let writeChain: Promise<void> = Promise.resolve()

async function withWriteLock<T>(fn: () => Promise<T>): Promise<T> {
  const prev = writeChain
  let release!: () => void
  writeChain = new Promise<void>(resolve => { release = resolve })
  await prev
  try {
    return await fn()
  } finally {
    release()
  }
}

class Semaphore {
  private permits: number
  private queue: Array<() => void> = []
  constructor(permits: number) {
    this.permits = permits
  }
  async acquire(): Promise<void> {
    if (this.permits > 0) {
      this.permits--
      return
    }
    await new Promise<void>(resolve => this.queue.push(resolve))
  }
  release(): void {
    const next = this.queue.shift()
    if (next) next()
    else this.permits++
  }
}

const JOB_SEMAPHORE = new Semaphore(3)

export async function withJobSlot<T>(fn: () => Promise<T>): Promise<T> {
  await JOB_SEMAPHORE.acquire()
  try {
    return await fn()
  } finally {
    JOB_SEMAPHORE.release()
  }
}

export async function writeSourceFile(
  body: Record<string, unknown>,
  createNew: boolean,
  editProgram = false,
): Promise<{ ok: true; path: string; content: string; readonly: false }> {
  let relPath: string
  let content: string
  if (createNew) {
    let name = readStringField(body, 'name')
    if (!name.endsWith('.lean')) name += '.lean'
    requireCondition(SCRATCH_NAME.test(name), 400, 'Use a letter followed by letters, digits or underscores.')
    relPath = `N/Studio/scratch/${name}`
    content = readStringField(body, 'template', STARTER)
  } else {
    relPath = readStringField(body, 'path')
    content = readStringField(body, 'content')
  }

  return withWriteLock(async () => {
    if (isProgramPath(relPath)) {
      requireCondition(editProgram, 403, 'Editing this program requires local or Tailscale access.')
      requireCondition(typeof body.original === 'string', 400, 'Missing original source.')
    }
    const target = resolveSourcePath(relPath)
    if (path.dirname(target) === SCRATCH) {
      await fsp.mkdir(SCRATCH, { recursive: true })
      jailedPath(SCRATCH)
    }
    if (createNew) {
      try {
        await fsp.writeFile(target, content, { encoding: 'utf-8', flag: 'wx' })
      } catch (err) {
        if ((err as NodeJS.ErrnoException).code === 'EEXIST') {
          throw new StudioHttpError(409, 'File already exists')
        }
        throw err
      }
    } else {
      requireCondition(fs.existsSync(target) || path.dirname(target) === SCRATCH, 404, 'Missing source')
      if ('original' in body) {
        const current = await fsp.readFile(target, 'utf-8')
        if (current !== body.original) {
          throw new StudioHttpError(409, 'File changed on disk. Reload before saving.')
        }
      }
      const tmp = path.join(STUDIO, `.save-${randomUUID().replaceAll('-', '')}`)
      try {
        await fsp.writeFile(tmp, content, { encoding: 'utf-8', flag: 'wx' })
        await fsp.rename(tmp, target)
      } finally {
        await fsp.unlink(tmp).catch(() => {})
      }
    }
    return { ok: true, path: relPath, content, readonly: false }
  })
}

export interface CommandResult {
  returncode: number
  stdout: string
  stderr: string
}

export async function runCommand(
  cmd: string,
  args: readonly string[],
  options: { timeoutMs?: number; maxBytes?: number; input?: string; cwd?: string; env?: NodeJS.ProcessEnv } = {},
): Promise<CommandResult> {
  const timeoutMs = options.timeoutMs ?? 20_000
  return new Promise<CommandResult>(resolve => {
    let stdout = ''
    let stderr = ''
    let settled = false
    const finish = (returncode: number, extraStderr = '') => {
      if (settled) return
      settled = true
      clearTimeout(timer)
      resolve({ returncode, stdout, stderr: extraStderr ? (stderr ? `${stderr}\n${extraStderr}` : extraStderr) : stderr })
    }

    let timer: ReturnType<typeof setTimeout>
    let child: ChildProcessWithoutNullStreams
    try {
      child = spawn(cmd, [...args], {
        shell: false,
        cwd: options.cwd,
        env: options.env ?? process.env,
        stdio: ['pipe', 'pipe', 'pipe'],
      })
    } catch (err) {
      finish(127, String(err))
      return
    }

    timer = setTimeout(() => {
      try { child.kill('SIGKILL') } catch {}
      finish(124, `Timed out after ${Math.round(timeoutMs / 1000)} seconds`)
    }, timeoutMs)

    child.stdout.setEncoding('utf-8')
    child.stderr.setEncoding('utf-8')
    let bytes = 0
    function collect(chunk: string, stream: 'stdout' | 'stderr') {
      if (settled) return
      bytes += Buffer.byteLength(chunk)
      if (options.maxBytes && bytes > options.maxBytes) {
        child.kill('SIGKILL')
        finish(125, 'Output exceeded size limit')
      } else if (stream === 'stdout') stdout += chunk
      else stderr += chunk
    }
    child.stdout.on('data', (chunk: string) => collect(chunk, 'stdout'))
    child.stderr.on('data', (chunk: string) => collect(chunk, 'stderr'))
    // A timed-out process may close its pipe while source is still being sent.
    child.stdin.on('error', () => finish(127, 'Tool input unavailable'))
    child.on('error', err => finish(127, err.message))
    child.on('close', code => finish(code ?? 1))

    if (options.input !== undefined) {
      child.stdin.write(options.input, 'utf-8')
    }
    child.stdin.end()
  })
}

function cleanMessages(proc: CommandResult): string {
  const output = [proc.stdout, proc.stderr].filter(Boolean).join('\n').trim()
  return output.replace(/\/workspace\/N\/N\/Studio\/\.studio-scratch\/[a-f0-9]{32}\//g, '')
}

function makeDiagnostic(
  message: string,
  line = 1,
  col = 0,
  severity: Diagnostic['severity'] = 'error',
): Diagnostic {
  return { line, col, severity, message: message.trim() }
}

function parseDiagnostics(output: string): Diagnostic[] {
  const items: Diagnostic[] = []
  for (const line of output.split(/\r?\n/)) {
    if (line.startsWith('n-lint:')) continue
    const m = line.match(/^StudioScratch\.lean:(?:(\d+):(\d+):)?\s*(?:(error|warning|info)(?:\([^)]*\))?:\s*)?(.*)/)
    if (m) {
      const [, row, col, level, msg] = m
      items.push(
        makeDiagnostic(
          msg,
          row ? Number.parseInt(row, 10) : 1,
          col ? Number.parseInt(col, 10) : 0,
          (level as Diagnostic['severity']) || 'error',
        ),
      )
    } else if (items.length > 0) {
      items[items.length - 1].message += '\n' + line
    }
  }
  return items.length > 0 ? items : [makeDiagnostic(output || 'Tool failed without diagnostics')]
}

function headerStart(code: string): number {
  let pos = 0
  let depth = 0
  while (pos < code.length) {
    if (code.startsWith('/-', pos)) {
      depth++
      pos += 2
    } else if (depth > 0 && code.startsWith('-/', pos)) {
      depth--
      pos += 2
    } else if (depth > 0 || /\s/.test(code[pos]) || code[pos] === '\ufeff') {
      pos++
    } else if (code.startsWith('--', pos)) {
      const nl = code.indexOf('\n', pos)
      if (nl < 0) return code.length
      pos = nl + 1
    } else {
      break
    }
  }
  return pos
}

export async function getHealth(): Promise<HealthResponse> {
  const proc = await runCommand('docker', [...DOCKER_ENV_ARGS, 'lean', '--version'], { timeoutMs: 5000 })
  return {
    ok: proc.returncode === 0,
    container: 'n-dev',
    leanToolchain: proc.stdout.trim(),
  }
}

export async function runPipeline(code: string, executeNative: boolean): Promise<VerifyResult> {
  const started = performance.now()
  const token = randomUUID().replaceAll('-', '')
  requireCondition(/^[a-f0-9]{32}$/.test(token), 500, 'Invalid scratch token')
  await fsp.mkdir(TEMP, { recursive: true })
  const tempRoot = jailedPath(TEMP)
  const work = path.join(tempRoot, token)
  // Studio is bind-mounted in n-dev. Keep Lean and native build outputs in one job directory.
  const rel = `/workspace/N/N/Studio/.studio-scratch/${token}`
  await fsp.mkdir(work)
  try {
    const stem = `${rel}/StudioScratch`
    const submit = (text: string) => fsp.writeFile(path.join(work, 'StudioScratch.lean'), text, 'utf-8')
    await submit(code)
    const prefix = `LEAN_PATH="${rel}:\${LEAN_PATH:-}" exec `
    const result = await verifyCode(code, submit, stem, prefix)
    result.elapsedMs = Math.round(performance.now() - started)

    if (executeNative) {
      result.runOk = false
      result.rawStdout = ''
      result.stdout = ''
      result.stderr = ''
      result.exitCode = null
      result.cCode = ''
      result.compileError = ''
      if (result.ok) {
        await executeC11(result, work, rel, prefix)
      }
      result.runElapsedMs = Math.round(performance.now() - started)
    }
    return result
  } finally {
    await fsp.rm(work, { recursive: true, force: true })
  }
}

async function verifyCode(
  code: string,
  submit: (text: string) => Promise<void>,
  stem: string,
  prefix: string,
): Promise<VerifyResult> {
  const result: VerifyResult = {
    ok: false,
    lintOk: false,
    lintErrors: [],
    leanOk: false,
    diagnostics: [],
    auditOk: false,
    auditSummary: '',
    axiomsUsed: null,
    declarationsAudited: null,
    elapsedMs: 0,
  }

  const start = headerStart(code)
  const source = code.slice(start)
  const clientModule = /^module\b/.test(source)
  if (clientModule) {
    const rewritten = source.replace(
      /^(module\s+prelude\s+)(?:public\s+)?import\s+N\b/,
      (_, p1: string) => p1.replace('module', '      ') + 'import N',
    )
    if (rewritten === source) {
      result.diagnostics = [makeDiagnostic('Expected import N')]
      result.lintErrors = [result.diagnostics[0].message]
      return result
    }
    await submit(code.slice(0, start) + rewritten)
  }
  const lint = await runCommand('docker', [...DOCKER_ENV_ARGS, '.lake/build/bin/nLint', `${stem}.lean`])
  const lintOut = cleanMessages(lint)
  if (lint.returncode !== 0) {
    result.diagnostics = parseDiagnostics(lintOut)
    result.lintErrors = result.diagnostics.map(d => d.message)
    return result
  }
  const lintWarnings = lintOut.includes('warning:')
    ? parseDiagnostics(lintOut).filter(d => d.severity === 'warning')
    : []
  if (clientModule) await submit(code)
  result.lintOk = true

  const check = await runCommand('docker', [
    ...DOCKER_ENV_ARGS, 'lean', ...LEAN_FLAGS, `--root=${path.posix.dirname(stem)}`, '-o', `${stem}.olean`, `${stem}.lean`,
  ])
  if (check.returncode !== 0) {
    result.diagnostics = parseDiagnostics(cleanMessages(check))
    return result
  }
  result.leanOk = true

  const audit = await runCommand('docker', [
    ...DOCKER_ENV_ARGS, 'sh', '-c',
    `${prefix}axiom-audit --root StudioScratch --modules StudioScratch --allow=`,
  ])
  const summary = cleanMessages(audit)
  result.auditSummary = summary
  const countMatch = summary.match(/audited (\d+) declaration/)
  if (countMatch) {
    result.declarationsAudited = Number.parseInt(countMatch[1], 10)
  }
  if (audit.returncode === 0 && countMatch && Number.parseInt(countMatch[1], 10) > 0 && summary.includes('allowlist []')) {
    result.ok = true
    result.auditOk = true
    result.axiomsUsed = 0
    if (lintWarnings.length > 0) result.diagnostics = lintWarnings
  } else {
    const violations = [...summary.matchAll(/→ \[([^\]]+)\]/g)]
    if (violations.length > 0) {
      const axioms = new Set<string>()
      for (const v of violations) {
        for (const a of v[1].split(',')) {
          const trimmed = a.trim()
          if (trimmed) axioms.add(trimmed)
        }
      }
      result.axiomsUsed = axioms.size
    }
    result.diagnostics = [makeDiagnostic(summary || 'Audit failed')]
  }
  return result
}

async function executeC11(
  result: VerifyResult,
  work: string,
  rel: string,
  prefix: string,
): Promise<void> {
  const emit = await runCommand('docker', [
    ...DOCKER_ENV_ARGS, 'sh', '-c',
    `${prefix}.lake/build/bin/nCompile StudioScratch --out ${rel}/out.c`,
  ])
  if (emit.returncode !== 0) {
    result.compileError = cleanMessages(emit)
    return
  }
  const cFile = path.join(work, 'out.c')
  result.cCode = await fsp.readFile(jailedPath(cFile), 'utf-8')

  const build = await runCommand(
    '/usr/bin/clang',
    ['-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-o', 'out.bin', 'out.c'],
    { timeoutMs: 10_000, cwd: work, env: { ...process.env, TMPDIR: work } },
  )
  if (build.returncode !== 0) {
    result.compileError = cleanMessages(build)
    return
  }

  const binPath = jailedPath(path.join(work, 'out.bin'))
  const proc = await runCommand(binPath, [], { timeoutMs: 2000, cwd: work, env: { NODE_ENV: 'production' } })
  let stdout = proc.stdout
  if (stdout && !stdout.endsWith('\n')) stdout += '\n'
  result.runOk = proc.returncode === 0
  result.rawStdout = proc.stdout
  result.stdout = stdout
  result.stderr = proc.stderr
  result.exitCode = proc.returncode
}

export async function parseJsonBody(req: Request): Promise<Record<string, unknown>> {
  const ct = (req.headers.get('content-type') ?? '').split(';')[0].trim().toLowerCase()
  requireCondition(ct === 'application/json', 415, 'Send JSON')
  const raw = await req.text()
  requireCondition(raw.length > 0 && raw.length <= 1_048_576, 413, 'Invalid request size')
  let parsed: unknown
  try {
    parsed = JSON.parse(raw)
  } catch {
    throw new StudioHttpError(400, 'Invalid JSON')
  }
  requireCondition(parsed !== null && typeof parsed === 'object' && !Array.isArray(parsed), 400, 'Expected an object')
  return parsed as Record<string, unknown>
}

export function errorResponse(err: unknown): Response {
  if (err instanceof StudioHttpError) {
    return Response.json({ error: err.message }, { status: err.status, headers: { 'Cache-Control': 'no-store' } })
  }
  const code = (err as NodeJS.ErrnoException)?.code
  if (code === 'ENOENT') {
    return Response.json({ error: 'File not found' }, { status: 404, headers: { 'Cache-Control': 'no-store' } })
  }
  if (code === 'EEXIST') {
    return Response.json({ error: 'File already exists' }, { status: 409, headers: { 'Cache-Control': 'no-store' } })
  }
  return Response.json({ error: 'Local file or tool unavailable' }, { status: 500, headers: { 'Cache-Control': 'no-store' } })
}

// Walk dependencies first. Every module sees the axis and state declarations
// of its imports, even when a shared dependency was visited on another branch.
export function importedAxes(code: string, remaining = domainSources()): AxisIndex {
  let axes: AxisIndex = {}
  function visit(source: string) {
    for (const name of sourceImports(source)) {
      const rel = name.replaceAll('.', '/') + '.lean'
      if (!remaining.delete(rel)) continue
      const imported = fs.readFileSync(jailedPath(path.join(/* turbopackIgnore: true */ ROOT, rel)), 'utf8')
      visit(imported)
      axes = indexSource(imported, axes)
    }
  }
  visit(code)
  return axes
}
