import path from 'node:path'
import { COMPOSITES, isCompositePath, KERNEL, PROGRAMS, type Notation, type ProgramPath } from './paths.ts'
import { ROOT, resolveSourcePath, runCommand, StudioHttpError, withJobSlot } from './studio-server.ts'
import { interactionKey, type Cycle, type Examples, type Playback, type Row, type Scene } from './program.ts'
import type { FormatResponse, VerifyResult } from './types.ts'

export const nBinary = path.join(/* turbopackIgnore: true */ ROOT, 'Flake/Lean/.lake/build/bin/n')
const commands = {
  playback: ['--run', '--json', '-'],
  run: ['--run', '-'],
  format: ['--format', '-'],
  verify: ['--verify', '-'],
  lint: ['--lint', '-'],
}

// Choose every dependency from Studio's allowlist, even for unsaved imports.
function dependencies(file: ProgramPath): string[] {
  if (file === KERNEL) return []
  const notation = (Object.keys(COMPOSITES) as Notation[]).find(key => COMPOSITES[key] === file)
  if (!notation) return ['--base', resolveSourcePath(KERNEL)]
  const primitives = ['--import', resolveSourcePath(KERNEL)]
  if (notation === 'Primitives') return primitives
  return ['--base', resolveSourcePath(COMPOSITES.Primitives), ...primitives,
    '--labels', resolveSourcePath(PROGRAMS[notation])]
}

async function invoke(command: keyof typeof commands, source: string, file: ProgramPath = KERNEL) {
  const args = [...dependencies(file), ...commands[command]]
  const result = await withJobSlot(() =>
    runCommand(nBinary, args, { input: source, timeoutMs: 5000, maxBytes: 8 * 1024 * 1024 }))
  if (result.returncode === 124) throw new StudioHttpError(504, 'N CLI timed out.')
  if (result.returncode === 125) throw new StudioHttpError(502, 'N CLI output is too large.')
  if (result.returncode !== 0 && result.returncode !== 1) {
    throw new StudioHttpError(503, 'N CLI unavailable. Build n in Flake/Lean.')
  }
  return result
}

const vector = (v: number[]) => Array.isArray(v) && v.length === 3 && v.every(Number.isSafeInteger)
const step = (v: number[]) => vector(v) && Math.hypot(...v) === 1
const zero = (v: number[]) => vector(v) && v.every(n => n === 0)
const messages = (list: string[]) => Array.isArray(list) && list.every(w => typeof w === 'string')

function validMask(mask: NonNullable<Scene['mask']>, entries: Row[], row: (r: Row) => boolean) {
  const { rows, warnings } = mask
  return Array.isArray(rows) && rows.length === entries.length && rows.every(row) &&
    entries.every(p => rows.some(r => r.name === p.name && r.line === p.line)) && messages(warnings)
}

function validScene(scene: Scene, row: (r: Row) => boolean, line: (n: number) => boolean) {
  const tick = (n: number) => Number.isSafeInteger(n) && n >= 0
  const { particles, collision, events, closure, interaction } = scene
  if (!Array.isArray(particles) || !particles.length || !particles.every(p =>
    row(p) && p.symbol.length && vector(p.position) && step(p.direction) &&
    (p.axisSymbol === undefined || typeof p.axisSymbol === 'string' && p.axisSymbol.length))) return false
  const symbols = new Set(particles.map(p => p.symbol))
  if (symbols.size !== particles.length || !Array.isArray(events)) return false
  if (scene.mask && !validMask(scene.mask, particles, row)) return false
  const group = (members: string[]) => Array.isArray(members) && members.length >= 2 &&
    new Set(members).size === members.length && members.every(s => symbols.has(s))
  if (interaction !== null && (!row(interaction) || !interaction.symbol || !line(interaction.meetingLine) ||
    !group(interaction.members) || !vector(interaction.position))) return false
  if (closure !== null && (!closure || !tick(closure.start) || !tick(closure.period) ||
    !closure.period || !tick(closure.start + closure.period) || !vector(closure.translation))) return false
  if (interaction?.cycle !== undefined && interaction.cycle !== closure?.period) return false

  // A bound member may occur at several sites, including simultaneous terminal conflicts.
  const bound = new Set<string>()
  let last = -1
  let unresolved = false
  for (const event of events) {
    if (!event || !tick(event.tick) || event.tick < last || !vector(event.position) || !vector(event.mix)) return false
    if (unresolved && event.tick !== last) return false
    last = event.tick
    const { members, phases } = event
    if (!group(members) || !Array.isArray(phases)) return false
    if (!phases.length) {
      unresolved = true
      continue
    }
    if (members.some(s => bound.has(s))) return false
    for (const symbol of members) bound.add(symbol)
    if (phases.length === 1) {
      const [phase] = phases
      if (members.length !== 2 || !zero(event.mix) || !Array.isArray(phase) || phase.length !== 1) return false
      const [site] = phase
      if (!site || !zero(site.offset) || !Array.isArray(site.members) || site.members.length !== 1 ||
        site.members[0] !== '0' || !Array.isArray(site.directions) || site.directions.length !== 1 ||
        !zero(site.directions[0])) return false
      continue
    }
    if (phases.length !== members.length || phases.length > 6) return false
    for (const phase of phases) {
      if (!Array.isArray(phase) || !phase.length || !phase.every(site =>
        site && vector(site.offset) && Array.isArray(site.members) && site.members.length &&
        site.members.every(symbol => members.includes(symbol)) && Array.isArray(site.directions) &&
        site.directions.length && site.directions.every(step))) return false
    }
    const first = phases[0][0]
    if (phases[0].length !== 1 || first.offset.some(v => v !== 0) ||
      !members.every(s => first.members.includes(s)) || first.directions.length !== phases.length ||
      new Set(first.directions.map(String)).size !== phases.length) return false
  }
  if (unresolved && closure) return false
  if (!events.length) return collision === null
  return !!collision && collision.tick === events[0].tick && vector(collision.position) &&
    collision.position.every((v, i) => v === events[0].position[i])
}

function validExamples(data: Examples, row: (r: Row) => boolean, line: (n: number) => boolean) {
  const { axes, examples, mask, warnings } = data
  if (!messages(warnings) || !Array.isArray(axes) || !axes.length || !axes.every(a =>
    a && typeof a.name === 'string' && typeof a.symbol === 'string' &&
    typeof a.display === 'string' && step(a.direction))) return false
  if (!Array.isArray(examples) || !examples.length) return false
  const claims: NonNullable<Scene['interaction']>[] = []
  for (const scene of examples) {
    if (!scene || scene.mask || !scene.interaction || !validScene(scene, row, line) || !scene.events.length) return false
    if (scene.interaction.name === 'Zero' && scene.events[0].phases.length !== 1) return false
    if (!scene.particles.every(p => axes.some(a => a.name === p.name && a.symbol === p.symbol &&
        a.display === p.display && a.direction.every((v, i) => v === p.direction[i])))) return false
    claims.push(scene.interaction)
  }
  return new Set(claims.map(interactionKey)).size === claims.length && (!mask || validMask(mask, claims, row))
}

function decodePlayback(source: string, value: unknown): Cycle | Scene | Examples {
  const count = source.split('\n').length
  const line = (n: number) => Number.isInteger(n) && n > 0 && n <= count
  const row = (r: Row) => r && line(r.line) &&
    typeof r.name === 'string' && typeof r.symbol === 'string'
  const invalid = new StudioHttpError(502, 'N returned an invalid playback response.')
  const result = value as Cycle | Scene | Examples
  if (!result || typeof result !== 'object') throw invalid
  if ('examples' in result) {
    if (!validExamples(result, row, line)) throw invalid
    return result
  }
  if ('particles' in result) {
    if (!validScene(result, row, line)) throw invalid
    return result
  }
  if (!row(result?.definition) || !row(result.dynamics) ||
      !Array.isArray(result.fields) || !result.fields.every(row) ||
      !Array.isArray(result.cycle) || !result.cycle.length || !result.cycle.every(row)) throw invalid
  return result
}

/** The LSP and CLI emit the same checked model. */
export async function readPlayback(source: string, file: ProgramPath, value: unknown): Promise<Playback> {
  const data = decodePlayback(source, value)
  if (isCompositePath(file) !== ('examples' in data)) {
    return { error: 'Composites must describe imported meetings.' }
  }
  if (file !== KERNEL && file !== COMPOSITES.Primitives && !('mask' in data && data.mask)) {
    return { error: 'Missing display symbols for ' + file }
  }
  if ('examples' in data) return data
  if ('particles' in data && data.mask) return { ...data, warnings: data.mask.warnings }
  if (!source.includes('?')) return data
  return { ...data, warnings: await symbolWarnings(source) }
}

async function playback(source: string, file: ProgramPath): Promise<Playback> {
  const result = await invoke('playback', source, file)
  if (result.returncode) return { error: result.stderr.trim() || 'N could not run this program.' }
  return readPlayback(source, file, JSON.parse(result.stdout))
}

async function symbolWarnings(source: string) {
  const result = await invoke('lint', source)
  return result.stderr.split(/\r?\n/).filter(s => s.includes('warning:'))
}

export async function loadPlayback(source: string | null, file: ProgramPath = KERNEL): Promise<Playback> {
  if (source === null) return { error: 'Source unavailable.' }
  try {
    return await playback(source, file)
  } catch (e) {
    return { error: e instanceof StudioHttpError ? e.message : 'N CLI unavailable.' }
  }
}

export async function formatN(code: string): Promise<FormatResponse> {
  const result = await invoke('format', code)
  return result.returncode === 0
    ? { ok: true, code: result.stdout }
    : { ok: false, code, error: result.stderr.trim() }
}

/** The older Studio API has separate Lean and audit checks. Neither runs on .n input. */
export async function checkN(code: string, run: boolean, file: ProgramPath = KERNEL): Promise<VerifyResult> {
  const start = performance.now()
  let message = ''
  let stdout = ''
  if (run || file !== KERNEL) {
    const snapshot = await playback(code, file)
    if ('error' in snapshot) message = snapshot.error
    else if (run && ('particles' in snapshot || 'examples' in snapshot)) {
      const result = await invoke('run', code, file)
      if (result.returncode) message = result.stderr.trim() || 'N could not run this scene.'
      else stdout = result.stdout
    } else if (run && 'cycle' in snapshot) stdout = snapshot.cycle.map(row => row.symbol + '\n').join('')
  } else {
    const result = await invoke('verify', code, file)
    if (result.returncode) message = result.stderr.trim() || 'N could not check this program.'
  }
  const lint = message ? undefined : await invoke('lint', code)
  const warnings = lint?.stderr.trim().split(/\r?\n/).filter(Boolean) ?? []
  const elapsedMs = Math.round(performance.now() - start)
  const ok = !message
  const line = Number(message.match(/^Line (\d+)/)?.[1] ?? 1)
  return {
    ok, elapsedMs, diagnostics: ok ? warnings.map(message => ({
      severity: 'warning' as const, message, line: Number(message.match(/^Line (\d+)/)?.[1] ?? 1), col: 0,
    })) : [{ severity: 'error', line, col: 0, message }],
    lintOk: lint?.returncode === 0, lintErrors: lint?.returncode ? warnings : [],
    leanOk: false, auditOk: false, auditSummary: 'No Lean or axiom audit for N source',
    axiomsUsed: null, declarationsAudited: null,
    ...(run && { runOk: ok, rawStdout: stdout, stdout, stderr: message, exitCode: ok ? 0 : 1, runElapsedMs: elapsedMs }),
  }
}
