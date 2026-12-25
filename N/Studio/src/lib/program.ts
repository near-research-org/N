import { colorForDirection, frameAt, rimDirections, RINGS, type Ring, type Spin } from './ring-clock.ts'

export type SourceLine = { text: string; symbol?: string; field?: string }
type Phase = SourceLine & { name: string; symbol: string }
export type Program = {
  name: string
  symbol: string
  ring: Ring
  spin: Spin
  phases: Phase[]
}

type Result = { lines: SourceLine[] } & (
  | { program: Program; error?: never }
  | { program?: never; error: string }
)

// The viewer has one oriented XZ plane. A color selects a starting point
// within it, never a new plane.
const plane = rimDirections(RINGS[0])
const spins = new Map<string, Spin>([
  ['Clockwise', 'clockwise'], ['Staticwise', 'staticwise'], ['CounterClockwise', 'counter-clockwise'],
])
const row = /^(define|dynamize|with)\s+([\p{L}_][\p{L}\p{N}_']*)\s+as\s+([\p{L}_][\p{L}\p{N}_']*)$/u

/** Browser interpreter for one definition and its ordered phase table. */
export function readProgram(source: string | null): Result {
  const lines: SourceLine[] = source?.split(/\r?\n/).map(text => ({ text })) ?? []
  if (source === null) return { lines, error: 'Source unavailable.' }
  const fields = new Map<string, string>()
  const phases: Phase[] = []
  let subject: { name: string; symbol: string } | undefined
  let block: 'import' | 'define' | 'fields' | 'phases' = 'import'
  let indent = 0
  for (const [i, line] of lines.entries()) {
    const code = line.text.split('--', 1)[0].trim()
    if (!code) continue
    const fail = (message: string): Result => ({ lines, error: `Line ${i + 1} — ${message}` })
    if (block === 'import') {
      if (!/^import\s+N$/.test(code)) return fail('Expected “import N”.')
      block = 'define'
      continue
    }
    const match = row.exec(code)
    if (!match) return fail('Expected a name and alias separated by “as”.')
    const [, keyword, name, symbol] = match
    const column = line.text.search(/\S/)
    if (keyword === 'define') {
      if (block !== 'define') return fail('Studio runs one definition at a time.')
      if (name === symbol) return fail('Choose a distinct alias for the definition.')
      subject = { name, symbol }
      block = 'fields'
      indent = column
      line.symbol = symbol
    } else if (keyword === 'dynamize') {
      if (!subject || block !== 'fields') return fail('Expected a definition before the phase list.')
      if (name !== subject.name || symbol !== subject.symbol) {
        return fail(`Expected “dynamize ${subject.name} as ${subject.symbol}”.`)
      }
      block = 'phases'
      indent = column
      line.symbol = symbol
    } else if (block === 'define' || column <= indent) {
      return fail('Indent each “with” row under its declaration.')
    } else if (block === 'fields') {
      if (fields.has(name)) return fail(`Duplicate field “${name}”.`)
      if (!['color', 'position', 'chirality'].includes(name)) return fail(`Unsupported field “${name}”.`)
      fields.set(name, symbol)
      line.field = name
    } else {
      if (phases.some(p => (p.name === name) !== (p.symbol === symbol))) {
        return fail('A phase name and its alias must always occur together.')
      }
      phases.push(Object.assign(line, { name, symbol }))
    }
  }

  if (!subject || !phases.length) return { lines, error: 'A definition and at least one phase are required.' }
  const color = fields.get('color')
  const start = plane.findIndex(direction => colorForDirection(direction).name === color)
  if (start < 0) return { lines, error: 'Choose Red, Blue, Cyan or Yellow in the XZ plane.' }
  if (fields.get('position') !== 'Origin') return { lines, error: 'Studio requires “position as Origin”.' }
  const spin = spins.get(fields.get('chirality') ?? '')
  if (!spin) return { lines, error: 'Choose Clockwise, Staticwise or CounterClockwise for chirality.' }
  const ring = { start: plane[start], quarter: plane[(start + 1) % plane.length] }
  return { lines, program: { ...subject, ring, spin, phases } }
}

export function runAt(program: Program, tick: number) {
  const { ring, spin, phases } = program
  const frame = frameAt(tick, spin, ring)
  // Like Orbit.atTick, index by time even if two rows have the same alias.
  const index = tick % phases.length
  return { ...frame, phase: phases[index], index }
}
