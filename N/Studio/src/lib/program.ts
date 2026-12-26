import { axisLabel, colorForDirection, directionForColor, straightFrame, type Vec3, type Spin } from './ring-clock.ts'

/** Source lines in n --run --json are one-based. */
export type Row = { line: number; name: string; symbol: string }
export type Cycle = { definition: Row; fields: Row[]; dynamics: Row; cycle: Row[] }
type Collision = { tick: number; position: Vec3 }
export type SceneEvent = Collision & {
  members: string[]
  mix: Vec3
  phases: { offset: Vec3; members: string[]; directions: Vec3[] }[][]
}
export type Scene = {
  mask?: { rows: Row[]; warnings: string[] }
  particles: (Row & { display?: string; axisSymbol?: string; position: Vec3; direction: Vec3 })[]
  collision: Collision | null
  events: SceneEvent[]
  closure: { start: number; period: number; translation: Vec3 } | null
  interaction: (Row & { meetingLine: number; members: string[]; position: Vec3; cycle?: number }) | null
}
export type Examples = {
  examples: Scene[]
  axes: { name: string; symbol: string; direction: Vec3; display: string }[]
  mask?: Scene['mask']
  warnings: string[]
}
export type Playback = (Cycle | Scene | Examples | { error: string }) & { warnings?: string[] }
export type Ball = { group?: string; symbol: string; position: Vec3; direction?: Vec3; color: string; members?: string[]; name?: string }

/** Separate the three meetings that share the same result, even across masks. */
export function interactionKey({ name, members }: NonNullable<Scene['interaction']>) {
  return name === 'Zero' ? name + ':' + members.toSorted().join('+') : name
}

export type SourceLine = { text: string; symbol?: string; field?: string }
export type Program = {
  name: string
  symbol: string
  direction: Vec3
  spin?: Spin
  phases: Row[]
}

type Result = { lines: SourceLine[] } & (
  | { program: Program; scene?: never; collection?: never; error?: never }
  | { program?: never; scene: Scene; collection?: never; error?: never }
  | { program?: never; scene?: never; collection: Examples; error?: never }
  | { program?: never; scene?: never; collection?: never; error: string }
)

const spins = new Map<string, Spin>([
  ['Clockwise', 'clockwise'], ['Staticwise', 'staticwise'], ['CounterClockwise', 'counter-clockwise'],
])

/** Map the CLI's color to a signed direction and annotate the original source. */
export function presentProgram(source: string | null, playback: Playback): Result {
  const lines: SourceLine[] = source?.split(/\r?\n/).map(text => ({ text })) ?? []
  if ('error' in playback) return { lines, error: playback.error }
  if ('examples' in playback) {
    for (const { interaction } of playback.examples) {
      if (interaction) lines[interaction.line - 1].symbol = interaction.symbol
    }
    return { lines, collection: playback }
  }
  if ('particles' in playback) {
    for (const row of playback.particles) lines[row.line - 1].symbol = row.display ?? row.symbol
    if (playback.mask) {
      for (const row of playback.mask.rows) lines[row.line - 1].symbol = row.symbol
    }
    const header = playback.interaction
    if (header) lines[header.line - 1].symbol = header.symbol
    return { lines, scene: playback }
  }

  const { definition, dynamics, fields, cycle } = playback
  for (const row of [definition, dynamics, ...cycle]) lines[row.line - 1].symbol = row.symbol
  const values = new Map<string, string>()
  for (const field of fields) {
    lines[field.line - 1].field = field.name
    if (!['color', 'position', 'chirality'].includes(field.name)) {
      return { lines, error: `Line ${field.line} — Unsupported field “${field.name}”.` }
    }
    values.set(field.name, field.symbol)
  }

  const direction = directionForColor(values.get('color') ?? '')
  if (!direction) return { lines, error: 'Choose Red, Cyan, Green, Magenta, Blue or Yellow.' }
  if (values.get('position') !== 'Origin') return { lines, error: 'Studio requires “position as Origin”.' }
  const spin = spins.get(values.get('chirality') ?? '')
  if (values.has('chirality') && !spin) return { lines, error: 'Choose Clockwise, Staticwise or CounterClockwise for chirality.' }
  return { lines, program: { name: definition.name, symbol: definition.symbol, direction, spin, phases: cycle } }
}

export function runAt(program: Program, tick: number) {
  const { direction, phases } = program
  const frame = straightFrame(tick, direction)
  const index = tick % phases.length
  return { ...frame, phase: phases[index], index }
}

/** Keep particle identity and axis identity stable, including when every label is ?. */
export function notationFor(scene: Scene, imported?: Examples['axes']) {
  const particles = new Map<string, string>()
  const axes = new Map<string, string>()
  for (const p of imported ?? scene.particles) {
    // A symbol-only declaration has no long name. Its source line still identifies it uniquely.
    const row = 'line' in p ? scene.mask?.rows.find(r => r.line === p.line) : undefined
    const label = row?.symbol ?? p.display
    if (label !== undefined) {
      particles.set(p.symbol, label)
      axes.set(axisLabel(p.direction), 'line' in p ? p.axisSymbol ?? label : label)
    }
  }
  return { particles, axes }
}

// Signed components are physical steps. A display color never feeds back into motion.
export function mixColor(total: Vec3): string {
  const [x, y, z] = total
  if (x === y && y === z) return x > 0 ? '#ffffff' : x < 0 ? '#000000' : '#808080'
  const colors = total.flatMap((value, i) => {
    if (!value) return []
    const axis: Vec3 = [0, 0, 0]
    axis[i] = Math.sign(value)
    return [colorForDirection(axis).hex]
  })
  if (colors.length === 1) return colors[0]
  if (colors.length === 2) {
    // Two primaries or two complements give an existing palette color.
    const sign = Math.sign(x || y)
    if (total.every(v => !v || Math.sign(v) === sign)) {
      const missing: Vec3 = [0, 0, 0]
      missing[total.indexOf(0)] = -sign
      return colorForDirection(missing).hex
    }
    // Mixed signs give the six intermediate hues. The unused RGB channel
    // is halfway on for display, while the physical step stays integral.
    return '#' + total.map(v => v > 0 ? 'ff' : v < 0 ? '00' : '80').join('')
  }
  return '#' + [1, 3, 5].map(i => {
    const sum = colors.reduce((n, color) => n + parseInt(color.slice(i, i + 2), 16), 0)
    return Math.round(sum / colors.length).toString(16).padStart(2, '0')
  }).join('')
}

export function stopTick(scene: Scene): number {
  return scene.events.find(event => !event.phases.length)?.tick ?? Infinity
}

/** Fit a complete encounter, including the first reunion, at one camera scale. */
export function firstCycleReach({ examples }: Examples): number {
  let reach = 0
  for (const { particles, events } of examples) {
    for (const p of particles) reach = Math.max(reach, Math.hypot(...p.position))
    for (const { position, phases, mix } of events) {
      for (const site of phases.flat()) {
        reach = Math.max(reach, Math.hypot(...advance(position, site.offset, 1)))
      }
      reach = Math.max(reach, Math.hypot(...advance(position, mix, 1)))
    }
  }
  return reach
}

function advance(point: Vec3, step: Vec3, count: number): Vec3 {
  return point.map((v, i) => v + count * step[i]) as Vec3
}

// Dislodgement changes the site. The primitive's symbol, axis and color travel together.
function primitiveBall({ symbol, direction }: Scene['particles'][number], position: Vec3): Ball {
  return { symbol, direction, position, color: colorForDirection(direction).hex }
}

/** Translate the CLI's finite phases. Only an unresolved contact stops time. */
export function sceneAt(scene: Scene, tick: number): Ball[] {
  if (!Number.isSafeInteger(tick) || tick < 0) throw new RangeError('Expected a nonnegative integer tick')
  const time = Math.min(tick, stopTick(scene))
  const { interaction } = scene
  const balls = new Map<string, Ball>()
  const events = scene.events.filter(e => e.tick <= time)
  const bound = new Set(events.filter(e => e.phases.length).flatMap(e => e.members))
  for (const p of scene.particles) {
    if (bound.has(p.symbol)) continue
    const point = advance(p.position, p.direction, time)
    balls.set(point.join(','), primitiveBall(p, point))
  }
  for (const event of events) {
    const { members, mix, phases } = event
    const elapsed = time - event.tick
    const period = phases.length || 1
    const base = advance(event.position, mix, Math.floor(elapsed / period))
    const phase = phases[elapsed % period]
    if (elapsed % period === 0) {
      const named = interaction && members.length === interaction.members.length &&
        members.every(m => interaction.members.includes(m))
      // The first site can contain a single new result instead of the incoming pair.
      const occupants = phase?.[0].members ?? members
      const symbol = named ? interaction.symbol : occupants.join(' ')
      const ball: Ball = { symbol, position: base, color: mixColor(mix) }
      if (occupants.length > 1) ball.members = occupants
      if (named) ball.name = interaction.name
      balls.set(base.join(','), ball)
      continue
    }
    for (const site of phase) {
      const position = advance(base, site.offset, 1)
      if (site.members.length === 1) {
        const p = scene.particles.find(p => p.symbol === site.members[0])!
        balls.set(position.join(','), primitiveBall(p, position))
        continue
      }
      const total = site.directions.reduce<Vec3>((sum, step) => advance(sum, step, 1), [0, 0, 0])
      const symbol = site.members.join(' ')
      balls.set(position.join(','), { symbol, position, color: mixColor(total), members: site.members })
    }
  }
  return [...balls.values()]
}
