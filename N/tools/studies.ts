import { readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { randomUUID } from 'node:crypto'
import { type Graph, type Point, type PointEntry, graph, connections } from './graph.ts'
import { gallery } from './constructions.ts'
import { type Tree, act, evolve, format } from './runtime.ts'
import { type Reading, observe } from './observations.ts'
import { rayEvent, planckSeconds } from './transport.ts'
import { type PhotonScene, photonScene } from './photon.ts'

export { planckSeconds, planckMetres } from './transport.ts'

export interface StudySpec {
  root: string
  on?: string
  after?: boolean
  steps?: number
  title?: string
  selection?: string
  note?: string
  result?: string
}

export interface Workspace {
  points: PointEntry[]
  selected?: StudySpec
}

export interface StudyFrame extends Reading {
  time: number
  timeUnit: 'Planck time'
  seconds: number
  nodes: number
  depth: number
  ray?: ReturnType<typeof rayEvent>
}

export type StudyScene = ReturnType<typeof scene> & { id: string, kind?: never }

export function* trace(g: Graph, { root, on, after = false, steps = 8 }: StudySpec,
    sample?: (state: Tree, time: number) => void): Generator<StudyFrame & { tree: Tree }> {
  if (!Number.isSafeInteger(steps) || steps < 0) throw Error('Expected a nonnegative step count')
  if (after && !on) throw Error('--after requires --on POINT')
  const input = on && g.evaluate(on)
  let state = g.evaluate(root)
  if (after && input) state = act(state, input)
  let ray: StudyFrame['ray']
  for (let time = 0; time <= steps; time++) {
    if (time) state = evolve(state)
    const tree = input && !after ? act(state, input) : state
    const reading = observe(tree)
    // Before-action clocks can change how many ticks a result receives.
    // Only the directly clocked construction follows the free orbit.
    if (!input || after) ray = rayEvent(tree, reading.frame, time, ray)
    sample?.(state, time)
    yield { time, timeUnit: 'Planck time', seconds: time * planckSeconds,
      tree, nodes: tree.nodes, depth: tree.depth,
      ...reading, ...(ray && { ray }) }
  }
}

function scene(g: Graph, spec: StudySpec) {
  const { root, on, after } = spec
  const p = g.point(root)
  const head = on ? { id: '/action', op: '⊙', children: [p, g.point(on)] } : p
  const points = connections(head)
  const clock = after ? head.id : p.id
  const frames: StudyFrame[] = []
  // Follow τ through the actual surviving constructors. At an interaction
  // the operands are source definitions, not two independently run clocks.
  // A shared point can feed both a live branch and a fixed expression.
  const probes: Record<string, { source: Reading, ticks?: Reading[] }> = Object.create(null)
  function source(node: Point) {
    if (Object.hasOwn(probes, node.id)) return
    probes[node.id] = { source: observe(g.evaluatePoint(node)) }
    node.children.forEach(source)
  }
  source(p)
  if (on) source(g.point(on))
  function sample(node: Point, value: Tree, time: number) {
    if (node !== head) {
      const samples = probes[node.id].ticks ??= []
      if (samples.length > time) return
      samples.push(observe(value))
    }
    if (node.op === '∥' || node.op === '∘' || node.op === '↑') {
      node.children.forEach((child,i) => sample(child, value.args[i], time))
    }
  }
  const clockNode = after ? head : p
  for (const { tree, ...frame } of trace(g, spec, (value,t) => sample(clockNode, value, t))) {
    frames.push(frame)
  }
  return {
    ...spec, points, probes, clock, frames,
    inputs: points.reduce((n, p) => n + p.inputs.length, 0),
    binding: p.rule ? g.inspect(p.rule).params : undefined,
  }
}

export function readWorkspace(file: string | URL): Workspace {
  try {
    const data = JSON.parse(readFileSync(file, 'utf8'))
    if (!Array.isArray(data.points)) throw Error('Missing points in ' + file)
    return data
  } catch (e) {
    if (!(e instanceof Error && 'code' in e && e.code === 'ENOENT')) throw e
    return { points: [] }
  }
}

export const workspaceFile = (root: string) => join(root, 'renderer', '.studio.json')

// The graph tools retain the original program for comparison. The spatial
// viewer evaluates PrimeWave directly, without executing that program first.
export function readView(file: string | URL, options?: { spatial?: false }): { scenes: StudyScene[] }
export function readView(file: string | URL, options: { spatial?: boolean }): { scenes: (StudyScene | PhotonScene)[] }
export function readView(file: string | URL, { spatial = false } = {}) {
  const { points, selected } = readWorkspace(file)
  const g = graph(points)
  // An explicit CLI selection of the photon still has its derivation.
  // Only attach a gallery result when the input and clock also match.
  const match = selected && gallery.find(s => s.root === selected.root &&
    s.on === selected.on && Boolean(s.after) === Boolean(selected.after))
  function build(spec: StudySpec, id: string): StudyScene | PhotonScene {
    if (spatial && spec.root === 'photon' && !spec.on && !spec.after)
      return photonScene({ ...spec, id, root: 'photon', on: undefined })
    return { ...scene(g, spec), id }
  }
  const scenes = gallery.filter(s => s !== match).map(s => build(s, s.title))
  if (selected) scenes.unshift(build({ ...match, ...selected }, 'live'))
  return { scenes }
}

// Validate a complete transaction before replacing the shared local graph.
// This also protects the last working live view on a failed edit.
export function update<T>(file: string, edit: (state: Workspace) => T): T {
  const state = readWorkspace(file)
  const value = edit(state)
  const g = graph(state.points)
  g.check()
  if (state.selected) scene(g, state.selected)
  const temp = file + '.' + randomUUID()
  try {
    writeFileSync(temp, JSON.stringify(state, null, 2) + '\n', { mode: 0o600 })
    renameSync(temp, file)
  } finally {
    rmSync(temp, { force: true })
  }
  return value
}

export function select(file: string, spec: StudySpec | null) {
  return update(file, state => {
    if (!spec) delete state.selected
    else state.selected = { ...spec, selection: randomUUID() }
    return state.selected ?? null
  })
}

export function editPoint(file: string, command: string, id: string, op: string, inputs: string[], position?: number[]) {
  return update(file, ({ points }) => {
    const i = points.findIndex(p => p.id === id)
    if (command !== 'mint' && i < 0)
      throw Error('No editable point named ' + id + '. The built-in examples are read-only.')
    if (command === 'remove') return points.splice(i, 1)[0]
    if (command === 'move') {
      points[i].position = position
      return points[i]
    }
    const point = { id, op, inputs, position: position ?? points[i]?.position }
    if (command === 'mint') points.push(point)
    else points[i] = point
    return point
  })
}

export function report(g: Graph, root: string) {
  const tree = g.evaluate(root)
  return { root, nodes: tree.nodes, depth: tree.depth, output: format(tree), ...observe(tree) }
}
