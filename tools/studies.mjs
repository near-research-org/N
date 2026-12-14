import { readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { randomUUID } from 'node:crypto'
import { graph, connections } from './graph.mjs'
import { gallery } from './constructions.mjs'
import { act, evolve, format } from './runtime.mjs'
import { observe } from './observations.mjs'
import { rayEvent, planckSeconds } from './transport.mjs'
import { photonScene } from './photon.mjs'

export { planckSeconds, planckMetres } from './transport.mjs'

export function* trace(g, { root, on, after = false, steps = 8 }, sample) {
  if (!Number.isSafeInteger(steps) || steps < 0) throw Error('Expected a nonnegative step count')
  if (after && !on) throw Error('--after requires --on POINT')
  const input = on && g.evaluate(on)
  let state = g.evaluate(root)
  if (after) state = act(state, input)
  let ray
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

function scene(g, spec) {
  const { root, on, after } = spec
  const p = g.point(root)
  const head = on ? { id: '/action', op: '⊙', children: [p, g.point(on)] } : p
  const points = connections(head)
  const clock = after ? head.id : p.id
  const frames = []
  // Follow τ through the actual surviving constructors. At an interaction
  // the operands are source definitions, not two independently run clocks.
  // A shared point can feed both a live branch and a fixed expression.
  const probes = Object.create(null)
  function source(node) {
    if (Object.hasOwn(probes, node.id)) return
    probes[node.id] = { source: observe(g.evaluatePoint(node)) }
    node.children.forEach(source)
  }
  source(p)
  if (on) source(g.point(on))
  function sample(node, value, time) {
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
    binding: p.rule && g.inspect(p.rule).params,
  }
}

export function readWorkspace(file) {
  try {
    const data = JSON.parse(readFileSync(file, 'utf8'))
    if (!Array.isArray(data.points)) throw Error('Missing points in ' + file)
    return data
  } catch (e) {
    if (e.code !== 'ENOENT') throw e
    return { points: [] }
  }
}

export const workspaceFile = root => join(root, 'renderer', '.studio.json')

// The graph tools retain the original program for comparison. The spatial
// viewer evaluates PrimeWave directly, without executing that program first.
export function readView(file, { spatial = false } = {}) {
  const { points, selected } = readWorkspace(file)
  const g = graph(points)
  // An explicit CLI selection of the photon still has its derivation.
  // Only attach a gallery result when the input and clock also match.
  const match = selected && gallery.find(s => s.root === selected.root &&
    s.on === selected.on && Boolean(s.after) === Boolean(selected.after))
  function build(spec, id) {
    if (spatial && spec.root === 'photon' && !spec.on && !spec.after)
      return photonScene({ ...spec, id })
    return { ...scene(g, spec), id }
  }
  const scenes = gallery.filter(s => s !== match).map(s => build(s, s.title))
  if (selected) scenes.unshift(build({ ...match, ...selected }, 'live'))
  return { scenes }
}

// Validate a complete transaction before replacing the shared local graph.
// This also protects the last working live view on a failed edit.
export function update(file, edit) {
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

export function select(file, spec) {
  return update(file, state => {
    if (!spec) delete state.selected
    else state.selected = { ...spec, selection: randomUUID() }
    return state.selected ?? null
  })
}

export function editPoint(file, command, id, op, inputs, position) {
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

export function report(g, root) {
  const tree = g.evaluate(root)
  return { root, nodes: tree.nodes, depth: tree.depth, output: format(tree), ...observe(tree) }
}
