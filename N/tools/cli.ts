#!/usr/bin/env node
import { parseArgs } from 'node:util'
import { resolve } from 'node:path'
import { graph, connections, type PointEntry } from './graph.ts'
import { compare, format, operations } from './runtime.ts'
import {
  editPoint, readView, readWorkspace, report, select, trace, workspaceFile,
} from './studies.ts'

const help = `N Studio  ·  local graph tools

  ./n serve [--lan] [--port 4173]  Start the read-only viewer
  ./n view [POINT]                 Show a construction live, or return to Photon
  ./n list [FILTER]                List named points and reusable rules
  ./n inspect NAME                 Inspect connections, uses and dimensions
  ./n graph POINT                  Get ordered inputs and explicit diagram pins
  ./n mint NAME OP [POINT ...]     Add a point with ordered inputs
  ./n mint NAME 𝒩 BODY INPUT ...   Open inputs of a graph to create a reusable rule
  ./n edit NAME OP [POINT ...]     Replace a local definition and update its uses
  ./n move NAME X,Y,Z|auto         Place a point in the diagram or restore layout
  ./n remove NAME                  Remove an unused local definition
  ./n unfold POINT                 Inspect the result after interaction
  ./n compare LEFT RIGHT           Compare structure and action now and over time
  ./n trace POINT                  Trace observations and motion at each Planck time
  ./n check                        Validate connections, rules and live observations

  ⊥ refutation    ↑ lift     ∥ parallel    ∘ sequence
  τ evolution     ⊙ interaction           𝒩 inference

Use --json for machine-readable results. Trace streams one object per step.
One step applies τ once and represents one Planck time (≈ 5.391 × 10⁻⁴⁴ s).
Photon displacement is measured in Planck lengths from the local origin.
The i,j reading maps lift to i and tick to j. Graph pins only affect the diagram.
For trace and view, --steps N sets the final step (default 8). With --on INPUT,
the clock acts on the operator. Add --after to advance the result instead.
Use --title TEXT with view. Pass --at=X,Y,Z to mint or edit for fixed placement.

  ./n mint branch ∥ lift step
  ./n mint both 𝒩 branch lift
  ./n mint study both firstTurn
  ./n view study --title 'Two branches'
  ./n trace identities --on identity --steps 4`

const workspace = process.env.N_STUDIO_FILE
  ? resolve(process.env.N_STUDIO_FILE) : workspaceFile(resolve(import.meta.dirname,'..'))

const line = (p: PointEntry) => [p.id, p.op, ...p.inputs].join('  ')
const str = { type: 'string' } as const, flag = { type: 'boolean' } as const

async function main() {
  const { positionals: [cmd, ...args], values: opts } = parseArgs({
    // A negative first coordinate is a positional argument, not a switch.
    args: process.argv.slice(2).map(s => /^-([0-9.]|Infinity).*?,/.test(s) ? ' '+s : s),
    allowPositionals: true,
    options: {
      steps: str, on: str, after: flag, title: str, port: str, at: str,
      lan: flag, json: flag, help: { type: 'boolean', short: 'h' },
    },
  })
  if (!cmd || opts.help || cmd === 'help') return console.log(help)
  const counts: Record<string,number[]> = {
    list: [0, 1], inspect: [1], graph: [1], compare: [2], unfold: [1], trace: [1],
    view: [0, 1], serve: [0], check: [0], move: [2], remove: [1],
    mint: [2, Infinity], edit: [2, Infinity],
  }
  const allowed: Record<string,string[]> = {
    title: ['view'], port: ['serve'], lan: ['serve'], at: ['mint', 'edit'],
    after: ['trace', 'view'], on: ['trace', 'view'], steps: ['trace', 'view'],
  }
  if (!Object.hasOwn(counts, cmd) || args.length < counts[cmd][0] || args.length > counts[cmd].at(-1)!)
    throw Error('Expected a command and its arguments. Run ./n --help.')
  for (const key in opts) {
    if (allowed[key] && !allowed[key].includes(cmd)) throw Error('--' + key + ' does not apply to ' + cmd)
  }
  const show = <T>(data:T, text:(result:T)=>string) => console.log(opts.json ? JSON.stringify(data) : text(data))
  const [root, op, ...inputs] = args
  if (cmd === 'serve') {
    const port = Number(opts.port ?? 4173)
    if (!Number.isInteger(port) || port < 1 || port > 65535) throw Error('Invalid port')
    const view = () => readView(workspace, { spatial:true })
    view()
    const { serve } = await import('../renderer/server.ts')
    return serve({ file: workspace, port, lan: opts.lan, readView: view })
  }
  if (['mint', 'edit', 'move', 'remove'].includes(cmd)) {
    const coords = cmd === 'move' ? op : opts.at
    let position
    if (coords !== undefined && coords !== 'auto') {
      const parts = coords.split(',')
      if (parts.length !== 3 || parts.some(s => !s.trim() || !Number.isFinite(Number(s))))
        throw Error('Coordinates must be three finite numbers, e.g. 1,2,3')
      position = parts.map(Number)
    }
    return show(editPoint(workspace, cmd, root, op, inputs, position),
      p => cmd === 'remove' ? 'Removed ' + p.id : line(p) + (p.position ? '  @ ' + p.position : ''))
  }
  const spec = { root, on: opts.on, after: opts.after, steps: Number(opts.steps ?? 8) }
  if (opts.steps === '' || opts.on === '') throw Error('Missing step count or input point')
  if (cmd === 'view') {
    if (!root && Object.keys(opts).some(k => k !== 'json')) throw Error('Specify a point for this view.')
    return show(select(workspace, root ? { ...spec, title: opts.title || root } : null),
      s => s ? 'Showing ' + s.title : 'Showing Photon')
  }
  const { points } = readWorkspace(workspace)
  const g = graph(points)
  switch (cmd) {
    case 'check': {
      const entries = g.check()
      const { scenes } = readView(workspace, { spatial:true })
      return show({ definitions: entries.length, scenes: scenes.length },
        m => m.definitions + ' definitions · ' + m.scenes + ' views checked')
    }
    case 'list':
      return show(g.names().filter(id => id.includes(root ?? '')), names => names.join('\n'))
    case 'inspect':
      return show(g.inspect(root), p => [
        line(p),
        p.params ? 'Open inputs  ' + p.params.join('  ') :
          (operations.get(p.op)?.name || '𝒩 ' + p.op) + '  ·  ' + p.nodes + ' unfolded nodes  ·  depth ' + p.depth,
        p.position && 'Diagram pin  ' + p.position,
        p.uses.length && 'Used by  ' + p.uses.join('  '),
      ].filter(Boolean).join('\n'))
    case 'graph':
      return show(connections(g.point(root)), rows => rows.map(p => line(p) + (p.diagramPin ? '  pin ' + p.diagramPin : '')).join('\n'))
    case 'unfold':
      return show(report(g, root), m => m.output)
    case 'compare':
      return show(compare(g.evaluate(root), g.evaluate(op)), m => [
        'Stored tree      ' + (m.sameTree ? 'equal' : 'different'),
        'Action now       ' + (m.sameAction ? 'equal on every input' : 'different'),
        'Action over time ' + (m.sameFutureAction ? 'equal at every tick' : 'different'),
        m.witness && 'Witness          tick ' + m.witness.time + ', positive leaf  →  ' + m.witness.outputs.join('  vs  '),
      ].filter(Boolean).join('\n'))
    case 'trace':
      for (const { tree, ...frame } of trace(g, spec)) {
        show({ ...frame, output: format(tree) }, f => [
          't=' + f.time + ' tₚ  (' + (f.time ? '≈ ' + f.seconds.toExponential(5) : '0') + ' s)', f.output,
          f.intensity != null && 'intensity ' + f.intensity,
          f.frame && 'axes [' + f.frame.first + '] [' + f.frame.second + ']  direction [' + f.frame.direction + ']',
          f.ray && 'Δx [' + f.ray.displacement + '] ℓₚ  density ' + f.ray.density +
            '  flux/c [' + f.ray.fluxOverC + ']',
          f.quaternion && 'q [' + f.quaternion + ']',
        ].filter(Boolean).join('    '))
      }
  }
}

main().catch(e => {
  const msg = e.code === 'ERR_MODULE_NOT_FOUND'
    ? e.message + '\nRun npm ci in the N directory to install the viewer.' : e.message
  console.error(process.argv.includes('--json') ? JSON.stringify({ error: msg }) : msg)
  process.exitCode = 1
})
