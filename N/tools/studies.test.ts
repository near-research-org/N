import test, { type TestContext } from 'node:test'
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { graph } from './graph.ts'
import { readView, trace } from './studies.ts'
import { axisReading, observe, unitName } from './observations.ts'

const g = graph()

test('the clock can advance an operator or its result', () => {
  const spec = { root: 'identities', on: 'identity' }
  const read = (after: boolean) => [...trace(g, { ...spec, after })].map(f => f.intensity)
  assert.deepEqual(read(false), [4, 2, 0, 2, 4, 2, 0, 2, 4])
  assert.deepEqual(read(true), Array(9).fill(4))
  assert.throws(() => [...trace(g, { root: 'lift', after: true })], /requires/)
})

test('the photon axes recur after four ticks, the evaluated trees do not', () => {
  const forward = [...trace(g, { root: 'photon' })]
  const reverse = [...trace(g, { root: 'motion' })]
  const turns = [[0, 0, -1], [1, 0, 0], [0, 0, 1], [-1, 0, 0]]
  for (const [t, f] of forward.entries()) {
    assert.ok(f.frame)
    assert.equal(f.time, t)
    assert.deepEqual(f.frame.first, turns[t % 4])
    assert.deepEqual(f.frame.second, turns[(t + 3) % 4])
    assert.deepEqual(f.frame.direction, [0, 1, 0])
    assert.deepEqual(reverse[t].frame?.first, f.frame.first)
    assert.deepEqual(reverse[t].frame?.direction, [0, -1, 0])
    assert.equal(f.nodes, 17 + 4*t)
  }
  assert.deepEqual(forward[0].frame, forward[4].frame)
  assert.notDeepEqual(forward[0].tree, forward[4].tree)
  assert.deepEqual(observe(g.evaluate('tickLift')).quaternion, [0, 0, 0, -1])
  assert.deepEqual(observe(g.evaluate('evolveLift')).quaternion, [0, 0, 0, 1])
  assert.deepEqual(observe(g.evaluate('storedIdentity')), {})
})

test('each photon axis reads both orders and together they determine the direction', () => {
  const [initial, next] = trace(g, { root: 'photon', steps: 1 })
  assert.ok(initial.frame && next.frame)
  assert.equal(axisReading(initial, 0), 'e₁ = (−k − k) / 2 = −k')
  assert.equal(axisReading(initial, 1), 'e₂ = (−i − i) / 2 = −i')
  assert.equal(axisReading(next, 0), 'e₁ = (i + i) / 2 = i')
  assert.equal(unitName(next.frame.direction), 'j')
  // Swap the two inputs of the first parallel independently of time.
  const variant = graph([
    { id: 'swapped', op: '∥', inputs: ['evolveLift', 'tickLift'] },
    { id: 'custom', op: '∥', inputs: ['swapped', 'secondTurn'] },
    { id: 'flat', op: '∥', inputs: ['firstTurn', 'firstTurn'] },
  ])
  const changed = observe(variant.evaluate('custom'))
  assert.ok(changed.frame)
  assert.equal(axisReading(changed, 0), 'e₁ = (k + k) / 2 = k')
  assert.deepEqual(changed.frame.second, initial.frame.second)
  assert.equal(unitName(changed.frame.direction), '−j')
  assert.deepEqual(observe(variant.evaluate('flat')), {})
})

function workspace(t: TestContext) {
  const dir = mkdtempSync(join(tmpdir(),'n-studio-'))
  t.after(() => rmSync(dir, { recursive:true, force:true }))
  const file = join(dir,'state.json')
  function cli(...args: string[]): unknown[] {
    return execFileSync(process.execPath, [join(import.meta.dirname,'cli.ts'), '--json', ...args], {
      encoding:'utf8', cwd:dir, env: { ...process.env, N_STUDIO_FILE:file }, stdio:'pipe',
    }).trim().split('\n').map(s => JSON.parse(s))
  }
  return { file, cli }
}

test('CLI and viewer agree on exact Planck units and displayed SI conversions', t => {
  const { file, cli } = workspace(t)
  const scene = readView(file).scenes.find(s => s.root === 'photon')
  assert.ok(scene)
  const { frames } = scene
  const rows = cli('trace', 'photon', '--steps', '8')
  assert.deepEqual(rows.map(row => {
    assert.ok(row && typeof row === 'object' && 'output' in row)
    const { output, ...sample } = row
    return sample
  }), frames)
  for (const [time, frame] of frames.entries()) {
    assert.equal(frame.time, time)
    assert.equal(frame.timeUnit, 'Planck time')
    assert.equal(frame.seconds, time * 5.391246e-44)
    assert.ok(frame.ray)
    assert.equal(frame.ray.displacementUnit, 'Planck length')
    assert.deepEqual(frame.ray.displacement, [0,time,0])
    assert.deepEqual(frame.ray.metres, [0,time*(299792458*5.391246e-44),0])
  }
  cli('view', 'photon', '--steps', '4')
  const { scenes } = readView(file)
  assert.equal(scenes.filter(s => s.root === 'photon').length, 1)
  assert.equal(scenes[0].result, 'SpinProbe.Photon.direction')
  assert.deepEqual(scenes[0].frames, frames.slice(0, 5))
  cli('view', 'photon', '--on', 'lift')
  assert.equal(readView(file).scenes[0].result, undefined)
})

test('CLI edits survive independent runs and update every shared use, including the live view', t => {
  const { file,cli } = workspace(t)
  cli('mint','base','↑','identity')
  cli('mint','pairOf','∥','base','base')
  cli('mint','duplicate','𝒩','pairOf','base')
  cli('mint','live','duplicate','base')
  cli('view','live','--steps','0','--title','My test')
  const first = () => readView(file).scenes[0]
  assert.equal(first().title,'My test')
  assert.equal(first().frames.length,1)
  assert.equal(first().frames[0].intensity,4)
  assert.deepEqual(first().points,cli('graph','live')[0])
  const saved = readFileSync(file,'utf8')
  for (const args of [['view','missing'], ['remove','base'], ['remove','live'], ['edit','base','↑','live'],['view','live','--steps','-1']]) {
    assert.throws(() => cli(...args))
    assert.equal(readFileSync(file,'utf8'),saved)
  }
  cli('edit','base','τ','identity')
  cli('move','base','1,-2,0.5')
  assert.equal(first().points.find(p=>p.id==='base')?.op,'τ')
  assert.deepEqual(first().points.find(p=>p.id==='base')?.diagramPin,[1,-2,0.5])
  assert.deepEqual(first().frames[0].arms,[[0,0,1,0],[0,0,1,0]])
  cli('view')
  assert.equal(first().root,'photon')
  cli('remove','live')
  assert.deepEqual(cli('list','live')[0],[])
  const [check] = cli('check')
  assert.ok(check && typeof check === 'object' && 'scenes' in check)
  assert.equal(check.scenes,7)
  assert.equal(cli('trace','photon','--steps','2').length,3)
})

test('all views have connected graphs, real symbols, and an explicit clock location', t => {
  const { file } = workspace(t)
  const { scenes } = readView(file)
  assert.equal(scenes.length,7)
  for (const { points,clock,frames } of scenes) {
    for (const [i,frame] of frames.entries()) {
      assert.equal(frame.time, i)
      assert.equal(frame.timeUnit, 'Planck time')
      assert.equal(frame.seconds, i * 5.391246e-44)
    }
    assert.ok(points.some(p=>p.id===clock))
    assert.equal(new Set(points.map(p=>p.id)).size, points.length)
    for (const p of points) {
      assert.ok(!('position' in p))
      assert.ok(!('diagramPin' in p))
      for (const id of p.inputs) assert.ok(points.some(q=>q.id===id))
    }
  }
  const seven = scenes.find(s=>s.root==='seven')
  assert.ok(seven)
  assert.equal(seven.points[0].rule,'fork')
  assert.deepEqual(new Set(seven.points.map(p=>p.op)), new Set(['⊥','↑','∥','∘','τ','⊙']))
})

test('hover probes follow the executed turn arms and distinguish fixed operands', t => {
  const { file } = workspace(t)
  const { scenes } = readView(file)
  for (const { points, probes, frames, inputs } of scenes.slice(0,2)) {
    assert.equal(inputs,16)
    assert.equal(points.length,11)
    assert.deepEqual(points.find(p=>p.id==='identity')?.inputs,['⊥','⊥'])
    assert.deepEqual(probes['⊥'].source.quaternion,[-1,0,0,0])
    assert.deepEqual(probes.lift.source.quaternion,[0,1,0,0])
    assert.equal(probes.lift.ticks,undefined)
    for (const frame of frames) {
      for (const [i,branch] of points[0].inputs.entries()) {
        const ticks = probes[branch].ticks
        assert.ok(ticks && frame.frame && frame.orders)
        const sample = ticks[frame.time]
        assert.deepEqual(sample.halfDifference,i ? frame.frame.second : frame.frame.first)
        const names = points.find(p=>p.id===branch)?.inputs
        assert.ok(names)
        assert.deepEqual(names.map(id=>probes[id].ticks?.[frame.time].quaternion),frame.orders[i])
      }
    }
  }
  for (const s of scenes.slice(2)) assert.ok(s.frames.every(f => !f.ray))
  const [, ,before, after] = scenes
  assert.equal(before.probes.identities.ticks?.length,9)
  assert.equal(after.probes.identities.ticks,undefined)
})
