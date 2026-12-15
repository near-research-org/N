import test from 'node:test'
import assert from 'node:assert/strict'
import { connections, graph } from './graph.ts'
import { trace } from './studies.ts'
import { pairedField } from './transport.ts'

const norm2 = ([x, y, z]: readonly number[]) => x*x + y*y + z*z

function flightFrames(root: string) {
  return [...trace(graph(), { root })].map(frame => {
    assert.ok(frame.ray)
    return { ...frame, ray: frame.ray }
  })
}

test('free paired fields carry energy at c, independent of amplitude', () => {
  // 8358e88:01_photon.n, maxwell_null_dispersion. Non-unit amplitudes
  // separate energy flux from velocity, even when their directions agree.
  const field = pairedField([3, 4, 0], [0, 0, 5])
  assert.ok(field)
  assert.equal(field.density, 25)
  assert.deepEqual(field.fluxOverC, [20, -15, 0])
  assert.equal(norm2(field.fluxOverC), field.density ** 2)
  assert.deepEqual(field.velocityOverC, [4/5, -3/5, 0])
  assert.equal(pairedField([0, 0, 0], [0, 0, 0]), undefined)
  assert.equal(pairedField([1, 0, 0], [0, 2, 0]), undefined)
  assert.equal(pairedField([3, 4, 0], [4, 3, 0]), undefined)
})

test('orientation recurs while displacement continues on each signed ray', () => {
  const g = graph()
  for (const [root, sign] of [['photon', 1], ['motion', -1]] as const) {
    const rows = [...trace(g, { root, steps: 13 })]
    for (const [t, { ray, frame }] of rows.entries()) {
      assert.ok(ray)
      assert.equal(ray.density, 1)
      assert.deepEqual(ray.fluxOverC, [0, sign, 0])
      assert.deepEqual(ray.velocityOverC, [0, sign, 0])
      assert.deepEqual(ray.displacement, [0, t ? t * sign : 0, 0])
      assert.equal(ray.displacementUnit, 'Planck length')
      // Independent SI check to the precision of the displayed length.
      assert.equal(ray.metres[0], 0)
      assert.equal(ray.metres[2], 0)
      assert.ok(Math.abs(ray.metres[1] - sign*t*1.616255e-35) <= t*5e-42)
      if (t) {
        const previous = rows[t-1].ray
        assert.ok(previous)
        const step = ray.displacement.map((x,i) => x - previous.displacement[i])
        assert.equal(norm2(step), 1)
      }
      // d4e7889:speed_of_light.n, chu_null_cone_eq_clock_budget.
      assert.equal(t*t - norm2(ray.displacement), 0)
      if (t >= 4) assert.deepEqual(frame, rows[t - 4].frame)
    }
  }
})

test('a renamed and pinned reconstruction travels, identical readings alone do not', () => {
  // Four extra ticks on just one seed disappear in the unit projection.
  const g = graph([
    { id: 'a', op: '⊙', inputs: ['step', 'lift'] },
    { id: 'b', op: 'τ', inputs: ['lift'] },
    { id: 'base', op: '∥', inputs: ['a', 'b'] },
    { id: 'next', op: 'turn', inputs: ['a'] },
    { id: 'copy', op: '∥', inputs: ['base', 'next'], position: [41, -7, 3] },
    ...[1, 2, 3, 4].map(i => ({ id: 'lag'+i, op: 'τ', inputs: [i === 1 ? 'a' : 'lag'+(i-1)] })),
    { id: 'offset', op: 'turn', inputs: ['lag4'] },
    { id: 'Photon', op: '∥', inputs: ['base', 'offset'] },
  ])
  assert.deepEqual(connections(g.point('copy'))[0].diagramPin, [41, -7, 3])
  const rows = (root: string) => [...trace(g, { root, steps: 5 })]
  const actual = rows('photon'), copy = rows('copy'), offset = rows('Photon')
  for (const [t, { frame, ray }] of actual.entries()) {
    assert.deepEqual(copy[t].ray, ray)
    assert.deepEqual(offset[t].frame, frame)
    assert.equal(offset[t].ray, undefined)
  }
})

test('projection uses the measured coordinates and preserves travel under camera tracking', async () => {
  const { flight } = await import('../renderer/src/flight.ts')
  const cam = { x: 0, y: 0, zoom: 1 }, anchor = { x: 300, y: 80 }
  const frames = flightFrames('photon')
  const screen = (i: number,follow: boolean) => flight(frames,frames[i],cam,follow,anchor,40)
  const relative = (view: ReturnType<typeof flight>) => [view.current.x-view.origin.x, view.current.y-view.origin.y]
  for (const i of [0,1,4,8]) {
    const fixed = screen(i,false), tracking = screen(i,true)
    assert.deepEqual(tracking.current,anchor)
    assert.deepEqual(fixed.origin,screen(0,false).origin)
    for (const [k,x] of relative(fixed).entries()) {
      assert.ok(Math.abs(x-relative(tracking)[k]) < 1e-10)
      assert.ok(Math.abs(x-i*relative(screen(1,false))[k]) < 1e-10)
    }
  }
  assert.ok(screen(8,false).current.x > screen(0,false).current.x)
  const reversed = flightFrames('motion')
  const reverse = flight(reversed,reversed[8],cam,false,anchor,40)
  assert.deepEqual(reverse.current,screen(0,false).current)
  // Turn the camera and look end-on. A drawing translated in screen
  // pixels independently of the spatial state would still move here.
  const endOn = flight(frames,frames[8],{x:Math.PI/2+0.27,y:-0.32,zoom:1},false,anchor,40)
  assert.ok(Math.hypot(...relative(endOn)) < 1e-10)
})
