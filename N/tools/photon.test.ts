import test from 'node:test'
import assert from 'node:assert/strict'
import { graph } from './graph.ts'
import { trace } from './studies.ts'
import { photonScene, photonStep } from './photon.ts'
import { cross } from './transport.ts'

test('the ordered update advances all 24 directed Hurwitz edges from the previous state', () => {
  const corners = Array.from({length:8},(_,n) => [-1,...[1,2,4].map(k => n&k ? 1 : -1)])
  const site = [3,5,-7]
  let count = 0
  for (const x of corners) for (const y of corners) {
    if (x.filter((v,i) => v !== y[i]).length !== 1) continue
    count++
    const d = y.slice(1).map((v,i) => (v-x[i+1])/2)
    const initial = [x,y]
    let edge = initial, p = site
    for (let t=1;t<=4;t++) {
      const {orders,direction,nextSite,nextEdge} = photonStep(edge,p)
      const [[a,na],[b,nb]] = orders
      assert.deepEqual(direction,d)
      assert.deepEqual(cross(a.slice(1),b.slice(1)),d)
      assert.deepEqual(nextSite,site.map((v,i) => v+t*d[i]))
      assert.deepEqual(photonStep(nextEdge,nextSite).orders,[[nb,b],[a,na]])
      edge = nextEdge
      p = nextSite
    }
    assert.deepEqual(edge,initial)
  }
  assert.equal(count,24)
})

test('the photon body has only the four structural operations and timed inputs', () => {
  const scene = photonScene({ root: 'photon', title: 'Seed', id: 'live', selection: 'chosen' })
  assert.equal(scene.kind, 'primeWave')
  assert.equal(scene.frames.length, 9)
  assert.equal(scene.selection, 'chosen')
  assert.equal(scene.title, 'Seed')
  assert.equal(scene.id, 'live')
  assert.ok(!('probes' in scene || 'points' in scene))
  function expression(node: typeof scene.body): unknown {
    return 'sample' in node ? node.sample : [node.op, ...node.children.map(expression)]
  }
  const A = ['∘', ['∘', 1, ['↑', 0]], 'live']
  const B = ['∘', ['∘', 1, ['∘', 1, ['↑', 0]]], 'live']
  assert.deepEqual(expression(scene.body),
    ['∥', ['∥', A, ['∘', ['⊥'], A]], ['∥', B, ['∘', ['⊥'], B]]])
})

test('direct wave readings agree with the original photon through three cycles', () => {
  const spec = { root: 'photon', steps: 13 } as const
  const scene = photonScene(spec)
  assert.ok('frames' in scene)
  const { frames } = scene
  const old = [...trace(graph(), spec)]
  assert.equal(frames.length, old.length)
  for (const { time, frame, ray, orders, arms } of frames) {
    assert.deepEqual(frame, old[time].frame)
    assert.deepEqual(ray, old[time].ray)
    assert.ok(old[time].orders)
    assert.deepEqual(orders, old[time].orders)
    assert.deepEqual(arms, orders.flat().map(q => q.slice(1)))
    if (time > 0) {
      // The unordered set would also agree for the opposite turn.
      const [a, na, b, nb] = frames[time-1].arms
      assert.deepEqual(arms, [nb, b, a, na])
    }
  }
})

test('only the directly timed built-in photon uses this expression', () => {
  for (const spec of [{ root: 'photon', on: 'identity' }, { root: 'motion' }, { root: 'Photon' }])
    assert.equal(photonScene(spec), spec)
  assert.equal(photonScene({ root: 'photon', steps: 0 }).frames.length, 1)
  assert.throws(() => photonScene({ root: 'photon', steps: -1 }), /step count/)
})
