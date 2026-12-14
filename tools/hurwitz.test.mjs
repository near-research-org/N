import test from 'node:test'
import assert from 'node:assert/strict'
import { name, step, orbit, primeOf } from '../renderer/src/hurwitz.mjs'
import { photonScene } from './photon.mjs'

const square = [[0,-1,0,-1],[0,1,0,-1],[0,1,0,1],[0,-1,0,1]]

test('right multiplication by j follows the signed photon square in order', () => {
  const cycle = orbit(square[0])
  assert.deepEqual(cycle,square)
  assert.deepEqual(step(cycle[3]),cycle[0])
  assert.deepEqual(cycle.map(name),['−i − k','i − k','i + k','−i + k'])
  // Left multiplication would move the first corner to −i + k.
  assert.notDeepEqual(step(square[0]),square[3])
})

test('every live tick advances the site and the phase and recovers the signed readings', () => {
  const { frames } = photonScene({root:'photon',steps:16})
  for (const [t,frame] of frames.entries()) {
    const p = primeOf(frame)
    assert.equal(frame.time,t)
    assert.deepEqual(frame.ray.displacement,[0,t,0])
    assert.deepEqual(p,square[t%4])
    if (t) assert.deepEqual(p,step(primeOf(frames[t-1])))
    const cycle = orbit(p)
    const midpoints = cycle.map((a,i) => a.map((x,k) => (x+cycle[(i+1)%4][k])/2))
    const [[a,na],[b,nb]] = frame.orders
    assert.deepEqual(midpoints,[a,nb,na,b])
    if (!t) assert.deepEqual(midpoints.map(name),['−k','i','k','−i'])
  }
})
