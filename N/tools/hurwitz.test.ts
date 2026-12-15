import test from 'node:test'
import assert from 'node:assert/strict'
import { name, step, orbit, primeOf, hurwitzFrame } from '../renderer/src/hurwitz.ts'
import { photonScene } from './photon.ts'

const square: [number,number,number,number][] = [[0,-1,0,-1],[0,1,0,-1],[0,1,0,1],[0,-1,0,1]]

test('one packed frame follows each signed square and stays on norm three', () => {
  const scene = photonScene({root:'photon'})
  for (const frames of [scene.frames,scene.oppositeFrames]) {
    for (const f of frames) {
      const index = (frames === scene.frames ? f.time : 8-f.time) % 4
      const q = hurwitzFrame(f)
      assert.deepEqual(q,[1,...square[index].slice(1)])
      for (const fraction of [0,.25,.5,.75,1]) {
        const p = hurwitzFrame(f,fraction)
        assert.ok(Math.abs(p.reduce((n,x)=>n+x*x,0)-3) < 1e-12)
        if (fraction===1 && frames[f.time+1]) {
          const next = hurwitzFrame(frames[f.time+1])
          p.forEach((x,i)=>assert.ok(Math.abs(x-next[i]) < 1e-12))
        }
      }
    }
  }
})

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
