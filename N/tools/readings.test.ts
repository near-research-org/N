import { join } from 'node:path'
import test from 'node:test'
import assert from 'node:assert/strict'
import { readView, planckMetres } from './studies.ts'
import { readings, readScene } from '../renderer/src/readings.ts'

const [photon, reversed, other] = readView(join(import.meta.dirname, 'readings.test.ts.missing')).scenes
const neg = (v: number[]) => v.map(x => -x || 0)

test('six readings cover 24 ordered frames and advance by one glider step', () => {
  const i = [1,0,0], j = [0,1,0], k = [0,0,1]
  // Independent initial values from the multiplication table, in order
  // (direction, first half-difference, second half-difference).
  const initial: Record<string, number[][]> = {
    '+i':[i,k,neg(j)], '-i':[neg(i),neg(k),neg(j)],
    '+j':[j,neg(k),neg(i)], '-j':[neg(j),k,neg(i)],
    '+k':[k,j,neg(i)], '-k':[neg(k),neg(j),neg(i)],
  }
  assert.deepEqual(readings.map(r => r.id),Object.keys(initial))
  const unique = new Set<string>()
  for (const { id,b } of readings) {
    const { frames } = readScene(photon,id)
    let [direction,first,second] = initial[id]
    assert.deepEqual(b,direction)
    let site = [0,0,0]
    for (const { frame,ray,time,seconds } of frames) {
      assert.ok(frame && ray)
      assert.deepEqual(frame,{ first,second,direction })
      assert.deepEqual(ray.displacement,site)
      assert.deepEqual(ray.metres,site.map(x => x*planckMetres))
      assert.deepEqual(ray.fluxOverC,direction)
      assert.deepEqual(ray.velocityOverC,direction)
      assert.equal(ray.density,1)
      assert.equal(seconds,photon.frames[time].seconds)
      if (time >= 4) assert.deepEqual(frame,frames[time-4].frame)
      unique.add(JSON.stringify([frame.first,frame.second]))
      const [x,y,z] = first, [u,v,w] = second
      const delta = [y*w-z*v,z*u-x*w,x*v-y*u]
      site = site.map((p,n) => p+delta[n])
      ;[first,second] = [neg(second),first]
    }
  }
  assert.equal(unique.size,24)
})

test('the same basis is used on live axes, signed arms and frozen seed probes', () => {
  const before = JSON.stringify(photon)
  for (const { id,a,b } of readings) {
    const { probes,frames,points } = readScene(photon,id)
    assert.deepEqual(probes.step.source.quaternion,[0,...b])
    assert.deepEqual(probes.lift.source.quaternion,[0,...a])
    assert.deepEqual(probes.identity.source.quaternion,[1,0,0,0])
    assert.deepEqual(probes['⊥'].source.quaternion,[-1,0,0,0])
    assert.deepEqual(probes.photon.source.frame,frames[0].frame)
    assert.deepEqual(probes.photon.source.orders,frames[0].orders)
    for (const { time,orders,frame } of frames) {
      for (const [index,branch] of points[0].inputs.entries()) {
        const ticks = probes[branch].ticks
        assert.ok(ticks && frame && orders)
        const axis = ticks[time]
        assert.deepEqual(axis.halfDifference,index ? frame.second : frame.first)
        assert.deepEqual(axis.arms,orders[index])
        const names = points.find(p => p.id === branch)?.inputs
        assert.ok(names)
        assert.deepEqual(names.map(name => probes[name].ticks?.[time].quaternion),orders[index])
      }
    }
  }
  assert.equal(JSON.stringify(photon),before)
})

test('fixed readings and unrelated constructions are preserved', () => {
  assert.equal(readScene(photon),photon)
  assert.equal(readScene(photon,'+j'),photon)
  assert.equal(readScene(reversed,'-k'),reversed)
  assert.equal(readScene(other,'+i'),other)
  const action = { ...photon,on:'lift' }
  assert.equal(readScene(action,'-j'),action)
  assert.throws(() => readScene(photon,'unknown'),RangeError)
})
