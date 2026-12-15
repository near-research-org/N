import test from 'node:test'
import assert from 'node:assert/strict'
import { feedbackTrajectory } from '../renderer/src/feedback.ts'
import { hurwitzTrajectory, hurwitzScene, photonView, photonEnergy } from '../renderer/src/photon.ts'

const hurwitz = [-1,-1,0,-1], site = [0,0,0], E = Math.PI/2
const feedback = {bit:1, states:[
  {rate:1,target:[-1,-1],write:1},
  {rate:-1,target:[-1,1],write:0},
]}
const free = hurwitzTrajectory(hurwitz,site,E)

test('a crossing switches rate without jumping in position or spin', () => {
  const loop = feedbackTrajectory(free,E,feedback)
  const before = loop.read(1-1e-8), at = loop.read(1), after = loop.read(1+1e-8)
  assert.deepEqual([before.bit,at.bit,after.bit],[1,0,0])
  for (const s of [before,after]) {
    for (const key of ['site','arrow'] as const) {
      assert.ok(Math.hypot(...s[key].map((v,i)=>v-at[key][i])) < 3e-8)
    }
  }
  assert.equal(before.frame[0],-at.frame[0])
  assert.deepEqual(loop.read(2),loop.read(0))
})

test('a historical trail never rewrites the bit and draws the return path', () => {
  let bit = 1
  const operations: ('read' | number)[] = []
  const port = {
    read() { operations.push('read'); return bit },
    write(value: number) { operations.push(value); bit = value },
  }
  const scene = hurwitzScene({hurwitz,feedback},site,E)
  scene.trajectory = feedbackTrajectory(free,E,feedback,port)
  const camera = {x:0,y:0,dx:0,dy:0,zoom:1}
  const render = (t: number) => photonView(scene,scene.frames[0],camera,390,844,t,photonEnergy(E))
  const trail = render(1.5).trail
  const same = trail.find(p=>Math.abs(p.time-.5)<1e-8)
  assert.ok(same)
  assert.ok(Math.hypot(trail[0].x-same.x,trail[0].y-same.y)<1e-8)
  render(0.5)
  render(1.5)
  assert.deepEqual(operations,['read',0,'read'])
  assert.equal(bit,0)
})

test('reset starts the standalone bit over and preserves the return', () => {
  const loop = feedbackTrajectory(free,E,feedback)
  const start = loop.read(0)
  assert.equal(loop.read(9).bit,0)
  assert.ok(loop.reset)
  loop.reset()
  assert.deepEqual(loop.read(0),start)
  assert.equal(loop.read(1).bit,0)
  assert.deepEqual(loop.read(2),start)
})
