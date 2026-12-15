import test from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { Photon, photon } from './sdk.ts'
import { right_angle } from './collision.ts'
import { σ } from './symbols.ts'
import { near, page, snapshot, tau } from './sdk-test-helpers.ts'

test('hidden readouts only change the viewer preference', t => {
  const a = photon({hand:1,E:1.5,position:[0,-1,0]})
  const b = photon({t:-1,position:[0,1,0]})
  const html = page(t)
  const spin = σ()
  const exports = [
    a.sample.bind(a), spin.sample.bind(spin),
    (opts: {html:string,readouts?:boolean}) => right_angle(a,b,opts),
  ]
  for (const write of exports) {
    const ordinary = write({html})
    const expected = snapshot(html)
    assert.ok(!('readouts' in expected))
    assert.deepEqual(write({html,readouts:false}),ordinary)
    assert.deepEqual(snapshot(html),{...expected,readouts:false})
  }
  assert.throws(() => Reflect.apply(a.sample,a,[{html,readouts:'false'}]),TypeError)
})

test('degree inputs match the viewer', () => {
  assert.deepEqual(Photon.from_degrees(),photon())
  assert.equal(Photon.from_degrees({t:90}).t,0)
  assert.equal(Photon.from_degrees({t:180}).t,-1)
  const p = Photon.from_degrees({t:60,x:90,y:30,z:120})
  assert.deepEqual(p.direction,[1,0,0])
  const [a,b] = p.sample({until:1,every:1})
  a.angles.forEach((v,i) => near(v,[60,90,30,120][i]))
  near(b.site[0],.5)
  assert.throws(() => Photon.from_degrees({x:22}),RangeError)
  assert.throws(() => Photon.from_degrees({t:200}),RangeError)
})

test('pointer angles wrap at a full turn', () => {
  for (const [start_degrees,expected] of [[45,105],[315,15]]) {
    const p = Photon.pointer({start_degrees,rotation_degrees:60})
    const last = p.sample({until:1}).at(-1)!
    const [x,,z] = last.arrow
    near((Math.atan2(z,x)+tau)%tau*360/tau,expected)
    near(last.angles.t,0)
    near(last.angles.x,expected)
    near(last.angles.y,90)
    near(last.angles.z,Math.abs(90-expected))
  }
})

test('handedness preserves travel direction', t => {
  const html = page(t)
  for (const hand of [-1,1] as const) {
    const p = photon({x:0,y:-1,z:-1,hand,E:Math.PI/2})
    const [a,b] = p.sample({until:1,every:1,html})
    const data = snapshot(html)
    assert.ok(!('direction' in data))
    if (hand===-1) assert.deepEqual(data.scene.hurwitz,[1,0,-1,-1])
    else assert.deepEqual(data.vector,[0,-1,-1])
    assert.deepEqual(a.site,[0,0,0])
    assert.deepEqual(b.site,[1,0,0])
    near(b.arrow[2],-hand*Math.PI/(2*Math.SQRT2))
    near(b.frame.z,-hand)
    assert.equal(b.frame.t,1)
    assert.deepEqual(b.q2.map((v,i) => v-b.q1[i]),[0,1,0,0])
  }
})

test('packed axes and reverse travel', () => {
  for (let i=0;i<3;i++) {
    const seed = [-1,-1,-1]
    seed[i] = 0
    const [x,y,z] = seed
    const p = photon({x,y,z,t:-.5,E:Math.PI/2})
    for (const s of p.sample({until:2,every:.25})) {
      assert.deepEqual(s.site,seed.map((_,j) => j===i ? s.t : 0))
      s.arrow.forEach((tip,j) => near(tip,s.frame[j+1]*p.E/Math.SQRT2))
      assert.ok(s.arrow[i]===0)
      near(Math.hypot(...s.arrow),p.E)
    }
  }
  for (const [x,y,z] of [[0,0,0],[1,0,0],[1,1,1],[NaN,0,1]]) {
    assert.throws(() => photon({x,y,z}),RangeError)
  }
})

test('optical readout follows hand and local rate', () => {
  for (const hand of [-1,1] as const) {
    for (const rate of [-.5,0,1]) {
      const p = photon({t:rate,x:3,y:4,z:0,E:2,hand})
      const {Q} = p.sample({until:.25,every:.25}).at(-1)!
      const angle = hand*rate/2
      assert.equal(Q.t,2*rate)
      near(Q.x,1.2*Math.cos(angle)-1.6*Math.sin(angle))
      near(Q.y,1.6*Math.cos(angle)+1.2*Math.sin(angle))
      assert.ok(Q.z===0)
      near(Math.hypot(...Q.slice(1)),2)
    }
  }
})

test('local reversal retraces sites and frames', () => {
  const back = photon({t:-.5}).sample({start:.5,until:2,every:.5})
  assert.deepEqual(back.map(s => s.t),[.5,.25,0,-.25,-.5])
  const forward = photon({t:.5}).sample({start:-.5,until:2,every:.5}).toReversed()
  for (const [i,a] of back.entries()) {
    assert.equal(a.frame.t,-.5)
    assert.deepEqual(a.site,forward[i].site)
    assert.deepEqual(a.frame.slice(1),forward[i].frame.slice(1))
  }
  assert.equal(photon({t:0}).sample({start:.25}).at(-1)!.t,.25)
  assert.throws(() => photon({t:2}),RangeError)
})

test('photon export uses the sampled preparation', t => {
  const html = page(t)
  const samples = photon({hand:1,energy:2.5}).sample({until:1.1,every:.5,html})
  const source = readFileSync(html,'utf8')
  assert.deepEqual(samples.map(s => s.t),[0,.5,1,1.1])
  near(samples[1].x2[3],-Math.SQRT2)
  assert.deepEqual(samples.at(-1)!.site,[0,1.1,0])
  assert.ok(samples.every(s => s.energy===2.5))
  assert.ok(!source.includes('<script src='))
  assert.ok(!source.includes('src="/app.js"'))
  assert.ok(source.includes('<style>@font-face'))
  const run = snapshot(html)
  assert.deepEqual([run.hand,run.energy,run.until],[1,2.5,1.1])
  const frame = run.scene.oppositeFrames[1]
  assert.equal(frame.handedness,samples[2].h)
  assert.deepEqual(frame.edge,[[...samples[2].x2],[...samples[2].y2]])
})

test('custom photon direction and energy', t => {
  const p = photon({x:1,y:2,z:0,E:tau/4})
  const html = page(t)
  const [a,b] = p.sample({until:1,every:1,html})
  assert.deepEqual(snapshot(html).scene.hurwitz,[1,1,2,0])
  assert.deepEqual([...a.frame],[1,1,2,0])
  assert.deepEqual(b.site,[0,0,1])
  near(b.frame.x,2)
  near(b.frame.y,-1)
  assert.ok(b.frame.z===0)
  for (const s of [a,b]) {
    near(Math.hypot(...s.arrow),p.E)
    s.arrow.forEach((tip,i) => near(tip,s.E*s.frame[i+1]/Math.sqrt(5)))
  }
  assert.throws(() => photon({x:0,y:0,z:0}),RangeError)
  assert.throws(() => photon({energy:1,E:2}),TypeError)
})

test('sampling preserves phase across long times and different intervals', () => {
  const p = photon()
  const late = p.sample({until:1000000.5,every:1000000.5}).at(-1)!
  near(late.q1.x,Math.sqrt(.5))
  assert.equal(late.q2.y-late.q1.y,1)
  assert.deepEqual(late.site,[0,1000000.5,0])
  near(late.frame.z,-Math.SQRT2)
  near(late.frame.x,0)
  assert.deepEqual([...p.sample({until:0})[0].frame],[1,-1,0,-1])
  const fine = p.sample({until:1,every:.1})
  assert.deepEqual(fine.filter((_,i) => i%5===0),p.sample({until:1,every:.5}))
  assert.deepEqual(p.sample({until:0}),fine.slice(0,1))
  near(fine[5].x2[1],Math.SQRT2)
  assert.throws(() => p.sample({every:0}),RangeError)
  assert.throws(() => Reflect.apply(photon,undefined,[{hand:0}]),RangeError)
})
