import test from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { CATALOGUE, Frame, Particle, Photon } from './sdk.ts'
import { overlap } from './collision.ts'
import { σ } from './symbols.ts'
import { distance, standing_wave } from '../experiments/still.ts'
import { near, page, snapshot, tau } from './sdk-test-helpers.ts'

test('a single Hurwitz seed advances in local time', () => {
  for (const rate of [-1,0,1]) {
    const seed = new Frame(rate,0,0,1)
    const spin = new Particle(seed,undefined,2)
    const samples = spin.sample({until:Math.PI,every:Math.PI/4})
    assert.deepEqual([...samples[0].frame],[...seed])
    for (const [i,s] of samples.entries()) {
      assert.ok(s.t === i*rate*Math.PI/4)
      assert.equal(s.frame.t,rate)
      assert.deepEqual(s.site,[0,s.t,0])
      assert.ok(distance(s.frame.slice(1),[-Math.sin(s.t*2),0,Math.cos(s.t*2)]) < 1e-12)
    }
  }
})

test('no motion selector or extra inputs', () => {
  for (const q of ['wheel','still',[[1,0,0],[0,1,0]],[1,1,0,0,1],[1,0,0,.5]]) {
    assert.throws(() => Reflect.construct(Particle,[q]),Array.isArray(q) && q.length===4 ? RangeError : TypeError)
  }
  assert.throws(() => Reflect.construct(Particle,[σ().q,{kind:'wheel'}]),TypeError)
  assert.throws(() => σ().sample({every:0}),RangeError)
})

test('travelling spin matches counterpropagating phases', () => {
  const times = {until:10*tau,every:tau/256}
  const trace = σ(undefined,[2,-3,5]).sample(times)
  const plus = new Photon({t:1,hand:-1,x:1,y:0,z:-1}).sample(times)
  const minus = new Photon({t:-1,hand:1,x:1,y:0,z:1}).sample(times)
  assert.equal(trace.length,2561)
  assert.equal(plus.length,trace.length)
  assert.equal(minus.length,trace.length)
  assert.notDeepEqual(plus.at(-1)!.site,minus.at(-1)!.site)
  assert.ok(distance(trace[0].arrow,trace[128].arrow)>1.99)
  for (const [i,s] of trace.entries()) {
    assert.deepEqual(s.site,[2,-3+s.t,5])
    near(Math.hypot(...s.arrow),1)
    const [a,b] = standing_wave(plus[i],minus[i])
    assert.ok(distance(s.arrow,a)<1e-12)
    assert.ok(distance(a,b.map(v => -v))<1e-12)
  }
  // Reversing the second hand preserves the starting phase only.
  const wrong = new Photon({t:-1,hand:-1,x:1,y:0,z:1}).sample({until:Math.PI/2})
  assert.ok(distance(standing_wave(plus[64],wrong.at(-1)!)[0],trace[64].arrow)>1)
})

test('fixed-site photon pairs in catalogue order', () => {
  function unpack(q: readonly number[]) {
    const [sign,x,y,z] = q.map(v => v/2)
    const d = [x,y,z].map(v => sign*(1-v*v))
    const [i,j,k] = d
    const diff = [y*k-z*j,z*i-x*k,x*j-y*i]
    const a = [x,y,z].map((v,n) => (v+diff[n])/2)
    const b = [x,y,z].map((v,n) => (v-diff[n])/2)
    return {d,a,b}
  }
  const rows = CATALOGUE.slice(48,72).map(unpack)
  const matches: Record<string,number[]> = {}
  for (const [i,{d,a,b}] of rows.entries()) {
    for (let j=i+1;j<rows.length;j++) {
      const {d:e,a:c,b:f} = rows[j]
      const first = a.map((v,n) => v+c[n])
      const second = b.map((v,n) => v+f[n])
      if (first.some(Boolean) && first.every((v,n) => v===-second[n])) {
        assert.ok(d.every((v,n) => v===-e[n]))
        matches[[i+49,j+49].join(',')] = first
      }
    }
  }
  assert.equal(Object.keys(matches).length,12)
  assert.deepEqual(Object.fromEntries(Object.entries(matches).filter(([,a]) => a[1]===0)),{
    '57,63':[1,0,1], '59,62':[-1,0,1], '58,64':[-1,0,-1], '60,61':[1,0,-1],
  })
})

test('separate contacts recover each phase', () => {
  const energy = Math.PI/2
  for (const s of σ(undefined,undefined,energy).sample({until:4,every:.5})) {
    const d = s.t+.5
    const p = new Photon({hand:-1,t:1,position:[0,-d,0],energy})
    const q = new Photon({hand:1,t:-1,x:1,y:0,z:1,position:[0,d,0],energy})
    const hit = overlap(p,q)
    assert.ok(distance(s.frame.slice(1),hit.first.map(v => v/Math.SQRT2))<1e-12)
    assert.ok(distance(hit.first,hit.second.map(v => -v))<1e-12)
  }
})

test('optical readout follows spin', () => {
  const [a,b] = σ(undefined,undefined,2).sample({until:Math.PI/8})
  assert.deepEqual([...a.Q],[2,2,0,0])
  assert.deepEqual([...a.angles],[0,0,90,90])
  assert.equal(b.E,2)
  assert.deepEqual(b.arrow,b.frame.slice(1).map(x => 2*x))
  b.angles.forEach((value,i) => near(value,[0,45,90,45][i]))
})

test('SDK exports the oscillator preparation', t => {
  const html = page(t)
  const body = σ(undefined,[2,-3,5],1.25)
  const samples = body.sample({until:.5,every:.25,html})
  assert.deepEqual(samples,body.sample({until:1,every:.125}).filter((_,i) => i%2===0).slice(0,3))
  const source = readFileSync(html,'utf8')
  assert.ok(!source.includes('<script src='))
  assert.ok(!source.includes('href="/app.css"'))
  const data = snapshot(html)
  assert.equal(data.energy,1.25)
  assert.deepEqual(data.scene.hurwitz,[...body.q])
  assert.deepEqual(data.position,[2,-3,5])
  assert.ok(!('motion' in data.scene))
})
