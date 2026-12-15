import test from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { Frame, Hurwitz, Particle, Photon } from './sdk.ts'
import { γ, σ, ω, add, library, line } from './symbols.ts'
import { ENERGY, PERIOD } from '../experiments/periodic.ts'
import { distance } from '../experiments/still.ts'
import { near, page, snapshot, tau } from './sdk-test-helpers.ts'

test('fixed trajectory symbols', () => {
  assert.deepEqual(Object.keys(library),['σ','γ','ω','+'])
  assert.throws(() => Object.assign(library,{σ:γ()}),TypeError)
  const a = 1/Math.SQRT2
  for (const [name,start] of [['σ',[1,0,0]],['γ',[-a,0,-a]],['ω',[1,0,0]]] as const) {
    const samples = library[name].sample({until:tau,every:tau})
    assert.equal(samples.length,2)
    assert.deepEqual(samples[0].site,[0,0,0])
    assert.deepEqual(samples[1].site,[0,tau,0])
    for (const s of samples) {
      assert.deepEqual([s.E,s.frame.t],[1,1])
      assert.ok(distance(s.arrow,start)<1e-12)
    }
  }
})

test('plus runs the closed pair', () => {
  assert.equal(add,library['+'])
  for (const a of [0,1]) for (const b of [0,1]) assert.equal(library['+'](a,b),a+b)
  for (const invalid of [-1,2,1.5]) assert.throws(() => add(0,invalid),RangeError)
})

test('the same initial state has one trajectory', () => {
  assert.deepEqual(ω(),library.ω)
  assert.deepEqual(σ(),library.σ)
  assert.deepEqual([...σ().q],[...new Frame(1,1,0,0)])
  for (const [E,site] of [[1,[0,0,0]],[2.3,[1,-3,2]]] as const) {
    const fixed = σ(undefined,[...site],E)
    const alias = ω(undefined,[...site],E)
    assert.deepEqual(fixed._preparation(),alias._preparation())
    const times = {until:tau/E,every:tau/(256*E)}
    const samples = fixed.sample(times)
    assert.equal(samples.length,257)
    assert.deepEqual(samples,alias.sample(times))
    for (const s of samples) assert.deepEqual(s.site,[site[0],site[1]+s.t,site[2]])
  }
})

test('default sigma readings', () => {
  for (const E of [1,2]) {
    const period = tau/E
    const samples = σ(undefined,undefined,E).sample({until:period,every:period/4})
    const expected = [[1,0],[0,1],[-1,0],[0,-1],[1,0]]
    assert.equal(samples.length,expected.length)
    for (const [i,s] of samples.entries()) {
      assert.deepEqual(s.site,[0,s.t,0])
      assert.equal(s.E,E)
      assert.equal(s.frame.t,1)
      near(s.frame.x,expected[i][0])
      assert.ok(s.frame.y===0)
      near(s.frame.z,expected[i][1])
    }
  }
})

test('signed local rate drives spin and travel together', () => {
  for (const make of [γ,σ,ω]) {
    const {x,y,z} = make().q
    for (const rate of [-1,0,1]) {
      const trace = make(new Hurwitz(rate,x,y,z),[3,-2,4],2).sample({until:1.25,every:.125})
      for (const [i,s] of trace.entries()) {
        const time = rate*i*.125
        assert.deepEqual(s.site,[3,-2+time,4])
        const c = Math.cos(2*time), sin = Math.sin(2*time)
        near(s.frame.x,x*c-z*sin)
        near(s.frame.z,z*c+x*sin)
      }
    }
  }
})

test('every label accepts the same Hurwitz input', () => {
  for (const q of [γ().q,σ().q,new Hurwitz(-1,3,0,4),new Hurwitz(.5,-.5,.5,1.5)]) {
    const bodies = [γ,σ,ω].map(make => make(q,[1,2,3],2.5))
    for (const body of bodies) {
      assert.equal(body.constructor,Particle)
      assert.deepEqual(body._preparation(),{hurwitz:q,position:[1,2,3],energy:2.5})
    }
    const traces = bodies.map(body => body.sample({until:3.5,every:.125}))
    assert.deepEqual([...traces[0][0].frame],[...q])
    assert.deepEqual(traces[0],traces[1])
    assert.deepEqual(traces[0],traces[2])
  }
  assert.throws(() => Reflect.apply(γ,undefined,[{h:1}]),TypeError)
  assert.throws(() => new Hurwitz(-2.5,3,0,4),RangeError)
})

test('gamma matches the SDK photon', () => {
  assert.deepEqual(γ(),library.γ)
  assert.deepEqual(γ().q,new Hurwitz(1,-1,0,-1))
  for (const q of [γ().q,new Hurwitz(-1,0,1,-1),new Hurwitz(1,1,-1,0)]) {
    const opts = {until:4,every:.125,start:-.25}
    const readings = γ(q,[2,3,4],2).sample(opts)
    const {t,x,y,z} = q
    const reference = new Photon({t,x,y,z,position:[2,3,4],energy:2}).sample(opts)
    assert.equal(readings.length,reference.length)
    for (const [i,a] of readings.entries()) {
      const b = reference[i]
      assert.deepEqual([a.site,a.t,a.E],[b.site,b.t,b.E])
      assert.deepEqual(a.Q,b.Q)
    }
  }
})

test('line from a travelling spin', () => {
  const samples = σ(undefined,[2,0,1],2).sample({until:Math.PI,every:Math.PI/4})
  for (const [i,s] of samples.entries()) {
    assert.deepEqual(s.site,[2,s.t,1])
    const expected = [0,1,null,-1,0][i]
    if (expected===null) assert.equal(line(s),null)
    else near(line(s),expected)
  }
})

test('line recovers coordinates on both sides of the pole', () => {
  const sample = σ().sample({until:0})[0]
  for (const t of [-1e9,-2,-.25,0,.25,2,1e9]) {
    const d = 1+t*t
    const value = line({...sample,frame:new Frame(1,(1-t*t)/d,0,2*t/d)})
    assert.ok(value!==null && Math.abs(value-t)<=1e-9*Math.max(Math.abs(value),Math.abs(t)))
  }
})

test('default photon and gamma have identical exports', t => {
  const html = page(t)
  new Photon().sample({until:0,html})
  const original = readFileSync(html)
  γ().sample({until:0,html})
  assert.deepEqual(readFileSync(html),original)
})

test('offline titles and embedded symbol library', t => {
  const html = page(t)
  for (const [name,symbol] of Object.entries(library)) {
    if (typeof symbol==='function') symbol.export(html)
    else symbol.sample({until:0,html})
    assert.ok(readFileSync(html,'utf8').includes(`<title>${name}</title>`))
    const data = snapshot(html)
    assert.equal(data.scene.title,name)
    assert.deepEqual(data.library.map((item: {label:string}) => item.label),Object.keys(library))
    for (const item of data.library) {
      const label: keyof typeof library = item.label
      assert.equal('run' in item,label!==name)
      const run = item.run ?? data
      assert.equal(run.scene.title,label)
      assert.equal(run.start,0)
      if (label==='+') {
        const cases = run.experiments
        assert.deepEqual(cases.map((c: {label:string}) => c.label),['0 + 1','0 + 0','1 + 0','1 + 1'])
        for (const trial of cases) {
          assert.equal(trial.duration,3*PERIOD)
          assert.equal(trial.driver,'overlap')
          assert.deepEqual(trial.incoming.map((p: {energy:number}) => p.energy),[ENERGY,ENERGY])
        }
        continue
      }
      assert.equal(run.energy,1)
      assert.deepEqual(run.position,[0,0,0])
      assert.ok(!('hand' in run))
      assert.deepEqual(run.scene,{kind:'primeWave',id:'hurwitz',title:label,hurwitz:[...library[label].q]})
    }
  }
})
