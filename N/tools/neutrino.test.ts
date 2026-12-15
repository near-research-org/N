import test from 'node:test'
import assert from 'node:assert/strict'
import { beam, massSquared, minBeamEnergy, percentages, primeRow } from '../renderer/src/neutrino.ts'
import { neutrinoView } from '../renderer/src/neutrino-view.ts'
import { initialCamera } from '../renderer/src/flight.ts'

const sources = [0,1,2] as const
const near = (x: number,y: number) => assert.ok(Math.abs(x-y)<1e-11, x+' ≠ '+y)
const sum = (numbers: readonly number[]) => numbers.reduce((a,b)=>a+b,0)

test('all six antipodal norm-three labels prepare exactly their own flavour', () => {
  for (const anti of [false,true]) for (const a of sources) {
    const row = primeRow(a,anti)
    assert.deepEqual(row,[0,1,2,3].map(i=>(anti ? .5 : -.5)*(i===a+1 ? 3 : 1)))
    assert.equal(sum(row.map(x=>x*x)),3)
    const p = beam(a,anti,1).probabilities(0)
    sources.forEach(b=>near(p[b],Number(a===b)))
  }
})

test('vacuum evolution preserves probability and reverses transitions under conjugation', () => {
  for (const time of [0,.37,2,3.689,7.2,16]) for (const energy of [minBeamEnergy,.1,1,10]) {
    const nu = sources.map(i=>beam(i,false,energy).probabilities(time))
    const anti = sources.map(i=>beam(i,true,energy).probabilities(time))
    for (const p of [...nu,...anti]) {
      near(sum(p),1)
      assert.ok(p.every(x=>x>=0))
      near(sum(percentages(p).map(Number)),100)
    }
    for (const a of sources) for (const b of sources) near(nu[a][b],anti[b][a])
  }
  assert.deepEqual(percentages(beam(1,false,1).probabilities(4)),['5.8','1.0','93.2'])
  assert.deepEqual(percentages(beam(1,true,1).probabilities(4)),['3.1','1.0','95.9'])
})

test('electron survival agrees with the scalar vacuum formula in the displayed units', () => {
  // The null mode carries 2/3 of the electron weight. Resolve the remaining
  // third from the electron diagonal Hₑₑ=44 independently of the projectors.
  const gap = Math.sqrt(1854736)
  const w3 = (44-(1444-gap)/6)/gap
  const weights = [2/3,1/3-w3,w3]
  near(sum(massSquared.map(Math.sqrt)),.059005)
  for (const time of [.5,2,6.9,13]) {
    let expected = 1
    for (const i of sources) for (let j=0;j<i;j++) {
      const phase = (massSquared[i]-massSquared[j])*time*1e40/(4*1.22089e9*1.22089e28)
      expected -= 4*weights[i]*weights[j]*Math.sin(phase)**2
    }
    near(beam(0,false,1).probabilities(time)[0],expected)
  }
})

test('scaling energy and flight time together leaves all three amplitudes unchanged', () => {
  for (const anti of [false,true]) for (const source of sources) {
    const a = beam(source,anti,1).amplitudes(2)
    const b = beam(source,anti,2).amplitudes(4)
    assert.deepEqual(a,b)
  }
  for (const energy of [0,-1,minBeamEnergy/2,Infinity,NaN])
    assert.throws(()=>beam(1,false,energy),RangeError)
})

test('the three needles share one moving origin and their squared weights reproduce the readout', () => {
  const camera = initialCamera({kind:'neutrino'})
  assert.equal(camera.target,'neutrino')
  const frame = (source: typeof sources[number],anti: boolean,time: number)=>neutrinoView(beam(source,anti,1),time,camera,1280,720)
  const axes = sources.map(i=>{
    const {target} = frame(i,false,0)
    const opposite = frame(i,true,0).target
    near(Math.cos(target.angle-opposite.angle),-1)
    near(target.length,opposite.length)
    return target
  })
  for (const i of sources) {
    const next = axes[(i+1)%3]
    near(Math.cos(axes[i].angle-next.angle),-.5)
    near(axes[i].length,next.length)
  }
  const {view,traces} = frame(1,false,4)
  assert.deepEqual(view.current,view.project([0,4,0]))
  assert.notDeepEqual(view.current,view.origin)
  const probabilities = beam(1,false,1).probabilities(4)
  for (const i of sources) {
    const tip = traces[i][0]
    near(tip.weight**2,probabilities[i])
    near(Math.hypot(tip.x-view.current.x,tip.y-view.current.y),axes[i].length*tip.weight)
    const last = traces[i].at(-1)
    assert.ok(last)
    near(last.weight,Number(i===1))
  }
})
