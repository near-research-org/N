import assert from 'node:assert/strict'
import {test} from 'node:test'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {run_io} from './hardware.ts'
import {EncounterTrial} from './encounters.ts'
import {ENERGY, PERIOD, check_bracket, export_html, half_adder, residual, run} from '../experiments/periodic.ts'

function dist(a:number[], b:number[]) {
  return Math.hypot(...a.map((x,i)=>x-b[i]))
}

test('one continuous run per input',()=>{
  assert.ok(check_bracket())
  for (const a of [0n,1n]) for (const b of [0n,1n]) {
    const writes: [number,bigint][] = []
    const words = new BigUint64Array([a,b,99n,0n])
    const [start,...states] = run(words,{on_write:(i,value)=>writes.push([i,value])})
    assert.equal(states.length,10)
    assert.deepEqual(writes,Array(10).fill([2,a+b]))
    assert.deepEqual([...words],[a,b,a+b,10n])
    for (const state of states) assert.ok(residual(start,state)<1e-8)
  }
})

test('motion and contact between returns',()=>{
  for (const a of [0n,1n]) {
    const words = new BigUint64Array([a,0n,99n,0n])
    const frames = [...run_io(half_adder(words),{steps:101,interval:PERIOD/101,refinement:2})]
    assert.equal(words[2],a)
    assert.equal(words[3],1n)
    assert.ok(frames.some(([p])=>dist(p.site,frames[0][0].site)>.1))
    for (const [p,q] of frames) {
      assert.ok(dist(p.site,q.site)>2)
      assert.ok(dist(p.site,q.site)<p.energy+q.energy)
      assert.ok(dist(p.direction,q.direction.map(x=>-x))<1e-9)
      assert.ok(Math.abs(p.energy-ENERGY)<5e-8)
      assert.ok(Math.abs(q.energy-ENERGY)<5e-8)
    }
  }
})

test('detuning preserves output but breaks return',()=>{
  const words = new BigUint64Array([0n,1n,99n,0n])
  const [start,one,two] = run(words,{cycles:2,energy:ENERGY+.01})
  assert.deepEqual([...words],[0n,1n,1n,2n])
  assert.ok(residual(start,one)>.01)
  assert.ok(residual(start,two)>.03)
})

test('level one is near but does not close',()=>{
  const words = new BigUint64Array([1n,1n,0n,0n])
  const [start,end] = run(words,{cycles:1,energy:Math.E})
  assert.deepEqual([...words],[1n,1n,2n,1n])
  assert.ok(Math.abs(dist(start[0].site,end[0].site)-.0661097124)<5e-8)
})

test('free flight cannot close or add both inputs',()=>{
  const outputs = []
  for (const b of [0n,1n]) {
    const words = new BigUint64Array([0n,b,99n,0n])
    const pair = half_adder(words)
    const free = new EncounterTrial(pair.label,pair.first,pair.second,{...pair,driver:'free'})
    const states = [...run_io(free,{steps:128,interval:PERIOD/128})]
    assert.ok(Math.abs(residual(states[0],states.at(-1)!)-PERIOD)<5e-7)
    outputs.push(words[2])
  }
  assert.equal(outputs[0],outputs[1])
})

test('viewer exports launch data without host operations',t=>{
  const folder = mkdtempSync(join(tmpdir(),'periodic-'))
  t.after(()=>rmSync(folder,{recursive:true,force:true}))
  const text = readFileSync(export_html(join(folder,'periodic.html')),'utf8')
  assert.match(text,/"driver":"overlap"/)
  assert.doesNotMatch(text,/increment_word|spin_crossing/)
})
