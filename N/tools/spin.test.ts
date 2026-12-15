import assert from 'node:assert/strict'
import {test} from 'node:test'
import {arm_reference, supported} from './arm_reference.ts'
import {measure_encounters} from './encounters.ts'
import {DURATION, adder, run, vote} from '../experiments/spin.ts'

function dist(a: readonly number[], b: readonly number[]) {
  return Math.hypot(...a.map((x,i)=>x-b[i]))
}

test('adder and no-interaction control',()=>{
  const inputs = Array.from({length:8},(_,i)=>[i>>2,(i>>1)&1,i&1] as const)
  const cases = inputs.map(bits=>adder(...bits))
  for (const trial of cases) {
    const particles = [trial.first,trial.second,...trial.others]
    assert.deepEqual(particles.at(-1),cases[0].others.at(-1))
    for (const [i,p] of particles.entries()) {
      for (const q of particles.slice(i+1)) assert.ok(dist(p.position,q.position)>p.E+q.E)
    }
  }
  const coarse = measure_encounters(cases,{duration:DURATION})
  const fine = measure_encounters(cases,{duration:DURATION,refinement:2})
  for (const [i,bits] of inputs.entries()) {
    const {outputs,rays} = coarse[i]
    const value = 2*outputs.carry+outputs.sum
    assert.equal(value,bits[0]+bits[1]+bits[2])
    assert.deepEqual(outputs,fine[i].outputs)
    if (supported()) assert.equal(value,arm_reference(bits))
    assert.ok(Math.min(...rays[3].arrow.slice(0,2).map(Math.abs))>.2)
    assert.ok(Math.abs(rays.reduce((sum,r)=>sum+r.energy,0)-4)<5e-7)
    for (const [j,r] of rays.entries()) {
      for (const key of ['arrow','site','direction'] as const)
        assert.ok(dist(r[key],fine[i].rays[j][key])<1e-6)
    }
  }
  const free = measure_encounters(cases.map(c=>({...c,driver:'free'})),{duration:DURATION})
  for (const result of free) assert.deepEqual(result.rays[3].arrow,free[0].rays[3].arrow)
})

test('words change only at output',()=>{
  const words = new BigUint64Array([1n,1n,0n,42n])
  run(words)
  assert.deepEqual([...words],[1n,1n,0n,2n])
})

test('vote threshold',()=>{
  for (const count of [15,16]) {
    const bits = Array.from({length:30},(_,i)=>Number(i<count))
    const words = BigUint64Array.from([...bits,42],BigInt)
    run(words,{refinement:.04})
    assert.equal(words[30],BigInt(count>15))
    if (supported()) assert.equal(Number(words[30]),arm_reference(bits))
  }
})

test('invalid bits and word counts are rejected',()=>{
  assert.throws(()=>adder(1,2,1),RangeError)
  assert.throws(()=>vote(Array(29).fill(1)),RangeError)
  assert.throws(()=>run(new BigUint64Array(3)),RangeError)
})
