import assert from 'node:assert/strict'
import test from 'node:test'
import { increment, run, returns_with_memory } from '../experiments/memory.ts'
import { prove_return } from './returns.ts'
import { γ } from './symbols.ts'

const tau = 2 * Math.PI

test('successive runs add to existing memory', () => {
  const memory = [0]
  assert.deepEqual([...run(γ(), memory, tau/2)], [])
  assert.deepEqual([...run(γ(), memory, 2*tau)], [1n,2n])
  assert.deepEqual([...run(γ(), memory, 3*tau)], [3n,4n,5n])
  assert.deepEqual(memory, [5])
})

test('carries without wrapping', () => {
  const memory = [254]
  assert.deepEqual([...run(γ(), memory, 3*tau)], [255n,256n,257n])
  assert.deepEqual(memory, [1,1])
  for (const width of [2,8,32]) {
    const bytes = Array(width).fill(255)
    increment(bytes)
    assert.deepEqual(bytes, [...Array(width).fill(0),1])
  }
})

test('run and return agree in both directions', () => {
  for (const rate of [-1,1]) {
    const body = γ([rate,-1,0,-1], undefined, 2)
    const once = prove_return(body)
    const observed = [...run(body, [10], 2*tau)]
    assert.deepEqual(observed, [11n,12n,13n,14n])
    observed.forEach((value,i) => {
      const proof = once.repeat(i+1)
      assert.ok(!returns_with_memory(proof, body))
      assert.ok(returns_with_memory(proof, body, value-10n))
    })
  }
})

test('stopped clock keeps the count', () => {
  const memory = [9], body = γ([0,-1,0,-1])
  assert.deepEqual([...run(body, memory)], [])
  assert.equal(memory[0], 9)
  assert.ok(returns_with_memory(prove_return(body), body))
})

test('correct count alone does not prove return', () => {
  assert.ok(!returns_with_memory(prove_return(γ()).repeat(2), γ(undefined, undefined, 3), 2))
})
