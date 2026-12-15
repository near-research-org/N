import { test } from 'node:test'
import assert from 'node:assert/strict'
import { arm_reference, increment_portable, increment_word, supported } from './arm_reference.ts'

function checkPulse(increment: typeof increment_portable) {
  const words = new BigUint64Array([77n, (1n<<64n)-1n, 88n])
  assert.equal(increment(words,1), 0n)
  assert.equal(increment(words,1), 1n)
  assert.deepEqual([...words], [77n,1n,88n])
  words[1] = 1n<<63n
  assert.equal(increment(words.subarray(1),0), (1n<<63n)+1n)
}

test('native ARM pulse and arithmetic reference', {skip: !supported()}, () => {
  checkPulse(increment_word)
  assert.equal(arm_reference([1,1,0]), 2)
  for (const ones of [15,16]) {
    const bits = Array.from({length:30}, (_,i) => Number(i<ones))
    assert.equal(arm_reference(bits), Number(ones>15))
  }
})

test('portable pulse wraps exactly one word', () => checkPulse(increment_portable))

test('buffer and index validation', () => {
  const words = new BigUint64Array([1n,2n,3n])
  for (const index of [-1,3]) assert.throws(() => increment_word(words,index), RangeError)
  assert.throws(() => increment_word(words,1.5), TypeError)
  for (const invalid of [words.buffer, new Uint32Array(words.buffer), new DataView(words.buffer,1,8)])
    assert.throws(() => increment_word(invalid,0), TypeError)
  assert.throws(() => new BigUint64Array(words.buffer,1,1), RangeError)
  assert.deepEqual([...words], [1n,2n,3n])
  assert.throws(() => arm_reference([1,0]), RangeError)
  assert.throws(() => arm_reference([1,0,2]), RangeError)
})
