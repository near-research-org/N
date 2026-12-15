import test from 'node:test'
import assert from 'node:assert/strict'
import { flipper } from '../experiments/feedback.ts'
import { near } from './sdk-test-helpers.ts'

test('feedback round trip restores the caller’s memory', () => {
  const ram = Uint8Array.of(1,43)
  const [start,out,turn,back,end] = flipper(ram,{until:2,every:.5})
  assert.deepEqual(start.motion,end.motion)
  assert.deepEqual([start.bit,out.bit,turn.bit,back.bit,end.bit],[1,1,0,0,1])
  assert.deepEqual(out.motion.site,back.motion.site)
  assert.deepEqual(out.motion.arrow,back.motion.arrow)
  near(out.motion.frame.x,-Math.SQRT2)
  near(out.motion.frame.z,0)
  assert.equal(out.motion.frame.t,-back.motion.frame.t)
  near(turn.motion.frame.z,1)
  assert.deepEqual(turn.motion.site,[0,-1,0])
  assert.deepEqual(ram,Uint8Array.of(1,43))
})

function observeMemory(set: (target: Uint8Array, key: string | symbol, value: number) => boolean) {
  return new Proxy(Uint8Array.of(1), {get: (target,key) => Reflect.get(target,key), set})
}

test('blocking writes keeps free motion', () => {
  const live = flipper(Uint8Array.of(1),{until:2,every:1})
  const held = flipper(observeMemory(() => true),{until:2,every:1})
  assert.deepEqual(live[1].motion.arrow,held[1].motion.arrow)
  assert.deepEqual(live[1].motion.site,held[1].motion.site)
  assert.deepEqual(held.map(s => s.bit),[1,1,1])
  const end = held.at(-1)!.motion
  assert.deepEqual(end.site,[0,-2,0])
  near(end.frame.x,1)
  near(end.frame.z,1)
})

test('crossings between observations still write the bit', () => {
  const writes: number[] = []
  const ram = observeMemory((target,key,value) => {
    writes.push(value)
    return Reflect.set(target,key,value)
  })
  const [start,end] = flipper(ram,{E:Math.PI,until:1.75,every:5})
  assert.deepEqual(writes,[0,1,0])
  assert.equal(ram[0],end.bit)
  assert.equal(end.motion.t,-.25)
  assert.equal(start.bit,1)
})

test('slow spin waits for direction', () => {
  const ram = Uint8Array.of(0)
  const [a,b,c] = flipper(ram,{E:Math.PI/4,until:2,every:1})
  assert.deepEqual([a.bit,b.bit,c.bit],[0,0,1])
  assert.equal(ram[0],1)
  near(c.motion.frame.z,-1)
})

test('feedback rejects invalid memory and timing', () => {
  for (const ram of [new Uint8Array(),Uint8Array.of(2),Object.freeze([1])]) {
    assert.throws(() => Reflect.apply(flipper,undefined,[ram]),TypeError)
  }
  for (const config of [{E:0},{until:-1},{every:0},{every:NaN}]) {
    assert.throws(() => flipper(Uint8Array.of(1),config),RangeError)
  }
})
