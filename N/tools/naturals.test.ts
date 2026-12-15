import assert from 'node:assert/strict'
import test from 'node:test'
import { Photon } from './sdk.ts'
import { crossings, naturals, turns } from '../experiments/naturals.ts'
import { prove_return } from './returns.ts'
import { γ } from './symbols.ts'

const tau = 2 * Math.PI

test('first return', () => {
  assert.deepEqual([...naturals(new Photon(), Math.PI)], [0])
  assert.deepEqual([...naturals(new Photon(), tau)], [0,1])
})

test('returns between samples in either direction', () => {
  for (const hand of [-1,1] as const)
    assert.deepEqual([...naturals(new Photon({hand, x:0, y:1, z:-1}), 20)], [0,1,2,3])
})

test('paused and fast', () => {
  assert.deepEqual([...naturals(new Photon({t:0}), 20)], [0])
  assert.deepEqual([...naturals(new Photon({energy:10*tau}), .21)], [0,1,2])
})

test('caller decides when to stop', () => {
  const actions = []
  for (const event of turns(γ())) {
    actions.push(event.t)
    if (actions.length === 4) break
  }
  assert.equal(actions.length, 4)
  actions.forEach((t,i) => assert.ok((i+1)*tau <= t && t < (i+1)*tau+1))
})

test('split run retains fractional turn', () => {
  const split = 2.75*tau
  const first = γ().sample({until:split, every:.31})
  const second = γ().sample({start:split, until:3.25*tau, every:.27})
  assert.equal([...crossings(first)].length, 2)
  assert.equal([...crossings(second)].length, 3)
  assert.equal([...crossings([...first,...second])].length, 6)
})

test('repeated observations cannot trigger another crossing', () => {
  const arrows = [[1,0,0],[1,0,1],[0,0,1],[-1,0,1],[-1,0,0],[-1,0,-1],[0,0,-1],[1,0,-1],[1,0,0]]
  const path = arrows.flatMap(arrow => Array.from({length:3}, () => ({arrow})))
  const events = [...crossings(path)]
  assert.equal(events.length, 1)
  assert.equal(events[0], path.at(-3))
})

test('observed counts match exact free pair witness', () => {
  const pair = [γ(undefined, undefined, 2), γ(undefined, [1,0,0], 3)]
  const proof = prove_return(...pair)
  assert.ok(proof)
  const actual = pair.map(p => BigInt([...naturals(p, Number(proof.duration_over_tau)*tau)].at(-1)!))
  assert.deepEqual(actual, proof.turns)
})

test('frozen and reverse', () => {
  assert.deepEqual([...naturals(γ([0,-1,0,-1]))], [0])
  assert.deepEqual([...naturals(γ([1,0,1,0]))], [0])
  assert.deepEqual([...naturals(γ([-1,-1,0,-1]), 20)], [0,1,2,3])
})
