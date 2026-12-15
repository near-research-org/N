import test from 'node:test'
import assert from 'node:assert/strict'
import { graph, connections } from './graph.ts'
import { act, dual, equal, evolve, format, identity, compare, operations } from './runtime.ts'
import { observe } from './observations.ts'

function def(id: string, op: string, ...inputs: string[]) {
  return { id, op, inputs }
}

test('the positive leaf comes from interaction, with no external sources', () => {
  const g = graph()
  assert.equal(g.evaluate('identity'), identity)
  assert.deepEqual(g.inspect('identity').inputs, ['⊥', '⊥'])
  assert.ok(equal(dual(identity), g.evaluate('⊥')))
  assert.deepEqual([...operations.keys()], ['⊥', '↑', '∥', '∘', 'τ', '⊙'])
})

test('interaction runs the right branch first and duality swaps the branches', () => {
  const g = graph([def('ab', '∘', 'lift', 'step')])
  const s = g.evaluate('ab')
  assert.equal(format(act(s, identity)), '↑(tick(positive))')
  assert.equal(format(dual(s)), '∘(tick(⊥), ↑(⊥))')
  assert.ok(equal(dual(dual(s)), s))
  assert.equal(format(evolve(s)), '∘(↑(tick(positive)), tick×2(positive))')
  assert.ok(!equal(g.evaluate('tickLift'), g.evaluate('evolveLift')))
})

test('one point can supply two inputs without losing either connection', () => {
  const g = graph([def('same', '∥', 'lift', 'lift'), def('both', '𝒩', 'same', 'lift'),
    def('sameStep', 'both', 'step'), def('expected', '∥', 'step', 'step')])
  assert.ok(equal(g.evaluate('sameStep'), g.evaluate('expected')))
  const points = connections(g.point('sameStep'))
  assert.deepEqual(points[0].inputs, ['step', 'step'])
  assert.equal(points.length, 4)
  assert.equal(g.evaluate('sameStep').nodes, 5)
  assert.equal(new Set(points.map(p => p.id)).size, points.length)
  const both = g.inspect('both')
  assert.ok('params' in both)
  assert.deepEqual(both.params, ['lift'])
})

test('open inputs are substituted together and in order', () => {
  const g = graph([
    def('a', '∘', 'lift', 'step'), def('rule', '𝒩', 'a', 'step', 'lift'),
    def('b', 'rule', 'lift', 'step'), def('c', '∘', 'step', 'lift'),
  ])
  assert.ok(equal(g.evaluate('b'), g.evaluate('c')))
  assert.ok(!equal(g.evaluate('a'), g.evaluate('b')))
  assert.throws(() => g.evaluate('rule'), /open rule/)
})

test('invalid graphs fail with actionable diagnostics', () => {
  const fails = (defs: ReturnType<typeof def>[], error: RegExp) => assert.throws(() => graph(defs).check(), error)
  fails([def('x','∥','lift')], /expected 2 inputs/)
  fails([def('x','↑','missing')], /missing referenced by x/)
  fails([def('x','↑','y'),def('y','τ','x')], /Cycle: x → y → x/)
  fails([def('lift','⊥')], /Duplicate point/)
  fails([def('x','𝒩','lift','step')], /not exposed/)
  fails([def('x','𝒩','firstTurn','lift','identity','⊥')], /not exposed/)
  fails([def('x','turn','step','lift')], /expected 1 input/)
  fails([def('x','𝒩','lift','identity','identity')], /distinct/)
  fails([def('x','lift','step')], /Expected an operation/)
  fails([def('x','τ','turn')], /open rule/)
})

test('diagram coordinates do not alter action, evolution or observations', () => {
  const g = graph([{ ...def('moved','∥','firstTurn','secondTurn'), position: [7,-1,0.5] }])
  assert.deepEqual(connections(g.point('moved'))[0].diagramPin, [7,-1,0.5])
  assert.equal(compare(g.evaluate('photon'), g.evaluate('moved')).sameTree, true)
  assert.deepEqual(observe(g.evaluate('moved')), observe(g.evaluate('photon')))
})

test('action now, stored structure and action after evolution are distinct criteria', () => {
  const { evaluate } = graph()
  const r = compare(identity, evaluate('storedIdentity'))
  assert.equal(r.sameTree, false)
  assert.equal(r.sameAction, true)
  assert.equal(r.sameFutureAction, false)
  assert.deepEqual(r.witness, { input: 'positive', time: 1, outputs: ['tick(positive)', 'tick×2(positive)'] })
  assert.equal(compare(evaluate('step'), evaluate('step')).witness, null)
  assert.equal(compare(evaluate('lift'), evaluate('step')).witness?.time, 0)
})
