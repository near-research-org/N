import assert from 'node:assert/strict'
import test from 'node:test'
import { Fraction } from './fraction.ts'
import { Particle, Photon } from './sdk.ts'
import { prove_return, Return } from './returns.ts'
import { γ, σ, ω } from './symbols.ts'

test('binary numbers preserve exact values, including subnormals', () => {
  assert.equal(String(new Fraction(0.1)), '3602879701896397/36028797018963968')
  assert.equal(String(new Fraction('1e-1')), '1/10')
  for (const x of [0, -0.1, Number.MIN_VALUE, Number.MAX_VALUE]) assert.equal(Number(new Fraction(x)), x)
  assert.equal(new Fraction(-7, 3).floor(), -3n)
  assert.ok(new Fraction(-7, 3).mod(1).eq(new Fraction(2, 3)))
})

test('one turn is a translation without sampling', t => {
  t.mock.method(Particle.prototype, 'sample', () => assert.fail('Numerical sampling'))
  const proof = prove_return(γ())
  assert.ok(proof.duration_over_tau.eq(1))
  assert.deepEqual(proof.turns, [1n])
  assert.deepEqual(proof.shift_over_tau.map(String), ['0','1','0'])
  assert.ok(proof.verifies(γ(undefined, [5,-200,9])))
  assert.ok(!new Return(proof.duration_over_tau, Array(3).fill(new Fraction(0)), proof.turns).verifies(γ()))
  assert.ok(!new Return(proof.duration_over_tau, proof.shift_over_tau, [2n]).verifies(γ()))
  assert.throws(() => proof.repeat(0))
  assert.throws(() => prove_return())
})

test('two frequencies, one common shift', () => {
  const pair = [γ(undefined, undefined, 2), γ(undefined, [1,0,0], 3)]
  const proof = prove_return(...pair)
  assert.ok(proof && proof.verifies(...pair))
  assert.deepEqual(proof.turns, [2n,3n])
  assert.ok(proof.duration_over_tau.eq(1))
  assert.deepEqual(proof.shift_over_tau.map(String), ['0','1','0'])
  assert.ok(!proof.verifies(pair[0], γ(undefined, undefined, 4)))
  assert.equal(prove_return(pair[0], γ([-1,-1,0,-1], undefined, 3)), null)
  assert.equal(prove_return(γ(), γ([1,0,1,1])), null)
})

test('fractional periods and reversed rate', () => {
  const proof = prove_return(σ(undefined, undefined, 4), ω(undefined, undefined, 6))
  assert.ok(proof)
  assert.ok(proof.duration_over_tau.eq(0.5))
  assert.deepEqual(proof.shift_over_tau.map(String), ['0','1/2','0'])
  assert.deepEqual(proof.turns, [2n,3n])
  const backward = prove_return(γ([-1,0,1,1], undefined, 3))
  assert.deepEqual(backward.turns, [-1n])
  assert.deepEqual(backward.shift_over_tau.map(String), ['-1/3','0','0'])
})

test('stationary bodies complete no turns', () => {
  for (const q of [[0,1,0,0],[1,0,4,0],[1,0,0,0]] as const) {
    const proof = prove_return(new Particle([...q]))
    assert.deepEqual(proof.turns, [0n])
    assert.deepEqual(proof.shift_over_tau.map(String), ['0','0','0'])
    assert.ok(proof.verifies(new Particle([...q])))
  }
})

test('return law matches independent observations at other phases', () => {
  const position = [1.5,-2,5] as const
  for (const body of [γ(), σ(undefined, undefined, 2), γ([1,1,2,0]), γ([-1,0,1,1]),
    ω([.5,1.5,.5,-.5], undefined, 1.5), new Photon({t:-.5, hand:1})]) {
    const proof = prove_return(body)
    assert.ok(proof.verifies(body))
    const period = 2 * Math.PI * Number(proof.duration_over_tau)
    for (const start of [-1.13,.22,4.52]) {
      const p = body instanceof Particle ? new Particle(body.q, [...position], body.E)
        : new Photon({t:body.t, hand:body.hand, position:[...position]})
      const [a,b] = p.sample({start, until:period, every:period})
      assert.ok(Math.hypot(...a.arrow.map((x,i) => x - b.arrow[i])) < 1e-12)
      a.site.forEach((x,i) => assert.ok(Math.abs(b.site[i] - x - 2 * Math.PI * Number(proof.shift_over_tau[i])) < 1e-7))
    }
  }
})

test('exact frequency ratios retain turn counts beyond safe integer precision', () => {
  const pair = [γ(undefined, undefined, 0.1), γ()]
  const proof = prove_return(...pair)
  assert.ok(proof && proof.verifies(...pair))
  assert.deepEqual(proof.turns, [3602879701896397n, 36028797018963968n])
  const count = 2n ** 80n + 1n
  assert.ok(proof.repeat(count).verifies(...pair))
  assert.equal(proof.repeat(count).turns[0], 3602879701896397n * count)
})
