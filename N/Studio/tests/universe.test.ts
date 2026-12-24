import assert from 'node:assert/strict'
import { test } from 'node:test'
import { translateName, translateSymbol } from '../src/lib/domain-lens.ts'
import { parseSource } from '../src/lib/language.ts'
import { createParticle, currentParticleSymbol, PAIR_COMPOSITE_SYMBOL } from '../src/lib/lattice.ts'
import { advanceRun, createSetup, currentFrame, newSetup, resetRun, sealRun, type SimTimeline } from '../src/lib/simulation-run.ts'
import { describeUniverse, ISOLATED_SOURCE, MIXED_PRIME_SOURCE, parseUniverse } from '../src/lib/universe.ts'

function forward(run: SimTimeline, count: number) {
  for (let i = 0; i < count; i++) run = advanceRun(run, 1)
  return run
}

test('Start and the first step both seal the seed. Rewind and reset never unlock it', () => {
  const rays = parseUniverse(MIXED_PRIME_SOURCE)
  const draft = createSetup(rays)
  const start = sealRun(draft)
  assert.ok(start.initial)
  assert.equal(sealRun(start), start)
  assert.equal(start.tick, 0)
  const one = advanceRun(draft, 1)
  assert.deepEqual(one, advanceRun(start, 1))
  rays[0].ix = 100
  rays[0].pol[0] = 0
  assert.deepEqual(start.initial.particles, parseUniverse(MIXED_PRIME_SOURCE))
  const back = advanceRun(one, -1)
  assert.equal(back.tick, 0)
  assert.equal(back.initial, one.initial)
  assert.equal(currentFrame(advanceRun(back, 1)), currentFrame(one))

  const late = forward(start, 515)
  assert.equal(late.tick, 515)
  assert.ok(late.frames.length < late.tick)
  assert.deepEqual(resetRun(late), start)
  assert.deepEqual(currentFrame(forward(resetRun(late), 515)), currentFrame(late))
  const copy = newSetup(late)
  assert.equal(copy.initial, null)
  assert.equal(copy.tick, 0)
  assert.deepEqual(currentFrame(copy).particles, parseUniverse(MIXED_PRIME_SOURCE))
  currentFrame(copy).particles[0].basePol[0] = 0
  assert.deepEqual(start.initial.particles, parseUniverse(MIXED_PRIME_SOURCE))
})

test('the declaration gives initial data only and cannot be rotated as a cyclic carrier', () => {
  assert.throws(() => parseUniverse(MIXED_PRIME_SOURCE + '\nthen add τ on Red at (0, 0, 0)'))
  assert.throws(() => parseUniverse(ISOLATED_SOURCE + '\n' + MIXED_PRIME_SOURCE))
  assert.throws(() => parseUniverse(ISOLATED_SOURCE.replace('-1', '9007199254740992')))
  assert.deepEqual(parseSource(MIXED_PRIME_SOURCE, 'backward').blocks, [])
  const [a, b] = parseUniverse(MIXED_PRIME_SOURCE)
  assert.deepEqual(parseUniverse(describeUniverse([b, a], 'ordered')!), [a, b])
  assert.equal(describeUniverse([{ ...a, singletSplit: [] }, b], 'hidden'), null)
})

function observe(run: SimTimeline) {
  const pair = currentFrame(run).particles.filter(p => p.id <= 2).sort((a, b) => a.id - b.id)
  const symbols = pair.map(p => currentParticleSymbol(p)!)
  const key = PAIR_COMPOSITE_SYMBOL[symbols.join('+')]
  assert.equal(translateName(key, '', 'math'), 'Mixed Prime')
  assert.equal(translateSymbol(key, 'math'), 'ℙ₁¹')
  return {
    pair: symbols.map(s => translateSymbol(s, 'math')).join(' + '),
    sites: pair.map(p => [p.ix, p.iy, p.iz]),
  }
}

test('the same Mixed Prime phase can occur at different sites', () => {
  const run = sealRun(createSetup(parseUniverse(MIXED_PRIME_SOURCE)))
  const trace = [6, 7, 8, 9, 10].map(t => observe(forward(run, t)))
  assert.deepEqual(trace.map(f => f.pair), ['π + ι', 'ι′ + π', 'τ + ι′', 'ι + τ', 'π + ι'])
  assert.notDeepEqual(trace[0].sites, trace[4].sites)
})

test('a third neighbor present from the outset changes the next frame despite identical local data', () => {
  const pair = parseUniverse(MIXED_PRIME_SOURCE)
  const gray = { ...createParticle(3, 1, 1, 0, 'gray'), symbol: 'H', name: 'Higgs Boson' }
  const three = [...pair, gray]
  assert.equal(describeUniverse(three, 'larger'), null)
  const isolated = forward(sealRun(createSetup(pair)), 6)
  const larger = forward(sealRun(createSetup(three)), 6)
  assert.deepEqual(currentFrame(larger).particles.slice(0, 2), currentFrame(isolated).particles)
  assert.deepEqual(observe(advanceRun(isolated, 1)), { pair: 'ι′ + π', sites: [[1, 0, 1], [0, 0, 1]] })
  assert.deepEqual(observe(advanceRun(larger, 1)), { pair: 'π + ι′', sites: [[1, 0, 0], [1, 0, 1]] })
})
