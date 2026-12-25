import assert from 'node:assert/strict'
import { test } from 'node:test'
import { currentLine, sourceDraft } from '../src/lib/source-draft.ts'
import { frameAt, RINGS } from '../src/lib/ring-clock.ts'

const source = `import N

define Zeta         as ζ
  with color        as Red
  with position     as Origin
  with chirality    as Clockwise

dynamize Zeta    as ζ
    with Tau     as τ
    with Iota    as ι
    with Pi      as π
    with Iota    as ι`

test('the chosen example supplies its name, attributes and phase aliases separately', () => {
  const { subject, lines, states } = sourceDraft(source)
  assert.equal(lines.map(line => line.text).join('\n'), source)
  assert.deepEqual(subject, { name: 'Zeta', symbol: 'ζ' })
  assert.deepEqual(lines.filter(l => l.field).map(l => l.field), ['color', 'position', 'chirality'])
  assert.deepEqual(states.map(line => line.symbol), ['τ', 'ι', 'π', 'ι'])
  assert.deepEqual(states.map(line => lines.indexOf(line) + 1), [9, 10, 11, 12])
  assert.notEqual(states[1], states[3])
  const ring = RINGS[0]
  for (const tick of [0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 4_000_000]) {
    const { direction } = frameAt(tick, 'clockwise', ring)
    assert.equal(currentLine(states, ring, 'clockwise', direction), lines[8 + tick % 4])
  }
})

test('only aliases in the matching dynamize block label the ball', () => {
  const changed = source.replaceAll('Zeta', 'Example').replaceAll('ζ', 'ξ')
    .replace('Tau     as τ', 'Tau     as T  -- τ').replace('color        as Red', 'color        as ρ')
  const draft = sourceDraft(changed + '\ndynamize Other as θ\n    with Theta as θ')
  assert.deepEqual(draft.subject, { name: 'Example', symbol: 'ξ' })
  assert.deepEqual(draft.states.map(row => row.symbol), ['T', 'ι', 'π', 'ι'])
  assert.deepEqual(sourceDraft(source.replace('dynamize Zeta', 'dynamize Other')).states, [])
})

test('incomplete drafts stay readable without inventing a phase', () => {
  const partial = source.slice(0, source.lastIndexOf('with Iota'))
  const draft = sourceDraft(partial)
  assert.equal(draft.lines.map(line => line.text).join('\n'), partial)
  assert.equal(currentLine(draft.states, RINGS[0], 'clockwise', RINGS[0].start), undefined)
})

test('the preview does not assign the draft to other planes or spins', () => {
  const { states } = sourceDraft(source)
  for (const ring of RINGS) {
    for (const spin of ['clockwise', 'counter-clockwise', 'staticwise'] as const) {
      if (ring === RINGS[0] && spin === 'clockwise') continue
      assert.equal(currentLine(states, ring, spin, ring.start), undefined)
    }
  }
})
