import assert from 'node:assert/strict'
import { test } from 'node:test'
import { RINGS, axisLabel, colorForDirection, frameAt, rimDirections, type Ring, type Vec3 } from '../src/lib/ring-clock.ts'

test('clockwise moves along the old heading and points along the next edge', () => {
  const square: [Vec3, Vec3, string][] = [
    [[0, 0, 0], [1, 0, 0], 'Red'],
    [[1, 0, 0], [0, 0, 1], 'Blue'],
    [[1, 0, 1], [-1, 0, 0], 'Cyan'],
    [[0, 0, 1], [0, 0, -1], 'Yellow'],
  ]
  for (let tick = 0; tick <= 8; tick++) {
    const [position, direction, color] = square[tick % 4]
    const frame = frameAt(tick, 'clockwise')
    assert.deepEqual(frame.position, position)
    assert.deepEqual(frame.direction, direction)
    assert.equal(frame.color.name, color)
  }
})

test('the same internal spin applies at every corner, including across full circuits', () => {
  for (const spin of ['clockwise', 'counter-clockwise'] as const) {
    for (let tick = 0; tick < 8; tick++) {
      const { position, direction: [dx, , dz] } = frameAt(tick, spin)
      const next = frameAt(tick + 1, spin)
      assert.deepEqual(next.position, [position[0] + dx, 0, position[2] + dz])
      const [nx, , nz] = next.direction
      assert.equal(dx * nz - dz * nx, spin === 'clockwise' ? 1 : -1)
      assert.deepEqual(next.color, colorForDirection(next.direction))
    }
    assert.deepEqual(frameAt(4_000_000, spin), frameAt(0, spin))
  }
})

test('staticwise keeps pointing red and travels in a straight line', () => {
  for (const tick of [0, 1, 2, 100]) {
    assert.deepEqual(frameAt(tick, 'staticwise'), {
      position: [tick, 0, 0], direction: [1, 0, 0], color: { name: 'Red', hex: '#eb3d3d' },
    })
  }
})

test('world axes have distinct colors and invalid directions and ticks are rejected', () => {
  const axes: Vec3[] = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]]
  assert.deepEqual(axes.map(axisLabel), ['N', 'S', 'U', 'D', 'E', 'W'])
  assert.deepEqual(axes.map(axis => colorForDirection(axis).name), [
    'Red', 'Cyan', 'Green', 'Magenta', 'Blue', 'Yellow',
  ])
  assert.equal(new Set(axes.map(axis => colorForDirection(axis).hex)).size, 6)
  assert.throws(() => colorForDirection([0, 0, 0]), RangeError)
  assert.throws(() => colorForDirection([1, 0, 1]), RangeError)
  assert.throws(() => frameAt(-1, 'clockwise'), RangeError)
  assert.throws(() => frameAt(0.5, 'clockwise'), RangeError)
})

test('each start offers all four perpendicular quarter turns', () => {
  assert.equal(RINGS.length, 24)
  assert.deepEqual(RINGS[0], { start: [1, 0, 0], quarter: [0, 0, 1] })
  for (const label of ['N', 'S', 'U', 'D', 'E', 'W']) {
    const choices = RINGS.filter(ring => axisLabel(ring.start) === label)
    assert.equal(new Set(choices.map(ring => axisLabel(ring.quarter))).size, 4)
    for (const { start, quarter } of choices) {
      assert.equal(start.reduce((sum, v, i) => sum + v * quarter[i], 0), 0)
    }
  }
})

test('a shared red heading can turn toward blue or magenta in different planes', () => {
  const vertical: Ring = { start: [1, 0, 0], quarter: [0, -1, 0] }
  assert.deepEqual(frameAt(0, 'clockwise', vertical), frameAt(0, 'clockwise'))
  assert.deepEqual(rimDirections(vertical).map(axisLabel), ['N', 'D', 'S', 'U'])
  assert.equal(frameAt(1, 'clockwise', vertical).color.name, 'Magenta')
  assert.equal(frameAt(1, 'clockwise').color.name, 'Blue')
  assert.equal(frameAt(1, 'counter-clockwise', vertical).color.name, 'Green')
})

test('each ring closes its square in either spin and continues straight when staticwise', () => {
  for (const ring of RINGS) {
    const rim = rimDirections(ring)
    for (const spin of ['clockwise', 'counter-clockwise'] as const) {
      const order = spin === 'clockwise' ? [0, 1, 2, 3] : [0, 3, 2, 1]
      for (const [tick, index] of order.entries()) {
        const { position, direction } = frameAt(tick, spin, ring)
        assert.deepEqual(direction, rim[index])
        assert.deepEqual(frameAt(tick + 1, spin, ring).position, position.map((v, i) => v + direction[i]))
      }
      assert.deepEqual(frameAt(4, spin, ring), frameAt(0, spin, ring))
    }
    assert.deepEqual(frameAt(0, 'staticwise', ring).position, [0, 0, 0])
    assert.deepEqual(frameAt(4, 'staticwise', ring).position, ring.start.map(v => v * 4))
  }
})

test('invalid ring axes are rejected even before the first turn', () => {
  for (const quarter of [[1, 0, 0], [-1, 0, 0], [0, 0, 0], [0, 2, 0], [0, 1, 1]] as Vec3[]) {
    assert.throws(() => rimDirections({ start: [1, 0, 0], quarter }), RangeError)
    assert.throws(() => frameAt(0, 'staticwise', { start: quarter, quarter: [1, 0, 0] }), RangeError)
  }
})
