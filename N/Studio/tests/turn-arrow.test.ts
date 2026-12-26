import assert from 'node:assert/strict'
import { test } from 'node:test'
import { frameAt, RINGS } from '../src/lib/ring-clock.ts'
import { faceOn, home, projection } from '../src/lib/ring-view.ts'
import { turnArrow, type Point } from '../src/lib/turn-arrow.ts'

function near(actual: number, expected: number) {
  assert.ok(Math.abs(actual - expected) < 1e-8, `${actual} ≠ ${expected}`)
}

// Read both the shaft endpoint and the open head's vertex from the rendered path.
function checkTip(path: string, start: Point, end: Point) {
  const [shaft, head] = path.split(' M ')
  for (const part of [shaft, head.split(' L ')[1]]) {
    const [x, y] = part.split(' ').slice(-2).map(Number)
    near(start.x + x, end.x)
    near(start.y + y, end.y)
  }
}

test('each arc joins successive sites on the same projected circle through all four corners', () => {
  for (const ring of RINGS) {
    for (const camera of [faceOn(ring), home(ring), { ...home(ring), yaw: .53, elevation: -.37, zoom: 1.8 }]) {
      const { project } = projection(camera, 100, ring)
      for (const spin of ['clockwise', 'counter-clockwise'] as const) {
        const sites = [0, 1, 2, 3].map(t => project(frameAt(t, spin, ring).position))
        const cx = (sites[0].x + sites[2].x) / 2
        const cy = (sites[0].y + sites[2].y) / 2
        for (let tick = 0; tick < 4; tick++) {
          const start = sites[tick], end = sites[(tick + 1) % 4]
          const d = project(frameAt(tick, spin, ring).direction)
          const n = project(frameAt(tick + 1, spin, ring).direction)
          const { path } = turnArrow(d, n, 100 * camera.zoom, false)
          checkTip(path, start, end)
          assert.match(path, /^M 0 0 A /)
          const [rx, ry, rotation, large, sweep] = path.split(' ').slice(4, 9).map(Number)
          assert.equal(rotation, 0)
          assert.equal(large, 0)
          for (const p of sites) near(((p.x - cx) / rx) ** 2 + ((p.y - cy) / ry) ** 2, 1)
          // A quarter turn is a right angle before the camera foreshortens it.
          near((start.x - cx) * (end.x - cx) / rx ** 2 + (start.y - cy) * (end.y - cy) / ry ** 2, 0)
          const cross = (start.x - cx) * (end.y - cy) - (start.y - cy) * (end.x - cx)
          assert.equal(sweep, cross > 0 ? 1 : 0)
        }
      }
    }
  }
})

test('both red spins land at the same +X point with opposite sweeps', () => {
  const { project } = projection(faceOn(RINGS[0]), 100, RINGS[0])
  const [cw, ccw] = (['clockwise', 'counter-clockwise'] as const).map(spin => {
    const { color, direction } = frameAt(0, spin)
    assert.equal(color.name, 'Red')
    return turnArrow(project(direction), project(frameAt(1, spin).direction), 100, false)
  })
  near(cw.tip.x, 0)
  near(cw.tip.y, -100)
  assert.deepEqual(cw.tip, ccw.tip)
  assert.match(cw.path, / 0 0 1 /)
  assert.match(ccw.path, / 0 0 0 /)
})

test('staticwise joins exactly one pair of sites on a straight line', () => {
  for (const tick of [0, 1, 100]) {
    const { project, a } = projection(home(), 80, RINGS[0])
    const { path } = turnArrow(a, a, 80, true)
    assert.match(path, /^M 0 0 L /)
    checkTip(path, project(frameAt(tick, 'staticwise').position), project(frameAt(tick + 1, 'staticwise').position))
  }
})

test('edge-on and end-on views keep finite coordinates and the same endpoint', () => {
  for (const yaw of [0, -Math.PI / 4, Math.PI / 2]) {
    const { a, b } = projection({ ...home(), yaw, elevation: 0 }, 100, RINGS[0])
    const { path } = turnArrow(a, b, 100, false)
    assert.doesNotMatch(path, /NaN|Infinity/)
    checkTip(path, { x: 0, y: 0 }, a)
  }
})
