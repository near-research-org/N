import assert from 'node:assert/strict'
import { test } from 'node:test'
import { frameAt, RINGS } from '../src/lib/ring-clock.ts'
import { faceOn, home, HOME, inPlane, projectedOrigin, projection } from '../src/lib/ring-view.ts'

test('every heading on the rim stays aligned with its next world-space step during orbit', () => {
  for (const ring of RINGS) {
    for (const camera of [faceOn(ring), HOME, { ...HOME, yaw: 1.54, elevation: -0.38, zoom: 2 }]) {
      const { project, a, b } = projection(camera, 120, ring)
      assert.deepEqual(a, project(ring.start))
      assert.deepEqual(b, project(ring.quarter))
      for (const spin of ['clockwise', 'counter-clockwise', 'staticwise'] as const) {
        for (let tick = 0; tick < 4; tick++) {
          const { position, direction } = frameAt(tick, spin, ring)
          const from = project(position)
          const to = project(frameAt(tick + 1, spin, ring).position)
          const d = inPlane(direction, ring)
          assert.ok(Math.abs(to.x - from.x - (a.x * d.x + b.x * d.y)) < 1e-8)
          assert.ok(Math.abs(to.y - from.y - (a.y * d.x + b.y * d.y)) < 1e-8)
        }
      }
    }
  }
})

test('tilting through edge-on reverses only the apparent handedness', () => {
  for (const ring of RINGS) {
    for (const elevation of [0, .4, -.4, Math.PI / 2]) {
      const { tilt } = projection({ ...faceOn(ring), elevation }, 1, ring)
      assert.ok(Math.abs(tilt - Math.sin(elevation)) < 1e-10)
    }
  }
})

test('origin focus stays fixed and particle focus tracks each new position when the view changes', () => {
  for (const ring of RINGS) {
    for (const size of [{ width: 390, height: 844 }, { width: 1280, height: 800 }]) {
      for (const camera of [faceOn(ring), { ...home(ring), yaw: .76, elevation: -.57, zoom: 1.8 }]) {
        const { project } = projection(camera, 108, ring)
        const center = { x: size.width / 2, y: size.height / 2 }
        assert.deepEqual(projectedOrigin(size, null), center)
        for (const spin of ['clockwise', 'counter-clockwise', 'staticwise'] as const) {
          for (const tick of [0, 1, 2, 3, 4, 3, 2, 0]) {
            const site = project(frameAt(tick, spin, ring).position)
            const origin = projectedOrigin(size, site)
            assert.ok(Math.abs(origin.x + site.x - center.x) < 1e-8)
            assert.ok(Math.abs(origin.y + site.y - center.y) < 1e-8)
          }
        }
      }
    }
  }
})

test('the six nearest neighbors form a regular hexagon in the opening view', () => {
  const { project } = projection(HOME, 1, RINGS[0])
  const points = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]]
    .map(([x, y, z]) => project([x, y, z]))
  const radius = Math.sqrt(2 / 3)
  for (const a of points) {
    assert.ok(Math.abs(Math.hypot(a.x, a.y) - radius) < 1e-10)
    const nearest = Math.min(...points.filter(b => a !== b).map(b => Math.hypot(a.x - b.x, a.y - b.y)))
    assert.ok(Math.abs(nearest - radius) < 1e-10)
  }
})
