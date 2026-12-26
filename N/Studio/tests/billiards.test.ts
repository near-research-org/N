import assert from 'node:assert/strict'
import { test } from 'node:test'
import { colorForDirection, frameAt, rimDirections, RINGS } from '../src/lib/ring-clock.ts'
import { ballView, faceOn, home, projection, symbolStyle } from '../src/lib/ring-view.ts'
import { opposite, sphereCap, type Axis } from '../src/lib/sphere-cap.ts'

const near = (a: number, b: number) => assert.ok(Math.abs(a - b) < 1e-8, `${a} ≠ ${b}`)
const dot = (a: Axis, b: Axis) => a.x * b.x + a.y * b.y + a.z * b.z

test('the symbol uses shadowed white on red and blue, plain slate on cyan and yellow', () => {
  const styles = rimDirections(RINGS[0]).map(direction => symbolStyle(colorForDirection(direction).hex))
  const white = { fill: 'rgba(255,255,255,.96)', textShadow: '0 0 .065em rgba(0,0,0,.45)' }
  const slate = { fill: 'rgba(15,23,42,.92)' }
  assert.deepEqual(styles, [white, white, slate, slate])
})

test('the projected sphere axes stay orthogonal as the camera moves', () => {
  for (const ring of RINGS) {
    for (const camera of [home(ring), faceOn(ring), { ...home(ring), elevation: -.42, yaw: .62, zoom: 1.5 }]) {
      const { project, tilt, normal } = projection(camera, 1, ring)
      for (const spin of ['clockwise', 'counter-clockwise', 'staticwise'] as const) {
        for (let t = 0; t < 4; t++) {
          const { direction } = frameAt(t, spin, ring)
          const { pole, forward, across } = ballView(camera, ring, direction)
          near(pole.x * camera.zoom, normal.x)
          near(pole.y * camera.zoom, normal.y)
          near(pole.z, tilt)
          near(forward.x * camera.zoom, project(direction).x)
          near(forward.y * camera.zoom, project(direction).y)
          for (const axis of [pole, forward, across]) near(dot(axis, axis), 1)
          near(dot(forward, pole), 0)
          near(dot(forward, across), 0)
          near(dot(across, pole), 0)
          for (const axis of [pole, opposite(pole), forward, across]) {
            for (const h of [0, .33, .58, .82, .95, .973]) {
              const cap = sphereCap(axis, h)
              if (cap) assert.doesNotMatch(cap.path, /NaN|Infinity/)
              else assert.ok(axis.z < 0)
            }
          }
        }
      }
    }
  }
})

test('an edge-on belt has two visible straight boundaries and hides the far pole when face-on', () => {
  const face = { x: 0, y: 0, z: 1 }
  assert.ok(sphereCap(face, .6))
  assert.equal(sphereCap(opposite(face), .6), null)
  for (const x of [-1, 1]) {
    const edge = sphereCap({ x, y: 0, z: 0 }, .6)
    assert.ok(edge)
    assert.match(edge.path, /L 0.6 -0.8 Z$/)
  }
})
