import assert from 'node:assert/strict'
import { test } from 'node:test'
import { axisLabel, colorForDirection, frameAt, rimDirections, RINGS, type Vec3 } from '../src/lib/ring-clock.ts'
import { ballView, faceOn, home, projection, symbolStyle } from '../src/lib/ring-view.ts'
import { opposite, sphereCap, type Axis } from '../src/lib/sphere-cap.ts'

const near = (a: number, b: number) => assert.ok(Math.abs(a - b) < 1e-8, `${a} ≠ ${b}`)
const dot = (a: Axis, b: Axis) => a.x * b.x + a.y * b.y + a.z * b.z

test('the symbol uses shadowed white on red and blue, plain slate on cyan and yellow', () => {
  const styles = [0, 1, 2, 3].map(tick => symbolStyle(frameAt(tick, 'clockwise').color.hex))
  const white = { fill: 'rgba(255,255,255,.96)', textShadow: '0 0 .065em rgba(0,0,0,.45)' }
  const slate = { fill: 'rgba(15,23,42,.92)' }
  assert.deepEqual(styles, [white, white, slate, slate])
})

test('the belt stays in its plane and the larger cue dot follows the signed step', () => {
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

test('the four fixed cues keep their world colors and bearings through each cycle', () => {
  for (const ring of RINGS) {
    const axes = rimDirections(ring)
    for (const camera of [home(ring), faceOn(ring), { ...home(ring), yaw: .57, elevation: -.3, zoom: 2 }]) {
      const { project } = projection(camera, 100, ring)
      const { cues } = ballView(camera, ring, ring.start)
      assert.equal(cues.length, 4)
      for (const [i, axis] of axes.entries()) {
        const cue = cues[i], p = project(axis)
        assert.equal(cue.label, axisLabel(axis))
        assert.equal(cue.color, colorForDirection(axis).hex)
        near(cue.x * p.y, cue.y * p.x)
        assert.ok(cue.x * p.x + cue.y * p.y > 0)
        assert.ok(Math.hypot(cue.x, cue.y) < .92)
      }
      for (const spin of ['clockwise', 'staticwise', 'counter-clockwise'] as const) {
        for (let tick = 0; tick < 5; tick++) {
          const { direction, position, color } = frameAt(tick, spin, ring)
          const to = frameAt(tick + 1, spin, ring).position
          const step: Vec3 = [to[0] - position[0], to[1] - position[1], to[2] - position[2]]
          assert.equal(color.hex, colorForDirection(step).hex)
          assert.deepEqual(ballView(camera, ring, direction).cues, cues)
          assert.equal(cues.filter(c => c.color !== color.hex).length, 3)
        }
      }
    }
  }
})

test('edge-on cues remain separate even when two axes share a bearing', () => {
  for (const yaw of [0, .3, Math.PI / 4, Math.PI / 2]) {
    for (const elevation of [0, .01, .08, -.18]) {
      const { cues } = ballView({ ...home(), yaw, elevation }, RINGS[0], RINGS[0].start)
      for (const [index, a] of cues.entries()) {
        for (const b of cues.slice(index + 1)) assert.ok(Math.hypot(a.x - b.x, a.y - b.y) > .18)
      }
    }
  }
})

test('the plane cues leave the center clear for the phase symbol, even edge-on', () => {
  const ring = RINGS[0]
  const symbolClearance = .48
  const cueEdge = .078 + .022 / 2
  for (const yaw of [-Math.PI, -Math.PI / 2, -.81, 0, 1.3, Math.PI]) {
    for (const elevation of [-Math.PI / 2, -1, -.5, -.1, 0, .1, .5, 1, Math.PI / 2]) {
      const camera = { ...home(ring), yaw, elevation }
      for (const { x, y } of ballView(camera, ring, ring.start).cues) {
        assert.ok(Math.hypot(x, y) > symbolClearance + cueEdge)
      }
    }
  }
})
