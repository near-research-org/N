import assert from 'node:assert/strict'
import { test } from 'node:test'
import { Euler, OrthographicCamera, Quaternion, Vector3 } from 'three'
import { axes } from '../src/lib/ring-clock.ts'
import { cameraPosition, frameSize, gridRotation, initialRotation, layout } from '../src/lib/space.ts'
import { latticeEdge, unitNames, unitPixels, units } from '../src/lib/zoom.ts'

const particles = axes.map(({ direction, label, hex }) => ({
  symbol: label, color: hex, position: direction, direction,
}))

const close = (a: number, b: number) => assert.ok(Math.abs(a - b) < 1e-7, a + ' vs ' + b)

test('particle symbols and axes track the Three.js orthographic projection when orbiting, following and resizing', () => {
  for (const size of [{ width: 390, height: 420 }, { width: 684, height: 548 }, { width: 1280, height: 800 }]) {
    const w = size.width / 2, h = size.height / 2
    const camera = new OrthographicCamera(-w, w, h, -h, .1, 50000)
    for (const eye of [cameraPosition, new Vector3(3000, -5000, 7000), new Vector3(0, 0, 8000)]) {
      camera.position.copy(eye)
      camera.lookAt(0, 0, 0)
      camera.updateMatrixWorld()
      for (const focus of [null, particles[0]]) {
        const { unit } = frameSize({ particles }, size, focus)
        const { sites, guides } = layout({ particles }, size, camera.quaternion, unit, focus)
        for (const { position, screen, ball } of sites) {
          const ndc = position.clone().project(camera)
          close(ndc.x * w, screen.x)
          close(ndc.y * h, screen.y)
          if (ball === focus) close(screen.length(), 0)
        }
        for (const { end, x, y, visible } of guides) {
          if (!visible) continue
          const p = end.clone().project(camera)
          close(x * p.y * h, y * p.x * w)
          assert.ok(p.x * x + p.y * y > 0)
        }
      }
    }
  }
})

test('the initial view fits six distinct particles without changing the lattice unit', () => {
  const size = { width: 1028, height: 548 }
  const { unit } = frameSize({ particles }, size, null)
  const { sites, guides, radius } = layout({ particles }, size, initialRotation, unit, null)
  assert.equal(guides.filter(g => g.visible).length, 6)
  for (const site of sites) {
    close(site.position.length(), unit)
    close(Math.hypot(site.screen.x, site.screen.y), unit * Math.sqrt(2 / 3))
    assert.ok(sites.every(s => site === s || Math.hypot(site.screen.x - s.screen.x, site.screen.y - s.screen.y) > radius * 2))
  }
})

test('indexed bit labels fit inside a narrow viewer', () => {
  const size = { width: 320, height: 680 }
  const axes = new Map([['N', 'OneHot₀'], ['S', 'OneCold₀'], ['U', 'OneHot₁'],
    ['D', 'OneCold₁'], ['E', 'OneHot₂'], ['W', 'OneCold₂']])
  const props = { particles, labels: { particles: new Map<string, string>(), axes } }
  const { unit } = frameSize(props, size, null)
  const { guides } = layout(props, size, initialRotation, unit, null)
  assert.equal(guides.filter(g => g.visible).length, 6)
  for (const guide of guides) {
    const halfWidth = guide.text.startsWith('OneCold') ? 40 : 35
    assert.ok(Math.abs(guide.x) + halfWidth < size.width / 2)
  }
})

test('one open reference plane stays visible at the horizon and every unit projects to finite coordinates', () => {
  const size = { width: 1280, height: 760 }
  for (const rotation of [initialRotation, new Quaternion(), new Quaternion().setFromAxisAngle(new Vector3(0, 1, 0), Math.PI / 2)]) {
    const normal = new Vector3(0, 1, 0).applyEuler(new Euler(...gridRotation(rotation)))
    assert.ok(Math.abs(normal.applyQuaternion(rotation.clone().invert()).z) >= .22)
    for (const unit of unitNames) {
      const scale = unitPixels(unit, size.width, 120) * latticeEdge / units[unit]
      const { guides, sites, radius } = layout({ particles }, size, rotation, scale, null)
      assert.ok([...guides.map(g => g.end), ...sites.map(s => s.screen)].every(p => Number.isFinite(p.length())))
      assert.equal(radius < .5, unit !== 'ℓₚ')
    }
  }
})

test('a shortened viewer leaves room for the six axis labels and centered playback controls', () => {
  for (const size of [{ width: 320, height: 291 }, { width: 390, height: 397 }, { width: 1028, height: 548 }]) {
    const { unit, dock } = frameSize({ particles }, size, null)
    const { guides, sites, radius } = layout({ particles }, size, initialRotation, unit, null)
    assert.equal(guides.filter(g => g.visible).length, 6)
    for (const guide of guides) {
      assert.ok(Math.abs(guide.y) <= size.height / 2 - dock + .01)
      for (const { screen } of sites) assert.ok(Math.hypot(screen.x - guide.x, screen.y - guide.y) >= radius + 12)
    }
  }
})
