import assert from 'node:assert/strict'
import { test } from 'node:test'
import { gridStride, latticeEdge, pinchSteps, stepUnit, unitNames, unitPixels, units, universeWidth, wheelSteps } from '../src/lib/zoom.ts'

const close = (x: number, y: number) => assert.ok(Math.abs(x / y - 1) < 1e-10, x + ' vs ' + y)

test('each step changes the unit and stops at either end', () => {
  assert.equal(stepUnit('ℓₚ', 1), 'ℓₚ')
  assert.equal(stepUnit('Gpc', -1), 'Gpc')
  for (const [index, unit] of unitNames.entries()) {
    assert.doesNotMatch(unit, /[0-9]/)
    assert.equal(stepUnit('ℓₚ', -index), unit)
    if (index === 0) continue
    assert.ok(units[unit] > units[unitNames[index - 1]])
    assert.equal(stepUnit(unit, 1), unitNames[index - 1])
    assert.equal(stepUnit(stepUnit(unit, 1), -1), unit)
  }
  assert.equal(pinchSteps(2), 1)
  assert.equal(pinchSteps(.5), -1)
  assert.equal(pinchSteps(1.02), 0)
})

test('wheel events accumulate, reverse cleanly, respect delta units and ignore stale input', () => {
  const next = wheelSteps()
  const wheel = (timeStamp: number, deltaY: number, deltaMode = 0, ctrlKey = false) =>
    next({ timeStamp, deltaY, deltaMode, ctrlKey })
  assert.deepEqual([wheel(0, -25), wheel(5, -30), wheel(10, -25)], [0, 0, 1])
  assert.deepEqual([wheel(15, 65), wheel(20, -30), wheel(25, -50)], [0, 0, 1])
  assert.deepEqual([wheel(30, 70), wheel(500, 10), wheel(505, 12, 0, true), wheel(510, 6, 0, true)], [0, 0, 0, -1])
  assert.equal(wheel(800, -3, 1), 1)
  assert.equal(wheel(1200, 1, 2), -1)
  assert.equal(wheel(1600, 800), -1)
})

test('both wheel axes step in the same direction without counting diagonals twice', () => {
  const next = wheelSteps()
  const wheel = (deltaX: number, deltaY: number) => next({ deltaX, deltaY, timeStamp: 0, ctrlKey: false, deltaMode: 0 })
  assert.equal(wheel(80, 0), -1)
  assert.equal(wheel(-80, 0), 1)
  assert.equal(wheel(40, 40), 0)
  assert.equal(wheel(40, 40), -1)
  assert.equal(wheel(-5, 80), -1)
})

test('each bracket is one unit and all grid lines stay on lattice sites', () => {
  for (const width of [320, 780, 1600]) {
    for (const unit of unitNames) {
      const pixels = unitPixels(unit, width, 139)
      if (unit === 'ℓₚ') assert.equal(pixels, 139)
      else if (unit === 'Gpc') close(width * units.Gpc / pixels, universeWidth)
      else assert.equal(pixels, 120)
      const scale = pixels * latticeEdge / units[unit]
      const stride = gridStride(scale)
      assert.ok(Number.isInteger(stride) && stride >= 1)
      assert.ok(scale * stride >= 24 - 1e-10)
      if (scale >= 24) assert.equal(stride, 1)
    }
  }
  close(units.ly, 9.4607304725808e15)
  close(units.pc, 3.085677581491367e16)
  close(universeWidth / units.ly, 92e9)
})

test('fine horizontal and vertical scroll gestures advance one unit in the picker', () => {
  const wheel = wheelSteps(32)
  let unit: keyof typeof units = 'ℓₚ'
  const move = (deltaX: number, deltaY: number) => {
    unit = stepUnit(unit, wheel({ deltaX, deltaY, timeStamp: 0, ctrlKey: false, deltaMode: 0 }))
    return unit
  }
  assert.equal(move(0, 16), 'ℓₚ')
  assert.equal(move(0, 16), 'qm')
  assert.equal(move(32, 0), 'rm')
  assert.equal(move(-90, 0), 'qm')
  assert.equal(move(0, -90), 'ℓₚ')
  assert.equal(move(0, -90), 'ℓₚ')
})
