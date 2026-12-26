import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { before, test } from 'node:test'
import { checkN, loadPlayback } from '../src/lib/n-cli.ts'
import { COMPOSITES, PROGRAMS, type ProgramPath } from '../src/lib/paths.ts'
import { firstCycleReach, interactionKey, sceneAt, stopTick } from '../src/lib/program.ts'
import { colorForDirection } from '../src/lib/ring-clock.ts'
import { followTarget, frameSize, initialRotation, layout } from '../src/lib/space.ts'

before(() => {
  execFileSync('lake', ['build', 'n'], { cwd: new URL('../../../Flake/Lean/', import.meta.url) })
})

const read = (file: ProgramPath) => readFileSync(new URL('../../../' + file, import.meta.url), 'utf8')
const colors: Record<string, string> = {
  Zero: '#808080',
  NorthEast: '#e03dbd', NorthWest: '#ff8000', SouthEast: '#0080ff', SouthWest: '#29c75c',
  UpNorth: '#f0c729', UpSouth: '#00ff80', DownNorth: '#ff0080', DownSouth: '#337af5',
  UpEast: '#1fccdf', UpWest: '#80ff00', DownEast: '#8000ff', DownWest: '#eb3d3d',
}

test('opposites stay at Zero and other pairs exchange steps while keeping their own colors under every mask', async () => {
  for (const file of Object.values(COMPOSITES)) {
    const source = read(file)
    const data = await loadPlayback(source, file)
    assert.ok('examples' in data, 'error' in data ? data.error : file)
    assert.equal(data.warnings.length, file === COMPOSITES.Physics ? 15 : file === COMPOSITES.Computation ? 9 : 0)
    assert.equal(data.axes.length, 6)
    assert.equal(data.examples.length, 15)
    const frame = (tick: number) => data.examples.flatMap(scene => sceneAt(scene, tick))
    const mixed = frame(1)
    assert.equal(new Set(mixed.map(ball => ball.color)).size, 13)
    assert.equal(mixed.filter(ball => ball.symbol === '?').length, data.warnings.length)
    // Each phase repeats by an integer translation. A future collision must
    // close some initial gap by at least one unit per cycle, within this span.
    const coordinates = [...mixed, ...frame(2)].flatMap(ball => ball.position)
    const span = Math.max(...coordinates) - Math.min(...coordinates)
    for (let t = 0; t <= 2 * span + 2; t++) {
      const sites = frame(t)
      assert.equal(sites.length, t === 0 ? 30 : t % 2 ? 15 : 27)
      assert.equal(new Set(sites.map(ball => ball.position.join(','))).size, sites.length, `collision at tick ${t}`)
    }
    for (const scene of data.examples) {
      const claim = scene.interaction
      assert.ok(claim)
      const { name, symbol } = claim
      assert.ok(source.split('\n')[claim.line - 1].includes(name))
      assert.equal(stopTick(scene), Infinity)
      const [initial, hit, split, reunion, repeat] = [0, 1, 2, 3, 4].map(t => sceneAt(scene, t))
      assert.deepEqual(hit[0].position, claim.position)
      assert.equal(hit[0].color, colors[name], name)
      assert.equal(hit[0].symbol, symbol)
      const [a, b] = scene.particles
      const delta = a.direction.map((v, i) => v + b.direction[i])
      const zero = delta.every(v => v === 0)
      if (file === COMPOSITES.Math) {
        const sum = delta.map((v, i) => v === 0 ? '' : (v < 0 ? '-' : '+') + 'ijk'[i]).join('')
        assert.equal(hit[0].symbol, sum.replace(/^\+/, '') || '0', name)
      }
      assert.equal(name === 'Zero', zero)
      assert.deepEqual(scene.closure, { start: 1, period: zero ? 1 : 2, translation: delta })
      if (zero) {
        assert.equal(symbol, file === COMPOSITES.Primitives || file === COMPOSITES.Math ? '0' : '?')
        assert.equal(hit.length, 1)
        assert.equal(hit[0].direction, undefined)
        assert.deepEqual(split, hit)
        assert.deepEqual(repeat, hit)
        assert.deepEqual(sceneAt(scene, 1_000_000), hit)
      }
      const next = claim.position.map((v, i) => v + delta[i])
      assert.deepEqual(reunion, [{ ...hit[0], position: next }])
      for (const [own, peer] of [[a, b], [b, a]]) {
        const start = initial.find(p => p.symbol === own.symbol)
        assert.ok(start)
        assert.deepEqual(start.direction, own.direction)
        assert.deepEqual(start.position, claim.position.map((v, i) => v - own.direction[i]))
        assert.equal(start.color, colorForDirection(own.direction).hex)
        if (zero) continue
        const exchanged = split.find(p => p.symbol === own.symbol)
        assert.ok(exchanged)
        assert.deepEqual(exchanged.position, claim.position.map((v, i) => v + peer.direction[i]))
        assert.equal(exchanged.color, start.color, `${file} ${name} ${own.symbol}`)
        assert.deepEqual(exchanged.direction, own.direction)
        assert.deepEqual(repeat.find(p => p.symbol === own.symbol), {
          ...exchanged, position: next.map((v, i) => v + peer.direction[i]),
        })
      }
    }
    const result = await checkN(source, true, file)
    assert.ok(result.ok && result.runOk && result.lintOk && result.stdout)
    assert.deepEqual(result.diagnostics.map(d => d.message), data.warnings)
  }
})

test('each bound step in Studio agrees with direct quaternion multiplication', async () => {
  const file = COMPOSITES.Math
  const data = await loadPlayback(read(file), file)
  assert.ok('examples' in data)
  // Independent Hamilton product. No phase table or presumed return step.
  const multiply = ([r, x, y, z]: number[], [s, u, v, w]: number[]) => [
    r*s - x*u - y*v - z*w, r*u + x*s + y*w - z*v,
    r*v - x*w + y*s + z*u, r*w + x*v - y*u + z*s,
  ]
  for (const scene of data.examples) {
    const { tick, position } = scene.collision!
    let steps = scene.particles.map(p => [...p.direction])
    const points = steps.map(() => [...position])
    for (let t = tick + 1; t <= tick + 20; t++) {
      const sum = [0, ...steps[0].map((n, i) => n + steps[1][i])]
      const conjugate = sum.map(v => -v)
      steps = steps.map(v => {
        const [real, ...xyz] = multiply(multiply(sum, [0, ...v]), conjugate)
        assert.equal(real, 0)
        return xyz.map(n => n / 2 || 0)
      })
      const visible = sceneAt(scene, t)
      scene.particles.forEach(({ symbol }, i) => {
        const ball = visible.length === 1 ? visible[0] : visible.find(p => p.symbol === symbol)
        assert.ok(ball)
        points[i] = points[i].map((x, j) => x + steps[i][j])
        assert.deepEqual(ball.position, points[i])
        if (visible.length === 2) {
          const site = scene.events[0].phases[1].find(s => s.members[0] === symbol)
          assert.deepEqual(site?.directions, [steps[i]])
          assert.equal(ball.color, colorForDirection(scene.particles[i].direction).hex)
        }
      })
    }
  }
})

test('NW visibly dislodges at a fixed scale, and following the pair keeps the split centered', async () => {
  const file = COMPOSITES.Primitives
  const data = await loadPlayback(read(file), file)
  assert.ok('examples' in data)
  const cycleReach = firstCycleReach(data)
  const frame = (tick: number) => ({
    cycleReach,
    particles: data.examples.flatMap(s => sceneAt(s, tick).map(p => ({ ...p, group: interactionKey(s.interaction!) }))),
  })
  for (const size of [{ width: 320, height: 291 }, { width: 390, height: 397 }, { width: 1050, height: 845 }]) {
    const { unit } = frameSize(frame(0), size, null)
    const project = (tick: number, target: string | null = null) => {
      const props = frame(tick)
      const focus = followTarget(props.particles, target)
      const scale = frameSize(props, size, focus).unit
      if (!target && tick <= 3) assert.equal(scale, unit)
      const { sites, radius } = layout(props, size, initialRotation, scale, focus)
      const nw = sites.filter(s => s.ball.group === 'NorthWest')
      if (nw.length === 2) assert.ok(Math.abs(nw[0].screen.x - nw[1].screen.x) > 2 * radius)
      return nw
    }
    const [meeting] = project(1)
    const [north, west] = project(2)
    const [reunion] = project(3)
    assert.deepEqual([north.ball.position, west.ball.position], [[3, 0, -4], [4, 0, -3]])
    assert.deepEqual(reunion.ball.position, [4, 0, -4])
    assert.ok(north.screen.y > meeting.screen.y && reunion.screen.y > north.screen.y)
    assert.ok(Math.abs(reunion.screen.y - meeting.screen.y - unit * Math.sqrt(2 / 3)) < 1e-6)
    assert.ok(project(5)[0].screen.y > reunion.screen.y)
    for (const tick of [0, 2, 4]) {
      const [a, b] = project(tick, 'NorthWest')
      assert.ok(a.screen.clone().add(b.screen).length() < 1e-6)
      assert.equal(project(tick, 'NorthWest/W')[1].screen.length(), 0)
    }
  }
})

test('Studio binds unsaved drafts to the matching import, base file and mask', async () => {
  const file = COMPOSITES.Computation
  const source = read(file)
  const draft = source.replace('as 101', 'as Bright')
  const played = await loadPlayback(draft, file)
  assert.ok('examples' in played)
  assert.equal(played.examples.find(s => s.interaction?.name === 'NorthEast')?.interaction?.symbol, 'Bright')
  assert.equal(played.axes.find(a => a.name === 'East')?.display, '001')
  assert.equal(read(file), source)
  for (const [path, code] of [
    [file, read(PROGRAMS.Math)],
    [file, read(COMPOSITES.Math)],
    [file, source.replace('NorthEast', 'North')],
    [file, source.replace('100 and 001', '100 and 010')],
    [file, source.replace('3, 0, 3', '1, 0, 3')],
    [file, source.replace('at 3, 0, 3', 'at 3, 0')],
    [file, 'mask Composites as Computation\n' + source],
    [COMPOSITES.Primitives, read(COMPOSITES.Primitives).replace('import Primitives', 'import FTN')],
  ] as const) {
    const result = await checkN(code, false, path)
    assert.equal(result.ok, false)
    assert.equal(result.diagnostics[0].severity, 'error')
  }
})
