import assert from 'node:assert/strict'
import { before, test } from 'node:test'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { checkN, formatN, loadPlayback } from '../src/lib/n-cli.ts'
import { PROGRAMS } from '../src/lib/paths.ts'
import { notationFor, presentProgram, runAt, sceneAt } from '../src/lib/program.ts'

before(() => {
  execFileSync('lake', ['build', 'n'], { cwd: new URL('../../../Flake/Lean/', import.meta.url) })
})

async function preview(input: string | null) {
  return presentProgram(input, await loadPlayback(input))
}

const source = readFileSync(new URL('./fixtures/cycle.n', import.meta.url), 'utf8')
const example = `define Zeta as ζ
  with color as Red
  with position as Origin
  with chirality as Clockwise

dynamize Zeta as ζ
  with Tau as τ
  with Iota as ι
  with Pi as π
  with Iota as ι`

test('Primitives starts at the six nearest lattice sites and separates without any encounters', async () => {
  const input = readFileSync(new URL('../../../Math/Primitives.n', import.meta.url), 'utf8')
  const { scene, lines, error } = await preview(input)
  assert.ok(scene, error)
  assert.equal(lines.map(l => l.text).join('\n'), input)
  assert.deepEqual(lines.filter(l => l.symbol).map(l => l.symbol), scene.particles.map(p => p.symbol))
  assert.equal(scene.interaction, null)
  assert.equal(scene.collision, null)
  assert.deepEqual(scene.events, [])
  assert.deepEqual(scene.particles.map(p => p.symbol), ['N', 'S', 'U', 'D', 'E', 'W'])
  const start = sceneAt(scene, 0)
  assert.equal(new Set(start.map(p => p.color)).size, 6)
  for (const tick of [0, 1, 2, 30, 1_000_000, 0]) {
    const balls = sceneAt(scene, tick)
    assert.equal(new Set(balls.map(p => p.position.join(','))).size, 6)
    for (const [i, ball] of balls.entries()) {
      assert.deepEqual(ball.direction, start[i].position)
      assert.deepEqual(ball.position, start[i].position.map(n => n * (tick + 1)))
      assert.equal(ball.symbol, start[i].symbol)
      assert.equal(ball.color, start[i].color)
    }
  }
})

test('masks label balls and axes independently of canonical identity and movement', async () => {
  const text = (file: string) => readFileSync(new URL('../../../' + file, import.meta.url), 'utf8')
  const base = await preview(text(PROGRAMS.Primitives))
  assert.ok(base.scene)
  const masks = {
    Math: ['i', '-i', 'j', '-j', 'k', '-k'],
    Physics: ['r', 'r̅', 'g', 'g̅', 'b', 'b̅'],
    Computation: ['100', '011', '010', '101', '001', '110'],
  }
  for (const key of ['Math', 'Physics', 'Computation'] as const) {
    const path = PROGRAMS[key]
    const source = text(path)
    const labels = masks[key]
    const played = await loadPlayback(source, path)
    const { scene, error, lines } = presentProgram(source, played)
    assert.ok(scene, error)
    const view = notationFor(scene)
    const axes = key === 'Computation' ? ['OneHot₀', 'OneCold₀', 'OneHot₁', 'OneCold₁', 'OneHot₂', 'OneCold₂'] : labels
    assert.deepEqual([...view.particles.values()], labels)
    assert.deepEqual([...view.axes.values()], axes)
    assert.deepEqual(lines.filter(l => l.symbol).map(l => l.symbol), labels)
    assert.deepEqual(played.warnings, [])
    for (const tick of [0, 1, 100]) assert.deepEqual(sceneAt(scene, tick), sceneAt(base.scene, tick))
    for (const run of [true, false]) {
      const result = await checkN(source, run, path)
      assert.ok(result.ok && result.lintOk)
      assert.deepEqual(result.diagnostics, [])
    }
  }
  const partial = text(PROGRAMS.Computation).replace('dynamize 011', 'dynamize ?')
  const played = await loadPlayback(partial, PROGRAMS.Computation)
  const masked = presentProgram(partial, played)
  assert.ok(masked.scene, masked.error)
  assert.equal(played.warnings?.length, 1)
  assert.equal(notationFor(masked.scene).particles.get('S'), '?')
  assert.equal(notationFor(masked.scene).axes.get('S'), 'OneCold₀')
  const edit = text(PROGRAMS.Computation).replace('Direction as OneHot₀', 'Direction as Keep')
  const edited = presentProgram(edit, await loadPlayback(edit, PROGRAMS.Computation))
  assert.ok(edited.scene, edited.error)
  assert.equal(notationFor(edited.scene).particles.get('N'), '100')
  assert.equal(notationFor(edited.scene).particles.get('U'), '010')
  assert.equal(notationFor(edited.scene).axes.get('N'), 'Keep')
  assert.equal(notationFor(edited.scene).axes.get('U'), 'OneHot₁')
  const unknown = text(PROGRAMS.Primitives).replace(/^(dynamize \w+ +as ).+$/gm, '$1?')
  const { scene } = await preview(unknown)
  assert.ok(scene)
  assert.deepEqual([...notationFor(scene).particles.values()], Array(6).fill('?'))
  assert.equal(sceneAt(scene, 1).length, 6)
})

test('a dislodged primitive keeps its declared color even with custom symbols and multiple possible last steps', async () => {
  const pair = `dynamize First as α
    with Direction as U
     and Position at 0, -1, 0

dynamize Second as β
    with Direction as S
     and Position at 1, 0, 0`
  const third = `

dynamize Third as γ
    with Direction as E
     and Position at 0, 0, -1`
  for (const [input, tick] of [[pair, 2], [pair + third, 3]] as const) {
    const { scene, error } = await preview(input)
    assert.ok(scene, error)
    const split = sceneAt(scene, tick)
    const z = tick - 2
    const up = split.find(b => b.symbol === 'α')
    const south = split.find(b => b.symbol === 'β')
    assert.equal(up?.color, '#29c75c')
    assert.equal(south?.color, '#1fccdf')
    assert.deepEqual(up?.direction, [0, 1, 0])
    assert.deepEqual(south?.direction, [-1, 0, 0])
    assert.deepEqual(up?.position, [-1, 0, z])
    assert.deepEqual(south?.position, [0, 1, z])
  }
})

test('N computes encounters from the source, including distant, immediate and missed meetings', async () => {
  const particle = (name: string, symbol: string, step: string, position: string) =>
    `define ${name} as ${symbol}\n  with Position at ${position}\n  with Direction as ${step}\n`
  const a = particle('A', 'α', '+X', 'Origin')
  const pair = async (step: string, position: string) => {
    const { scene, error } = await preview(a + particle('B', 'β', step, position))
    assert.ok(scene, error)
    return scene
  }
  const later = await pair('-y', '3,3,0')
  assert.deepEqual(later.collision, { tick: 3, position: [3, 0, 0] })
  assert.deepEqual(sceneAt(later, 2).map(p => p.position), [[2, 0, 0], [3, 1, 0]])
  assert.deepEqual(sceneAt(later, 3).map(p => p.position), [[3, 0, 0]])
  const headOn = await pair('-X', '2,0,0')
  for (const tick of [1, 2, 3, 1_000_000]) {
    const balls = sceneAt(headOn, tick)
    assert.equal(balls.length, 1)
    assert.equal(balls[0].symbol, '0')
    assert.equal(balls[0].color, '#808080')
    assert.equal(balls[0].direction, undefined)
    assert.deepEqual(balls[0].position, [1, 0, 0])
  }
  assert.deepEqual(sceneAt(headOn, 0).map(p => p.symbol), ['α', 'β'])
  const crossing = await pair('-X', '1,0,0')
  assert.equal(crossing.collision, null)
  assert.deepEqual(crossing.events, [])
  assert.deepEqual(sceneAt(crossing, 1).map(p => [p.symbol, p.position]), [
    ['α', [1, 0, 0]], ['β', [0, 0, 0]],
  ])
  assert.equal((await pair('-X', '1000000, 0, 0')).collision?.tick, 500000)
  assert.equal((await pair('-Z', 'Origin')).collision?.tick, 0)
  for (const [step, position] of [
    ['-X', '-2,0,0'], ['+X', '0,1,0'], ['+Z', '1,0,-2'],
  ]) {
    const miss = await pair(step, position)
    assert.equal(miss.collision, null)
    assert.equal(sceneAt(miss, 5).length, 2)
  }
})

test('the cycle fixture identifies both Iota rows through playback and rewind', async () => {
  const { program, lines, error } = await preview(source)
  assert.ok(program, error)
  assert.equal(lines.map(line => line.text).join('\n'), source.replace(/\r\n/g, '\n'))
  assert.equal(program.name, 'Zeta')
  assert.equal(program.symbol, 'ζ')
  assert.deepEqual(program.phases.map(row => row.symbol), ['τ', 'ι', 'π', 'ι'])
  assert.deepEqual(lines.filter(l => l.field).map(l => l.field), ['color', 'position', 'chirality'])
  assert.notEqual(program.phases[1], program.phases[3])
  for (const tick of [0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 4_000_000]) {
    const frame = runAt(program, tick)
    assert.equal(frame.phase.line, 7 + tick % 4)
    assert.equal(frame.phase.symbol, lines[frame.phase.line - 1].symbol)
    assert.equal(frame.color.name, 'Red')
    assert.deepEqual(frame.position, [tick, 0, 0])
  }
})

test('the fields set initial heading and chirality, and phase order comes from the program', async () => {
  const input = example.replaceAll('Zeta', 'Aster').replaceAll('ζ', 'α')
    .replace('Red', 'Blue').replace('Clockwise', 'CounterClockwise')
    .replace('Tau as τ', 'Tau as T -- alias').replace(/\n  with Iota as ι$/, '')
  const { program, error } = await preview(input)
  assert.ok(program, error)
  assert.equal(program.name, 'Aster')
  assert.equal(program.symbol, 'α')
  assert.deepEqual(runAt(program, 0).position, [0, 0, 0])
  assert.deepEqual(runAt(program, 1).position, [0, 0, 1])
  assert.equal(runAt(program, 1).color.name, 'Blue')
  assert.equal(program.spin, 'counter-clockwise')
  assert.deepEqual([0, 1, 2, 3, 4].map(i => runAt(program, i).phase.symbol), ['T', 'ι', 'π', 'T', 'ι'])
})

test('each signed color moves straight regardless of chirality or phase', async () => {
  const colors = { Red: [1, 0, 0], Cyan: [-1, 0, 0], Green: [0, 1, 0],
    Magenta: [0, -1, 0], Blue: [0, 0, 1], Yellow: [0, 0, -1] }
  for (const [color, direction] of Object.entries(colors)) {
    const input = example.replace('Red', color).replace('  with chirality as Clockwise', '')
    const { program, error } = await preview(input)
    assert.ok(program, error)
    assert.equal(program.spin, undefined)
    for (const tick of [0, 1, 5, 42]) {
      const frame = runAt(program, tick)
      assert.equal(frame.color.name, color)
      assert.deepEqual(frame.direction, direction)
      assert.deepEqual(frame.position, direction.map(n => 0 + n * tick))
    }
  }
})

test('a straight path can have a changing phase or a singleton phase', async () => {
  const straight = example.replace('Clockwise', 'Staticwise')
  const { program } = await preview(straight)
  assert.ok(program)
  assert.equal(runAt(program, 2).phase.symbol, 'π')
  assert.deepEqual(runAt(program, 2).position, [2, 0, 0])
  const { program: single } = await preview(straight.split('\n  with Iota')[0])
  assert.ok(single)
  assert.equal(runAt(single, 900).phase.symbol, 'τ')
})

test('invalid and unsupported programs show errors without running a substitute', async () => {
  for (const input of [
    null, '', 'import Other\n' + example, example.replace('Red', 'Purple'),
    example.replace('Origin', 'Elsewhere'), example.replace('Clockwise', 'Left'),
    example.replace('position', 'color'), example.replace('dynamize Zeta', 'dynamize Other'),
    example.replace('dynamize Zeta as ζ', 'dynamize Zeta as α'),
    example.replace('  with Tau', 'with Tau'), example.replace('Pi as π', 'Pi as ι'),
    example.replace('Pi as π', 'Tau as π'), example.split('\n  with Tau')[0],
    example + '\n  with Unknown', example + '\n#eval 5',
  ]) {
    const result = await preview(input)
    assert.ok(result.error)
    assert.equal(result.program, undefined)
    assert.equal(result.lines.map(l => l.text).join('\n'), input ?? '')
  }
})

test('the backend preserves CLI source locations across comments and serialization', async () => {
  const text = '-- example\r\n' + source.replace('with Pi', '-- note\n    with Pi').replaceAll('\n', '\r\n')
  const playback = JSON.parse(JSON.stringify(await loadPlayback(text)))
  const { program, lines, error } = presentProgram(text, playback)
  assert.ok(program, error)
  assert.deepEqual(program.phases.map(p => p.line), [8, 9, 11, 12])
  for (const phase of program.phases) {
    assert.equal(lines[phase.line - 1].symbol, phase.symbol)
  }
  assert.equal(lines[9].text.trim(), '-- note')
})

test('Studio uses CLI diagnostics and keeps lint, verification and display restrictions separate', async () => {
  const duplicate = example.replace('position', 'color')
  const formatted = await formatN(duplicate)
  assert.ok(formatted.ok)
  const verification = await checkN(duplicate, false)
  assert.equal(verification.ok, false)
  assert.match(verification.diagnostics[0].message, /distinct names/)
  assert.equal((await preview(duplicate)).error, verification.diagnostics[0].message)

  const bytecode = 'NVM 1\nemit τ\nloop\n'
  assert.equal((await checkN(bytecode, true)).ok, false)
  assert.equal((await checkN(bytecode, false)).ok, false)
  const valid = await checkN(example, true)
  assert.equal(valid.ok, true)
  assert.equal(valid.stdout, 'τ\nι\nπ\nι\n')
  assert.equal(valid.axiomsUsed, null)
  const unsupported = example.replace('color', 'Color')
  assert.equal((await checkN(unsupported, false)).ok, true)
  assert.match((await preview(unsupported)).error ?? '', /Unsupported field/)
})
