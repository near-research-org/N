import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readFileSync } from 'node:fs'
import { readProgram, runAt } from '../src/lib/program.ts'

const source = readFileSync(new URL('../../../Math/FTN.lean', import.meta.url), 'utf8')
const example = `import N

define Zeta as ζ
  with color as Red
  with position as Origin
  with chirality as Clockwise

dynamize Zeta as ζ
  with Tau as τ
  with Iota as ι
  with Pi as π
  with Iota as ι`

test('the saved program identifies both Iota rows through playback and rewind', () => {
  const { program, lines, error } = readProgram(source)
  assert.ok(program, error)
  assert.equal(lines.map(line => line.text).join('\n'), source.replace(/\r\n/g, '\n'))
  assert.equal(program.name, 'Zeta')
  assert.equal(program.symbol, 'ζ')
  assert.deepEqual(program.phases.map(row => row.symbol), ['τ', 'ι', 'π', 'ι'])
  assert.deepEqual(lines.filter(l => l.field).map(l => l.field), ['color', 'position', 'chirality'])
  assert.notEqual(program.phases[1], program.phases[3])
  for (const tick of [0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 4_000_000]) {
    const frame = runAt(program, tick)
    assert.equal(frame.phase, lines[8 + tick % 4])
    assert.equal(frame.color.name, ['Red', 'Blue', 'Cyan', 'Yellow'][tick % 4])
  }
})

test('the fields set initial heading and chirality, and phase order comes from the program', () => {
  const input = example.replaceAll('Zeta', 'Aster').replaceAll('ζ', 'α')
    .replace('Red', 'Blue').replace('Clockwise', 'CounterClockwise')
    .replace('Tau as τ', 'Tau as T -- alias').replace(/\n  with Iota as ι$/, '')
  const { program, error } = readProgram(input)
  assert.ok(program, error)
  assert.equal(program.name, 'Aster')
  assert.equal(program.symbol, 'α')
  assert.deepEqual(runAt(program, 0).position, [0, 0, 0])
  assert.deepEqual(runAt(program, 1).position, [0, 0, 1])
  assert.equal(runAt(program, 1).color.name, 'Red')
  assert.deepEqual([0, 1, 2, 3, 4].map(i => runAt(program, i).phase.symbol), ['T', 'ι', 'π', 'T', 'ι'])
})

test('a straight path can have a changing phase or a singleton phase', () => {
  const straight = example.replace('Clockwise', 'Staticwise')
  const { program } = readProgram(straight)
  assert.ok(program)
  assert.equal(runAt(program, 2).phase.symbol, 'π')
  assert.deepEqual(runAt(program, 2).position, [2, 0, 0])
  const single = readProgram(straight.split('\n  with Iota')[0]).program
  assert.ok(single)
  assert.equal(runAt(single, 900).phase.symbol, 'τ')
})

test('invalid and unsupported programs show errors without running a substitute', () => {
  for (const input of [
    null, '', example.replace('import N', 'import Other'), example.replace('Red', 'Magenta'),
    example.replace('Origin', 'Elsewhere'), example.replace('Clockwise', 'Left'),
    example.replace('position', 'color'), example.replace('dynamize Zeta', 'dynamize Other'),
    example.replace('dynamize Zeta as ζ', 'dynamize Zeta as α'),
    example.replace('  with Tau', 'with Tau'), example.replace('Pi as π', 'Pi as ι'),
    example.replace('Pi as π', 'Tau as π'), example.split('\n  with Tau')[0],
    example + '\n  with Unknown', example + '\n#eval 5',
  ]) {
    const result = readProgram(input)
    assert.ok(result.error)
    assert.equal(result.program, undefined)
    assert.equal(result.lines.map(l => l.text).join('\n'), input ?? '')
  }
})
