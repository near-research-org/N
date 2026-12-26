import assert from 'node:assert/strict'
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { before, test } from 'node:test'

const cwd = new URL('../../../Flake/Lean/', import.meta.url)
const deps = ['--import', '../../Math/Primitives.n']
const pair = `import Primitives

dynamize Magenta as NE
  with N + E at Origin
  cycle 2
`

before(() => { execFileSync('lake', ['build', 'n'], { cwd }) })

function n(args: string[], input: string, error?: RegExp) {
  const result = spawnSync('.lake/build/bin/n', args, { cwd, input, encoding: 'utf8', timeout: 10_000 })
  if (result.error) throw result.error
  assert.equal(result.status, error ? 1 : 0, result.stderr || result.stdout)
  if (error) {
    assert.match(result.stderr, error)
    assert.equal(result.stdout, '')
  }
  return result.stdout
}

test('each dynamize block checks its declared period against the computed recurrence', () => {
  const text = pair + '\ndynamize White as UNE\n  with N + U + E at Origin\n  cycle 3\n'
  const parsed = JSON.parse(n(['--parse', '-'], text))
  assert.deepEqual(parsed.interactions.map((c: { cycle: number }) => c.cycle), [2, 3])
  const { examples } = JSON.parse(n([...deps, '--run', '--json', '-'], text))
  assert.deepEqual(examples[0].closure, { start: 1, period: 2, translation: [1, 0, 1] })
  assert.equal(examples[0].interaction.cycle, 2)
  assert.equal(examples[1].interaction.cycle, 3)
  const wrong = text.replace('cycle 2', 'cycle 4')
  n(['--lint', '-'], wrong)
  for (const mode of ['--verify', '--compile', '--run']) {
    n([...deps, mode, '-'], wrong, /Line 5.*Magenta.*period 2.*expected 4/)
  }
  const compiled = n([...deps, '--compile', '-'], text)
  assert.equal(n(['--run', '-'], compiled), n([...deps, '--run', '-'], text))
  n(['--run', '-'], compiled.replace('cycle 3', 'cycle 2'), /White.*period 3.*expected 2/)
})

test('opposite primitives have period one from contact', () => {
  const input = `import Primitives

dynamize NorthSouth as NS
  with N + S at Origin
  cycle 1
`
  const { examples } = JSON.parse(n([...deps, '--run', '--json', '-'], input))
  assert.deepEqual(examples[0].closure, { start: 1, period: 1, translation: [0, 0, 0] })
  n([...deps, '--verify', '-'], input.replace('cycle 1', 'cycle 2'), /NorthSouth.*period 1.*expected 2/)
})

test('format preserves cycle comments and rejects invalid declarations', () => {
  const commented = pair.replace('  cycle 2', '  -- counted from the meeting\n  cycle 2  -- split, rejoin')
  assert.equal(n(['--format', '-'], commented.replace('  cycle 2', 'cycle   2')), commented)
  for (const invalid of ['cycle 2', '  cycle 0', '  cycle -2', '  cycle ?', '  cycle 2 3', '  cycle 2\n  cycle 2']) {
    n(['--parse', '-'], pair.replace('  cycle 2', invalid), /cycle/)
  }
  n(['--parse', '-'], 'import Primitives\n  cycle 2', /meeting before cycle/)
})

test('a mask cannot hide a failed cycle assertion', t => {
  const dir = mkdtempSync(join(tmpdir(), 'n-period-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const base = join(dir, 'Pairs.in')
  const mask = pair.replace('as NE', 'as ?').replace('N + E', 'i + k')
  const parameters = ['--base', base, ...deps, '--labels', '../../Math/Primitives.Math.n']
  writeFileSync(base, pair)
  const { examples } = JSON.parse(n([...parameters, '--run', '--json', '-'], mask))
  assert.equal(examples[0].interaction.cycle, 2)
  assert.equal(examples[0].interaction.symbol, '?')
  const wrong = mask.replace('cycle 2', 'cycle 4')
  n([...parameters, '--verify', '-'], wrong, /cycle|period/i)
  writeFileSync(base, pair.replace('cycle 2', 'cycle 4'))
  n([...parameters, '--verify', '-'], mask, /period 2.*expected 4/)
})

test('ordinary scenes only certify a cycle if the entire scene closes', () => {
  const source = readFileSync(new URL('../../N/Studio/tests/fixtures/photon.n', cwd), 'utf8')
  const claimed = source.trimEnd() + '\n  cycle 2\n'
  assert.equal(n(['--run', '-'], claimed), n(['--run', '-'], source))
  const blocked = claimed.replace('dynamize Photon', 'define Pi as π\n  with Direction as U\n  with Position at 2, -3, 2\n\ndynamize Photon')
  n(['--verify', '-'], blocked, /no closed cycle for Photon/)
})
