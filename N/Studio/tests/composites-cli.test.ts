import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { before, test } from 'node:test'
import type { Examples } from '../src/lib/program.ts'

const cwd = new URL('../../../Flake/Lean/', import.meta.url)
const composites = '../../Math/Composites.n'
const primitives = '../../Math/Primitives.n'
const steps: Record<string, number[]> = {
  N: [1, 0, 0], S: [-1, 0, 0], U: [0, 1, 0], D: [0, -1, 0], E: [0, 0, 1], W: [0, 0, -1],
}
const aliases = Object.keys(steps)
const pairs: Record<string, string> = {
  NorthEast: 'NE', NorthWest: 'NW', SouthEast: 'SE', SouthWest: 'SW',
  UpNorth: 'UN', UpSouth: 'US', DownNorth: 'DN', DownSouth: 'DS',
  UpEast: 'UE', UpWest: 'UW', DownEast: 'DE', DownWest: 'DW',
}
const bits: Record<string, string> = {
  DownWest: '100', UpEast: '011', SouthWest: '010', NorthEast: '101', DownSouth: '001', UpNorth: '110',
}
const sums: Record<string, string> = {
  NorthEast: 'i+k', NorthWest: 'i-k', SouthEast: '-i+k', SouthWest: '-i-k',
  UpNorth: 'i+j', UpSouth: '-i+j', DownNorth: 'i-j', DownSouth: '-i-j',
  UpEast: 'j+k', UpWest: 'j-k', DownEast: '-j+k', DownWest: '-j-k', Zero: '0',
}

before(() => {
  const build = spawnSync('lake', ['build', 'n'], { cwd, encoding: 'utf8', timeout: 120_000 })
  assert.equal(build.status, 0, build.stdout + build.stderr)
})

function n(args: string[], input = '', status = 0) {
  const result = spawnSync('.lake/build/bin/n', args, { cwd, input, encoding: 'utf8', timeout: 120_000 })
  if (result.error) throw result.error
  assert.equal(result.status, status, `n ${args.join(' ')}\n${result.stdout}${result.stderr}`)
  if (status) assert.ok(result.stderr.trim(), 'expected a diagnostic')
  return result
}

for (const [notation, labels] of Object.entries({
  Primitives: aliases,
  Math: ['i', '-i', 'j', '-j', 'k', '-k'],
  Physics: ['r', 'r̅', 'g', 'g̅', 'b', 'b̅'],
  Computation: Object.values(bits),
})) {
  test(`${notation} covers every unordered pair once and keeps opposite pairs at Zero`, () => {
    const base = notation === 'Primitives'
    const resultSymbol = (name: string) => {
      if (base) return name === 'Zero' ? '0' : pairs[name]
      if (notation === 'Math') return sums[name]
      return notation === 'Computation' ? bits[name] ?? '?' : '?'
    }
    const file = base ? composites : `../../Math/Composites.${notation}.n`
    const deps = base ? ['--import', primitives] :
      ['--base', composites, '--import', primitives, '--labels', `../../Math/Primitives.${notation}.n`]
    const source = readFileSync(new URL(file, cwd), 'utf8')
    assert.doesNotMatch(source, /^\s*cycle\b/m)
    const parsed = JSON.parse(n(['--parse', file]).stdout)
    assert.equal(parsed.interactions.length, 15)
    for (const claim of parsed.interactions) assert.ok(!Object.hasOwn(claim, 'cycle'))
    if (base) {
      assert.ok(source.startsWith('import Primitives\n\ndynamize NorthEast as NE\n    with N and E\n      at 3, 0, 3\n'))
    } else {
      const original = readFileSync(new URL(composites, cwd), 'utf8')
      const mapped = original.replace(/^dynamize (\w+) as \S+$/gm, (_, name) =>
        `dynamize ${name} as ${resultSymbol(name)}`
      ).replace(/\b[NSUDEW]\b/g, alias => labels[aliases.indexOf(alias)])
      assert.equal(source, mapped)
      const tree = JSON.parse(n(['--parse', composites]).stdout)
      for (const claim of tree.interactions) {
        claim.symbol = resultSymbol(claim.name)
        claim.members = claim.members.map((alias: string) => labels[aliases.indexOf(alias)])
      }
      assert.deepEqual(parsed, tree)
    }
    assert.equal(n(['--format', file]).stdout, source)
    n(['--verify', file])
    const result: Examples = JSON.parse(n(['--run', '--json', file]).stdout)
    assert.deepEqual(JSON.parse(n([...deps, '--run', '--json', '-'], source).stdout), result)
    const warnings = n(['--lint', file]).stderr.trim().split(/\r?\n/).filter(Boolean)
    assert.deepEqual(result.warnings, warnings)
    assert.equal(warnings.length, notation === 'Physics' ? 15 : notation === 'Computation' ? 9 : 0)
    assert.equal(result.axes.length, aliases.length)
    assert.equal(result.examples.length, 15)
    assert.equal(new Set(result.examples.map(s => s.interaction?.position.join(','))).size, 15)
    assert.equal(new Set(result.examples.flatMap(s => s.particles.map(p => p.position.join(',')))).size, 30)
    const missing = new Set(aliases.flatMap((a, i) => aliases.slice(i + 1).map(b => [a, b].sort().join(''))))
    for (const scene of result.examples) {
      const claim = scene.interaction
      assert.ok(claim)
      const { name, members } = claim
      assert.ok(missing.delete(members.toSorted().join('')), `Unexpected or repeated pair ${name}`)
      const zero = ['NS', 'DU', 'EW'].includes(members.toSorted().join(''))
      if (zero) assert.equal(name, 'Zero')
      else {
        assert.ok(Object.hasOwn(pairs, name), name)
        assert.deepEqual(members.toSorted(), [...pairs[name]].sort())
      }
      assert.ok(!Object.hasOwn(claim, 'cycle'))
      const symbol = resultSymbol(name)
      assert.equal(claim.symbol, symbol, name)
      if (symbol === '?') assert.ok(warnings.some(w => w.endsWith('for ' + name)), name)
      assert.equal(scene.particles.length, 2)
      assert.deepEqual(scene.collision, { tick: 1, position: claim.position })
      const [a, b] = members
      const translation = steps[a].map((n, i) => n + steps[b][i])
      assert.equal(scene.events.length, 1)
      assert.deepEqual(scene.events[0].members.toSorted(), members.toSorted())
      assert.deepEqual(scene.events[0].mix, translation)
      if (zero) {
        assert.deepEqual(translation, [0, 0, 0])
        assert.deepEqual(scene.events[0].phases, [[{
          offset: [0, 0, 0], members: ['0'], directions: [[0, 0, 0]],
        }]])
      } else {
        assert.equal(scene.events[0].phases.length, 2)
      }
      assert.deepEqual(scene.closure, { start: 1, period: zero ? 1 : 2, translation })
      for (const particle of scene.particles) {
        const { symbol, direction, position } = particle
        assert.deepEqual(direction, steps[symbol])
        assert.deepEqual(position.map((v, j) => v + direction[j]), claim.position)
        assert.equal(particle.display, labels[aliases.indexOf(symbol)])
        assert.equal(result.axes.find(a => a.symbol === symbol)?.display, particle.display)
      }
    }
    assert.equal(missing.size, 0)
    const frames = n(['--run', file, '--ticks', '5']).stdout
    if (notation === 'Math') {
      assert.match(frames, /1: i\+k \(i \+ k\) at \(3, 0, 3\)/)
      assert.match(frames, /1: -i-j \(-j \+ -i\) at \(-3, -3, 0\)/)
      assert.equal(frames.match(/^1: 0 at /gm)?.length, 3)
    }
    const compiled = n(['--compile', file]).stdout
    assert.equal(n(['--run', '-', '--ticks', '5'], compiled).stdout, frames)
  })
}

test('with and at keep separate comments and derive the period from the participants', () => {
  const source = `import Primitives

dynamize UpNorthEast as UNE
    with U and N and E  -- participants
    -- meeting point
      at Origin  -- coordinates
`
  const draft = source.replace('    with U and N', 'with U  and  N').replace('      at', 'at')
  assert.equal(n(['--format', '-'], draft).stdout, source)
  const { examples } = JSON.parse(n(['--import', primitives, '--run', '--json', '-'], source).stdout)
  assert.deepEqual(examples[0].interaction.members, ['U', 'N', 'E'])
  assert.deepEqual(examples[0].closure, { start: 1, period: 3, translation: [1, 1, 1] })
})

test('a missing or malformed clause cannot consume the next meeting', () => {
  const head = 'import Primitives\n\ndynamize NorthEast as NE\n'
  for (const clause of [
    '    with N', '    with N and', '    with N and E', '    with N E\n      at Origin',
    '    with N and E\n      at 1, 2', '    with N and E\nat Origin',
    '    with N and E\ndynamize Zero as 0\n    with U and D\n      at Origin',
  ]) {
    const error = n(['--parse', '-'], head + clause, 1)
    assert.match(error.stderr, /Line [45]/)
  }
})

test('a composite result symbol cannot contain a malformed signed sum', () => {
  for (const symbol of ['i++k', 'i+', 'i*k', 'i-+k', 'i+-k']) {
    const source = `import Primitives\n\ndynamize NorthEast as ${symbol}\n    with i and k\n      at Origin\n`
    n(['--parse', '-'], source, 1)
  }
})

test('only distinct opposite pairs can share Zero', () => {
  const source = readFileSync(new URL(composites, cwd), 'utf8')
  const verify = ['--import', primitives, '--verify', '-']
  n(verify, source.replace('with U and D', 'with D and U'))
  n(verify, source.replace('with U and D', 'with S and N'), 1)
  n(verify, source.replace('with N and S', 'with N and U'), 1)
  const mask = readFileSync(new URL('../../Math/Composites.Math.n', cwd), 'utf8')
  const blocks = mask.trim().split('\n\n')
  const reordered = [blocks[0], ...blocks.slice(1).reverse()].join('\n\n')
  const deps = ['--base', composites, '--import', primitives, '--labels', '../../Math/Primitives.Math.n', '--verify', '-']
  n(deps, reordered)
  n(deps, reordered.replace('with j and -j', 'with i and -i'), 1)
})

test('stdin imports resolve only declared, distinct members and unique encounter names', () => {
  const source = readFileSync(new URL(composites, cwd), 'utf8')
  const verify = ['--import', primitives, '--verify', '-']
  n(verify, source)
  for (const invalid of [
    source.replace('N and E', 'N and N'),
    source.replace('N and E', 'N and unknown'),
    source.replace('dynamize NorthWest', 'dynamize NorthEast'),
    source.replace('as NW', 'as NE'),
    'import Primitives\n\ndynamize Zero as 0\n    with N and E\n      at Origin\n',
    source.replace('import Primitives', 'import Other'),
  ]) {
    assert.notEqual(invalid, source)
    n(verify, invalid, 1)
  }
})

test('a masked result can share the spelling of an imported alias without changing identity', () => {
  const source = readFileSync(new URL('../../Math/Composites.Computation.n', cwd), 'utf8')
  const draft = source.replace('as 101', 'as N')
  const deps = ['--base', composites, '--import', primitives, '--labels', '../../Math/Primitives.Computation.n']
  const run = ['--run', '-', '--ticks', '2']
  const compiled = n([...deps, '--compile', '-'], draft).stdout
  const frames = n([...deps, ...run], draft).stdout
  assert.match(frames, /N \(100 \+ 001\)/)
  assert.equal(n(run, compiled).stdout, frames)
})
