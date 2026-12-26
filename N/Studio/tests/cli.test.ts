import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { before, test } from 'node:test'

const cwd = new URL('../../../Flake/Lean/', import.meta.url)
const example = '../../N/Studio/tests/fixtures/cycle.n'
const source = readFileSync(new URL(example, cwd), 'utf8')
const primitives = '../../Math/Primitives.n'
const computation = '../../Math/Primitives.Computation.n'
const bitDirections = ['OneHot₀', 'OneCold₀', 'OneHot₁', 'OneCold₁', 'OneHot₂', 'OneCold₂']
const names = ['North', 'South', 'Up', 'Down', 'East', 'West']
const aliases = ['N', 'S', 'U', 'D', 'E', 'W']

function invoke(command: string, args: string[], input = '') {
  const result = spawnSync(command, args, { cwd, input, encoding: 'utf8', timeout: 120_000 })
  if (result.error) throw result.error
  return result
}

before(() => {
  const build = invoke('lake', ['build', 'n'])
  assert.equal(build.status, 0, build.stdout + build.stderr)
})

function n(args: string[], input = '', status = 0) {
  const result = invoke('.lake/build/bin/n', args, input)
  assert.equal(result.status, status, `n ${args.join(' ')}\n${result.stdout}${result.stderr}`)
  if (status) assert.ok(result.stderr.trim(), 'expected a diagnostic')
  return result.stdout
}

test('Primitives uses the same compass symbols in aliases, directions and playback', () => {
  const input = readFileSync(new URL(primitives, cwd), 'utf8')
  assert.match(input, /^dynamize North     as N\n    with Direction as N\n     and Position  at 1, 0, 0/m)
  n(['--parse', '-'], input.replace('with Direction', 'and Direction'), 1)
  n(['--parse', '-'], input.replace('and Position', 'with Position'), 1)
  const scene = JSON.parse(n(['--run', '--json', primitives]))
  assert.deepEqual(scene.particles.map((p: { name: string }) => p.name), names)
  assert.deepEqual(scene.particles.map((p: { symbol: string }) => p.symbol), aliases)
  const parsed = JSON.parse(n(['--parse', primitives]))
  assert.deepEqual(parsed.definitions.map((d: {rows: {symbol: string}[]}) => d.rows[0].symbol), aliases)
  assert.equal(n(['--format', primitives]), input)
  assert.equal(n(['--format', '-'], input.replace(/ +/g, ' ')), input)
  const legacy = input.replaceAll('dynamize ', 'define ').replaceAll('  and ', '  with ')
  assert.equal(n(['--compile', '-'], legacy), n(['--compile', primitives]))
  n(['--verify', primitives])
  n(['--lint', primitives])
  const play = ['--run', '-', '--ticks', '8']
  assert.equal(n(play, n(['--compile', primitives])), n(play, input))
  for (const bad of ['\u0305', 'x\u0305\u0305', 'x\u0305y']) {
    n(['--parse', '-'], input.replace('as S', 'as ' + bad), 1)
  }
})

test('primitive formatting aligns fields and preserves bare symbols and comments', () => {
  for (const symbol of ['-i', '011']) {
    const source = `dynamize ${symbol} -- heading\nwith Direction as ${symbol}\nand Position at -1,0,0`
    const formatted = n(['--format', '-'], source)
    assert.equal(formatted, [
      `dynamize ${symbol}  -- heading`,
      `    with Direction as ${symbol}`,
      '     and Position  at -1, 0, 0',
      '',
    ].join('\n'))
    n(['--format', '--check', '-'], formatted)
  }
})

test('compass words and Cartesian directions encode the same six unit steps', () => {
  const source = readFileSync(new URL(primitives, cwd), 'utf8')
  const expected = n(['--compile', primitives])
  for (const directions of [
    names,
    ['x', 'x̅', 'y', 'y̅', 'z', 'z̅'],
    ['+X', '-X', '+Y', '-Y', '+Z', '-Z'],
  ]) {
    const input = source.replace(/Direction as (\w+)/g, (_, key) => 'Direction as ' + directions[aliases.indexOf(key)])
    assert.notEqual(input, source)
    assert.equal(n(['--compile', '-'], input), expected)
  }
  for (const diagonal of ['NE', 'UNE', 'DSW']) {
    n(['--verify', '-'], source.replace('Direction as N', 'Direction as ' + diagonal), 1)
  }
})

test('masks preserve all six trajectories and lint cleanly', () => {
  const parsed = JSON.parse(n(['--parse', primitives]))
  const base = JSON.parse(n(['--run', '--json', primitives]))
  const unmasked = n(['--run', primitives, '--ticks', '3'])
  const masks = {
    Math: ['i', '-i', 'j', '-j', 'k', '-k'],
    Physics: ['r', 'r̅', 'g', 'g̅', 'b', 'b̅'],
    Computation: ['100', '011', '010', '101', '001', '110'],
  }
  for (const [notation, symbols] of Object.entries(masks)) {
    const file = `../../Math/Primitives.${notation}.n`
    const input = readFileSync(new URL(file, cwd), 'utf8')
    const colors = ['Red', 'AntiRed', 'Green', 'AntiGreen', 'Blue', 'AntiBlue']
    const displayNames = notation === 'Physics' ? colors : symbols.map(() => '')
    const headers = input.split('\n').filter(line => line.startsWith('dynamize ')).map(line => line.split(/ +/))
    assert.deepEqual(headers, symbols.map((symbol, i) => notation === 'Physics'
      ? ['dynamize', colors[i], 'as', symbol] : ['dynamize', symbol]))
    const tree = JSON.parse(n(['--parse', file]))
    const expectedTree = structuredClone(parsed)
    const rows = symbols.map((symbol, i) => {
      const block = expectedTree.definitions[i]
      block.header.name = displayNames[i]
      block.header.symbol = symbol
      block.rows[0].symbol = notation === 'Computation' ? bitDirections[i] : symbol
      return { symbol, line: block.header.line }
    })
    assert.deepEqual(tree, expectedTree)
    assert.equal(n(['--format', file]), input)
    assert.equal(n(['--format', '-'], input.replaceAll(' as ', '   as  ')), input)

    const lint = invoke('.lake/build/bin/n', ['--lint', file])
    assert.equal(lint.status, 0, lint.stderr)
    assert.equal(lint.stderr, '')
    n(['--verify', file])
    const scene = JSON.parse(n(['--run', '--json', file]))
    const particles = base.particles.map((p: object, i: number) => ({
      ...p, name: displayNames[i], ...(notation === 'Computation' ? { axisSymbol: bitDirections[i] } : {}),
    }))
    const expectedRows = rows.map((row, i) => ({ ...row, name: displayNames[i] }))
    assert.deepEqual(scene, { ...base, particles, mask: { rows: expectedRows, warnings: [] } })
    assert.deepEqual(JSON.parse(n(['--base', primitives, '--run', '--json', '-'], input)), scene)

    const frames = n(['--run', file, '--ticks', '3'])
    assert.equal(n(['--run', '-', '--ticks', '3'], n(['--compile', file])), frames)
    const expected = unmasked.replace(/[NSUDEW](?= at )/g, key => {
      const i = aliases.indexOf(key)
      return notation === 'Computation' ? `${symbols[i]} (${bitDirections[i]})` : symbols[i]
    })
    assert.equal(frames, expected)
  }
})

test('repeated direction words come from source and leave binary particle symbols distinct', () => {
  const source = readFileSync(new URL(computation, cwd), 'utf8')
  const deps = ['--base', primitives]
  const edit = source.replace(/Direction as OneHot[₀₁₂]/g, 'Direction as Keep')
  const scene = JSON.parse(n([...deps, '--run', '--json', '-'], edit))
  assert.deepEqual(scene.mask.rows.map((r: {symbol: string}) => r.symbol), ['100', '011', '010', '101', '001', '110'])
  assert.deepEqual(scene.particles.map((p: {axisSymbol: string}) => p.axisSymbol),
    ['Keep', 'OneCold₀', 'Keep', 'OneCold₁', 'Keep', 'OneCold₂'])
  const compiled = n([...deps, '--compile', '-'], edit)
  assert.match(compiled, /^label N 100 Keep$/m)
  const frames = n([...deps, '--run', '-'], edit)
  assert.match(frames, /100 \(Keep\) at \(1, 0, 0\)/)
  assert.equal(n(['--run', '-'], compiled), frames)
  n([...deps, '--verify', '-'], source.replace('dynamize 010', 'dynamize 100'), 1)
  n(['--run', '-'], compiled.replace('label U 010', 'label U 100'), 1)
})

test('binary labels are confined to masks and validated during playback', () => {
  const mask = readFileSync(new URL(computation, cwd), 'utf8')
  const compiled = n(['--compile', computation])
  assert.match(compiled, /^label E 001 OneHot₂$/m)
  const bare = mask.replace(/^(dynamize (\d+)\n +with Direction as )\S+/gm, '$1$2')
  const plain = n(['--base', primitives, '--run', '-'], bare)
  assert.match(plain, /001 at \(0, 0, 1\)/)
  n(['--base', primitives, '--verify', '-'], bare.replace('Direction as 001', 'Direction as 000'), 1)
  n(['--run', '-'], compiled.replace('label E 001 OneHot₂', 'label E 001 000'), 1)
  for (const invalid of ['002', '01a', '-01']) {
    n(['--parse', '-'], bare.replace('dynamize 001', 'dynamize ' + invalid), 1)
    n(['--parse', '-'], bare.replace('Direction as 001', 'Direction as ' + invalid), 1)
    n(['--run', '-'], compiled.replace('label E 001', 'label E ' + invalid), 1)
  }
  n(['--parse', '-'], bare.replace('dynamize 001', 'dynamize 001 as 001'), 1)
  const base = readFileSync(new URL(primitives, cwd), 'utf8')
  n(['--verify', '-'], base.replace('as N', 'as 100'), 1)
})

test('unknown mask symbols warn and display a literal question mark', () => {
  const source = readFileSync(new URL(computation, cwd), 'utf8')
  const input = source.replace('dynamize 011', 'dynamize ?').replace('Direction as OneCold₀', 'Direction as S')
  const lint = invoke('.lake/build/bin/n', ['--base', primitives, '--lint', '-'], input)
  assert.equal(lint.status, 0, lint.stderr)
  assert.match(lint.stderr.trim(), /^Line 5.*warning.*$/i)
  const frames = n(['--base', primitives, '--run', '-'], input)
  assert.match(frames, /\? at /)
})

test('renamed primitives match unique starting positions without changing motion', () => {
  const input = readFileSync(new URL('../../Math/Primitives.Math.n', cwd), 'utf8')
  const withBase = ['--base', primitives]
  n(['--parse', '-'], 'mask Primitives as Math\n  and North as i\n', 1)
  const blocks = input.trimEnd().split('\n\n')
  const reversed = blocks.toReversed().join('\n\n')
  assert.equal(n([...withBase, '--run', '-'], reversed), n([...withBase, '--run', '-'], input))
  for (const invalid of [
    input.replace('dynamize i', 'dynamize Axis as i').replace('dynamize -i', 'dynamize Axis as -i'),
    input.replace('dynamize -i', 'dynamize North as -i'), input.replaceAll('-i', 'i'),
    blocks.slice(1).join('\n\n'), input + '  and Position at Origin\n',
    input.replace('1, 0, 0', '0, 1, 0'), input.replace('Direction as i', 'Direction as j'),
    blocks.map(block => block.split('\n')[0]).join('\n'),
    input + '  and Direction as N\n', input + 'dynamize Other as ω\n',
  ]) {
    assert.notEqual(invalid, input)
    for (const mode of ['--verify', '--compile', '--run']) assert.equal(n([...withBase, mode, '-'], invalid, 1), '')
  }
})

test('unknown particle aliases warn and remain separate in ordinary scenes', () => {
  const base = readFileSync(new URL(primitives, cwd), 'utf8')
  const input = base.replace(/^(dynamize \w+ +as ).+$/gm, '$1?')
  const lint = invoke('.lake/build/bin/n', ['--lint', '-'], input)
  assert.equal(lint.status, 0, lint.stderr)
  assert.equal(lint.stderr.match(/warning/gi)?.length, 6)
  assert.equal(n(['--format', '-'], input), input)
  n(['--verify', '-'], input)
  const play = ['--run', '-', '--ticks', '3']
  const expected = n(play, base).replace(/[NSUDEW](?= at )/g, '?')
  assert.equal(n(play, input), expected)
  assert.equal(n(play, n(['--compile', '-'], input)), expected)
  for (const invalid of [
    base.replace('dynamize North', 'dynamize ?'), base.replace('Direction as N', 'Direction as ?'),
    base.replace('1, 0, 0', '?, 0, 0'),
  ]) {
    assert.equal(n(['--parse', '-'], invalid, 1), '')
  }
})

test('unknown cycle aliases and phases survive compilation without weakening fields', () => {
  const cycle = source.replaceAll('as ζ', 'as ?').replaceAll('as ι', 'as ?').replace('as π', 'as ?')
  const lint = invoke('.lake/build/bin/n', ['--lint', '-'], cycle)
  assert.equal(lint.status, 0, lint.stderr)
  assert.equal(lint.stderr.match(/warning/gi)?.length, 5)
  n(['--verify', '-'], cycle)
  const expected = 'τ\n?\n?\n?\n'
  assert.equal(n(['--run', '-'], cycle), expected)
  assert.equal(n(['--run', '-'], n(['--compile', '-'], cycle)), expected)
  assert.equal(n(['--parse', '-'], source.replace('as Red', 'as ?'), 1), '')
})

test('the draft closes logically while the pair keeps translating on the lattice', () => {
  const file = '../../N/Studio/tests/fixtures/photon.n'
  const draft = readFileSync(new URL(file, cwd), 'utf8')
  const tree = JSON.parse(n(['--parse', file]))
  assert.deepEqual(tree.definitions.map((d: { header: { symbol: string } }) => d.header.symbol), ['τ', 'ι'])
  const interaction = {
    line: 9, name: 'Photon', symbol: 'γ', meetingLine: 10, members: ['τ', 'ι'], position: [1, 0, 1],
  }
  assert.deepEqual(tree.interaction, interaction)
  n(['--lint', file])
  n(['--verify', file])
  const formatted = n(['--format', '-'], draft.replaceAll(', ', ',').replace('τ + ι', 'τ+ι'))
  assert.equal(formatted, draft)
  const scene = JSON.parse(n(['--run', '--json', file]))
  assert.deepEqual(scene, {
    particles: [
      { name: 'Tao', symbol: 'τ', line: 1, position: [0, 0, 1], direction: [1, 0, 0] },
      { name: 'Iota', symbol: 'ι', line: 5, position: [1, 0, 0], direction: [0, 0, 1] },
    ],
    collision: { tick: 1, position: [1, 0, 1] },
    interaction,
    events: [{
      tick: 1, position: [1, 0, 1], members: ['τ', 'ι'],
      mix: [1, 0, 1],
      phases: [
        [{ offset: [0, 0, 0], members: ['τ', 'ι'], directions: [[1, 0, 0], [0, 0, 1]] }],
        [
          { offset: [0, 0, 1], members: ['τ'], directions: [[0, 0, 1]] },
          { offset: [1, 0, 0], members: ['ι'], directions: [[1, 0, 0]] },
        ],
      ],
    }],
    closure: { start: 1, period: 2, translation: [1, 0, 1] },
  })
  const bare = draft.split('dynamize')[0]
  assert.equal(JSON.parse(n(['--parse', '-'], bare)).interaction, null)
  assert.deepEqual(JSON.parse(n(['--run', '--json', '-'], bare)), { ...scene, interaction: null })
  const output = n(['--run', file, '--ticks', '10'])
  const frames = output.trim().split('\n')
  assert.equal(frames.length, 10)
  assert.equal(frames[1], '1: γ (τ + ι) at (1, 0, 1) [collision, mix (1, 0, 1)]')
  assert.match(frames[2], /τ.*\(1, 0, 2\).*ι.*\(2, 0, 1\)/)
  assert.match(frames[3], /γ \(τ \+ ι\) at \(2, 0, 2\)/)
  assert.match(frames[4], /τ.*\(2, 0, 3\).*ι.*\(3, 0, 2\)/)
  assert.match(frames[9], /γ \(τ \+ ι\) at \(5, 0, 5\)/)
  assert.equal(n(['--run', '-', '--ticks', '10'], n(['--compile', file])), output)
  for (const input of [
    draft.replace('τ + ι', 'τ + τ'), draft.replace('τ + ι', 'τ + α'),
    draft.replace('at 1, 0, 1', 'at 2, 0, 2'),
    draft.replace('Photon', 'Iota'), draft.replace('as γ', 'as τ'),
  ]) {
    for (const command of ['--verify', '--compile', '--run']) assert.equal(n([command, '-'], input, 1), '')
  }
  for (const invalid of [
    draft.replace('+x', 'XY'), draft.replace('0, 0, 1', '0, 0.5, 1'),
    draft.replace('as ι', 'as τ'), draft.replace('Iota', 'Tao'),
    draft.replace('  with Direction as +Z', ''), draft.replace('Position  at', 'Position  as'),
  ]) {
    assert.equal(n(['--run', '--json', '-'], invalid, 1), '')
  }
})

const axes = Object.entries({
  '+X': [1, 0, 0], '+Y': [0, 1, 0], '+Z': [0, 0, 1],
  '-X': [-1, 0, 0], '-Y': [0, -1, 0], '-Z': [0, 0, -1],
})
const add = (a: number[], b: number[]) => a.map((x, k) => x + b[k])

test('24 perpendicular pairs exchange steps and six opposite pairs collapse at contact', () => {
  let exchanges = 0
  let collapses = 0
  for (const [a, first] of axes) for (const [b, second] of axes) {
    const input = `define A as α
  with Direction as ${a}
  with Position at Origin
define B as β
  with Direction as ${b}
  with Position at Origin`
    const { events, closure } = JSON.parse(n(['--run', '--json', '-'], input))
    const sum = add(first, second)
    assert.deepEqual(events[0].mix, sum)
    if (a === b) {
      assert.deepEqual(events[0].phases, [])
      assert.equal(closure, null)
      assert.equal(n(['--run', '-', '--ticks', '5'], input).trim().split('\n').length, 1)
    } else if (sum.every(x => x === 0)) {
      assert.deepEqual(events, [{
        tick: 0, position: [0, 0, 0], members: ['α', 'β'], mix: [0, 0, 0],
        phases: [[{ offset: [0, 0, 0], members: ['0'], directions: [[0, 0, 0]] }]],
      }])
      assert.deepEqual(closure, { start: 0, period: 1, translation: [0, 0, 0] })
      collapses++
    } else {
      assert.deepEqual(events[0].phases, [
        [{ offset: [0, 0, 0], members: ['α', 'β'], directions: [first, second] }],
        [
          { offset: second, members: ['α'], directions: [second] },
          { offset: first, members: ['β'], directions: [first] },
        ],
      ])
      assert.deepEqual(closure, { start: 0, period: 2, translation: sum })
      exchanges++
    }
  }
  assert.equal(exchanges, 24)
  assert.equal(collapses, 6)
})

test('source and compiled playback keep one zero at the meeting site', () => {
  const input = `define A as α
  with Direction as +X
  with Position at -1, 2, -3
define B as β
  with Direction as -X
  with Position at 3, 2, -3`
  const { closure } = JSON.parse(n(['--run', '--json', '-'], input))
  assert.deepEqual(closure, { start: 2, period: 1, translation: [0, 0, 0] })
  const args = ['--run', '-', '--ticks', '7']
  const output = n(args, input)
  assert.equal(n(args, n(['--compile', '-'], input)), output)
  const frames = output.trim().split('\n')
  assert.match(frames[1], /α.*\(0, 2, -3\).*β.*\(2, 2, -3\)/)
  assert.deepEqual(frames.slice(2), [2, 3, 4, 5, 6].map(t => `${t}: 0 at (1, 2, -3)`))
  const named = input + '\n\ndynamize Zero as 0\n    with α and β\n      at 1, 2, -3'
  assert.equal(n(args, named), output)
  assert.equal(n(args, n(['--compile', '-'], named)), output)
})

test('a later arrival meets the stationary result and leaves the new interaction unresolved', () => {
  const input = `define A as α
  with Direction as +X
  with Position at -1, 0, 0
define B as β
  with Direction as -X
  with Position at 1, 0, 0
define C as γ
  with Direction as +Y
  with Position at 0, -4, 0`
  const { events, closure } = JSON.parse(n(['--run', '--json', '-'], input))
  assert.equal(closure, null)
  assert.equal(events.length, 2)
  assert.equal(events[0].tick, 1)
  assert.deepEqual(events[1], {
    tick: 4, position: [0, 0, 0], members: ['α', 'β', 'γ'], mix: [0, 1, 0], phases: [],
  })
})

test('three to six colors visit all peer orders and close with their own unit step', () => {
  for (let k = 3; k <= 6; k++) {
    const colors = axes.slice(0, k)
    const names = [...'τιπσκν'].slice(0, k)
    const definitions = colors.map(([axis], i) =>
      `define P${i} as ${names[i]}\n  with Direction as ${axis}\n  with Position at Origin`)
    const input = definitions.join('\n\n') + `\n\ndynamize Composite as χ\n  with ${names.join(' + ')} at Origin\n`
    const { events, interaction, closure } = JSON.parse(n(['--run', '--json', '-'], input))
    const total = colors.map(([, v]) => v).reduce(add)
    assert.deepEqual(interaction.members, names)
    assert.deepEqual(closure, { start: 0, period: k, translation: total })
    assert.equal(events.length, 1)
    assert.deepEqual(events[0].mix, total)
    assert.equal(events[0].phases.length, k)

    // Enumerate paths independently, combining coincident offsets only for display.
    const phases = Array.from({ length: k }, () => new Map<string, Set<string>>())
    for (const [i, [, own]] of colors.entries()) {
      function walk(offset: number[], incoming: number[], remaining: number[][]) {
        const phase = phases[k - remaining.length - 1]
        const key = offset.join(',')
        if (!phase.has(key)) phase.set(key, new Set())
        phase.get(key)!.add(names[i]).add(incoming.join(','))
        if (!remaining.length) assert.deepEqual(add(offset, own), total)
        for (const v of remaining) walk(add(offset, v), v, remaining.filter(w => w !== v))
      }
      walk([0, 0, 0], own, colors.map(([, v]) => v).filter(v => v !== own))
    }
    for (const [index, expected] of phases.entries()) {
      const sites = events[0].phases[index]
      assert.equal(sites.length, expected.size)
      const actual = new Map()
      for (const site of sites) {
        actual.set(site.offset.join(','), new Set([...site.members, ...site.directions.map(String)]))
      }
      assert.deepEqual(actual, expected, `${k} colors at phase ${index}`)
    }
  }
})

test('an earlier, independent encounter does not invalidate the named one', () => {
  const draft = readFileSync(new URL('../../N/Studio/tests/fixtures/photon.n', cwd), 'utf8')
  const input = `define A as α
  with Direction as +X
  with Position at 0, 10, 0
define B as β
  with Direction as +Z
  with Position at 0, 10, 0
` + draft
  n(['--verify', '-'], input)
  const { events } = JSON.parse(n(['--run', '--json', '-'], input))
  assert.deepEqual(events.map((e: { tick: number }) => e.tick), [0, 1])
  assert.deepEqual(events[1].members, ['τ', 'ι'])
  assert.match(n(['--run', '-', '--ticks', '2'], input), /γ \(τ \+ ι\)/)
})

test('a third arrival at the next merge prevents a false cycle certificate', () => {
  const pair = readFileSync(new URL('../../N/Studio/tests/fixtures/photon.n', cwd), 'utf8').split('dynamize')[0]
  const input = pair + `define Pi as π
  with Direction as +Y
  with Position at 2, -3, 2`
  const { events, closure } = JSON.parse(n(['--run', '--json', '-'], input))
  assert.equal(closure, null)
  assert.deepEqual(events.map((e: { tick: number }) => e.tick), [1, 3])
  assert.deepEqual(events[1].phases, [])
  assert.deepEqual(events[1].members, ['τ', 'ι', 'π'])
  assert.equal(n(['--run', '-', '--ticks', '10'], input).trim().split('\n').length, 4)
})

test('parsing, formatting and linting do not require successful verification', () => {
  for (const invalid of [
    source.replace('position', 'color'),
    source.replace('as π', 'as τ'),
    source.replace('dynamize Zeta', 'dynamize Beta'),
  ]) {
    const tree = n(['--parse', '-'], invalid)
    assert.match(tree, /Zeta/)
    if (invalid.includes('Beta')) assert.match(tree, /Beta/)
    const formatted = n(['--format', '-'], invalid)
    n(['--format', '--check', '-'], formatted)
    n(['--lint', '-'], formatted)
    for (const mode of ['--verify', '--compile', '--run']) {
      assert.equal(n([mode, '-'], formatted, 1), '')
    }
  }
})

test('style warnings and noncanonical spacing do not block the execution pipeline', () => {
  n(['--lint', example])
  n(['--format', '--check', example])
  const warning = source.replace('color', 'Color')
  n(['--lint', '-'], warning, 1)
  const messy = warning.replace('define Zeta', 'define   Zeta')
  n(['--format', '--check', '-'], messy, 1)
  assert.equal(n(['--format', '-'], messy), warning)
  n(['--verify', '-'], messy)
  const code = n(['--compile', '-'], messy)
  assert.equal(n(['--run', '-'], code), n(['--run', '-'], messy))
})

test('compiled playback preserves repeated ticks and wraps at the end of the cycle', () => {
  const tree = JSON.parse(n(['--parse', example]))
  assert.deepEqual(tree.dynamize.rows.map((r: {symbol: string}) => r.symbol), ['τ', 'ι', 'π', 'ι'])
  const code = n(['--compile', example])
  assert.ok(code.trim() && code.trim() !== source.trim())
  assert.equal(code, n(['--compile', '-'], source))
  const cycle = 'τ\nι\nπ\nι\n'
  assert.equal(n(['--run', example]), cycle)
  assert.equal(n(['--run', '-'], code), cycle)
  assert.equal(n(['--run', '-', '--ticks', '9'], code), cycle + cycle + 'τ\n')
  assert.equal(n(['--run', '-', '--ticks', '0'], code), '')
})

test('invalid syntax and invalid CLI arguments produce diagnostics', () => {
  for (const mode of ['--parse', '--format', '--lint', '--verify', '--compile', '--run']) {
    n([mode, '-'], source + '#eval 5\n', 1)
  }
  n(['--unknown', example], '', 2)
  n(['--run', example, '--ticks', '-1'], '', 2)
})

test('the runtime checks the entire instruction stream before producing output', () => {
  const code = n(['--compile', example])
  for (const broken of [
    code.replace('NVM 1', 'NVM 2'),
    code.replace('emit π', 'exit'),
    code.replace('emit π', 'emit #eval'),
    code.replace('loop', ''),
    code + 'emit β\n',
    'NVM 1\nloop\n',
  ]) {
    assert.equal(n(['--run', '-'], broken, 1), '')
  }
})

test('JSON playback carries verified source rows and the same cycle as plain playback', () => {
  const args = ['--run', '--json', '-']
  assert.equal(n(['--run', '--json', example]), n(args, source))
  const input = '-- note\r\n' + source.replaceAll('\n', '\r\n')
  const result = JSON.parse(n(args, input))
  const tree = JSON.parse(n(['--parse', '-'], input))
  assert.deepEqual(result, {
    definition: tree.define.header, fields: tree.define.rows,
    dynamics: tree.dynamize.header, cycle: tree.dynamize.rows,
  })
  assert.deepEqual(result.cycle.map((row: { line: number }) => row.line), [8, 9, 10, 11])
  assert.deepEqual(result.cycle.map((row: { symbol: string }) => row.symbol),
    n(['--run', '-'], input).trim().split('\n'))
  for (const invalid of [source.replace('color', 'position'), source + '#eval 5\n']) {
    const json = invoke('.lake/build/bin/n', args, invalid)
    assert.equal(json.status, 1)
    assert.equal(json.stdout, '')
    assert.equal(json.stderr, invoke('.lake/build/bin/n', ['--run', '-'], invalid).stderr)
  }
  assert.equal(n(args, n(['--compile', example]), 1), '')
})
