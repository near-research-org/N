import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { test } from 'node:test'
import { currentParticleSymbol, polToNamedColor, stepLatticeDiscrete, attachWasmExports, type LatticeParticle } from '../src/lib/lattice.ts'
import { describeUniverse, ISOLATED_SOURCE, MIXED_PRIME_SOURCE, parseUniverse } from '../src/lib/universe.ts'
import { getNWasmRuntime } from '../src/lib/wasm-runtime.ts'

// Requires Physics.Encounter built in n-dev. All test declarations live on stdin.
function lean(source: string, expectError?: RegExp) {
  const result = spawnSync('docker', [
    'exec', '-i', '-e', 'LEAN_PATH=/workspace/N/Flake/Lean/.lake/build/lib/lean',
    'n-dev', 'lean', '--trust=0', '--stdin',
  ], { input: 'import Physics.Encounter\n' + source, encoding: 'utf8', timeout: 15_000 })
  if (result.error) throw result.error
  const log = result.stderr + result.stdout
  assert.equal(result.status, expectError ? 1 : 0, log.slice(0, 1500))
  if (expectError) assert.match(log, expectError)
  return result.stdout.trim().split('\n')
}

const bases = ['Red', 'Green', 'Blue', 'Cyan', 'Magenta', 'Yellow']
const phases = ['τ', 'ι', 'π', 'ι′']
const symbols = ['g', 'γ', 'W', 'Z']
const rays = bases.flatMap(base => phases.map((phase, i) => ({ base, phase, i })))
const offsets = ['1,0,0', '-1,0,0', '0,1,0', '0,-1,0', '0,0,1', '0,0,-1', '2,-1,3']

// Elaborate the actual Studio presets and both spellings of all 24 rays.
// Compute the reference transitions inside Lean, independently of viewer motion.
function reference() {
  // Check Studio's exported syntax in Lean at the two equal-symbol, unequal-site frames.
  const snapshots: string[] = []
  let ps = parseUniverse(MIXED_PRIME_SOURCE)
  for (let t = 0; t <= 10; t++) {
    if (t === 6 || t === 10) {
      const source = describeUniverse(ps, 'saved' + t)
      assert.ok(source)
      snapshots.push(source, `example : _stdin.saved${t}.initial = Physics.Encounter.approach.frame ${t} := rfl`)
    }
    ps = stepLatticeDiscrete(ps).next
  }
  const declarations = rays.map(({ base, phase, i }, n) => `
dynamize universe probe${n}
    with ${phase} on ${base} at (0,0,0)
dynamize universe alias${n}
    with ${symbols[i]} on ${base} at (0,0,0)
example : _stdin.probe${n}.initial = _stdin.alias${n}.initial := rfl`)
  return lean(`
open N.World
${ISOLATED_SOURCE}
${MIXED_PRIME_SOURCE}
example : _stdin.isolated.initial = Physics.Encounter.isolated.initial := rfl
example : _stdin.approach.initial = Physics.Encounter.approach.initial := rfl
${snapshots.join('\n')}
${declarations.join('\n')}

def coords (p : Site) := s!"{p.1},{p.2.1},{p.2.2}"
def rayCode (a : Ray) : String :=
  let color := match a.base with
    | .red => "red" | .green => "green" | .blue => "blue"
    | .cyan => "cyan" | .magenta => "magenta" | .yellow => "yellow"
  let phase := match a.phase with
    | .tau => "g" | .iota => "γ" | .pi => "W" | .iotaPrime => "Z"
  s!"{color} {phase} {coords a.pos} {coords a.velocity}"
def emit : Scene → IO Unit
  | .single a => IO.println (rayCode a)
  | .pair a b => IO.println s!"{rayCode a} | {rayCode b}"

#eval do
  for seed in [Physics.Encounter.isolated, Physics.Encounter.approach] do
    for t in [:14] do emit (seed.frame t)
  let seeds := [${rays.map((_, n) => '_stdin.probe' + n).join(', ')}]
  let offsets : List Site := [${offsets.map(pos => '(' + pos + ')').join(', ')}]
  for first in seeds do
    let .single a := first.initial | throw (IO.userError "expected single")
    emit first.initial
    emit (step first.initial)
    for second in seeds do
      let .single b := second.initial | throw (IO.userError "expected single")
      if a.phase.moves != b.phase.moves then
        for pos in offsets do emit (step (.pair a { b with pos := pos }))
`)
}

function project(ps: LatticeParticle[]) {
  return ps.map(p =>
    `${polToNamedColor(p.basePol)} ${currentParticleSymbol(p)} ${p.ix},${p.iy},${p.iz} ${p.vel}`
  ).join(' | ')
}

function checkViewer(expected: string[], backend: string) {
  let index = 0
  function check(ps: LatticeParticle[], label: string) {
    assert.equal(project(ps), expected[index++], `${backend} ${label}`)
  }
  for (const source of [ISOLATED_SOURCE, MIXED_PRIME_SOURCE]) {
    let ps = parseUniverse(source)
    for (let t = 0; t < 14; t++) {
      check(ps, `${source}, tick ${t}`)
      // Same symbols at 6 and 10, different sites. Both must resume from syntax.
      const saved = describeUniverse(ps, 'snapshot')
      assert.ok(saved)
      const next = stepLatticeDiscrete(ps).next
      assert.equal(project(stepLatticeDiscrete(parseUniverse(saved)).next), project(next))
      ps = next
    }
  }
  // Both mover orders, all six contact directions (follow, push, reversal guard)
  // and one separated pair for every allowed ordered combination of base and phase.
  for (const a of rays) {
    const source = `dynamize universe probe\n    with ${a.phase} on ${a.base} at (0,0,0)`
    const single = parseUniverse(source)
    check(single, source)
    assert.deepEqual(parseUniverse(source.replace(a.phase, symbols[a.i])), single)
    check(stepLatticeDiscrete(single).next, source)
    for (const b of rays) {
      if (a.i % 2 === b.i % 2) continue
      for (const pos of offsets) {
        const pair = `${source}\n     and ${b.phase} on ${b.base} at (${pos})`
        check(stepLatticeDiscrete(parseUniverse(pair)).next, pair)
      }
    }
  }
  assert.equal(index, expected.length)
}

test('Studio and Lean agree on both 14-frame runs, all single rays and 2,016 ordered pair steps', async () => {
  const expected = reference()
  checkViewer(expected, 'JS')
  attachWasmExports((await getNWasmRuntime()).exports)
  checkViewer(expected, 'WASM')
})

test('Lean and Studio reject setups outside the supported fragment', () => {
  const invalid: [string, RegExp][] = [
    ['τ on Red at (0,0,0)\n     and ι on Cyan at (0,0,0)', /distinct sites/],
    ['τ on Red at (0,0,0)\n     and π on Cyan at (1,0,0)', /opposite phase parity/],
    ['ι on Red at (0,0,0)\n     and ι′ on Cyan at (1,0,0)', /opposite phase parity/],
    ['τ on White at (0,0,0)', /expected a base orbit/],
    ['H on Red at (0,0,0)', /expected one of τ/],
    ['τ on Red at (0,0,0)\n     and ι on Cyan at (1,0,0)\n     and τ on Green at (1,1,1)', /unexpected token 'and'/],
  ]
  for (const [rows, error] of invalid) {
    const source = `dynamize universe invalid\n    with ${rows}`
    assert.throws(() => parseUniverse(source))
    lean(source, error)
  }
  for (const [source, error] of [
    [ISOLATED_SOURCE.replace('    with', 'with'), /expected checkColGt/],
    [ISOLATED_SOURCE.replace('isolated', 'with'), /expected identifier/],
  ] as const) {
    assert.throws(() => parseUniverse(source))
    lean(source, error)
  }
})
