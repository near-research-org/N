import assert from 'node:assert/strict'
import { test } from 'node:test'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { loadPlayback } from '../src/lib/n-cli.ts'
import { presentProgram, runAt } from '../src/lib/program.ts'

function lake(args: string[], input?: string) {
  const result = spawnSync('lake', args, {
    cwd: new URL('../../../Flake/Lean/', import.meta.url),
    input, encoding: 'utf8', timeout: 300_000,
  })
  if (result.error) throw result.error
  return result
}

test('Studio presents the same cycle as the verified CLI output', async () => {
  const build = lake(['build', 'N', 'n'])
  assert.equal(build.status, 0, build.stdout + build.stderr)

  const deps = lake(['env', 'lean', '--deps', '../../N/Verifier.lean'])
  assert.equal(deps.status, 0, deps.stdout + deps.stderr)
  assert.equal(deps.stdout.trim(), '')

  const check = lake(['env', 'lean', '--trust=0', '--stdin'], `import N
#print axioms N.Verifier.validFields
#print axioms N.Verifier.validPhases
#print axioms N.Verifier.matches
#print axioms N.Verifier.verify
#print axioms N.verify
#print axioms N.compile
#print axioms N.Code.atTick
#print axioms N.phases
#print axioms N.phase_closure
#print axioms N.pair_cycle

-- One full period returns to the same instruction from every starting tick.
example (c : N.Code) (t : Nat) : c.atTick (t + c.period) = c.atTick t := by
  unfold N.Code.atTick
  simp only [Nat.add_mod_right]

def ensure (ok : Bool) : IO Unit := unless ok do throw (IO.userError "program mismatch")
#eval show IO Unit from do
  let source ← IO.FS.readFile "../../N/Studio/tests/fixtures/cycle.n"
  let .ok p := N.parse source | throw (IO.userError "invalid program")
  let d := p.definition
  ensure (d.header.name == "Zeta" && d.header.symbol == "ζ")
  let .ok checked := N.verify p | throw (IO.userError "verification failed")
  ensure (d.field "color" == some "Red" && d.field "position" == some "Origin")
  ensure (d.field "chirality" == some "Clockwise" && d.field "missing" == none)
  let cycle := N.compile checked
  ensure (cycle.period == 4 && cycle.atTick 1 == "ι")
  ensure (cycle.atTick 3 == cycle.atTick 1 && cycle.atTick 2 == "π")
  ensure (cycle.atTick 4 == "τ")
`)
  assert.equal(check.status, 0, check.stdout + check.stderr)
  assert.equal(check.stdout.match(/does not depend on any axioms/g)?.length, 10, check.stdout)

  const run = lake(['exe', 'n', '../../N/Studio/tests/fixtures/cycle.n', '--ticks', '9'])
  assert.equal(run.status, 0, run.stdout + run.stderr)
  const source = readFileSync(new URL('./fixtures/cycle.n', import.meta.url), 'utf8')
  const { program, error } = presentProgram(source, await loadPlayback(source))
  assert.ok(program, error)
  assert.deepEqual(run.stdout.trim().split(/\r?\n/),
    Array.from({ length: 9 }, (_, i) => runAt(program, i).phase.symbol))

  const single = 'define Solo as σ\n  with color as Red\ndynamize Solo as σ\n  with Tau as τ'
  const valid = lake(['exe', 'n', '-', '--ticks', '3'], single)
  assert.equal(valid.status, 0, valid.stdout + valid.stderr)
  assert.equal(valid.stdout.trim(), 'τ\nτ\nτ')

  const sharedValue = lake(['exe', 'n', '-'], single.replace('as Red', 'as Red\n  with other as Red'))
  assert.equal(sharedValue.status, 0, sharedValue.stderr)

  for (const [input, message] of [
    [single.replace('Solo as σ', 'Solo as Solo'), /distinct alias/],
    [single.replace('  with color as Red', ''), /one or more fields/],
    [single.replace('Red', 'Red\n  with color as Red'), /distinct names/],
    [single.replace('Solo as σ', 'Other as σ'), /Expected dynamize Other as σ/],
    [single.replace('Solo as σ', 'Solo as κ'), /Expected dynamize Solo as κ/],
    [single.replace('Red', 'Red\n  with color as Blue'), /distinct names/],
    [single + '\n  with Pi as τ', /phase name and symbol/],
    [single + '\n  with Tau as π', /phase name and symbol/],
    [single.split('\n  with Tau')[0], /at least one phase/],
    [single + '\n#eval 5', /unexpected input/],
  ] as const) {
    const invalid = lake(['exe', 'n', '-'], input)
    assert.equal(invalid.status, 1, invalid.stdout + invalid.stderr)
    assert.match(invalid.stderr, message)
  }
})

test('the standalone formatter aligns blocks, preserves comments and checks before writing', t => {
  const dir = mkdtempSync(join(tmpdir(), 'n-format-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const file = join(dir, 'example.n')
  const source = readFileSync(new URL('./fixtures/cycle.n', import.meta.url), 'utf8')
  const messy = source.trim().replace(/ +/g, '\t').replace(/\n\t?/g, '\r\n')
  const fmt = (args: string[], input?: string) => lake(['exe', 'n', 'fmt', ...args], input)
  const out = fmt(['-'], messy)
  assert.equal(out.status, 0, out.stderr)
  assert.equal(out.stdout, source)
  const commented = '-- ζ -- comment\n' + source.replace('as τ', 'as τ  -- first -- tick')
  assert.equal(fmt(['-'], commented).stdout, commented)
  writeFileSync(file, messy)
  assert.equal(fmt(['--check', file]).status, 1)
  assert.equal(readFileSync(file, 'utf8'), messy)
  assert.equal(fmt(['--write', file]).status, 0)
  assert.equal(readFileSync(file, 'utf8'), source)
  assert.equal(fmt(['--check', file]).status, 0)
  for (const invalid of [source.replace('as π', 'as'), 'import N\n' + source]) {
    writeFileSync(file, invalid)
    assert.equal(fmt(['--write', file]).status, 1)
    assert.equal(readFileSync(file, 'utf8'), invalid)
  }
})
