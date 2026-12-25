import assert from 'node:assert/strict'
import { test } from 'node:test'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { readProgram, runAt } from '../src/lib/program.ts'

function lake(args: string[], input?: string) {
  const result = spawnSync('lake', args, {
    cwd: new URL('../../../Flake/Lean/', import.meta.url),
    input, encoding: 'utf8', timeout: 300_000,
  })
  if (result.error) throw result.error
  return result
}

test('the import-free verifier checks FTN.n and agrees with Studio', () => {
  const build = lake(['build', 'N', 'n'])
  assert.equal(build.status, 0, build.stdout + build.stderr)

  const deps = lake(['env', 'lean', '--deps', '../../N/Verifier.lean'])
  assert.equal(deps.status, 0, deps.stdout + deps.stderr)
  assert.equal(deps.stdout.trim(), '')

  const check = lake(['env', 'lean', '--trust=0', '--stdin'], `import N
#print axioms N.Verifier.validFields
#print axioms N.Verifier.validPhases
#print axioms N.Verifier.matches
#guard !(N.validFields [])
#guard !(N.validPhases [])
#guard N.validFields [("left", "Red"), ("right", "Red")]
#guard !(N.validFields [("color", "Red"), ("color", "Red")])
#guard !(N.validPhases [("Tau", "τ"), ("Tau", "π")])
#guard !(N.validPhases [("Tau", "τ"), ("Pi", "τ")])

-- One full period returns to the same row from every starting tick.
example (d : N.Dynamics) (t : Nat) : d.atTick (t + d.period) = d.atTick t :=
  congrArg (d.first :: d.rest).get (Fin.ext (Nat.add_mod_right t d.period))

def ensure (ok : Bool) : IO Unit := unless ok do throw (IO.userError "program mismatch")
#eval show IO Unit from do
  let source ← IO.FS.readFile "../../Math/FTN.n"
  let .ok p := N.parse source | throw (IO.userError "invalid program")
  let d := p.definition
  ensure (d.matches "Zeta" "ζ" && !d.matches "Other" "ζ")
  ensure (d.field "color" == some "Red" && d.field "position" == some "Origin")
  ensure (d.field "chirality" == some "Clockwise" && d.field "missing" == none)
  let cycle := p.dynamics
  ensure (cycle.period == 4 && cycle.atTick 1 == ("Iota", "ι"))
  ensure (cycle.atTick 3 == cycle.atTick 1 && cycle.atTick 2 == ("Pi", "π"))
  ensure (cycle.atTick 4 == ("Tau", "τ"))
`)
  assert.equal(check.status, 0, check.stdout + check.stderr)
  assert.equal(check.stdout.match(/does not depend on any axioms/g)?.length, 3, check.stdout)

  const run = lake(['exe', 'n', '../../Math/FTN.n', '--ticks', '9'])
  assert.equal(run.status, 0, run.stdout + run.stderr)
  const source = readFileSync(new URL('../../../Math/FTN.n', import.meta.url), 'utf8')
  const { program, error } = readProgram(source)
  assert.ok(program, error)
  assert.deepEqual(run.stdout.trim().split(/\r?\n/),
    Array.from({ length: 9 }, (_, i) => runAt(program, i).phase.symbol))

  const single = 'define Solo as σ\n  with color as Red\ndynamize Solo as σ\n  with Tau as τ'
  const valid = lake(['exe', 'n', '-', '--ticks', '3'], single)
  assert.equal(valid.status, 0, valid.stdout + valid.stderr)
  assert.equal(valid.stdout.trim(), 'τ\nτ\nτ')

  for (const [input, message] of [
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
  const source = readFileSync(new URL('../../../Math/FTN.n', import.meta.url), 'utf8')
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
  for (const invalid of [source.replace('as π', 'as τ'), 'import N\n' + source]) {
    writeFileSync(file, invalid)
    assert.equal(fmt(['--write', file]).status, 1)
    assert.equal(readFileSync(file, 'utf8'), invalid)
  }
})
