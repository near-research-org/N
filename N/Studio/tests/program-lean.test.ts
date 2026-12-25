import assert from 'node:assert/strict'
import { test } from 'node:test'
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { readProgram, runAt } from '../src/lib/program.ts'

function lake(args: string[], input?: string) {
  const result = spawnSync('lake', args, {
    cwd: new URL('../../../Flake/Lean/', import.meta.url),
    input, encoding: 'utf8', timeout: 300_000,
  })
  if (result.error) throw result.error
  return result
}

test('the real Math.FTN module builds through N and agrees with Studio', () => {
  const build = lake(['build', 'Math.FTN'])
  assert.equal(build.status, 0, build.stdout + build.stderr)

  const lean = (input: string) => lake(['env', 'lean', '--trust=0', '--stdin'], input)
  const check = lean(`import Math.FTN
open N
#guard tick negative origin == 3 && tick neutral origin == origin && tick positive origin == 1
#guard polarity 1 == polarity 3 && phaseApart 1 3
#guard polarity (quarterTurn 1) != polarity (quarterTurn 3)
#guard checkCycle origin [positive, neutral, negative, neutral, positive]
#guard !(checkCycle origin [positive, neutral, negative, neutral, negative])
#guard Zeta.field "position" == some "Origin"
#guard ζ.dynamics.period == 4
#eval (List.range 9).forM fun i => IO.println (ζ.dynamics.atTick i).2
`)
  assert.equal(check.status, 0, check.stdout + check.stderr)
  const source = readFileSync(new URL('../../../Math/FTN.lean', import.meta.url), 'utf8')
  const { program, error } = readProgram(source)
  assert.ok(program, error)
  assert.deepEqual(check.stdout.trim().split(/\r?\n/),
    Array.from({ length: 9 }, (_, i) => runAt(program, i).phase.symbol))

  const invalid = lean(`import N
define Example as ε
  with color as Red
dynamize Example as κ
  with Tau as τ
define Duplicate as δ
  with color as Red
  with color as Blue
dynamize Example as ε
  with Tau as τ
  with Pi as τ
`)
  assert.equal(invalid.status, 1, invalid.stdout + invalid.stderr)
  assert.match(invalid.stdout, /matches.*κ/)
  assert.match(invalid.stdout, /each field must be defined exactly once/)
  assert.match(invalid.stdout, /a phase name and its alias must always occur together/)
})
