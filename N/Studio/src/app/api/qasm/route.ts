import { execFile } from 'node:child_process'
import os from 'node:os'
import path from 'node:path'
import { promisify } from 'node:util'
import { NextResponse } from 'next/server'

const execFileAsync = promisify(execFile)

export const runtime = 'nodejs'

interface QasmRequest {
  source?: unknown
  shots?: unknown
}

const BRAKET_PYTHON = path.join(os.homedir(), '.local', 'share', 'n-braket', 'bin', 'python')

const RUNNER_PY = `
import json, sys
from braket.devices import LocalSimulator
from braket.ir.openqasm import Program

payload = json.loads(sys.stdin.read())
source = payload["source"]
shots = int(payload.get("shots", 256))
sim = LocalSimulator("braket_sv")
res = sim.run(Program(source=source), shots=shots).result()
counts = dict(res.measurement_counts)
probs = {k: round(float(v), 4) for k, v in res.measurement_probabilities.items()}
print(json.dumps({"counts": counts, "probabilities": probs, "shots": shots}))
`

export async function POST(req: Request) {
  let body: QasmRequest
  try {
    body = (await req.json()) as QasmRequest
  } catch {
    return NextResponse.json({ ok: false, error: 'Invalid JSON body.' }, { status: 400 })
  }

  if (typeof body.source !== 'string' || body.source.length === 0 || body.source.length > 16384) {
    return NextResponse.json({ ok: false, error: 'source must be a non-empty OpenQASM 3.0 string (<= 16KB).' }, { status: 400 })
  }
  const source = body.source.trim()
  if (!source.startsWith('OPENQASM 3.0;')) {
    return NextResponse.json({ ok: false, error: 'Program must start with OPENQASM 3.0;.' }, { status: 400 })
  }

  const rawShots = typeof body.shots === 'number' && Number.isInteger(body.shots) ? body.shots : 256
  const shots = Math.max(1, Math.min(4096, rawShots))

  const startedAt = Date.now()
  try {
    const child = execFileAsync(BRAKET_PYTHON, ['-c', RUNNER_PY], {
      timeout: 8000,
      maxBuffer: 256 * 1024,
    })
    child.child.stdin?.end(JSON.stringify({ source, shots }))
    const { stdout } = await child
    const parsed = JSON.parse(stdout.trim()) as {
      counts: Record<string, number>
      probabilities: Record<string, number>
      shots: number
    }
    return NextResponse.json({
      ok: true,
      backend: 'OpenQASM 3.0 · braket_sv',
      shots: parsed.shots,
      counts: parsed.counts,
      probabilities: parsed.probabilities,
      durationMs: Date.now() - startedAt,
    })
  } catch (err: unknown) {
    const e = err as { stderr?: string; message?: string }
    const detail = (e.stderr || e.message || String(err)).trim().split('\n').slice(-3).join(' ')
    return NextResponse.json({ ok: false, error: detail }, { status: 500 })
  }
}
