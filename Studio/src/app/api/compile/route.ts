import { spawn } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import fsp from 'node:fs/promises'
import path from 'node:path'
import {
  assertTrustedRequest,
  errorResponse,
  requireCondition,
  resolveSourcePath,
  ROOT,
  StudioHttpError,
  TEMP,
  withJobSlot,
} from '@/lib/studio-server'

export const runtime = 'nodejs'
export const dynamic = 'force-dynamic'

const VALID_TARGETS = new Set(['wasm', 'wgsl', 'webgpu', 'c', 'metal', 'qasm'])
const CONTENT_TYPES: Record<string, string> = {
  wasm: 'application/wasm',
  wgsl: 'text/plain; charset=utf-8',
  webgpu: 'text/plain; charset=utf-8',
  c: 'text/plain; charset=utf-8',
  metal: 'text/plain; charset=utf-8',
  qasm: 'text/plain; charset=utf-8',
}

interface CacheEntry {
  stamp: string
  data: Uint8Array
}

const cache = new Map<string, CacheEntry>()

function runDockerCompile(modName: string, target: string, containerOut: string): Promise<void> {
  return new Promise((resolve, reject) => {
    const child = spawn(
      'docker',
      [
        'exec', '-w', '/workspace/N/Flake/Lean', 'n-dev',
        'env', '-u', 'GIT_DIR', '-u', 'GIT_WORK_TREE',
        'lake', 'exe', 'nCompile', modName, '--target', target, '--out', containerOut,
      ],
      { stdio: ['ignore', 'pipe', 'pipe'] },
    )
    let errText = ''
    child.stdout.on('data', d => { errText += String(d) })
    child.stderr.on('data', d => { errText += String(d) })
    const timer = setTimeout(() => {
      child.kill('SIGKILL')
      reject(new StudioHttpError(504, 'nCompile timed out'))
    }, 30_000)
    child.on('error', err => {
      clearTimeout(timer)
      reject(new StudioHttpError(502, `docker exec failed: ${err.message}`))
    })
    child.on('close', code => {
      clearTimeout(timer)
      if (code === 0) resolve()
      else reject(new StudioHttpError(500, `nCompile failed (${code}): ${errText.trim()}`))
    })
  })
}

export async function GET(req: Request): Promise<Response> {
  try {
    assertTrustedRequest(req)
    const url = new URL(req.url)
    const modName = url.searchParams.get('module') ?? ''
    const target = url.searchParams.get('target') ?? 'wasm'
    requireCondition(/^[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*$/.test(modName), 400, 'Invalid module')
    requireCondition(VALID_TARGETS.has(target), 400, 'Invalid target')

    const relPath = modName.replaceAll('.', '/') + '.lean'
    const absSource = resolveSourcePath(relPath, false)
    const compilerPath = path.join(ROOT, 'N', 'Compiler.lean')
    const [srcStat, compStat] = await Promise.all([fsp.stat(absSource), fsp.stat(compilerPath)])
    const stamp = `${srcStat.mtimeMs}:${compStat.mtimeMs}`
    const key = `${modName}:${target}`

    const hit = cache.get(key)
    let data: Uint8Array
    if (hit && hit.stamp === stamp) {
      data = hit.data
    } else {
      data = await withJobSlot(async () => {
        const again = cache.get(key)
        if (again && again.stamp === stamp) return again.data
        await fsp.mkdir(TEMP, { recursive: true })
        const fileName = `compile-${randomUUID()}.${target}`
        const hostOut = path.join(TEMP, fileName)
        const containerOut = `/workspace/N/Studio/.studio-scratch/${fileName}`
        try {
          await runDockerCompile(modName, target, containerOut)
          const buf = await fsp.readFile(hostOut)
          const bytes = new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength)
          cache.set(key, { stamp, data: bytes })
          return bytes
        } finally {
          await fsp.rm(hostOut, { force: true }).catch(() => {})
        }
      })
    }

    return new Response(new Uint8Array(data), {
      status: 200,
      headers: {
        'Content-Type': CONTENT_TYPES[target] ?? 'application/octet-stream',
        'Cache-Control': 'no-store',
      },
    })
  } catch (err) {
    return errorResponse(err)
  }
}
