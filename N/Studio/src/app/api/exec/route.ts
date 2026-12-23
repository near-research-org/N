import { execFile } from 'node:child_process'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import os from 'node:os'
import path from 'node:path'
import { promisify } from 'node:util'
import { NextResponse } from 'next/server'

const execFileAsync = promisify(execFile)

export const runtime = 'nodejs'

interface ExecRequest {
  bytes?: unknown
  mode?: unknown
}

function readU32LE(bytes: number[], offset: number): number {
  return (
    (bytes[offset] |
      (bytes[offset + 1] << 8) |
      (bytes[offset + 2] << 16) |
      (bytes[offset + 3] << 24)) >>>
    0
  )
}

function isSafeMovzImm(word: number, rd: number, maxImm: number): boolean {
  // movz x<rd>, #imm16 (shift 0): 0xD2800000 | (imm16 << 5) | rd
  if (((word & 0xffe0001f) >>> 0) !== ((0xd2800000 | rd) >>> 0)) return false
  const imm = (word >>> 5) & 0xffff
  return imm <= maxImm
}

/**
 * Guardrail so a public Studio endpoint only executes valid write(stdout, msg, len) + exit/ret ARM64 binaries,
 * while still assembling and running the exact live QBytes (including user-mutated data, length, and exit status).
 */
function validateSafeProgram(bytes: number[], mode: 'syscall' | 'binary'): string | null {
  if (mode === 'syscall') {
    if (bytes.length < 25 || bytes.length > 64) return 'Syscall expects 24 instruction bytes + 1..40 data bytes.'
    const dataLen = bytes.length - 24
    if (readU32LE(bytes, 0) !== 0xd2800020) return 'Insn 0 must be mov x0, #1 (stdout).'
    if (readU32LE(bytes, 4) !== 0x100000a1) return 'Insn 1 must be adr x1, msg.'
    if (!isSafeMovzImm(readU32LE(bytes, 8), 2, dataLen)) return `Insn 2 must be mov x2, #0..${dataLen}.`
    if (readU32LE(bytes, 12) !== 0xd2800090) return 'Insn 3 must be mov x16, #4 (SYS_write).'
    if (readU32LE(bytes, 16) !== 0xd4001001) return 'Insn 4 must be svc #0x80.'
    if (readU32LE(bytes, 20) !== 0xd65f03c0) return 'Insn 5 must be ret.'
    return null
  }

  if (bytes.length < 33 || bytes.length > 72) return 'Binary expects 32 instruction bytes + 1..40 data bytes.'
  const dataLen = bytes.length - 32
  if (readU32LE(bytes, 0) !== 0xd2800020) return 'Insn 0 must be mov x0, #1 (stdout).'
  if (readU32LE(bytes, 4) !== 0x100000e1) return 'Insn 1 must be adr x1, msg.'
  if (!isSafeMovzImm(readU32LE(bytes, 8), 2, dataLen)) return `Insn 2 must be mov x2, #0..${dataLen}.`
  if (readU32LE(bytes, 12) !== 0xd2800090) return 'Insn 3 must be mov x16, #4 (SYS_write).'
  if (readU32LE(bytes, 16) !== 0xd4001001) return 'Insn 4 must be svc #0x80.'
  if (!isSafeMovzImm(readU32LE(bytes, 20), 0, 255)) return 'Insn 5 must be mov x0, #0..255 (exit code).'
  if (readU32LE(bytes, 24) !== 0xd2800030) return 'Insn 6 must be mov x16, #1 (SYS_exit).'
  if (readU32LE(bytes, 28) !== 0xd4001001) return 'Insn 7 must be svc #0x80.'
  return null
}

let cachedSdkPath: string | null = null
async function getSdkPath(): Promise<string> {
  if (cachedSdkPath) return cachedSdkPath
  const { stdout } = await execFileAsync('/usr/bin/xcrun', ['--show-sdk-path'], { timeout: 3000 })
  cachedSdkPath = stdout.trim()
  return cachedSdkPath
}

export async function POST(req: Request) {
  let body: ExecRequest
  try {
    body = (await req.json()) as ExecRequest
  } catch {
    return NextResponse.json({ ok: false, error: 'Invalid JSON body.' }, { status: 400 })
  }

  const mode = body.mode === 'syscall' ? 'syscall' : body.mode === 'binary' ? 'binary' : null
  if (!mode) {
    return NextResponse.json({ ok: false, error: 'Mode must be syscall or binary.' }, { status: 400 })
  }

  if (
    !Array.isArray(body.bytes) ||
    body.bytes.length === 0 ||
    body.bytes.length > 128 ||
    !body.bytes.every(b => typeof b === 'number' && Number.isInteger(b) && b >= 0 && b <= 255)
  ) {
    return NextResponse.json({ ok: false, error: 'bytes must be an array of 1..128 uint8 values.' }, { status: 400 })
  }

  const bytes = body.bytes as number[]
  const validationError = validateSafeProgram(bytes, mode)
  if (validationError) {
    return NextResponse.json({ ok: false, error: validationError }, { status: 400 })
  }

  const byteList = bytes.map(b => `0x${b.toString(16).padStart(2, '0')}`).join(', ')
  const asmSource =
    mode === 'binary'
      ? `.global _main\n.align 2\n_main:\n  .byte ${byteList}\n`
      : `.global _main\n.align 2\n_main:\n  bl _lattice_syscall\n  mov x0, #0\n  mov x16, #1\n  svc #0x80\n.align 2\n_lattice_syscall:\n  .byte ${byteList}\n`

  const tmpDir = await mkdtemp(path.join(os.tmpdir(), 'n-arm64-'))
  const asmPath = path.join(tmpDir, 'prog.s')
  const objPath = path.join(tmpDir, 'prog.o')
  const binPath = path.join(tmpDir, 'prog')

  const startedAt = Date.now()
  try {
    await writeFile(asmPath, asmSource, 'utf8')
    await execFileAsync('/usr/bin/as', ['-arch', 'arm64', asmPath, '-o', objPath], { timeout: 4000 })

    const sdk = await getSdkPath()
    await execFileAsync(
      '/usr/bin/ld',
      ['-arch', 'arm64', '-syslibroot', sdk, '-lSystem', '-e', '_main', objPath, '-o', binPath],
      { timeout: 4000 },
    )

    const { stdout: disasmRaw } = await execFileAsync('/usr/bin/objdump', ['-d', objPath], { timeout: 3000 })
    const disasmLines = disasmRaw
      .split('\n')
      .filter(line => /^\s+[0-9a-f]+:\s+/.test(line))
      .map(line => line.trim())

    let exitCode = 0
    let stdout = ''
    let stderr = ''
    try {
      const res = await execFileAsync(binPath, [], { timeout: 2000, maxBuffer: 8192 })
      stdout = res.stdout
      stderr = res.stderr
    } catch (err: unknown) {
      const e = err as { code?: number; stdout?: string; stderr?: string; message?: string }
      if (typeof e.code === 'number') {
        exitCode = e.code
        stdout = e.stdout ?? ''
        stderr = e.stderr ?? ''
      } else {
        throw err
      }
    }

    return NextResponse.json({
      ok: true,
      arch: process.arch,
      mode,
      byteCount: bytes.length,
      bytesHex: bytes.map(b => b.toString(16).toUpperCase().padStart(2, '0')).join(' '),
      disasm: disasmLines,
      stdout,
      stderr,
      exitCode,
      durationMs: Date.now() - startedAt,
    })
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err)
    return NextResponse.json({ ok: false, error: msg }, { status: 500 })
  } finally {
    await rm(tmpDir, { recursive: true, force: true }).catch(() => undefined)
  }
}
