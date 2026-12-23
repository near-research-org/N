import type { LatticeParticle } from '@/components/PointSandbox'
import { makeCirculatingQByte } from '@/lib/compute'

type Palette4 = [
  'red' | 'green' | 'blue',
  'red' | 'green' | 'blue',
  'red' | 'green' | 'blue',
  'red' | 'green' | 'blue',
]

const INSTRUCTION_PALETTES: ReadonlyArray<Palette4> = [
  ['red', 'blue', 'green', 'blue'],
  ['green', 'blue', 'red', 'green'],
  ['blue', 'red', 'green', 'red'],
  ['red', 'green', 'blue', 'red'],
]

const TRAP_PALETTE: Palette4 = ['red', 'blue', 'red', 'blue']
const DATA_PALETTE: Palette4 = ['green', 'blue', 'blue', 'green']

interface AsmRow {
  label: string
  bytes: readonly number[]
  palette: Palette4
  /** When true, pack the 4 QBytes contiguously (step 2 along z) so they unify into a 32-bit Instruction block. */
  isInstruction: boolean
}

/**
 * Hardware-verified ARM64 macOS instructions (little-endian 32-bit words):
 * - svc #0x80:    0xD4001001 -> [0x01, 0x10, 0x00, 0xD4]
 * - mov x0, #1:   0xD2800020 -> [0x20, 0x00, 0x80, 0xD2]
 * - adr x1, +24:  0x100000A1 -> [0xA1, 0x00, 0x00, 0x10] (for 6-insn Syscall)
 * - adr x1, +32:  0x100000E1 -> [0xE1, 0x00, 0x00, 0x10] (for 8-insn Binary)
 * - mov x2, #5:   0xD28000A2 -> [0xA2, 0x00, 0x80, 0xD2]
 * - mov x16, #4:  0xD2800090 -> [0x90, 0x00, 0x80, 0xD2]
 * - ret:          0xD65F03C0 -> [0xC0, 0x03, 0x5F, 0xD6]
 * - mov x0, #0:   0xD2800000 -> [0x00, 0x00, 0x80, 0xD2]
 * - mov x16, #1:  0xD2800030 -> [0x30, 0x00, 0x80, 0xD2]
 */

function buildRowsOnLattice(rows: ReadonlyArray<AsmRow>, yStart: number): LatticeParticle[] {
  const out: LatticeParticle[] = []
  let id = 1
  for (let r = 0; r < rows.length; r++) {
    const row = rows[r]
    const iy = yStart - r * 3
    const n = row.bytes.length
    const [c1, c2, c3, c4] = row.palette
    const rowStartId = id
    const stepZ = row.isInstruction ? 2 : 3
    const zStart = row.isInstruction ? -4 : -Math.floor(((n - 1) * stepZ) / 2)
    for (let b = 0; b < n; b++) {
      const iz = zStart + b * stepZ
      const byteVal = row.bytes[b]
      const hex = byteVal.toString(16).toUpperCase().padStart(2, '0')
      const qbyte = makeCirculatingQByte(id, 0, iy, iz, byteVal, c1, c2, c3, c4, `${row.label} [${b}] 0x${hex}`)
      if (row.isInstruction && b === 0) {
        qbyte[0].wordLabel = { memberIds: Array.from({ length: n * 8 }, (_, k) => rowStartId + k) }
      }
      out.push(...qbyte)
      id += 8
    }
  }
  return out
}

/**
 * 1. Instruction: Single unified 32-bit ARM64 kernel trap (`svc #0x80` = 01 10 00 D4, 4 contiguous QBytes = 32 qubits).
 */
export function createInstructionUniverse(): LatticeParticle[] {
  return buildRowsOnLattice(
    [{ label: 'svc #0x80', bytes: [0x01, 0x10, 0x00, 0xd4], palette: TRAP_PALETTE, isInstruction: true }],
    0,
  )
}

/**
 * 2. Syscall: Callable ARM64 `write(1, "NEAR\n", 5)` routine (6 unified 32-bit Instruction bars + 5 data QBytes).
 */
export function createSyscallUniverse(): LatticeParticle[] {
  const rows: AsmRow[] = [
    { label: 'mov x0, #1', bytes: [0x20, 0x00, 0x80, 0xd2], palette: INSTRUCTION_PALETTES[0], isInstruction: true },
    { label: 'adr x1, msg', bytes: [0xa1, 0x00, 0x00, 0x10], palette: INSTRUCTION_PALETTES[1], isInstruction: true },
    { label: 'mov x2, #5', bytes: [0xa2, 0x00, 0x80, 0xd2], palette: INSTRUCTION_PALETTES[2], isInstruction: true },
    { label: 'mov x16, #4', bytes: [0x90, 0x00, 0x80, 0xd2], palette: INSTRUCTION_PALETTES[3], isInstruction: true },
    { label: 'svc #0x80', bytes: [0x01, 0x10, 0x00, 0xd4], palette: TRAP_PALETTE, isInstruction: true },
    { label: 'ret', bytes: [0xc0, 0x03, 0x5f, 0xd6], palette: INSTRUCTION_PALETTES[1], isInstruction: true },
    { label: 'msg', bytes: [0x4e, 0x45, 0x41, 0x52, 0x0a], palette: DATA_PALETTE, isInstruction: false },
  ]
  return buildRowsOnLattice(rows, 9)
}

/**
 * 3. Binary: Standalone ARM64 Mach-O `_main` (8 unified 32-bit Instruction bars + 5 data QBytes = 296 qubits).
 */
export function createBinaryUniverse(): LatticeParticle[] {
  const rows: AsmRow[] = [
    { label: 'mov x0, #1', bytes: [0x20, 0x00, 0x80, 0xd2], palette: INSTRUCTION_PALETTES[0], isInstruction: true },
    { label: 'adr x1, msg', bytes: [0xe1, 0x00, 0x00, 0x10], palette: INSTRUCTION_PALETTES[1], isInstruction: true },
    { label: 'mov x2, #5', bytes: [0xa2, 0x00, 0x80, 0xd2], palette: INSTRUCTION_PALETTES[2], isInstruction: true },
    { label: 'mov x16, #4', bytes: [0x90, 0x00, 0x80, 0xd2], palette: INSTRUCTION_PALETTES[3], isInstruction: true },
    { label: 'svc #0x80', bytes: [0x01, 0x10, 0x00, 0xd4], palette: TRAP_PALETTE, isInstruction: true },
    { label: 'mov x0, #0', bytes: [0x00, 0x00, 0x80, 0xd2], palette: INSTRUCTION_PALETTES[0], isInstruction: true },
    { label: 'mov x16, #1', bytes: [0x30, 0x00, 0x80, 0xd2], palette: INSTRUCTION_PALETTES[2], isInstruction: true },
    { label: 'svc #0x80', bytes: [0x01, 0x10, 0x00, 0xd4], palette: TRAP_PALETTE, isInstruction: true },
    { label: 'msg', bytes: [0x4e, 0x45, 0x41, 0x52, 0x0a], palette: DATA_PALETTE, isInstruction: false },
  ]
  return buildRowsOnLattice(rows, 12)
}

/**
 * Extract the ordered raw bytes directly from the live 8-qubit QByte cubes on the lattice.
 * Returns an error if any qubit is mid-transition (↓, ↑, -).
 */
export function extractLiveQBytes(
  particles: LatticeParticle[],
): { ok: true; bytes: number[] } | { ok: false; error: string } {
  const byId = new Map(particles.map(p => [p.id, p]))
  const owners = particles
    .filter(p => p.computeKind === 'qubit' && p.elementLabel && p.elementLabel.memberIds.length === 8)
    .sort((a, b) => a.id - b.id)

  if (owners.length === 0) {
    return { ok: false, error: 'No QBytes on the lattice to execute.' }
  }

  const bytes: number[] = []
  for (const owner of owners) {
    const ids = [...owner.elementLabel!.memberIds].sort((a, b) => a - b)
    let val = 0
    for (const id of ids) {
      const p = byId.get(id)
      if (!p) return { ok: false, error: 'Incomplete QByte on the lattice.' }
      const sym = p.spinSymbols
        ? p.spinSymbols[((p.phase % p.spinSymbols.length) + p.spinSymbols.length) % p.spinSymbols.length]
        : p.symbol
      if (sym !== '0' && sym !== '1') {
        return { ok: false, error: 'Paused mid-transition (step to a definite 0/1 tick to run).' }
      }
      val = (val << 1) | (sym === '1' ? 1 : 0)
    }
    bytes.push(val)
  }

  return { ok: true, bytes }
}

export interface Arm64StepSnapshot {
  step: number
  maxSteps: number
  insnIndex: number | null
  pcHex: string
  insnText: string
  regs: { x0: number; x1: number; x2: number; x16: number }
  activeClusterId: string | null
  atWriteSyscall: boolean
  halted: boolean
}

function decodeWordText(u: number): string {
  if (u === 0xd4001001) return 'svc #0x80'
  if (u === 0xd65f03c0) return 'ret'
  if (((u & 0xffe00000) >>> 0) === 0xd2800000) {
    return `mov x${u & 0x1f}, #${(u >>> 5) & 0xffff}`
  }
  if (((u & 0x9f000000) >>> 0) === 0x10000000) {
    const rd = u & 0x1f
    const immlo = (u >>> 29) & 0x3
    const immhi = (u >>> 5) & 0x7ffff
    let imm = (immhi << 2) | immlo
    if (imm & 0x100000) imm -= 0x200000
    return `adr x${rd}, ${imm >= 0 ? `+${imm}` : `${imm}`}`
  }
  return `0x${u.toString(16).toUpperCase().padStart(8, '0')}`
}

/**
 * Compute live ARM64 register & PC state by decoding the actual live QBytes from the lattice up to `step`.
 */
export function computeArm64Snapshot(
  bytes: number[],
  mode: 'syscall' | 'binary',
  step: number,
): Arm64StepSnapshot {
  const maxSteps = mode === 'syscall' ? 6 : 8
  const clamped = Math.max(0, Math.min(maxSteps, step))
  const regs = { x0: 0, x1: 0, x2: 0, x16: 0 }

  if (clamped === 0) {
    return {
      step: 0,
      maxSteps,
      insnIndex: null,
      pcHex: '0x00',
      insnText: 'ready',
      regs,
      activeClusterId: null,
      atWriteSyscall: false,
      halted: false,
    }
  }

  let insnText = ''
  let atWriteSyscall = false
  let halted = false

  for (let i = 0; i < clamped; i++) {
    const off = i * 4
    const u =
      ((bytes[off] ?? 0) |
        ((bytes[off + 1] ?? 0) << 8) |
        ((bytes[off + 2] ?? 0) << 16) |
        ((bytes[off + 3] ?? 0) << 24)) >>>
      0
    insnText = decodeWordText(u)
    if (((u & 0xffe00000) >>> 0) === 0xd2800000) {
      const rd = u & 0x1f
      const imm = (u >>> 5) & 0xffff
      if (rd === 0) regs.x0 = imm
      else if (rd === 1) regs.x1 = imm
      else if (rd === 2) regs.x2 = imm
      else if (rd === 16) regs.x16 = imm
    } else if (((u & 0x9f000000) >>> 0) === 0x10000000) {
      const rd = u & 0x1f
      const immlo = (u >>> 29) & 0x3
      const immhi = (u >>> 5) & 0x7ffff
      let imm = (immhi << 2) | immlo
      if (imm & 0x100000) imm -= 0x200000
      if (rd === 1) regs.x1 = off + imm
    } else if (u === 0xd4001001) {
      if (regs.x16 === 4 && i === clamped - 1) atWriteSyscall = true
      if (regs.x16 === 1) halted = true
    } else if (u === 0xd65f03c0) {
      halted = true
    }
  }

  const insnIndex = clamped - 1
  const pcHex = `0x${(insnIndex * 4).toString(16).padStart(2, '0')}`
  const activeClusterId = Array.from({ length: 32 }, (_, k) => insnIndex * 32 + 1 + k).join('-')

  return {
    step: clamped,
    maxSteps,
    insnIndex,
    pcHex,
    insnText,
    regs,
    activeClusterId,
    atWriteSyscall,
    halted,
  }
}
