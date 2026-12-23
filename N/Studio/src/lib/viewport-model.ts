import { parseSource, type TimeDirection } from './language'
import type { ParsedBlock, ParsedRow } from './types'

export interface CompiledOrbitInfo {
  index: number
  leafCount: number
  rowCount: number
  isHalt: boolean
  /** Leaf-0 angle (radians) at each tick 0..period-1, matching n_project_frame. */
  tickAngles: number[]
}

export interface StopInfo {
  tick: number
  name: string
  symbol: string
  factors: string[]
  inferredDual?: boolean
}

export interface CycleTab {
  id: string
  title: string
  carrierName: string
  carrierSymbol: string
  operands: string[]
  fwdOrbit: number
  dualOrbit: number | null
  staticOrbit: number | null
  blockLine: number
  companionBlockLine: number | null
  stops: StopInfo[]
  staticStop: StopInfo | null
  leafCount: number
  period: number
}

export interface ViewportModel {
  cycles: CycleTab[]
}

const OPPOSITE_GLYPH: Record<string, string> = {
  '↑': '↓',
  '↓': '↑',
  '↻': '↺',
  '↺': '↻',
}

function negateFactor(token: string): string {
  if (token in OPPOSITE_GLYPH) return OPPOSITE_GLYPH[token]
  if (token === '─' || token === '∅') return token
  return token.endsWith('\u0304') ? token.slice(0, -1) : token + '\u0304'
}

function rowFactors(row: ParsedRow): string[] {
  if (row.atoms && row.atoms.length > 0) return row.atoms
  return [row.left, row.right].filter(Boolean)
}

function rowToStop(row: ParsedRow, tick: number): StopInfo {
  const extended = row as ParsedRow & { label?: string }
  const label = extended.label
  const alias = row.alias
  const name = label ?? alias ?? rowFactors(row).join(' ')
  const symbol = alias ?? label ?? `s${tick}`
  return {
    tick,
    name,
    symbol,
    factors: rowFactors(row),
  }
}

function inferDualStop(row: ParsedRow, tick: number): StopInfo {
  const base = rowToStop(row, tick)
  const addBar = (s: string) => (s.endsWith('\u0304') ? s.slice(0, -1) : s + '\u0304')
  return {
    tick,
    name: addBar(base.name),
    symbol: addBar(base.symbol),
    factors: base.factors.map(negateFactor),
    inferredDual: true,
  }
}

function rowSignature(row: ParsedRow): string {
  const ext = row as ParsedRow & { label?: string }
  return `${rowFactors(row).join(',')}|${ext.label ?? ''}|${row.alias ?? ''}`
}

function isCompanionPair(a: ParsedBlock, b: ParsedBlock): boolean {
  if (a.name !== b.name || a.rows.length !== 3 || b.rows.length !== 3) return false
  return rowSignature(a.rows[2]) === rowSignature(b.rows[0]) &&
    rowSignature(b.rows[2]) === rowSignature(a.rows[0])
}

export function buildViewportModel(docContent: string, compiledOrbits: CompiledOrbitInfo[]): ViewportModel {
  const { blocks } = parseSource(docContent, 'forward')

  interface RawCycle {
    blockLine: number
    companionBlockLine: number | null
    stops: StopInfo[]
  }
  interface CarrierBucket {
    name: string
    symbol: string
    operands: string[]
    moving: RawCycle[]
    staticStop: StopInfo | null
  }

  const buckets: CarrierBucket[] = []
  const byName = new Map<string, CarrierBucket>()
  const ensure = (b: ParsedBlock): CarrierBucket => {
    let bucket = byName.get(b.name)
    if (!bucket) {
      bucket = {
        name: b.name,
        symbol: b.symbol ?? b.name,
        operands: b.operands ?? [],
        moving: [],
        staticStop: null,
      }
      byName.set(b.name, bucket)
      buckets.push(bucket)
    }
    return bucket
  }

  // Only real point-systems (composite carriers); polarity & evolution are built into every point.
  const productBlocks = blocks.filter(
    b => b.kind === 'dynamize' && b.rows.length > 0 && !b.rows.every(r => r.axisBranch),
  )

  for (let i = 0; i < productBlocks.length; i++) {
    const b = productBlocks[i]
    const bucket = ensure(b)
    if (b.rows.length === 1) {
      bucket.staticStop = rowToStop(b.rows[0], 0)
      continue
    }
    const next = productBlocks[i + 1]
    if (next && isCompanionPair(b, next)) {
      bucket.moving.push({
        blockLine: b.line,
        companionBlockLine: next.line,
        stops: [
          rowToStop(b.rows[0], 0),
          rowToStop(b.rows[1], 1),
          rowToStop(b.rows[2], 2),
          rowToStop(next.rows[1], 3),
        ],
      })
      i++
    } else if (b.rows.length === 3) {
      bucket.moving.push({
        blockLine: b.line,
        companionBlockLine: null,
        stops: [
          rowToStop(b.rows[0], 0),
          rowToStop(b.rows[1], 1),
          rowToStop(b.rows[2], 2),
          inferDualStop(b.rows[1], 3),
        ],
      })
    } else {
      const isClosed = b.rows.length >= 4 && rowSignature(b.rows[0]) === rowSignature(b.rows[b.rows.length - 1])
      const rows = isClosed ? b.rows.slice(0, -1) : b.rows
      bucket.moving.push({
        blockLine: b.line,
        companionBlockLine: null,
        stops: rows.map((r, idx) => rowToStop(r, idx)),
      })
    }
  }

  const cycles: CycleTab[] = []
  let cursor = 0

  for (const bucket of buckets) {
    const matched: Array<{ raw: RawCycle; fwd: number; dual: number | null; leafCount: number; period: number }> = []
    for (const raw of bucket.moving) {
      while (cursor < compiledOrbits.length && compiledOrbits[cursor].isHalt) cursor++
      if (cursor >= compiledOrbits.length) break
      const fwdOrb = compiledOrbits[cursor++]
      let dualIdx: number | null = null
      if (
        cursor < compiledOrbits.length &&
        !compiledOrbits[cursor].isHalt &&
        compiledOrbits[cursor].leafCount === fwdOrb.leafCount &&
        compiledOrbits[cursor].rowCount === fwdOrb.rowCount
      ) {
        dualIdx = compiledOrbits[cursor++].index
      }
      matched.push({
        raw,
        fwd: fwdOrb.index,
        dual: dualIdx,
        leafCount: fwdOrb.leafCount,
        period: Math.max(fwdOrb.rowCount - 1, 1),
      })
    }

    let staticOrbit: number | null = null
    if (cursor < compiledOrbits.length && compiledOrbits[cursor].isHalt) {
      staticOrbit = compiledOrbits[cursor++].index
    }

    const multi = matched.length > 1
    matched.forEach((m, idx) => {
      const shortStops = m.raw.stops.map(s => s.symbol).join(' · ')
      cycles.push({
        id: `${bucket.name}:${idx}`,
        title: multi ? shortStops : bucket.name,
        carrierName: bucket.name,
        carrierSymbol: bucket.symbol,
        operands: bucket.operands,
        fwdOrbit: m.fwd,
        dualOrbit: m.dual,
        staticOrbit,
        blockLine: m.raw.blockLine,
        companionBlockLine: m.raw.companionBlockLine,
        stops: m.raw.stops,
        staticStop: bucket.staticStop,
        leafCount: m.leafCount,
        period: m.period,
      })
    })
  }

  return { cycles }
}

/**
 * Only the single active particle-set is visible:
 * - Forward / Backward: the moving orbit (1 point for FTN/ToE, 2 for Fermion, 3 for Hadron).
 * - Static (∅): that same point-set resting at equilibrium (0 Zero / H Higgs / v Vacuum).
 */
export function orbitMaskForCycle(cycle: CycleTab | null, mode: TimeDirection): number {
  if (!cycle) return 0
  if (mode === 'static' && cycle.staticOrbit !== null) {
    return cycle.staticOrbit < 32 ? 1 << cycle.staticOrbit : 0
  }
  return cycle.fwdOrbit < 32 ? 1 << cycle.fwdOrbit : 0
}

/**
 * Lossless phase/polarity rotation of a verified cycle in the underlying N source.
 * For a 2-block companion pair ([S0,S1,S2] + [S2,S3,S0]), shifts all 4 stops by `delta`
 * so both blocks stay consecutive verified ticks under `--trust=0`.
 */
export function rotateCycleInSource(
  source: string,
  blockLine: number,
  companionBlockLine: number | null,
  delta: number,
): string | null {
  const step = ((delta % 4) + 4) % 4
  if (step === 0) return null
  const lines = source.split('\n')

  const extractThreeRows = (headerLine: number) => {
    const rows: Array<{ index: number; prefix: string; payload: string }> = []
    for (let i = headerLine; i < lines.length && rows.length < 3; i++) {
      const m = lines[i].match(/^(\s*(?:with|or|and)\s+)(.+)$/)
      if (!m) {
        if (lines[i].trim() !== '') return null
        continue
      }
      rows.push({ index: i, prefix: m[1], payload: m[2] })
    }
    return rows.length === 3 ? rows : null
  }

  if (companionBlockLine !== null) {
    const a = extractThreeRows(blockLine)
    const b = extractThreeRows(companionBlockLine)
    if (!a || !b) return null
    const ring = [a[0].payload, a[1].payload, a[2].payload, b[1].payload]
    const s = (k: number) => ring[(k + step) % 4]
    const next = [...lines]
    next[a[0].index] = a[0].prefix + s(0)
    next[a[1].index] = a[1].prefix + s(1)
    next[a[2].index] = a[2].prefix + s(2)
    next[b[0].index] = b[0].prefix + s(2)
    next[b[1].index] = b[1].prefix + s(3)
    next[b[2].index] = b[2].prefix + s(0)
    return next.join('\n')
  }

  // Single compact 3-row block (without companion): swap polarity endpoints on half-turn
  const a = extractThreeRows(blockLine)
  if (!a) return null
  const next = [...lines]
  next[a[0].index] = a[0].prefix + a[2].payload
  next[a[1].index] = a[1].prefix + a[1].payload.replace(/[↻↺]/gu, g => (g === '↻' ? '↺' : '↻'))
  next[a[2].index] = a[2].prefix + a[0].payload
  return next.join('\n')
}

export interface CameraBasis {
  ro: [number, number, number]
  ww: [number, number, number]
  uu: [number, number, number]
  vv: [number, number, number]
  width: number
  height: number
}

export function responsiveZoom(zoom: number, width: number, height: number): number {
  const aspect = width / Math.max(height, 1)
  return aspect < 1 ? zoom / Math.max(aspect, 0.42) : zoom
}

export function buildCameraBasis(
  yaw: number,
  pitch: number,
  zoom: number,
  width: number,
  height: number,
): CameraBasis {
  const effZoom = responsiveZoom(zoom, width, height)
  const cy = Math.cos(yaw)
  const sy = Math.sin(yaw)
  const cp = Math.cos(pitch)
  const sp = Math.sin(pitch)
  const ro: [number, number, number] = [sy * cp * effZoom, sp * effZoom, cy * cp * effZoom]
  const rl = Math.hypot(ro[0], ro[1], ro[2]) || 1
  const ww: [number, number, number] = [-ro[0] / rl, -ro[1] / rl, -ro[2] / rl]
  const rawUx = -ww[2]
  const rawUz = ww[0]
  const ul = Math.hypot(rawUx, rawUz) || 1e-5
  const uu: [number, number, number] = [rawUx / ul, 0, rawUz / ul]
  const vv: [number, number, number] = [
    uu[1] * ww[2] - uu[2] * ww[1],
    uu[2] * ww[0] - uu[0] * ww[2],
    uu[0] * ww[1] - uu[1] * ww[0],
  ]
  return { ro, ww, uu, vv, width, height }
}

export function project3D(
  cam: CameraBasis,
  x: number,
  y: number,
  z: number,
): { x: number; y: number; depth: number; scale: number } | null {
  const dx = x - cam.ro[0]
  const dy = y - cam.ro[1]
  const dz = z - cam.ro[2]
  const depth = dx * cam.ww[0] + dy * cam.ww[1] + dz * cam.ww[2]
  if (depth <= 0.1) return null
  const px = dx * cam.uu[0] + dy * cam.uu[1] + dz * cam.uu[2]
  const py = dx * cam.vv[0] + dy * cam.vv[1] + dz * cam.vv[2]
  const f = (1.85 * cam.height * 0.5) / depth
  return {
    x: cam.width * 0.5 + px * f,
    y: cam.height * 0.5 - py * f,
    depth,
    scale: f,
  }
}

export interface OrbitPlacement {
  cx: number
  cy: number
  cz: number
  orbitRadius: number
  scale: number
  isStatic: boolean
}

/** Exact replica of n_project_frame's orbit layout for a given visible orbit mask. */
export function computeVisibleLayout(
  orbits: CompiledOrbitInfo[],
  orbitMask: number,
): Map<number, OrbitPlacement> {
  const visible = orbits.filter(o => orbitMask === 0 || (o.index < 32 && (orbitMask & (1 << o.index)) !== 0))
  const movCount = visible.filter(o => !o.isHalt).length
  const statCount = visible.length - movCount
  const visibleLeaves = visible.reduce((a, o) => a + o.leafCount, 0)
  const scale = visibleLeaves <= 4 ? 1.0 : visibleLeaves <= 16 ? 0.72 : visibleLeaves <= 36 ? 0.56 : 0.44
  const tau = Math.PI * 2
  let movIdx = 0
  let statIdx = 0
  const map = new Map<number, OrbitPlacement>()

  for (const orb of visible) {
    let cx = 0
    let cy = 0
    let cz = 0
    if (orb.isHalt) {
      if (statCount > 1) {
        const ang = (statIdx / statCount) * tau
        const r = 0.45 * scale
        cx = Math.cos(ang) * r
        cz = Math.sin(ang) * r
      }
      statIdx++
    } else {
      if (movCount > 2) {
        const ang = (movIdx / movCount) * tau
        const ringR = (movCount <= 6 ? 1.15 : 1.55) * scale
        cx = Math.cos(ang) * ringR
        cz = Math.sin(ang) * ringR
        cy = Math.sin(ang * 2) * 0.25 * scale
      } else if (movCount === 2) {
        cz = (movIdx === 0 ? 0.28 : -0.28) * scale
      }
      movIdx++
    }
    const orbitRadius = (orb.leafCount === 1
      ? (movCount <= 2 ? 1.05 : 0.48)
      : (movCount === 1 ? 0.82 : 0.46)) * scale
    map.set(orb.index, { cx, cy, cz, orbitRadius, scale, isStatic: orb.isHalt })
  }
  return map
}
