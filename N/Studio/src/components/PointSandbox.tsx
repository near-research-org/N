'use client'

import { useEffect, useRef } from 'react'
import { buildCameraBasis, project3D } from '@/lib/viewport-model'

export type Ternary = -1 | 0 | 1
export type Vec3T = [Ternary, Ternary, Ternary]

export type PointColor =
  | 'red'
  | 'green'
  | 'blue'
  | 'white'
  | 'gray'
  | 'black'
  | 'cyan'
  | 'magenta'
  | 'yellow'

export type Evolution = 'forward' | 'static' | 'backward'
export type LatticeAxis = 'x' | 'y' | 'z'

export interface LatticeCoord {
  ix: number
  iy: number
  iz: number
}

export interface LatticeParticle {
  id: number
  symbol?: string
  name?: string
  /** Optional 4-tick symbol cycle (e.g. ['g', 'γ', 'W', 'Z']) advancing with `phase`. */
  spinSymbols?: readonly string[]
  /** Optional composite state label rendered on the bond to `partnerId` (e.g. ['u', 'e', 'd', 'ν']). */
  bondLabel?: { partnerId: number; symbols: readonly string[] }
  ix: number
  iy: number
  iz: number
  /** Balanced ternary polarity vector (r, g, b) ∈ {-1, 0, +1}³. */
  pol: Vec3T
  /** Phase index 0..3 in the 4-tick polarity cycle. */
  phase: number
  /** Base polarity anchor for the 4-tick oscillation when evolving. */
  basePol: Vec3T
  /** Balanced ternary evolution vector (ex, ey, ez) ∈ {-1, 0, +1}³. */
  vel: Vec3T
  /** Primary UI axis & evolution sign for popover controls. */
  axis: LatticeAxis
  evolution: Evolution
  lastChromatic: Exclude<PointColor, 'gray'>
  /** Recent discrete trail of visited sites + RGB colors. */
  trail: Array<{ ix: number; iy: number; iz: number; rgb: [number, number, number]; dark: boolean }>
}

export interface CompositeClusterInfo {
  id: string
  memberIds: number[]
  memberSymbols: string[]
  symbol: string | null
  pol: Vec3T
  vel: Vec3T
  evolution: Evolution
  axis: LatticeAxis
  rank: number
}

export interface AnchorPos {
  x: number
  y: number
  width: number
  height: number
}

export const LATTICE_SPACING = 1.0

/** Exact N.combine from Verifier.lean: saturating addition on balanced ternary {-1, 0, +1}. */
export function combineT(a: Ternary, b: Ternary): Ternary {
  const s = a + b
  if (s > 0) return 1
  if (s < 0) return -1
  return 0
}

export function combineVec3(a: Vec3T, b: Vec3T): Vec3T {
  return [combineT(a[0], b[0]), combineT(a[1], b[1]), combineT(a[2], b[2])]
}

export const POINT_COLORS: ReadonlyArray<{
  id: PointColor
  label: string
  hex: string
  rgb: [number, number, number]
  pol: Vec3T
}> = [
  { id: 'red', label: 'Red', hex: '#eb3d3d', rgb: [235, 61, 61], pol: [1, 0, 0] },
  { id: 'green', label: 'Green', hex: '#29c75c', rgb: [41, 199, 92], pol: [0, 1, 0] },
  { id: 'blue', label: 'Blue', hex: '#337af5', rgb: [51, 122, 245], pol: [0, 0, 1] },
  { id: 'white', label: 'White', hex: '#f1f5f9', rgb: [241, 245, 249], pol: [1, 1, 1] },
  { id: 'gray', label: 'Gray', hex: '#8b919d', rgb: [139, 145, 157], pol: [0, 0, 0] },
  { id: 'cyan', label: 'Cyan', hex: '#1fccdf', rgb: [31, 204, 223], pol: [-1, 0, 0] },
  { id: 'magenta', label: 'Magenta', hex: '#e03dbd', rgb: [224, 61, 189], pol: [0, -1, 0] },
  { id: 'yellow', label: 'Yellow', hex: '#f0c729', rgb: [240, 199, 41], pol: [0, 0, -1] },
  { id: 'black', label: 'Black', hex: '#1e212b', rgb: [30, 33, 43], pol: [-1, -1, -1] },
]

export const COLORS_FOR_EVOLUTION: Record<Evolution, readonly PointColor[]> = {
  forward: ['red', 'green', 'blue', 'white'],
  static: ['gray'],
  backward: ['cyan', 'magenta', 'yellow', 'black'],
}

const DUAL_COLOR: Record<Exclude<PointColor, 'gray'>, Exclude<PointColor, 'gray'>> = {
  red: 'cyan',
  green: 'magenta',
  blue: 'yellow',
  white: 'black',
  cyan: 'red',
  magenta: 'green',
  yellow: 'blue',
  black: 'white',
}

const COLOR_MAP = new Map(POINT_COLORS.map(c => [c.id, c]))

export function colorToPol(color: PointColor): Vec3T {
  return [...(COLOR_MAP.get(color)?.pol ?? [0, 0, 0])] as Vec3T
}

export function polToNamedColor(pol: Vec3T): PointColor | null {
  for (const c of POINT_COLORS) {
    if (c.pol[0] === pol[0] && c.pol[1] === pol[1] && c.pol[2] === pol[2]) return c.id
  }
  return null
}

/** Map any balanced ternary polarity (r, g, b) ∈ {-1, 0, +1}³ to display RGB. */
export function polToRgb(pol: Vec3T): [number, number, number] {
  const named = polToNamedColor(pol)
  if (named) return COLOR_MAP.get(named)!.rgb
  const [r, g, b] = pol
  const ch = (v: Ternary): number => (v > 0 ? 235 : v < 0 ? 32 : 128)
  return [ch(r), ch(g), ch(b)]
}

/** 4-tick polarity orbit for a base polarity vector under evolution. */
function polAtPhase(basePol: Vec3T, evolution: Evolution, phase: number): Vec3T {
  if (evolution === 'static') return basePol
  const p = ((phase % 4) + 4) % 4
  const named = polToNamedColor(basePol)
  if (evolution === 'forward') {
    if (named === 'red') return [colorToPol('red'), colorToPol('white'), colorToPol('blue'), colorToPol('white')][p]
    if (named === 'green') return [colorToPol('green'), colorToPol('white'), colorToPol('red'), colorToPol('white')][p]
    if (named === 'blue') return [colorToPol('blue'), colorToPol('white'), colorToPol('green'), colorToPol('white')][p]
    if (named === 'white') return [colorToPol('white'), colorToPol('blue'), colorToPol('white'), colorToPol('red')][p]
  } else {
    if (named === 'cyan') return [colorToPol('cyan'), colorToPol('black'), colorToPol('yellow'), colorToPol('black')][p]
    if (named === 'magenta') return [colorToPol('magenta'), colorToPol('black'), colorToPol('cyan'), colorToPol('black')][p]
    if (named === 'yellow') return [colorToPol('yellow'), colorToPol('black'), colorToPol('magenta'), colorToPol('black')][p]
    if (named === 'black') return [colorToPol('black'), colorToPol('yellow'), colorToPol('black'), colorToPol('cyan')][p]
  }
  // Composite polarity from N.combine: oscillates between +pol, neutral/white-or-black, counter(pol), neutral
  const mid: Vec3T = evolution === 'forward' ? [1, 1, 1] : [-1, -1, -1]
  const inv: Vec3T = [(-basePol[0]) as Ternary, (-basePol[1]) as Ternary, (-basePol[2]) as Ternary]
  return [basePol, mid, inv, mid][p]
}

export function mapColorForEvolution(
  current: PointColor,
  lastChromatic: Exclude<PointColor, 'gray'>,
  target: Evolution,
): { color: PointColor; lastChromatic: Exclude<PointColor, 'gray'> } {
  if (target === 'static') {
    const remembered = current === 'gray' ? lastChromatic : current
    return { color: 'gray', lastChromatic: remembered }
  }
  const base = current === 'gray' ? lastChromatic : current
  const allowed = COLORS_FOR_EVOLUTION[target]
  const next = allowed.includes(base) ? base : DUAL_COLOR[base]
  return { color: next, lastChromatic: next }
}

export function velFromAxisEvolution(evolution: Evolution, axis: LatticeAxis): Vec3T {
  if (evolution === 'static') return [0, 0, 0]
  const s: Ternary = evolution === 'forward' ? 1 : -1
  if (axis === 'x') return [s, 0, 0]
  if (axis === 'y') return [0, s, 0]
  return [0, 0, s]
}

function axisAndEvolutionFromVel(vel: Vec3T, fallbackAxis: LatticeAxis): { evolution: Evolution; axis: LatticeAxis } {
  const [vx, vy, vz] = vel
  if (vx === 0 && vy === 0 && vz === 0) return { evolution: 'static', axis: fallbackAxis }
  const sum = vx + vy + vz
  const axis: LatticeAxis = vx !== 0 ? 'x' : vy !== 0 ? 'y' : 'z'
  const sign = sum !== 0 ? sum : (vx !== 0 ? vx : vy !== 0 ? vy : vz)
  return { evolution: sign > 0 ? 'forward' : 'backward', axis }
}

export function createParticle(
  id: number,
  ix: number,
  iy: number,
  iz: number,
  color: PointColor = 'red',
  evolution: Evolution = 'forward',
  axis: LatticeAxis = 'x',
): LatticeParticle {
  const pol = colorToPol(color)
  const lastChromatic: Exclude<PointColor, 'gray'> = color === 'gray' ? 'red' : color
  return {
    id,
    ix,
    iy,
    iz,
    pol,
    phase: 0,
    basePol: pol,
    vel: velFromAxisEvolution(evolution, axis),
    axis,
    evolution,
    lastChromatic,
    trail: [],
  }
}

/**
 * Pure discrete 1-tick lattice evolution + N.combine interaction law:
 * 1. Each particle advances 1 discrete lattice step by `vel` and 1 polarity phase tick.
 * 2. Head-on edge crossings (A: u->v and B: v->u on the same tick) collide and combine via N.combine.
 * 3. Multiple particles arriving at the same discrete lattice site combine via N.combine on both
 *    polarity (r, g, b) and evolution (ex, ey, ez).
 */
export function stepLatticeDiscrete(particles: LatticeParticle[]): {
  next: LatticeParticle[]
  flashes: Array<{ ix: number; iy: number; iz: number; rgb: [number, number, number] }>
} {
  if (particles.length === 0) return { next: [], flashes: [] }

  // Propose next discrete positions & next polarity phases
  const proposals = particles.map(p => {
    const nextPhase = p.evolution === 'static' ? p.phase : (p.phase + 1) % 4
    const nextPol = polAtPhase(p.basePol, p.evolution, nextPhase)
    const curRgb = polToRgb(p.pol)
    const curDark = (curRgb[0] + curRgb[1] + curRgb[2]) / 3 < 55
    const nextTrail =
      p.evolution === 'static'
        ? p.trail
        : [{ ix: p.ix, iy: p.iy, iz: p.iz, rgb: curRgb, dark: curDark }, ...p.trail].slice(0, 4)
    return {
      src: p,
      fromKey: `${p.ix},${p.iy},${p.iz}`,
      toIx: p.ix + p.vel[0],
      toIy: p.iy + p.vel[1],
      toIz: p.iz + p.vel[2],
      toKey: `${p.ix + p.vel[0]},${p.iy + p.vel[1]},${p.iz + p.vel[2]}`,
      nextPhase,
      nextPol,
      nextTrail,
    }
  })

  // Detect head-on edge crossings (A: u -> v and B: v -> u on the same tick).
  // There is no lattice site halfway between u and v, so combine symmetrically at BOTH sites (zero priority bias).
  const crossedPairs: Array<[number, number]> = []
  const crossedSet = new Set<number>()
  for (let i = 0; i < proposals.length; i++) {
    if (crossedSet.has(i)) continue
    const a = proposals[i]
    if (a.fromKey === a.toKey) continue
    for (let j = i + 1; j < proposals.length; j++) {
      if (crossedSet.has(j)) continue
      const b = proposals[j]
      if (b.fromKey === a.toKey && b.toKey === a.fromKey) {
        crossedPairs.push([i, j])
        crossedSet.add(i)
        crossedSet.add(j)
        break
      }
    }
  }

  // Group non-crossing particles arriving at each discrete lattice site
  const bySite = new Map<string, typeof proposals>()
  for (let i = 0; i < proposals.length; i++) {
    if (crossedSet.has(i)) continue
    const prop = proposals[i]
    const bucket = bySite.get(prop.toKey)
    if (bucket) bucket.push(prop)
    else bySite.set(prop.toKey, [prop])
  }

  const next: LatticeParticle[] = []
  const flashes: Array<{ ix: number; iy: number; iz: number; rgb: [number, number, number] }> = []

  // Resolve head-on edge crossings symmetrically at both endpoints
  for (const [i, j] of crossedPairs) {
    const a = proposals[i]
    const b = proposals[j]
    const combinedPol = combineVec3(a.nextPol, b.nextPol)
    const combinedVel = combineVec3(a.src.vel, b.src.vel)
    const named = polToNamedColor(combinedPol)
    const rgb = polToRgb(combinedPol)
    for (const side of [a, b]) {
      const { evolution, axis } = axisAndEvolutionFromVel(combinedVel, side.src.axis)
      const lastChromatic: Exclude<PointColor, 'gray'> =
        named && named !== 'gray' ? named : side.src.lastChromatic
      next.push({
        id: side.src.id,
        ix: side.src.ix,
        iy: side.src.iy,
        iz: side.src.iz,
        pol: combinedPol,
        phase: 0,
        basePol: combinedPol,
        vel: combinedVel,
        axis,
        evolution,
        lastChromatic,
        trail: side.nextTrail,
      })
      flashes.push({ ix: side.src.ix, iy: side.src.iy, iz: side.src.iz, rgb })
    }
  }

  for (const bucket of bySite.values()) {
    if (bucket.length === 1) {
      const only = bucket[0]
      next.push({
        ...only.src,
        ix: only.toIx,
        iy: only.toIy,
        iz: only.toIz,
        pol: only.nextPol,
        phase: only.nextPhase,
        trail: only.nextTrail,
      })
      continue
    }

    // Multiple particles collide at this site: apply N.combine on polarity & evolution!
    let combinedPol: Vec3T = [0, 0, 0]
    let combinedVel: Vec3T = [0, 0, 0]
    for (const item of bucket) {
      combinedPol = combineVec3(combinedPol, item.nextPol)
      combinedVel = combineVec3(combinedVel, item.src.vel)
    }

    const first = bucket[0]
    const { evolution, axis } = axisAndEvolutionFromVel(combinedVel, first.src.axis)
    const named = polToNamedColor(combinedPol)
    const lastChromatic: Exclude<PointColor, 'gray'> =
      named && named !== 'gray' ? named : first.src.lastChromatic

    next.push({
      id: first.src.id,
      ix: first.toIx,
      iy: first.toIy,
      iz: first.toIz,
      pol: combinedPol,
      phase: 0,
      basePol: combinedPol,
      vel: combinedVel,
      axis,
      evolution,
      lastChromatic,
      trail: first.nextTrail,
    })

    flashes.push({
      ix: first.toIx,
      iy: first.toIy,
      iz: first.toIz,
      rgb: polToRgb(combinedPol),
    })
  }

  return { next, flashes }
}

const DEFAULT_CAM = { yaw: -0.58, pitch: 0.34, zoom: 7.2, panX: 0, panY: 0, panZ: 0 }
const POINT_RADIUS = 0.27
const TICKS_PER_SEC = 1.6

function isDarkMode(): boolean {
  return document.documentElement.classList.contains('dark')
}

function rgbStr(r: number, g: number, b: number, a = 1): string {
  return `rgba(${Math.round(r)}, ${Math.round(g)}, ${Math.round(b)}, ${a})`
}

function buildVisibleSites(cx: number, cy: number, cz: number): LatticeCoord[] {
  const sites: LatticeCoord[] = []
  const seen = new Set<string>()
  const add = (ix: number, iy: number, iz: number) => {
    const k = `${ix},${iy},${iz}`
    if (seen.has(k)) return
    seen.add(k)
    sites.push({ ix, iy, iz })
  }

  for (let dx = -4; dx <= 4; dx++) {
    for (let dz = -4; dz <= 4; dz++) {
      add(cx + dx, cy, cz + dz)
    }
  }
  for (let dy = -2; dy <= 2; dy++) {
    if (dy === 0) continue
    const rad = Math.abs(dy) === 1 ? 1 : 0
    for (let dx = -rad; dx <= rad; dx++) {
      for (let dz = -rad; dz <= rad; dz++) {
        add(cx + dx, cy + dy, cz + dz)
      }
    }
  }
  return sites
}

function drawLatticeFrame(
  ctx: CanvasRenderingContext2D,
  cam: ReturnType<typeof buildCameraBasis>,
  cx: number,
  cy: number,
  cz: number,
  dark: boolean,
  dpr: number,
) {
  const rHoriz = 6

  for (let dz = -rHoriz; dz <= rHoriz; dz++) {
    const z = (cz + dz) * LATTICE_SPACING
    const a = project3D(cam, (cx - rHoriz) * LATTICE_SPACING, cy * LATTICE_SPACING, z)
    const b = project3D(cam, (cx + rHoriz) * LATTICE_SPACING, cy * LATTICE_SPACING, z)
    if (!a || !b) continue
    const isXAxis = cz + dz === 0 && cy === 0
    const fade = 1 - Math.abs(dz) / (rHoriz + 1.4)
    ctx.beginPath()
    ctx.moveTo(a.x, a.y)
    ctx.lineTo(b.x, b.y)
    ctx.strokeStyle = isXAxis
      ? (dark ? 'rgba(239,68,68,0.58)' : 'rgba(220,38,38,0.52)')
      : (dark ? `rgba(255,255,255,${0.08 * fade})` : `rgba(15,23,42,${0.08 * fade})`)
    ctx.lineWidth = (isXAxis ? 1.5 : 0.9) * dpr
    ctx.stroke()
  }

  for (let dx = -rHoriz; dx <= rHoriz; dx++) {
    const x = (cx + dx) * LATTICE_SPACING
    const a = project3D(cam, x, cy * LATTICE_SPACING, (cz - rHoriz) * LATTICE_SPACING)
    const b = project3D(cam, x, cy * LATTICE_SPACING, (cz + rHoriz) * LATTICE_SPACING)
    if (!a || !b) continue
    const isZAxis = cx + dx === 0 && cy === 0
    const fade = 1 - Math.abs(dx) / (rHoriz + 1.4)
    ctx.beginPath()
    ctx.moveTo(a.x, a.y)
    ctx.lineTo(b.x, b.y)
    ctx.strokeStyle = isZAxis
      ? (dark ? 'rgba(59,130,246,0.62)' : 'rgba(37,99,235,0.56)')
      : (dark ? `rgba(255,255,255,${0.08 * fade})` : `rgba(15,23,42,${0.08 * fade})`)
    ctx.lineWidth = (isZAxis ? 1.5 : 0.9) * dpr
    ctx.stroke()
  }

  for (let dx = -1; dx <= 1; dx++) {
    for (let dz = -1; dz <= 1; dz++) {
      const isYAxis = cx + dx === 0 && cz + dz === 0
      const span = isYAxis ? 4 : 2
      const a = project3D(cam, (cx + dx) * LATTICE_SPACING, (cy - span) * LATTICE_SPACING, (cz + dz) * LATTICE_SPACING)
      const b = project3D(cam, (cx + dx) * LATTICE_SPACING, (cy + span) * LATTICE_SPACING, (cz + dz) * LATTICE_SPACING)
      if (!a || !b) continue
      ctx.beginPath()
      ctx.moveTo(a.x, a.y)
      ctx.lineTo(b.x, b.y)
      ctx.strokeStyle = isYAxis
        ? (dark ? 'rgba(34,197,94,0.60)' : 'rgba(22,163,74,0.54)')
        : (dark ? 'rgba(255,255,255,0.065)' : 'rgba(15,23,42,0.065)')
      ctx.lineWidth = (isYAxis ? 1.5 : 0.85) * dpr
      ctx.stroke()
    }
  }

  ctx.font = `600 ${11.5 * dpr}px ui-monospace, SFMono-Regular, Menlo, monospace`
  ctx.textAlign = 'center'
  ctx.textBaseline = 'middle'
  for (const [label, x, y, z, col] of [
    ['x', (cx + rHoriz + 0.45) * LATTICE_SPACING, cy * LATTICE_SPACING, cz * LATTICE_SPACING, dark ? 'rgba(248,113,113,0.85)' : 'rgba(220,38,38,0.82)'],
    ['y', cx * LATTICE_SPACING, (cy + 4.45) * LATTICE_SPACING, cz * LATTICE_SPACING, dark ? 'rgba(74,222,128,0.85)' : 'rgba(22,163,74,0.82)'],
    ['z', cx * LATTICE_SPACING, cy * LATTICE_SPACING, (cz + rHoriz + 0.45) * LATTICE_SPACING, dark ? 'rgba(96,165,250,0.88)' : 'rgba(37,99,235,0.85)'],
  ] as const) {
    const pt = project3D(cam, x, y, z)
    if (pt) {
      ctx.fillStyle = col
      ctx.fillText(label, pt.x, pt.y)
    }
  }
}

function drawParticleTrail(
  ctx: CanvasRenderingContext2D,
  cam: ReturnType<typeof buildCameraBasis>,
  p: LatticeParticle,
  dark: boolean,
  dpr: number,
) {
  if (p.trail.length === 0) return
  let prevPt = project3D(cam, p.ix * LATTICE_SPACING, p.iy * LATTICE_SPACING, p.iz * LATTICE_SPACING)
  for (let i = 0; i < p.trail.length; i++) {
    const step = p.trail[i]
    const pt = project3D(cam, step.ix * LATTICE_SPACING, step.iy * LATTICE_SPACING, step.iz * LATTICE_SPACING)
    if (!pt) continue
    const [cr, cg, cb] = step.rgb
    const fade = Math.max(0.14, 0.72 - i * 0.16)

    if (prevPt) {
      ctx.beginPath()
      ctx.moveTo(prevPt.x, prevPt.y)
      ctx.lineTo(pt.x, pt.y)
      ctx.strokeStyle = step.dark
        ? (dark ? `rgba(226,232,240,${fade * 0.45})` : `rgba(30,41,59,${fade * 0.6})`)
        : rgbStr(cr, cg, cb, fade * 0.55)
      ctx.lineWidth = 2.0 * dpr
      ctx.stroke()
    }
    prevPt = pt

    const r = Math.max(3, 5.2 - i * 0.7) * dpr
    ctx.beginPath()
    ctx.arc(pt.x, pt.y, r, 0, Math.PI * 2)
    ctx.fillStyle = rgbStr(cr, cg, cb, fade)
    ctx.fill()
    if (step.dark && dark) {
      ctx.strokeStyle = `rgba(255,255,255,${fade * 0.55})`
      ctx.lineWidth = 1 * dpr
      ctx.stroke()
    }
  }
}

function currentParticleSymbol(p: LatticeParticle): string | undefined {
  if (p.spinSymbols) {
    return p.spinSymbols[((p.phase % p.spinSymbols.length) + p.spinSymbols.length) % p.spinSymbols.length]
  }
  return p.symbol
}

const PAIR_COMPOSITE_SYMBOL: Record<string, string> = {
  'g+γ': 'u',
  'γ+W': 'e',
  'W+Z': 'd',
  'Z+g': 'ν',
  'g+W': 'ch',
  'γ+Z': 'μ',
  'W+g': 's',
  'Z+γ': 'νμ',
  'g+Z': 't',
  'γ+g': 'ττ',
  'W+γ': 'b',
  'Z+W': 'ντ',
  'H+H': 'v',
}

interface CompositeCluster {
  id: string
  members: LatticeParticle[]
  pol: Vec3T
  vel: Vec3T
  rgb: [number, number, number]
  cx: number
  cy: number
  cz: number
  symbol: string | null
}

/** Find all connected groups of nearest-neighbor particles (|Δx|+|Δy|+|Δz| == 1) forming emergent composites. */
function findCompositeClusters(particles: LatticeParticle[]): {
  clusters: CompositeCluster[]
  memberIds: Set<number>
} {
  const visited = new Set<number>()
  const clusters: CompositeCluster[] = []
  const memberIds = new Set<number>()

  for (let i = 0; i < particles.length; i++) {
    if (visited.has(particles[i].id)) continue
    const queue = [particles[i]]
    const comp: LatticeParticle[] = []
    visited.add(particles[i].id)

    while (queue.length > 0) {
      const cur = queue.shift()!
      comp.push(cur)
      for (const other of particles) {
        if (visited.has(other.id)) continue
        const d = Math.abs(other.ix - cur.ix) + Math.abs(other.iy - cur.iy) + Math.abs(other.iz - cur.iz)
        if (d === 1) {
          visited.add(other.id)
          queue.push(other)
        }
      }
    }

    if (comp.length < 2) continue

    let pol: Vec3T = [0, 0, 0]
    let vel: Vec3T = [0, 0, 0]
    let sx = 0
    let sy = 0
    let sz = 0
    let mr = 0
    let mg = 0
    let mb = 0
    for (const m of comp) {
      memberIds.add(m.id)
      pol = combineVec3(pol, m.pol)
      vel = combineVec3(vel, m.vel)
      sx += m.ix * LATTICE_SPACING
      sy += m.iy * LATTICE_SPACING
      sz += m.iz * LATTICE_SPACING
      const mRgb = polToRgb(m.pol)
      mr += mRgb[0]
      mg += mRgb[1]
      mb += mRgb[2]
    }
    const mixedRgb: [number, number, number] = [mr / comp.length, mg / comp.length, mb / comp.length]

    comp.sort((a, b) => a.iz - b.iz || a.ix - b.ix || a.iy - b.iy || a.id - b.id)

    let symbol: string | null = null
    if (comp.length === 2) {
      const [a, b] = comp
      const owner = a.bondLabel?.partnerId === b.id ? a : b.bondLabel?.partnerId === a.id ? b : null
      if (owner?.bondLabel) {
        const syms = owner.bondLabel.symbols
        symbol = syms[((owner.phase % syms.length) + syms.length) % syms.length]
      } else {
        const sa = currentParticleSymbol(a)
        const sb = currentParticleSymbol(b)
        if (sa && sb) {
          symbol = PAIR_COMPOSITE_SYMBOL[`${sa}+${sb}`] ?? PAIR_COMPOSITE_SYMBOL[`${sb}+${sa}`] ?? null
        }
      }
    }

    clusters.push({
      id: comp.map(m => m.id).sort((a, b) => a - b).join('-'),
      members: comp,
      pol,
      vel,
      rgb: mixedRgb,
      cx: sx / comp.length,
      cy: sy / comp.length,
      cz: sz / comp.length,
      symbol,
    })
  }

  return { clusters, memberIds }
}

function drawCapsulePath(
  ctx: CanvasRenderingContext2D,
  ax: number,
  ay: number,
  bx: number,
  by: number,
  radius: number,
) {
  const dx = bx - ax
  const dy = by - ay
  const dist = Math.hypot(dx, dy)
  if (dist < 1) {
    ctx.beginPath()
    ctx.arc(ax, ay, radius, 0, Math.PI * 2)
    return
  }
  const ang = Math.atan2(dy, dx)
  ctx.beginPath()
  ctx.arc(ax, ay, radius, ang + Math.PI / 2, ang + (3 * Math.PI) / 2)
  ctx.arc(bx, by, radius, ang - Math.PI / 2, ang + Math.PI / 2)
  ctx.closePath()
}

function clusterToInfo(cl: CompositeCluster): CompositeClusterInfo {
  const { evolution, axis } = axisAndEvolutionFromVel(cl.vel, cl.members[0]?.axis ?? 'x')
  return {
    id: cl.id,
    memberIds: cl.members.map(m => m.id),
    memberSymbols: cl.members.map(m => currentParticleSymbol(m) ?? '•'),
    symbol: cl.symbol,
    pol: cl.pol,
    vel: cl.vel,
    evolution,
    axis,
    rank: cl.members.length,
  }
}

/**
 * Draw a sleek unified pill/capsule for a composite cluster (split = 0) that smoothly opens up
 * into its individual constituent particles as the user zooms in (split -> 1).
 */
function drawCompositePill(
  ctx: CanvasRenderingContext2D,
  cam: ReturnType<typeof buildCameraBasis>,
  cluster: CompositeCluster,
  split: number,
  selected: boolean,
  dark: boolean,
  dpr: number,
) {
  const pillAlpha = 1 - split
  const centerProj = project3D(cam, cluster.cx, cluster.cy, cluster.cz)
  if (!centerProj) return

  const memberProjs = cluster.members
    .map(m => project3D(cam, m.ix * LATTICE_SPACING, m.iy * LATTICE_SPACING, m.iz * LATTICE_SPACING))
    .filter((p): p is NonNullable<typeof p> => p !== null)
  if (memberProjs.length < 2) return

  const [cr, cg, cb] = cluster.rgb
  const avgScale = memberProjs.reduce((acc, p) => acc + p.scale, 0) / memberProjs.length
  const baseR = Math.max(9 * dpr, POINT_RADIUS * avgScale)
  const pillR = baseR * 1.18

  // When zoomed all the way in (split > 0.85), show only a subtle hairline bond linking the individual particles
  if (pillAlpha <= 0.04) {
    if (memberProjs.length === 2) {
      const [pa, pb] = memberProjs
      const rgbA = polToRgb(cluster.members[0].pol)
      const rgbB = polToRgb(cluster.members[1].pol)
      const lineGrad = ctx.createLinearGradient(pa.x, pa.y, pb.x, pb.y)
      lineGrad.addColorStop(0, rgbStr(rgbA[0], rgbA[1], rgbA[2], dark ? 0.36 : 0.28))
      lineGrad.addColorStop(1, rgbStr(rgbB[0], rgbB[1], rgbB[2], dark ? 0.36 : 0.28))
      ctx.beginPath()
      ctx.moveTo(pa.x, pa.y)
      ctx.lineTo(pb.x, pb.y)
      ctx.strokeStyle = lineGrad
      ctx.lineWidth = 1.6 * dpr
      ctx.stroke()
    }
    return
  }

  ctx.save()
  ctx.globalAlpha = pillAlpha

  // Combined evolution arrow on the unified pill
  const [vx, vy, vz] = cluster.vel
  const vlen = Math.hypot(vx, vy, vz)
  if (vlen > 0) {
    const ux = vx / vlen
    const uy = vy / vlen
    const uz = vz / vlen
    const startProj = project3D(cam, cluster.cx + ux * 0.34, cluster.cy + uy * 0.34, cluster.cz + uz * 0.34)
    const tipProj = project3D(cam, cluster.cx + ux * 0.92, cluster.cy + uy * 0.92, cluster.cz + uz * 0.92)
    if (startProj && tipProj) {
      const dx = tipProj.x - startProj.x
      const dy = tipProj.y - startProj.y
      const len = Math.hypot(dx, dy)
      if (len >= 2 * dpr) {
        const ang = Math.atan2(dy, dx)
        const hLen = Math.min(len * 0.45, 8.5 * dpr)
        const lum = 0.299 * cr + 0.587 * cg + 0.114 * cb
        const arrowCol =
          lum < 55
            ? (dark ? 'rgba(226,232,240,0.88)' : 'rgba(30,41,59,0.88)')
            : lum > 220
              ? (dark ? 'rgba(255,255,255,0.92)' : 'rgba(51,65,85,0.82)')
              : rgbStr(cr, cg, cb, dark ? 0.94 : 0.88)
        ctx.beginPath()
        ctx.moveTo(startProj.x, startProj.y)
        ctx.lineTo(tipProj.x, tipProj.y)
        ctx.moveTo(tipProj.x, tipProj.y)
        ctx.lineTo(tipProj.x - Math.cos(ang - 0.52) * hLen, tipProj.y - Math.sin(ang - 0.52) * hLen)
        ctx.moveTo(tipProj.x, tipProj.y)
        ctx.lineTo(tipProj.x - Math.cos(ang + 0.52) * hLen, tipProj.y - Math.sin(ang + 0.52) * hLen)
        ctx.strokeStyle = arrowCol
        ctx.lineWidth = 2.2 * dpr
        ctx.lineCap = 'round'
        ctx.stroke()
      }
    }
  }

  if (memberProjs.length === 2) {
    const [pa, pb] = memberProjs
    const rgbA = polToRgb(cluster.members[0].pol)
    const rgbB = polToRgb(cluster.members[1].pol)

    // Soft ambient outer glow around the pill
    const glowR = pillR * 1.45
    drawCapsulePath(ctx, pa.x, pa.y, pb.x, pb.y, glowR)
    const glowGrad = ctx.createLinearGradient(pa.x, pa.y, pb.x, pb.y)
    glowGrad.addColorStop(0, rgbStr(rgbA[0], rgbA[1], rgbA[2], dark ? 0.16 : 0.10))
    glowGrad.addColorStop(0.5, rgbStr(cr, cg, cb, dark ? 0.20 : 0.12))
    glowGrad.addColorStop(1, rgbStr(rgbB[0], rgbB[1], rgbB[2], dark ? 0.16 : 0.10))
    ctx.fillStyle = glowGrad
    ctx.fill()

    // Solid shaded 3D-feel gradient pill transitioning A's color -> mixed color -> B's color
    drawCapsulePath(ctx, pa.x, pa.y, pb.x, pb.y, pillR)
    const bodyGrad = ctx.createLinearGradient(pa.x, pa.y, pb.x, pb.y)
    bodyGrad.addColorStop(0, rgbStr(rgbA[0], rgbA[1], rgbA[2], 0.96))
    bodyGrad.addColorStop(0.5, rgbStr(cr, cg, cb, 0.98))
    bodyGrad.addColorStop(1, rgbStr(rgbB[0], rgbB[1], rgbB[2], 0.96))
    ctx.fillStyle = bodyGrad
    ctx.fill()

    // Subtle 3D glossy top sheen across the capsule
    const dx = pb.x - pa.x
    const dy = pb.y - pa.y
    const dist = Math.hypot(dx, dy) || 1
    const nx = -dy / dist
    const ny = dx / dist
    const sheenGrad = ctx.createLinearGradient(
      centerProj.x + nx * pillR,
      centerProj.y + ny * pillR,
      centerProj.x - nx * pillR,
      centerProj.y - ny * pillR,
    )
    sheenGrad.addColorStop(0, 'rgba(255,255,255,0.34)')
    sheenGrad.addColorStop(0.45, 'rgba(255,255,255,0.04)')
    sheenGrad.addColorStop(1, 'rgba(0,0,0,0.38)')
    ctx.fillStyle = sheenGrad
    ctx.fill()

    // Crisp rim outline
    ctx.strokeStyle = selected
      ? (dark ? 'rgba(255,255,255,0.88)' : 'rgba(15,23,42,0.78)')
      : (dark ? 'rgba(255,255,255,0.22)' : 'rgba(15,23,42,0.18)')
    ctx.lineWidth = (selected ? 2.2 : 1.1) * dpr
    ctx.stroke()
  } else {
    // 3+ member unified hull
    const macroR = Math.max(12 * dpr, POINT_RADIUS * centerProj.scale * (1.28 + 0.1 * Math.min(cluster.members.length, 4)))
    const isGray = cluster.pol[0] === 0 && cluster.pol[1] === 0 && cluster.pol[2] === 0
    drawSphere(ctx, centerProj.x, centerProj.y, macroR, cluster.rgb, isGray, dark, selected, dpr)
  }

  // Singular composite symbol centered cleanly inside the pill
  if (cluster.symbol) {
    const lum = 0.299 * cr + 0.587 * cg + 0.114 * cb
    const fontSize = Math.max(11 * dpr, pillR * 0.92)
    ctx.font = `700 ${fontSize}px STIXGeneral, ui-sans-serif, -apple-system, sans-serif`
    ctx.textAlign = 'center'
    ctx.textBaseline = 'middle'
    ctx.fillStyle = lum > 165 ? 'rgba(15,23,42,0.94)' : 'rgba(255,255,255,0.98)'
    if (lum <= 165) {
      ctx.shadowColor = 'rgba(0,0,0,0.45)'
      ctx.shadowBlur = 2.5 * dpr
    }
    ctx.fillText(cluster.symbol, centerProj.x, centerProj.y + 0.5 * dpr)
  }

  ctx.restore()
}

function drawFlashes(
  ctx: CanvasRenderingContext2D,
  cam: ReturnType<typeof buildCameraBasis>,
  flashes: Array<{ ix: number; iy: number; iz: number; rgb: [number, number, number] }>,
  dark: boolean,
  dpr: number,
) {
  for (const fl of flashes) {
    const pt = project3D(cam, fl.ix * LATTICE_SPACING, fl.iy * LATTICE_SPACING, fl.iz * LATTICE_SPACING)
    if (!pt) continue
    const [cr, cg, cb] = fl.rgb
    const mr = Math.max(20 * dpr, POINT_RADIUS * pt.scale * 2.2)
    ctx.beginPath()
    ctx.arc(pt.x, pt.y, mr, 0, Math.PI * 2)
    ctx.strokeStyle = rgbStr(cr, cg, cb, dark ? 0.78 : 0.68)
    ctx.lineWidth = 2.0 * dpr
    ctx.stroke()
  }
}

function drawEmptySite(
  ctx: CanvasRenderingContext2D,
  x: number,
  y: number,
  distFromCenter: number,
  hovered: boolean,
  dark: boolean,
  dpr: number,
) {
  const fade = Math.max(0.2, 1 - distFromCenter / 6.2)
  const r = (hovered ? 5.2 : 2.8) * dpr
  ctx.beginPath()
  ctx.arc(x, y, r, 0, Math.PI * 2)
  ctx.fillStyle = hovered
    ? (dark ? 'rgba(255,255,255,0.72)' : 'rgba(15,23,42,0.62)')
    : (dark ? `rgba(255,255,255,${0.26 * fade})` : `rgba(15,23,42,${0.24 * fade})`)
  ctx.fill()
  if (hovered) {
    ctx.beginPath()
    ctx.arc(x, y, r + 4 * dpr, 0, Math.PI * 2)
    ctx.strokeStyle = dark ? 'rgba(255,255,255,0.38)' : 'rgba(15,23,42,0.32)'
    ctx.lineWidth = 1.2 * dpr
    ctx.stroke()
  }
}

function drawSphere(
  ctx: CanvasRenderingContext2D,
  x: number,
  y: number,
  r: number,
  rgb: [number, number, number],
  isGray: boolean,
  dark: boolean,
  selected: boolean,
  dpr: number,
) {
  const [cr, cg, cb] = rgb
  const lum = (cr + cg + cb) / 3

  if (lum < 55 && dark) {
    ctx.beginPath()
    ctx.arc(x, y, r + 1.4 * dpr, 0, Math.PI * 2)
    ctx.strokeStyle = 'rgba(255,255,255,0.30)'
    ctx.lineWidth = 1.2 * dpr
    ctx.stroke()
  } else if (lum > 220 && !dark) {
    ctx.beginPath()
    ctx.arc(x, y, r + 1.0 * dpr, 0, Math.PI * 2)
    ctx.strokeStyle = 'rgba(15,23,42,0.20)'
    ctx.lineWidth = 1.2 * dpr
    ctx.stroke()
  }

  if (!isGray && lum > 55) {
    const glow = ctx.createRadialGradient(x, y, r * 0.4, x, y, r * 1.65)
    glow.addColorStop(0, rgbStr(cr, cg, cb, dark ? 0.24 : 0.14))
    glow.addColorStop(1, rgbStr(cr, cg, cb, 0))
    ctx.beginPath()
    ctx.arc(x, y, r * 1.65, 0, Math.PI * 2)
    ctx.fillStyle = glow
    ctx.fill()
  }

  const grad = ctx.createRadialGradient(x - r * 0.32, y - r * 0.34, r * 0.06, x, y, r)
  if (lum < 55) {
    grad.addColorStop(0, '#62687c')
    grad.addColorStop(0.3, rgbStr(cr, cg, cb))
    grad.addColorStop(1, '#08090c')
  } else {
    grad.addColorStop(0, '#ffffff')
    grad.addColorStop(0.28, rgbStr(cr, cg, cb))
    grad.addColorStop(0.84, rgbStr(cr * 0.56, cg * 0.56, cb * 0.56))
    grad.addColorStop(1, rgbStr(cr * 0.22, cg * 0.22, cb * 0.22))
  }

  ctx.beginPath()
  ctx.arc(x, y, r, 0, Math.PI * 2)
  ctx.fillStyle = grad
  ctx.fill()

  if (selected) {
    ctx.beginPath()
    ctx.arc(x, y, r + 5 * dpr, 0, Math.PI * 2)
    ctx.strokeStyle = dark ? 'rgba(255,255,255,0.65)' : 'rgba(15,23,42,0.55)'
    ctx.lineWidth = 1.5 * dpr
    ctx.stroke()
  }
}

/**
 * Directional evolution arrow pointing directly along the particle's discrete velocity vector `p.vel`.
 */
function drawEvolutionArrow(
  ctx: CanvasRenderingContext2D,
  cam: ReturnType<typeof buildCameraBasis>,
  p: LatticeParticle,
  rgb: [number, number, number],
  dark: boolean,
  dpr: number,
  frontHalf: boolean,
) {
  const [vx, vy, vz] = p.vel
  const vlen = Math.hypot(vx, vy, vz)
  if (vlen === 0) return
  const ux = vx / vlen
  const uy = vy / vlen
  const uz = vz / vlen
  const px = p.ix * LATTICE_SPACING
  const py = p.iy * LATTICE_SPACING
  const pz = p.iz * LATTICE_SPACING

  const centerProj = project3D(cam, px, py, pz)
  const startProj = project3D(cam, px + ux * POINT_RADIUS * 1.05, py + uy * POINT_RADIUS * 1.05, pz + uz * POINT_RADIUS * 1.05)
  const tipProj = project3D(cam, px + ux * (POINT_RADIUS + 0.52), py + uy * (POINT_RADIUS + 0.52), pz + uz * (POINT_RADIUS + 0.52))
  if (!centerProj || !startProj || !tipProj) return

  const isFront = tipProj.depth <= centerProj.depth
  if (isFront !== frontHalf) return

  const [cr, cg, cb] = rgb
  const lum = (cr + cg + cb) / 3
  const strokeColor =
    lum < 55
      ? (dark ? 'rgba(226,232,240,0.88)' : 'rgba(30,41,59,0.88)')
      : lum > 220
        ? (dark ? 'rgba(255,255,255,0.92)' : 'rgba(51,65,85,0.80)')
        : rgbStr(cr, cg, cb, dark ? 0.96 : 0.90)

  const dx = tipProj.x - startProj.x
  const dy = tipProj.y - startProj.y
  const len = Math.hypot(dx, dy)
  if (len < 2 * dpr) return
  const ang = Math.atan2(dy, dx)
  const headLen = Math.min(len * 0.45, 9 * dpr)

  ctx.beginPath()
  ctx.moveTo(startProj.x, startProj.y)
  ctx.lineTo(tipProj.x, tipProj.y)
  ctx.strokeStyle = strokeColor
  ctx.lineWidth = 2.4 * dpr
  ctx.lineCap = 'round'
  ctx.stroke()

  ctx.beginPath()
  ctx.moveTo(tipProj.x, tipProj.y)
  ctx.lineTo(tipProj.x - Math.cos(ang - 0.52) * headLen, tipProj.y - Math.sin(ang - 0.52) * headLen)
  ctx.moveTo(tipProj.x, tipProj.y)
  ctx.lineTo(tipProj.x - Math.cos(ang + 0.52) * headLen, tipProj.y - Math.sin(ang + 0.52) * headLen)
  ctx.strokeStyle = strokeColor
  ctx.lineWidth = 2.4 * dpr
  ctx.lineCap = 'round'
  ctx.stroke()
}

export function PointSandbox({
  particles,
  flashes,
  selectedId,
  selectedClusterId,
  initialZoom,
  cameraKey,
  playbackRate,
  onAdvanceTick,
  onClickParticle,
  onClickComposite,
  onClickEmptySite,
  onClearSelection,
  onUpdateAnchor,
  onDragState,
}: {
  particles: LatticeParticle[]
  flashes: Array<{ ix: number; iy: number; iz: number; rgb: [number, number, number] }>
  selectedId: number | null
  selectedClusterId: string | null
  initialZoom: number
  cameraKey: string
  playbackRate: number
  onAdvanceTick: (delta: 1 | -1) => void
  onClickParticle: (id: number, anchor: AnchorPos) => void
  onClickComposite: (info: CompositeClusterInfo, anchor: AnchorPos) => void
  onClickEmptySite: (coord: LatticeCoord, anchor: AnchorPos) => void
  onClearSelection: () => void
  onUpdateAnchor: (anchor: AnchorPos | null) => void
  onDragState?: (dragging: boolean) => void
}) {
  const canvasRef = useRef<HTMLCanvasElement | null>(null)
  const particlesRef = useRef(particles)
  const flashesRef = useRef(flashes)
  const selectedRef = useRef(selectedId)
  const selectedClusterRef = useRef(selectedClusterId)
  const rateRef = useRef(playbackRate)
  const onAdvanceRef = useRef(onAdvanceTick)
  const onClickParticleRef = useRef(onClickParticle)
  const onClickCompositeRef = useRef(onClickComposite)
  const onClickEmptyRef = useRef(onClickEmptySite)
  const onClearRef = useRef(onClearSelection)
  const onAnchorRef = useRef(onUpdateAnchor)
  const onDragRef = useRef(onDragState)
  particlesRef.current = particles
  flashesRef.current = flashes
  selectedRef.current = selectedId
  selectedClusterRef.current = selectedClusterId
  rateRef.current = playbackRate
  onAdvanceRef.current = onAdvanceTick
  onClickParticleRef.current = onClickParticle
  onClickCompositeRef.current = onClickComposite
  onClickEmptyRef.current = onClickEmptySite
  onClearRef.current = onClearSelection
  onAnchorRef.current = onUpdateAnchor
  onDragRef.current = onDragState

  const camRef = useRef({ ...DEFAULT_CAM, zoom: initialZoom })
  const initialZoomRef = useRef(initialZoom)
  initialZoomRef.current = initialZoom
  const accumRef = useRef(0)
  const hoverKeyRef = useRef<string | null>(null)

  useEffect(() => {
    camRef.current = { ...DEFAULT_CAM, zoom: initialZoom }
  }, [cameraKey, initialZoom])

  useEffect(() => {
    if (playbackRate === 0) accumRef.current = 0
  }, [playbackRate])

  useEffect(() => {
    const canvas = canvasRef.current
    if (!canvas) return
    const ctx = canvas.getContext('2d')
    if (!ctx) return

    let alive = true
    let raf = 0

    const resize = () => {
      const rect = canvas.getBoundingClientRect()
      const dpr = Math.min(window.devicePixelRatio || 1, 2)
      canvas.width = Math.max(1, Math.floor(rect.width * dpr))
      canvas.height = Math.max(1, Math.floor(rect.height * dpr))
    }
    resize()
    const ro = new ResizeObserver(resize)
    ro.observe(canvas)

    const buildFrameCam = (w: number, h: number) => {
      const base = buildCameraBasis(camRef.current.yaw, camRef.current.pitch, camRef.current.zoom, w, h)
      return {
        ...base,
        ro: [
          base.ro[0] + camRef.current.panX,
          base.ro[1] + camRef.current.panY,
          base.ro[2] + camRef.current.panZ,
        ] as [number, number, number],
      }
    }

    const projectAnchorAt = (wx: number, wy: number, wz: number): AnchorPos | null => {
      const rect = canvas.getBoundingClientRect()
      const dpr = canvas.width / Math.max(rect.width, 1)
      const cam = buildFrameCam(canvas.width, canvas.height)
      const pt = project3D(cam, wx, wy, wz)
      if (!pt) return null
      return { x: pt.x / dpr, y: pt.y / dpr, width: rect.width, height: rect.height }
    }

    const syncSelectedAnchor = () => {
      const clId = selectedClusterRef.current
      if (clId) {
        const { clusters } = findCompositeClusters(particlesRef.current)
        const cl = clusters.find(c => c.id === clId)
        if (cl) {
          onAnchorRef.current(projectAnchorAt(cl.cx, cl.cy, cl.cz))
          return
        }
      }
      const id = selectedRef.current
      if (id === null) return
      const p = particlesRef.current.find(item => item.id === id)
      if (!p) return
      onAnchorRef.current(projectAnchorAt(p.ix * LATTICE_SPACING, p.iy * LATTICE_SPACING, p.iz * LATTICE_SPACING))
    }

    const hitTest = (
      clientX: number,
      clientY: number,
    ):
      | { kind: 'composite'; cluster: CompositeCluster }
      | { kind: 'particle'; particle: LatticeParticle }
      | { kind: 'site'; site: LatticeCoord }
      | null => {
      const rect = canvas.getBoundingClientRect()
      const dpr = canvas.width / Math.max(rect.width, 1)
      const mx = (clientX - rect.left) * dpr
      const my = (clientY - rect.top) * dpr
      const cam = buildFrameCam(canvas.width, canvas.height)
      // split = 0 -> unified pill (normal / zoomed out); split = 1 -> broken into individual particles (zoomed in close)
      const split = Math.max(0, Math.min(1, (7.4 - camRef.current.zoom) / 2.2))
      const { clusters, memberIds } = findCompositeClusters(particlesRef.current)

      // 1. When viewing unified pills (split < 0.5), tapping anywhere on a pill selects that composite
      if (split < 0.5) {
        let bestC: { cl: CompositeCluster; score: number } | null = null
        for (const cl of clusters) {
          const pts = cl.members
            .map(m => project3D(cam, m.ix * LATTICE_SPACING, m.iy * LATTICE_SPACING, m.iz * LATTICE_SPACING))
            .filter((p): p is NonNullable<typeof p> => p !== null)
          if (pts.length === 0) continue
          const centerPt = project3D(cam, cl.cx, cl.cy, cl.cz)
          if (!centerPt) continue
          const hitR = Math.max(24 * dpr, POINT_RADIUS * centerPt.scale * 1.4)
          let minD = Math.hypot(mx - centerPt.x, my - centerPt.y)
          if (pts.length === 2) {
            // Distance to line segment connecting pa..pb (the full pill body!)
            const [pa, pb] = pts
            const abx = pb.x - pa.x
            const aby = pb.y - pa.y
            const abLen2 = abx * abx + aby * aby || 1
            const t = Math.max(0, Math.min(1, ((mx - pa.x) * abx + (my - pa.y) * aby) / abLen2))
            const segD = Math.hypot(mx - (pa.x + abx * t), my - (pa.y + aby * t))
            minD = Math.min(minD, segD)
          }
          if (minD <= hitR) {
            const score = minD + centerPt.depth * 2 * dpr
            if (!bestC || score < bestC.score) bestC = { cl, score }
          }
        }
        if (bestC) return { kind: 'composite', cluster: bestC.cl }
      }

      // 2. Check individual particles (all free particles always; cluster members when split >= 0.5)
      let bestP: { p: LatticeParticle; score: number } | null = null
      for (const p of particlesRef.current) {
        if (split < 0.5 && memberIds.has(p.id)) continue
        const pt = project3D(cam, p.ix * LATTICE_SPACING, p.iy * LATTICE_SPACING, p.iz * LATTICE_SPACING)
        if (!pt) continue
        const hitR = Math.max(24 * dpr, POINT_RADIUS * pt.scale * 1.45)
        const d = Math.hypot(mx - pt.x, my - pt.y)
        if (d <= hitR) {
          const score = d + pt.depth * 2 * dpr
          if (!bestP || score < bestP.score) bestP = { p, score }
        }
      }
      if (bestP) return { kind: 'particle', particle: bestP.p }

      // 3. Check visible empty lattice sites around current pan center
      const cx = Math.round(camRef.current.panX / LATTICE_SPACING)
      const cy = Math.round(camRef.current.panY / LATTICE_SPACING)
      const cz = Math.round(camRef.current.panZ / LATTICE_SPACING)
      const sites = buildVisibleSites(cx, cy, cz)
      let bestS: { site: LatticeCoord; score: number } | null = null
      for (const site of sites) {
        const pt = project3D(cam, site.ix * LATTICE_SPACING, site.iy * LATTICE_SPACING, site.iz * LATTICE_SPACING)
        if (!pt) continue
        const d = Math.hypot(mx - pt.x, my - pt.y)
        if (d <= 18 * dpr) {
          const score = d + pt.depth * 2 * dpr
          if (!bestS || score < bestS.score) bestS = { site, score }
        }
      }
      return bestS ? { kind: 'site', site: bestS.site } : null
    }

    const activePointers = new Map<number, { x: number; y: number }>()
    let dragMode: 'none' | 'orbit' | 'pan' | 'pinch' = 'none'
    let downX = 0
    let downY = 0
    let lastX = 0
    let lastY = 0
    let moved = 0
    let lastPinchDist = 0
    let lastPinchMidX = 0
    let lastPinchMidY = 0

    const panByScreenDelta = (dx: number, dy: number) => {
      const rect = canvas.getBoundingClientRect()
      const dpr = canvas.width / Math.max(rect.width, 1)
      const cam = buildFrameCam(canvas.width, canvas.height)
      const worldPerPx = camRef.current.zoom / Math.max(1.85 * canvas.height * 0.5, 1)
      const moveRight = -dx * dpr * worldPerPx
      const moveUp = dy * dpr * worldPerPx
      camRef.current.panX += cam.uu[0] * moveRight + cam.vv[0] * moveUp
      camRef.current.panY += cam.uu[1] * moveRight + cam.vv[1] * moveUp
      camRef.current.panZ += cam.uu[2] * moveRight + cam.vv[2] * moveUp
    }

    const onDown = (e: PointerEvent) => {
      activePointers.set(e.pointerId, { x: e.clientX, y: e.clientY })
      canvas.setPointerCapture(e.pointerId)

      if (activePointers.size === 2) {
        const pts = [...activePointers.values()]
        lastPinchDist = Math.hypot(pts[1].x - pts[0].x, pts[1].y - pts[0].y)
        lastPinchMidX = (pts[0].x + pts[1].x) * 0.5
        lastPinchMidY = (pts[0].y + pts[1].y) * 0.5
        dragMode = 'pinch'
        onDragRef.current?.(true)
        return
      }

      downX = e.clientX
      downY = e.clientY
      lastX = e.clientX
      lastY = e.clientY
      moved = 0
      dragMode = e.shiftKey || e.button === 2 || e.button === 1 ? 'pan' : 'orbit'
    }

    const onMove = (e: PointerEvent) => {
      if (!activePointers.has(e.pointerId)) {
        const hit = hitTest(e.clientX, e.clientY)
        hoverKeyRef.current = hit?.kind === 'site' ? `${hit.site.ix},${hit.site.iy},${hit.site.iz}` : null
        canvas.style.cursor = hit ? 'pointer' : 'grab'
        return
      }
      activePointers.set(e.pointerId, { x: e.clientX, y: e.clientY })

      if (dragMode === 'pinch' && activePointers.size >= 2) {
        const pts = [...activePointers.values()]
        const dist = Math.hypot(pts[1].x - pts[0].x, pts[1].y - pts[0].y)
        const midX = (pts[0].x + pts[1].x) * 0.5
        const midY = (pts[0].y + pts[1].y) * 0.5
        if (lastPinchDist > 0) {
          camRef.current.zoom = Math.max(3.0, Math.min(22.0, camRef.current.zoom * (lastPinchDist / Math.max(dist, 1))))
        }
        panByScreenDelta(midX - lastPinchMidX, midY - lastPinchMidY)
        lastPinchDist = dist
        lastPinchMidX = midX
        lastPinchMidY = midY
        return
      }

      const dx = e.clientX - lastX
      const dy = e.clientY - lastY
      lastX = e.clientX
      lastY = e.clientY
      moved += Math.hypot(dx, dy)
      if (moved >= 6) onDragRef.current?.(true)

      if (dragMode === 'pan' && moved >= 3) {
        panByScreenDelta(dx, dy)
      } else if (dragMode === 'orbit' && moved >= 4) {
        camRef.current.yaw -= dx * 0.008
        camRef.current.pitch = Math.max(-1.25, Math.min(1.25, camRef.current.pitch + dy * 0.007))
      }
    }

    const onUp = (e: PointerEvent) => {
      activePointers.delete(e.pointerId)
      if (canvas.hasPointerCapture(e.pointerId)) canvas.releasePointerCapture(e.pointerId)

      const isTap = moved < 6 && Math.hypot(e.clientX - downX, e.clientY - downY) < 6
      if (isTap) {
        const hit = hitTest(e.clientX, e.clientY)
        if (hit?.kind === 'composite') {
          const anchor = projectAnchorAt(hit.cluster.cx, hit.cluster.cy, hit.cluster.cz)
          if (anchor) onClickCompositeRef.current(clusterToInfo(hit.cluster), anchor)
        } else if (hit?.kind === 'particle') {
          const anchor = projectAnchorAt(
            hit.particle.ix * LATTICE_SPACING,
            hit.particle.iy * LATTICE_SPACING,
            hit.particle.iz * LATTICE_SPACING,
          )
          if (anchor) onClickParticleRef.current(hit.particle.id, anchor)
        } else if (hit?.kind === 'site') {
          const anchor = projectAnchorAt(
            hit.site.ix * LATTICE_SPACING,
            hit.site.iy * LATTICE_SPACING,
            hit.site.iz * LATTICE_SPACING,
          )
          if (anchor) onClickEmptyRef.current(hit.site, anchor)
        } else {
          onClearRef.current()
        }
      } else {
        syncSelectedAnchor()
      }

      if (activePointers.size === 0) {
        dragMode = 'none'
        onDragRef.current?.(false)
      }
    }

    const onWheel = (e: WheelEvent) => {
      e.preventDefault()
      if (e.ctrlKey || e.metaKey) {
        camRef.current.zoom = Math.max(3.0, Math.min(22.0, camRef.current.zoom + e.deltaY * 0.015))
      } else if (Math.abs(e.deltaX) > 2 || e.shiftKey) {
        panByScreenDelta(-e.deltaX, -e.deltaY)
      } else {
        camRef.current.zoom = Math.max(3.0, Math.min(22.0, camRef.current.zoom + e.deltaY * 0.005))
      }
      syncSelectedAnchor()
    }

    const onContextMenu = (e: MouseEvent) => e.preventDefault()

    const onDblClick = (e: MouseEvent) => {
      if (!hitTest(e.clientX, e.clientY)) {
        camRef.current = { ...DEFAULT_CAM, zoom: initialZoomRef.current }
        syncSelectedAnchor()
      }
    }

    canvas.addEventListener('pointerdown', onDown)
    canvas.addEventListener('pointermove', onMove)
    canvas.addEventListener('pointerup', onUp)
    canvas.addEventListener('pointercancel', onUp)
    canvas.addEventListener('wheel', onWheel, { passive: false })
    canvas.addEventListener('contextmenu', onContextMenu)
    canvas.addEventListener('dblclick', onDblClick)

    let lastMs = performance.now()

    const frame = (now: number) => {
      if (!alive) return
      const dt = Math.min((now - lastMs) / 1000, 0.08)
      lastMs = now

      const dark = isDarkMode()
      const w = canvas.width
      const h = canvas.height
      const dpr = Math.min(window.devicePixelRatio || 1, 2)

      ctx.fillStyle = dark ? '#141417' : '#f6f6f7'
      ctx.fillRect(0, 0, w, h)

      // Pure discrete tick timer
      const rate = rateRef.current
      if (rate !== 0) {
        accumRef.current += dt * TICKS_PER_SEC * Math.abs(rate)
        while (accumRef.current >= 1) {
          accumRef.current -= 1
          onAdvanceRef.current(rate > 0 ? 1 : -1)
        }
      }

      const cam = buildFrameCam(w, h)
      const cx = Math.round(camRef.current.panX / LATTICE_SPACING)
      const cy = Math.round(camRef.current.panY / LATTICE_SPACING)
      const cz = Math.round(camRef.current.panZ / LATTICE_SPACING)
      drawLatticeFrame(ctx, cam, cx, cy, cz, dark, dpr)

      const pList = particlesRef.current
      for (const p of pList) {
        drawParticleTrail(ctx, cam, p, dark, dpr)
      }

      drawFlashes(ctx, cam, flashesRef.current, dark, dpr)

      // Zoom LOD:
      // - Normal / zoomed-out (zoom >= 7.4): split = 0 -> sleek unified pill with ONE singular symbol (u, e, d, ν...).
      // - Zoomed in close (zoom 7.4 -> 5.2): split ramps 0 -> 1 -> pill breaks into its proper individual particles (g, γ...).
      const split = Math.max(0, Math.min(1, (7.4 - camRef.current.zoom) / 2.2))
      const { clusters, memberIds } = findCompositeClusters(pList)

      const sites = buildVisibleSites(cx, cy, cz)
      type RenderItem =
        | { kind: 'site'; key: string; depth: number; x: number; y: number; dist: number }
        | { kind: 'particle'; p: LatticeParticle; depth: number; x: number; y: number; scale: number }
        | { kind: 'cluster'; cl: CompositeCluster; depth: number }

      const items: RenderItem[] = []
      for (const s of sites) {
        const pt = project3D(cam, s.ix * LATTICE_SPACING, s.iy * LATTICE_SPACING, s.iz * LATTICE_SPACING)
        if (!pt) continue
        items.push({
          kind: 'site',
          key: `${s.ix},${s.iy},${s.iz}`,
          depth: pt.depth,
          x: pt.x,
          y: pt.y,
          dist: Math.hypot(s.ix - cx, s.iy - cy, s.iz - cz),
        })
      }
      for (const p of pList) {
        if (memberIds.has(p.id) && split <= 0.03) continue
        const pt = project3D(cam, p.ix * LATTICE_SPACING, p.iy * LATTICE_SPACING, p.iz * LATTICE_SPACING)
        if (!pt) continue
        items.push({ kind: 'particle', p, depth: pt.depth, x: pt.x, y: pt.y, scale: pt.scale })
      }
      for (const cl of clusters) {
        const pt = project3D(cam, cl.cx, cl.cy, cl.cz)
        if (!pt) continue
        items.push({ kind: 'cluster', cl, depth: pt.depth })
      }
      items.sort((a, b) => b.depth - a.depth)

      for (const item of items) {
        if (item.kind === 'site') {
          drawEmptySite(ctx, item.x, item.y, item.dist, hoverKeyRef.current === item.key, dark, dpr)
          continue
        }
        if (item.kind === 'cluster') {
          drawCompositePill(ctx, cam, item.cl, split, item.cl.id === selectedClusterRef.current, dark, dpr)
          continue
        }
        const p = item.p
        const inCluster = memberIds.has(p.id)
        const innerAlpha = inCluster ? split : 1
        if (innerAlpha <= 0.03) continue

        const rgb = polToRgb(p.pol)
        const isGray = p.pol[0] === 0 && p.pol[1] === 0 && p.pol[2] === 0
        const r = Math.max(8 * dpr, POINT_RADIUS * item.scale)
        ctx.save()
        ctx.globalAlpha = innerAlpha
        drawEvolutionArrow(ctx, cam, p, rgb, dark, dpr, false)
        drawSphere(ctx, item.x, item.y, r, rgb, isGray, dark, p.id === selectedRef.current, dpr)
        drawEvolutionArrow(ctx, cam, p, rgb, dark, dpr, true)
        const displaySymbol = currentParticleSymbol(p)
        if (displaySymbol) {
          const lum = 0.299 * rgb[0] + 0.587 * rgb[1] + 0.114 * rgb[2]
          const fontSize = Math.max(9.5 * dpr, r * 0.92)
          ctx.font = `600 ${fontSize}px STIXGeneral, ui-sans-serif, -apple-system, sans-serif`
          ctx.textAlign = 'center'
          ctx.textBaseline = 'middle'
          ctx.fillStyle = lum > 165 ? 'rgba(15,23,42,0.92)' : 'rgba(255,255,255,0.96)'
          if (lum <= 165) {
            ctx.shadowColor = 'rgba(0,0,0,0.45)'
            ctx.shadowBlur = 2.5 * dpr
          }
          ctx.fillText(displaySymbol, item.x, item.y + 0.5 * dpr)
        }
        ctx.restore()
      }

      raf = requestAnimationFrame(frame)
    }
    raf = requestAnimationFrame(frame)

    return () => {
      alive = false
      cancelAnimationFrame(raf)
      ro.disconnect()
      canvas.removeEventListener('pointerdown', onDown)
      canvas.removeEventListener('pointermove', onMove)
      canvas.removeEventListener('pointerup', onUp)
      canvas.removeEventListener('pointercancel', onUp)
      canvas.removeEventListener('wheel', onWheel)
      canvas.removeEventListener('contextmenu', onContextMenu)
      canvas.removeEventListener('dblclick', onDblClick)
    }
  }, [])

  return (
    <canvas
      ref={canvasRef}
      className="block h-full w-full cursor-grab active:cursor-grabbing touch-none"
    />
  )
}
