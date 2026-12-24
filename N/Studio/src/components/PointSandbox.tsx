'use client'

import { useEffect, useRef } from 'react'
import { translateSymbol, type DomainLens } from '@/lib/domain-lens'
import { buildCameraBasis, project3D } from '@/lib/viewport-model'
import { type NWasmExports } from '@/lib/wasm-runtime'

let activeWasm: NWasmExports | null = null
export function attachWasmExports(exports: NWasmExports) {
  activeWasm = exports
}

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
  /** Optional hadron state label rendered when all `memberIds` form a 4-particle composite (e.g. ['p', 'β', 'n', 'β⁺']). */
  hadronLabel?: { memberIds: readonly number[]; symbols: readonly string[] }
  /** Optional element state label rendered when all `memberIds` form an 8-particle 2×2×2 cube (e.g. ['H', '?', '?', '?']). */
  elementLabel?: { memberIds: readonly number[]; symbols: readonly string[] }
  /** Optional 32-bit instruction / word label grouping 4 QBytes (32 qubits) into a single ARM64 instruction block. */
  wordLabel?: { memberIds: readonly number[] }
  /** Optional compute marker: derives live QPair / QNibble / QByte / Instruction symbols from member qubit states. */
  computeKind?: 'qubit'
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
  /** Optional 3-way singlet payload (R+G+B -> White γ -> R+G+B, or C+M+Y -> Black Z -> C+M+Y) that splits back out on the next tick. */
  singletSplit?: ReadonlyArray<{
    id: number
    basePol: Vec3T
    outPhase: number
    outPol: Vec3T
    spinSymbols: readonly string[]
    lastChromatic: Exclude<PointColor, 'gray'>
  }>
  /** Recent discrete trail of visited sites + RGB colors. */
  trail: Array<{ ix: number; iy: number; iz: number; rgb: [number, number, number]; dark: boolean }>
}

export interface CompositeClusterInfo {
  id: string
  memberIds: number[]
  memberSymbols: string[]
  symbol: string | null
  /** Optional explicit display title (used by Compute QPair/QNibble/QByte clusters to avoid Physics symbol collisions). */
  displayName?: string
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

/** Exact N.combine from Verifier.lean: saturating addition on balanced ternary {-1, 0, +1} (executes in WASM when mounted). */
export function combineT(a: Ternary, b: Ternary): Ternary {
  if (activeWasm) return activeWasm.combine_t(a, b) as Ternary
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

/**
 * 4-tick zigzag polarity orbit from Physics/ToE.lean:
 * - Red (+x) -> White (+xyz, γ) -> Blue (+z, W) -> Black (-xyz, Z) -> Red (+x, g)
 * - Green (+y) -> White (+xyz) -> Red (+x) -> Black (-xyz)
 * - Blue (+z) -> White (+xyz) -> Green (+y) -> Black (-xyz)
 * - Anti-orbits mirror through Black -> counter-axis -> White!
 */
export function polAtPhase(basePol: Vec3T, evolution: Evolution, phase: number): Vec3T {
  if (evolution === 'static') return basePol
  const p = ((phase % 4) + 4) % 4
  const named = polToNamedColor(basePol)
  if (named === 'red') return [colorToPol('red'), colorToPol('white'), colorToPol('blue'), colorToPol('black')][p]
  if (named === 'green') return [colorToPol('green'), colorToPol('white'), colorToPol('red'), colorToPol('black')][p]
  if (named === 'blue') return [colorToPol('blue'), colorToPol('white'), colorToPol('green'), colorToPol('black')][p]
  if (named === 'white') return [colorToPol('white'), colorToPol('blue'), colorToPol('black'), colorToPol('red')][p]
  if (named === 'cyan') return [colorToPol('cyan'), colorToPol('black'), colorToPol('yellow'), colorToPol('white')][p]
  if (named === 'magenta') return [colorToPol('magenta'), colorToPol('black'), colorToPol('cyan'), colorToPol('white')][p]
  if (named === 'yellow') return [colorToPol('yellow'), colorToPol('black'), colorToPol('magenta'), colorToPol('white')][p]
  if (named === 'black') return [colorToPol('black'), colorToPol('yellow'), colorToPol('white'), colorToPol('cyan')][p]
  if (named === 'gray') return colorToPol('gray')
  const inv: Vec3T = [(-basePol[0]) as Ternary, (-basePol[1]) as Ternary, (-basePol[2]) as Ternary]
  const fallback: Vec3T[] = [basePol, [1, 1, 1], inv, [-1, -1, -1]]
  return fallback[p]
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

/**
 * Spatial step velocity derived from polarity (strictly nearest-neighbor |Δx|+|Δy|+|Δz| ≤ 1):
 * - Single-axis chromatic (R/G/B/C/M/Y): unit step along ±x, ±y, ±z (|v| = 1).
 * - Zero-axis (Gray) or multi-axis (White, Black, or 2-axis blends): static in space ([0,0,0]) —
 *   no illegal √2 or √3 diagonal jumps.
 */
export function velFromPol(pol: Vec3T): Vec3T {
  if (activeWasm) {
    return [
      activeWasm.single_axis_vel(pol[0], pol[1], pol[2], 0) as Ternary,
      activeWasm.single_axis_vel(pol[0], pol[1], pol[2], 1) as Ternary,
      activeWasm.single_axis_vel(pol[0], pol[1], pol[2], 2) as Ternary,
    ]
  }
  const nz = (pol[0] !== 0 ? 1 : 0) + (pol[1] !== 0 ? 1 : 0) + (pol[2] !== 0 ? 1 : 0)
  return nz === 1 ? [pol[0], pol[1], pol[2]] : [0, 0, 0]
}

export function createParticle(
  id: number,
  ix: number,
  iy: number,
  iz: number,
  color: PointColor = 'red',
): LatticeParticle {
  const pol = colorToPol(color)
  const vel = velFromPol(pol)
  const { evolution, axis } = axisAndEvolutionFromVel(pol, 'x')
  const lastChromatic: Exclude<PointColor, 'gray'> = color === 'gray' ? 'red' : color
  return {
    id,
    ix,
    iy,
    iz,
    pol,
    phase: 0,
    basePol: pol,
    vel,
    axis,
    evolution,
    lastChromatic,
    trail: [],
  }
}

const FWD_SPIN_SYMBOLS = ['g', 'γ', 'W', 'Z'] as const
const BWD_SPIN_SYMBOLS = ['W', 'Z', 'g', 'γ'] as const
const BOSON_NAMES: Record<string, string> = {
  g: 'Gluon',
  γ: 'Photon',
  W: 'W Boson',
  Z: 'Z Boson',
  H: 'Higgs Boson',
}

function bosonFieldsForCombinedPol(
  combinedPol: Vec3T,
  fallbackLastChromatic: Exclude<PointColor, 'gray'>,
): Pick<LatticeParticle, 'symbol' | 'name' | 'spinSymbols' | 'phase' | 'basePol' | 'lastChromatic'> {
  const named = polToNamedColor(combinedPol)
  if (named === 'gray') {
    return {
      symbol: 'H',
      name: 'Higgs Boson',
      spinSymbols: undefined,
      phase: 0,
      basePol: [0, 0, 0],
      lastChromatic: fallbackLastChromatic,
    }
  }
  if (named === 'red' || named === 'green' || named === 'blue') {
    return {
      symbol: 'g',
      name: 'Gluon',
      spinSymbols: FWD_SPIN_SYMBOLS,
      phase: 0,
      basePol: combinedPol,
      lastChromatic: named,
    }
  }
  if (named === 'cyan' || named === 'magenta' || named === 'yellow') {
    return {
      symbol: 'W',
      name: 'W Boson',
      spinSymbols: BWD_SPIN_SYMBOLS,
      phase: 0,
      basePol: combinedPol,
      lastChromatic: named,
    }
  }
  if (named === 'white') {
    return {
      symbol: 'γ',
      name: 'Photon',
      spinSymbols: FWD_SPIN_SYMBOLS,
      phase: 1,
      basePol: colorToPol('red'),
      lastChromatic: fallbackLastChromatic,
    }
  }
  if (named === 'black') {
    return {
      symbol: 'Z',
      name: 'Z Boson',
      spinSymbols: BWD_SPIN_SYMBOLS,
      phase: 1,
      basePol: colorToPol('cyan'),
      lastChromatic: fallbackLastChromatic,
    }
  }
  return {
    symbol: undefined,
    name: undefined,
    spinSymbols: undefined,
    phase: 0,
    basePol: combinedPol,
    lastChromatic: fallbackLastChromatic,
  }
}

export interface PairStepOutcome {
  kind: 'static' | 'spin' | 'split' | 'headon'
  toA: LatticeCoord
  toB: LatticeCoord
  nextPolA: Vec3T
  nextPolB: Vec3T
  nextPhaseA: number
  nextPhaseB: number
}

/**
 * Exact discrete 2-boson interaction step on Z³ (strictly |Δx|+|Δy|+|Δz| ≤ 1 per boson, ZERO diagonal jumps):
 * - Head-on crossing (A->B & B->A): N.combine collision.
 * - Both static (H+H, γ+Z, Z+γ): stay in place at d = 1.
 * - Both chromatic (e.g. ch = g+W, s = W+g): each steps 1 edge along its own exact color;
 *   when aligned head-to-tail they stay at d = 1 and rotate their bond 90° discretely;
 *   otherwise they separate cleanly along their own axes without diagonal jumps.
 * - One chromatic + one chiral (γ ↻ or Z ↺, i.e. Gen 1 u/e/d/ν and Gen 3 t/ττ/b/ντ):
 *   the chromatic boson takes its own 1-edge color step while the chiral partner pivots 90°
 *   (into the vacated spot, or along its next color axis when pushed), giving discrete lattice spin & chirality.
 */
export function computePairStep(a: LatticeParticle, b: LatticeParticle): PairStepOutcome {
  const isFrozenA = a.basePol[0] === 0 && a.basePol[1] === 0 && a.basePol[2] === 0
  const isFrozenB = b.basePol[0] === 0 && b.basePol[1] === 0 && b.basePol[2] === 0
  const nextPhaseA = isFrozenA ? a.phase : (a.phase + 1) % 4
  const nextPhaseB = isFrozenB ? b.phase : (b.phase + 1) % 4
  const nextPolA = isFrozenA ? a.pol : polAtPhase(a.basePol, a.evolution === 'static' ? 'forward' : a.evolution, nextPhaseA)
  const nextPolB = isFrozenB ? b.pol : polAtPhase(b.basePol, b.evolution === 'static' ? 'forward' : b.evolution, nextPhaseB)

  const vA = velFromPol(a.pol)
  const vB = velFromPol(b.pol)
  const aMoving = vA[0] !== 0 || vA[1] !== 0 || vA[2] !== 0
  const bMoving = vB[0] !== 0 || vB[1] !== 0 || vB[2] !== 0

  const posA: LatticeCoord = { ix: a.ix, iy: a.iy, iz: a.iz }
  const posB: LatticeCoord = { ix: b.ix, iy: b.iy, iz: b.iz }
  const natA: LatticeCoord = { ix: a.ix + vA[0], iy: a.iy + vA[1], iz: a.iz + vA[2] }
  const natB: LatticeCoord = { ix: b.ix + vB[0], iy: b.iy + vB[1], iz: b.iz + vB[2] }

  if (
    aMoving &&
    bMoving &&
    natA.ix === b.ix &&
    natA.iy === b.iy &&
    natA.iz === b.iz &&
    natB.ix === a.ix &&
    natB.iy === a.iy &&
    natB.iz === a.iz
  ) {
    return { kind: 'headon', toA: posA, toB: posB, nextPolA, nextPolB, nextPhaseA, nextPhaseB }
  }

  if (!aMoving && !bMoving) {
    return { kind: 'static', toA: posA, toB: posB, nextPolA, nextPolB, nextPhaseA, nextPhaseB }
  }

  if (aMoving && bMoving) {
    const d = Math.abs(natA.ix - natB.ix) + Math.abs(natA.iy - natB.iy) + Math.abs(natA.iz - natB.iz)
    return {
      kind: d === 1 ? 'spin' : 'split',
      toA: natA,
      toB: natB,
      nextPolA,
      nextPolB,
      nextPhaseA,
      nextPhaseB,
    }
  }

  // One chromatic boson + one static/chiral boson
  if (aMoving && !bMoving) {
    if (isFrozenB) {
      return { kind: 'split', toA: natA, toB: posB, nextPolA, nextPolB, nextPhaseA, nextPhaseB }
    }
    if (natA.ix === b.ix && natA.iy === b.iy && natA.iz === b.iz) {
      const nextVB = velFromPol(nextPolB)
      const nextBNonZero = nextVB[0] !== 0 || nextVB[1] !== 0 || nextVB[2] !== 0
      const reversesA = nextVB[0] === -vA[0] && nextVB[1] === -vA[1] && nextVB[2] === -vA[2]
      const dirB = nextBNonZero && !reversesA ? nextVB : vA
      return {
        kind: 'spin',
        toA: natA,
        toB: { ix: b.ix + dirB[0], iy: b.iy + dirB[1], iz: b.iz + dirB[2] },
        nextPolA,
        nextPolB,
        nextPhaseA,
        nextPhaseB,
      }
    }
    return { kind: 'spin', toA: natA, toB: posA, nextPolA, nextPolB, nextPhaseA, nextPhaseB }
  }

  // !aMoving && bMoving
  if (isFrozenA) {
    return { kind: 'split', toA: posA, toB: natB, nextPolA, nextPolB, nextPhaseA, nextPhaseB }
  }
  if (natB.ix === a.ix && natB.iy === a.iy && natB.iz === a.iz) {
    const nextVA = velFromPol(nextPolA)
    const nextANonZero = nextVA[0] !== 0 || nextVA[1] !== 0 || nextVA[2] !== 0
    const reversesB = nextVA[0] === -vB[0] && nextVA[1] === -vB[1] && nextVA[2] === -vB[2]
    const dirA = nextANonZero && !reversesB ? nextVA : vB
    return {
      kind: 'spin',
      toA: { ix: a.ix + dirA[0], iy: a.iy + dirA[1], iz: a.iz + dirA[2] },
      toB: natB,
      nextPolA,
      nextPolB,
      nextPhaseA,
      nextPhaseB,
    }
  }
  return { kind: 'spin', toA: posB, toB: natB, nextPolA, nextPolB, nextPhaseA, nextPhaseB }
}

/**
 * Pure discrete 1-tick lattice evolution + N.combine interaction law:
 * 1. Head-on edge crossings (A: u->v and B: v->u on the same tick) collide and combine via N.combine.
 * 2. Isolated adjacent 2-boson pairs (Fermions, d == 1) interact via computePairStep (discrete 90° lattice spin,
 *    strictly |Δx|+|Δy|+|Δz| ≤ 1 per boson, zero diagonal jumps).
 * 3. Free bosons step 1 discrete unit along their color axis (or turn in place for White/Black; rest for Gray).
 * 4. Multiple particles arriving at the same discrete lattice site combine via N.combine.
 */
export function stepLatticeDiscrete(particles: LatticeParticle[]): {
  next: LatticeParticle[]
  flashes: Array<{ ix: number; iy: number; iz: number; rgb: [number, number, number] }>
} {
  if (particles.length === 0) return { next: [], flashes: [] }

  // Detect isolated 2-boson adjacent components (Fermions: d == 1) and compute their discrete spin step
  const pairTarget = new Map<number, LatticeCoord>()
  {
    const visited = new Set<number>()
    for (let i = 0; i < particles.length; i++) {
      if (visited.has(i)) continue
      const queue = [i]
      const comp: number[] = []
      visited.add(i)
      while (queue.length > 0) {
        const cur = queue.shift()!
        comp.push(cur)
        const pc = particles[cur]
        for (let j = 0; j < particles.length; j++) {
          if (visited.has(j)) continue
          const pj = particles[j]
          const d = Math.abs(pj.ix - pc.ix) + Math.abs(pj.iy - pc.iy) + Math.abs(pj.iz - pc.iz)
          if (d === 1) {
            visited.add(j)
            queue.push(j)
          }
        }
      }
      if (comp.length === 2) {
        const [ia, ib] = comp
        const pa = particles[ia]
        const pb = particles[ib]
        if (!pa.singletSplit && !pb.singletSplit) {
          const outcome = computePairStep(pa, pb)
          if (outcome.kind === 'spin' || outcome.kind === 'static') {
            pairTarget.set(ia, outcome.toA)
            pairTarget.set(ib, outcome.toB)
          }
        }
      }
    }
  }

  // Propose next discrete positions & next polarity phases (expanding any 3-way White γ / Black Z singlet back out into 3 rays)
  const proposals: Array<{
    idx: number
    src: LatticeParticle
    fromKey: string
    toIx: number
    toIy: number
    toIz: number
    toKey: string
    nextPhase: number
    nextPol: Vec3T
    nextTrail: LatticeParticle['trail']
  }> = []

  for (let i = 0; i < particles.length; i++) {
    const p = particles[i]
    const curRgb = polToRgb(p.pol)
    const curDark = (curRgb[0] + curRgb[1] + curRgb[2]) / 3 < 55

    if (p.singletSplit && p.singletSplit.length > 0) {
      const splitTrail = [{ ix: p.ix, iy: p.iy, iz: p.iz, rgb: curRgb, dark: curDark }, ...p.trail].slice(0, 8)
      for (const ray of p.singletSplit) {
        const stepVel = velFromPol(ray.outPol)
        const toIx = p.ix + stepVel[0]
        const toIy = p.iy + stepVel[1]
        const toIz = p.iz + stepVel[2]
        const { evolution, axis } = axisAndEvolutionFromVel(ray.outPol, p.axis)
        const outSym = ray.spinSymbols[((ray.outPhase % ray.spinSymbols.length) + ray.spinSymbols.length) % ray.spinSymbols.length]
        const raySrc: LatticeParticle = {
          id: ray.id,
          ix: p.ix,
          iy: p.iy,
          iz: p.iz,
          pol: ray.outPol,
          basePol: ray.basePol,
          phase: ray.outPhase,
          vel: stepVel,
          axis,
          evolution,
          lastChromatic: ray.lastChromatic,
          spinSymbols: ray.spinSymbols,
          symbol: outSym,
          name: BOSON_NAMES[outSym] ?? outSym,
          trail: splitTrail,
        }
        proposals.push({
          idx: proposals.length,
          src: raySrc,
          fromKey: `${p.ix},${p.iy},${p.iz}`,
          toIx,
          toIy,
          toIz,
          toKey: `${toIx},${toIy},${toIz}`,
          nextPhase: ray.outPhase,
          nextPol: ray.outPol,
          nextTrail: splitTrail,
        })
      }
      continue
    }

    const isFrozen = p.basePol[0] === 0 && p.basePol[1] === 0 && p.basePol[2] === 0
    const nextPhase = isFrozen ? p.phase : (p.phase + 1) % 4
    const nextPol = isFrozen ? p.pol : polAtPhase(p.basePol, p.evolution === 'static' ? 'forward' : p.evolution, nextPhase)
    const nextTrail = isFrozen
      ? p.trail
      : [{ ix: p.ix, iy: p.iy, iz: p.iz, rgb: curRgb, dark: curDark }, ...p.trail].slice(0, 8)
    const forcedTarget = pairTarget.get(i)
    const ownVel = velFromPol(p.pol)
    const toIx = forcedTarget ? forcedTarget.ix : p.ix + ownVel[0]
    const toIy = forcedTarget ? forcedTarget.iy : p.iy + ownVel[1]
    const toIz = forcedTarget ? forcedTarget.iz : p.iz + ownVel[2]
    proposals.push({
      idx: proposals.length,
      src: p,
      fromKey: `${p.ix},${p.iy},${p.iz}`,
      toIx,
      toIy,
      toIz,
      toKey: `${toIx},${toIy},${toIz}`,
      nextPhase,
      nextPol,
      nextTrail,
    })
  }

  // Detect closed 4-cycles on 2×2 plaquettes (p0 -> p1 -> p2 -> p3 -> p0):
  // Bound particles circulating around a 2×2 plane advance 1 lattice step to the next corner
  // and turn tangent to that corner, keeping the composite static in space (net velocity = 0).
  const byFrom = new Map<string, number>()
  for (let i = 0; i < proposals.length; i++) {
    byFrom.set(proposals[i].fromKey, i)
  }
  const plaquetteNextVel = new Map<number, Vec3T>()
  const visitedCycle = new Set<number>()
  for (let i = 0; i < proposals.length; i++) {
    if (visitedCycle.has(i)) continue
    const p0 = proposals[i]
    if (p0.fromKey === p0.toKey) continue
    const i1 = byFrom.get(p0.toKey)
    if (i1 === undefined || i1 === i) continue
    const p1 = proposals[i1]
    const i2 = byFrom.get(p1.toKey)
    if (i2 === undefined || i2 === i || i2 === i1) continue
    const p2 = proposals[i2]
    const i3 = byFrom.get(p2.toKey)
    if (i3 === undefined || i3 === i || i3 === i1 || i3 === i2) continue
    const p3 = proposals[i3]
    if (p3.toKey !== p0.fromKey) continue
    const sx = p0.src.vel[0] + p1.src.vel[0] + p2.src.vel[0] + p3.src.vel[0]
    const sy = p0.src.vel[1] + p1.src.vel[1] + p2.src.vel[1] + p3.src.vel[1]
    const sz = p0.src.vel[2] + p1.src.vel[2] + p2.src.vel[2] + p3.src.vel[2]
    if (sx !== 0 || sy !== 0 || sz !== 0) continue
    visitedCycle.add(i)
    visitedCycle.add(i1)
    visitedCycle.add(i2)
    visitedCycle.add(i3)
    plaquetteNextVel.set(i, p1.src.vel)
    plaquetteNextVel.set(i1, p2.src.vel)
    plaquetteNextVel.set(i2, p3.src.vel)
    plaquetteNextVel.set(i3, p0.src.vel)
  }

  // Detect head-on edge crossings (A: u -> v and B: v -> u on the same tick) in O(N) via byFrom.
  // There is no lattice site halfway between u and v, so combine symmetrically at BOTH sites (zero priority bias).
  const crossedPairs: Array<[number, number]> = []
  const crossedSet = new Set<number>()
  for (let i = 0; i < proposals.length; i++) {
    if (crossedSet.has(i)) continue
    const a = proposals[i]
    if (a.fromKey === a.toKey) continue
    const j = byFrom.get(a.toKey)
    if (j !== undefined && j > i && !crossedSet.has(j) && proposals[j].toKey === a.fromKey) {
      crossedPairs.push([i, j])
      crossedSet.add(i)
      crossedSet.add(j)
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

  const makeReversedRay = (item: (typeof proposals)[number]) => {
    const inPol = item.src.pol
    const revPol: Vec3T = [(-inPol[0]) as Ternary, (-inPol[1]) as Ternary, (-inPol[2]) as Ternary]
    const revNamed = polToNamedColor(revPol)
    const isFwd = revNamed === 'red' || revNamed === 'green' || revNamed === 'blue'
    const spinSymbols = isFwd ? FWD_SPIN_SYMBOLS : BWD_SPIN_SYMBOLS
    const lastChromatic: Exclude<PointColor, 'gray'> =
      revNamed && revNamed !== 'gray' ? revNamed : item.src.lastChromatic
    return {
      id: item.src.id,
      basePol: revPol,
      outPhase: 0,
      outPol: revPol,
      spinSymbols,
      lastChromatic,
    }
  }

  // Resolve head-on adjacent edge crossings (no site between A and B -> no Higgs forms):
  // Both stay at their two adjacent sites and advance cleanly through their ToE.lean orbits (e.g. ch -> μ -> orthogonal exit).
  for (const [i, j] of crossedPairs) {
    const a = proposals[i]
    const b = proposals[j]
    for (const side of [a, b]) {
      const nextVel = velFromPol(side.nextPol)
      const { evolution: nextEvolution, axis: nextAxis } = axisAndEvolutionFromVel(side.nextPol, side.src.axis)
      const polNamed = polToNamedColor(side.nextPol)
      const nextLastChromatic: Exclude<PointColor, 'gray'> =
        polNamed && polNamed !== 'gray' ? polNamed : side.src.lastChromatic
      const nextSym = side.src.spinSymbols
        ? side.src.spinSymbols[((side.nextPhase % side.src.spinSymbols.length) + side.src.spinSymbols.length) % side.src.spinSymbols.length]
        : side.src.symbol
      next.push({
        ...side.src,
        ix: side.src.ix,
        iy: side.src.iy,
        iz: side.src.iz,
        pol: side.nextPol,
        phase: side.nextPhase,
        vel: nextVel,
        axis: nextAxis,
        evolution: nextEvolution,
        lastChromatic: nextLastChromatic,
        symbol: nextSym,
        name: nextSym && BOSON_NAMES[nextSym] ? BOSON_NAMES[nextSym] : side.src.name,
        trail: side.nextTrail,
      })
    }
  }

  const emitSingle = (only: (typeof proposals)[number]) => {
    const turnedVel = plaquetteNextVel.get(only.idx)
    if (turnedVel) {
      // Direction strictly follows color on every plaquette corner: +x=Red, +y=Green, +z=Blue, -x=Cyan, -y=Magenta, -z=Yellow
      const nextPol: Vec3T = [...turnedVel]
      const { evolution: nextEvolution, axis: nextAxis } = axisAndEvolutionFromVel(turnedVel, only.src.axis)
      const polNamed = polToNamedColor(nextPol)
      const nextLastChromatic: Exclude<PointColor, 'gray'> =
        polNamed && polNamed !== 'gray' ? polNamed : only.src.lastChromatic
      const nextSym = only.src.spinSymbols
        ? only.src.spinSymbols[((only.nextPhase % only.src.spinSymbols.length) + only.src.spinSymbols.length) % only.src.spinSymbols.length]
        : only.src.symbol
      next.push({
        ...only.src,
        ix: only.toIx,
        iy: only.toIy,
        iz: only.toIz,
        pol: nextPol,
        basePol: nextPol,
        phase: only.nextPhase,
        vel: [...turnedVel],
        axis: nextAxis,
        evolution: nextEvolution,
        lastChromatic: nextLastChromatic,
        symbol: nextSym,
        name: nextSym && BOSON_NAMES[nextSym] ? BOSON_NAMES[nextSym] : only.src.name,
        trail: only.nextTrail,
      })
      return
    }
    // Free particle (or 2-particle spinning Fermion boson): vel strictly follows its own color
    const nextVel = velFromPol(only.nextPol)
    const { evolution: nextEvolution, axis: nextAxis } = axisAndEvolutionFromVel(only.nextPol, only.src.axis)
    const polNamed = polToNamedColor(only.nextPol)
    const nextLastChromatic: Exclude<PointColor, 'gray'> =
      polNamed && polNamed !== 'gray' ? polNamed : only.src.lastChromatic
    const nextSym = only.src.spinSymbols
      ? only.src.spinSymbols[((only.nextPhase % only.src.spinSymbols.length) + only.src.spinSymbols.length) % only.src.spinSymbols.length]
      : only.src.symbol
    next.push({
      ...only.src,
      ix: only.toIx,
      iy: only.toIy,
      iz: only.toIz,
      pol: only.nextPol,
      phase: only.nextPhase,
      vel: nextVel,
      axis: nextAxis,
      evolution: nextEvolution,
      lastChromatic: nextLastChromatic,
      symbol: nextSym,
      name: nextSym && BOSON_NAMES[nextSym] ? BOSON_NAMES[nextSym] : only.src.name,
      trail: only.nextTrail,
    })
  }

  // Discrete Higgs-vacuum lattice field resolution:
  // - Empty space is implicitly Gray H; explicit Gray H stays visible at rest and lets active excitations pass through.
  // - Opposite active excitations canceling to [0,0,0] annihilate into visible Gray H vacuum.
  // - Non-opposite active excitations colliding at the same site scatter elastically (exchanging orbits at distinct sites, conserving count).
  for (const bucket of bySite.values()) {
    if (bucket.length === 1) {
      emitSingle(bucket[0])
      continue
    }

    const active = bucket.filter(
      item => !(item.src.basePol[0] === 0 && item.src.basePol[1] === 0 && item.src.basePol[2] === 0),
    )

    if (active.length === 0) {
      emitSingle(bucket[0])
      continue
    }

    if (active.length === 1) {
      // Excitation propagates cleanly onto a Gray H vacuum site (previous site resets to implicit Gray vacuum)
      emitSingle(active[0])
      continue
    }

    // Check 3-way reversible color-singlet merge:
    // - Red + Green + Blue -> White γ ([+1,+1,+1]) for 1 tick -> splits back out into 3 forward rays
    // - Cyan + Magenta + Yellow -> Black Z ([-1,-1,-1]) for 1 tick -> splits back out into 3 backward rays
    if (active.length === 3) {
      const inColors = new Set(active.map(item => polToNamedColor(item.src.pol)))
      const isRgbSinglet = inColors.has('red') && inColors.has('green') && inColors.has('blue')
      const isCmySinglet = inColors.has('cyan') && inColors.has('magenta') && inColors.has('yellow')
      if (isRgbSinglet || isCmySinglet) {
        const first = active[0]
        const singletPol: Vec3T = isRgbSinglet ? [1, 1, 1] : [-1, -1, -1]
        const spinSyms = isRgbSinglet ? FWD_SPIN_SYMBOLS : BWD_SPIN_SYMBOLS
        const singletSplit = active.map(item => {
          const outPhase = (item.src.phase + 2) % 4
          const outPol = polAtPhase(item.src.basePol, 'forward', outPhase)
          const outNamed = polToNamedColor(outPol)
          return {
            id: item.src.id,
            basePol: item.src.basePol,
            outPhase,
            outPol,
            spinSymbols: item.src.spinSymbols ?? spinSyms,
            lastChromatic: (outNamed && outNamed !== 'gray' ? outNamed : item.src.lastChromatic) as Exclude<PointColor, 'gray'>,
          }
        })
        next.push({
          id: first.src.id,
          ix: first.toIx,
          iy: first.toIy,
          iz: first.toIz,
          pol: singletPol,
          basePol: first.src.basePol,
          phase: 1,
          vel: [0, 0, 0],
          axis: first.src.axis,
          evolution: 'static',
          lastChromatic: first.src.lastChromatic,
          spinSymbols: spinSyms,
          symbol: isRgbSinglet ? 'γ' : 'Z',
          name: isRgbSinglet ? 'Photon' : 'Z Boson',
          singletSplit,
          trail: first.nextTrail,
        })
        flashes.push({
          ix: first.toIx,
          iy: first.toIy,
          iz: first.toIz,
          rgb: polToRgb(singletPol),
        })
        continue
      }
    }

    let sumX = 0
    let sumY = 0
    let sumZ = 0
    let combinedPol: Vec3T = [0, 0, 0]
    for (const item of active) {
      sumX += item.src.pol[0]
      sumY += item.src.pol[1]
      sumZ += item.src.pol[2]
      combinedPol = combineVec3(combinedPol, item.nextPol)
    }

    const first = active[0]
    const cancelsToHiggs =
      (sumX === 0 && sumY === 0 && sumZ === 0) ||
      (combinedPol[0] === 0 && combinedPol[1] === 0 && combinedPol[2] === 0)

    if (cancelsToHiggs) {
      // Opposite excitations (2-way, 4-way, or all 6 colors R+G+B+C+M+Y) form a 1-tick Gray H resonance
      // (static middle state between forward and backward) and reverse outward through Counter on the next tick.
      const fields = bosonFieldsForCombinedPol([0, 0, 0], first.src.lastChromatic)
      const reversedRays = active.map(makeReversedRay)
      next.push({
        id: first.src.id,
        ix: first.toIx,
        iy: first.toIy,
        iz: first.toIz,
        pol: [0, 0, 0],
        vel: [0, 0, 0],
        axis: first.src.axis,
        evolution: 'static',
        singletSplit: reversedRays,
        trail: first.nextTrail,
        ...fields,
      })
      flashes.push({
        ix: first.toIx,
        iy: first.toIy,
        iz: first.toIz,
        rgb: polToRgb([0, 0, 0]),
      })
      continue
    }

    // Non-opposite active excitations: reversible elastic scattering (exchange next states at their distinct incoming sites)
    flashes.push({
      ix: first.toIx,
      iy: first.toIy,
      iz: first.toIz,
      rgb: polToRgb(combinedPol),
    })
    for (let k = 0; k < active.length; k++) {
      const receiver = active[k]
      const donor = active[(k + 1) % active.length]
      const nextVel = velFromPol(donor.nextPol)
      const { evolution: nextEvolution, axis: nextAxis } = axisAndEvolutionFromVel(donor.nextPol, donor.src.axis)
      const polNamed = polToNamedColor(donor.nextPol)
      const nextLastChromatic: Exclude<PointColor, 'gray'> =
        polNamed && polNamed !== 'gray' ? polNamed : donor.src.lastChromatic
      const nextSym = donor.src.spinSymbols
        ? donor.src.spinSymbols[((donor.nextPhase % donor.src.spinSymbols.length) + donor.src.spinSymbols.length) % donor.src.spinSymbols.length]
        : donor.src.symbol
      next.push({
        ...receiver.src,
        ix: receiver.src.ix,
        iy: receiver.src.iy,
        iz: receiver.src.iz,
        pol: donor.nextPol,
        basePol: donor.src.basePol,
        phase: donor.nextPhase,
        vel: nextVel,
        axis: nextAxis,
        evolution: nextEvolution,
        lastChromatic: nextLastChromatic,
        spinSymbols: donor.src.spinSymbols,
        symbol: nextSym,
        name: nextSym && BOSON_NAMES[nextSym] ? BOSON_NAMES[nextSym] : donor.src.name,
        bondLabel: undefined,
        trail: receiver.nextTrail,
      })
    }
    const explicitVacuum = bucket.find(
      item => item.src.basePol[0] === 0 && item.src.basePol[1] === 0 && item.src.basePol[2] === 0,
    )
    if (explicitVacuum) {
      emitSingle(explicitVacuum)
    }
  }

  return { next, flashes }
}

export const DEFAULT_CAM = { yaw: -0.58, pitch: 0.34, zoom: 7.2, panX: 0, panY: 0, panZ: 0 }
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

  const drawSplitAxis = (
    pNeg: [number, number, number],
    pZero: [number, number, number],
    pPos: [number, number, number],
    negColor: string,
    posColor: string,
    minCoord: number,
    maxCoord: number,
  ) => {
    const lineW = 1.6 * dpr
    if (minCoord < 0) {
      const a = project3D(cam, pNeg[0], pNeg[1], pNeg[2])
      const b = maxCoord <= 0 ? project3D(cam, pPos[0], pPos[1], pPos[2]) : project3D(cam, pZero[0], pZero[1], pZero[2])
      if (a && b) {
        ctx.beginPath()
        ctx.moveTo(a.x, a.y)
        ctx.lineTo(b.x, b.y)
        ctx.strokeStyle = negColor
        ctx.lineWidth = lineW
        ctx.stroke()
      }
    }
    if (maxCoord > 0) {
      const a = minCoord >= 0 ? project3D(cam, pNeg[0], pNeg[1], pNeg[2]) : project3D(cam, pZero[0], pZero[1], pZero[2])
      const b = project3D(cam, pPos[0], pPos[1], pPos[2])
      if (a && b) {
        ctx.beginPath()
        ctx.moveTo(a.x, a.y)
        ctx.lineTo(b.x, b.y)
        ctx.strokeStyle = posColor
        ctx.lineWidth = lineW
        ctx.stroke()
      }
    }
  }

  for (let dz = -rHoriz; dz <= rHoriz; dz++) {
    const z = (cz + dz) * LATTICE_SPACING
    const isXAxis = cz + dz === 0 && cy === 0
    if (isXAxis) {
      const xMin = cx - rHoriz
      const xMax = cx + rHoriz
      drawSplitAxis(
        [xMin * LATTICE_SPACING, 0, 0],
        [0, 0, 0],
        [xMax * LATTICE_SPACING, 0, 0],
        dark ? 'rgba(31,204,223,0.64)' : 'rgba(8,145,178,0.58)',
        dark ? 'rgba(235,61,61,0.64)' : 'rgba(220,38,38,0.58)',
        xMin,
        xMax,
      )
      continue
    }
    const a = project3D(cam, (cx - rHoriz) * LATTICE_SPACING, cy * LATTICE_SPACING, z)
    const b = project3D(cam, (cx + rHoriz) * LATTICE_SPACING, cy * LATTICE_SPACING, z)
    if (!a || !b) continue
    const fade = 1 - Math.abs(dz) / (rHoriz + 1.4)
    ctx.beginPath()
    ctx.moveTo(a.x, a.y)
    ctx.lineTo(b.x, b.y)
    ctx.strokeStyle = dark ? `rgba(255,255,255,${0.08 * fade})` : `rgba(15,23,42,${0.08 * fade})`
    ctx.lineWidth = 0.9 * dpr
    ctx.stroke()
  }

  for (let dx = -rHoriz; dx <= rHoriz; dx++) {
    const x = (cx + dx) * LATTICE_SPACING
    const isZAxis = cx + dx === 0 && cy === 0
    if (isZAxis) {
      const zMin = cz - rHoriz
      const zMax = cz + rHoriz
      drawSplitAxis(
        [0, 0, zMin * LATTICE_SPACING],
        [0, 0, 0],
        [0, 0, zMax * LATTICE_SPACING],
        dark ? 'rgba(240,199,41,0.64)' : 'rgba(202,138,4,0.58)',
        dark ? 'rgba(51,122,245,0.68)' : 'rgba(37,99,235,0.60)',
        zMin,
        zMax,
      )
      continue
    }
    const a = project3D(cam, x, cy * LATTICE_SPACING, (cz - rHoriz) * LATTICE_SPACING)
    const b = project3D(cam, x, cy * LATTICE_SPACING, (cz + rHoriz) * LATTICE_SPACING)
    if (!a || !b) continue
    const fade = 1 - Math.abs(dx) / (rHoriz + 1.4)
    ctx.beginPath()
    ctx.moveTo(a.x, a.y)
    ctx.lineTo(b.x, b.y)
    ctx.strokeStyle = dark ? `rgba(255,255,255,${0.08 * fade})` : `rgba(15,23,42,${0.08 * fade})`
    ctx.lineWidth = 0.9 * dpr
    ctx.stroke()
  }

  for (let dx = -1; dx <= 1; dx++) {
    for (let dz = -1; dz <= 1; dz++) {
      const isYAxis = cx + dx === 0 && cz + dz === 0
      const span = isYAxis ? 4 : 2
      if (isYAxis) {
        const yMin = cy - span
        const yMax = cy + span
        drawSplitAxis(
          [0, yMin * LATTICE_SPACING, 0],
          [0, 0, 0],
          [0, yMax * LATTICE_SPACING, 0],
          dark ? 'rgba(224,61,189,0.64)' : 'rgba(192,38,211,0.56)',
          dark ? 'rgba(41,199,92,0.64)' : 'rgba(22,163,74,0.58)',
          yMin,
          yMax,
        )
        continue
      }
      const a = project3D(cam, (cx + dx) * LATTICE_SPACING, (cy - span) * LATTICE_SPACING, (cz + dz) * LATTICE_SPACING)
      const b = project3D(cam, (cx + dx) * LATTICE_SPACING, (cy + span) * LATTICE_SPACING, (cz + dz) * LATTICE_SPACING)
      if (!a || !b) continue
      ctx.beginPath()
      ctx.moveTo(a.x, a.y)
      ctx.lineTo(b.x, b.y)
      ctx.strokeStyle = dark ? 'rgba(255,255,255,0.065)' : 'rgba(15,23,42,0.065)'
      ctx.lineWidth = 0.85 * dpr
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
    const lum = (cr + cg + cb) / 3
    const fade = Math.max(0.14, 0.78 - i * 0.08)

    if (prevPt) {
      ctx.beginPath()
      ctx.moveTo(prevPt.x, prevPt.y)
      ctx.lineTo(pt.x, pt.y)
      ctx.strokeStyle = step.dark
        ? (dark ? `rgba(226,232,240,${fade * 0.45})` : `rgba(30,41,59,${fade * 0.6})`)
        : lum > 220 && !dark
          ? `rgba(71,85,105,${fade * 0.55})`
          : rgbStr(cr, cg, cb, fade * 0.58)
      ctx.lineWidth = 2.0 * dpr
      ctx.stroke()
    }
    prevPt = pt

    const r = Math.max(2.8, 5.2 - i * 0.35) * dpr
    ctx.beginPath()
    ctx.arc(pt.x, pt.y, r, 0, Math.PI * 2)
    ctx.fillStyle = rgbStr(cr, cg, cb, fade)
    ctx.fill()
    if (step.dark && dark) {
      ctx.strokeStyle = `rgba(255,255,255,${fade * 0.55})`
      ctx.lineWidth = 1 * dpr
      ctx.stroke()
    } else if (lum > 220 && !dark) {
      ctx.strokeStyle = `rgba(15,23,42,${fade * 0.45})`
      ctx.lineWidth = 1 * dpr
      ctx.stroke()
    }
  }
}

export function currentParticleSymbol(p: LatticeParticle): string | undefined {
  if (p.spinSymbols) {
    return p.spinSymbols[((p.phase % p.spinSymbols.length) + p.spinSymbols.length) % p.spinSymbols.length]
  }
  return p.symbol
}

export const PAIR_COMPOSITE_SYMBOL: Record<string, string> = {
  // Gen 1 (+1): Product
  'g+γ': 'u',
  'γ+W': 'e',
  'W+Z': 'd',
  'Z+g': 'ν',
  // Gen 2 (+2): Conjugate
  'g+W': 'ch',
  'γ+Z': 'μ',
  'W+g': 's',
  'Z+γ': 'νμ',
  // Gen 3 (+3): Counter-Product
  'g+Z': 't',
  'γ+g': 'ττ',
  'W+γ': 'b',
  'Z+W': 'ντ',
  // Offset 0: Diagonal / Same-phase pairs
  'g+g': 'g²',
  'γ+γ': 'γ²',
  'W+W': 'W²',
  'Z+Z': 'Z²',
  // Higgs / Zero-coupled pairs
  'g+H': 'gH',
  'H+g': 'Hg',
  'γ+H': 'γH',
  'H+γ': 'Hγ',
  'W+H': 'WH',
  'H+W': 'HW',
  'Z+H': 'ZH',
  'H+Z': 'HZ',
  // Vacuum / Unit
  'H+H': 'v',
}

const HADRON_PAIR_SYMBOL: Record<string, string> = {
  'u+d': 'p',
  'e+ν': 'β',
  'd+u': 'n',
  'ν+e': 'β⁺',
  'u+u': 'π⁰',
  'e+e': 'Ps',
  'd+d': 'η',
  'ch+ch': 'J/ψ',
  's+s': 'φ',
  'b+b': 'Υ',
  'ch+s': 'Ds',
  's+ch': 'Ds⁻',
  'u+s': 'K',
  'd+ch': 'D',
  'u+b': 'B',
  'ch+b': 'Bc',
  'u+ch': 'D0',
  'd+s': 'K0',
  'd+b': 'B0',
  's+b': 'Bs',
  'v+v': 'Ω',
}

interface CompositeCluster {
  id: string
  members: LatticeParticle[]
  subClusters: CompositeCluster[]
  pol: Vec3T
  vel: Vec3T
  rgb: [number, number, number]
  cx: number
  cy: number
  cz: number
  symbol: string | null
  displayName?: string
}

function computeQPairSymbol(members: LatticeParticle[]): { symbol: string; displayName: string } {
  const ordered = [...members].sort((a, b) => a.id - b.id)
  const s0 = currentParticleSymbol(ordered[0]) ?? '-'
  const s1 = currentParticleSymbol(ordered[1]) ?? '-'
  const sym = `${s0}${s1}`
  return { symbol: sym, displayName: sym === '--' ? 'Neutral' : 'QPair' }
}

function transitionSummary(syms: string[]): { symbol: string; displayName: string } {
  if (syms.every(s => s === '-')) return { symbol: '-', displayName: 'Neutral' }
  if (syms.every(s => s === '↓')) return { symbol: '↓', displayName: 'Falling' }
  if (syms.every(s => s === '↑')) return { symbol: '↑', displayName: 'Rising' }
  return { symbol: '⇅', displayName: 'Switching' }
}

function computeQNibbleSymbol(members: LatticeParticle[]): { symbol: string; displayName: string } {
  const ordered = [...members].sort((a, b) => a.id - b.id)
  const syms = ordered.map(m => currentParticleSymbol(m) ?? '-')
  if (syms.every(s => s === '0' || s === '1')) {
    let val = 0
    for (const s of syms) val = (val << 1) | (s === '1' ? 1 : 0)
    const hex = val.toString(16).toUpperCase()
    return { symbol: hex, displayName: `QNibble 0x${hex}` }
  }
  return transitionSummary(syms)
}

function computeQByteSymbol(members: LatticeParticle[]): { symbol: string; displayName: string } {
  const ordered = [...members].sort((a, b) => a.id - b.id)
  const syms = ordered.map(m => currentParticleSymbol(m) ?? '-')
  if (syms.every(s => s === '0' || s === '1')) {
    let val = 0
    for (const s of syms) val = (val << 1) | (s === '1' ? 1 : 0)
    const hex = val.toString(16).toUpperCase().padStart(2, '0')
    if (val >= 0x21 && val <= 0x7e) {
      const ch = String.fromCharCode(val)
      return { symbol: ch, displayName: `QByte 0x${hex}` }
    }
    return { symbol: hex, displayName: `QByte 0x${hex}` }
  }
  return transitionSummary(syms)
}

function decodeArm64Word(word: number): string {
  const u = word >>> 0
  if (u === 0xd4001001) return 'svc #0x80'
  if (u === 0xd65f03c0) return 'ret'
  if (((u & 0xffe00000) >>> 0) === 0xd2800000) {
    const rd = u & 0x1f
    const imm = (u >>> 5) & 0xffff
    return `mov x${rd}, #${imm}`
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

function computeInstructionSymbol(members: LatticeParticle[]): { symbol: string; displayName: string } {
  const ordered = [...members].sort((a, b) => a.id - b.id)
  const syms = ordered.map(m => currentParticleSymbol(m) ?? '-')
  if (syms.every(s => s === '0' || s === '1')) {
    const bytes: number[] = []
    for (let b = 0; b < 4; b++) {
      let val = 0
      for (let i = 0; i < 8; i++) val = (val << 1) | (syms[b * 8 + i] === '1' ? 1 : 0)
      bytes.push(val)
    }
    const word = (bytes[0] | (bytes[1] << 8) | (bytes[2] << 16) | (bytes[3] << 24)) >>> 0
    const hex8 = word.toString(16).toUpperCase().padStart(8, '0')
    return { symbol: decodeArm64Word(word), displayName: `ARM64 0x${hex8}` }
  }
  return transitionSummary(syms)
}

function makePairCluster(a: LatticeParticle, b: LatticeParticle): CompositeCluster {
  const isCompute = a.computeKind === 'qubit' && b.computeKind === 'qubit'
  const members = [a, b].sort((p, q) => p.id - q.id)
  const [m0, m1] = members
  const pol = combineVec3(m0.pol, m1.pol)
  const vel = combineVec3(m0.vel, m1.vel)
  const rgb0 = polToRgb(m0.pol)
  const rgb1 = polToRgb(m1.pol)
  const rgb: [number, number, number] = [(rgb0[0] + rgb1[0]) / 2, (rgb0[1] + rgb1[1]) / 2, (rgb0[2] + rgb1[2]) / 2]
  let symbol: string | null = null
  let displayName: string | undefined
  if (isCompute) {
    const res = computeQPairSymbol(members)
    symbol = res.symbol
    displayName = res.displayName
  } else {
    const sa = currentParticleSymbol(m0)
    const sb = currentParticleSymbol(m1)
    const liveSym = sa && sb ? (PAIR_COMPOSITE_SYMBOL[`${sa}+${sb}`] ?? null) : null
    if (liveSym) {
      symbol = liveSym
    } else {
      const owner = m0.bondLabel?.partnerId === m1.id ? m0 : m1.bondLabel?.partnerId === m0.id ? m1 : null
      if (owner?.bondLabel && owner.bondLabel.symbols.length > 0 && !(sa && sb)) {
        const syms = owner.bondLabel.symbols
        symbol = syms[((owner.phase % syms.length) + syms.length) % syms.length]
      }
    }
  }
  return {
    id: members.map(m => m.id).sort((p, q) => p - q).join('-'),
    members,
    subClusters: [],
    pol,
    vel,
    rgb,
    cx: ((m0.ix + m1.ix) * LATTICE_SPACING) / 2,
    cy: ((m0.iy + m1.iy) * LATTICE_SPACING) / 2,
    cz: ((m0.iz + m1.iz) * LATTICE_SPACING) / 2,
    symbol,
    displayName,
  }
}

/** Find all connected groups of nearest-neighbor particles (|Δx|+|Δy|+|Δz| == 1) forming emergent composites. */
const CLUSTER_CACHE = new WeakMap<
  LatticeParticle[],
  { clusters: CompositeCluster[]; memberIds: Set<number> }
>()

const ORTHO_DIRS: ReadonlyArray<[number, number, number]> = [
  [1, 0, 0],
  [-1, 0, 0],
  [0, 1, 0],
  [0, -1, 0],
  [0, 0, 1],
  [0, 0, -1],
]

function findCompositeClusters(particles: LatticeParticle[]): {
  clusters: CompositeCluster[]
  memberIds: Set<number>
} {
  const cached = CLUSTER_CACHE.get(particles)
  if (cached) return cached

  const siteMap = new Map<string, LatticeParticle[]>()
  for (let i = 0; i < particles.length; i++) {
    const p = particles[i]
    const key = `${p.ix},${p.iy},${p.iz}`
    const bucket = siteMap.get(key)
    if (bucket) bucket.push(p)
    else siteMap.set(key, [p])
  }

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
      for (let dIdx = 0; dIdx < ORTHO_DIRS.length; dIdx++) {
        const [dx, dy, dz] = ORTHO_DIRS[dIdx]
        const nbs = siteMap.get(`${cur.ix + dx},${cur.iy + dy},${cur.iz + dz}`)
        if (!nbs) continue
        for (let k = 0; k < nbs.length; k++) {
          const other = nbs[k]
          if (!visited.has(other.id)) {
            visited.add(other.id)
            queue.push(other)
          }
        }
      }
    }

    if (comp.length < 2) continue

    for (const m of comp) memberIds.add(m.id)

    if (comp.length === 2) {
      clusters.push(makePairCluster(comp[0], comp[1]))
      continue
    }

    let pol: Vec3T = [0, 0, 0]
    let vel: Vec3T = [0, 0, 0]
    let sx = 0
    let sy = 0
    let sz = 0
    let mr = 0
    let mg = 0
    let mb = 0
    for (const m of comp) {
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

    comp.sort((a, b) => a.iy - b.iy || a.iz - b.iz || a.ix - b.ix || a.id - b.id)

    // Extract bonded 2-particle Fermion sub-clusters inside this component
    const pairClusters: CompositeCluster[] = []
    const usedPairIds = new Set<number>()
    const byId = new Map(comp.map(m => [m.id, m]))
    for (const m of comp) {
      if (usedPairIds.has(m.id) || !m.bondLabel) continue
      const partner = byId.get(m.bondLabel.partnerId)
      if (!partner || usedPairIds.has(partner.id)) continue
      const d = Math.abs(partner.ix - m.ix) + Math.abs(partner.iy - m.iy) + Math.abs(partner.iz - m.iz)
      if (d === 1) {
        usedPairIds.add(m.id)
        usedPairIds.add(partner.id)
        pairClusters.push(makePairCluster(m, partner))
      }
    }
    const isComputeComp = comp.every(m => m.computeKind === 'qubit')
    if (isComputeComp) {
      pairClusters.sort((a, b) => (a.members[0]?.id ?? 0) - (b.members[0]?.id ?? 0))
    } else {
      pairClusters.sort((a, b) => a.cy - b.cy || a.cz - b.cz || a.cx - b.cx)
    }

    // Check if this larger cluster (e.g. 8-particle 2×2×2 Element) contains 4-particle Hadron sub-clusters
    const compIdSet = new Set(comp.map(m => m.id))
    const hadronSubClusters: CompositeCluster[] = []
    if (comp.length >= 6) {
      const usedHadronIds = new Set<number>()
      for (const m of comp) {
        if (!m.hadronLabel || m.hadronLabel.memberIds.length >= comp.length) continue
        const hIds = m.hadronLabel.memberIds
        if (!hIds.every(id => compIdSet.has(id) && !usedHadronIds.has(id))) continue
        const hMembers = hIds.map(id => byId.get(id)!).sort((a, b) => a.iy - b.iy || a.iz - b.iz || a.ix - b.ix || a.id - b.id)
        for (const hm of hMembers) usedHadronIds.add(hm.id)
        const hIdSet = new Set(hIds)
        const hPairs = pairClusters.filter(pc => pc.members.every(pm => hIdSet.has(pm.id)))
        let hPol: Vec3T = [0, 0, 0]
        let hVel: Vec3T = [0, 0, 0]
        let hx = 0
        let hy = 0
        let hz = 0
        let hr = 0
        let hg = 0
        let hb = 0
        for (const hm of hMembers) {
          hPol = combineVec3(hPol, hm.pol)
          hVel = combineVec3(hVel, hm.vel)
          hx += hm.ix * LATTICE_SPACING
          hy += hm.iy * LATTICE_SPACING
          hz += hm.iz * LATTICE_SPACING
          const hRgb = polToRgb(hm.pol)
          hr += hRgb[0]
          hg += hRgb[1]
          hb += hRgb[2]
        }
        const hIsCompute = hMembers.every(hm => hm.computeKind === 'qubit')
        let hSymbol: string | null = null
        let hDisplayName: string | undefined
        if (hIsCompute && hMembers.length === 4) {
          const res = computeQNibbleSymbol(hMembers)
          hSymbol = res.symbol
          hDisplayName = res.displayName
        } else if (m.hadronLabel.symbols.length > 0) {
          const syms = m.hadronLabel.symbols
          hSymbol = syms[((m.phase % syms.length) + syms.length) % syms.length]
        }
        hadronSubClusters.push({
          id: hMembers.map(hm => hm.id).sort((a, b) => a - b).join('-'),
          members: hMembers,
          subClusters: hPairs,
          pol: hPol,
          vel: hVel,
          rgb: [hr / hMembers.length, hg / hMembers.length, hb / hMembers.length],
          cx: hx / hMembers.length,
          cy: hy / hMembers.length,
          cz: hz / hMembers.length,
          symbol: hSymbol,
          displayName: hDisplayName,
        })
      }
      if (isComputeComp) {
        hadronSubClusters.sort((a, b) => (a.members[0]?.id ?? 0) - (b.members[0]?.id ?? 0))
      } else {
        hadronSubClusters.sort((a, b) => a.cx - b.cx || a.cy - b.cy || a.cz - b.cz)
      }
    }

    // Check if this larger cluster (e.g. 32-particle Instruction) contains 8-particle QByte sub-clusters
    const byteSubClusters: CompositeCluster[] = []
    if (comp.length >= 16) {
      const usedByteIds = new Set<number>()
      for (const m of comp) {
        if (!m.elementLabel || m.elementLabel.memberIds.length >= comp.length) continue
        const bIds = m.elementLabel.memberIds
        if (!bIds.every(id => compIdSet.has(id) && !usedByteIds.has(id))) continue
        const bMembers = bIds.map(id => byId.get(id)!).sort((a, b) => a.id - b.id)
        for (const bm of bMembers) usedByteIds.add(bm.id)
        const bIdSet = new Set(bIds)
        const bNibbles = hadronSubClusters.filter(hc => hc.members.every(hm => bIdSet.has(hm.id)))
        let bPol: Vec3T = [0, 0, 0]
        let bVel: Vec3T = [0, 0, 0]
        let bx = 0
        let by = 0
        let bz = 0
        let br = 0
        let bg = 0
        let bb = 0
        for (const bm of bMembers) {
          bPol = combineVec3(bPol, bm.pol)
          bVel = combineVec3(bVel, bm.vel)
          bx += bm.ix * LATTICE_SPACING
          by += bm.iy * LATTICE_SPACING
          bz += bm.iz * LATTICE_SPACING
          const bRgb = polToRgb(bm.pol)
          br += bRgb[0]
          bg += bRgb[1]
          bb += bRgb[2]
        }
        const bIsCompute = bMembers.every(bm => bm.computeKind === 'qubit')
        let bSymbol: string | null = null
        let bDisplayName: string | undefined
        if (bIsCompute && bMembers.length === 8) {
          const res = computeQByteSymbol(bMembers)
          bSymbol = res.symbol
          bDisplayName = res.displayName
        }
        byteSubClusters.push({
          id: bMembers.map(bm => bm.id).sort((a, b) => a - b).join('-'),
          members: bMembers,
          subClusters: bNibbles,
          pol: bPol,
          vel: bVel,
          rgb: [br / bMembers.length, bg / bMembers.length, bb / bMembers.length],
          cx: bx / bMembers.length,
          cy: by / bMembers.length,
          cz: bz / bMembers.length,
          symbol: bSymbol,
          displayName: bDisplayName,
        })
      }
      byteSubClusters.sort((a, b) => (a.members[0]?.id ?? 0) - (b.members[0]?.id ?? 0))
    }

    const subClusters =
      byteSubClusters.length >= 2
        ? byteSubClusters
        : hadronSubClusters.length >= 2
          ? hadronSubClusters
          : pairClusters

    let symbol: string | null = null
    let displayName: string | undefined
    const eOwner = comp.find(
      m =>
        m.elementLabel &&
        m.elementLabel.memberIds.length === comp.length &&
        m.elementLabel.memberIds.every(id => compIdSet.has(id)),
    )
    const hOwner = comp.find(
      m =>
        m.hadronLabel &&
        m.hadronLabel.memberIds.length === comp.length &&
        m.hadronLabel.memberIds.every(id => compIdSet.has(id)),
    )
    if (isComputeComp && comp.length === 32) {
      const res = computeInstructionSymbol(comp)
      symbol = res.symbol
      displayName = res.displayName
    } else if (isComputeComp && comp.length === 8) {
      const res = computeQByteSymbol(comp)
      symbol = res.symbol
      displayName = res.displayName
    } else if (isComputeComp && comp.length === 4) {
      const res = computeQNibbleSymbol(comp)
      symbol = res.symbol
      displayName = res.displayName
    } else if (eOwner?.elementLabel && eOwner.elementLabel.symbols.length > 0) {
      const syms = eOwner.elementLabel.symbols
      symbol = syms[((eOwner.phase % syms.length) + syms.length) % syms.length]
    } else if (hOwner?.hadronLabel && hOwner.hadronLabel.symbols.length > 0) {
      const syms = hOwner.hadronLabel.symbols
      symbol = syms[((hOwner.phase % syms.length) + syms.length) % syms.length]
    } else if (subClusters.length === 2 && subClusters[0].symbol && subClusters[1].symbol) {
      symbol = HADRON_PAIR_SYMBOL[`${subClusters[0].symbol}+${subClusters[1].symbol}`] ?? null
    }

    clusters.push({
      id: comp.map(m => m.id).sort((a, b) => a - b).join('-'),
      members: comp,
      subClusters,
      pol,
      vel,
      rgb: mixedRgb,
      cx: sx / comp.length,
      cy: sy / comp.length,
      cz: sz / comp.length,
      symbol,
      displayName,
    })
  }

  const result = { clusters, memberIds }
  CLUSTER_CACHE.set(particles, result)
  return result
}

/** 2D convex hull in screen space (+y down) ordered clockwise so outward normals sweep with anticlockwise=false. */
function convexHull2D(pts: ReadonlyArray<{ x: number; y: number }>): Array<{ x: number; y: number }> {
  const sorted = [...pts].sort((a, b) => a.x - b.x || a.y - b.y)
  const unique: Array<{ x: number; y: number }> = []
  for (const p of sorted) {
    const last = unique[unique.length - 1]
    if (!last || Math.hypot(p.x - last.x, p.y - last.y) > 0.5) unique.push(p)
  }
  if (unique.length <= 2) return unique
  const cross = (o: { x: number; y: number }, a: { x: number; y: number }, b: { x: number; y: number }) =>
    (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)
  const lower: Array<{ x: number; y: number }> = []
  for (const p of unique) {
    while (lower.length >= 2 && cross(lower[lower.length - 2], lower[lower.length - 1], p) <= 0) lower.pop()
    lower.push(p)
  }
  const upper: Array<{ x: number; y: number }> = []
  for (let i = unique.length - 1; i >= 0; i--) {
    const p = unique[i]
    while (upper.length >= 2 && cross(upper[upper.length - 2], upper[upper.length - 1], p) <= 0) upper.pop()
    upper.push(p)
  }
  lower.pop()
  upper.pop()
  return lower.concat(upper)
}

/** Draw the exact rounded Minkowski-offset cushion around a set of 2D projected member points. */
function drawRoundedHullPath(
  ctx: CanvasRenderingContext2D,
  pts: ReadonlyArray<{ x: number; y: number }>,
  radius: number,
) {
  const hull = convexHull2D(pts)
  if (hull.length === 0) return
  if (hull.length === 1) {
    ctx.beginPath()
    ctx.arc(hull[0].x, hull[0].y, radius, 0, Math.PI * 2)
    return
  }
  if (hull.length === 2) {
    drawCapsulePath(ctx, hull[0].x, hull[0].y, hull[1].x, hull[1].y, radius)
    return
  }
  const n = hull.length
  const outAngles: number[] = []
  for (let i = 0; i < n; i++) {
    const a = hull[i]
    const b = hull[(i + 1) % n]
    // Clockwise hull in +y-down screen space: outward normal of edge (dx, dy) is (dy, -dx)
    outAngles.push(Math.atan2(-(b.x - a.x), b.y - a.y))
  }
  ctx.beginPath()
  for (let i = 0; i < n; i++) {
    const v = hull[i]
    const prevAng = outAngles[(i - 1 + n) % n]
    const nextAng = outAngles[i]
    ctx.arc(v.x, v.y, radius, prevAng, nextAng, false)
  }
  ctx.closePath()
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
  const memberSymbols =
    cl.subClusters.length >= 2
      ? cl.subClusters.map(sc => sc.symbol ?? '•')
      : cl.members.map(m => currentParticleSymbol(m) ?? '•')
  return {
    id: cl.id,
    memberIds: cl.members.map(m => m.id),
    memberSymbols,
    symbol: cl.symbol,
    displayName: cl.displayName,
    pol: cl.pol,
    vel: cl.vel,
    evolution,
    axis,
    rank: cl.members.length,
  }
}

/**
 * Draw a sleek unified pill/capsule (2-particle Fermion) or rounded 3D cushion (4-particle Hadron)
 * that smoothly opens up into its constituents as the user zooms in (split -> 1).
 */
function drawCompositePill(
  ctx: CanvasRenderingContext2D,
  cam: ReturnType<typeof buildCameraBasis>,
  cluster: CompositeCluster,
  split: number,
  selected: boolean,
  dark: boolean,
  dpr: number,
  opacityMul = 1,
  activeExec = false,
  domainLens: DomainLens = 'physics',
) {
  const pillAlpha = (1 - split) * opacityMul
  const centerProj = project3D(cam, cluster.cx, cluster.cy, cluster.cz)
  if (!centerProj) return

  const memberProjs = cluster.members
    .map(m => project3D(cam, m.ix * LATTICE_SPACING, m.iy * LATTICE_SPACING, m.iz * LATTICE_SPACING))
    .filter((p): p is NonNullable<typeof p> => p !== null)
  if (memberProjs.length < 2) return

  const [cr, cg, cb] = cluster.rgb
  const avgScale = memberProjs.reduce((acc, p) => acc + p.scale, 0) / memberProjs.length
  const baseR = Math.max(3.6 * dpr, POINT_RADIUS * avgScale)
  const pillR = baseR * (cluster.members.length >= 6 ? 1.28 : cluster.members.length >= 3 ? 1.24 : 1.18)

  // When zoomed past this LOD level, draw only a subtle hairline bond linking the direct constituents
  if (1 - split <= 0.04) {
    if (opacityMul <= 0.04) return
    ctx.save()
    ctx.globalAlpha = opacityMul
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
    } else if (cluster.subClusters.length === 2) {
      const sa = cluster.subClusters[0]
      const sb = cluster.subClusters[1]
      const pa = project3D(cam, sa.cx, sa.cy, sa.cz)
      const pb = project3D(cam, sb.cx, sb.cy, sb.cz)
      if (pa && pb) {
        const lineGrad = ctx.createLinearGradient(pa.x, pa.y, pb.x, pb.y)
        lineGrad.addColorStop(0, rgbStr(sa.rgb[0], sa.rgb[1], sa.rgb[2], dark ? 0.34 : 0.26))
        lineGrad.addColorStop(1, rgbStr(sb.rgb[0], sb.rgb[1], sb.rgb[2], dark ? 0.34 : 0.26))
        ctx.beginPath()
        ctx.moveTo(pa.x, pa.y)
        ctx.lineTo(pb.x, pb.y)
        ctx.strokeStyle = lineGrad
        ctx.lineWidth = 1.6 * dpr
        ctx.stroke()
      }
    }
    ctx.restore()
    return
  }

  if (pillAlpha <= 0.03) return

  ctx.save()
  ctx.globalAlpha = pillAlpha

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
    // 3+ member unified rounded 3D cushion (e.g. 2×2 Hadron blending u -> mixed -> d)
    const gradA =
      cluster.subClusters.length >= 2
        ? {
            pt: project3D(cam, cluster.subClusters[0].cx, cluster.subClusters[0].cy, cluster.subClusters[0].cz) ?? memberProjs[0],
            rgb: cluster.subClusters[0].rgb,
          }
        : { pt: memberProjs[0], rgb: polToRgb(cluster.members[0].pol) }
    const lastSub = cluster.subClusters[cluster.subClusters.length - 1]
    const gradB =
      cluster.subClusters.length >= 2 && lastSub
        ? {
            pt: project3D(cam, lastSub.cx, lastSub.cy, lastSub.cz) ?? memberProjs[memberProjs.length - 1],
            rgb: lastSub.rgb,
          }
        : { pt: memberProjs[memberProjs.length - 1], rgb: polToRgb(cluster.members[cluster.members.length - 1].pol) }

    // Soft ambient outer glow around the cushion
    drawRoundedHullPath(ctx, memberProjs, pillR * (activeExec ? 1.72 : 1.44))
    const glowGrad = ctx.createLinearGradient(gradA.pt.x, gradA.pt.y, gradB.pt.x, gradB.pt.y)
    if (activeExec) {
      glowGrad.addColorStop(0, 'rgba(52,211,153,0.42)')
      glowGrad.addColorStop(0.5, 'rgba(110,231,183,0.52)')
      glowGrad.addColorStop(1, 'rgba(52,211,153,0.42)')
    } else {
      glowGrad.addColorStop(0, rgbStr(gradA.rgb[0], gradA.rgb[1], gradA.rgb[2], dark ? 0.16 : 0.10))
      glowGrad.addColorStop(0.5, rgbStr(cr, cg, cb, dark ? 0.22 : 0.13))
      glowGrad.addColorStop(1, rgbStr(gradB.rgb[0], gradB.rgb[1], gradB.rgb[2], dark ? 0.16 : 0.10))
    }
    ctx.fillStyle = glowGrad
    ctx.fill()

    // Solid blended body transitioning from sub-cluster A -> mixed center -> sub-cluster B
    drawRoundedHullPath(ctx, memberProjs, pillR)
    const bodyGrad = ctx.createLinearGradient(gradA.pt.x, gradA.pt.y, gradB.pt.x, gradB.pt.y)
    bodyGrad.addColorStop(0, rgbStr(gradA.rgb[0], gradA.rgb[1], gradA.rgb[2], 0.96))
    bodyGrad.addColorStop(0.5, rgbStr(cr, cg, cb, 0.98))
    bodyGrad.addColorStop(1, rgbStr(gradB.rgb[0], gradB.rgb[1], gradB.rgb[2], 0.96))
    ctx.fillStyle = bodyGrad
    ctx.fill()

    // 3D glossy top-left sheen across the cushion
    let maxExtent = pillR
    for (const pt of memberProjs) {
      maxExtent = Math.max(maxExtent, Math.hypot(pt.x - centerProj.x, pt.y - centerProj.y) + pillR)
    }
    const sheenGrad = ctx.createLinearGradient(
      centerProj.x - maxExtent * 0.65,
      centerProj.y - maxExtent * 0.75,
      centerProj.x + maxExtent * 0.65,
      centerProj.y + maxExtent * 0.75,
    )
    sheenGrad.addColorStop(0, 'rgba(255,255,255,0.36)')
    sheenGrad.addColorStop(0.45, 'rgba(255,255,255,0.04)')
    sheenGrad.addColorStop(1, 'rgba(0,0,0,0.40)')
    ctx.fillStyle = sheenGrad
    ctx.fill()

    // Crisp rim outline
    ctx.strokeStyle = activeExec
      ? 'rgba(110,231,183,0.98)'
      : selected
        ? (dark ? 'rgba(255,255,255,0.88)' : 'rgba(15,23,42,0.78)')
        : (dark ? 'rgba(255,255,255,0.24)' : 'rgba(15,23,42,0.18)')
    ctx.lineWidth = (activeExec ? 2.8 : selected ? 2.2 : 1.2) * dpr
    ctx.stroke()
  }

  // Singular composite symbol centered cleanly inside the pill/cushion/bar
  if (cluster.symbol && (cluster.members.length >= 6 || pillR >= 8 * dpr)) {
    const shownSym = translateSymbol(cluster.symbol, domainLens)
    const lum = 0.299 * cr + 0.587 * cg + 0.114 * cb
    const symLen = shownSym.length
    let fontSize: number
    if (cluster.members.length >= 16) {
      let minX = Infinity
      let maxX = -Infinity
      for (const pt of memberProjs) {
        if (pt.x < minX) minX = pt.x
        if (pt.x > maxX) maxX = pt.x
      }
      const barSpan = Math.max(pillR * 2, maxX - minX + pillR * 1.4)
      const isComputeCluster = cluster.members.every(m => m.computeKind === 'qubit')
      fontSize = Math.max(
        10.5 * dpr,
        Math.min(isComputeCluster ? pillR * 0.96 : 24 * dpr, (barSpan * 0.78) / Math.max(symLen * 0.56, 1)),
      )
      ctx.font = isComputeCluster
        ? `700 ${fontSize}px ui-monospace, SFMono-Regular, Menlo, monospace`
        : `700 ${fontSize}px STIXGeneral, ui-sans-serif, -apple-system, sans-serif`
    } else {
      const scaleFactor =
        cluster.members.length >= 6
          ? (symLen >= 3 ? 0.84 : symLen === 2 ? 1.05 : 1.28)
          : cluster.members.length >= 3
            ? (symLen >= 3 ? 0.72 : symLen === 2 ? 0.88 : 1.08)
            : (symLen >= 3 ? 0.72 : symLen === 2 ? 0.82 : 0.92)
      fontSize = Math.max(9.5 * dpr, pillR * scaleFactor)
      ctx.font = `700 ${fontSize}px STIXGeneral, ui-sans-serif, -apple-system, sans-serif`
    }
    ctx.textAlign = 'center'
    ctx.textBaseline = 'middle'
    ctx.fillStyle = lum > 165 ? 'rgba(15,23,42,0.94)' : 'rgba(255,255,255,0.98)'
    if (lum <= 165) {
      ctx.shadowColor = 'rgba(0,0,0,0.45)'
      ctx.shadowBlur = 2.5 * dpr
    }
    ctx.fillText(shownSym, centerProj.x, centerProj.y + 0.5 * dpr)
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
    ctx.strokeStyle = 'rgba(255,255,255,0.34)'
    ctx.lineWidth = 1.2 * dpr
    ctx.stroke()
  } else if (lum > 220 && !dark) {
    ctx.beginPath()
    ctx.arc(x, y, r + 1.2 * dpr, 0, Math.PI * 2)
    ctx.strokeStyle = 'rgba(15,23,42,0.26)'
    ctx.lineWidth = 1.2 * dpr
    ctx.stroke()
  }

  if (!isGray && lum > 55) {
    const glow = ctx.createRadialGradient(x, y, r * 0.4, x, y, r * 1.7)
    glow.addColorStop(0, lum > 220 ? (dark ? 'rgba(255,255,255,0.34)' : 'rgba(148,163,184,0.22)') : rgbStr(cr, cg, cb, dark ? 0.24 : 0.14))
    glow.addColorStop(1, lum > 220 ? 'rgba(255,255,255,0)' : rgbStr(cr, cg, cb, 0))
    ctx.beginPath()
    ctx.arc(x, y, r * 1.7, 0, Math.PI * 2)
    ctx.fillStyle = glow
    ctx.fill()
  }

  const grad = ctx.createRadialGradient(x - r * 0.32, y - r * 0.34, r * 0.06, x, y, r)
  if (lum < 55) {
    grad.addColorStop(0, '#464c5e')
    grad.addColorStop(0.28, '#161820')
    grad.addColorStop(1, '#050608')
  } else if (lum > 220) {
    // Pure luminous White (Photon γ) — stays bright white all the way to the rim, never dark gray!
    grad.addColorStop(0, '#ffffff')
    grad.addColorStop(0.58, '#ffffff')
    grad.addColorStop(0.88, '#eef2f6')
    grad.addColorStop(1, '#cbd5e1')
  } else if (isGray) {
    // Distinct matte neutral Gray (Higgs H)
    grad.addColorStop(0, '#c0c6d0')
    grad.addColorStop(0.32, '#8b919d')
    grad.addColorStop(0.84, '#626874')
    grad.addColorStop(1, '#464b56')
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

export function PointSandbox({
  particles,
  flashes,
  selectedId,
  selectedClusterId,
  activeClusterId,
  domainLens = 'physics',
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
  onCameraAngles,
}: {
  particles: LatticeParticle[]
  flashes: Array<{ ix: number; iy: number; iz: number; rgb: [number, number, number] }>
  selectedId: number | null
  selectedClusterId: string | null
  activeClusterId?: string | null
  domainLens?: DomainLens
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
  onCameraAngles?: (yaw: number, pitch: number) => void
}) {
  const canvasRef = useRef<HTMLCanvasElement | null>(null)
  const particlesRef = useRef(particles)
  const flashesRef = useRef(flashes)
  const selectedRef = useRef(selectedId)
  const domainLensRef = useRef<DomainLens>(domainLens)
  domainLensRef.current = domainLens
  const selectedClusterRef = useRef(selectedClusterId)
  const activeClusterRef = useRef(activeClusterId ?? null)
  const rateRef = useRef(playbackRate)
  const onAdvanceRef = useRef(onAdvanceTick)
  const onClickParticleRef = useRef(onClickParticle)
  const onClickCompositeRef = useRef(onClickComposite)
  const onClickEmptyRef = useRef(onClickEmptySite)
  const onClearRef = useRef(onClearSelection)
  const onAnchorRef = useRef(onUpdateAnchor)
  const onDragRef = useRef(onDragState)
  const onCamAnglesRef = useRef(onCameraAngles)
  particlesRef.current = particles
  flashesRef.current = flashes
  selectedRef.current = selectedId
  selectedClusterRef.current = selectedClusterId
  activeClusterRef.current = activeClusterId ?? null
  rateRef.current = playbackRate
  onAdvanceRef.current = onAdvanceTick
  onClickParticleRef.current = onClickParticle
  onClickCompositeRef.current = onClickComposite
  onClickEmptyRef.current = onClickEmptySite
  onClearRef.current = onClearSelection
  onAnchorRef.current = onUpdateAnchor
  onDragRef.current = onDragState
  onCamAnglesRef.current = onCameraAngles

  const camRef = useRef({ ...DEFAULT_CAM, zoom: initialZoom })
  const initialZoomRef = useRef(initialZoom)
  initialZoomRef.current = initialZoom
  const accumRef = useRef(0)
  const hoverKeyRef = useRef<string | null>(null)

  useEffect(() => {
    camRef.current = { ...DEFAULT_CAM, zoom: initialZoom }
    onCamAnglesRef.current?.(DEFAULT_CAM.yaw, DEFAULT_CAM.pitch)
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

    const findClusterById = (list: CompositeCluster[], id: string): CompositeCluster | null => {
      for (const cl of list) {
        if (cl.id === id) return cl
        const nested = findClusterById(cl.subClusters, id)
        if (nested) return nested
      }
      return null
    }

    const syncSelectedAnchor = () => {
      const clId = selectedClusterRef.current
      if (clId) {
        const { clusters } = findCompositeClusters(particlesRef.current)
        const cl = findClusterById(clusters, clId)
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
      const zoom = camRef.current.zoom
      const pairSplit = Math.max(0, Math.min(1, (7.4 - zoom) / 2.2))
      const hadronSplit = Math.max(0, Math.min(1, (7.8 - zoom) / 1.4))
      const subPairSplit = Math.max(0, Math.min(1, (5.4 - zoom) / 1.4))
      const elemSplit = Math.max(0, Math.min(1, (8.2 - zoom) / 1.2))
      const elemHadronSplit = Math.max(0, Math.min(1, (6.0 - zoom) / 1.0))
      const elemFermionSplit = Math.max(0, Math.min(1, (4.2 - zoom) / 0.9))
      const wordSplit = Math.max(0, Math.min(1, (11.2 - zoom) / 1.4))
      const wordByteSplit = Math.max(0, Math.min(1, (8.2 - zoom) / 1.2))
      const wordNibbleSplit = Math.max(0, Math.min(1, (5.6 - zoom) / 1.0))
      const wordPairSplit = Math.max(0, Math.min(1, (3.4 - zoom) / 0.9))
      const { clusters } = findCompositeClusters(particlesRef.current)

      const activeComposites: CompositeCluster[] = []
      const hiddenMemberIds = new Set<number>()
      for (const cl of clusters) {
        const isWord =
          cl.subClusters.length >= 2 &&
          cl.subClusters[0].subClusters.length >= 2 &&
          cl.subClusters[0].subClusters[0].subClusters.length >= 2
        const isElement = !isWord && cl.subClusters.length >= 2 && cl.subClusters[0].subClusters.length >= 2
        if (isWord) {
          if (wordSplit < 0.5) {
            activeComposites.push(cl)
            for (const m of cl.members) hiddenMemberIds.add(m.id)
          } else if (wordByteSplit < 0.5) {
            for (const b of cl.subClusters) {
              activeComposites.push(b)
              for (const m of b.members) hiddenMemberIds.add(m.id)
            }
          } else if (wordNibbleSplit < 0.5) {
            for (const b of cl.subClusters) {
              for (const n of b.subClusters) {
                activeComposites.push(n)
                for (const m of n.members) hiddenMemberIds.add(m.id)
              }
            }
          } else if (wordPairSplit < 0.5) {
            for (const b of cl.subClusters) {
              for (const n of b.subClusters) {
                for (const p of n.subClusters) {
                  activeComposites.push(p)
                  for (const m of p.members) hiddenMemberIds.add(m.id)
                }
              }
            }
          }
        } else if (isElement) {
          if (elemSplit < 0.5) {
            activeComposites.push(cl)
            for (const m of cl.members) hiddenMemberIds.add(m.id)
          } else if (elemHadronSplit < 0.5) {
            for (const h of cl.subClusters) {
              activeComposites.push(h)
              for (const m of h.members) hiddenMemberIds.add(m.id)
            }
          } else if (elemFermionSplit < 0.5) {
            for (const h of cl.subClusters) {
              for (const f of h.subClusters) {
                activeComposites.push(f)
                for (const m of f.members) hiddenMemberIds.add(m.id)
              }
            }
          }
        } else if (cl.subClusters.length >= 2) {
          if (hadronSplit < 0.5) {
            activeComposites.push(cl)
            for (const m of cl.members) hiddenMemberIds.add(m.id)
          } else if (subPairSplit < 0.5) {
            for (const sub of cl.subClusters) {
              activeComposites.push(sub)
              for (const m of sub.members) hiddenMemberIds.add(m.id)
            }
          }
        } else if (pairSplit < 0.5) {
          activeComposites.push(cl)
          for (const m of cl.members) hiddenMemberIds.add(m.id)
        }
      }

      // 1. Check active composite pills/cushions at the current zoom LOD
      if (activeComposites.length > 0) {
        let bestC: { cl: CompositeCluster; score: number } | null = null
        for (const cl of activeComposites) {
          const pts = cl.members
            .map(m => project3D(cam, m.ix * LATTICE_SPACING, m.iy * LATTICE_SPACING, m.iz * LATTICE_SPACING))
            .filter((p): p is NonNullable<typeof p> => p !== null)
          if (pts.length === 0) continue
          const centerPt = project3D(cam, cl.cx, cl.cy, cl.cz)
          if (!centerPt) continue
          const hitR = Math.max(24 * dpr, POINT_RADIUS * centerPt.scale * (cl.members.length >= 3 ? 1.55 : 1.4))
          let minD = Math.hypot(mx - centerPt.x, my - centerPt.y)
          if (pts.length === 2) {
            const [pa, pb] = pts
            const abx = pb.x - pa.x
            const aby = pb.y - pa.y
            const abLen2 = abx * abx + aby * aby || 1
            const t = Math.max(0, Math.min(1, ((mx - pa.x) * abx + (my - pa.y) * aby) / abLen2))
            const segD = Math.hypot(mx - (pa.x + abx * t), my - (pa.y + aby * t))
            minD = Math.min(minD, segD)
          } else {
            for (const pt of pts) {
              minD = Math.min(minD, Math.hypot(mx - pt.x, my - pt.y))
            }
          }
          if (minD <= hitR) {
            const score = minD + centerPt.depth * 2 * dpr
            if (!bestC || score < bestC.score) bestC = { cl, score }
          }
        }
        if (bestC) return { kind: 'composite', cluster: bestC.cl }
      }

      // 2. Check individual particles (all free particles always; cluster members when zoomed in past their pill)
      let bestP: { p: LatticeParticle; score: number } | null = null
      for (const p of particlesRef.current) {
        if (hiddenMemberIds.has(p.id)) continue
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
          camRef.current.zoom = Math.max(1.8, Math.min(180.0, camRef.current.zoom * (lastPinchDist / Math.max(dist, 1))))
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
        onCamAnglesRef.current?.(camRef.current.yaw, camRef.current.pitch)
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
      const zoomScale = Math.max(1, camRef.current.zoom / 18)
      if (e.ctrlKey || e.metaKey) {
        camRef.current.zoom = Math.max(1.8, Math.min(180.0, camRef.current.zoom + e.deltaY * 0.015 * zoomScale))
      } else if (Math.abs(e.deltaX) > 2 || e.shiftKey) {
        panByScreenDelta(-e.deltaX, -e.deltaY)
      } else {
        camRef.current.zoom = Math.max(1.8, Math.min(180.0, camRef.current.zoom + e.deltaY * 0.005 * zoomScale))
      }
      syncSelectedAnchor()
    }

    const onContextMenu = (e: MouseEvent) => e.preventDefault()

    const onDblClick = (e: MouseEvent) => {
      if (!hitTest(e.clientX, e.clientY)) {
        camRef.current = { ...DEFAULT_CAM, zoom: initialZoomRef.current }
        onCamAnglesRef.current?.(DEFAULT_CAM.yaw, DEFAULT_CAM.pitch)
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

      // Hierarchical Zoom LOD:
      // - 2-member Fermions: unified pill (zoom >= 7.4) -> individual Bosons (zoom <= 5.2).
      // - 4-member Hadrons: unified Hadron (zoom >= 7.8) -> 2 Fermions (zoom 6.4..5.4) -> 4 Bosons (zoom <= 4.0).
      // - 8-member Elements: unified Element (zoom >= 8.2) -> 2 Hadrons (7.0..6.0) -> 4 Fermions (5.0..4.2) -> 8 Bosons (<= 3.3).
      const zoom = camRef.current.zoom
      const pairSplit = Math.max(0, Math.min(1, (7.4 - zoom) / 2.2))
      const hadronSplit = Math.max(0, Math.min(1, (7.8 - zoom) / 1.4))
      const subPairSplit = Math.max(0, Math.min(1, (5.4 - zoom) / 1.4))
      const elemSplit = Math.max(0, Math.min(1, (8.2 - zoom) / 1.2))
      const elemHadronSplit = Math.max(0, Math.min(1, (6.0 - zoom) / 1.0))
      const elemFermionSplit = Math.max(0, Math.min(1, (4.2 - zoom) / 0.9))
      const wordSplit = Math.max(0, Math.min(1, (11.2 - zoom) / 1.4))
      const wordByteSplit = Math.max(0, Math.min(1, (8.2 - zoom) / 1.2))
      const wordNibbleSplit = Math.max(0, Math.min(1, (5.6 - zoom) / 1.0))
      const wordPairSplit = Math.max(0, Math.min(1, (3.4 - zoom) / 0.9))
      const { clusters } = findCompositeClusters(pList)

      const memberAlphaById = new Map<number, number>()
      for (const cl of clusters) {
        const isWord =
          cl.subClusters.length >= 2 &&
          cl.subClusters[0].subClusters.length >= 2 &&
          cl.subClusters[0].subClusters[0].subClusters.length >= 2
        const isElement = !isWord && cl.subClusters.length >= 2 && cl.subClusters[0].subClusters.length >= 2
        const alpha = isWord
          ? wordPairSplit
          : isElement
            ? elemFermionSplit
            : cl.subClusters.length >= 2
              ? subPairSplit
              : pairSplit
        for (const m of cl.members) memberAlphaById.set(m.id, alpha)
      }

      const sites = buildVisibleSites(cx, cy, cz)
      type RenderItem =
        | { kind: 'site'; key: string; depth: number; x: number; y: number; dist: number }
        | { kind: 'particle'; p: LatticeParticle; depth: number; x: number; y: number; scale: number; alpha: number }
        | { kind: 'cluster'; cl: CompositeCluster; split: number; opacityMul: number; depth: number }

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
        const alpha = memberAlphaById.has(p.id) ? memberAlphaById.get(p.id)! : 1
        if (alpha <= 0.03) continue
        const pt = project3D(cam, p.ix * LATTICE_SPACING, p.iy * LATTICE_SPACING, p.iz * LATTICE_SPACING)
        if (!pt) continue
        items.push({ kind: 'particle', p, depth: pt.depth, x: pt.x, y: pt.y, scale: pt.scale, alpha })
      }
      for (const cl of clusters) {
        const isWord =
          cl.subClusters.length >= 2 &&
          cl.subClusters[0].subClusters.length >= 2 &&
          cl.subClusters[0].subClusters[0].subClusters.length >= 2
        const isElement = !isWord && cl.subClusters.length >= 2 && cl.subClusters[0].subClusters.length >= 2
        if (isWord) {
          const pt = project3D(cam, cl.cx, cl.cy, cl.cz)
          if (pt) {
            items.push({ kind: 'cluster', cl, split: wordSplit, opacityMul: 1 - wordByteSplit, depth: pt.depth })
          }
          if (wordSplit > 0.03) {
            for (const b of cl.subClusters) {
              const bpt = project3D(cam, b.cx, b.cy, b.cz)
              if (bpt) {
                items.push({
                  kind: 'cluster',
                  cl: b,
                  split: wordByteSplit,
                  opacityMul: wordSplit * (1 - wordNibbleSplit),
                  depth: bpt.depth,
                })
              }
              if (wordByteSplit > 0.03) {
                for (const n of b.subClusters) {
                  const npt = project3D(cam, n.cx, n.cy, n.cz)
                  if (npt) {
                    items.push({
                      kind: 'cluster',
                      cl: n,
                      split: wordNibbleSplit,
                      opacityMul: wordByteSplit * (1 - wordPairSplit),
                      depth: npt.depth,
                    })
                  }
                  if (wordNibbleSplit > 0.03) {
                    for (const f of n.subClusters) {
                      const fpt = project3D(cam, f.cx, f.cy, f.cz)
                      if (fpt) {
                        items.push({
                          kind: 'cluster',
                          cl: f,
                          split: wordPairSplit,
                          opacityMul: wordNibbleSplit,
                          depth: fpt.depth,
                        })
                      }
                    }
                  }
                }
              }
            }
          }
        } else if (isElement) {
          const pt = project3D(cam, cl.cx, cl.cy, cl.cz)
          if (pt) {
            items.push({ kind: 'cluster', cl, split: elemSplit, opacityMul: 1 - elemHadronSplit, depth: pt.depth })
          }
          if (elemSplit > 0.03) {
            for (const h of cl.subClusters) {
              const hpt = project3D(cam, h.cx, h.cy, h.cz)
              if (hpt) {
                items.push({
                  kind: 'cluster',
                  cl: h,
                  split: elemHadronSplit,
                  opacityMul: elemSplit * (1 - elemFermionSplit),
                  depth: hpt.depth,
                })
              }
              if (elemHadronSplit > 0.03) {
                for (const f of h.subClusters) {
                  const fpt = project3D(cam, f.cx, f.cy, f.cz)
                  if (fpt) {
                    items.push({
                      kind: 'cluster',
                      cl: f,
                      split: elemFermionSplit,
                      opacityMul: elemHadronSplit,
                      depth: fpt.depth,
                    })
                  }
                }
              }
            }
          }
        } else if (cl.subClusters.length >= 2) {
          const pt = project3D(cam, cl.cx, cl.cy, cl.cz)
          if (pt) {
            items.push({ kind: 'cluster', cl, split: hadronSplit, opacityMul: 1 - subPairSplit, depth: pt.depth })
          }
          if (hadronSplit > 0.03) {
            for (const sub of cl.subClusters) {
              const spt = project3D(cam, sub.cx, sub.cy, sub.cz)
              if (spt) {
                items.push({ kind: 'cluster', cl: sub, split: subPairSplit, opacityMul: hadronSplit, depth: spt.depth })
              }
            }
          }
        } else {
          const pt = project3D(cam, cl.cx, cl.cy, cl.cz)
          if (pt) items.push({ kind: 'cluster', cl, split: pairSplit, opacityMul: 1, depth: pt.depth })
        }
      }
      items.sort((a, b) => b.depth - a.depth)

      for (const item of items) {
        if (item.kind === 'site') {
          drawEmptySite(ctx, item.x, item.y, item.dist, hoverKeyRef.current === item.key, dark, dpr)
          continue
        }
        if (item.kind === 'cluster') {
          drawCompositePill(
            ctx,
            cam,
            item.cl,
            item.split,
            item.cl.id === selectedClusterRef.current,
            dark,
            dpr,
            item.opacityMul,
            item.cl.id === activeClusterRef.current,
            domainLensRef.current,
          )
          continue
        }
        const p = item.p
        const innerAlpha = item.alpha
        if (innerAlpha <= 0.03) continue

        const rgb = polToRgb(p.pol)
        const isGray = p.pol[0] === 0 && p.pol[1] === 0 && p.pol[2] === 0
        const r = Math.max(8 * dpr, POINT_RADIUS * item.scale)
        ctx.save()
        ctx.globalAlpha = innerAlpha
        drawSphere(ctx, item.x, item.y, r, rgb, isGray, dark, p.id === selectedRef.current, dpr)
        const rawSymbol = currentParticleSymbol(p)
        const displaySymbol = rawSymbol ? translateSymbol(rawSymbol, domainLensRef.current) : undefined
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
