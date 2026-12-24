import type { NWasmExports } from './wasm-runtime.ts'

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

export function axisAndEvolutionFromVel(vel: Vec3T, fallbackAxis: LatticeAxis): { evolution: Evolution; axis: LatticeAxis } {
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

export const FWD_SPIN_SYMBOLS = ['g', 'γ', 'W', 'Z'] as const
export const BWD_SPIN_SYMBOLS = ['W', 'Z', 'g', 'γ'] as const
export const BOSON_NAMES: Record<string, string> = {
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
 * - Head-on crossing (A->B & B->A): advance phases at the original sites.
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
 * Derive isolated-pair targets from the old frame, then propose all moves
 * simultaneously. Resolve plaquettes, edge crossings and shared destinations
 * before emitting the next frame. No timeline or presentation state is read.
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
  // There is no lattice site halfway between u and v, so each side turns in place.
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
