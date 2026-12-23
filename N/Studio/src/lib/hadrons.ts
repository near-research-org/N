import {
  colorToPol,
  mapColorForEvolution,
  polAtPhase,
  polToNamedColor,
  velFromAxisEvolution,
  type Evolution,
  type LatticeAxis,
  type LatticeParticle,
  type PointColor,
} from '@/components/PointSandbox'

const SPIN_SYMBOLS = ['g', 'γ', 'W', 'Z'] as const
const GEN_SYMBOLS: Record<1 | 2 | 3, readonly string[]> = {
  1: ['u', 'e', 'd', 'ν'],
  2: ['ch', 'μ', 's', 'νμ'],
  3: ['t', 'ττ', 'b', 'ντ'],
}

export const HADRON_NAMES: Record<string, string> = {
  p: 'Proton',
  β: 'Beta',
  n: 'Neutron',
  'β⁺': 'Positron',
  'π⁰': 'Neutral Pion',
  Ps: 'Positronium',
  η: 'Eta Meson',
  'J/ψ': 'Charmonium',
  φ: 'Phi Meson',
  Υ: 'Upsilon',
  Ds: 'Strange D',
  'Ds⁻': 'Anti-Strange D',
  K: 'Kaon',
  D: 'D Meson',
  B: 'B Meson',
  Bc: 'Charm B',
  D0: 'Neutral D',
  K0: 'Neutral Kaon',
  B0: 'Neutral B',
  Bs: 'Strange B',
  Ω: 'Condensate',
  '?': 'Deduced',
}

type PlaquettePlane = 'yz' | 'xy' | 'xz'

interface HadronSpec {
  baseId: number
  ix: number
  iy: number
  iz: number
  gen1: 1 | 2 | 3
  gen2: 1 | 2 | 3
  /** Phase index 0..3 within this hadron family's 4-tick cycle. */
  k: number
  /** Phase offset of Fermion 2 relative to Fermion 1 (2 for opposite-phase, 0 for in-phase). */
  fermionOffset: 0 | 2
  hadronSymbols: readonly string[]
  /** Plane in which the 4 bosons circulate as a closed 2×2 loop (net velocity = 0, static in space). */
  plane: PlaquettePlane
  /** Circulation orientation around the 2×2 plane (+1 or -1). */
  circulation: 1 | -1
  /** Base forward color orbit for Fermion 1 & Fermion 2 (auto-mapped to dual CMY on backward legs). */
  baseColor1: 'red' | 'green' | 'blue'
  baseColor2: 'red' | 'green' | 'blue'
  familyName: string
}

/**
 * Build one 4-boson dynamic Hadron circulating on a 2×2 plaquette:
 * - Corners in cyclic order: C0(0,0) -> C1(1,0) -> C2(1,1) -> C3(0,1) -> C0 (for circulation = +1),
 *   or reversed C0 -> C3 -> C2 -> C1 -> C0 (for circulation = -1).
 * - Each boson moves 1 discrete lattice step per tick around the 2×2 square, turning 90° at each corner.
 * - Forward legs (+u, +v) carry RGB/White; backward legs (-u, -v) carry exact dual CMY/Black.
 * - Net velocity = (+u) + (+v) + (-u) + (-v) = (0, 0, 0): bound and static in space!
 */
function makeDynamicHadron(spec: HadronSpec): LatticeParticle[] {
  const {
    baseId,
    ix,
    iy,
    iz,
    gen1,
    gen2,
    k,
    fermionOffset,
    hadronSymbols,
    plane,
    circulation,
    baseColor1,
    baseColor2,
    familyName,
  } = spec

  const [uAxis, vAxis]: [LatticeAxis, LatticeAxis] =
    plane === 'yz' ? ['z', 'y'] : plane === 'xy' ? ['x', 'y'] : ['z', 'x']

  const offsetCoord = (du: number, dv: number): [number, number, number] => {
    if (plane === 'yz') return [ix, iy + dv, iz + du]
    if (plane === 'xy') return [ix + du, iy + dv, iz]
    return [ix + dv, iy, iz + du]
  }

  // Cyclic 2×2 corners: C0=(0,0), C1=(1,0), C2=(1,1), C3=(0,1)
  const coords: Array<[number, number, number]> = [
    offsetCoord(0, 0),
    offsetCoord(1, 0),
    offsetCoord(1, 1),
    offsetCoord(0, 1),
  ]

  // Tangent axis & evolution at each corner so the 4 corners form a closed 4-cycle
  const legDefs: ReadonlyArray<{ axis: LatticeAxis; evolution: Exclude<Evolution, 'static'> }> =
    circulation === 1
      ? [
          { axis: uAxis, evolution: 'forward' },  // C0 -> C1 (+u)
          { axis: vAxis, evolution: 'forward' },  // C1 -> C2 (+v)
          { axis: uAxis, evolution: 'backward' }, // C2 -> C3 (-u)
          { axis: vAxis, evolution: 'backward' }, // C3 -> C0 (-v)
        ]
      : [
          { axis: vAxis, evolution: 'forward' },  // C0 -> C3 (+v)
          { axis: uAxis, evolution: 'backward' }, // C1 -> C0 (-u)
          { axis: vAxis, evolution: 'backward' }, // C2 -> C1 (-v)
          { axis: uAxis, evolution: 'forward' },  // C3 -> C2 (+u)
        ]

  const p1a = ((k % 4) + 4) % 4
  const p1b = (p1a + gen1) % 4
  const p2a = (p1a + fermionOffset) % 4
  const p2b = (p2a + gen2) % 4

  const phases = [p1a, p1b, p2a, p2b] as const
  const fwdBaseColors = [baseColor1, baseColor1, baseColor2, baseColor2] as const
  const memberIds = [baseId, baseId + 1, baseId + 2, baseId + 3] as const

  return coords.map(([cx, cy, cz], idx) => {
    const phase = phases[idx]
    const { axis, evolution } = legDefs[idx]
    const vel = velFromAxisEvolution(evolution, axis)
    const mappedBase = mapColorForEvolution(fwdBaseColors[idx], fwdBaseColors[idx], evolution)
    const basePol = colorToPol(mappedBase.color)
    const pol = polAtPhase(basePol, evolution, phase)
    const named = polToNamedColor(pol)
    const lastChromatic: Exclude<PointColor, 'gray'> =
      named && named !== 'gray' ? named : mappedBase.lastChromatic

    const particle: LatticeParticle = {
      id: baseId + idx,
      symbol: SPIN_SYMBOLS[phase],
      name: `${familyName} · Boson ${idx + 1}`,
      spinSymbols: SPIN_SYMBOLS,
      ix: cx,
      iy: cy,
      iz: cz,
      pol,
      phase,
      basePol,
      vel,
      axis,
      evolution,
      lastChromatic,
      trail: [],
    }

    if (idx === 0) {
      particle.bondLabel = { partnerId: baseId + 1, symbols: GEN_SYMBOLS[gen1] }
      particle.hadronLabel = { memberIds, symbols: hadronSymbols }
    } else if (idx === 2) {
      particle.bondLabel = { partnerId: baseId + 3, symbols: GEN_SYMBOLS[gen2] }
    }

    return particle
  })
}

function makeCondensate(baseId: number, ix: number, iy: number, iz: number): LatticeParticle[] {
  const gray = colorToPol('gray')
  const vel = velFromAxisEvolution('static', 'x')
  const memberIds = [baseId, baseId + 1, baseId + 2, baseId + 3] as const
  const coords: Array<[number, number, number]> = [
    [ix, iy, iz],
    [ix, iy, iz + 1],
    [ix, iy + 1, iz + 1],
    [ix, iy + 1, iz],
  ]

  return coords.map(([cx, cy, cz], idx) => {
    const particle: LatticeParticle = {
      id: baseId + idx,
      symbol: 'H',
      name: `Condensate · Higgs ${idx + 1}`,
      ix: cx,
      iy: cy,
      iz: cz,
      pol: gray,
      phase: 0,
      basePol: gray,
      vel,
      axis: 'x',
      evolution: 'static',
      lastChromatic: 'red',
      trail: [],
    }
    if (idx === 0) {
      particle.bondLabel = { partnerId: baseId + 1, symbols: ['v'] }
      particle.hadronLabel = { memberIds, symbols: ['Ω'] }
    } else if (idx === 2) {
      particle.bondLabel = { partnerId: baseId + 3, symbols: ['v'] }
    }
    return particle
  })
}

/**
 * All 49 even-phase Hadrons (all 12 four-tick cycles = 48 circulating plaquettes + static Condensate Ω).
 * Every dynamic hadron stays static in space while its 4 bosons circulate around their 2×2 plane,
 * alternating clockwise/counter-clockwise across all 3 planes (y–z, x–y, x–z) and color orbits.
 */
export function createHadronsUniverse(): LatticeParticle[] {
  const out: LatticeParticle[] = []
  let id = 1
  const slots = [-5, -2, 1, 4] as const

  const addYZRow = (
    iy: number,
    gen1: 1 | 2 | 3,
    gen2: 1 | 2 | 3,
    fermionOffset: 0 | 2,
    hadronSymbols: readonly string[],
    circulation: 1 | -1,
    baseColor1: 'red' | 'green' | 'blue',
    baseColor2: 'red' | 'green' | 'blue',
    familyName: string,
  ) => {
    for (let k = 0; k < 4; k++) {
      out.push(
        ...makeDynamicHadron({
          baseId: id,
          ix: 0,
          iy,
          iz: slots[k],
          gen1,
          gen2,
          k,
          fermionOffset,
          hadronSymbols,
          plane: 'yz',
          circulation,
          baseColor1,
          baseColor2,
          familyName,
        }),
      )
      id += 4
    }
  }

  const addXYRow = (
    iy: number,
    gen1: 1 | 2 | 3,
    gen2: 1 | 2 | 3,
    fermionOffset: 0 | 2,
    hadronSymbols: readonly string[],
    circulation: 1 | -1,
    baseColor1: 'red' | 'green' | 'blue',
    baseColor2: 'red' | 'green' | 'blue',
    familyName: string,
  ) => {
    for (let k = 0; k < 4; k++) {
      out.push(
        ...makeDynamicHadron({
          baseId: id,
          ix: slots[k],
          iy,
          iz: 0,
          gen1,
          gen2,
          k,
          fermionOffset,
          hadronSymbols,
          plane: 'xy',
          circulation,
          baseColor1,
          baseColor2,
          familyName,
        }),
      )
      id += 4
    }
  }

  // Core y–z plaquette rows (Proton dead center at y = 0)
  addYZRow(6, 2, 2, 0, ['J/ψ', '?', 'φ', '?'], -1, 'blue', 'green', 'Charmonium / Phi')
  addYZRow(3, 1, 1, 0, ['π⁰', 'Ps', 'η', '?'], 1, 'green', 'blue', 'Pion / Eta')
  addYZRow(0, 1, 1, 2, ['p', 'β', 'n', 'β⁺'], 1, 'red', 'blue', 'Proton')
  addYZRow(-3, 2, 2, 2, ['Ds', '?', 'Ds⁻', '?'], -1, 'red', 'green', 'Strange D')
  addYZRow(-6, 1, 2, 2, ['K', '?', 'D', '?'], 1, 'green', 'red', 'Kaon / D')
  addYZRow(-9, 3, 3, 2, ['?', '?', '?', '?'], -1, 'blue', 'red', 'Gen 3 × Gen 3')

  // Upper & lower x–y plaquette decks
  addXYRow(9, 1, 2, 0, ['D0', '?', 'K0', '?'], 1, 'blue', 'green', 'Neutral D / K0')
  addXYRow(12, 1, 3, 0, ['?', '?', 'B0', '?'], -1, 'green', 'red', 'Neutral B')
  addXYRow(-12, 1, 3, 2, ['B', '?', '?', '?'], -1, 'red', 'blue', 'B Meson')
  addXYRow(-15, 2, 3, 2, ['Bc', '?', '?', '?'], 1, 'green', 'blue', 'Charm B')

  // Inner 4 horizontal x–z plaquettes (Strange B family)
  const innerXZ: ReadonlyArray<{
    ix: number
    iz: number
    circulation: 1 | -1
    c1: 'red' | 'green' | 'blue'
    c2: 'red' | 'green' | 'blue'
  }> = [
    { ix: -8, iz: -8, circulation: 1, c1: 'green', c2: 'blue' },
    { ix: 7, iz: -8, circulation: -1, c1: 'red', c2: 'blue' },
    { ix: -8, iz: 7, circulation: -1, c1: 'blue', c2: 'green' },
    { ix: 7, iz: 7, circulation: 1, c1: 'red', c2: 'green' },
  ]
  const sbSyms = ['?', '?', 'Bs', '?'] as const
  for (let k = 0; k < 4; k++) {
    const p = innerXZ[k]
    out.push(
      ...makeDynamicHadron({
        baseId: id,
        ix: p.ix,
        iy: 0,
        iz: p.iz,
        gen1: 2,
        gen2: 3,
        k,
        fermionOffset: 0,
        hadronSymbols: sbSyms,
        plane: 'xz',
        circulation: p.circulation,
        baseColor1: p.c1,
        baseColor2: p.c2,
        familyName: 'Strange B',
      }),
    )
    id += 4
  }

  // Outer 4 horizontal x–z plaquettes (Upsilon / Bottomonium family)
  const outerXZ: ReadonlyArray<{
    ix: number
    iz: number
    circulation: 1 | -1
    c1: 'red' | 'green' | 'blue'
    c2: 'red' | 'green' | 'blue'
  }> = [
    { ix: -11, iz: -8, circulation: -1, c1: 'red', c2: 'green' },
    { ix: 10, iz: -8, circulation: 1, c1: 'blue', c2: 'red' },
    { ix: -11, iz: 7, circulation: 1, c1: 'green', c2: 'red' },
    { ix: 10, iz: 7, circulation: -1, c1: 'blue', c2: 'green' },
  ]
  const upsSyms = ['?', '?', 'Υ', '?'] as const
  for (let k = 0; k < 4; k++) {
    const p = outerXZ[k]
    out.push(
      ...makeDynamicHadron({
        baseId: id,
        ix: p.ix,
        iy: 0,
        iz: p.iz,
        gen1: 3,
        gen2: 3,
        k,
        fermionOffset: 0,
        hadronSymbols: upsSyms,
        plane: 'xz',
        circulation: p.circulation,
        baseColor1: p.c1,
        baseColor2: p.c2,
        familyName: 'Upsilon',
      }),
    )
    id += 4
  }

  // Static Condensate Ω = v + v
  out.push(...makeCondensate(id, 0, -18, 0))

  return out
}
