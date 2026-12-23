import { colorToPol, velFromAxisEvolution, type LatticeParticle, type PointColor } from '@/components/PointSandbox'

const SPIN_SYMBOLS = ['g', 'γ', 'W', 'Z'] as const
const GEN1_SYMBOLS = ['u', 'e', 'd', 'ν'] as const
const GEN2_SYMBOLS = ['ch', 'μ', 's', 'νμ'] as const
const GEN3_SYMBOLS = ['t', 'ττ', 'b', 'ντ'] as const

const SPIN_COLORS: readonly PointColor[] = ['red', 'white', 'blue', 'white']

export const COMPOSITE_NAMES: Record<string, string> = {
  u: 'Up',
  e: 'Electron',
  d: 'Down',
  ν: 'Electron Neutrino',
  ch: 'Charm',
  μ: 'Muon',
  s: 'Strange',
  νμ: 'Muon Neutrino',
  t: 'Top',
  ττ: 'Tauon',
  b: 'Bottom',
  ντ: 'Tau Neutrino',
  'g²': 'Di-Gluon',
  'γ²': 'Di-Photon',
  'W²': 'Di-W',
  'Z²': 'Di-Z',
  gH: 'Gluon · Higgs',
  Hg: 'Higgs · Gluon',
  γH: 'Photon · Higgs',
  Hγ: 'Higgs · Photon',
  WH: 'W · Higgs',
  HW: 'Higgs · W',
  ZH: 'Z · Higgs',
  HZ: 'Higgs · Z',
  v: 'Vacuum',
}

function makeFermionPair(
  baseId: number,
  ix: number,
  iy: number,
  iz: number,
  phaseA: number,
  phaseB: number,
  genSymbols: readonly string[],
  genName: string,
): [LatticeParticle, LatticeParticle] {
  const red = colorToPol('red')
  const colA = SPIN_COLORS[((phaseA % 4) + 4) % 4]
  const colB = SPIN_COLORS[((phaseB % 4) + 4) % 4]
  const pA: LatticeParticle = {
    id: baseId,
    symbol: SPIN_SYMBOLS[((phaseA % 4) + 4) % 4],
    name: `${genName} · Boson 1`,
    spinSymbols: SPIN_SYMBOLS,
    bondLabel: { partnerId: baseId + 1, symbols: genSymbols },
    ix,
    iy,
    iz,
    pol: colorToPol(colA),
    phase: ((phaseA % 4) + 4) % 4,
    basePol: red,
    vel: velFromAxisEvolution('forward', 'x'),
    axis: 'x',
    evolution: 'forward',
    lastChromatic: colA === 'gray' ? 'red' : colA,
    trail: [],
  }
  const pB: LatticeParticle = {
    id: baseId + 1,
    symbol: SPIN_SYMBOLS[((phaseB % 4) + 4) % 4],
    name: `${genName} · Boson 2`,
    spinSymbols: SPIN_SYMBOLS,
    ix,
    iy,
    iz: iz + 1,
    pol: colorToPol(colB),
    phase: ((phaseB % 4) + 4) % 4,
    basePol: red,
    vel: velFromAxisEvolution('forward', 'x'),
    axis: 'x',
    evolution: 'forward',
    lastChromatic: colB === 'gray' ? 'red' : colB,
    trail: [],
  }
  return [pA, pB]
}

/**
 * All 13 Fermions (3 generations × 4 states + Vacuum) laid out cleanly in 3D space:
 * - Gen 1 (y = +2): u, e, d, ν
 * - Gen 2 (y =  0): ch, μ, s, νμ
 * - Gen 3 (y = -2): t, ττ, b, ντ
 * - Vacuum (y = -4, z = 0..1): v = (H, H) static
 */
export function createFermionsUniverse(): LatticeParticle[] {
  const zSlots = [-5, -2, 1, 4] as const
  const out: LatticeParticle[] = []
  let id = 1

  // Generation 1: phase offset +1 -> (g,γ)=u, (γ,W)=e, (W,Z)=d, (Z,g)=ν
  for (let i = 0; i < 4; i++) {
    out.push(...makeFermionPair(id, 0, 2, zSlots[i], i, i + 1, GEN1_SYMBOLS, 'Gen 1'))
    id += 2
  }

  // Generation 2: phase offset +2 -> (g,W)=ch, (γ,Z)=μ, (W,g)=s, (Z,γ)=νμ
  for (let i = 0; i < 4; i++) {
    out.push(...makeFermionPair(id, 0, 0, zSlots[i], i, i + 2, GEN2_SYMBOLS, 'Gen 2'))
    id += 2
  }

  // Generation 3: phase offset +3 -> (g,Z)=t, (γ,g)=ττ, (W,γ)=b, (Z,W)=ντ
  for (let i = 0; i < 4; i++) {
    out.push(...makeFermionPair(id, 0, -2, zSlots[i], i, i + 3, GEN3_SYMBOLS, 'Gen 3'))
    id += 2
  }

  // Vacuum: static (H, H) pair
  const gray = colorToPol('gray')
  out.push(
    {
      id: id,
      symbol: 'H',
      name: 'Vacuum · Higgs 1',
      bondLabel: { partnerId: id + 1, symbols: ['v'] },
      ix: 0,
      iy: -4,
      iz: 0,
      pol: gray,
      phase: 0,
      basePol: gray,
      vel: velFromAxisEvolution('static', 'x'),
      axis: 'x',
      evolution: 'static',
      lastChromatic: 'red',
      trail: [],
    },
    {
      id: id + 1,
      symbol: 'H',
      name: 'Vacuum · Higgs 2',
      ix: 0,
      iy: -4,
      iz: 1,
      pol: gray,
      phase: 0,
      basePol: gray,
      vel: velFromAxisEvolution('static', 'x'),
      axis: 'x',
      evolution: 'static',
      lastChromatic: 'red',
      trail: [],
    },
  )

  return out
}
