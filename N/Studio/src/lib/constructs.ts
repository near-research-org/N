import { createBinaryUniverse, createInstructionUniverse, createSyscallUniverse } from '@/lib/assembly'
import { makeCirculatingQByte } from '@/lib/compute'
import {
  createDeuteronUniverse,
  createElementsLineupUniverse,
  createElementsUniverse,
  createGoldUniverse,
  createHelium4Universe,
  createOxygen16Universe,
  createPlatinumUniverse,
  createSodiumUniverse,
} from '@/lib/elements'
import {
  colorToPol,
  combineVec3,
  polAtPhase,
  polToNamedColor,
  velFromAxisEvolution,
  velFromPol,
  type Evolution,
  type LatticeAxis,
  type LatticeParticle,
  type PointColor,
  type Vec3T,
} from '@/components/PointSandbox'

export type ConstructFolder = 'physics' | 'compute' | 'assembly'

export interface ConstructEntry {
  id: string
  folder: ConstructFolder
  group: string
  label: string
  symbol: string
  zoom: number
  executable?: 'syscall' | 'binary'
  create: () => LatticeParticle[]
}

const SPIN_SYMBOLS = ['g', 'γ', 'W', 'Z'] as const
const QUBIT_SYMBOLS = ['1', '↓', '0', '↑'] as const
const GEN_SYMBOLS: Record<1 | 2 | 3, readonly string[]> = {
  1: ['u', 'e', 'd', 'ν'],
  2: ['ch', 'μ', 's', 'νμ'],
  3: ['t', 'ττ', 'b', 'ντ'],
}

function singleBoson(
  symbol: string,
  name: string,
  phase: number,
  evolution: Evolution,
  baseColor: PointColor,
): LatticeParticle[] {
  const basePol = colorToPol(baseColor)
  const pol = evolution === 'static' ? basePol : polAtPhase(basePol, evolution, phase)
  const named = polToNamedColor(pol)
  const fallback: Exclude<PointColor, 'gray'> = baseColor === 'gray' ? 'red' : baseColor
  const axis: LatticeAxis = pol[0] !== 0 ? 'x' : pol[1] !== 0 ? 'y' : 'z'
  return [
    {
      id: 1,
      symbol,
      name,
      spinSymbols: evolution === 'static' ? undefined : SPIN_SYMBOLS,
      ix: 0,
      iy: 0,
      iz: 0,
      pol,
      phase,
      basePol,
      vel: velFromPol(pol),
      axis,
      evolution,
      lastChromatic: named && named !== 'gray' ? named : fallback,
      trail: [],
    },
  ]
}

function singleFermion(gen: 1 | 2 | 3, k: number, name: string): LatticeParticle[] {
  const red = colorToPol('red')
  const pA = ((k % 4) + 4) % 4
  const pB = (pA + gen) % 4
  const polA = polAtPhase(red, 'forward', pA)
  const polB = polAtPhase(red, 'forward', pB)
  const velA = velFromPol(polA)
  const velB = velFromPol(polB)
  const colA = polToNamedColor(polA) ?? 'red'
  const colB = polToNamedColor(polB) ?? 'white'
  // Place Boson 2 head-to-tail along Boson 1's active axis (or +x when Boson 1 is static) so discrete 90° spin aligns cleanly
  const dx = velA[0] !== 0 || velA[1] !== 0 || velA[2] !== 0 ? velA[0] : 1
  const dy = velA[0] !== 0 || velA[1] !== 0 || velA[2] !== 0 ? velA[1] : 0
  const dz = velA[0] !== 0 || velA[1] !== 0 || velA[2] !== 0 ? velA[2] : 0
  return [
    {
      id: 1,
      symbol: SPIN_SYMBOLS[pA],
      name: `${name} · Boson 1`,
      spinSymbols: SPIN_SYMBOLS,
      bondLabel: { partnerId: 2, symbols: GEN_SYMBOLS[gen] },
      ix: 0,
      iy: 0,
      iz: 0,
      pol: polA,
      phase: pA,
      basePol: red,
      vel: velA,
      axis: 'x',
      evolution: 'forward',
      lastChromatic: colA === 'gray' ? 'red' : colA,
      trail: [],
    },
    {
      id: 2,
      symbol: SPIN_SYMBOLS[pB],
      name: `${name} · Boson 2`,
      spinSymbols: SPIN_SYMBOLS,
      ix: dx,
      iy: dy,
      iz: dz,
      pol: polB,
      phase: pB,
      basePol: red,
      vel: velB,
      axis: 'x',
      evolution: 'forward',
      lastChromatic: colB === 'gray' ? 'red' : colB,
      trail: [],
    },
  ]
}

function singleVacuum(): LatticeParticle[] {
  const gray = colorToPol('gray')
  const vel = velFromAxisEvolution('static', 'x')
  return [
    {
      id: 1,
      symbol: 'H',
      name: 'Vacuum · Higgs 1',
      bondLabel: { partnerId: 2, symbols: ['v'] },
      ix: 0,
      iy: 0,
      iz: 0,
      pol: gray,
      phase: 0,
      basePol: gray,
      vel,
      axis: 'x',
      evolution: 'static',
      lastChromatic: 'red',
      trail: [],
    },
    {
      id: 2,
      symbol: 'H',
      name: 'Vacuum · Higgs 2',
      ix: 0,
      iy: 0,
      iz: 1,
      pol: gray,
      phase: 0,
      basePol: gray,
      vel,
      axis: 'x',
      evolution: 'static',
      lastChromatic: 'red',
      trail: [],
    },
  ]
}

function singleHadron(
  gen1: 1 | 2 | 3,
  gen2: 1 | 2 | 3,
  k: number,
  fermionOffset: 0 | 2,
  symbols: readonly string[],
  baseColor1: 'red' | 'green' | 'blue',
  baseColor2: 'red' | 'green' | 'blue',
  name: string,
): LatticeParticle[] {
  const coords: Array<[number, number, number]> = [
    [0, 0, 0],
    [0, 0, 1],
    [0, 1, 1],
    [0, 1, 0],
  ]
  const legDefs: ReadonlyArray<{ axis: LatticeAxis; evolution: Exclude<Evolution, 'static'> }> = [
    { axis: 'z', evolution: 'forward' },
    { axis: 'y', evolution: 'forward' },
    { axis: 'z', evolution: 'backward' },
    { axis: 'y', evolution: 'backward' },
  ]
  const p1a = ((k % 4) + 4) % 4
  const p1b = (p1a + gen1) % 4
  const p2a = (p1a + fermionOffset) % 4
  const p2b = (p2a + gen2) % 4
  const phases = [p1a, p1b, p2a, p2b] as const
  const fwdColors = [baseColor1, baseColor1, baseColor2, baseColor2] as const
  const memberIds = [1, 2, 3, 4] as const

  return coords.map(([cx, cy, cz], idx) => {
    const phase = phases[idx]
    const { axis, evolution } = legDefs[idx]
    const vel = velFromAxisEvolution(evolution, axis)
    const pol: Vec3T = [...vel]
    const named = polToNamedColor(pol)
    const p: LatticeParticle = {
      id: idx + 1,
      symbol: SPIN_SYMBOLS[phase],
      name: `${name} · Boson ${idx + 1}`,
      spinSymbols: SPIN_SYMBOLS,
      ix: cx,
      iy: cy,
      iz: cz,
      pol,
      phase,
      basePol: pol,
      vel,
      axis,
      evolution,
      lastChromatic: named && named !== 'gray' ? named : fwdColors[idx],
      trail: [],
    }
    if (idx === 0) {
      p.bondLabel = { partnerId: 2, symbols: GEN_SYMBOLS[gen1] }
      p.hadronLabel = { memberIds, symbols }
    } else if (idx === 2) {
      p.bondLabel = { partnerId: 4, symbols: GEN_SYMBOLS[gen2] }
    }
    return p
  })
}

function singleCondensate(): LatticeParticle[] {
  const gray = colorToPol('gray')
  const vel = velFromAxisEvolution('static', 'x')
  const coords: Array<[number, number, number]> = [
    [0, 0, 0],
    [0, 0, 1],
    [0, 1, 1],
    [0, 1, 0],
  ]
  return coords.map(([cx, cy, cz], idx) => {
    const p: LatticeParticle = {
      id: idx + 1,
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
      p.bondLabel = { partnerId: 2, symbols: ['v'] }
      p.hadronLabel = { memberIds: [1, 2, 3, 4], symbols: ['Ω'] }
    } else if (idx === 2) {
      p.bondLabel = { partnerId: 4, symbols: ['v'] }
    }
    return p
  })
}

function singleQubit(phase: number, evolution: Evolution, baseColor: PointColor, name: string): LatticeParticle[] {
  const basePol = colorToPol(baseColor)
  const pol = evolution === 'static' ? basePol : polAtPhase(basePol, evolution, phase)
  const named = polToNamedColor(pol)
  const fallback: Exclude<PointColor, 'gray'> = baseColor === 'gray' ? 'red' : baseColor
  const axis: LatticeAxis = pol[0] !== 0 ? 'x' : pol[1] !== 0 ? 'y' : 'z'
  return [
    {
      id: 1,
      symbol: evolution === 'static' ? '-' : QUBIT_SYMBOLS[phase],
      name,
      spinSymbols: evolution === 'static' ? undefined : QUBIT_SYMBOLS,
      computeKind: 'qubit',
      ix: 0,
      iy: 0,
      iz: 0,
      pol,
      phase,
      basePol,
      vel: velFromPol(pol),
      axis,
      evolution,
      lastChromatic: named && named !== 'gray' ? named : fallback,
      trail: [],
    },
  ]
}

function singleQPair(
  phase0: number,
  phase1: number,
  evolution: Evolution,
  c0: PointColor,
  c1: PointColor,
  name: string,
): LatticeParticle[] {
  const base0 = colorToPol(c0)
  const base1 = colorToPol(c1)
  const pol0 = evolution === 'static' ? base0 : polAtPhase(base0, evolution, phase0)
  const pol1 = evolution === 'static' ? base1 : polAtPhase(base1, evolution, phase1)
  const pairVel = velFromPol(combineVec3(pol0, pol1))
  const mk = (idx: 0 | 1, phase: number, col: PointColor, basePol: Vec3T, pol: Vec3T): LatticeParticle => {
    const named = polToNamedColor(pol)
    const fallback: Exclude<PointColor, 'gray'> = col === 'gray' ? 'red' : col
    const p: LatticeParticle = {
      id: idx + 1,
      symbol: evolution === 'static' ? '-' : QUBIT_SYMBOLS[phase],
      name: `${name} · Qubit ${idx + 1}`,
      spinSymbols: evolution === 'static' ? undefined : QUBIT_SYMBOLS,
      computeKind: 'qubit',
      ix: 0,
      iy: 0,
      iz: idx,
      pol,
      phase,
      basePol,
      vel: [...pairVel] as Vec3T,
      axis: 'x',
      evolution,
      lastChromatic: named && named !== 'gray' ? named : fallback,
      trail: [],
    }
    if (idx === 0) p.bondLabel = { partnerId: 2, symbols: [] }
    return p
  }
  return [mk(0, phase0, c0, base0, pol0), mk(1, phase1, c1, base1, pol1)]
}

function singleQNibble(val: number, c1: 'red' | 'green' | 'blue', c2: 'red' | 'green' | 'blue'): LatticeParticle[] {
  const coords: Array<[number, number, number]> = [
    [0, 0, 0],
    [0, 0, 1],
    [0, 1, 1],
    [0, 1, 0],
  ]
  const legDefs: ReadonlyArray<{ axis: LatticeAxis; evolution: Exclude<Evolution, 'static'> }> = [
    { axis: 'z', evolution: 'forward' },
    { axis: 'y', evolution: 'forward' },
    { axis: 'z', evolution: 'backward' },
    { axis: 'y', evolution: 'backward' },
  ]
  const bits = [(val >> 3) & 1, (val >> 2) & 1, (val >> 1) & 1, val & 1] as const
  const fwdColors = [c1, c1, c2, c2] as const
  const hex = val.toString(16).toUpperCase()
  return coords.map(([cx, cy, cz], idx) => {
    const phase = bits[idx] === 1 ? 0 : 2
    const { axis, evolution } = legDefs[idx]
    const vel = velFromAxisEvolution(evolution, axis)
    const pol: Vec3T = [...vel]
    const named = polToNamedColor(pol)
    const p: LatticeParticle = {
      id: idx + 1,
      symbol: QUBIT_SYMBOLS[phase],
      name: `QNibble 0x${hex} · b${3 - idx}`,
      spinSymbols: QUBIT_SYMBOLS,
      computeKind: 'qubit',
      ix: cx,
      iy: cy,
      iz: cz,
      pol,
      phase,
      basePol: pol,
      vel,
      axis,
      evolution,
      lastChromatic: named && named !== 'gray' ? named : fwdColors[idx],
      trail: [],
    }
    if (idx === 0) {
      p.bondLabel = { partnerId: 2, symbols: [] }
      p.hadronLabel = { memberIds: [1, 2, 3, 4], symbols: [] }
    } else if (idx === 2) {
      p.bondLabel = { partnerId: 4, symbols: [] }
    }
    return p
  })
}

export const CONSTRUCTS: ReadonlyArray<ConstructEntry> = [
  // Physics — Bosons (starting with Higgs!)
  { id: 'higgs', folder: 'physics', group: 'Bosons', label: 'Higgs', symbol: 'H', zoom: 5.6, create: () => singleBoson('H', 'Higgs Boson', 0, 'static', 'gray') },
  { id: 'gluon', folder: 'physics', group: 'Bosons', label: 'Gluon', symbol: 'g', zoom: 5.6, create: () => singleBoson('g', 'Gluon', 0, 'forward', 'red') },
  { id: 'photon', folder: 'physics', group: 'Bosons', label: 'Photon', symbol: 'γ', zoom: 5.6, create: () => singleBoson('γ', 'Photon', 1, 'forward', 'red') },
  { id: 'w-boson', folder: 'physics', group: 'Bosons', label: 'W Boson', symbol: 'W', zoom: 5.6, create: () => singleBoson('W', 'W Boson', 2, 'forward', 'red') },
  { id: 'z-boson', folder: 'physics', group: 'Bosons', label: 'Z Boson', symbol: 'Z', zoom: 5.6, create: () => singleBoson('Z', 'Z Boson', 3, 'forward', 'red') },

  // Physics — Fermions
  { id: 'up', folder: 'physics', group: 'Fermions', label: 'Up', symbol: 'u', zoom: 8.2, create: () => singleFermion(1, 0, 'Up') },
  { id: 'electron', folder: 'physics', group: 'Fermions', label: 'Electron', symbol: 'e', zoom: 8.2, create: () => singleFermion(1, 1, 'Electron') },
  { id: 'down', folder: 'physics', group: 'Fermions', label: 'Down', symbol: 'd', zoom: 8.2, create: () => singleFermion(1, 2, 'Down') },
  { id: 'neutrino', folder: 'physics', group: 'Fermions', label: 'Neutrino', symbol: 'ν', zoom: 8.2, create: () => singleFermion(1, 3, 'Neutrino') },
  { id: 'charm', folder: 'physics', group: 'Fermions', label: 'Charm', symbol: 'ch', zoom: 8.2, create: () => singleFermion(2, 0, 'Charm') },
  { id: 'muon', folder: 'physics', group: 'Fermions', label: 'Muon', symbol: 'μ', zoom: 8.2, create: () => singleFermion(2, 1, 'Muon') },
  { id: 'strange', folder: 'physics', group: 'Fermions', label: 'Strange', symbol: 's', zoom: 8.2, create: () => singleFermion(2, 2, 'Strange') },
  { id: 'top', folder: 'physics', group: 'Fermions', label: 'Top', symbol: 't', zoom: 8.2, create: () => singleFermion(3, 0, 'Top') },
  { id: 'bottom', folder: 'physics', group: 'Fermions', label: 'Bottom', symbol: 'b', zoom: 8.2, create: () => singleFermion(3, 2, 'Bottom') },
  { id: 'vacuum', folder: 'physics', group: 'Fermions', label: 'Vacuum', symbol: 'v', zoom: 8.2, create: () => singleVacuum() },

  // Physics — Hadrons
  { id: 'proton', folder: 'physics', group: 'Hadrons', label: 'Proton', symbol: 'p', zoom: 8.8, create: () => singleHadron(1, 1, 0, 2, ['p', 'β', 'n', 'β⁺'], 'red', 'blue', 'Proton') },
  { id: 'neutron', folder: 'physics', group: 'Hadrons', label: 'Neutron', symbol: 'n', zoom: 8.8, create: () => singleHadron(1, 1, 2, 2, ['p', 'β', 'n', 'β⁺'], 'red', 'blue', 'Neutron') },
  { id: 'pion', folder: 'physics', group: 'Hadrons', label: 'Pion', symbol: 'π⁰', zoom: 8.8, create: () => singleHadron(1, 1, 0, 0, ['π⁰', 'Ps', 'η', '?'], 'green', 'blue', 'Pion') },
  { id: 'kaon', folder: 'physics', group: 'Hadrons', label: 'Kaon', symbol: 'K', zoom: 8.8, create: () => singleHadron(1, 2, 0, 2, ['K', '?', 'D', '?'], 'green', 'red', 'Kaon') },
  { id: 'd-meson', folder: 'physics', group: 'Hadrons', label: 'D Meson', symbol: 'D', zoom: 8.8, create: () => singleHadron(1, 2, 2, 2, ['K', '?', 'D', '?'], 'green', 'red', 'D Meson') },
  { id: 'b-meson', folder: 'physics', group: 'Hadrons', label: 'B Meson', symbol: 'B', zoom: 8.8, create: () => singleHadron(1, 3, 0, 2, ['B', '?', '?', '?'], 'blue', 'red', 'B Meson') },
  { id: 'jpsi', folder: 'physics', group: 'Hadrons', label: 'Charmonium', symbol: 'J/ψ', zoom: 8.8, create: () => singleHadron(2, 2, 0, 0, ['J/ψ', '?', 'φ', '?'], 'blue', 'green', 'Charmonium') },
  { id: 'upsilon', folder: 'physics', group: 'Hadrons', label: 'Upsilon', symbol: 'Υ', zoom: 8.8, create: () => singleHadron(3, 3, 2, 0, ['?', '?', 'Υ', '?'], 'red', 'green', 'Upsilon') },
  { id: 'condensate', folder: 'physics', group: 'Hadrons', label: 'Condensate', symbol: 'Ω', zoom: 8.8, create: () => singleCondensate() },

  // Physics — Nuclei (pure core-only power-of-2 ladder: 8 -> 16 -> 64 bosons)
  { id: 'deuteron', folder: 'physics', group: 'Nuclei', label: 'Deuteron', symbol: '²H', zoom: 9.6, create: () => createDeuteronUniverse() },
  { id: 'helium4', folder: 'physics', group: 'Nuclei', label: 'Helium-4', symbol: '⁴He', zoom: 12.2, create: () => createHelium4Universe() },
  { id: 'oxygen16', folder: 'physics', group: 'Nuclei', label: 'Oxygen-16', symbol: '¹⁶O', zoom: 15.8, create: () => createOxygen16Universe() },

  // Physics — Elements
  { id: 'elements-lineup', folder: 'physics', group: 'Elements', label: 'Elements Lineup', symbol: '¹H·Au', zoom: 112, create: () => createElementsLineupUniverse() },
  { id: 'hydrogen', folder: 'physics', group: 'Elements', label: 'Hydrogen', symbol: '¹H', zoom: 9.6, create: () => createElementsUniverse() },
  { id: 'sodium', folder: 'physics', group: 'Elements', label: 'Sodium', symbol: '²³Na', zoom: 25.5, create: () => createSodiumUniverse() },
  { id: 'platinum', folder: 'physics', group: 'Elements', label: 'Platinum', symbol: '¹⁹⁵Pt', zoom: 56, create: () => createPlatinumUniverse() },
  { id: 'gold', folder: 'physics', group: 'Elements', label: 'Gold', symbol: '¹⁹⁷Au', zoom: 56, create: () => createGoldUniverse() },

  // Compute — Qubits -> QPairs -> QNibbles -> QBytes
  { id: 'qubit-idle', folder: 'compute', group: 'Qubits', label: 'Qubit Neutral', symbol: '-', zoom: 5.6, create: () => singleQubit(1, 'static', 'gray', 'Qubit · Neutral') },
  { id: 'qubit-1', folder: 'compute', group: 'Qubits', label: 'Qubit One', symbol: '1', zoom: 5.6, create: () => singleQubit(0, 'forward', 'red', 'Qubit · One') },
  { id: 'qubit-0', folder: 'compute', group: 'Qubits', label: 'Qubit Zero', symbol: '0', zoom: 5.6, create: () => singleQubit(2, 'backward', 'cyan', 'Qubit · Zero') },
  { id: 'qpair-10', folder: 'compute', group: 'QPairs', label: 'QPair 10', symbol: '10', zoom: 8.2, create: () => singleQPair(0, 2, 'forward', 'red', 'blue', 'QPair 10') },
  { id: 'qpair-11', folder: 'compute', group: 'QPairs', label: 'QPair 11', symbol: '11', zoom: 8.2, create: () => singleQPair(0, 0, 'forward', 'red', 'green', 'QPair 11') },
  { id: 'qpair-1d', folder: 'compute', group: 'QPairs', label: 'QPair 1↓', symbol: '1↓', zoom: 8.2, create: () => singleQPair(0, 1, 'forward', 'green', 'blue', 'QPair 1↓') },
  { id: 'qnibble-4', folder: 'compute', group: 'QNibbles', label: 'QNibble 0x4', symbol: '4', zoom: 8.8, create: () => singleQNibble(0x4, 'red', 'blue') },
  { id: 'qnibble-a', folder: 'compute', group: 'QNibbles', label: 'QNibble 0xA', symbol: 'A', zoom: 8.8, create: () => singleQNibble(0xa, 'green', 'blue') },
  { id: 'qnibble-f', folder: 'compute', group: 'QNibbles', label: 'QNibble 0xF', symbol: 'F', zoom: 8.8, create: () => singleQNibble(0xf, 'blue', 'red') },
  { id: 'qbyte-n', folder: 'compute', group: 'QBytes', label: "QByte 'N'", symbol: 'N', zoom: 9.6, create: () => makeCirculatingQByte(1, 0, 0, 0, 0x4e, 'red', 'blue', 'green', 'blue', "QByte 'N'") },
  { id: 'qbyte-e', folder: 'compute', group: 'QBytes', label: "QByte 'E'", symbol: 'E', zoom: 9.6, create: () => makeCirculatingQByte(1, 0, 0, 0, 0x45, 'green', 'red', 'blue', 'red', "QByte 'E'") },
  { id: 'qbyte-a', folder: 'compute', group: 'QBytes', label: "QByte 'A'", symbol: 'A', zoom: 9.6, create: () => makeCirculatingQByte(1, 0, 0, 0, 0x41, 'blue', 'green', 'red', 'green', "QByte 'A'") },
  { id: 'qbyte-r', folder: 'compute', group: 'QBytes', label: "QByte 'R'", symbol: 'R', zoom: 9.6, create: () => makeCirculatingQByte(1, 0, 0, 0, 0x52, 'red', 'green', 'blue', 'green', "QByte 'R'") },

  // Assembly — Instruction -> Syscall -> Binary
  { id: 'instruction', folder: 'assembly', group: 'ARM64', label: 'Instruction', symbol: 'svc #0x80', zoom: 13.5, create: () => createInstructionUniverse() },
  { id: 'syscall', folder: 'assembly', group: 'ARM64', label: 'Syscall', symbol: 'write', zoom: 19.6, executable: 'syscall', create: () => createSyscallUniverse() },
  { id: 'binary', folder: 'assembly', group: 'ARM64', label: 'Binary', symbol: 'NEAR', zoom: 23.6, executable: 'binary', create: () => createBinaryUniverse() },
]

export const CONSTRUCT_BY_ID = new Map(CONSTRUCTS.map(c => [c.id, c]))
export const DEFAULT_CONSTRUCT_ID = 'up'
