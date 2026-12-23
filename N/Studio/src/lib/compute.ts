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

const QUBIT_SYMBOLS = ['1', '↓', '0', '↑'] as const

type PlaquettePlane = 'yz' | 'xy' | 'xz'

/**
 * 1. Qubits (ψ¹): 5 fundamental qubit states spaced along z:
 *   - 1  (Forward +x, Red orbit):   cycles 1 → ↓ → 0 → ↑
 *   - ↓  (Forward +x, Green orbit): cycles ↓ → 0 → ↑ → 1
 *   - -  (Static ∅, Gray):          permanent Neutral
 *   - 0  (Backward -x, Cyan orbit): cycles 0 → ↑ → 1 → ↓
 *   - ↑  (Backward -x, Yellow):     cycles ↑ → 1 → ↓ → 0
 */
export function createQubitsUniverse(): LatticeParticle[] {
  const specs: ReadonlyArray<{
    id: number
    name: string
    iz: number
    phase: number
    evolution: Evolution
    baseColor: PointColor
  }> = [
    { id: 1, name: 'Qubit · One', iz: -4, phase: 0, evolution: 'forward', baseColor: 'red' },
    { id: 2, name: 'Qubit · Falling', iz: -2, phase: 1, evolution: 'forward', baseColor: 'green' },
    { id: 3, name: 'Qubit · Neutral', iz: 0, phase: 1, evolution: 'static', baseColor: 'gray' },
    { id: 4, name: 'Qubit · Zero', iz: 2, phase: 2, evolution: 'backward', baseColor: 'cyan' },
    { id: 5, name: 'Qubit · Rising', iz: 4, phase: 3, evolution: 'backward', baseColor: 'yellow' },
  ]

  return specs.map(s => {
    const basePol = colorToPol(s.baseColor)
    const pol = s.evolution === 'static' ? basePol : polAtPhase(basePol, s.evolution, s.phase)
    const named = polToNamedColor(pol)
    const fallback: Exclude<PointColor, 'gray'> = s.baseColor === 'gray' ? 'red' : s.baseColor
    return {
      id: s.id,
      symbol: s.evolution === 'static' ? '-' : QUBIT_SYMBOLS[s.phase],
      name: s.name,
      spinSymbols: s.evolution === 'static' ? undefined : QUBIT_SYMBOLS,
      computeKind: 'qubit',
      ix: 0,
      iy: 0,
      iz: s.iz,
      pol,
      phase: s.phase,
      basePol,
      vel: velFromAxisEvolution(s.evolution, 'x'),
      axis: 'x',
      evolution: s.evolution,
      lastChromatic: named && named !== 'gray' ? named : fallback,
      trail: [],
    }
  })
}

function makeQPair(
  baseId: number,
  ix: number,
  iy: number,
  iz: number,
  phase0: number,
  phase1: number,
  evolution: Evolution,
  baseColor0: PointColor,
  baseColor1: PointColor,
  label: string,
): [LatticeParticle, LatticeParticle] {
  const build = (idx: 0 | 1, phase: number, baseColor: PointColor): LatticeParticle => {
    const basePol = colorToPol(baseColor)
    const pol = evolution === 'static' ? basePol : polAtPhase(basePol, evolution, phase)
    const named = polToNamedColor(pol)
    const fallback: Exclude<PointColor, 'gray'> = baseColor === 'gray' ? 'red' : baseColor
    const p: LatticeParticle = {
      id: baseId + idx,
      symbol: evolution === 'static' ? '-' : QUBIT_SYMBOLS[phase],
      name: `${label} · Qubit ${idx + 1}`,
      spinSymbols: evolution === 'static' ? undefined : QUBIT_SYMBOLS,
      computeKind: 'qubit',
      ix,
      iy,
      iz: iz + idx,
      pol,
      phase,
      basePol,
      vel: velFromAxisEvolution(evolution, 'x'),
      axis: 'x',
      evolution,
      lastChromatic: named && named !== 'gray' ? named : fallback,
      trail: [],
    }
    if (idx === 0) {
      p.bondLabel = { partnerId: baseId + 1, symbols: [] }
    }
    return p
  }
  return [build(0, phase0, baseColor0), build(1, phase1, baseColor1)]
}

/**
 * 2. QPairs (ψ²): All 16 dynamic 2-qubit states (4×4 grid of 1, ↓, 0, ↑) + static neutral --:
 *   - Row y = +4: 11, 1↓, 10, 1↑ (Forward +x)
 *   - Row y = +2: ↓1, ↓↓, ↓0, ↓↑ (Forward +x)
 *   - Row y =  0: 01, 0↓, 00, 0↑ (Backward -x)
 *   - Row y = -2: ↑1, ↑↓, ↑0, ↑↑ (Backward -x)
 *   - Row y = -4: --             (Static ∅)
 */
export function createQPairsUniverse(): LatticeParticle[] {
  const out: LatticeParticle[] = []
  let id = 1
  const yRows = [4, 2, 0, -2] as const
  const zSlots = [-5, -2, 1, 4] as const
  const fwdPalettes: ReadonlyArray<[PointColor, PointColor]> = [
    ['red', 'green'],
    ['green', 'blue'],
    ['blue', 'red'],
    ['red', 'blue'],
  ]
  const bwdPalettes: ReadonlyArray<[PointColor, PointColor]> = [
    ['cyan', 'magenta'],
    ['magenta', 'yellow'],
    ['yellow', 'cyan'],
    ['cyan', 'yellow'],
  ]

  for (let row = 0; row < 4; row++) {
    const ev: Evolution = row < 2 ? 'forward' : 'backward'
    const pal = ev === 'forward' ? fwdPalettes : bwdPalettes
    for (let col = 0; col < 4; col++) {
      const [c0, c1] = pal[(row + col) % pal.length]
      const label = `QPair ${QUBIT_SYMBOLS[row]}${QUBIT_SYMBOLS[col]}`
      out.push(...makeQPair(id, 0, yRows[row], zSlots[col], row, col, ev, c0, c1, label))
      id += 2
    }
  }

  // Static neutral pair --
  out.push(...makeQPair(id, 0, -4, 0, 1, 1, 'static', 'gray', 'gray', 'QPair --'))
  return out
}

/**
 * Build one 4-qubit circulating QNibble (2×2 plaquette, static in space) encoding hex value 0..15.
 * Bits (b3, b2, b1, b0) sit on cyclic corners C0..C3: bit 1 -> phase 0, bit 0 -> phase 2.
 * Each tick rotates the 4 qubits around the 2×2 square and cycles: hex -> ± -> ~hex -> ± -> hex.
 */
function makeCirculatingQNibble(
  baseId: number,
  ix: number,
  iy: number,
  iz: number,
  nibbleValue: number,
  plane: PlaquettePlane,
  circulation: 1 | -1,
  baseColor1: 'red' | 'green' | 'blue',
  baseColor2: 'red' | 'green' | 'blue',
  prefix: string,
): LatticeParticle[] {
  const [uAxis, vAxis]: [LatticeAxis, LatticeAxis] =
    plane === 'yz' ? ['z', 'y'] : plane === 'xy' ? ['x', 'y'] : ['z', 'x']

  const offsetCoord = (du: number, dv: number): [number, number, number] => {
    if (plane === 'yz') return [ix, iy + dv, iz + du]
    if (plane === 'xy') return [ix + du, iy + dv, iz]
    return [ix + dv, iy, iz + du]
  }

  const coords: Array<[number, number, number]> = [
    offsetCoord(0, 0),
    offsetCoord(1, 0),
    offsetCoord(1, 1),
    offsetCoord(0, 1),
  ]

  const legDefs: ReadonlyArray<{ axis: LatticeAxis; evolution: Exclude<Evolution, 'static'> }> =
    circulation === 1
      ? [
          { axis: uAxis, evolution: 'forward' },
          { axis: vAxis, evolution: 'forward' },
          { axis: uAxis, evolution: 'backward' },
          { axis: vAxis, evolution: 'backward' },
        ]
      : [
          { axis: vAxis, evolution: 'forward' },
          { axis: uAxis, evolution: 'backward' },
          { axis: vAxis, evolution: 'backward' },
          { axis: uAxis, evolution: 'forward' },
        ]

  const bits = [
    (nibbleValue >> 3) & 1,
    (nibbleValue >> 2) & 1,
    (nibbleValue >> 1) & 1,
    nibbleValue & 1,
  ] as const
  const phases = bits.map(b => (b === 1 ? 0 : 2))
  const fwdColors = [baseColor1, baseColor1, baseColor2, baseColor2] as const
  const memberIds = [baseId, baseId + 1, baseId + 2, baseId + 3] as const

  return coords.map(([cx, cy, cz], idx) => {
    const phase = phases[idx]
    const { axis, evolution } = legDefs[idx]
    const vel = velFromAxisEvolution(evolution, axis)
    const mappedBase = mapColorForEvolution(fwdColors[idx], fwdColors[idx], evolution)
    const basePol = colorToPol(mappedBase.color)
    const pol = polAtPhase(basePol, evolution, phase)
    const named = polToNamedColor(pol)
    const lastChromatic: Exclude<PointColor, 'gray'> =
      named && named !== 'gray' ? named : mappedBase.lastChromatic

    const p: LatticeParticle = {
      id: baseId + idx,
      symbol: QUBIT_SYMBOLS[phase],
      name: `${prefix} · b${3 - idx}`,
      spinSymbols: QUBIT_SYMBOLS,
      computeKind: 'qubit',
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
      p.bondLabel = { partnerId: baseId + 1, symbols: [] }
      p.hadronLabel = { memberIds, symbols: [] }
    } else if (idx === 2) {
      p.bondLabel = { partnerId: baseId + 3, symbols: [] }
    }
    return p
  })
}

function makeStaticQNibble(baseId: number, ix: number, iy: number, iz: number): LatticeParticle[] {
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
    const p: LatticeParticle = {
      id: baseId + idx,
      symbol: '-',
      name: `Neutral QNibble · b${3 - idx}`,
      computeKind: 'qubit',
      ix: cx,
      iy: cy,
      iz: cz,
      pol: gray,
      phase: 1,
      basePol: gray,
      vel,
      axis: 'x',
      evolution: 'static',
      lastChromatic: 'red',
      trail: [],
    }
    if (idx === 0) {
      p.bondLabel = { partnerId: baseId + 1, symbols: [] }
      p.hadronLabel = { memberIds, symbols: [] }
    } else if (idx === 2) {
      p.bondLabel = { partnerId: baseId + 3, symbols: [] }
    }
    return p
  })
}

/**
 * 3. QNibbles (ψ⁴): All 16 Hex nibbles (0..F) as circulating 2×2 squares + 1 static ± nibble:
 *   - 4×4 hex matrix in y–z plane (y ∈ {+6, +3, 0, -3}, z ∈ {-5, -2, +1, +4})
 *   - Static superposition nibble ± below at (0, -6, 0)
 */
export function createQNibblesUniverse(): LatticeParticle[] {
  const out: LatticeParticle[] = []
  let id = 1
  const yRows = [6, 3, 0, -3] as const
  const zCols = [-5, -2, 1, 4] as const
  const palettes: ReadonlyArray<['red' | 'green' | 'blue', 'red' | 'green' | 'blue']> = [
    ['red', 'blue'],
    ['green', 'blue'],
    ['blue', 'red'],
    ['green', 'red'],
  ]

  for (let row = 0; row < 4; row++) {
    for (let col = 0; col < 4; col++) {
      const val = row * 4 + col
      const [c1, c2] = palettes[(row + col) % palettes.length]
      const circ: 1 | -1 = (row + col) % 2 === 0 ? 1 : -1
      const hex = val.toString(16).toUpperCase()
      out.push(
        ...makeCirculatingQNibble(
          id,
          0,
          yRows[row],
          zCols[col],
          val,
          'yz',
          circ,
          c1,
          c2,
          `QNibble 0x${hex}`,
        ),
      )
      id += 4
    }
  }

  out.push(...makeStaticQNibble(id, 0, -6, 0))
  return out
}

export function makeCirculatingQByte(
  baseId: number,
  ix: number,
  iy: number,
  iz: number,
  byteVal: number,
  c1: 'red' | 'green' | 'blue',
  c2: 'red' | 'green' | 'blue',
  c3: 'red' | 'green' | 'blue',
  c4: 'red' | 'green' | 'blue',
  label: string,
): LatticeParticle[] {
  const hi = (byteVal >> 4) & 0xf
  const lo = byteVal & 0xf
  const hiParticles = makeCirculatingQNibble(baseId, ix, iy, iz, hi, 'yz', 1, c1, c2, `${label} · Hi`)
  const loParticles = makeCirculatingQNibble(baseId + 4, ix + 1, iy, iz, lo, 'yz', -1, c3, c4, `${label} · Lo`)
  const allIds = [
    baseId,
    baseId + 1,
    baseId + 2,
    baseId + 3,
    baseId + 4,
    baseId + 5,
    baseId + 6,
    baseId + 7,
  ] as const
  hiParticles[0].elementLabel = { memberIds: allIds, symbols: [] }
  return [...hiParticles, ...loParticles]
}

function makeStaticQByte(baseId: number, ix: number, iy: number, iz: number): LatticeParticle[] {
  const hi = makeStaticQNibble(baseId, ix, iy, iz)
  const lo = makeStaticQNibble(baseId + 4, ix + 1, iy, iz)
  const allIds = [
    baseId,
    baseId + 1,
    baseId + 2,
    baseId + 3,
    baseId + 4,
    baseId + 5,
    baseId + 6,
    baseId + 7,
  ] as const
  hi[0].elementLabel = { memberIds: allIds, symbols: [] }
  return [...hi, ...lo]
}

/**
 * 4. QBytes (ψ⁸): Real UTF-8 bytes ("NEAR") as 4 circulating 2×2×2 cubes + 1 static ± QByte.
 * Each QByte stays static in space while cycling: char -> ± -> ~byte -> ± -> char.
 * Zooming in unpacks every cube: QByte -> 2 QNibbles (hex) -> 4 QPairs (2-bit) -> 8 Qubits (1/±/0).
 */
export function createQBytesUniverse(): LatticeParticle[] {
  const out: LatticeParticle[] = []
  let id = 1

  const chars: ReadonlyArray<{
    ch: string
    iz: number
    colors: ['red' | 'green' | 'blue', 'red' | 'green' | 'blue', 'red' | 'green' | 'blue', 'red' | 'green' | 'blue']
  }> = [
    { ch: 'N', iz: -5, colors: ['red', 'blue', 'green', 'blue'] },
    { ch: 'E', iz: -2, colors: ['green', 'red', 'blue', 'red'] },
    { ch: 'A', iz: 1, colors: ['blue', 'green', 'red', 'green'] },
    { ch: 'R', iz: 4, colors: ['red', 'green', 'blue', 'green'] },
  ]

  for (const item of chars) {
    const code = item.ch.charCodeAt(0)
    const [c1, c2, c3, c4] = item.colors
    out.push(...makeCirculatingQByte(id, 0, 1, item.iz, code, c1, c2, c3, c4, `QByte '${item.ch}'`))
    id += 8
  }

  // Static superposition QByte ± below
  out.push(...makeStaticQByte(id, 0, -3, 0))
  return out
}
