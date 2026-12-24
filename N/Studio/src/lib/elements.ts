import {
  polToNamedColor,
  velFromAxisEvolution,
  type Evolution,
  type LatticeAxis,
  type LatticeParticle,
  type PointColor,
  type Vec3T,
} from '@/components/PointSandbox'
import { nuclideSymbol, PERIODIC_ELEMENT_BY_Z, toSuperscript } from '@/lib/periodic-table'

const SPIN_SYMBOLS = ['g', 'γ', 'W', 'Z'] as const
const GEN1_SYMBOLS = ['u', 'e', 'd', 'ν'] as const
const PROTON_SYMBOLS = ['p', 'β', 'n', 'β⁺'] as const
const HYDROGEN_SYMBOLS = ['¹H', 'βn', 'nβ⁺', 'β⁺p'] as const
const DEUTERON_SYMBOLS = ['²H', 'ββ⁺', '²H′', 'β⁺β'] as const
const HELIUM4_SYMBOLS = ['⁴He', '⁴β', '⁴He′', '⁴β⁺'] as const
const OXYGEN16_SYMBOLS = ['¹⁶O', '¹⁶β', '¹⁶O′', '¹⁶β⁺'] as const
const SODIUM_SYMBOLS = ['²³Na', '²³β', '²³Mg', '²³β⁺'] as const
const PLATINUM_SYMBOLS = ['¹⁹⁵Pt', '¹⁹⁵β', '¹⁹⁵Pt*', '¹⁹⁵β⁺'] as const
const GOLD_SYMBOLS = ['¹⁹⁷Au', '¹⁹⁷β', '¹⁹⁷Au*', '¹⁹⁷β⁺'] as const

export const ELEMENT_NAMES: Record<string, string> = {
  '¹H': 'Hydrogen',
  βn: 'Beta · Neutron',
  'nβ⁺': 'Neutron · Positron',
  'β⁺p': 'Positron · Proton',
  '²H': 'Deuteron',
  'ββ⁺': 'Beta · Positron',
  '²H′': 'Deuteron (Swap)',
  'β⁺β': 'Positron · Beta',
  '⁴He': 'Helium-4 (Alpha)',
  '⁴β': 'Alpha · β-Phase',
  '⁴He′': 'Helium-4 (Swap)',
  '⁴β⁺': 'Alpha · β⁺-Phase',
  '¹⁶O': 'Oxygen-16 Core',
  '¹⁶β': 'Oxygen-16 · β-Phase',
  '¹⁶O′': 'Oxygen-16 (Swap)',
  '¹⁶β⁺': 'Oxygen-16 · β⁺-Phase',
  '²³Na': 'Sodium-23 (Not Shitty)',
  '²³β': 'Sodium · β-Phase',
  '²³Mg': 'Magnesium-23 (Mirror)',
  '²³β⁺': 'Sodium · β⁺-Phase',
  '¹⁹⁵Pt': 'Platinum-195',
  '¹⁹⁵β': 'Platinum · β-Phase',
  '¹⁹⁵Pt*': 'Platinum · Mirror Core',
  '¹⁹⁵β⁺': 'Platinum · β⁺-Phase',
  '¹⁹⁷Au': 'Gold-197',
  '¹⁹⁷β': 'Gold · β-Phase',
  '¹⁹⁷Au*': 'Gold · Mirror Core',
  '¹⁹⁷β⁺': 'Gold · β⁺-Phase',
}

/**
 * Hydrogen (¹H = p + β):
 * Two counter-rotating 2×2 Hadron plaquettes stacked along x to form a static 2×2×2 cube:
 *   - Back face  (x = 0, y–z plane, circulation +1): Proton p = u + d [cycles p → β → n → β⁺]
 *   - Front face (x = 1, y–z plane, circulation -1): Beta   β = e + ν [cycles β → n → β⁺ → p]
 *   - Whole 2×2×2 cube stays static in space (net velocity = 0) while cycling ¹H → βn → nβ⁺ → β⁺p
 */
export function createElementsUniverse(): LatticeParticle[] {
  const hadronSpecs: ReadonlyArray<{
    ix: number
    k: number
    circulation: 1 | -1
    baseColor1: 'red' | 'green' | 'blue'
    baseColor2: 'red' | 'green' | 'blue'
    hadronName: string
  }> = [
    { ix: 0, k: 0, circulation: 1, baseColor1: 'red', baseColor2: 'blue', hadronName: 'Proton' },
    { ix: 1, k: 1, circulation: -1, baseColor1: 'green', baseColor2: 'blue', hadronName: 'Beta' },
  ]

  const allMemberIds = [1, 2, 3, 4, 5, 6, 7, 8] as const
  const out: LatticeParticle[] = []
  let id = 1

  for (let hIdx = 0; hIdx < hadronSpecs.length; hIdx++) {
    const spec = hadronSpecs[hIdx]
    const p1a = spec.k % 4
    const p1b = (p1a + 1) % 4
    const p2a = (p1a + 2) % 4
    const p2b = (p2a + 1) % 4

    // Cyclic corners around y–z plane: C0=(0,0), C1=(0,1), C2=(1,1), C3=(1,0)
    const coords: Array<[number, number, number]> = [
      [spec.ix, 0, 0],
      [spec.ix, 0, 1],
      [spec.ix, 1, 1],
      [spec.ix, 1, 0],
    ]
    const legDefs: ReadonlyArray<{ axis: LatticeAxis; evolution: Exclude<Evolution, 'static'> }> =
      spec.circulation === 1
        ? [
            { axis: 'z', evolution: 'forward' },
            { axis: 'y', evolution: 'forward' },
            { axis: 'z', evolution: 'backward' },
            { axis: 'y', evolution: 'backward' },
          ]
        : [
            { axis: 'y', evolution: 'forward' },
            { axis: 'z', evolution: 'backward' },
            { axis: 'y', evolution: 'backward' },
            { axis: 'z', evolution: 'forward' },
          ]

    const phases = [p1a, p1b, p2a, p2b] as const
    const fwdColors = [spec.baseColor1, spec.baseColor1, spec.baseColor2, spec.baseColor2] as const
    const hadronMemberIds = [id, id + 1, id + 2, id + 3] as const

    for (let idx = 0; idx < 4; idx++) {
      const [cx, cy, cz] = coords[idx]
      const phase = phases[idx]
      const { axis, evolution } = legDefs[idx]
      const vel = velFromAxisEvolution(evolution, axis)
      // Align polarization tangent to the closed 2×2 plaquette edge so both counter-rotating faces circulate stably
      const pol: Vec3T = [...vel]
      const basePol: Vec3T = [...vel]
      const named = polToNamedColor(pol)
      const lastChromatic: Exclude<PointColor, 'gray'> =
        named && named !== 'gray' ? named : fwdColors[idx]

      const particle: LatticeParticle = {
        id: id + idx,
        symbol: SPIN_SYMBOLS[phase],
        name: `Hydrogen · ${spec.hadronName} · Boson ${idx + 1}`,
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
        particle.bondLabel = { partnerId: id + 1, symbols: GEN1_SYMBOLS }
        particle.hadronLabel = { memberIds: hadronMemberIds, symbols: PROTON_SYMBOLS }
        if (hIdx === 0) {
          particle.elementLabel = { memberIds: allMemberIds, symbols: HYDROGEN_SYMBOLS }
        }
      } else if (idx === 2) {
        particle.bondLabel = { partnerId: id + 3, symbols: GEN1_SYMBOLS }
      }

      out.push(particle)
    }

    id += 4
  }

  return out
}

function appendPlaquette(
  out: LatticeParticle[],
  startId: number,
  ix: number,
  iy0: number,
  iz0: number,
  k: number,
  circulation: 1 | -1,
  labelPrefix: string,
  baseColor1: 'red' | 'green' | 'blue',
  baseColor2: 'red' | 'green' | 'blue',
  elementMemberIds?: readonly number[],
  elementSymbols?: readonly string[],
): number {
  const p1a = ((k % 4) + 4) % 4
  const p1b = (p1a + 1) % 4
  const p2a = (p1a + 2) % 4
  const p2b = (p2a + 1) % 4

  const coords: Array<[number, number, number]> = [
    [ix, iy0, iz0],
    [ix, iy0, iz0 + 1],
    [ix, iy0 + 1, iz0 + 1],
    [ix, iy0 + 1, iz0],
  ]
  const legDefs: ReadonlyArray<{ axis: LatticeAxis; evolution: Exclude<Evolution, 'static'> }> =
    circulation === 1
      ? [
          { axis: 'z', evolution: 'forward' },
          { axis: 'y', evolution: 'forward' },
          { axis: 'z', evolution: 'backward' },
          { axis: 'y', evolution: 'backward' },
        ]
      : [
          { axis: 'y', evolution: 'forward' },
          { axis: 'z', evolution: 'backward' },
          { axis: 'y', evolution: 'backward' },
          { axis: 'z', evolution: 'forward' },
        ]

  const phases = [p1a, p1b, p2a, p2b] as const
  const fwdColors = [baseColor1, baseColor1, baseColor2, baseColor2] as const
  const hadronMemberIds = [startId, startId + 1, startId + 2, startId + 3] as const

  for (let idx = 0; idx < 4; idx++) {
    const [cx, cy, cz] = coords[idx]
    const phase = phases[idx]
    const { axis, evolution } = legDefs[idx]
    const vel = velFromAxisEvolution(evolution, axis)
    const pol: Vec3T = [...vel]
    const basePol: Vec3T = [...vel]
    const named = polToNamedColor(pol)
    const lastChromatic: Exclude<PointColor, 'gray'> =
      named && named !== 'gray' ? named : fwdColors[idx]

    const particle: LatticeParticle = {
      id: startId + idx,
      symbol: SPIN_SYMBOLS[phase],
      name: `${labelPrefix} · Boson ${idx + 1}`,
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
      particle.bondLabel = { partnerId: startId + 1, symbols: GEN1_SYMBOLS }
      particle.hadronLabel = { memberIds: hadronMemberIds, symbols: PROTON_SYMBOLS }
      if (elementMemberIds && elementSymbols) {
        particle.elementLabel = { memberIds: elementMemberIds, symbols: elementSymbols }
      }
    } else if (idx === 2) {
      particle.bondLabel = { partnerId: startId + 3, symbols: GEN1_SYMBOLS }
    }

    out.push(particle)
  }

  return startId + 4
}

/**
 * Sodium-23 (²³Na: 11 Protons + 12 Neutrons + 11 Beta shells in 2, 8, 1 configuration):
 * - Dense spherical 23-nucleon nucleus centered at (0, 0.5, 0.5): 11 p (k=0) + 12 n (k=2), 92 bosons
 * - Shell 1 (1s²): 2 β plaquettes along ±x at (±6, 0, 0)
 * - Shell 2 (2s² 2p⁶ Neon core): 8 β plaquettes at the 8 cube corners (±5, ±5, ±5)
 * - Shell 3 (3s¹ lone reactive valence electron): 1 β plaquette out on +x at (+12, 0, 0)
 * All 34 plaquettes (136 bosons) are strictly disjoint closed 4-cycles with exact period 4 and zero collisions.
 */
export function createSodiumUniverse(): LatticeParticle[] {
  const nucleusSlots: ReadonlyArray<[number, number, number]> = [
    [-3, 0, 0],
    [-2, 0, 0],
    [-1, -2, 0],
    [-1, 0, -2],
    [-1, 0, 0],
    [-1, 0, 2],
    [-1, 2, 0],
    [0, -2, -2],
    [0, -2, 0],
    [0, -2, 2],
    [0, 0, -2],
    [0, 0, 0],
    [0, 0, 2],
    [0, 2, -2],
    [0, 2, 0],
    [0, 2, 2],
    [1, -2, 0],
    [1, 0, -2],
    [1, 0, 0],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 0],
    [3, 0, 0],
  ]

  // Put a Proton (k=0) first so the nucleus elementLabel phase starts cleanly at 0 (²³Na),
  // while keeping exact counts: 11 Protons (k=0) + 12 Neutrons (k=2).
  const protonIndices = new Set([0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20])
  const nucleusMemberIds = Array.from({ length: nucleusSlots.length * 4 }, (_, i) => i + 1)

  const out: LatticeParticle[] = []
  let id = 1

  for (let i = 0; i < nucleusSlots.length; i++) {
    const [ix, iy0, iz0] = nucleusSlots[i]
    const isProton = protonIndices.has(i)
    const circulation: 1 | -1 = i % 2 === 0 ? 1 : -1
    id = appendPlaquette(
      out,
      id,
      ix,
      iy0,
      iz0,
      isProton ? 0 : 2,
      circulation,
      isProton ? `²³Na · Proton` : `²³Na · Neutron`,
      isProton ? 'red' : 'blue',
      isProton ? 'blue' : 'red',
      i === 0 ? nucleusMemberIds : undefined,
      i === 0 ? SODIUM_SYMBOLS : undefined,
    )
  }

  // Electron shells (2, 8, 1): 11 β plaquettes (k = 1) cleanly separated from the nucleus and each other
  const shellSlots: ReadonlyArray<{ coord: [number, number, number]; shell: string; circ: 1 | -1 }> = [
    // Shell 1: 1s² (2)
    { coord: [-6, 0, 0], shell: '1s²', circ: 1 },
    { coord: [6, 0, 0], shell: '1s²', circ: -1 },
    // Shell 2: 2s² 2p⁶ Neon core (8 cube corners, symmetric around (0, 0.5, 0.5))
    { coord: [-5, -5, -5], shell: '2s²2p⁶', circ: 1 },
    { coord: [-5, -5, 5], shell: '2s²2p⁶', circ: -1 },
    { coord: [-5, 5, -5], shell: '2s²2p⁶', circ: -1 },
    { coord: [-5, 5, 5], shell: '2s²2p⁶', circ: 1 },
    { coord: [5, -5, -5], shell: '2s²2p⁶', circ: -1 },
    { coord: [5, -5, 5], shell: '2s²2p⁶', circ: 1 },
    { coord: [5, 5, -5], shell: '2s²2p⁶', circ: 1 },
    { coord: [5, 5, 5], shell: '2s²2p⁶', circ: -1 },
    // Shell 3: 3s¹ lone reactive valence electron
    { coord: [12, 0, 0], shell: '3s¹', circ: 1 },
  ]

  for (const s of shellSlots) {
    id = appendPlaquette(
      out,
      id,
      s.coord[0],
      s.coord[1],
      s.coord[2],
      1,
      s.circ,
      `²³Na · ${s.shell} β`,
      'green',
      'blue',
    )
  }

  return out
}

function pickSphericalNucleusSlots(nucleonCount: number): Array<[number, number, number]> {
  const candidates: Array<{ ix: number; jy: number; jz: number; r2: number }> = []
  const maxX = Math.ceil(Math.cbrt(nucleonCount * 3)) + 2
  const maxJ = Math.ceil(maxX / 2) + 1
  for (let ix = -maxX; ix <= maxX; ix++) {
    for (let jy = -maxJ; jy <= maxJ; jy++) {
      for (let jz = -maxJ; jz <= maxJ; jz++) {
        const dy = 2 * jy
        const dz = 2 * jz
        candidates.push({ ix, jy, jz, r2: ix * ix + dy * dy + dz * dz })
      }
    }
  }
  candidates.sort((a, b) => a.r2 - b.r2 || Math.abs(a.ix) - Math.abs(b.ix) || Math.abs(a.jy) - Math.abs(b.jy) || a.ix - b.ix || a.jy - b.jy || a.jz - b.jz)
  return candidates.slice(0, nucleonCount).map(c => [c.ix, c.jy * 2, c.jz * 2])
}

function placeDisjointShellPlaquettes(
  occupiedWithHalo: Set<string>,
  shells: ReadonlyArray<{ count: number; radius: number; label: string }>,
): Array<{ coord: [number, number, number]; shell: string; circ: 1 | -1 }> {
  const key = (x: number, y: number, z: number) => `${x},${y},${z}`
  const canPlace = (ix: number, iy0: number, iz0: number): boolean => {
    for (let dy = 0; dy <= 1; dy++) {
      for (let dz = 0; dz <= 1; dz++) {
        if (occupiedWithHalo.has(key(ix, iy0 + dy, iz0 + dz))) return false
      }
    }
    return true
  }
  const reserveWithHalo = (ix: number, iy0: number, iz0: number) => {
    for (let dx = -1; dx <= 1; dx++) {
      for (let dy = -1; dy <= 2; dy++) {
        for (let dz = -1; dz <= 2; dz++) {
          // Strict Manhattan distance <= 1 halo around every corner of the 2x2 plaquette
          const mdy = dy < 0 ? -dy : dy > 1 ? dy - 1 : 0
          const mdz = dz < 0 ? -dz : dz > 1 ? dz - 1 : 0
          if (Math.abs(dx) + mdy + mdz <= 1) {
            occupiedWithHalo.add(key(ix + dx, iy0 + dy, iz0 + dz))
          }
        }
      }
    }
  }

  const placed: Array<{ coord: [number, number, number]; shell: string; circ: 1 | -1 }> = []
  const goldenAngle = Math.PI * (3 - Math.sqrt(5))
  let globalIdx = 0

  for (let sIdx = 0; sIdx < shells.length; sIdx++) {
    const sh = shells[sIdx]
    for (let i = 0; i < sh.count; i++) {
      let tx: number
      let ty: number
      let tz: number
      if (sh.count === 1) {
        tx = Math.round(sh.radius)
        ty = 0
        tz = 0
      } else if (sh.count === 2) {
        tx = i === 0 ? -Math.round(sh.radius) : Math.round(sh.radius)
        ty = 0
        tz = 0
      } else {
        const yUnit = 1 - ((i + 0.5) / sh.count) * 2
        const ringR = Math.sqrt(Math.max(0, 1 - yUnit * yUnit))
        const theta = goldenAngle * (i + sIdx * 7)
        tx = Math.round(Math.cos(theta) * ringR * sh.radius)
        ty = Math.round(yUnit * sh.radius)
        tz = Math.round(Math.sin(theta) * ringR * sh.radius)
      }

      let found: [number, number, number] | null = null
      if (canPlace(tx, ty, tz)) {
        found = [tx, ty, tz]
      } else {
        outer: for (let rad = 1; rad <= 12; rad++) {
          for (let dx = -rad; dx <= rad; dx++) {
            for (let dy = -rad; dy <= rad; dy++) {
              for (let dz = -rad; dz <= rad; dz++) {
                if (Math.max(Math.abs(dx), Math.abs(dy), Math.abs(dz)) !== rad) continue
                if (canPlace(tx + dx, ty + dy, tz + dz)) {
                  found = [tx + dx, ty + dy, tz + dz]
                  break outer
                }
              }
            }
          }
        }
      }

      if (found) {
        reserveWithHalo(found[0], found[1], found[2])
        placed.push({ coord: found, shell: sh.label, circ: globalIdx % 2 === 0 ? 1 : -1 })
        globalIdx++
      }
    }
  }

  return placed
}

function buildHeavyAtom(
  protons: number,
  neutrons: number,
  shells: ReadonlyArray<{ count: number; radius: number; label: string }>,
  symbols: readonly string[],
  shortLabel: string,
): LatticeParticle[] {
  const totalNucleons = protons + neutrons
  const nucleusSlots = pickSphericalNucleusSlots(totalNucleons)
  const occupiedWithHalo = new Set<string>()
  const key = (x: number, y: number, z: number) => `${x},${y},${z}`
  for (const [ix, iy0, iz0] of nucleusSlots) {
    for (let dx = -1; dx <= 1; dx++) {
      for (let dy = -1; dy <= 2; dy++) {
        for (let dz = -1; dz <= 2; dz++) {
          const mdy = dy < 0 ? -dy : dy > 1 ? dy - 1 : 0
          const mdz = dz < 0 ? -dz : dz > 1 ? dz - 1 : 0
          if (Math.abs(dx) + mdy + mdz <= 1) {
            occupiedWithHalo.add(key(ix + dx, iy0 + dy, iz0 + dz))
          }
        }
      }
    }
  }

  const nucleusMemberIds = Array.from({ length: totalNucleons * 4 }, (_, i) => i + 1)
  const out: LatticeParticle[] = []
  let id = 1
  let pPlaced = 0

  for (let i = 0; i < totalNucleons; i++) {
    const [ix, iy0, iz0] = nucleusSlots[i]
    // Always make i=0 a Proton (k=0) so elementLabel starts at phase 0, then interleave remaining protons evenly
    const shouldBeProton =
      i === 0 ||
      (pPlaced < protons && Math.floor(((i + 1) * protons) / totalNucleons) > pPlaced)
    if (shouldBeProton) pPlaced++
    id = appendPlaquette(
      out,
      id,
      ix,
      iy0,
      iz0,
      shouldBeProton ? 0 : 2,
      i % 2 === 0 ? 1 : -1,
      shouldBeProton ? `${shortLabel} · Proton` : `${shortLabel} · Neutron`,
      shouldBeProton ? 'red' : 'blue',
      shouldBeProton ? 'blue' : 'red',
      i === 0 ? nucleusMemberIds : undefined,
      i === 0 ? symbols : undefined,
    )
  }

  const shellPlaquettes = placeDisjointShellPlaquettes(occupiedWithHalo, shells)
  for (const s of shellPlaquettes) {
    id = appendPlaquette(
      out,
      id,
      s.coord[0],
      s.coord[1],
      s.coord[2],
      1,
      s.circ,
      `${shortLabel} · ${s.shell} β`,
      'green',
      'blue',
    )
  }

  return out
}

/**
 * Platinum-195 (¹⁹⁵Pt: 78 Protons + 117 Neutrons + 78 Beta shells in 2, 8, 18, 32, 17, 1).
 * 273 strictly disjoint closed 4-cycles (1,092 bosons), exact period 4, zero collisions.
 */
export function createPlatinumUniverse(): LatticeParticle[] {
  return buildHeavyAtom(
    78,
    117,
    [
      { count: 2, radius: 9.5, label: '1s²' },
      { count: 8, radius: 13, label: '2s²2p⁶' },
      { count: 18, radius: 16.5, label: '3s²3p⁶3d¹⁰' },
      { count: 32, radius: 20.5, label: '4s²4p⁶4d¹⁰4f¹⁴' },
      { count: 17, radius: 24.5, label: '5s²5p⁶5d⁹' },
      { count: 1, radius: 28, label: '6s¹' },
    ],
    PLATINUM_SYMBOLS,
    '¹⁹⁵Pt',
  )
}

/**
 * Gold-197 (¹⁹⁷Au: 79 Protons + 118 Neutrons + 79 Beta shells in 2, 8, 18, 32, 18, 1).
 * 276 strictly disjoint closed 4-cycles (1,104 bosons), exact period 4, zero collisions.
 */
export function createGoldUniverse(): LatticeParticle[] {
  return buildHeavyAtom(
    79,
    118,
    [
      { count: 2, radius: 9.5, label: '1s²' },
      { count: 8, radius: 13, label: '2s²2p⁶' },
      { count: 18, radius: 16.5, label: '3s²3p⁶3d¹⁰' },
      { count: 32, radius: 20.5, label: '4s²4p⁶4d¹⁰4f¹⁴' },
      { count: 18, radius: 24.5, label: '5s²5p⁶5d¹⁰' },
      { count: 1, radius: 28, label: '6s¹' },
    ],
    GOLD_SYMBOLS,
    '¹⁹⁷Au',
  )
}

function shiftAndReindex(particles: LatticeParticle[], dx: number, idOffset: number): LatticeParticle[] {
  return particles.map(p => ({
    ...p,
    id: p.id + idOffset,
    ix: p.ix + dx,
    bondLabel: p.bondLabel ? { ...p.bondLabel, partnerId: p.bondLabel.partnerId + idOffset } : undefined,
    hadronLabel: p.hadronLabel
      ? { ...p.hadronLabel, memberIds: p.hadronLabel.memberIds.map(id => id + idOffset) }
      : undefined,
    elementLabel: p.elementLabel
      ? { ...p.elementLabel, memberIds: p.elementLabel.memberIds.map(id => id + idOffset) }
      : undefined,
  }))
}

/**
 * Deuteron Nucleus (²H = 1p + 1n):
 * Exact 2³ = 8-boson solid 2×2×2 core (no floating electron shells).
 * Back face x=0: Proton p (k=0, +1); Front face x=1: Neutron n (k=2, -1).
 */
export function createDeuteronUniverse(): LatticeParticle[] {
  const memberIds = [1, 2, 3, 4, 5, 6, 7, 8] as const
  const out: LatticeParticle[] = []
  let id = 1
  id = appendPlaquette(out, id, 0, 0, 0, 0, 1, '²H · Proton', 'red', 'blue', memberIds, DEUTERON_SYMBOLS)
  appendPlaquette(out, id, 1, 0, 0, 2, -1, '²H · Neutron', 'blue', 'red')
  return out
}

/**
 * Helium-4 Alpha Nucleus (⁴He = 2p + 2n):
 * Exact 2⁴ = 16-boson solid 2×4×2 core arranged in a 2×2 checkerboard of nucleons
 * so every proton touches both neutrons directly.
 */
export function createHelium4Universe(): LatticeParticle[] {
  const slots: ReadonlyArray<{ ix: number; iy0: number; iz0: number; isProton: boolean; circ: 1 | -1 }> = [
    { ix: 0, iy0: -1, iz0: 0, isProton: true, circ: 1 },
    { ix: 1, iy0: -1, iz0: 0, isProton: false, circ: -1 },
    { ix: 0, iy0: 1, iz0: 0, isProton: false, circ: -1 },
    { ix: 1, iy0: 1, iz0: 0, isProton: true, circ: 1 },
  ]
  const memberIds = Array.from({ length: 16 }, (_, i) => i + 1)
  const out: LatticeParticle[] = []
  let id = 1
  for (let i = 0; i < slots.length; i++) {
    const s = slots[i]
    id = appendPlaquette(
      out,
      id,
      s.ix,
      s.iy0,
      s.iz0,
      s.isProton ? 0 : 2,
      s.circ,
      s.isProton ? '⁴He · Proton' : '⁴He · Neutron',
      s.isProton ? 'red' : 'blue',
      s.isProton ? 'blue' : 'red',
      i === 0 ? memberIds : undefined,
      i === 0 ? HELIUM4_SYMBOLS : undefined,
    )
  }
  return out
}

/**
 * Oxygen-16 Nucleus (¹⁶O = 8p + 8n = 4α):
 * Exact 2⁶ = 64-boson solid 4×4×4 cube ([-1..2]³) with 3D checkerboard p/n pairing
 * so every proton is surrounded by neutrons and vice versa.
 */
export function createOxygen16Universe(): LatticeParticle[] {
  const slots: Array<{ ix: number; iy0: number; iz0: number; isProton: boolean; circ: 1 | -1 }> = []
  for (let ix = -1; ix <= 2; ix++) {
    for (let jy = 0; jy < 2; jy++) {
      for (let jz = 0; jz < 2; jz++) {
        const iy0 = jy === 0 ? -1 : 1
        const iz0 = jz === 0 ? -1 : 1
        const parity = ((ix + 1) + jy + jz) % 2
        slots.push({
          ix,
          iy0,
          iz0,
          isProton: parity === 0,
          circ: parity === 0 ? 1 : -1,
        })
      }
    }
  }
  const memberIds = Array.from({ length: 64 }, (_, i) => i + 1)
  const out: LatticeParticle[] = []
  let id = 1
  for (let i = 0; i < slots.length; i++) {
    const s = slots[i]
    id = appendPlaquette(
      out,
      id,
      s.ix,
      s.iy0,
      s.iz0,
      s.isProton ? 0 : 2,
      s.circ,
      s.isProton ? '¹⁶O · Proton' : '¹⁶O · Neutron',
      s.isProton ? 'red' : 'blue',
      s.isProton ? 'blue' : 'red',
      i === 0 ? memberIds : undefined,
      i === 0 ? OXYGEN16_SYMBOLS : undefined,
    )
  }
  return out
}

/**
 * General lattice builder for ANY element (Z = 1..118) and ANY isotope (neutrons >= 0):
 * - Core mode (includeShells = false): pure solid connected nucleus of Z protons + N neutrons (4*(Z+N) bosons).
 * - Atom mode (includeShells = true): nucleus + Z disjoint β plaquettes arranged in real electron shells.
 * Uses exact symmetric cores for ²H (2×2×2), ⁴He (2×4×2), ¹⁶O (4×4×4) and star-convex spherical cores for all other A.
 */
export function createNuclideUniverse(
  z: number,
  neutrons: number,
  includeShells = false,
): LatticeParticle[] {
  const el = PERIODIC_ELEMENT_BY_Z.get(z) ?? PERIODIC_ELEMENT_BY_Z.get(1)!
  const safeN = Math.max(0, Math.min(200, Math.round(neutrons)))
  const totalNucleons = Math.max(1, el.z + safeN)
  const label0 = nuclideSymbol(totalNucleons, el.symbol)
  const supA = toSuperscript(totalNucleons)

  // Special exact 2×2×2 Protium Atom (¹H = 1p + 1β)
  if (el.z === 1 && safeN === 0 && includeShells) {
    return createElementsUniverse()
  }
  // Special exact 2×2×2 Deuteron Core (²H = 1p + 1n)
  if (el.z === 1 && safeN === 1 && !includeShells) {
    return createDeuteronUniverse()
  }
  // Special exact 2×4×2 Helium-4 Alpha Core (⁴He = 2p + 2n)
  if (el.z === 2 && safeN === 2 && !includeShells) {
    return createHelium4Universe()
  }
  // Special exact 4×4×4 Oxygen-16 Core (¹⁶O = 8p + 8n)
  if (el.z === 8 && safeN === 8 && !includeShells) {
    return createOxygen16Universe()
  }

  const symbols = [label0, `${supA}β`, `${label0}′`, `${supA}β⁺`] as const
  const nucleusSlots = pickSphericalNucleusSlots(totalNucleons)
  const occupiedWithHalo = new Set<string>()
  const key = (x: number, y: number, zc: number) => `${x},${y},${zc}`

  if (includeShells) {
    for (const [ix, iy0, iz0] of nucleusSlots) {
      for (let dx = -1; dx <= 1; dx++) {
        for (let dy = -1; dy <= 2; dy++) {
          for (let dz = -1; dz <= 2; dz++) {
            const mdy = dy < 0 ? -dy : dy > 1 ? dy - 1 : 0
            const mdz = dz < 0 ? -dz : dz > 1 ? dz - 1 : 0
            if (Math.abs(dx) + mdy + mdz <= 1) {
              occupiedWithHalo.add(key(ix + dx, iy0 + dy, iz0 + dz))
            }
          }
        }
      }
    }
  }

  const nucleusMemberIds = totalNucleons >= 2 ? Array.from({ length: totalNucleons * 4 }, (_, i) => i + 1) : undefined
  const out: LatticeParticle[] = []
  let id = 1
  let pPlaced = 0

  for (let i = 0; i < totalNucleons; i++) {
    const [ix, iy0, iz0] = nucleusSlots[i]
    const shouldBeProton =
      i === 0 ||
      (pPlaced < el.z && Math.floor(((i + 1) * el.z) / totalNucleons) > pPlaced)
    if (shouldBeProton) pPlaced++
    id = appendPlaquette(
      out,
      id,
      ix,
      iy0,
      iz0,
      shouldBeProton ? 0 : 2,
      i % 2 === 0 ? 1 : -1,
      shouldBeProton ? `${label0} · Proton` : `${label0} · Neutron`,
      shouldBeProton ? 'red' : 'blue',
      shouldBeProton ? 'blue' : 'red',
      i === 0 ? nucleusMemberIds : undefined,
      i === 0 && nucleusMemberIds ? symbols : undefined,
    )
  }

  if (includeShells && el.shells.length > 0) {
    const coreR = Math.cbrt((3 * totalNucleons * 4) / (4 * Math.PI))
    const baseR = Math.max(5.5, coreR + 3.8)
    const shellDefs = el.shells.map((count, idx) => ({
      count,
      radius: baseR + idx * 3.8,
      label: `n=${idx + 1}`,
    }))
    const shellPlaquettes = placeDisjointShellPlaquettes(occupiedWithHalo, shellDefs)
    for (const s of shellPlaquettes) {
      id = appendPlaquette(
        out,
        id,
        s.coord[0],
        s.coord[1],
        s.coord[2],
        1,
        s.circ,
        `${label0} · ${s.shell} β`,
        'green',
        'blue',
      )
    }
  }

  return out
}

export function zoomForNuclide(z: number, neutrons: number, includeShells: boolean): number {
  const el = PERIODIC_ELEMENT_BY_Z.get(z) ?? PERIODIC_ELEMENT_BY_Z.get(1)!
  const totalNucleons = Math.max(1, el.z + Math.max(0, neutrons))
  if (el.z === 1 && neutrons === 0 && !includeShells) return 8.8
  if (el.z === 1 && neutrons === 0 && includeShells) return 9.6
  if (totalNucleons === 2 && !includeShells) return 9.6
  if (totalNucleons === 4 && !includeShells) return 12.2
  const coreR = Math.cbrt((3 * totalNucleons * 4) / (4 * Math.PI))
  if (!includeShells) {
    return Math.max(9.6, Math.min(34, 8.2 + coreR * 3.2))
  }
  const outerR = Math.max(5.5, coreR + 3.8) + Math.max(0, el.shells.length - 1) * 3.8
  return Math.max(18, Math.min(72, outerR * 2.15))
}

/**
 * Side-by-side Element Lineup: ¹H (8) · ²³Na (136) · ¹⁹⁵Pt (1,092) · ¹⁹⁷Au (1,104) = 2,340 bosons.
 * Placed cleanly along the x-axis with wide empty gaps so all four atoms run simultaneously in period 4.
 */
export function createElementsLineupUniverse(): LatticeParticle[] {
  const atoms: ReadonlyArray<{ dx: number; particles: LatticeParticle[] }> = [
    { dx: -76, particles: createElementsUniverse() },
    { dx: -56, particles: createSodiumUniverse() },
    { dx: -8, particles: createPlatinumUniverse() },
    { dx: 58, particles: createGoldUniverse() },
  ]
  const out: LatticeParticle[] = []
  let idOffset = 0
  for (const a of atoms) {
    out.push(...shiftAndReindex(a.particles, a.dx, idOffset))
    idOffset += a.particles.length
  }
  return out
}
