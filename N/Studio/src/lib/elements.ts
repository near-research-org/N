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
const GEN1_SYMBOLS = ['u', 'e', 'd', 'ν'] as const
const PROTON_SYMBOLS = ['p', 'β', 'n', 'β⁺'] as const
const HYDROGEN_SYMBOLS = ['H', '?', '?', '?'] as const

export const ELEMENT_NAMES: Record<string, string> = {
  H: 'Hydrogen',
}

/**
 * Hydrogen (¹H = p + β):
 * Two counter-rotating 2×2 Hadron plaquettes stacked along x to form a static 2×2×2 cube:
 *   - Back face  (x = 0, y–z plane, circulation +1): Proton p = u + d [cycles p → β → n → β⁺]
 *   - Front face (x = 1, y–z plane, circulation -1): Beta   β = e + ν [cycles β → n → β⁺ → p]
 *   - Whole 2×2×2 cube stays static in space (net velocity = 0) while cycling H → ? → ? → ?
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
      const mappedBase = mapColorForEvolution(fwdColors[idx], fwdColors[idx], evolution)
      const basePol = colorToPol(mappedBase.color)
      const pol = polAtPhase(basePol, evolution, phase)
      const named = polToNamedColor(pol)
      const lastChromatic: Exclude<PointColor, 'gray'> =
        named && named !== 'gray' ? named : mappedBase.lastChromatic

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
